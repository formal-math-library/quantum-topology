import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Sheets with parallel copies of a part of the edge

For a sheet `φ₀` of a sutured piece the sheets with `k` more copies of `R₊` are the maps
`φ₀ · exp (2πi u)` where, on the edge, `u` is a monotone profile of the suture function that climbs
from `0` to `k` inside a band on one side of each suture. The side is given by a function `o`: `0`
where the band lies in `R₊`, `1` where it lies in `R₋`. The rim is the rim of `φ₀` summed with `k`
parallel copies of the sutures pushed to these sides, and profiles add, so that copies can be added
one at a time.

A band is straight for `φ₀` when `φ₀` is constant on fibres across the sutures; then every rim
crosses each fibre monotonically.

## Main definitions

* `Canon.Sutured.SphereFree`
* `Canon.Sutured.Piece.HasTrivialCircle`
* `Canon.Sutured.Piece.IsStraight`
* `Canon.Sutured.IsProfile`
* `Canon.Sutured.Piece.IsSideChoice`, `Canon.Sutured.Piece.IsShifted`
* `Canon.Sutured.Piece.IsRepresentative`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff Real

namespace Canon.Sutured

/-- No component of the set is a sphere. -/
def SphereFree {N : Type} [TopologicalSpace N] (A : Set N) : Prop :=
  ∀ x ∈ A, IsEmpty (connectedComponentIn A x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- A smooth monotone profile from `0` to `k` that climbs inside `[0, δ]`. -/
structure IsProfile (δ : ℝ) (k : ℕ) (a : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ a
  monotone : Monotone a
  eq_zero : ∀ t ≤ 0, a t = 0
  eq_natCast : ∀ t, δ ≤ t → a t = k

namespace IsProfile

variable {δ δ' : ℝ} {k l : ℕ} {a b : ℝ → ℝ}

theorem zero (δ : ℝ) : IsProfile δ 0 0 :=
  ⟨contDiff_const, monotone_const, fun _ _ => rfl, fun _ _ => Nat.cast_zero.symm⟩

theorem add (ha : IsProfile δ k a) (hb : IsProfile δ l b) : IsProfile δ (k + l) (a + b) where
  contDiff := ha.contDiff.add hb.contDiff
  monotone := ha.monotone.add hb.monotone
  eq_zero t ht := by rw [Pi.add_apply, ha.eq_zero t ht, hb.eq_zero t ht, add_zero]
  eq_natCast t ht := by rw [Pi.add_apply, ha.eq_natCast t ht, hb.eq_natCast t ht, Nat.cast_add]

theorem mem_Icc (ha : IsProfile δ k a) (t : ℝ) : a t ∈ Icc (0 : ℝ) k :=
  ⟨(ha.eq_zero (min t 0) (min_le_right _ _)).symm.le.trans (ha.monotone (min_le_left _ _)),
    (ha.monotone (le_max_left t δ)).trans (ha.eq_natCast _ (le_max_right _ _)).le⟩

end IsProfile

namespace Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
variable (P : Piece N)

/-- Some circle of `c` bounds a disc in `R₊` or in `R₋`. -/
def HasTrivialCircle (c : Set N) : Prop :=
  ∃ f : ℂ → N, ContinuousOn f (closedBall 0 1) ∧ InjOn f (closedBall 0 1) ∧
    (MapsTo f (closedBall 0 1) P.rPlus ∨ MapsTo f (closedBall 0 1) P.rMinus) ∧
    f '' sphere 0 1 ⊆ c

/-- In the band of width `δ` the map is constant along fibres that cross the sutures, each of
them parametrised by the suture function. -/
def IsStraight (φ₀ : N → ℂ) (δ : ℝ) : Prop :=
  0 < δ ∧ δ ≤ 1 ∧ ∃ (U : Set N) (e : N × ℝ → N), IsOpen U ∧ P.sutures ⊆ U ∧
    ContMDiffOn ((𝓡 3).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ e (U ×ˢ univ) ∧
    BijOn e (P.sutures ×ˢ Icc (-δ) δ) {x | P.height x = 0 ∧ |P.sign x| ≤ δ} ∧
    ∀ x ∈ P.sutures, ∀ t ∈ Icc (-δ) δ, P.sign (e (x, t)) = t ∧ φ₀ (e (x, t)) = φ₀ x

/-- A choice of a side at each suture: a function between zero and one that is near each point
of the band of width `δ` constantly zero or constantly one. -/
structure IsSideChoice (δ : ℝ) (o : N → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ o
  mem_Icc : ∀ x, o x ∈ Icc (0 : ℝ) 1
  eventually_eq : ∀ x ∈ P.edge, |P.sign x| ≤ δ →
    (∀ᶠ y in 𝓝 x, o y = 0) ∨ ∀ᶠ y in 𝓝 x, o y = 1

/-- `φ` is `φ₀` moved by `k` copies of `R₊`, the boundary being the sum, with the new circles on
the sides `o` of the sutures. -/
def IsShifted (φ₀ : N → ℂ) (δ : ℝ) (o : N → ℝ) (k : ℕ) (φ : N → ℂ) : Prop :=
  ∃ (a b : ℝ → ℝ) (u : N → ℝ), IsProfile δ k a ∧ IsProfile δ k b ∧ ContinuousOn u P.side ∧
    (∀ x ∈ P.side, φ x = φ₀ x * (Circle.exp (2 * π * u x) : ℂ)) ∧
    ∀ x ∈ P.edge, u x = (1 - o x) * a (P.sign x) + o x * b (P.sign x + δ)

/-- A sheet with `k` copies of `R₊` and without sphere components. -/
structure IsRepresentative (φ₀ : N → ℂ) (δ : ℝ) (o : N → ℝ) (k : ℕ) (φ : N → ℂ) : Prop where
  isSheet : P.IsSheet φ
  isShifted : P.IsShifted φ₀ δ o k φ
  sphereFree : SphereFree (P.sheet φ)

variable {P} {φ₀ φ φ' : N → ℂ} {δ : ℝ} {o : N → ℝ} {k l : ℕ} {x : N}

theorem edge_subset_side : P.edge ⊆ P.side := fun _ hx => hx.ge

theorem IsSideChoice.eq_zero_or_one (ho : P.IsSideChoice δ o) (hx : x ∈ P.edge)
    (hs : |P.sign x| ≤ δ) : o x = 0 ∨ o x = 1 :=
  (ho.eventually_eq x hx hs).imp (fun h => h.self_of_nhds) fun h => h.self_of_nhds

theorem isShifted_self (φ₀ : N → ℂ) (δ : ℝ) (o : N → ℝ) : P.IsShifted φ₀ δ o 0 φ₀ :=
  ⟨0, 0, 0, IsProfile.zero δ, IsProfile.zero δ, continuousOn_const, fun x _ => by simp,
    fun _ _ => by simp⟩

theorem IsShifted.trans (h : P.IsShifted φ₀ δ o k φ) (h' : P.IsShifted φ δ o l φ') :
    P.IsShifted φ₀ δ o (k + l) φ' := by
  obtain ⟨a, b, u, ha, hb, hu, hφ, hua⟩ := h
  obtain ⟨a', b', v, ha', hb', hv, hφ', hvb⟩ := h'
  refine ⟨a + a', b + b', u + v, ha.add ha', hb.add hb', hu.add hv, fun x hx => ?_,
    fun x hx => ?_⟩
  · rw [hφ' x hx, hφ x hx, Pi.add_apply, mul_add, Circle.exp_add, Circle.coe_mul, mul_assoc]
  · rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, hua x hx, hvb x hx]
    ring

/-- Off the band the class and the rim do not change. -/
theorem IsShifted.eq_of_notMem_band (h : P.IsShifted φ₀ δ o k φ) (hδ : 0 ≤ δ) (hx : x ∈ P.edge)
    (hs : δ ≤ |P.sign x|) : φ x = φ₀ x := by
  obtain ⟨a, b, u, ha, hb, -, hφ, hua⟩ := h
  rw [hφ x (edge_subset_side hx), hua x hx]
  rcases le_abs'.1 hs with hs | hs
  · rw [ha.eq_zero _ (by linarith), hb.eq_zero _ (by linarith)]
    simp
  · rw [ha.eq_natCast _ hs, hb.eq_natCast _ (by linarith), ← add_mul, sub_add_cancel, one_mul,
      Circle.exp_eq_one.2 ⟨k, by push_cast; ring⟩, Circle.coe_one, mul_one]

theorem IsShifted.eq_on_sutures (h : P.IsShifted φ₀ δ o k φ) (ho : P.IsSideChoice δ o)
    (hδ : 0 ≤ δ) : EqOn φ φ₀ P.sutures := by
  obtain ⟨a, b, u, ha, hb, -, hφ, hua⟩ := h
  intro x hx
  rw [hφ x (edge_subset_side hx.1), hua x hx.1, hx.2, zero_add, ha.eq_zero 0 le_rfl,
    hb.eq_natCast δ le_rfl]
  rcases ho.eq_zero_or_one hx.1 (by rw [hx.2, abs_zero]; exact hδ) with h0 | h1
  · simp [h0]
  · rw [h1, sub_self, zero_mul, zero_add, one_mul, Circle.exp_eq_one.2 ⟨k, by push_cast; ring⟩,
      Circle.coe_one, mul_one]

end Piece

end Canon.Sutured

end
