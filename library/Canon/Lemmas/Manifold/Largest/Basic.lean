/-
Deformations of finite families of functions on a manifold.
-/
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Deformations of finite families of functions

The points where given functions of a finite family are the largest ones form the strata of a
stratification when, at each point, the largest functions are independent.  This makes sense for
functions which are not differentiable: every linear combination of the largest functions with
coefficients of sum zero has to grow in some direction.  Families are joined by straight
deformations through such families, by exchanges where one point is an exception, and by adding
functions which are never the largest.

## Main definitions

* `Manifold.GrowsAt`: a function grows along a vector at all points near a given one.
* `Manifold.IsIndependentAt`: the largest functions of a family are independent.
* `Manifold.IsDeformation`: straight deformations.
* `Manifold.IsExchange`: exchanges at one point.
* `Manifold.AreJoined`, `Manifold.AreLinked`: families joined by deformations and exchanges.
-/

open Set Filter Topology Module
open scoped Manifold ContDiff

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- In the chart at `x` the function `f` grows along the vector `u`, from all points near `x` and at
a positive rate. -/
def GrowsAt (f : M → ℝ) (x : M) (u : E) : Prop :=
  ∃ κ > (0 : ℝ), ∀ᶠ p : E × ℝ in 𝓝 (extChartAt I x x) ×ˢ 𝓝[>] 0,
    κ * p.2 ≤ f ((extChartAt I x).symm (p.1 + p.2 • u)) - f ((extChartAt I x).symm p.1)

/-- In the chart at `x` the family `F` is Lipschitz near `x`. -/
def IsLipschitzAt {G : Type*} [PseudoEMetricSpace G] (F : M → G) (x : M) : Prop :=
  ∃ C, ∃ s ∈ 𝓝 (extChartAt I x x), LipschitzOnWith C (F ∘ (extChartAt I x).symm) s

variable {N : ℕ}

/-- The functions of the family `F` that are largest at `x` are independent: each combination of
them with coefficients of sum zero grows along some vector. -/
def IsIndependentAt (F : M → Fin N → ℝ) (x : M) : Prop :=
  ∀ c : Fin N → ℝ, c ≠ 0 → ∑ i, c i = 0 → (∀ i, c i ≠ 0 → ∀ j, F x j ≤ F x i) →
    ∃ u, GrowsAt I (fun y => ∑ i, c i * F y i) x u

/-- The families `F` and `F'` agree outside a compact set in the open set `U`, where the largest
functions of all families between them are independent. -/
def IsDeformation (U : Set M) (F F' : M → Fin N → ℝ) : Prop :=
  ∃ K ⊆ U, IsCompact K ∧ (∀ x ∉ K, F' x = F x) ∧
    ∀ x ∈ K, IsLipschitzAt I F x ∧ IsLipschitzAt I F' x ∧
      ∀ s ∈ Icc (0 : ℝ) 1, IsIndependentAt I ((1 - s) • F + s • F') x

/-- In dimension `n` exactly `n + 2` functions of the family `F`, which are affine in the local
coordinates `g` near `x`, have one relation `c`.  When the multiple `χ` of `c` is added they become
equal once, at `x`, and everywhere else the largest functions stay independent. -/
structure IsExchangeAt (U : Set M) (F F' : M → Fin N → ℝ) (x : M) (g : M → E) (Q : Finset (Fin N))
    (c : Fin N → ℝ) (a : Fin N → E →L[ℝ] ℝ) (χ : M → ℝ) (s₀ : ℝ) : Prop where
  mem : x ∈ U
  isLocalDiffeomorphAt : IsLocalDiffeomorphAt I 𝓘(ℝ, E) ∞ g x
  card_eq : Q.card = finrank ℝ E + 2
  ne_zero_iff : ∀ i, c i ≠ 0 ↔ i ∈ Q
  sum_eq_zero : ∑ i, c i = 0
  sum_smul_eq_zero : ∑ i, c i • a i = 0
  affineIndependent : ∀ i ∈ Q, AffineIndependent ℝ fun j : Q.erase i => a j
  eventually_eq : ∀ᶠ y in 𝓝 x, ∀ i ∈ Q, F y i = F x i + a i (g y - g x)
  contMDiff : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ
  eventually_one : ∀ᶠ y in 𝓝 x, χ y = 1
  isCompact : IsCompact (tsupport χ)
  subset : tsupport χ ⊆ U
  eq_add : F' = fun y => F y + χ y • c
  mem_Ioo : s₀ ∈ Ioo (0 : ℝ) 1
  largest : ∀ i ∈ Q, ∀ j, F x j + s₀ * c j ≤ F x i + s₀ * c i
  lt_of_notMem : ∀ i ∈ Q, ∀ j ∉ Q, F x j < F x i + s₀ * c i
  isLipschitzAt : ∀ y ∈ tsupport χ, IsLipschitzAt I F y
  isIndependentAt : ∀ y ∈ tsupport χ, ∀ s ∈ Icc (0 : ℝ) 1, y ≠ x ∨ s ≠ s₀ →
    IsIndependentAt I (fun y => F y + (s * χ y) • c) y

/-- The family `F'` is obtained from `F` by an exchange at one point. -/
def IsExchange (U : Set M) (F F' : M → Fin N → ℝ) : Prop :=
  ∃ x g Q c a χ s₀, IsExchangeAt I U F F' x g Q c a χ s₀

/-- Families that are joined by deformations and exchanges inside `U`. -/
def AreJoined (U : Set M) : (M → Fin N → ℝ) → (M → Fin N → ℝ) → Prop :=
  Relation.EqvGen fun F F' => IsDeformation I U F F' ∨ IsExchange I U F F'

/-- Families that are joined by deformations and exchanges inside `U` when enough functions which
vanish everywhere are added to both. -/
def AreLinked (U : Set M) (F F' : M → Fin N → ℝ) : Prop :=
  ∀ᶠ k in atTop, AreJoined I U (fun x => Fin.append (F x) (0 : Fin k → ℝ))
    fun x => Fin.append (F' x) (0 : Fin k → ℝ)

variable {I} {U : Set M} {F F' F'' : M → Fin N → ℝ}

theorem AreLinked.refl (F : M → Fin N → ℝ) : AreLinked I U F F := .of_forall fun _ => .refl _

theorem AreLinked.symm (h : AreLinked I U F F') : AreLinked I U F' F := h.mono fun _ => .symm _ _

theorem AreLinked.trans (h : AreLinked I U F F') (h' : AreLinked I U F' F'') :
    AreLinked I U F F'' := by
  filter_upwards [h, h'] with k h h' using .trans _ _ _ h h'

/-- A deformation of families with positive sums stays one when functions that vanish are added. -/
theorem IsDeformation.areLinked (h : IsDeformation I U F F') (hF : ∀ x ∈ U, 0 < ∑ i, F x i)
    (hF' : ∀ x ∈ U, 0 < ∑ i, F' x i) : AreLinked I U F F' := by
  refine .of_forall fun k => .rel _ _ (.inl ?_)
  obtain ⟨K, hKU, hK, heq, hind⟩ := h
  refine ⟨K, hKU, hK, fun x hx => by simp only [heq x hx], fun x hx => ?_⟩
  obtain ⟨hL, hL', hI⟩ := hind x hx
  have key : ∀ {G : M → Fin N → ℝ}, IsLipschitzAt I G x →
      IsLipschitzAt I (fun x => Fin.append (G x) (0 : Fin k → ℝ)) x := fun {G} ⟨C, s, hs, hC⟩ => by
    refine ⟨C, s, hs, fun z hz w hw => (edist_pi_le_iff.2 fun i => ?_).trans (hC hz hw)⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simpa using edist_le_pi_edist (G ((extChartAt I x).symm z)) (G ((extChartAt I x).symm w)) i
    · simp
  refine ⟨key hL, key hL', fun s hs c hc hsum hlarge => ?_⟩
  obtain ⟨G, hG⟩ : ∃ G, G = (1 - s) • F + s • F' := ⟨_, rfl⟩
  have heq' : ((1 - s) • (fun x => Fin.append (F x) (0 : Fin k → ℝ)) + s • fun x =>
      Fin.append (F' x) (0 : Fin k → ℝ)) = fun x => Fin.append (G x) 0 := by
    funext y i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hG]
  rw [heq'] at hlarge ⊢
  obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < G x i := by
    by_contra! h0
    have h1 : ∑ i, G x i = (1 - s) * ∑ i, F x i + s * ∑ i, F' x i := by
      simp [hG, Finset.sum_add_distrib, Finset.mul_sum]
    have h2 := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) => h0 i
    have h3 := hF x (hKU hx)
    have h4 := hF' x (hKU hx)
    rcases hs.1.eq_or_lt with rfl | h5
    · linarith
    · nlinarith [mul_pos h5 h4, mul_nonneg (sub_nonneg.2 hs.2) h3.le]
  have hc0 : ∀ i, c (Fin.natAdd N i) = 0 := fun i => by
    by_contra h0
    have h1 := hlarge _ h0 (Fin.castAdd k i₀)
    simp only [Fin.append_left, Fin.append_right] at h1
    exact h1.not_gt hi₀
  replace hI := hI s hs
  rw [← hG] at hI
  obtain ⟨u, hu⟩ := hI (fun i => c (Fin.castAdd k i)) (fun h0 => hc (funext fun i =>
    Fin.addCases (congrFun h0) hc0 i)) (by simpa [Fin.sum_univ_add, hc0] using hsum)
    fun i hi j => by simpa only [Fin.append_left] using hlarge _ hi (Fin.castAdd k j)
  exact ⟨u, by simpa [Fin.sum_univ_add, hc0] using hu⟩

end Manifold
