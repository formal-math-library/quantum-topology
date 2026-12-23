/-
The mod 2 classes of the circle.
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Canon.Lemmas.TopologicalTheories.Excision.CircleModel

/-!
# The classes of the circle

Two paths of the circle whose lifts to the line have the same ends are homotopic.  So a function
on the loops with values in `ZMod 2` that is invariant under homotopy, adds under composition and
does not change with the base point takes on a loop the winding number times its value on the loop
once around: there is at most one besides zero, and each vanishes on the loops that miss a point.

## Main results

* `FarTopology.Excision.CircleClasses.apply_eq`: the formula.
* `FarTopology.Excision.CircleClasses.eq_zero_or_eq`: there are at most two such functions.
-/

noncomputable section

namespace FarTopology.Excision.CircleClasses

open Set CircleModel

/-- Two paths of the circle with lifts to the line that have the same ends are homotopic. -/
theorem homotopic_of_lifts {x y : Circle} {γ δ : Path x y} {a b : ℝ} (Γ Δ : Path a b)
    (hΓ : ∀ t, Circle.exp (Γ t) = γ t) (hΔ : ∀ t, Circle.exp (Δ t) = δ t) :
    Path.Homotopic γ δ := by
  have ha : x = Circle.exp a := by rw [← γ.source, ← hΓ, Γ.source]
  have hb : y = Circle.exp b := by rw [← γ.target, ← hΓ, Γ.target]
  subst ha hb
  have e : ∀ (ω : Path (Circle.exp a) (Circle.exp b)) (Ω : Path a b),
      (∀ t, Circle.exp (Ω t) = ω t) → ω = Ω.map Circle.exp.continuous := fun ω Ω h =>
    Path.ext (funext fun t => (h t).symm)
  rw [e γ Γ hΓ, e δ Δ hΔ]
  exact (SimplyConnectedSpace.paths_homotopic Γ Δ).map ⟨_, Circle.exp.continuous⟩

/-- The loop that turns `k` times at constant speed. -/
def turns (k : ℤ) : Path (1 : Circle) 1 :=
  ((⟨⟨fun t => (k : ℝ) * (2 * Real.pi) * (t : ℝ), by fun_prop⟩, by simp, by simp⟩ :
    Path (0 : ℝ) (k * (2 * Real.pi))).map Circle.exp.continuous).cast (by simp)
      (Circle.exp_int_mul_two_pi k).symm

/-- A loop at one with a lift from zero to `k` full turns is homotopic to the standard one. -/
theorem homotopic_turns {γ : Path (1 : Circle) 1} {k : ℤ} (Γ : Path (0 : ℝ) (k * (2 * Real.pi)))
    (hΓ : ∀ t, Circle.exp (Γ t) = γ t) : Path.Homotopic γ (turns k) :=
  homotopic_of_lifts Γ _ hΓ fun _ => rfl

variable {s : ∀ x : Circle, Path x x → ZMod 2}
  (hh : ∀ x (γ δ : Path x x), Path.Homotopic γ δ → s x γ = s x δ)
  (hadd : ∀ x (γ δ : Path x x), s x (γ.trans δ) = s x γ + s x δ)
  (hbase : ∀ x y (p : Path x y) (γ : Path y y), s x ((p.trans γ).trans p.symm) = s y γ)

include hh hadd in
/-- A class is additive in the number of turns. -/
theorem apply_turns_add (k m : ℤ) :
    s 1 (turns (k + m)) = s 1 (turns k) + s 1 (turns m) := by
  let Γk : Path (0 : ℝ) (k * (2 * Real.pi)) :=
    ⟨⟨fun t => (k : ℝ) * (2 * Real.pi) * (t : ℝ), by fun_prop⟩, by simp, by simp⟩
  let Γm : Path ((k : ℝ) * (2 * Real.pi)) (((k + m : ℤ) : ℝ) * (2 * Real.pi)) :=
    ⟨⟨fun t => (k : ℝ) * (2 * Real.pi) + (m : ℝ) * (2 * Real.pi) * (t : ℝ), by fun_prop⟩,
      by simp, by simp; ring⟩
  rw [← hadd 1 (turns k) (turns m)]
  refine (hh 1 _ _ (homotopic_turns (Γk.trans Γm) fun t => ?_)).symm
  simp only [Path.trans_apply]
  split_ifs with h
  · rfl
  · simp only [Γm, turns, Path.cast_coe, Path.map_coe, Function.comp_apply, Path.coe_mk',
      ContinuousMap.coe_mk, Circle.exp_add, Circle.exp_int_mul_two_pi, one_mul]

include hh hadd in
/-- On the standard loops a class is the number of turns times its value on one turn. -/
theorem apply_turns (k : ℤ) :
    s 1 (turns k) = (k : ZMod 2) * s 1 onceAround := by
  have h1 : s 1 (turns 1) = s 1 onceAround :=
    (hh 1 _ _ (homotopic_of_lifts (a := 0) (b := ((1 : ℤ) : ℝ) * (2 * Real.pi))
      ⟨⟨fun t => 2 * Real.pi * (t : ℝ), by fun_prop⟩, by simp, by simp⟩
      ⟨⟨fun t => ((1 : ℤ) : ℝ) * (2 * Real.pi) * (t : ℝ), by fun_prop⟩, by simp, by simp⟩
      (fun t => rfl) fun t => rfl)).symm
  let f : ℤ →+ ZMod 2 := AddMonoidHom.mk' (fun k => s 1 (turns k)) (apply_turns_add hh hadd)
  have h := map_zsmul f k 1
  simp only [smul_eq_mul, mul_one, zsmul_eq_mul] at h
  exact h.trans (by rw [← h1]; rfl)

include hh hadd hbase in
/-- A class takes on every loop the winding number times its value on the loop once around. -/
theorem apply_eq {x : Circle} (γ : Path x x) :
    s x γ = (winding γ : ZMod 2) * s 1 onceAround := by
  obtain ⟨a, b, Γ, hΓ, e⟩ := hasWinding_winding γ
  have hx : Circle.exp a = x := by rw [← Γ.source, hΓ, γ.source]
  let P : Path (0 : ℝ) a := ⟨⟨fun t => (t : ℝ) * a, by fun_prop⟩, by simp, by simp⟩
  let p : Path (1 : Circle) x := (P.map Circle.exp.continuous).cast (by simp) hx.symm
  rw [← hbase 1 x p γ, ← apply_turns hh hadd (winding γ)]
  refine hh 1 _ _ (homotopic_turns ((P.trans Γ).trans
    ((P.symm.map (f := fun r => r + (b - a)) (by fun_prop)).cast (by ring)
      (by rw [e]; ring))) fun t => ?_)
  have hs : Circle.exp (b - a) = 1 := by rw [← e, Circle.exp_int_mul_two_pi]
  simp only [Path.trans_apply]
  split_ifs <;> simp [P, p, hΓ, Circle.exp_add, hs]

include hh hadd hbase in
/-- There are at most two classes: one that is zero on the loop once around is zero, and one that
is one there is the winding number modulo two. -/
theorem eq_zero_or_eq :
    (s = fun _ _ => 0) ∨ s = fun _ γ => (winding γ : ZMod 2) := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h (s 1 onceAround) with hz | hz
  · exact Or.inl (funext fun x => funext fun γ => by
      rw [apply_eq hh hadd hbase γ, hz, mul_zero])
  · exact Or.inr (funext fun x => funext fun γ => by
      rw [apply_eq hh hadd hbase γ, hz, mul_one])

end FarTopology.Excision.CircleClasses
