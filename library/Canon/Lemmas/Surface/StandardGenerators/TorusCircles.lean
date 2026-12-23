/-
The coordinate circles of the torus.
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Core
import Canon.Lemmas.FundamentalGroup.Torus
import Canon.Lemmas.Manifold.Orientation.TorusOverHalfSpace

/-!
# The coordinate circles of the torus

The two coordinate circles of the torus through one point are simple loops that meet only there.
They commute and generate the fundamental group.

## Main results

* `Manifold.TorusOverHalfSpace.exists_circles`: the two loops.
-/

open Real
open FundamentalGroup (Concat)
open scoped commutatorElement

namespace Manifold.TorusOverHalfSpace

/-- A loop once round the circle passes only through its ends twice. -/
theorem eq_or_ends_of_exp_eq {s t : unitInterval}
    (h : Circle.exp (2 * π * s) = Circle.exp (2 * π * t)) :
    s = t ∨ (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hst : (s : ℝ) = t + m := by
    field_simp at hm
    nlinarith [Real.pi_pos]
  have h1 : -1 ≤ m := by exact_mod_cast (by linarith [s.2.1, t.2.2] : (-1 : ℝ) ≤ m)
  have h2 : m ≤ 1 := by exact_mod_cast (by linarith [s.2.2, t.2.1] : (m : ℝ) ≤ 1)
  obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
  · push_cast at hst
    exact .inr ⟨.inl (Subtype.ext (show (s : ℝ) = 0 by linarith [s.2.1, t.2.2])),
      .inr (Subtype.ext (show (t : ℝ) = 1 by linarith [s.2.1, t.2.2]))⟩
  · exact .inl (Subtype.ext (by simpa using hst))
  · push_cast at hst
    exact .inr ⟨.inr (Subtype.ext (show (s : ℝ) = 1 by linarith [s.2.2, t.2.1])),
      .inl (Subtype.ext (show (t : ℝ) = 0 by linarith [s.2.2, t.2.1]))⟩

/-- **The coordinate circles of the torus.**  They are simple loops that meet only at their ends,
commute and generate the fundamental group. -/
theorem exists_circles :
    ∃ (x : TorusOverHalfSpace) (α β : Path x x),
      (∀ t : unitInterval, α t = mk (Circle.exp (2 * π * t)) 1 ∧
        β t = mk 1 (Circle.exp (2 * π * t))) ∧
      ((∀ s t, α s = α t → s = t ∨ (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)) ∧
        (∀ s t, β s = β t → s = t ∨ (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)) ∧
        ∀ s t, α s = β t → (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)) ∧
      Subgroup.closure {Concat.mk α, Concat.mk β} = ⊤ ∧ ⁅Concat.mk α, Concat.mk β⁆ = 1 := by
  let x : TorusOverHalfSpace := mk (Circle.exp 0) (Circle.exp 0)
  let α : Path x x := FundamentalGroup.torusLoop 0 0 1 0
  let β : Path x x := FundamentalGroup.torusLoop 0 0 0 1
  have hα : ∀ t : unitInterval, α t = mk (Circle.exp (2 * π * t)) 1 := fun t => by
    refine (FundamentalGroup.torusLoop_apply 0 0 1 0 t).trans ?_
    simp [mul_comm]
    rfl
  have hβ : ∀ t : unitInterval, β t = mk 1 (Circle.exp (2 * π * t)) := fun t => by
    refine (FundamentalGroup.torusLoop_apply 0 0 0 1 t).trans ?_
    simp [mul_comm]
    rfl
  have hmk : ∀ {a b c d : Circle}, mk a b = mk c d → a = c ∧ b = d := fun h => Prod.mk.inj h
  have hend : ∀ {t : unitInterval}, Circle.exp (2 * π * t) = 1 → t = 0 ∨ t = 1 := fun {t} h =>
    (eq_or_ends_of_exp_eq (s := 0) (t := t) (by simp [h])).elim (fun h => .inl h.symm) And.right
  let e : Concat TorusOverHalfSpace x ≃* Multiplicative ℤ × Multiplicative ℤ :=
    (MulEquiv.op (FundamentalGroup.torusEquiv (Circle.exp 0) (Circle.exp 0))).trans
      MulOpposite.opMulEquiv.symm
  have heα : e (Concat.mk α) = (Multiplicative.ofAdd 1, 1) :=
    FundamentalGroup.torusEquiv_torusLoop 0 0 1 0
  have heβ : e (Concat.mk β) = (1, Multiplicative.ofAdd 1) :=
    FundamentalGroup.torusEquiv_torusLoop 0 0 0 1
  refine ⟨x, α, β, fun t => ⟨hα t, hβ t⟩, ⟨fun s t h => ?_, fun s t h => ?_, fun s t h => ?_⟩, ?_, ?_⟩
  · rw [hα, hα] at h
    exact eq_or_ends_of_exp_eq (hmk h).1
  · rw [hβ, hβ] at h
    exact eq_or_ends_of_exp_eq (hmk h).2
  · rw [hα, hβ] at h
    exact ⟨hend (hmk h).1, hend (hmk h).2.symm⟩
  · refine eq_top_iff.2 fun w _ => ?_
    have hw : w = Concat.mk α ^ (e w).1.toAdd * Concat.mk β ^ (e w).2.toAdd := by
      refine e.injective ?_
      rw [map_mul, map_zpow, map_zpow, heα, heβ]
      ext <;> simp
    rw [hw]
    exact mul_mem (zpow_mem (Subgroup.subset_closure (.inl rfl)) _)
      (zpow_mem (Subgroup.subset_closure (.inr rfl)) _)
  · refine e.injective ?_
    rw [map_commutatorElement, map_one, commutatorElement_eq_one_iff_mul_comm, mul_comm]

end Manifold.TorusOverHalfSpace
