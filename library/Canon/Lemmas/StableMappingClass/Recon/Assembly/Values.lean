/-
The degree-zero classes of a semisimple theory.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.Facts

/-!
# Degree-zero classes

As every component meets the boundary, the degree-zero classes of a semisimple theory are the
numbers `∑_a θ_a^(1-g) ∏_i v_i(a)` in every genus.

## Main results

* `StableMappingClass.Recon.IntersectionFacts.nonempty_zero_three`: `M(0, 3)` is not empty.
* `StableMappingClass.Recon.IntersectionFacts.hasTQFTValues`: the values.
-/

open ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} (H : IntersectionFacts M)

include H

/-- There is a curve in `M(0, 3)`. -/
theorem IntersectionFacts.nonempty_zero_three : Nonempty (M.space 0 3) := by
  by_contra h
  have : IsEmpty (M.space 0 3) := not_nonempty_iff.1 h
  have h1 : (1 : ComplexCohomology (M.space 0 3)) = 0 :=
    eq_of_valueAt_eq ComplexCohomology.degreeZero_one (map_zero _) fun x => isEmptyElim x
  exact one_ne_zero (α := ℂ) (by rw [← H.integral_one, h1, map_zero])

/-- `M(0, 3)` is path-connected, being a single point. -/
theorem IntersectionFacts.pathConnectedSpace_zero_three : PathConnectedSpace (M.space 0 3) :=
  have := H.subsingleton_zero_three
  ⟨H.nonempty_zero_three, fun a b => Subsingleton.elim a b ▸ Joined.refl a⟩

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] {F : UnitalCohFT M V}

/-- **The degree-zero classes in every genus.** -/
theorem IntersectionFacts.hasTQFTValues (f : Frame F) (g n : ℕ) (h : 2 < 2 * g + n) :
    f.HasTQFTValues g n := by
  induction hN : 3 * g + n using Nat.strong_induction_on generalizing g n with
  | _ N ih =>
    subst hN
    by_cases h3 : 3 * g + n = 3
    · obtain ⟨rfl, rfl⟩ : g = 0 ∧ n = 3 := by omega
      have := H.nonempty_zero_three
      have := H.subsingleton_zero_three
      exact f.hasTQFTValues_zero_three
    · exact f.hasTQFTValues_of_boundary H.stable_of_nonempty
        (H.exists_boundary_joined g n (by omega))
        fun g' n' hs _ hlt => ih _ hlt g' n' hs rfl

end StableMappingClass.Recon
