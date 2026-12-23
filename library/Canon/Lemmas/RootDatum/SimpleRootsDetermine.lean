/-
A root datum is determined by its simple roots and coroots.
-/
import Mathlib.LinearAlgebra.RootSystem.Base

/-!
# Root data with the same simple roots and coroots

Every root of a reduced root datum comes from a simple one by simple reflections, and these
reflections are given by the simple roots and coroots. Hence two root data on one lattice with
equal simple roots and coroots have equal roots and coroots.

## Main results

* `RootPairing.Base.exists_root_eq_of_support`: each root of one is a root of the other.
* `RootPairing.Base.range_root_eq_of_support`: the sets of roots agree.
-/

noncomputable section

namespace RootPairing.Base

variable {ι ι' X Y Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Y']
  {P : RootDatum ι X Y} {P' : RootDatum ι' X Y'}

/-- The value of a reflected coroot. -/
theorem coroot'_reflectionPerm_apply (P : RootDatum ι X Y) (i j : ι) (x : X) :
    P.coroot' (P.reflectionPerm i j) x = P.coroot' j (P.reflection i x) :=
  (LinearMap.congr_fun P.coroot'_reflectionPerm x)

variable [Finite ι] [P.IsReduced] (b : P.Base) {b' : P'.Base}

/-- If the simple roots with their coroots occur in a second root datum, so does every root with
its coroot. -/
theorem exists_root_eq_of_support
    (h : ∀ i ∈ b.support, ∃ j, P'.root j = P.root i ∧ P'.coroot' j = P.coroot' i) (i : ι) :
    ∃ j, P'.root j = P.root i ∧ P'.coroot' j = P.coroot' i := by
  have key : ∀ (i j : ι) (i' j' : ι'), P'.root i' = P.root i → P'.coroot' i' = P.coroot' i →
      P'.root j' = P.root j → P'.coroot' j' = P.coroot' j →
      P'.root (P'.reflectionPerm i' j') = P.root (P.reflectionPerm i j) ∧
        P'.coroot' (P'.reflectionPerm i' j') = P.coroot' (P.reflectionPerm i j) := by
    intro i j i' j' hi hi' hj hj'
    have href : ∀ x, P'.reflection i' x = P.reflection i x := fun x => by
      rw [P'.reflection_apply, P.reflection_apply, hi, hi']
    exact ⟨by rw [root_reflectionPerm, root_reflectionPerm, href, hj],
      LinearMap.ext fun x => by
        rw [coroot'_reflectionPerm_apply, coroot'_reflectionPerm_apply, href, hj']⟩
  induction i using b.induction_reflect with
  | h₀ i hi =>
    obtain ⟨i', h1, h2⟩ := hi
    exact ⟨_, key i i i' i' h1 h2 h1 h2⟩
  | h₁ i hi => exact h i hi
  | h₂ i j hi hj =>
    obtain ⟨i', h1, h2⟩ := hi
    obtain ⟨j', h3, h4⟩ := h j hj
    exact ⟨_, key j i j' i' h3 h4 h1 h2⟩

variable [Finite ι'] [P'.IsReduced]

/-- Two root data with equal simple roots and coroots have the same roots. -/
theorem range_root_eq_of_support (e : b.support ≃ b'.support)
    (hroot : ∀ i, P'.root (e i) = P.root i) (hcoroot : ∀ i, P'.coroot' (e i) = P.coroot' i) :
    Set.range P'.root = Set.range P.root := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨j, rfl⟩
    obtain ⟨i, hi, -⟩ := b'.exists_root_eq_of_support (P' := P) (fun j hj =>
      ⟨(e.symm ⟨j, hj⟩ : ι), by rw [← hroot, e.apply_symm_apply],
        by rw [← hcoroot, e.apply_symm_apply]⟩) j
    exact ⟨i, hi⟩
  · rintro _ ⟨i, rfl⟩
    obtain ⟨j, hj, -⟩ := b.exists_root_eq_of_support (P' := P')
      (fun i hi => ⟨(e ⟨i, hi⟩ : ι'), hroot _, hcoroot _⟩) i
    exact ⟨j, hj⟩

end RootPairing.Base
