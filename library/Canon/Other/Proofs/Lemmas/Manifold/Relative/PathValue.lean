import Canon.Other.Proofs.Manifold.RelativeCohomology
import Canon.Other.Proofs.Manifold.Torsion.EulerStructure

/-!
# Values of relative classes on loops

A class relative to a set takes on a loop based in the set the value of its homomorphism on the
homology class of the loop, so it vanishes on a path followed by its reverse.

## Main results

* `Canon.RelativeCohomologyOne.pathValue_eq_toHomologyHom`
* `Canon.RelativeCohomologyOne.pathValue_trans_symm`
-/

noncomputable section

open Set Function

namespace Canon.RelativeCohomologyOne

variable {X : Type} [TopologicalSpace X] {A : Type} [AddCommGroup A] {s : Set X}

/-- The value on a loop based in the set is the value on its homology class. -/
theorem pathValue_eq_toHomologyHom {p : X} (γ : Path p p) (hp : p ∈ s)
    (c : RelativeCohomologyOne X A s) :
    pathValue γ hp hp c = toHomologyHom c (loopCycleClass γ) := by
  obtain ⟨f, rfl⟩ := mk_surjective c
  rw [pathValue_mk, loopCycleClass, toHomologyHom_cycleClass]
  exact (evalChain_toChain _ _).symm

/-- Paths with the same points have the same value. -/
theorem pathValue_congr_apply {p q p' q' : X} (γ : Path p q) (γ' : Path p' q') (hp : p ∈ s)
    (hq : q ∈ s) (hp' : p' ∈ s) (hq' : q' ∈ s) (h : ∀ t, γ t = γ' t)
    (c : RelativeCohomologyOne X A s) : pathValue γ hp hq c = pathValue γ' hp' hq' c := by
  obtain ⟨f, rfl⟩ := mk_surjective c
  rw [pathValue_mk, pathValue_mk]
  exact congrArg f.1 (ContinuousMap.ext fun _ ↦ h _)

/-- The value on a path followed by its reverse is zero. -/
theorem pathValue_trans_symm {p q : X} (γ : Path p q) (hp : p ∈ s)
    (c : RelativeCohomologyOne X A s) : pathValue (γ.trans γ.symm) hp hp c = 0 := by
  have h := pathValue_trans (Path.refl p) (Path.refl p) hp hp hp c
  rw [Path.refl_trans_refl] at h
  rw [pathValue_eq_toHomologyHom,
    loopCycleClass_homotopic (q := Path.refl p) ⟨(Path.Homotopy.reflTransSymm γ).symm⟩,
    ← pathValue_eq_toHomologyHom _ hp]
  simpa using h

end Canon.RelativeCohomologyOne

end
