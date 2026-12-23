/-
The subspaces of a comodule of `O_q(SL_n)` that are stable under the quantum group.
-/
import Canon.Lemmas.Comodule.ActComm
import Canon.Lemmas.VerlindeSL.TiltingModules.Representation

/-!
# Stable subspaces are subcomodules

* `FDComod.act_mem_of_injective_flip`: let `U` be a space of functionals on a coalgebra `A` that
  separates the elements of `A`.  A subspace of a comodule that is stable under `U` is stable under
  all functionals, so it is a subcomodule.
* `VerlindeSL.exists_exact`: a subspace of a comodule of `O_q(SL_(n+1))` that is stable under the
  quantum group is the image of a subcomodule and the kernel of a map onto a quotient.
-/

open CategoryTheory QuantumGroup

namespace FDComod

variable {k A U : Type*} [Field k] [AddCommGroup A] [Module k A] [Coalgebra k A]
  [AddCommMonoid U] [Module k U] {P : U →ₗ[k] A →ₗ[k] k}

/-- Let `U` be a space of functionals on a coalgebra `A` that separates the elements of `A`.  A
subspace of a comodule that is stable under the action of `U` is stable under the action of every
functional. -/
theorem act_mem_of_injective_flip (hP : Function.Injective P.flip) {M : FDComod k A}
    {N : Submodule k M} (hN : ∀ u, N ≤ N.comap (act (P u) M)) (φ : A →ₗ[k] k) {w : M} (hw : w ∈ N) :
    act φ M w ∈ N := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff N _).1 fun ξ hξ => ?_
  have h : coeffMap M ξ w = 0 := hP (LinearMap.ext fun u => by
    rw [LinearMap.flip_apply, ← apply_act, map_zero, LinearMap.zero_apply]
    exact (Submodule.mem_dualAnnihilator ξ).1 hξ _ (hN u hw))
  rw [apply_act, h, map_zero]

end FDComod

namespace VerlindeSL

variable {q : ℂˣ} {n : ℕ}

/-- A subspace of a comodule of `O_q(SL_(n+1))` that is stable under the quantum group is the image
of a subcomodule and the kernel of a map onto a quotient. -/
theorem exists_exact (X : FDComod ℂ (OqSL ℂ q (n + 1)).1) (N : Submodule ℂ X)
    (hN : ∀ u, N ≤ N.comap (((toRep q n).obj X).ρ u)) :
    ∃ (Y Z : FDComod ℂ (OqSL ℂ q (n + 1)).1) (f : Y ⟶ X) (g : X ⟶ Z),
      Function.Injective (FDComod.Hom.toLinearMap f) ∧
      Function.Surjective (FDComod.Hom.toLinearMap g) ∧
      LinearMap.range (FDComod.Hom.toLinearMap f) = N ∧
      LinearMap.ker (FDComod.Hom.toLinearMap g) = N := by
  have h : ∀ φ, ∀ w ∈ N, FDComod.act φ X w ∈ N := fun φ w hw =>
    FDComod.act_mem_of_injective_flip (P := TypeAVector.pairing q)
      (fun _ _ h => TypeAVector.toFunctional_injective (WithConv.ext h)) hN φ hw
  have hr : LinearMap.range (FDComod.Hom.toLinearMap (FDComod.ofStableι X N h)) = N :=
    Submodule.range_subtype N
  exact ⟨_, _, FDComod.ofStableι X N h, FDComod.cokernelπ _, Subtype.val_injective,
    FDComod.cokernelπ_surjective _, hr, (FDComod.ker_cokernelπ _).trans hr⟩

end VerlindeSL
