import Canon.Other.Proofs.HopfAlgebra.ModuleCategory.Hom
import Canon.Other.Proofs.HopfAlgebra.ModuleCategory.Linear
import Mathlib.CategoryTheory.Idempotents.Basic

/-!
# Idempotents split in finite-dimensional modules

The range of an idempotent endomorphism of a finite-dimensional module is stable under the action,
so it splits the idempotent. No finiteness of the algebra is needed.
-/

noncomputable section

open CategoryTheory

namespace Canon.FinDimModule

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H]

instance isIdempotentComplete : IsIdempotentComplete (FinDimModule k H) where
  idempotents_split X p hp := by
    let f : X →ₗ[H] X :=
      { toFun := p.hom.hom.hom
        map_add' := map_add _
        map_smul' := comm_apply p }
    let S : Submodule H X := LinearMap.range f
    have : FiniteDimensional k S :=
      FiniteDimensional.of_injective (S.subtype.restrictScalars k) S.injective_subtype
    have hp' : ∀ x, p.hom.hom.hom (p.hom.hom.hom x) = p.hom.hom.hom x := fun x =>
      LinearMap.congr_fun (congrArg (fun m => m.hom.hom.hom) hp) x
    refine ⟨FinDimModule.of k H S, ⟨FGModuleCat.ofHom (S.subtype.restrictScalars k),
      fun h => rfl⟩, ⟨FGModuleCat.ofHom (f.rangeRestrict.restrictScalars k), fun h => ?_⟩, ?_, ?_⟩
    · exact LinearMap.ext fun x => Subtype.ext (comm_apply p h x)
    · refine hom_ext (FGModuleCat.hom_ext (LinearMap.ext fun (x : S) => Subtype.ext ?_))
      obtain ⟨y, hy⟩ := x.2
      show p.hom.hom.hom (x : X) = (x : X)
      rw [← hy]
      exact hp' y
    · exact hom_ext (FGModuleCat.hom_ext (LinearMap.ext fun x => rfl))

end Canon.FinDimModule

end
