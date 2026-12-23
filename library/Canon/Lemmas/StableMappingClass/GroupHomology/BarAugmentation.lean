/-
The augmentation of the bar resolution.
-/
import Mathlib.RepresentationTheory.Homological.Resolution

/-!
# The augmentation of the bar resolution in degree zero
-/

universe u

open CategoryTheory Finsupp Rep

noncomputable section

namespace StableMappingClass

variable (k : Type u) [CommRing k] (E : Type u) [Group E]

set_option backward.isDefEq.respectTransparency false in
/-- A generator of the bar complex in degree zero goes to a generator of the standard
complex. -/
theorem exists_diagonalSuccIsoFree_inv_zero (x : Fin 0 → E) :
    ∃ y : Fin 1 → E,
      (diagonalSuccIsoFree k E 0).inv.hom (single x (MonoidAlgebra.single (1 : E) (1 : k))) =
        MonoidAlgebra.single y 1 := by
  refine ⟨(Action.diagonalSuccIsoTensorTrivial E 0).inv.hom ((1 : E), x), ?_⟩
  simp only [diagonalSuccIsoFree, diagonalSuccIsoTensorTrivial, Iso.trans_inv, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply]
  have step1 : (Hom.hom (leftRegularTensorTrivialIsoFree k E (Fin 0 → E)).inv)
      (single x (.single (1 : E) (1 : k))) = .single (1 : E) 1 ⊗ₜ[k] .single x 1 :=
    Representation.leftRegularTensorTrivialIsoFree_symm_apply_single_single x (1 : E) (1 : k)
  rw [step1]
  simp only [mkIso_inv, Representation.linearizeOfMulActionIso, Representation.Equiv.mk_symm,
    LinearEquiv.refl_symm, ConcreteCategory.hom_ofHom, Action.tensorObj_V,
    Functor.mapIso_inv, tensor_V, tensor_ρ, Iso.symm_inv, Functor.Monoidal.μIso_hom, μ_hom,
    MonoidalCategory.tensorIso_inv, Representation.linearizeTrivialIso, hom_tensorHom,
    Representation.IntertwiningMap.tensor_apply, Representation.Equiv.coe_toIntertwiningMap,
    Representation.Equiv.mk_apply, LinearEquiv.refl_apply]
  have key₁ := Representation.linearizeMap_single (k := k)
    (Action.diagonalSuccIsoTensorTrivial E 0).inv ((1 : E), x) ((1 : k) * 1)
  have key₂ := Representation.LinearizeMonoidal.μ_apply_single_single (k := k)
    (X := Action.leftRegular E) (Y := Action.trivial E (Fin 0 → E)) (1 : E) x 1 1
  exact ((congrArg (fun z => (Representation.linearizeMap
    (Action.diagonalSuccIsoTensorTrivial E 0).inv) z) key₂).trans key₁).trans
      (congrArg _ (one_mul _))

/-- The augmentation of the bar resolution sends every generator to one. -/
theorem barResolution_π_f_zero : (Rep.barResolution k E).π.f 0 =
    (Rep.freeLift k E (Rep.trivial k E k) (fun _ : Fin 0 → E => (1 : k)) :) := by
  refine free_ext k E _ _ _ fun x => ?_
  change (standardComplex.ε k E).hom
    ((diagonalSuccIsoFree k E 0).inv.hom (single x (.single 1 1))) = _
  obtain ⟨y, hy⟩ := exists_diagonalSuccIsoFree_inv_zero k E x
  rw [hy]
  have h : (Representation.freeLift (Representation.trivial k E k) fun _ : Fin 0 → E => (1 : k))
      (single x (.single (1 : E) (1 : k))) = 1 := by
    rw [Representation.freeLift_single_single]; simp
  refine Eq.trans ?_ h.symm
  simp [standardComplex.ε, MonoidAlgebra.coeff_single]

/-- The augmentation of the bar resolution takes the sum of the coefficients. -/
theorem barResolution_π_f_zero_single (x : Fin 0 → E) (e : E) (r : k) :
    ((Rep.barResolution k E).π.f 0).hom (single x (.single e r)) = r := by
  rw [barResolution_π_f_zero]
  refine (Representation.freeLift_single_single (Representation.trivial k E k) x e r
    fun _ => (1 : k)).trans ?_
  simp

end StableMappingClass
