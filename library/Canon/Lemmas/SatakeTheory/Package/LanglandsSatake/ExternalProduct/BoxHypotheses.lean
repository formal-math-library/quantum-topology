import Canon.ClassicalLanglands.TensorConnection
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.AffineSections
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Kunneth.BoxPairing

/-!
# External products as boxes with a fixed factor

A pairing with its arguments exchanged is a pairing. Hence the external product with a fixed
quasi-coherent module in either slot is a functor with a natural pairing, quasi-coherent on
quasi-coherent modules, and bijective from the tensor products of sections over products of affine
opens.

## Main results

* `LanglandsSatake.flipPairing`, `LanglandsSatake.bijective_pairingTensor_flipPairing`
* `LanglandsSatake.bijective_pairingTensor_externalPairing` and its variant in the second slot
* `LanglandsSatake.externalProduct_flip_map_externalPairing` and its variant in the second slot
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands ClassicalLanglands.SixOperations
  ClassicalLanglands.SixOperations.SheafRightQuotient

open scoped TensorProduct

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] sectionsAlgebra sectionsScalars

variable {k : Type u} [Field k] {X Z P : Over (Spec (CommRingCat.of k))}

/-- A presentation of a derivative restricts to a smaller open, with its two groups of terms in
the other order. -/
theorem representsDerivative_restrict_swap (E : SheafOfModules.{u} (differentialOperatorSheaf P))
    {O O' : P.left.Opens} (h : O' ≤ O) (z : DSections E O) {r s : ℕ} (a : Fin r → Γ(P.left, O))
    (b : Fin s → Γ(P.left, O)) (z' : Fin r → DSections E O) (w' : Fin s → DSections E O)
    (H : RepresentsDerivative E O z (Fin.append a b) (Fin.append z' w')) :
    RepresentsDerivative E O' (restrictDSection E h z)
      (Fin.append (fun j => restrictSections P h (b j)) fun i => restrictSections P h (a i))
      (Fin.append (fun j => restrictDSection E h (w' j)) fun i => restrictDSection E h (z' i)) := by
  intro T hT v hv
  have e : ∀ y, restrictDSection E hT (restrictDSection E h y) =
      restrictDSection E (hT.trans h) y := fun y => resHom_resHom E hT h y
  have e' : ∀ f, restrictSections P hT (restrictSections P h f) =
      restrictSections P (hT.trans h) f := fun f => restrictSections_restrictSections P _ _ f
  rw [e, H T (hT.trans h) v hv, Fin.sum_univ_add, Fin.sum_univ_add, add_comm]
  simp only [Fin.append_left, Fin.append_right, e, e']

variable {p : P ⟶ X} {q : P ⟶ Z} {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf Z)}
  {E : SheafOfModules.{u} (differentialOperatorSheaf P)}

/-- The pairing with its arguments exchanged. -/
def flipPairing (φ : DModulePairing p q M N E) : DModulePairing q p N M E where
  app V U := AddMonoidHom.mk'
    (fun n => (restrictDSection E (inf_comm _ _).le).comp ((φ.app U V).flip n))
    fun n n' => by
      ext m
      simp
  app_restrict {V V' U U'} h h' n m := by
    change restrictDSection E (inf_comm _ _).le (φ.app U' V' (restrictDSection M h' m)
      (restrictDSection N h n)) = restrictDSection E _ (restrictDSection E _ (φ.app U V m n))
    rw [φ.app_restrict]
    exact (resHom_resHom E _ _ _).trans (resHom_resHom E _ _ _).symm
  app_smul_left V U a n m := by
    change restrictDSection E (inf_comm _ _).le (φ.app U V m (functionSMul N a n)) =
      functionSMul E _ (restrictDSection E (inf_comm _ _).le (φ.app U V m n))
    rw [φ.app_smul_right, ConnectionAlong.restrictDSection_functionSMul]
    exact congrArg (fun f => functionSMul E f _) (restrictSections_restrictSections P _ _ _)
  app_smul_right V U a n m := by
    change restrictDSection E (inf_comm _ _).le (φ.app U V (functionSMul M a m) n) =
      functionSMul E _ (restrictDSection E (inf_comm _ _).le (φ.app U V m n))
    rw [φ.app_smul_left, ConnectionAlong.restrictDSection_functionSMul]
    exact congrArg (fun f => functionSMul E f _) (restrictSections_restrictSections P _ _ _)
  app_derivative V U n m r s a n' b m' hn hm := by
    have h := representsDerivative_restrict_swap E ((inf_comm _ _).le :
      q.left ⁻¹ᵁ V ⊓ p.left ⁻¹ᵁ U ≤ p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V) _ _ _ _ _
      (φ.app_derivative U V m n b m' a n' hm hn)
    simp only [restrictSections_restrictSections] at h
    exact h

theorem flipPairing_app (φ : DModulePairing p q M N E) (V : Z.left.Opens) (U : X.left.Opens)
    (n : DSections N V) (m : DSections M U) :
    (flipPairing φ).app V U n m = restrictDSection E (inf_comm _ _).le (φ.app U V m n) :=
  rfl

/-- Exchanging the arguments keeps bijectivity on sections. -/
theorem bijective_pairingTensor_flipPairing (φ : DModulePairing p q M N E) {U : X.left.Opens}
    {V : Z.left.Opens} (h : Function.Bijective (pairingTensor φ U V)) :
    Function.Bijective (pairingTensor (flipPairing φ) V U) := by
  let e := TensorProduct.comm k (N.val.obj (op V)) (M.val.obj (op U))
  have key : ∀ z, pairingTensor (flipPairing φ) V U z =
      restrictDSection E (inf_comm _ _).le (pairingTensor φ U V (e z)) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add z z' hz hz' => simp only [map_add, hz, hz']
    | tmul n m => rfl
  have hres : Function.Bijective (restrictDSection E ((inf_comm _ _).le :
      q.left ⁻¹ᵁ V ⊓ p.left ⁻¹ᵁ U ≤ p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V)) :=
    Function.bijective_iff_has_inverse.2 ⟨restrictDSection E (inf_comm _ _).le,
      fun z => (resHom_resHom E _ _ z).trans (resHom_self E _ z),
      fun z => (resHom_resHom E _ _ z).trans (resHom_self E _ z)⟩
  rw [show ⇑(pairingTensor (flipPairing φ) V U) =
    restrictDSection E (inf_comm _ _).le ∘ pairingTensor φ U V ∘ e from funext key]
  exact hres.comp (h.comp e.bijective)

section External

variable [CharZero k] [Smooth X.hom] [Smooth Z.hom]
  {C : SheafOfModules.{u} (differentialOperatorSheaf Z)}

attribute [local instance] smooth_prod

/-- The external pairing is bijective over products of affine opens. -/
theorem bijective_pairingTensor_externalPairing (hM : isQuasicoherentDModule X M)
    (hC : isQuasicoherentDModule Z C) {U : X.left.Opens} {V : Z.left.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) :
    Function.Bijective (pairingTensor (externalPairing X Z M C) U V) := by
  obtain ⟨e, he⟩ := exists_addEquiv_externalPairing X Z hM hC hU hV
  rw [show ⇑(pairingTensor (externalPairing X Z M C) U V) = ⇑e from funext fun z => ?_]
  · exact e.bijective
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add z z' hz hz' => simp only [map_add, hz, hz']
  | tmul m t => exact (he m t).symm

/-- The exchanged external pairing is bijective over products of affine opens. -/
theorem bijective_pairingTensor_flip_externalPairing (hM : isQuasicoherentDModule X M)
    (hC : isQuasicoherentDModule Z C) {U : X.left.Opens} {V : Z.left.Opens} (hU : IsAffineOpen U)
    (hV : IsAffineOpen V) :
    Function.Bijective (pairingTensor (flipPairing (externalPairing Z X C M)) U V) :=
  bijective_pairingTensor_flipPairing _ (bijective_pairingTensor_externalPairing hC hM hV hU)

/-- The box with a fixed second factor is natural on sections. -/
theorem externalProduct_flip_map_externalPairing
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)} (g : M ⟶ M') (U : X.left.Opens)
    (V : Z.left.Opens) (m : DSections M U) (t : DSections C V) :
    (((externalProduct X Z).flip.obj C).map g).val.app (op _)
        ((externalPairing X Z M C).app U V m t) =
      (externalPairing X Z M' C).app U V (g.val.app (op U) m) t :=
  externalProduct_map_app_externalPairing X Z g C U V m t

/-- The box with a fixed first factor is natural on sections, paired in the exchanged order. -/
theorem externalProduct_obj_map_flip_externalPairing
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)} (g : M ⟶ M') (U : X.left.Opens)
    (V : Z.left.Opens) (m : DSections M U) (t : DSections C V) :
    (((externalProduct Z X).obj C).map g).val.app (op _)
        ((flipPairing (externalPairing Z X C M)).app U V m t) =
      (flipPairing (externalPairing Z X C M')).app U V (g.val.app (op U) m) t := by
  have h := externalProduct_map_externalPairing (𝟙 C) g V U t m
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h
  refine (PresheafOfModules.naturality_apply (((externalProduct Z X).obj C).map g).val
    (homOfLE (inf_comm _ _).le).op ((externalPairing Z X C M).app V U t m)).trans ?_
  exact congrArg (restrictDSection _ (inf_comm _ _).le) h

end External

end SatakePackage.LanglandsSatake

end
