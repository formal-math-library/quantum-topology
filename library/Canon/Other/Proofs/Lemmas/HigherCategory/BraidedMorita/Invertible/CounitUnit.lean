import Canon.Other.Proofs.Lemmas.Category.BalancedVectorSpaces.DeligneKelly
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.UnitRetract
import Canon.Other.Proofs.Lemmas.Category.DeligneKellyProduct.SimpleTensor
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.AlgebraMultifusion
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleActions
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.OppositeAdjoint.Counit

/-!
# The counit of a pairing over vector spaces reaches the unit

For a pairing of fusion algebras between vector spaces and `B` the composite `Q` is multifusion
with simple unit, the counit is a finite semisimple bimodule, and the unit of `Q` is a direct
summand of a value of a module functor from the counit to `Q`.

See more: Brochier, Jordan, Safronov, Snyder, *Invertible braided tensor categories*, Section 3.
-/

open CategoryTheory Limits MonoidalCategory
open scoped MonoidalLeftAction

namespace Canon

universe w

attribute [local instance] endofunctorMonoidalCategory MonoidalCategory.selfLeftAction

variable {k : Type w} [Field k]

/-- Vector spaces form a braided fusion category. -/
theorem BraidedTensorCat.vect_isBraidedFusion : (BraidedTensorCat.vect k).IsBraidedFusion :=
  ⟨{ toIsNormalMonoCategory := inferInstanceAs (IsNormalMonoCategory (ModuleCat.{w} k))
     toIsNormalEpiCategory := inferInstanceAs (IsNormalEpiCategory (ModuleCat.{w} k))
     hasFiniteProducts := inferInstanceAs (HasFiniteProducts (ModuleCat.{w} k))
     hasKernels := inferInstanceAs (HasKernels (ModuleCat.{w} k))
     hasCokernels := inferInstanceAs (HasCokernels (ModuleCat.{w} k)) },
    inferInstanceAs (IsIndFusionCategory k (ModuleCat.{w} k))⟩

variable [IsAlgClosed k] [CharZero k] {B : BraidedTensorCat.{w, w, w + 1} k}
  {C : CentralAlgebra (BraidedTensorCat.vect k) B} {D : CentralAlgebra B (BraidedTensorCat.vect k)}
  {Q : CentralAlgebra B B}

/-- The unit of a composite over vector spaces of algebras with simple units is simple. -/
theorem CentralAlgebraComposition.simple_unit_of_vect (γ : CentralAlgebraComposition D C Q)
    (hD : D.IsMultifusion) (hC : C.IsMultifusion) (hsD : Simple (𝟙_ D.carrier))
    (hsC : Simple (𝟙_ C.carrier)) : Simple (𝟙_ Q.carrier) := by
  obtain ⟨iQ, hQ'⟩ := γ.isMultifusion BraidedTensorCat.vect_isBraidedFusion hD hC
  obtain ⟨iC, hC'⟩ := hC
  obtain ⟨iD, hD'⟩ := hD
  let _ := iQ.abelian
  let _ := iC.abelian
  let _ := iD.abelian
  let _ : MonoidalRightAction (ModuleCat.{w} k) D.carrier :=
    restrictRightAction D.rightFunctor D.carrier
  let _ : MonoidalLeftAction (ModuleCat.{w} k) C.carrier :=
    restrictLeftAction C.leftFunctor C.carrier
  have hR : IsCocontinuousLinear k D.rightFunctor :=
    ⟨D.central.right_additive, D.central.right_linear, D.central.right_preservesColimits⟩
  have hL : IsCocontinuousLinear k C.leftFunctor :=
    ⟨C.central.left_additive, C.central.left_linear, C.central.left_preservesColimits⟩
  have h := γ.universal.isDeligneKellyProduct
    (fun d ↦ hR.comp (D.isCocontinuousLinear_tensorLeft d))
    (fun c ↦ hL.comp (C.isCocontinuousLinear_tensorRight c))
  have : IsIndFiniteSemisimple k D.carrier := hD'.toIsIndFiniteSemisimple
  have : IsIndFiniteSemisimple k C.carrier := hC'.toIsIndFiniteSemisimple
  have : IsIndFiniteSemisimple k Q.carrier := hQ'.toIsIndFiniteSemisimple
  have : Simple (γ.proj.obj (𝟙_ (D.carrier × C.carrier))) :=
    h.simple_obj (𝟙_ D.carrier) (𝟙_ C.carrier)
  exact Simple.of_iso (Functor.Monoidal.εIso γ.proj)

namespace CentralAlgebra.MopPairing

variable (h : MopPairing C D) {γ : CentralAlgebraComposition D C Q}
  (G : Q.carrier ⥤ (CocontinuousLinearFunctor k C.carrier C.carrier)ᴹᵒᵖ) [G.Monoidal]
  (α : γ.proj ⋙ G ≅ h.copairAction) [NatTrans.IsMonoidal α.hom]
  (hG : ∀ m, IsCocontinuousLinear k ((G ⋙ unmopFunctor _ ⋙ ObjectProperty.ι _).flip.obj m))

omit [IsAlgClosed k] [CharZero k] in
/-- The counit of a pairing with multifusion `C` is finite semisimple. -/
theorem isFiniteSemisimple_counit (hC : C.IsMultifusion) :
    (h.counit G α hG).IsFiniteSemisimple :=
  let ⟨iC, hC⟩ := hC
  ⟨iC, hC.toIsIndFiniteSemisimple⟩

/-- Over vector spaces the unit of the composite is a direct summand of a value of a module
functor from the counit to the composite. -/
theorem exists_retract_unit_counit (hC : C.IsMultifusion) (hD : D.IsMultifusion)
    (hsC : Simple (𝟙_ C.carrier)) (hsD : Simple (𝟙_ D.carrier)) :
    ∃ (φ : CocontinuousModuleFunctor k Q.carrier (h.counit G α hG).carrier Q.carrier)
      (m : (h.counit G α hG).carrier), Nonempty (Retract (𝟙_ Q.carrier) (φ.obj.functor.obj m)) := by
  have hsQ := γ.simple_unit_of_vect hD hC hsD hsC
  obtain ⟨iQ, hQ'⟩ := γ.isMultifusion BraidedTensorCat.vect_isBraidedFusion hD hC
  obtain ⟨iC, hC'⟩ := hC
  let _ := iQ.abelian
  let _ := iC.abelian
  let M := h.counit G α hG
  let : MonoidalLeftAction Q.carrier M.carrier := M.leftAction
  have iM : IsAbelianCategory M.carrier := iC
  let _ := iM.abelian
  have : IsIndFiniteSemisimple k M.carrier := hC'.toIsIndFiniteSemisimple
  have hl : ∀ m : M.carrier, IsCocontinuousLinear k
      (MonoidalLeftAction.actionRight Q.carrier m) := M.isCocontinuousLinear_left'
  let g : M.carrier := 𝟙_ C.carrier
  have : IsFinitelyPresentable.{w} g :=
    IsIndFiniteSemisimple.isFinitelyPresentable_unit k (C := C.carrier)
      (IsIndMultifusionCategory.preservesColimits_tensorLeft k)
      fun X hX ↦ (IsIndMultifusionCategory.hasDuals_of_compact (k := k) X hX).2
  have hg : ∀ e : 𝟙_ Q.carrier ⟶ 𝟙_ Q.carrier, e ⊵ₗ g = 0 → e = 0 := fun e he ↦ by
    obtain ⟨c, rfl⟩ := IsIndFiniteSemisimple.exists_smul_eq k (𝟙_ Q.carrier) e
    have := (hl g).additive
    have := (hl g).linear
    have h0 : c • 𝟙 g = 0 := by
      have h1 := (λₗ[Q.carrier] g).inv ≫= he =≫ (λₗ[Q.carrier] g).hom
      have h2 : (c • 𝟙 (𝟙_ Q.carrier)) ⊵ₗ g = c • 𝟙 _ :=
        ((MonoidalLeftAction.actionRight Q.carrier g).map_smul c _).trans
          (congrArg (c • ·) ((MonoidalLeftAction.actionRight Q.carrier g).map_id _))
      rw [h2] at h1
      simpa using h1
    rcases smul_eq_zero.1 h0 with hc | hc
    · rw [hc, zero_smul]
    · exact absurd hc (id_nonzero (𝟙_ C.carrier))
  exact CocontinuousModuleFunctor.exists_retract_unit (k := k) hl M.isCocontinuousLinear_left g hg

end CentralAlgebra.MopPairing

end Canon
