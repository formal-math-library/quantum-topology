import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Identity
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.VectorSpaces
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.EndofunctorRetract
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Invertible.EndomorphismAction
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Product

/-!
# The right action of the unit bimodule on compact objects

The unit bimodule of a pairing is the algebra `C` with a composite acting from both sides. If the
composite is fully faithful as endofunctors on compact objects then its action is bijective onto
transformations of the translations. Over vector spaces, if `C` is fusion, every compact-preserving
module endofunctor of it is a direct summand of a translation: it is one of a multiplication by a
compact object.

See more: Brochier, Jordan, Safronov, Snyder, *Invertible braided tensor categories*.
-/

open CategoryTheory Limits MonoidalCategory MonoidalLeftAction MonoidalRightAction

namespace Canon.CentralAlgebra.MopPairing

universe w

attribute [local instance] endofunctorMonoidalCategory Cardinal.fact_isRegular_aleph0

variable {k : Type w} [Field k]

section

variable {E B : BraidedTensorCat.{w, w, w + 1} k}
  {C : CentralAlgebra E B} {D : CentralAlgebra B E} (h : MopPairing C D) {Y : CentralAlgebra E E}
  {γ : CentralAlgebraComposition C D Y}
  (G : Y.carrier ⥤ CocontinuousLinearFunctor k C.carrier C.carrier) [G.Monoidal]
  (α : γ.proj ⋙ G ≅ h.pairAction) [NatTrans.IsMonoidal α.hom]
  (hG : ∀ m, IsCocontinuousLinear k ((rightEndofunctor G).flip.obj m))

/-- The right actions of the unit bimodule preserve colimits. -/
theorem preservesColimits_unit (d : Y.carrier) : PreservesColimitsOfSize.{w, w}
    (MonoidalRightAction.actionRight (h.unit G α hG).carrier d) :=
  (h.unit G α hG).preservesColimits_right d

/-- Where the composite is bijective on morphisms onto endofunctors, each transformation of the
translations of the unit bimodule is the action of exactly one morphism. -/
theorem existsUnique_actionHomRight_unit {d d' : Y.carrier}
    (hb : Function.Bijective fun g : d ⟶ d' ↦ (rightEndofunctor G).map g)
    (φ : MonoidalRightAction.actionRight (h.unit G α hG).carrier d ⟶
      MonoidalRightAction.actionRight (h.unit G α hG).carrier d') :
    ∃! g : d ⟶ d', ∀ m, φ.app m = m ⊴ᵣ g := by
  obtain ⟨g, hg⟩ := hb.2
    { app := fun m ↦ φ.app m, naturality := fun _ _ t ↦ φ.naturality t }
  exact ⟨g, fun m ↦ (congr_app hg m).symm, fun g' hg' ↦
    hb.1 (NatTrans.ext (funext fun m ↦ (hg' m).symm.trans (congr_app hg m).symm))⟩

end

variable [IsAlgClosed k] {B : BraidedTensorCat.{w, w, w + 1} k}
  {C : CentralAlgebra (BraidedTensorCat.vect k) B} {D : CentralAlgebra B (BraidedTensorCat.vect k)}
  (h : MopPairing C D) {Y : CentralAlgebra (BraidedTensorCat.vect k) (BraidedTensorCat.vect k)}
  {γ : CentralAlgebraComposition C D Y}
  (G : Y.carrier ⥤ CocontinuousLinearFunctor k C.carrier C.carrier) [G.Monoidal]
  (α : γ.proj ⋙ G ≅ h.pairAction) [NatTrans.IsMonoidal α.hom]
  (hG : ∀ m, IsCocontinuousLinear k ((rightEndofunctor G).flip.obj m))

/-- Over vector spaces, for a fusion `C` each compact-preserving module endofunctor of the unit
bimodule is a direct summand of a translation. -/
theorem exists_retract_actionObj_unit (hC : C.IsMultifusion) (hs : Simple (𝟙_ C.carrier))
    (F : CocontinuousModuleFunctor k (CentralAlgebra.id (BraidedTensorCat.vect k)).carrier
      (h.unit G α hG).carrier (h.unit G α hG).carrier)
    (hF : IsCompactPreserving F.obj.functor) :
    haveI := h.preservesColimits_unit G α hG
    ∃ d : Y.carrier, Nonempty (Retract F (d ⊙ₗ CocontinuousModuleFunctor.idObj k
      (CentralAlgebra.id (BraidedTensorCat.vect k)).carrier (h.unit G α hG).carrier)) := by
  have := h.preservesColimits_unit G α hG
  obtain ⟨iC, hC'⟩ := hC
  let _ := iC.abelian
  have : IsIndFusionCategory k C.carrier :=
    { hC' with
      simple_unit := hs
      end_unit := fun f ↦ IsIndFiniteSemisimple.exists_smul_eq k (𝟙_ C.carrier) f }
  let F₀ : C.carrier ⥤ C.carrier := F.obj.functor
  have hF₀ : IsCocontinuousLinear k F₀ := F.isCocontinuousLinear
  obtain ⟨x, hx, ⟨r⟩⟩ := IsIndFusionCategory.exists_retract_tensorRight (M := C.carrier) k
    F₀ hF₀ hF
  let d := γ.proj.obj (x, 𝟙_ D.carrier)
  let F' := d ⊙ₗ CocontinuousModuleFunctor.idObj k
    (CentralAlgebra.id (BraidedTensorCat.vect k)).carrier (h.unit G α hG).carrier
  let t : C.carrier ⥤ C.carrier := tensorRight x
  let e : F'.obj.functor ≅ t := NatIso.ofComponents
    (fun m ↦ ((ObjectProperty.ι _).mapIso (α.app (x, 𝟙_ D.carrier))).app m ≪≫
      (h.pairActionTensorRight x).app m)
    fun {m m'} f ↦
      (((ObjectProperty.ι _).mapIso (α.app (x, 𝟙_ D.carrier))) ≪≫
        h.pairActionTensorRight x).hom.naturality f
  have hl : ∀ l : (h.unit G α hG).carrier, IsCocontinuousLinear k
      (MonoidalLeftAction.actionRight (CentralAlgebra.id (BraidedTensorCat.vect k)).carrier l) :=
    fun l ↦ IsCocontinuousLinear.comp
      (⟨C.central.left_additive, C.central.left_linear, C.central.left_preservesColimits⟩ :
        IsCocontinuousLinear k C.leftFunctor)
      (C.toTensorCat.isCocontinuousLinear_tensorRight l)
  let _ : MonoidalLeftAction (ModuleCat.{w} k) (h.unit G α hG).carrier :=
    (h.unit G α hG).leftAction
  let i : F ⟶ F' := CocontinuousModuleFunctor.homMk (r.i ≫ e.inv)
    (CocontinuousModuleFunctor.app_μₗ_of_moduleCat hl F F' _)
  let p : F' ⟶ F := CocontinuousModuleFunctor.homMk (e.hom ≫ r.r)
    (CocontinuousModuleFunctor.app_μₗ_of_moduleCat hl F' F _)
  refine ⟨d, ⟨⟨i, p, CocontinuousModuleFunctor.hom_ext fun m ↦ ?_⟩⟩⟩
  have key : (r.i ≫ e.inv) ≫ e.hom ≫ r.r = 𝟙 F₀ :=
    (Category.assoc _ _ _).trans ((congrArg (r.i ≫ ·) (e.inv_hom_id_assoc r.r)).trans r.retract)
  exact congr_app key m

end Canon.CentralAlgebra.MopPairing
