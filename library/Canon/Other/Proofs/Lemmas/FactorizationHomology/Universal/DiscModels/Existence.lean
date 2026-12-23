import Canon.Other.Proofs.Lemmas.Category.Monad.MonadicPresentable
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Adjoint
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Colimits
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Criterion.Evaluation
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Criterion.Universal
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Linear

/-!
# A universal cocone from the models

On a surface whose spaces of discs are path connected, with compact objects having duals, the
algebras of the monad of the models form a presentable linear category with a universal cocone,
whose value at the disc has a cocontinuous conservative right adjoint.

## Main results

* `Canon.ModuleCocone.exists_isUniversal_adjunction`
-/

open CategoryTheory Limits MonoidalCategory Opposite

noncomputable section

namespace Canon.ModuleCocone

universe w v u uM uE

attribute [local instance] ModuleActions.linearOpposite InternalEnd.algebraLinear

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A]
  [IsLocallyPresentable.{v} A] {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M}
  {e₁ : DiscEmbeddings o 1}

section

variable {E : Type uE} [Category.{v} E] [Preadditive E] [Linear k E] {G : E ⥤ A}
  (K : E ⥤ (DiscCoconeCat k A (ModuleCat.{v} k)ᵒᵖ o)ᵒᵖ)
  (N : K ⋙ (object k A e₁).leftOp ≅ G)

omit [BraidedCategory A] [BalancedBraided A] [IsLocallyPresentable.{v} A] [MonoidalCategory A] in
/-- Maps out of the values of a linear left adjoint, as maps into those of the right one. -/
def homIntoAdjunctionIso {F : A ⥤ E} (adj : F ⊣ G) [G.Additive] [G.Linear k] (a : A) :
    (DiscCocone.homInto k E).obj (F.obj a) ≅
      G.op ⋙ linearYonedaOp k A ⋙ (evaluation A _).obj a :=
  NatIso.ofComponents
    (fun y => (LinearEquiv.toModuleIso (R := k) (X₁ := (a ⟶ G.obj y.unop))
      (X₂ := (F.obj a ⟶ y.unop))
      { toFun := (adj.homEquiv a y.unop).symm
        invFun := adj.homEquiv a y.unop
        left_inv := Equiv.apply_symm_apply _
        right_inv := Equiv.symm_apply_apply _
        map_add' := fun f g => (adj.homEquiv a y.unop).injective (by
          rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit, Functor.map_add,
            Preadditive.comp_add, ← Adjunction.homEquiv_unit, ← Adjunction.homEquiv_unit,
            Equiv.apply_symm_apply, Equiv.apply_symm_apply])
        map_smul' := fun c f => (adj.homEquiv a y.unop).injective (by
          rw [Equiv.apply_symm_apply, RingHom.id_apply, Adjunction.homEquiv_unit,
            Functor.map_smul, Linear.comp_smul, ← Adjunction.homEquiv_unit,
            Equiv.apply_symm_apply]) }).op)
    fun {y y'} g => Quiver.Hom.unop_inj (ModuleCat.hom_ext (LinearMap.ext fun h =>
      (adj.homEquiv_naturality_right_symm h g.unop).symm))

variable [∀ r, PathConnectedSpace (DiscEmbeddings o r)]

include N in
/-- The values are represented by the images of tensor products under a left adjoint. -/
theorem mem_essImage_homInto {F : A ⥤ E} (adj : F ⊣ G) [G.Additive] [G.Linear k] (r : ℕ)
    (e : DiscEmbeddings o r) (X : Fin r → A) :
    (DiscCocone.homInto k E).essImage ((DiscCocone.ofDiagram K.leftOp).value.obj e X) :=
  ⟨F.obj ((DiscTuple.tensor A r).obj X), ⟨homIntoAdjunctionIso adj _ ≪≫
    Functor.isoWhiskerRight (NatIso.op N)
      (linearYonedaOp k A ⋙ (evaluation A _).obj ((DiscTuple.tensor A r).obj X)) ≪≫
    Functor.isoWhiskerLeft K.leftOp
      (Functor.isoWhiskerRight (normalForm k A e₁ ⟨e⟩).symm ((evaluation _ _).obj X))⟩⟩

variable {K} {σ : DiscCocone k A E o} (i : DiscCocone.homModel k σ ≅ K)

omit [∀ r, PathConnectedSpace (DiscEmbeddings o r)] in
/-- Maps out of the value at the disc are maps into the underlying object. -/
def oneDiscHomEquiv :
    (DiscCocone.homModel k σ).leftOp ⋙ valueOne k A e₁ ≅ G.op ⋙ linearYonedaOp k A :=
  Functor.isoWhiskerRight (Functor.isoWhiskerRight (NatIso.op i).symm (unopUnop _))
      (valueOne k A e₁) ≪≫
    Functor.isoWhiskerLeft K.leftOp (objectIso k A e₁).symm ≪≫
    Functor.isoWhiskerRight (show K.leftOp ⋙ object k A e₁ ≅ G.op from (NatIso.op N).symm)
      (linearYonedaOp k A)

omit [∀ r, PathConnectedSpace (DiscEmbeddings o r)] in
include N i in
/-- The underlying object is right adjoint to the value at the disc. -/
theorem nonempty_oneDisc_adjunction : Nonempty (σ.oneDisc e₁ ⊣ G) :=
  ⟨Adjunction.mkOfHomEquiv
    { homEquiv := fun a y =>
        (((oneDiscHomEquiv N i).app (op y)).app a).unop.toLinearEquiv.symm.toEquiv
      homEquiv_naturality_left_symm := fun {_ _ y} f g =>
        congrArg (fun t : (_ : (ModuleCat.{v} k)ᵒᵖ) ⟶ _ => t.unop.hom g)
          (((oneDiscHomEquiv N i).hom.app (op y)).naturality f).symm
      homEquiv_naturality_right := fun {a _ _} f g =>
        congrArg (fun t : (_ : (ModuleCat.{v} k)ᵒᵖ) ⟶ _ => t.unop.hom f)
          (NatTrans.congr_app ((oneDiscHomEquiv N i).inv.naturality g.op) a).symm }⟩

end

section

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [Abelian A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [BraidedCategory A]
  [BalancedBraided A] [IsLocallyFinitelyPresentable.{v} A] [IsLocallyPresentable.{v} A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]
  {M : Type} [TopologicalSpace M] {o : SurfaceOrientation M}
  [∀ r, PathConnectedSpace (DiscEmbeddings o r)]

/-- On a surface with a way of pushing off, whose spaces of discs are path connected, there is a
universal cocone in an abelian presentable linear category whose value at a given disc has a
cocontinuous conservative right adjoint. -/
theorem exists_isUniversal_adjunction (hunit : IsFinitelyPresentable.{v} (𝟙_ A))
    (hcompact : ∀ X Y : A, IsFinitelyPresentable.{v} X → IsFinitelyPresentable.{v} Y →
      IsFinitelyPresentable.{v} (X ⊗ Y))
    (hrigid : ∀ X : A, IsFinitelyPresentable.{v} X → Nonempty (HasRightDual X))
    (P : PushOffDisc o) (e₁ : DiscEmbeddings o 1) :
    ∃ (E : Type (max u v)) (_ : Category.{v} E) (_ : Abelian E) (_ : Linear k E)
      (_ : IsLocallyPresentable.{v} E)
      (σ : DiscCocone k A ({ carrier := E } : PresentableLinearCategory.{w, v, max u v} k) o)
      (G : E ⥤ A) (_ : σ.oneDisc e₁ ⊣ G),
      σ.IsUniversal ∧ PreservesColimitsOfSize.{v, v} G ∧ G.ReflectsIsomorphisms := by
  have : HasColimitsOfSize.{v, v} A := hasColimitsOfSize_of_isLocallyPresentable A
  have : ∀ X : A, PreservesColimitsOfSize.{v, v} (tensorRight X) := fun X =>
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)
  let U := Models.forget (k := k) (A := A) e₁
  let : CreatesColimitsOfSize.{v, v} U :=
    { CreatesColimitsOfShape := ⟨fun {K} => Models.createsColimit hunit hcompact hrigid P K⟩ }
  have : HasColimitsOfSize.{v, v} (Models k A e₁) :=
    hasColimits_of_hasColimits_createsColimits U
  have hpres : PreservesColimitsOfSize.{v, v} U := inferInstance
  have : U.ReflectsIsomorphisms := inferInstance
  obtain ⟨F, ⟨adj⟩⟩ :=
    (Models.forget_isRightAdjoint (k := k) e₁ hunit hcompact).exists_leftAdjoint
  let T := adj.toMonad
  have : (T : A ⥤ A).Additive := additive_toMonad adj
  have : (T : A ⥤ A).Linear k := linear_toMonad adj
  have : PreservesColimitsOfSize.{v, v} (T : A ⥤ A) := preservesColimits_toMonad adj
  have : PreservesColimitsOfSize.{0, 0} (T : A ⥤ A) :=
    preservesSmallestColimits_of_preservesColimits _
  let : Abelian T.Algebra := algebraAbelian T
  have := isLocallyPresentable_algebra T
  let C := (toOperatorObject k A e₁).toEssImage
  have : C.IsEquivalence := { }
  let K : T.Algebra ⥤ (DiscCoconeCat k A (ModuleCat.{v} k)ᵒᵖ o)ᵒᵖ :=
    (monadicEquivalence adj).inverse ⋙ C.inv
  let N : K ⋙ (object k A e₁).leftOp ≅ T.forget :=
    Functor.isoWhiskerLeft (monadicEquivalence adj).inverse
        (Functor.isoWhiskerRight C.asEquivalence.counitIso U) ≪≫
      Functor.isoWhiskerLeft (monadicEquivalence adj).inverse (monadicEquivalenceForget adj).symm ≪≫
      Functor.isoWhiskerRight (monadicEquivalence adj).counitIso T.forget
  have := forget_linear T k
  obtain ⟨σ, ⟨i⟩⟩ := DiscCocone.exists_homModel_iso K fun r e X =>
    mem_essImage_homInto (G := T.forget) K N T.adj r e X
  obtain ⟨adj₁⟩ := nonempty_oneDisc_adjunction (G := T.forget) N i
  let σ' : DiscCocone k A ({ carrier := T.Algebra } : PresentableLinearCategory.{w, v, max u v} k)
    o := σ
  have : (DiscCocone.homModel k σ').IsEquivalence := Functor.isEquivalence_of_iso i.symm
  let : MonadicRightAdjoint T.forget := inferInstance
  exact ⟨T.Algebra, inferInstance, inferInstance, inferInstance, inferInstance, σ', T.forget, adj₁,
    DiscCocone.isUniversal_of_homModel (σ := σ') (G := T.forget) e₁ adj₁,
    inferInstance, inferInstance⟩

end

end Canon.ModuleCocone

end
