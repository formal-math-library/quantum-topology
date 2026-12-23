import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Colimits
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic

/-!
# Limits and subobjects of cocones of modules

An object with operators into which enough models map compatibly is a model, when the maps are
detected pointwise. So limits of models are those of the underlying objects, and a subobject
stable under the operators is a model.

## Main results

* `Canon.ModuleCocone.mem_essImage_of_jointlyEpi`: the criterion;
* `Canon.ModuleCocone.Models.createsLimit`: limits are created by the underlying object;
* `Canon.ModuleCocone.mem_essImage_of_mono`: stable subobjects of models are models.
-/

open CategoryTheory Limits MonoidalCategory Opposite

noncomputable section

namespace Canon.ModuleCocone

universe w v u uM t

attribute [local instance] ModuleActions.linearOpposite

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [Preadditive A] [Linear k A] [BraidedCategory A] [BalancedBraided A]
  [IsLocallyPresentable.{v} A] {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M}
  {e₁ : DiscEmbeddings o 1} [∀ r, PathConnectedSpace (DiscEmbeddings o r)]

omit [BalancedBraided A] [IsLocallyPresentable.{v} A]
  [∀ r, PathConnectedSpace (DiscEmbeddings o r)] in
/-- Isotopies of one disc act trivially on the unit in a natural object trivial on no entries. -/
theorem conjugate_unit_eq_id {X : OperatorObject k A o} (hX : X.IsNatural)
    (hzero : ∀ i : Operator o, i.arity = 0 → X.operation i = Iso.refl _)
    {x y : FundamentalGroupoid (DiscEmbeddings o 1)} (p : x ⟶ y) :
    conjugate _ (unitCanonical k A 0) (X.transport p) = 𝟙 _ := by
  have h := hX.unit_natural 0 p
  rw [show X.transport _ = 𝟙 _ from congrArg Iso.hom (hzero (.transport
      ((FundamentalGroupoid.map (DiscConfiguration.drop 0).precomp).map p)) rfl),
    show X.unit 0 x = Iso.refl _ from hzero _ rfl,
    show X.unit 0 y = Iso.refl _ from hzero _ rfl] at h
  erw [Category.id_comp, Category.id_comp] at h
  exact h.symm

variable [MonoidalPreadditive A] [MonoidalLinear k A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]

/-- An object with operators is a model if compatible maps to models are detected pointwise. -/
theorem mem_essImage_of_jointlyEpi {ι : Type t} (X : OperatorObject k A o)
    (Y : ι → OperatorObject k A o) (hY : ∀ j, (toOperatorObject k A e₁).essImage (Y j))
    (g : ∀ j, X ⟶ Y j)
    (H : ∀ r (Z : Fin r → A) (E : (ModuleCat.{v} k)ᵒᵖ)
      (u u' : ((DiscTuple.tensorYoneda k A r).obj (op X.obj)).obj Z ⟶ E),
      (∀ j, ((DiscTuple.tensorYoneda k A r).map (g j).1.op).app Z ≫ u =
        ((DiscTuple.tensorYoneda k A r).map (g j).1.op).app Z ≫ u') → u = u') :
    (toOperatorObject k A e₁).essImage X := by
  have hdet : ∀ (r : ℕ) {N : (Fin r → A) ⥤ (ModuleCat.{v} k)ᵒᵖ}
      {φ φ' : (DiscTuple.tensorYoneda k A r).obj (op X.obj) ⟶ N},
      (∀ j, (DiscTuple.tensorYoneda k A r).map (g j).1.op ≫ φ =
        (DiscTuple.tensorYoneda k A r).map (g j).1.op ≫ φ') → φ = φ' :=
    fun r _ φ φ' h => NatTrans.ext (funext fun Z => H r Z _ _ _ fun j => congr_app (h j) Z)
  have hzero : ∀ i : Operator o, i.arity = 0 → X.operation i = Iso.refl _ := fun i hi =>
    Iso.ext (hdet _ fun j => by
      rw [(g j).2 i, operation_eq_refl_of_mem (hY j) i hi]
      exact (Category.id_comp _).trans (Category.comp_id _).symm)
  have hX : X.IsNatural := isNatural_of_detect X Y
    (fun j r φ ψ => (DiscTuple.tensorYoneda k A r).map (g j).1.op ≫ φ =
      ψ ≫ (DiscTuple.tensorYoneda k A r).map (g j).1.op)
    (fun j => isNatural_of_mem (hY j)) (fun j r => by simp)
    (fun j r a a' b b' h h' => by
      rw [← Category.assoc, h, Category.assoc, h', ← Category.assoc])
    (fun j {r n} Q c a a' h => conjugate_naturality Q c _ h) (fun j i => (g j).2 i)
    (fun r a a' ψ h h' => hdet _ fun j => (h j).trans (h' j).symm) hzero
    fun _ _ _ _ {x y} p => hdet _ fun j => by
      rw [conjugate_naturality _ (unitCanonical k A 0) _ ((g j).2 (.transport p)),
        conjugate_unit_eq_id (isNatural_of_mem (hY j))
          (operation_eq_refl_of_mem (hY j)) p]
      exact (Category.id_comp _).trans (Category.comp_id _).symm
  choose σ hσ using hY
  let φ : ∀ j, (toOperatorObject k A e₁).obj (σ j) ≅ Y j := fun j => (hσ j).some
  let m : ∀ j, X ⟶ (toOperatorObject k A e₁).obj (σ j) := fun j => g j ≫ (φ j).inv
  have hm : ∀ (r : ℕ) (Z : Fin r → A) (E : (ModuleCat.{v} k)ᵒᵖ)
      (u u' : ((DiscTuple.tensorYoneda k A r).obj (op X.obj)).obj Z ⟶ E),
      (∀ j, ((DiscTuple.tensorYoneda k A r).map (m j).1.op).app Z ≫ u =
        ((DiscTuple.tensorYoneda k A r).map (m j).1.op).app Z ≫ u') → u = u' :=
    fun r Z E u u' h => H r Z E u u' fun j => by
      have : IsIso (φ j).inv.1 := Functor.map_isIso (OperatorObject.forget k A) (φ j).inv
      have h' := h j
      rw [show (m j).1.op = (φ j).inv.1.op ≫ (g j).1.op from rfl, Functor.map_comp,
        NatTrans.comp_app, Category.assoc, Category.assoc] at h'
      exact (cancel_epi (((DiscTuple.tensorYoneda k A r).map (φ j).inv.1.op).app Z)).1 h'
  have hm' : ∀ {r : ℕ} {N : (Fin r → A) ⥤ (ModuleCat.{v} k)ᵒᵖ}
      {a b : (DiscTuple.tensorYoneda k A r).obj (op X.obj) ⟶ N},
      (∀ j, (DiscTuple.tensorYoneda k A r).map (m j).1.op ≫ a =
        (DiscTuple.tensorYoneda k A r).map (m j).1.op ≫ b) → a = b :=
    fun h => NatTrans.ext (funext fun Z => hm _ Z _ _ _ fun j => congr_app (h j) Z)
  let f := fun j => OperatorObject.homFromCocone hX e₁ (m j)
  let τ : DiscCocone k A (ModuleCat.{v} k)ᵒᵖ o :=
    DiscCocone.ofJointlyEpi (OperatorObject.operations hX) (fun j => (σ j).unop.cocone)
      (OperatorObject.preservesColimits_operations hX) (OperatorObject.additive_operations hX)
      (OperatorObject.linear_operations hX) f fun r e Z E u u' h => hm r Z E u u' fun j =>
        (cancel_epi (((normalForm k A e₁ ⟨e⟩).app (σ j).unop).app Z).hom).1
          ((Category.assoc _ _ _).symm.trans ((h j).trans (Category.assoc _ _ _)))
  let T : (DiscCoconeCat k A (ModuleCat.{v} k)ᵒᵖ o)ᵒᵖ := op ⟨τ⟩
  let i : op X.obj ≅ (object k A e₁).obj T.unop :=
    (DiscTuple.tensorYoneda k A 1).preimageIso ((normalForm k A e₁ ⟨e₁⟩).app T.unop)
  have ht : ∀ j, ∃ t : (σ j).unop ⟶ T.unop,
      (object k A e₁).map t = (m j).1.op ≫ i.hom := fun j => by
    let t : (σ j).unop ⟶ T.unop :=
      ⟨(f j).app, (f j).relabel_comm, (f j).fuse_comm, (f j).unit_comm⟩
    refine ⟨t, (DiscTuple.tensorYoneda k A 1).map_injective ?_⟩
    have h := app_eq_normalForm e₁ t ⟨e₁⟩
    show _ = (DiscTuple.tensorYoneda k A 1).map (_ ≫ (DiscTuple.tensorYoneda k A 1).preimage
      ((normalForm k A e₁ ⟨e₁⟩).hom.app T.unop))
    erw [Functor.map_comp, Functor.map_preimage]
    refine (cancel_epi ((normalForm k A e₁ ⟨e₁⟩).app (σ j).unop).hom).1 ?_
    refine (((normalForm k A e₁ ⟨e₁⟩).app T.unop).eq_comp_inv.1
      (h.trans (Category.assoc _ _ _).symm)).symm.trans ?_
    exact Category.assoc _ _ _
  choose t ht using ht
  have hcomm : OperatorObject.Commutes (X := (toOperatorObject k A e₁).obj T) (Y := X)
      i.hom.unop := fun n => hm' fun j => by
    have h1 := (m j).2 n
    have h2 := (operation k A e₁ n).hom.naturality (t j)
    show (DiscTuple.tensorYoneda k A n.arity).map (m j).1.op ≫
        (DiscTuple.tensorYoneda k A n.arity).map i.hom ≫ _ =
      (DiscTuple.tensorYoneda k A n.arity).map (m j).1.op ≫ _ ≫
        (DiscTuple.tensorYoneda k A n.arity).map i.hom
    rw [reassoc_of% h1]
    have h3 : (DiscTuple.tensorYoneda k A n.arity).map (m j).1.op ≫
        (DiscTuple.tensorYoneda k A n.arity).map i.hom =
          (DiscTuple.tensorYoneda k A n.arity).map ((object k A e₁).map (t j)) :=
      ((DiscTuple.tensorYoneda k A n.arity).map_comp _ _).symm.trans
        (congrArg (DiscTuple.tensorYoneda k A n.arity).map (ht j).symm)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h3).trans
      (h2.trans (congrArg (_ ≫ ·) h3.symm)))
  have : IsIso ((OperatorObject.forget k A).map
      (⟨i.hom.unop, hcomm⟩ : (toOperatorObject k A e₁).obj T ⟶ X)) :=
    i.unop.isIso_hom
  exact ⟨T, ⟨@asIso _ _ _ _ (⟨i.hom.unop, hcomm⟩ : (toOperatorObject k A e₁).obj T ⟶ X)
    (isIso_of_reflects_iso _ (OperatorObject.forget k A))⟩⟩

omit [BraidedCategory A] [BalancedBraided A] [IsLocallyPresentable.{v} A] [MonoidalPreadditive A]
  [MonoidalLinear k A] [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)] in
instance preservesColimits_tensorYoneda_eval {r : ℕ} (Z : Fin r → A) :
    PreservesColimitsOfSize.{v, v}
      (DiscTuple.tensorYoneda k A r ⋙ (evaluation _ _).obj Z) :=
  let a := (DiscTuple.tensor A r).obj Z
  have : PreservesLimitsOfSize.{v, v}
      ((linearCoyoneda k A).obj (op a) ⋙ CategoryTheory.forget (ModuleCat.{v} k)) :=
    inferInstanceAs (PreservesLimitsOfSize.{v, v} (coyoneda.obj (op a)))
  have : ReflectsLimitsOfSize.{v, v} (CategoryTheory.forget (ModuleCat.{v} k)) :=
    reflectsLimits_of_reflectsIsomorphisms
  have : PreservesLimitsOfSize.{v, v} ((linearCoyoneda k A).obj (op a)) :=
    preservesLimits_of_reflects_of_preserves _ (CategoryTheory.forget (ModuleCat.{v} k))
  have : PreservesColimitsOfSize.{v, v} ((linearCoyoneda k A).obj (op a)).op :=
    preservesColimitsOfSize_op _
  preservesColimits_of_natIso (F := ((linearCoyoneda k A).obj (op a)).op)
    (NatIso.ofComponents (fun _ => Iso.refl _) fun _f =>
      (Category.comp_id _).trans (Category.id_comp _).symm)

omit [BraidedCategory A] [BalancedBraided A] [IsLocallyPresentable.{v} A] [MonoidalPreadditive A]
  [MonoidalLinear k A] [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)] in
instance preservesColimits_tensorYoneda (r : ℕ) :
    PreservesColimitsOfSize.{v, v} (DiscTuple.tensorYoneda k A r) :=
  preservesColimits_of_evaluation _ fun _ => inferInstance

/-- Limits of models are created by the underlying object. -/
@[instance_reducible]
def Models.createsLimit {J : Type v} [SmallCategory J] (K : J ⥤ Models k A e₁) :
    CreatesLimit K (Models.forget e₁) :=
  createsLimitOfReflectsIso fun c hc =>
    let F := fun r => isColimitOfPreserves (DiscTuple.tensorYoneda k A r) hc.op
    let θ : ∀ i : Operator o, (DiscTuple.tensorYoneda k A i.arity).obj (op c.pt) ≅
        (DiscTuple.tensorYoneda k A i.arity).obj (op c.pt) := fun i =>
      (F i.arity).coconePointsIsoOfNatIso (F i.arity)
        (NatIso.ofComponents (fun j => (K.obj j.unop).obj.operation i)
          fun f => (K.map f.unop).hom.2 i)
    have hθ : ∀ j, OperatorObject.Commutes (X := ⟨c.pt, θ⟩) (Y := (K.obj j).obj) (c.π.app j) :=
      fun j i => (F i.arity).fac _ (op j)
    let X : Models k A e₁ := ⟨⟨c.pt, θ⟩, mem_essImage_of_jointlyEpi _ _
      (fun j => (K.obj j).property) (fun j => ⟨c.π.app j, hθ j⟩) fun r Z E u u' h =>
        (isColimitOfPreserves ((evaluation _ _).obj Z) (F r)).hom_ext fun j => h j.unop⟩
    { liftedCone :=
        { pt := X
          π :=
            { app := fun j => ObjectProperty.homMk ⟨c.π.app j, hθ j⟩
              naturality := fun _ _ f => (Models.forget e₁).map_injective (c.π.naturality f) } }
      validLift := Cone.ext (Iso.refl _) fun _ => (Category.id_comp _).symm
      makesLimit :=
        { lift := fun s => ObjectProperty.homMk ⟨hc.lift ((Models.forget e₁).mapCone s), fun i =>
            (F i.arity).hom_ext fun j => by
              have h1 := hθ j.unop i
              have h2 := (s.π.app j.unop).hom.2 i
              show (DiscTuple.tensorYoneda k A i.arity).map (c.π.app j.unop).op ≫ _ =
                (DiscTuple.tensorYoneda k A i.arity).map (c.π.app j.unop).op ≫ _
              refine Eq.trans ?_ ((Category.assoc _ _ _).trans rfl)
              erw [h1]
              have h3 : (DiscTuple.tensorYoneda k A i.arity).map (c.π.app j.unop).op ≫
                  (DiscTuple.tensorYoneda k A i.arity).map
                      (hc.lift ((Models.forget e₁).mapCone s)).op =
                    (DiscTuple.tensorYoneda k A i.arity).map (s.π.app j.unop).hom.1.op :=
                ((DiscTuple.tensorYoneda k A i.arity).map_comp _ _).symm.trans
                  (congrArg (fun f => (DiscTuple.tensorYoneda k A i.arity).map f.op) (hc.fac _ _))
              exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h3).trans (h2.trans
                ((congrArg (_ ≫ ·) h3.symm).trans (Category.assoc _ _ _).symm)))⟩
          fac := fun s j => (Models.forget e₁).map_injective
            (hc.fac ((Models.forget e₁).mapCone s) j)
          uniq := fun s g w => (Models.forget e₁).map_injective
            (hc.uniq ((Models.forget e₁).mapCone s) _ fun j =>
              congrArg (Models.forget e₁).map (w j)) } }

/-- A subobject stable under the operators of a model is a model. -/
theorem mem_essImage_of_mono {X' X : OperatorObject k A o}
    (hX : (toOperatorObject k A e₁).essImage X) (f : X' ⟶ X) [Mono f.1] :
    (toOperatorObject k A e₁).essImage X' :=
  mem_essImage_of_jointlyEpi X' (fun _ : Unit => X) (fun _ => hX) (fun _ => f)
    fun _ _ _ _ _ h => (cancel_epi _).1 (h ())

end Canon.ModuleCocone

end
