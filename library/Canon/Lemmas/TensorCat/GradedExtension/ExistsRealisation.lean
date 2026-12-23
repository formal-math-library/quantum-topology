/-
Every extension realises some lift to the Brauer–Picard categorical group.
-/
import Canon.Lemmas.CategoricalGroup.Obstruction
import Canon.Lemmas.TensorCat.GradedExtension.Invertible
import Canon.Lemmas.TensorCat.Picard.EquivalenceProduct
import Canon.TensorCat.GradedExtension.Realisation

/-!
# The lift determined by an extension

In a presentation `S` of `BrPic(C)` the components of an extension are named by objects `x g`,
with equivalences `F g`, and the tensor product of the components names isomorphisms
`φ g h : x g ⊗ x h ≅ x (g * h)`.  As the associator of the extension is the associativity
equivalence, these form a monoidal functor, and the extension realises it.

* `TensorCat.GradedExtension.exists_realisation`: every extension determines a lift.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory IsCategoricalGroup

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v₁ u₁

namespace GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type w} [Group G]
variable {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
variable (S : BrauerPicardPresentation k C P) (E : GradedExtension C G) (x : G → P)
  (F : ∀ g, (brauerPicardClass k C).toBimod (S.obj (x g)) ⟶ E.component g)

/-- The morphisms `f : x g ⊗ x h ⟶ x m` name the tensor product of the components. -/
def NamesTensor {g h m : G} (p : g * h = m) (f : x g ⊗ x h ⟶ x m) : Prop :=
  (S.tensor (x g) (x h)).IsInduced (E.tensorComposite p) (F g) (F h) (S.map f ≫ F m)

theorem exists_namesTensor (hF : ∀ g, (F g).toFunctor.IsEquivalence) (g h : G) :
    ∃ f : x g ⊗ x h ⟶ x (g * h), E.NamesTensor S x F (rfl : g * h = g * h) f := by
  obtain ⟨H, hH, hHe⟩ := (S.tensor (x g) (x h)).exists_isInduced_isEquivalence
    (E.tensorComposite rfl) (F g) (F h) (hF g) (hF h)
  obtain ⟨J, ⟨η₁⟩, ⟨η₂⟩⟩ := FinBimodCat.exists_inverse_of_isEquivalence (F (g * h)) (hF _)
  have hJ : J.toFunctor.IsEquivalence := Functor.IsEquivalence.mk' (F (g * h)).toFunctor
    (FinBimodCat.toFunctorIso η₂).symm (FinBimodCat.toFunctorIso η₁)
  have hK : (H ≫ J).toFunctor.IsEquivalence := by
    change (H.toFunctor ⋙ J.toFunctor).IsEquivalence
    infer_instance
  obtain ⟨f, ⟨e⟩⟩ := S.map_surjective (H ≫ J) ⟨hK, hK⟩
  refine ⟨f, IsInducedFunctor.of_iso ?_ hH⟩
  exact (Bicategory.rightUnitor H).symm ≪≫ Bicategory.whiskerLeftIso H η₂.symm ≪≫
    (Bicategory.associator H J _).symm ≪≫ Bicategory.whiskerRightIso e.symm _

/-- Naming the tensor product is compatible with associativity. -/
theorem namesTensor_assoc (hF : ∀ g, (F g).toFunctor.IsEquivalence) {g h l a b m : G}
    {ha : g * h = a} {hb : h * l = b} {hl : a * l = m} {hr : g * b = m}
    {fa : x g ⊗ x h ⟶ x a} {fb : x h ⊗ x l ⟶ x b} {fl : x a ⊗ x l ⟶ x m}
    {fr : x g ⊗ x b ⟶ x m} (na : E.NamesTensor S x F ha fa) (nb : E.NamesTensor S x F hb fb)
    (nl : E.NamesTensor S x F hl fl) (nr : E.NamesTensor S x F hr fr) :
    (α_ (x g) (x h) (x l)).hom ≫ x g ◁ fb ≫ fr = fa ▷ x l ≫ fl := by
  obtain ⟨i₁⟩ := S.map_id (x l)
  obtain ⟨i₂⟩ := S.map_id (x g)
  have h₁ : (S.tensor (x g ⊗ x h) (x l)).IsInduced (E.tensorComposite hl) (S.map fa ≫ F a)
      (F l) (S.map (fa ⊗ₘ 𝟙 (x l)) ≫ (S.map fl ≫ F m)) :=
    IsInducedFunctor.congr (E.tensorComposite hl).isBimoduleBalanced (Iso.refl _)
      (Bicategory.whiskerRightIso i₁ _ ≪≫ Bicategory.leftUnitor _)
      (IsInducedFunctor.comp (S.map_tensor fa (𝟙 (x l))) nl)
  have h₂ : (S.tensor (x g) (x h ⊗ x l)).IsInduced (E.tensorComposite hr) (F g)
      (S.map fb ≫ F b) (S.map (𝟙 (x g) ⊗ₘ fb) ≫ (S.map fr ≫ F m)) :=
    IsInducedFunctor.congr (E.tensorComposite hr).isBimoduleBalanced
      (Bicategory.whiskerRightIso i₂ _ ≪≫ Bicategory.leftUnitor _) (Iso.refl _)
      (IsInducedFunctor.comp (S.map_tensor (𝟙 (x g)) fb) nr)
  obtain ⟨e⟩ := FinBimodCat.Composite.IsAssociator.nonempty_iso_comp
    (S.map_associator (x g) (x h) (x l)) (E.isAssociator_id ha hb hl hr) na h₁ nb h₂
  obtain ⟨c₁⟩ := S.map_comp (fa ⊗ₘ 𝟙 (x l)) fl
  obtain ⟨c₂⟩ := S.map_comp (α_ (x g) (x h) (x l)).hom ((𝟙 (x g) ⊗ₘ fb) ≫ fr)
  obtain ⟨c₃⟩ := S.map_comp (𝟙 (x g) ⊗ₘ fb) fr
  let u₁ : S.map ((fa ⊗ₘ 𝟙 (x l)) ≫ fl) ≫ F m ≅
      S.map (α_ (x g) (x h) (x l)).hom ≫ S.map (𝟙 (x g) ⊗ₘ fb) ≫ S.map fr ≫ F m :=
    Bicategory.whiskerRightIso c₁ _ ≪≫ Bicategory.associator _ _ _ ≪≫
      (Bicategory.rightUnitor _).symm ≪≫ e
  let u₂ : S.map ((α_ (x g) (x h) (x l)).hom ≫ (𝟙 (x g) ⊗ₘ fb) ≫ fr) ≫ F m ≅
      S.map (α_ (x g) (x h) (x l)).hom ≫ S.map (𝟙 (x g) ⊗ₘ fb) ≫ S.map fr ≫ F m :=
    Bicategory.whiskerRightIso (c₂ ≪≫ Bicategory.whiskerLeftIso _ c₃) _ ≪≫
      Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ (Bicategory.associator _ _ _)
  obtain ⟨J, ⟨η₁⟩, -⟩ := FinBimodCat.exists_inverse_of_isEquivalence (F m) (hF _)
  have key : (α_ (x g) (x h) (x l)).hom ≫ (𝟙 (x g) ⊗ₘ fb) ≫ fr = (fa ⊗ₘ 𝟙 (x l)) ≫ fl :=
    S.map_injective ⟨(Bicategory.rightUnitor _).symm ≪≫
      Bicategory.whiskerLeftIso _ η₁.symm ≪≫ (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (u₂ ≪≫ u₁.symm) J ≪≫ Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso _ η₁ ≪≫ Bicategory.rightUnitor _⟩
  simpa using key

/-- An extension with named components realises a monoidal functor naming the tensor product. -/
theorem nonempty_realisation (T : MonoidalFunctor (Discrete G) P)
    (Φ : ∀ g, (brauerPicardClass k C).toBimod (S.obj (T.obj ⟨g⟩)) ⟶ E.component g)
    (hΦ : ∀ g, (Φ g).toFunctor.IsEquivalence)
    (hT : ∀ g h : G, E.NamesTensor S (fun g => T.obj ⟨g⟩) Φ (rfl : g * h = g * h)
      (Functor.Monoidal.μIso T.toFunctor ⟨g⟩ ⟨h⟩).hom) :
    Nonempty (E.Realisation S T) := by
  have hincl : ∀ g, (E.componentIncl g).toFunctor.Full ∧ (E.componentIncl g).toFunctor.Faithful :=
    fun g => ⟨inferInstanceAs (E.grading.component g).ι.Full,
      inferInstanceAs (E.grading.component g).ι.Faithful⟩
  refine ⟨
    { comp := fun g => Φ g ≫ E.componentIncl g
      comp_full := fun g => ?_
      comp_faithful := fun g => ?_
      comp_essImage := fun g y => ?_
      exists_tensor := fun g h => ?_ }⟩
  · have := hΦ g
    have := (hincl g).1
    change ((Φ g).toFunctor ⋙ (E.componentIncl g).toFunctor).Full
    infer_instance
  · have := hΦ g
    have := (hincl g).2
    change ((Φ g).toFunctor ⋙ (E.componentIncl g).toFunctor).Faithful
    infer_instance
  · have := hΦ g
    constructor
    · intro hy
      exact ⟨(Φ g).toFunctor.objPreimage ⟨y, hy⟩,
        ⟨(E.componentIncl g).toFunctor.mapIso ((Φ g).toFunctor.objObjPreimageIso ⟨y, hy⟩)⟩⟩
    · rintro ⟨n, ⟨e⟩⟩
      have := E.grading.isClosedUnderIsomorphisms g
      exact (E.grading.component g).prop_of_iso e ((Φ g).toFunctor.obj n).property
  · obtain ⟨e, hn, hb, hl, hr⟩ := hT g h
    refine ⟨fun u v => (E.grading.component (g * h)).ι.mapIso (e u v), ?_, ?_, ?_, ?_⟩
    · intro u u' v v' f f'
      exact (congrArg (·.hom) (hn f f')).trans
        (congrArg ((e u v).hom.hom ≫ ·) (MonoidalCategory.tensorHom_def _ _).symm)
    · intro u β v
      refine Eq.trans ?_ ((congrArg (·.hom) (hb u β v)).trans ?_)
      · refine congrArg (fun t => _ ≫ _ ≫ t) ?_
        exact congrArg _ (Category.comp_id (δₗ (Φ h).toFunctor β v).hom)
      · refine congrArg (fun t => (e (u ⊙ᵣ β) v).hom.hom ≫ t ≫ _) ?_
        exact congrArg (· ▷ ((Φ h).toFunctor.obj v).obj)
          (Category.comp_id (δᵣ (Φ g).toFunctor u β).hom).symm
    · intro c u v
      refine Eq.trans ?_ ((congrArg (·.hom) (hl c u v)).trans ?_)
      · refine congrArg (fun t => _ ≫ t ≫ _) (congrArg (fun t => _ ≫ t) ?_)
        exact Category.comp_id _
      · refine congrArg (fun t => (e (c ⊙ₗ u) v).hom.hom ≫ t ≫ _) ?_
        exact congrArg (· ▷ ((Φ h).toFunctor.obj v).obj)
          (Category.comp_id (δₗ (Φ g).toFunctor c u).hom).symm
    · intro u v d
      refine Eq.trans ?_ ((congrArg (·.hom) (hr u v d)).trans ?_)
      · refine congrArg (fun t => _ ≫ t ≫ _) (congrArg (fun t => _ ≫ t) ?_)
        exact Category.comp_id _
      · refine congrArg (fun t => (e u (v ⊙ᵣ d)).hom.hom ≫ t ≫ _) ?_
        exact congrArg (((Φ g).toFunctor.obj u).obj ◁ ·)
          (Category.comp_id (δᵣ (Φ h).toFunctor v d).hom).symm

/-- Every extension determines a lift: it realises some monoidal functor to `BrPic(C)`. -/
theorem exists_realisation [IsCategoricalGroup P] :
    ∃ T : MonoidalFunctor (Discrete G) P, Nonempty (E.Realisation S T) := by
  have hex : ∀ g, ∃ (X : P)
      (F : (brauerPicardClass k C).toBimod (S.obj X) ⟶ E.component g),
        F.toFunctor.IsEquivalence := fun g => by
    obtain ⟨X, F, -, hF⟩ := S.exists_obj ⟨E.component g, E.isInvertible_component g⟩
    exact ⟨X, F, hF⟩
  choose x F hF using hex
  choose f hf using E.exists_namesTensor S x F hF
  let φ : ∀ g h, x g ⊗ x h ≅ x (g * h) := fun g h => asIso (f g h)
  have hφ : ∀ {g h m : G} (p : g * h = m), E.NamesTensor S x F p (compTo φ p) := fun {g h m} p => by
    subst p
    rw [compTo_rfl]
    exact hf g h
  have hd : ∀ g h l, discrepancy φ g h l = 1 := fun g h l =>
    discrepancy_eq φ rfl rfl rfl (mul_assoc g h l).symm (by
      rw [unitAct_one, Category.comp_id]
      exact E.namesTensor_assoc S x F hF (hφ _) (hφ _) (hφ _) (hφ _))
  exact ⟨monoidalFunctorOf φ hd, E.nonempty_realisation S (monoidalFunctorOf φ hd) F hF hf⟩

end GradedExtension

end TensorCat

end
