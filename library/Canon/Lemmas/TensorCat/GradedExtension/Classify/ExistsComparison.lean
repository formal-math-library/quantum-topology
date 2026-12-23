/-
Composites of categories identified with components of an extension, and their comparisons.
-/
import Canon.Lemmas.TensorCat.CompositePostcomp
import Canon.Lemmas.TensorCat.GradedExtension.Comparison
import Canon.Lemmas.TensorCat.GradedExtension.TensorUniversal
import Canon.Lemmas.TensorCat.Picard.EquivalenceProduct

/-!
# Existence of composites with comparisons

* `TensorCat.GradedExtension.componentFunctor_full`, `componentFunctor_essImage`: an equivalence
  with a component followed by the inclusion is fully faithful with that component as image.
* `TensorCat.GradedExtension.nonempty_comparison_of_isInduced`: a functor induced to the tensor
  product of components gives a comparison.
* `TensorCat.GradedExtension.exists_composite_comparison`: categories identified with the
  components of degree `g`, `h`, `g * h` have a composite with a comparison.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w t

namespace GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  {E : GradedExtension C G} {M N Q : FinBimodCat k C C} {g h m : G}

section Image

variable (F : M ⟶ E.component g) (hF : F.toFunctor.IsEquivalence)

include hF

theorem componentFunctor_full : (intoTotal (F ≫ E.componentIncl g)).Full := by
  have : (E.componentIncl g).toFunctor.Full := inferInstanceAs (E.grading.component g).ι.Full
  change (F.toFunctor ⋙ (E.componentIncl g).toFunctor).Full
  infer_instance

theorem componentFunctor_faithful : (intoTotal (F ≫ E.componentIncl g)).Faithful := by
  have : (E.componentIncl g).toFunctor.Faithful :=
    inferInstanceAs (E.grading.component g).ι.Faithful
  change (F.toFunctor ⋙ (E.componentIncl g).toFunctor).Faithful
  infer_instance

theorem componentFunctor_essImage (x : E.total.carrier) :
    E.grading.component g x ↔ (intoTotal (F ≫ E.componentIncl g)).essImage x := by
  constructor
  · intro hx
    exact ⟨F.toFunctor.objPreimage ⟨x, hx⟩,
      ⟨(E.componentIncl g).toFunctor.mapIso (F.toFunctor.objObjPreimageIso ⟨x, hx⟩)⟩⟩
  · rintro ⟨n, ⟨e⟩⟩
    have := E.grading.isClosedUnderIsomorphisms g
    exact (E.grading.component g).prop_of_iso e (F.toFunctor.obj n).property

end Image

/-- A functor induced to the tensor product of components gives a comparison. -/
theorem nonempty_comparison_of_isInduced (p : g * h = m) (F : M ⟶ E.component g)
    (F' : N ⟶ E.component h) (H : Q ⟶ E.component m) (c : FinBimodCat.Composite M N Q)
    (hc : c.IsInduced (E.tensorComposite p) F F' H) :
    Nonempty (Comparison c (F ≫ E.componentIncl g) (F' ≫ E.componentIncl h)
      (H ≫ E.componentIncl m)) := by
  obtain ⟨e, hn, hb, hl, hr⟩ := hc
  refine ⟨
    { iso := fun u v => (E.grading.component m).ι.mapIso (e u v)
      naturality_left := fun {u u'} f v => ?_
      naturality_right := fun u {v v'} f' => ?_
      balancing := fun u β v => ?_
      left := fun d u v => ?_
      right := fun u v d => ?_ }⟩
  · have h₁ : (H.toFunctor.map ((c.functor.functor.map f).app v ≫
        (c.functor.functor.obj u').map (𝟙 v))).hom ≫ (e u' v).hom.hom =
      (e u v).hom.hom ≫ (F.toFunctor.map f).hom ▷ (F'.toFunctor.obj v).obj ≫
        (F.toFunctor.obj u').obj ◁ (F'.toFunctor.map (𝟙 v)).hom := congrArg (·.hom) (hn f (𝟙 v))
    simp only [CategoryTheory.Functor.map_id, Category.comp_id] at h₁
    exact h₁.trans (congrArg (_ ≫ ·)
      ((congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id _ _)).trans (Category.comp_id _)))
  · have h₁ : (H.toFunctor.map ((c.functor.functor.map (𝟙 u)).app v ≫
        (c.functor.functor.obj u).map f')).hom ≫ (e u v').hom.hom =
      (e u v).hom.hom ≫ (F.toFunctor.map (𝟙 u)).hom ▷ (F'.toFunctor.obj v).obj ≫
        (F.toFunctor.obj u).obj ◁ (F'.toFunctor.map f').hom := congrArg (·.hom) (hn (𝟙 u) f')
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h₁
    exact h₁.trans (congrArg (_ ≫ ·)
      ((congrArg (· ≫ _) (MonoidalCategory.id_whiskerRight _ _)).trans (Category.id_comp _)))
  · refine Eq.trans ?_ ((congrArg (·.hom) (hb u β v)).trans ?_)
    · refine congrArg (fun t => _ ≫ _ ≫ t) ?_
      exact congrArg _ (Category.comp_id (δₗ F'.toFunctor β v).hom)
    · refine congrArg (fun t => (e (u ⊙ᵣ β) v).hom.hom ≫ t ≫ _) ?_
      exact congrArg (· ▷ (F'.toFunctor.obj v).obj) (Category.comp_id (δᵣ F.toFunctor u β).hom).symm
  · refine Eq.trans ?_ ((congrArg (·.hom) (hl d u v)).trans ?_)
    · refine congrArg (fun t => _ ≫ t ≫ _) ?_
      exact Category.comp_id _
    · refine congrArg (fun t => (e (d ⊙ₗ u) v).hom.hom ≫ t ≫ _) ?_
      exact congrArg (· ▷ (F'.toFunctor.obj v).obj) (Category.comp_id (δₗ F.toFunctor d u).hom).symm
  · refine Eq.trans ?_ ((congrArg (·.hom) (hr u v d)).trans ?_)
    · refine congrArg (fun t => _ ≫ t ≫ _) ?_
      exact Category.comp_id _
    · refine congrArg (fun t => (e u (v ⊙ᵣ d)).hom.hom ≫ t ≫ _) ?_
      exact congrArg ((F.toFunctor.obj u).obj ◁ ·) (Category.comp_id (δᵣ F'.toFunctor v d).hom).symm

/-- Categories identified with the components of degree `g`, `h` and `g * h` have a composite
with a comparison. -/
theorem exists_composite_comparison (p : g * h = m) (F : M ⟶ E.component g)
    (hF : F.toFunctor.IsEquivalence) (F' : N ⟶ E.component h) (hF' : F'.toFunctor.IsEquivalence)
    (H : Q ⟶ E.component m) (hH : H.toFunctor.IsEquivalence) :
    ∃ c : FinBimodCat.Composite M N Q, Nonempty (Comparison c (F ≫ E.componentIncl g)
      (F' ≫ E.componentIncl h) (H ≫ E.componentIncl m)) := by
  obtain ⟨P, ⟨c⟩⟩ := FinBimodCat.exists_composite M N
  obtain ⟨K, hK, hKe⟩ := c.exists_isInduced_isEquivalence (E.tensorComposite p) F F' hF hF'
  obtain ⟨J, ⟨η₁⟩, ⟨η₂⟩⟩ := FinBimodCat.exists_inverse_of_isEquivalence H hH
  have hJ : J.toFunctor.IsEquivalence := Functor.IsEquivalence.mk' H.toFunctor
    (FinBimodCat.toFunctorIso η₂).symm (FinBimodCat.toFunctorIso η₁)
  have hKJ : (K ≫ J).toFunctor.IsEquivalence := by
    change (K.toFunctor ⋙ J.toFunctor).IsEquivalence
    infer_instance
  have hK' : c.IsInduced (E.tensorComposite p) F F' ((K ≫ J) ≫ H) :=
    IsInducedFunctor.of_iso ((Bicategory.rightUnitor K).symm ≪≫
      Bicategory.whiskerLeftIso K η₂.symm ≪≫ (Bicategory.associator K J H).symm) hK
  refine ⟨c.postcomp (K ≫ J) hKJ, nonempty_comparison_of_isInduced p F F' H _ ?_⟩
  obtain ⟨e, hn, hb, hl, hr⟩ := hK'
  refine ⟨e, fun f f' => ?_, fun u β v => ?_, fun d u v => ?_, fun u v d => ?_⟩
  · refine Eq.trans ?_ (hn f f')
    refine congrArg (fun t => H.toFunctor.map t ≫ _) ?_
    exact (((K ≫ J).toFunctor).map_comp _ _).symm
  · exact hb u β v
  · refine Eq.trans ?_ (hl d u v)
    exact (congrArg (· ≫ _) (H.toFunctor.map_comp _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (fun t => _ ≫ t) (Category.assoc _ _ _).symm))
  · refine Eq.trans ?_ (hr u v d)
    exact (congrArg (· ≫ _) (H.toFunctor.map_comp _ _)).trans
      ((Category.assoc _ _ _).trans (congrArg (fun t => _ ≫ t) (Category.assoc _ _ _).symm))

end GradedExtension

end TensorCat

end
