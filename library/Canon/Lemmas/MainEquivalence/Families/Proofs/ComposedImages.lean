import Canon.Lemmas.InfinityCat.CorrespondenceSimplex
import Canon.Lemmas.MainEquivalence.Families.Proofs.Comparisons

/-!
# Inverse images along composites of operations

Objects over operations have chosen images, and images of images are images.  So inverse images of
tuples of sheaves along maps of operations compose on the nose.

## Main results

* `SatakeTheory.MainEquivalence.ImagedObject.along_comp`: images of images.
* `SatakeTheory.MainEquivalence.pullImaged_comp`: inverse images along composites.
* `SatakeTheory.MainEquivalence.pullImaged_index`: inverse images keep the numbers of sheaves.
-/

universe u w

open CategoryTheory Limits Simplicial MonoidalCategory SSet InfinityCat DerivedGeometry
  LanglandsTheory.Sections SatakeTheory.CoarseFunctor
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.MainEquivalence

namespace ImagedObject

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] {p : C ⥤ B × A} {ρ σ τ : B}

/-- Objects with the same source and the same images are equal. -/
theorem eq_of_image {E E' : ImagedObject p ρ} (h : E.source = E'.source)
    (hi : ∀ i, E.image i = E'.image i) (ht : ∀ i, HEq (E.toImage i) (E'.toImage i)) : E = E' := by
  obtain ⟨s, m, t, _⟩ := E
  obtain ⟨s', m', t', _⟩ := E'
  obtain rfl : s = s' := h
  obtain rfl : m = m' := funext hi
  obtain rfl : t = t' := funext fun i => eq_of_heq (ht i)
  rfl

variable (hp : ∀ {a b : C} (φ : a ⟶ b), p.IsStronglyCocartesian (p.map φ) φ)

/-- Maps of images of one object are given by those of the objects under `ρ`. -/
theorem heq_imageFunctor_map {E : ImagedObject p ρ} {i j j' : Under ρ} (h : j = j') {f : i ⟶ j}
    {f' : i ⟶ j'} (hf : HEq f.right f'.right) :
    HEq ((imageFunctor p ρ hp).map ((f, 𝟙 E) : (i, E) ⟶ (j, E)))
      ((imageFunctor p ρ hp).map ((f', 𝟙 E) : (i, E) ⟶ (j', E))) := by
  subst h
  obtain rfl : f = f' := Under.UnderMorphism.ext (eq_of_heq hf)
  rfl

/-- The image of an image. -/
theorem along_obj_along_obj (u : ρ ⟶ σ) (v : σ ⟶ τ) (E : ImagedObject p ρ) :
    (along p hp v).obj ((along p hp u).obj E) = (along p hp (u ≫ v)).obj E := by
  have h := fun i => (Functor.congr_obj (Under.mapComp_eq u v) i).symm
  refine eq_of_image rfl (fun i => congrArg E.image (h i)) fun i => ?_
  let g : Under.mk v ⟶ (Under.map v).obj i := Under.homMk i.hom
  refine HEq.trans ?_ (heq_imageFunctor_map hp (h i) (f := (Under.map u).map g)
    (f' := (Under.homMk i.hom : Under.mk (u ≫ v) ⟶ (Under.map (u ≫ v)).obj i)) HEq.rfl)
  refine HEq.trans ?_ (Functor.hcongr_hom (along_imageFunctor p hp u) ((g, 𝟙 E) :
    (Under.mk v, E) ⟶ ((Under.map v).obj i, E)))
  exact heq_of_eq (congrArg (imageFunctor p σ hp).map (Prod.ext rfl ((along p hp u).map_id E).symm))

/-- **Images of images are images.** -/
theorem along_comp (u : ρ ⟶ σ) (v : σ ⟶ τ) :
    along p hp u ⋙ along p hp v = along p hp (u ≫ v) := by
  have key : ∀ {E₁ E₂ E₁' E₂' : ImagedObject p τ} (_ : E₁ = E₁') (_ : E₂ = E₂') {g : E₁ ⟶ E₂}
      {g' : E₁' ⟶ E₂'}, HEq g.hom g'.hom → HEq g g' := by
    rintro _ _ _ _ rfl rfl g g' h
    exact heq_of_eq (InducedCategory.hom_ext (eq_of_heq h))
  refine Functor.hext (along_obj_along_obj hp u v) fun E E' f => key (along_obj_along_obj hp u v E)
    (along_obj_along_obj hp u v E') (heq_of_eq (Functor.Fiber.hom_ext (eq_of_heq ?_)))
  refine (Functor.hcongr_hom (along_imageFunctor p hp u) ((𝟙 (Under.mk v), f) :
    (Under.mk v, E) ⟶ (Under.mk v, E'))).trans ?_
  exact heq_of_eq (congrArg (imageFunctor p ρ hp).map (Prod.ext ((Under.map u).map_id _) rfl))

end ImagedObject

/-- Inverse images of families on correspondences compose. -/
theorem pullback_comp_pullback {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}}
    {B E W W' W'' : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
    {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ B} {ω'' : W'' ⟶ nerve (Operation π)} {β'' : W'' ⟶ B}
    (p : E ⟶ B ⊗ NFin.{w}) {g : W' ⟶ W} {g' : W'' ⟶ W'} {g'' : W'' ⟶ W} (e : g' ≫ g = g'')
    (hω : g ≫ ω = ω') (hβ : g ≫ β = β') (hω' : g' ≫ ω' = ω'') (hβ' : g' ≫ β' = β'')
    (hω'' : g'' ≫ ω = ω'') (hβ'' : g'' ≫ β = β'') :
    correspondenceFamily.pullback p g hω hβ ≫ correspondenceFamily.pullback p g' hω' hβ' =
      correspondenceFamily.pullback p g'' hω'' hβ'' := by
  subst e
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine CorrespondenceSimplex.mk_congr ?_ _ _
  have hx : partPoints.map g' hω' x.1 ≫ partPoints.map g hω x.1 =
      partPoints.map (g' ≫ g) hω'' x.1 :=
    pullback.hom_ext
      (by simp only [partPoints.map, Category.assoc, pullback.lift_fst])
      (by simp only [partPoints.map, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc])
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ x.2.1) hx)

variable {k : Type u} [CommRing k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {Q : Type (u + 1)} [Category.{u} Q] {q : Q ⥤ Operation π × CommAlgCat.{u} k}
  {hlift : ∀ (a : Q) {d : Operation π × CommAlgCat.{u} k} (f : q.obj a ⟶ d),
    ∃ (b : Q) (φ : a ⟶ b), q.IsHomLift f φ}
  {hfac : ∀ {a b c : Q} (φ : a ⟶ b) (g : a ⟶ c) (w : q.obj b ⟶ q.obj c),
    q.map φ ≫ w = q.map g → ∃! χ : b ⟶ c, q.map χ = w ∧ φ ≫ χ = g}
  {ρ σ τ : Operation π}

/-- Images along composites of operations. -/
theorem imagedAlong_comp (u : ρ ⟶ σ) (v : σ ⟶ τ) :
    (imagedAlong (u ≫ v) : (imagedPrestack q hlift hfac ρ).toBasedCategory ⥤ᵇ _) =
      (imagedAlong u).comp (imagedAlong v) := by
  have key : ∀ {X Y : BasedCategory (CommAlgCat.{u} k)} {F G : X ⥤ᵇ Y},
      F.toFunctor = G.toFunctor → F = G := by
    rintro _ _ ⟨_, _⟩ ⟨_, _⟩ rfl
    rfl
  exact key (ImagedObject.along_comp (isStronglyCocartesian_of_factors q hfac) u v).symm

/-- **Inverse images along composites of operations.** -/
theorem pullImaged_comp (u : ρ ⟶ σ) (v : σ ⟶ τ) :
    pullImaged (hlift := hlift) (hfac := hfac) (u ≫ v) = pullImaged v ⋙ pullImaged u := by
  have h : Prestack.dgPointsMap (ClassicalPrestack.deRhamMap
      (imagedAlong (hlift := hlift) (hfac := hfac) (u ≫ v))) =
        Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (imagedAlong u)) ≫
          Prestack.dgPointsMap (ClassicalPrestack.deRhamMap (imagedAlong v)) :=
    (congrArg (fun F => Prestack.dgPointsMap (ClassicalPrestack.deRhamMap F))
      (imagedAlong_comp u v)).trans (Prestack.dgPointsMap_comp
        (ClassicalPrestack.deRhamMap (imagedAlong u)) (ClassicalPrestack.deRhamMap (imagedAlong v)))
  refine Eq.trans (congrArg mapHo (Eq.symm ?_)) (SegalFibration.mapHo_comp _ _)
  exact pullback_comp_pullback (moduleFamilyProj k)
    ((MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans (congrArg (_ ◁ ·) h.symm)) _ _ _ _ _ _

/-- Inverse images keep the numbers of sheaves. -/
theorem pullImaged_index (u : ρ ⟶ σ) :
    pullImaged u ⋙ imagedIndex hlift hfac ρ = imagedIndex hlift hfac σ :=
  (SegalFibration.mapHo_comp_indexFunctor (constantFamily.proj _ (moduleFamilyProj k)) _).trans
    (congrArg indexFunctor (correspondenceFamily.pullback_proj _ _ _ _))

end SatakeTheory.MainEquivalence

end
