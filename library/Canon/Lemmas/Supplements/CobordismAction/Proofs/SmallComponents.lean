import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Generated
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.EquivalenceCategories
import Canon.Lemmas.FoundationalLemmas.Cofinal.WeakEquivalence
import Canon.Lemmas.HigherCat.LevelwiseAdjoints
import Canon.Lemmas.HigherCat.StrictModel
import Canon.Lemmas.Supplements.CobordismAction.ComponentEquivalence
import Canon.Lemmas.Supplements.CobordismAction.Proofs.SmallSubdiagrams
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Nerve.CostructuredArrows
import Canon.Lemmas.SatakeTheory.RankOne.InfinityCat.Proofs.FilteredCommasCofinal
import Mathlib.CategoryTheory.Limits.IsConnected

/-!
# Small models of the components of a category of equivalences

The diagrams of Kan complexes on a countable category with a property that is invariant under
levelwise weak equivalences form a large category with these equivalences as arrows.  Each
component of its nerve is equivalent to the nerve of a small category: that of the diagrams of the
component with a bounded number of simplices.

## Main results

* `Supplements.exists_small_component`: for diagrams on a countable category.
* `Supplements.exists_small_nerve`: for rigid braided monoidal (∞,1)-categories.
-/

universe u v w

open CategoryTheory Simplicial Opposite HigherCat CobordismLurie CobordismLurie.AnyUniverse Cardinal
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace Supplements

/-- If any two arrows from values of a fully faithful functor to an object factor through a
monomorphism from a value, the arrows from values to the object form a filtered category. -/
theorem isFiltered_costructuredArrow_of_mono {U : Type u} {E : Type v} [Category.{w} U]
    [Category.{w} E] (J : U ⥤ E) [J.Full] [J.Faithful] {s₀ : U} {Y : E} (i₀ : J.obj s₀ ⟶ Y)
    (h : ∀ a b : CostructuredArrow J Y, ∃ (s : U) (i : J.obj s ⟶ Y),
      Mono i ∧ (∃ f, f ≫ i = a.hom) ∧ ∃ g, g ≫ i = b.hom) :
    IsFiltered (CostructuredArrow J Y) where
  nonempty := ⟨.mk i₀⟩
  cocone_objs a b := by
    obtain ⟨s, i, -, ⟨f, hf⟩, g, hg⟩ := h a b
    exact ⟨.mk i, CostructuredArrow.homMk (J.preimage f) (by simpa using hf),
      CostructuredArrow.homMk (J.preimage g) (by simpa using hg), trivial⟩
  cocone_maps a b f g := by
    obtain ⟨s, i, _, -, k, hk⟩ := h a b
    refine ⟨.mk i, CostructuredArrow.homMk (J.preimage k) (by simpa using hk), ?_⟩
    refine CostructuredArrow.hom_ext _ _ (J.map_injective ((cancel_mono i).1 ?_))
    have hf := CostructuredArrow.w f
    have hg := CostructuredArrow.w g
    simp [hk, hf, hg]

/-- The nerve of a functor with filtered commas from a small category is a weak equivalence. -/
theorem isWeakEquivalence_liftedNerveMap {R : Type} [SmallCategory R] {E : Type 1} [Category.{0} E]
    (G : R ⥤ E) (h : ∀ Y, IsFiltered (CostructuredArrow G Y)) :
    IsWeakEquivalence (liftedNerveMap G) := by
  let _ : Category.{0} (ULift.{1} R) := uliftCategory R
  let e : liftSSet.{1} (nerve R) ≅ nerve (ULift.{1} R) :=
    { hom := { app := fun _ => ↾fun x => (x.down ⋙ ULift.upFunctor : ComposableArrows _ _)
               naturality := fun _ _ _ => rfl }
      inv := { app := fun _ => ↾fun x => ⟨(x ⋙ ULift.downFunctor : ComposableArrows _ _)⟩
               naturality := fun _ _ _ => rfl } }
  have hJ (Y : E) : IsFiltered (CostructuredArrow (ULift.downFunctor.{0, 0, 1} ⋙ G) Y) := by
    have : (ULift.downFunctor.{0, 0, 1} : ULift.{1} R ⥤ R).IsEquivalence :=
      ULift.equivalence.isEquivalence_inverse
    exact .of_equivalence (CostructuredArrow.pre ULift.downFunctor G Y).asEquivalence.symm
  exact (@isWeakEquivalence_of_isIso _ _ e.hom e.isIso_hom).comp
    (FurtherProofs.MultifusionClassification.isWeakEquivalence_of_op
      (FoundationalLemmas.Cofinal.isWeakEquivalence_of_isCofinal
        (SatakeTheory.RankOne.InfinityCat.isRightCofinal_nerveMap_of_isFiltered_costructuredArrow
          (ULift.downFunctor ⋙ G) hJ)))

variable {D : Type} [SmallCategory D]

/-- The functions on the arrows from an object. -/
abbrev arrowFunctions (C T : Type) [SmallCategory C] : C ⥤ Type where
  obj c := (Σ c', c ⟶ c') → T
  map f := ↾fun u p => u ⟨p.1, f ≫ p.2⟩
  map_id _ := by
    ext u p
    exact congrArg u (Sigma.ext rfl (heq_of_eq (Category.id_comp p.2)))
  map_comp f g := by
    ext u p
    exact congrArg u (Sigma.ext rfl (heq_of_eq (Category.assoc f g p.2)))

/-- A diagram with at most as many simplices in each dimension as `T` has elements is a subdiagram
of a diagram which depends on `T` alone. -/
theorem exists_subDiagram_iso {X : D ⥤ SSet.{0}} {T : Type} (h : ∀ c, #((total X).obj c) ≤ mk T) :
    ∃ S : SubDiagram (Functor.curry.obj (arrowFunctions (D × SimplexCategoryᵒᵖ) T)),
      Nonempty (X ≅ S.diagram) := by
  let e (c) : (total X).obj c ↪ T := ((Cardinal.le_def _ _).1 (h c)).some
  let f' : total X ⟶ arrowFunctions (D × SimplexCategoryᵒᵖ) T :=
    { app := fun c => ↾fun x (p : Σ c', c ⟶ c') => e p.1 ((total X).map p.2 x)
      naturality := fun c d g => ConcreteCategory.hom_ext _ _ fun x => funext
        fun p : Σ d', d ⟶ d' => congrArg (e p.1) (Functor.map_comp_apply (total X) g p.2 x).symm }
  let f : X ⟶ Functor.curry.obj (arrowFunctions (D × SimplexCategoryᵒᵖ) T) :=
    (Functor.currying.unitIso.app X).hom ≫ Functor.curry.map f'
  have hf (d : D) (n) : Function.Injective ((f.app d).app n) := fun x y h => by
    have h1 : e (d, n) ((total X).map (𝟙 (d, n)) x) = e (d, n) ((total X).map (𝟙 (d, n)) y) :=
      congrFun h ⟨(d, n), 𝟙 _⟩
    rw [Functor.map_id_apply, Functor.map_id_apply] at h1
    exact (e (d, n)).injective h1
  have (d : D) : IsIso ((SubDiagram.toRange f).app d) := by
    have (n : SimplexCategoryᵒᵖ) : IsIso (((SubDiagram.toRange f).app d).app n) :=
      (isIso_iff_bijective _).2 ⟨fun x y h => hf d n (congrArg Subtype.val h),
        fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩
    exact NatIso.isIso_of_isIso_app _
  have := NatIso.isIso_of_isIso_app (SubDiagram.toRange f)
  exact ⟨_, ⟨asIso (SubDiagram.toRange f)⟩⟩

/-- A small part of a diagram lies in a small equivalent diagram. -/
theorem exists_small_cover [CountableCategory D] {Y : D ⥤ SSet.{0}} {T : Type} (hT : ℵ₀ ≤ mk T)
    (hY : ∀ d, SSet.KanComplex (Y.obj d)) (hb : ∀ d, IsDominated (mk T) (Y.obj d))
    (S : SubDiagram Y) (hS : ∀ c, #(S.obj c) ≤ mk T) :
    ∃ (Z : SubDiagram (Functor.curry.obj (arrowFunctions (D × SimplexCategoryᵒᵖ) T)))
      (i : Z.diagram ⟶ Y), (∀ c, #(Z.obj c) ≤ mk T) ∧ Mono i ∧
        (∀ d, SSet.KanComplex (Z.diagram.obj d) ∧ IsWeakEquivalence (i.app d)) ∧
          ∀ {A : D ⥤ SSet.{0}} (f : A ⟶ Y), SubDiagram.range f ≤ S → ∃ g, g ≫ i = f := by
  obtain ⟨Z, hSZ, hZ, hZY⟩ := exists_subDiagram_isWeakEquivalence hT hY hb S hS
  obtain ⟨Z', ⟨e⟩⟩ := exists_subDiagram_iso (X := Z.diagram) hZ
  have e' (d : D) : Z.diagram.obj d ≅ Z'.diagram.obj d := e.app d
  refine ⟨Z', e.inv ≫ Z.incl, fun c => ?_, ⟨fun p q h => ?_⟩, fun d => ⟨?_, ?_⟩, fun f hf => ?_⟩
  · exact (mk_congr (((e.app c.1).app c.2).toEquiv)).symm.trans_le (hZ c)
  · rw [← Category.assoc, ← Category.assoc] at h
    exact (cancel_mono e.inv).1 (Z.incl_cancel h)
  · have := (hZY d).1
    have : IsIso (e.inv.app d) := inferInstance
    exact HomotopicalAlgebra.isFibrant_of_fibration (e.inv.app d)
  · exact (isWeakEquivalence_of_isIso (e.inv.app d)).comp (hZY d).2
  · obtain ⟨g, hg⟩ := Z.exists_lift f fun K m x => hf.trans hSZ (K, m) ⟨x, rfl⟩
    exact ⟨g ≫ e.hom, by simpa using hg⟩

variable {P : ObjectProperty (D ⥤ SSet.{0})}

/-- Domination of the levels passes along equivalences of diagrams. -/
theorem isDominated_of_zigzag {κ : Cardinal.{0}} (hK : ∀ X, P X → ∀ d, SSet.KanComplex (X.obj d))
    {C Y : EquivalenceCategory P} (h : Zigzag C Y) (hC : ∀ d, IsDominated κ (C.diagram.obj d))
    (d : D) : IsDominated κ (Y.diagram.obj d) := by
  induction h with
  | refl => exact hC d
  | @tail Y Z _ h ih =>
    have := hK _ Y.property d
    have := hK _ Z.property d
    rcases h with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
    · exact (isDominated_iff_of_isWeakEquivalence (f.2 d)).1 ih
    · exact (isDominated_iff_of_isWeakEquivalence (f.2 d)).2 ih

/-- The component of a diagram in the category of equivalences has a small model. -/
theorem exists_small_component [CountableCategory D]
    (hK : ∀ X, P X → ∀ d, SSet.KanComplex (X.obj d))
    (hP : ∀ {X Y : D ⥤ SSet.{0}} (f : X ⟶ Y),
      (∀ d, SSet.KanComplex (X.obj d) ∧ IsWeakEquivalence (f.app d)) → P Y → P X)
    (C : EquivalenceCategory P) :
    ∃ (R : Type) (_ : SmallCategory R) (r : R ⥤ EquivalenceCategory P) (c : R),
      Nonempty (r.obj c ≅ C) ∧ IsConnected R ∧ IsComponentEquivalence (liftedNerveMap r) := by
  obtain ⟨T, hT, hC⟩ : ∃ T : Type, ℵ₀ ≤ mk T ∧ ∀ c, #((total C.diagram).obj c) ≤ mk T :=
    ⟨(max ℵ₀ (⨆ c, #((total C.diagram).obj c))).out, by rw [mk_out]; exact le_max_left _ _,
      fun c => by rw [mk_out]; exact (le_ciSup bddAbove_of_small c).trans (le_max_right _ _)⟩
  let j : CategoryTheory.ConnectedComponents (EquivalenceCategory P) := .mk C
  let I := {S : SubDiagram (Functor.curry.obj (arrowFunctions (D × SimplexCategoryᵒᵖ) T)) //
    (∀ c, #(S.obj c) ≤ mk T) ∧ ∃ h : P S.diagram, j.objectProperty ⟨S.diagram, h⟩}
  let F (s : I) : j.Component := ⟨⟨s.1.diagram, s.2.2.choose⟩, s.2.2.choose_spec⟩
  let G : InducedCategory j.Component F ⥤ j.Component := inducedFunctor F
  have key (Y : j.Component) (S : SubDiagram Y.obj.diagram) (hS : ∀ c, #(S.obj c) ≤ mk T) :
      ∃ (s : I) (i : F s ⟶ Y), Mono i ∧
        ∀ {A : j.Component} (f : A ⟶ Y), SubDiagram.range f.hom.1 ≤ S → ∃ g, g ≫ i = f := by
    obtain ⟨Z, i, hZ, hi, hiY, hf⟩ := exists_small_cover hT (hK _ Y.obj.property)
      (isDominated_of_zigzag hK (Quotient.exact' Y.property.symm) fun d =>
        ⟨C.diagram.obj d, 𝟙 _, 𝟙 _, fun n => hC (d, n), by simp⟩) S hS
    have hPZ : P Z.diagram := hP i hiY Y.obj.property
    let i' : (⟨Z.diagram, hPZ⟩ : EquivalenceCategory P) ⟶ Y.obj := ⟨i, fun d => (hiY d).2⟩
    refine ⟨⟨Z, hZ, hPZ, Eq.trans (Quotient.sound' (Zigzag.of_hom i')) Y.property⟩,
      ObjectProperty.homMk i', ⟨fun p q h => ?_⟩, fun f h => ?_⟩
    · exact ObjectProperty.hom_ext _ (Subtype.ext ((cancel_mono i).1
        (congrArg (fun t => t.hom.1) h)))
    · obtain ⟨g, hg⟩ := hf f.hom.1 h
      exact ⟨ObjectProperty.homMk ⟨g, fun d => (hiY d).2.of_comp_right
        (by rw [← NatTrans.comp_app, hg]; exact f.hom.2 d)⟩,
          ObjectProperty.hom_ext _ (Subtype.ext hg)⟩
  have hr (s : I) {Y : j.Component} (f : F s ⟶ Y) (c) :
      #((SubDiagram.range f.hom.1).obj c) ≤ mk T := mk_range_le.trans (s.2.1 c)
  have hG (Y : j.Component) : IsFiltered (CostructuredArrow G Y) := by
    obtain ⟨s, i, -⟩ := key Y ⊥ fun c => by simp
    refine isFiltered_costructuredArrow_of_mono G i fun a b => ?_
    obtain ⟨s, i, hi, h⟩ := key Y (SubDiagram.range a.hom.hom.1 ⊔ SubDiagram.range b.hom.hom.1)
      fun c => (mk_union_le _ _).trans (add_le_of_le hT (hr _ _ c) (hr _ _ c))
    exact ⟨s, i, hi, h a.hom le_sup_left, h b.hom le_sup_right⟩
  have : G.Initial := ⟨fun Y => have := hG Y; IsFiltered.isConnected _⟩
  obtain ⟨c, i, hi, h⟩ := key ⟨C, rfl⟩ ⊤ fun c => mk_univ.trans_le (hC c)
  obtain ⟨g, hg⟩ := h (𝟙 _) le_top
  have : IsSplitEpi i := ⟨⟨g, hg⟩⟩
  have := isIso_of_mono_of_isSplitEpi i
  exact ⟨_, _, G ⋙ j.ι, c, ⟨j.ι.mapIso (asIso i)⟩,
    (Functor.isConnected_iff_of_initial G).2 inferInstance, _, liftedNerveMap G, nerveMap j.ι, rfl,
    isWeakEquivalence_liftedNerveMap G hG, isPathComponentInclusion_nerveMap j⟩

/-- Every component of the nerve of the rigid braided monoidal categories and their equivalences is
equivalent to the nerve of a small category. -/
theorem exists_small_nerve (C : RigidBraided) :
    ∃ (R : Type) (_ : SmallCategory R) (r : R ⥤ RigidBraided) (c : R), Nonempty (r.obj c ≅ C) ∧
      IsConnected R ∧ IsComponentEquivalence (liftedNerveMap r) :=
  exists_small_component (fun _ hX d => hX.1.1.2.1 d.unop) (fun f hf hY =>
    have kX d := (hf d).1
    have kY d := hY.1.1.2.1 (unop d)
    have hw d := (hf d).2
    ⟨⟨(isHybrid_iff_of_levelwise f kX kY hw).2 hY.1.1, fun j hj =>
      (isJConnected_iff_of_levelwise f hw).2 (hY.1.2 j hj)⟩,
        (hasAdjoints_iff_of_levelwise f kX kY hw).2 hY.2⟩) C

end Supplements
