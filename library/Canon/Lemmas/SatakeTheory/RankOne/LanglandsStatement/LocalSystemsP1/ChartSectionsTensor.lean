import Canon.Lemmas.DerivedGeometry.MappingPrestack.AlgebraCoproduct
import Canon.Lemmas.DerivedGeometry.MappingPrestack.BaseChangeVertices
import Canon.Lemmas.DerivedGeometry.MappingPrestack.TranslationModels
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartSectionsInitial
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.RanContractible.MapArrows

/-!
# Sections over tensor products

Let a category `D` index a diagram `Q` of semifree algebras, and a simplicial set `K` map to the
algebras of finite type.  The maps into `res B ⊗ Q d` out of `Q d` and of `res B` give the two
arrows of the sections of a mapping object over `K`, strictly natural in `d`; they are coproducts,
so over every `d` the map to sections is a weak equivalence.

## Main definitions

* `InfinityCat.mappingFibration.transformationArrows`: the arrows of a natural transformation.
* `DerivedGeometry.tensorModels`, `DerivedGeometry.tensorLegLeft`,
  `DerivedGeometry.tensorLegRight`: the tensor products and the two maps.
* `DerivedGeometry.tensorArrowLeft`, `DerivedGeometry.tensorArrowRight`: the two arrows over the
  product of a family of models and a family of algebras.

## Main results

* `DerivedGeometry.isWeakEquivalence_toSections_tensor`: the comparison at each model.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.RankOne.InfinityCat.mappingFibration

open _root_.InfinityCat

variable {J C : Type (u + 1)} [Category.{u} J] [Category.{u} C] {F G : J ⥤ C} {S : SSet.{u + 1}}
  (w : nerve C ⟶ S) (η : F ⟶ G)

/-- The arrows of a natural transformation, read in `S`. -/
def transformationArrows : nerve J ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj S :=
  toArrows (nerveHomotopy η ≫ w)

/-- They start at the first functor. -/
theorem transformationArrows_source :
    transformationArrows w η ≫ arrowSource S = nerveMap F ≫ w :=
  (comp_source _).trans ((congrArg (SSet.ι₀ ≫ ·) (toHomotopy_toArrows _)).trans
    (ι₀_nerveHomotopy_assoc η w))

/-- They end at the second functor. -/
theorem transformationArrows_target :
    transformationArrows w η ≫ arrowTarget S = nerveMap G ≫ w :=
  (comp_target _).trans ((congrArg (SSet.ι₁ ≫ ·) (toHomotopy_toArrows _)).trans
    (ι₁_nerveHomotopy_assoc η w))

/-- The edge of the arrow at an object is the image of the component. -/
theorem ihomEdge_transformationArrows (j : J) :
    ihomEdge ((transformationArrows w η).app _ (nerveEquiv.symm j)) =
      w.app (op ⦋1⦌) (ComposableArrows.mk₁ (η.app j)) := by
  refine (ihomEdge_app _ _).trans ?_
  rw [transformationArrows, toArrows, MonoidalClosed.uncurry_curry,
    ← component_nerveHomotopy η j,
    ← SSet.yonedaEquiv_comp]
  refine congrArg SSet.yonedaEquiv ?_
  simp only [← Category.assoc]
  congr 2

end SatakeTheory.RankOne.InfinityCat.mappingFibration

namespace SatakeTheory.RankOne.InfinityCat.LeftLocalization.pointTriples

open _root_.InfinityCat _root_.InfinityCat.LeftLocalization
  _root_.InfinityCat.LeftLocalization.pointTriples

variable {S : SSet.{u}} [SSet.Quasicategory S] (s : S _⦋0⦌)

/-- A triple whose two arrows are given edges out of `s` and out of `a` with a common end, and
which present a coproduct, is initial over its point. -/
theorem isInitialOver_of_edges
    (hsum : ∀ a : S _⦋0⦌, ∃ u : (underObjects (sliceEnd s) a) _⦋0⦌, IsStronglyInitial u)
    {v : (pointTriples s (Over.mk (𝟙 S))) _⦋0⦌} {a x : S _⦋0⦌} (l : SSet.Edge s x)
    (r : SSet.Edge a x) (hl : ihomEdge ((leftArrow s).app _ v) = l.edge)
    (hr : ihomEdge ((rightArrow s).app _ v) = r.edge)
    (hu : ∀ {y : S _⦋0⦌}
      (f : HomotopyCategory.mk (V := (SSet.truncation 2).obj S) s ⟶ HomotopyCategory.mk y)
      (g : HomotopyCategory.mk (V := (SSet.truncation 2).obj S) a ⟶ HomotopyCategory.mk y),
      ∃! u, HomotopyCategory.homMk l.toTruncated ≫ u = f ∧
        HomotopyCategory.homMk r.toTruncated ≫ u = g) :
    IsInitialOver (point s) v := by
  have ha : (point s).app _ v = a := by
    rw [← r.src_eq, ← hr, ihomEdge, δ_one_yonedaEquiv, evalAt_app_eq]
    exact (rightArrow_source_app s v).symm
  have hx : (hom s (Over.mk (𝟙 S))).app _ v = x := by
    rw [← l.tgt_eq, ← hl, ihomEdge, δ_zero_yonedaEquiv, evalAt_app_eq]
    exact (leftArrow_target_app s v).symm
  subst ha hx
  obtain ⟨m, hm, hinit⟩ :=
    exists_isInitialOver_base s (Over.mk (𝟙 S)) hsum ((point s).app _ v)
  refine isInitialOver_of_existsUnique_desc s ⟨m, hm, hinit⟩ fun f g ↦ ?_
  rw [leftHom, rightHom, homOfArrow_eq_homMk _ _ _ l hl, homOfArrow_eq_homMk _ _ _ r hr]
  exact hu f g

end SatakeTheory.RankOne.InfinityCat.LeftLocalization.pointTriples

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry
open _root_.InfinityCat _root_.InfinityCat.mappingFibration
  SatakeTheory.RankOne.InfinityCat.mappingFibration _root_.InfinityCat.LeftLocalization
  SatakeTheory.RankOne.InfinityCat.LeftLocalization _root_.DerivedGeometry.RanContractible
  SatakeTheory.RankOne.DerivedGeometry.RanContractible CommDGAlgCat

variable {k : Type u} [CommRing k] [Algebra ℚ k]
  {D : Type (u + 1)} [Category.{u} D] (Q : D ⥤ CommDGAlgCat.{u} k)
  (hQ : ∀ d, IsSemifree (Q.obj d))

variable (k) in
/-- The resolutions of the algebras of finite type, among dg algebras. -/
def resolutionAlgebras : Algebras k ⥤ CommDGAlgCat.{u} k where
  obj B := semifreeResolution (discreteDG B)
  map f := resolutionMap ((CommDGAlgCat.ofAlgebraFunctor k).map f.hom)
  map_id B := (congrArg resolutionMap ((CommDGAlgCat.ofAlgebraFunctor k).map_id B.obj)).trans
    (resolutionMap_id _)
  map_comp f g := (congrArg resolutionMap
    ((CommDGAlgCat.ofAlgebraFunctor k).map_comp f.hom g.hom)).trans (resolutionMap_comp _ _)

/-- The tensor products `res B ⊗ Q d`. -/
def tensorModels : D × Algebras k ⥤ CommDGAlgCat.{u} k where
  obj p := CommDGAlgCat.tensor ((resolutionAlgebras k).obj p.2) (Q.obj p.1)
  map φ := CommDGAlgCat.tensorMap ((resolutionAlgebras k).map φ.2) (Q.map φ.1)
  map_id p := by
    rw [prod_id, (resolutionAlgebras k).map_id, Q.map_id]
    exact CommDGAlgCat.tensorMap_id
  map_comp φ ψ := by
    rw [prod_comp, (resolutionAlgebras k).map_comp, Q.map_comp]
    exact CommDGAlgCat.tensorMap_comp _ _ _ _

include hQ in
/-- The tensor products are semifree. -/
theorem isSemifree_tensorModels (p : D × Algebras k) : IsSemifree ((tensorModels Q).obj p) :=
  isSemifree_tensor (isSemifree_semifreeResolution _) (hQ p.1)

/-- A family of semifree algebras as a family of animated algebras. -/
def modelsPoints {J : Type (u + 1)} [Category.{u} J] (F : J ⥤ CommDGAlgCat.{u} k)
    (hF : ∀ j, IsSemifree (F.obj j)) : nerve J ⟶ animatedAlgebras k :=
  nerveMap (semifreeFamily F hF) ≫ CoherentNerve.ofNerve (semifreeAlgebras k).Obj ≫ toAnimated k

/-- The models, mapped into the tensor products. -/
def tensorLegLeft :
    CategoryTheory.Prod.fst D (Algebras k) ⋙ semifreeFamily Q hQ ⟶
      semifreeFamily (tensorModels Q) (isSemifree_tensorModels Q hQ) where
  app _ := homOfMap (CommDGAlgCat.tensorRight _ _)
  naturality _ _ φ := (homOfMap_comp _ _).symm.trans
    ((congrArg homOfMap (tensorRight_tensorMap ((resolutionAlgebras k).map φ.2)
      (Q.map φ.1)).symm).trans (homOfMap_comp _ _))

/-- The resolutions, mapped into the tensor products. -/
def tensorLegRight :
    CategoryTheory.Prod.snd D (Algebras k) ⋙ resolution k ⟶
      semifreeFamily (tensorModels Q) (isSemifree_tensorModels Q hQ) where
  app _ := homOfMap (CommDGAlgCat.tensorLeft _ _)
  naturality _ _ φ := (homOfMap_comp _ _).symm.trans
    ((congrArg homOfMap (tensorLeft_tensorMap ((resolutionAlgebras k).map φ.2)
      (Q.map φ.1)).symm).trans (homOfMap_comp _ _))

variable {T K : Over (animatedAlgebras k : SSet.{u + 1})} (t : T.left ⟶ nerve D)
  (b : K.left ⟶ nerve (Algebras k))

/-- A pair of points, as a point of the product category. -/
def pairPoints : T.left ⊗ K.left ⟶ nerve (D × Algebras k) :=
  (t ⊗ₘ b) ≫ (nerveProdIso D (Algebras k)).inv

/-- The arrows out of the models. -/
def tensorArrowLeft :
    T.left ⊗ K.left ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (animatedAlgebras k) :=
  pairPoints t b ≫ transformationArrows
    (CoherentNerve.ofNerve (semifreeAlgebras k).Obj ≫ toAnimated k) (tensorLegLeft Q hQ)

/-- The arrows out of the resolutions. -/
def tensorArrowRight :
    T.left ⊗ K.left ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (animatedAlgebras k) :=
  pairPoints t b ≫ transformationArrows
    (CoherentNerve.ofNerve (semifreeAlgebras k).Obj ≫ toAnimated k) (tensorLegRight Q hQ)

omit [Algebra ℚ k] in
/-- The first coordinate of a pair of points. -/
theorem pairPoints_fst :
    pairPoints t b ≫ nerveMap (CategoryTheory.Prod.fst D (Algebras k)) = fst _ _ ≫ t :=
  rfl

omit [Algebra ℚ k] in
/-- The second coordinate of a pair of points. -/
theorem pairPoints_snd :
    pairPoints t b ≫ nerveMap (CategoryTheory.Prod.snd D (Algebras k)) = snd _ _ ≫ b :=
  rfl

/-- The common ends are the tensor products. -/
theorem tensorArrowLeft_target :
    tensorArrowLeft Q hQ t b ≫ arrowTarget (animatedAlgebras k) =
      pairPoints t b ≫ modelsPoints (tensorModels Q) (isSemifree_tensorModels Q hQ) := by
  rw [tensorArrowLeft, Category.assoc]
  exact congrArg (pairPoints t b ≫ ·) (transformationArrows_target _ _)

/-- The arrows have common ends. -/
theorem tensorArrowRight_target :
    tensorArrowRight Q hQ t b ≫ arrowTarget (animatedAlgebras k) =
      tensorArrowLeft Q hQ t b ≫ arrowTarget (animatedAlgebras k) := by
  rw [tensorArrowRight, tensorArrowLeft, Category.assoc, Category.assoc]
  exact congrArg (pairPoints t b ≫ ·)
    ((transformationArrows_target _ (tensorLegRight Q hQ)).trans
    (transformationArrows_target _ (tensorLegLeft Q hQ)).symm)

/-- The first arrows start at the models. -/
theorem tensorArrowLeft_source (ht : t ≫ modelsPoints Q hQ = T.hom) :
    tensorArrowLeft Q hQ t b ≫ arrowSource (animatedAlgebras k) =
      fst T.left K.left ≫ T.hom := by
  rw [tensorArrowLeft, Category.assoc]
  refine (congrArg (pairPoints t b ≫ ·) (transformationArrows_source _ _)).trans ?_
  exact ((congrArg (· ≫ modelsPoints Q hQ) (pairPoints_fst t b)).trans
    (Category.assoc _ _ _)).trans (congrArg (fst _ _ ≫ ·) ht)

/-- The second arrows start at the resolutions. -/
theorem tensorArrowRight_source (hb : b ≫ resolutionPoints k ≫ toAnimated k = K.hom) :
    tensorArrowRight Q hQ t b ≫ arrowSource (animatedAlgebras k) =
      snd T.left K.left ≫ K.hom := by
  rw [tensorArrowRight, Category.assoc]
  refine (congrArg (pairPoints t b ≫ ·) (transformationArrows_source _ _)).trans ?_
  exact ((congrArg (· ≫ resolutionPoints k ≫ toAnimated k) (pairPoints_snd t b)).trans
    (Category.assoc _ _ _)).trans (congrArg (snd _ _ ≫ ·) hb)

section Point

variable (d : D)

/-- The animated algebra of a model. -/
abbrev modelPoint : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌ :=
  (modelsPoints Q hQ).app _ (nerveEquiv.symm d)

variable {W N : Over (animatedAlgebras k : SSet.{u + 1})}
  (ρ : arrowTriples N.hom (𝟙 _) ⟶ N.left)
  (hρ : ρ ≫ N.hom = arrowTriples.hom N.hom (𝟙 _)) (u : K ⟶ N)
  (hb : b ≫ resolutionPoints k ≫ toAnimated k = K.hom)

omit [Category.{u} D] [Algebra ℚ k] in
/-- The vertex of a model in the animated algebras. -/
theorem toAnimated_vertexOf (X : (semifreeAlgebras k).Obj) {J : Type (u + 1)} [Category.{u} J]
    (G : J ⥤ (semifreeAlgebras k).Obj) (j : J) (h : G.obj j = X) :
    (toAnimated k).app _ ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌)
        (nerveEquiv.symm X)) =
      (nerveMap G ≫ CoherentNerve.ofNerve (semifreeAlgebras k).Obj ≫ toAnimated k).app
        (op ⦋0⦌)
        (nerveEquiv.symm j) := by
  subst h
  exact congrArg (fun v ↦ (toAnimated k).app _
    ((CoherentNerve.ofNerve (semifreeAlgebras k).Obj).app (op ⦋0⦌) v))
    (ComposableArrows.ext₀ rfl)

/-- The pairs of arrows over a point are coproducts, hence initial. -/
theorem isInitialOver_tensorSection (hE : InfinityCat.IsEquivalence (toAnimated k))
    (a : K.left _⦋0⦌) :
    IsInitialOver (triplePoint K.hom (sliceEnd (modelPoint Q hQ d)))
      ((pointSection (modelPoint Q hQ d)
        (tensorArrowLeft (T := Over.mk (SSet.const (modelPoint Q hQ d) :
          (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k)) Q hQ (SSet.const (nerveEquiv.symm d)) b)
        (tensorArrowRight (T := Over.mk (SSet.const (modelPoint Q hQ d) :
          (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k)) Q hQ (SSet.const (nerveEquiv.symm d)) b)
        (tensorArrowLeft_source Q hQ _ b (SSet.const_comp _ _))
        (tensorArrowRight_source Q hQ _ b hb) (tensorArrowRight_target Q hQ _ b)).app _ a) := by
  have := animatedAlgebras.quasicategory k
  refine isInitialOver_triplePoint _ _ ?_
  rw [← NatTrans.comp_app_apply]
  obtain ⟨B, hB⟩ := (nerveEquiv (C := Algebras k)).symm.surjective (b.app _ a)
  let X : (semifreeAlgebras k).Obj := (resolution k).obj B
  let Y : (semifreeAlgebras k).Obj := (semifreeFamily Q hQ).obj d
  have hp : (atPoint K ≫ pairPoints (T := Over.mk (SSet.const (modelPoint Q hQ d) :
      (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k)) (SSet.const (nerveEquiv.symm d)) b).app _ a =
      (nerveEquiv.symm (d, B) : (nerve (D × Algebras k)) _⦋0⦌) := by
    change Functor.prod' (nerveEquiv.symm d) (b.app _ a) = _
    rw [← hB]
    exact ComposableArrows.ext₀ rfl
  have key : ∀ (x : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌)
      (h : (toAnimated k).app _ (CoherentNerve.vertexOf Y) = x)
      {y : (animatedAlgebras k : SSet.{u + 1}) _⦋0⦌}
      (f : HomotopyCategory.mk (V := (SSet.truncation 2).obj (animatedAlgebras k : SSet.{u + 1})) x
        ⟶ HomotopyCategory.mk y) (g : modelled X ⟶ HomotopyCategory.mk y),
      ∃! u, HomotopyCategory.homMk
          ((((DerivedGeometry.edgeOfHom Y (DerivedGeometry.tensorObj X Y)
            (DerivedGeometry.tensorInr X Y)).map (toAnimated k)).ofEq h
            rfl).toTruncated) ≫ u = f ∧
        HomotopyCategory.homMk
          (((DerivedGeometry.edgeOfHom X (DerivedGeometry.tensorObj X Y)
            (DerivedGeometry.tensorInl X Y)).map (toAnimated k)).toTruncated) ≫ u =
            g := by
    intro x h y f g
    subst h
    exact (existsUnique_congr fun u ↦ and_comm).1 (existsUnique_modelled_desc hE X Y g f)
  refine pointTriples.isInitialOver_of_edges (modelPoint Q hQ d)
    (fun a => DerivedGeometry.exists_isStronglyInitial_underObjects_sliceEnd hE _ a)
    (((DerivedGeometry.edgeOfHom Y (DerivedGeometry.tensorObj X Y)
      (DerivedGeometry.tensorInr X Y)).map (toAnimated k)).ofEq
      (toAnimated_vertexOf Y (semifreeFamily Q hQ) d rfl) rfl)
    ((DerivedGeometry.edgeOfHom X (DerivedGeometry.tensorObj X Y)
      (DerivedGeometry.tensorInl X Y)).map (toAnimated k)) ?_ ?_ fun f g ↦ ?_
  · rw [← NatTrans.comp_app_apply, pointSection_leftArrow, tensorArrowLeft, ← Category.assoc,
      NatTrans.comp_app_apply, hp, ihomEdge_transformationArrows]
    rfl
  · rw [← NatTrans.comp_app_apply, pointSection_rightArrow, tensorArrowRight, ← Category.assoc,
      NatTrans.comp_app_apply, hp, ihomEdge_transformationArrows]
    rfl
  · exact key _ (toAnimated_vertexOf Y (semifreeFamily Q hQ) d rfl) f g

/-- **Sections over tensor products.** When restriction along `u` is an equivalence on maps into
the mapping object of the arrows out of the model and `W`, maps over the model into the mapping
object of `N` and `W` are sections of `W` over the tensor products with it. -/
theorem isWeakEquivalence_toSections_tensor (hE : InfinityCat.IsEquivalence (toAnimated k))
    (hN : SSet.leftFibrations N.hom) (hW : SSet.leftFibrations W.hom)
    (hρc : constTriple N.hom (𝟙 _) ≫ ρ = pullback.fst N.hom (𝟙 _))
    (hu : SSet.IsLocalAlong u
      (mappingFibration (Over.mk (sliceEnd (modelPoint Q hQ d))) W)) :
    HigherCat.IsWeakEquivalence
      (toSections (T := Over.mk (SSet.const (modelPoint Q hQ d) :
          (Δ[0] : SSet.{u + 1}) ⟶ animatedAlgebras k)) W ρ hρ u
        (tensorArrowLeft Q hQ (SSet.const (nerveEquiv.symm d)) b)
        (tensorArrowRight Q hQ (SSet.const (nerveEquiv.symm d)) b)
        (tensorArrowLeft_source Q hQ _ b (SSet.const_comp _ _))
        (tensorArrowRight_source Q hQ _ b hb)
        (tensorArrowRight_target Q hQ _ b)) := by
  have := animatedAlgebras.quasicategory k
  exact isWeakEquivalence_toSections ρ hρ u (modelPoint Q hQ d) _ _ _ _ _ hN hW hρc hu
    (isInitialOver_tensorSection Q hQ b d hb hE)

end Point

end SatakeTheory.RankOne.DerivedGeometry

end
