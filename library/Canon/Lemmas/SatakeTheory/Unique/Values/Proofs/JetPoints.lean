import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.FramedGrassmannian
import Canon.Lemmas.SatakeTheory.OpenWindow.Proofs.LevelWindow
import Canon.Lemmas.SatakeTheory.Unique.Values.ArcStability
import Canon.Lemmas.SatakeTheory.Unique.Values.MovedPoints
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.FamilyPoints

/-!
# Jets move the trivialisations of the points of a window

A jet of the group moves the trivialisation of a point of the window of a level of the Grassmannian
over an open of the curve.  The chain with roots stays the same and the lattice is moved by the
action of the jet.  The points of the window with a jet are points of the product of the open with
the ambient over the jets.

## Main definitions and results

* `SatakeTheory.OpenWindow.windowChains`: the chains with roots of the points of the window.
* `SatakeTheory.OpenWindow.moveJets`: the points with moved trivialisations.
* `SatakeTheory.OpenWindow.exists_jetPoints`: the points with a jet, their images and the two maps to
  the window.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry HopfAlgebra LanglandsStatement DerivedGeometry Opposite
open ClassicalLanglands hiding schemePrestack
open DerivedGeometry.ClassicalPrestack (restrictPointsι ofFunctorMap elementsPrestack elementsProj)
open LanglandsTheory.CrystalPoint (schemePrestack)
open SatakeTheory.LocalHecke (localFibre)
open SatakeTheory.OneLabel
open SatakeTheory.PointFibre (pushOn)

namespace SatakeTheory.OpenWindow

section Prestack

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FormallySmooth k H]
  {ρ : MatrixRealisation k H} {N m : ℕ} {Y : Over (Spec (CommRingCat.of k))}
  {E : ClassicalPrestack k}
  {Φ : E.toBasedCategory ⥤ᵇ (schemePrestack (Y ⨯ ρ.latticeAmbient N k)).toBasedCategory}

/-- The arcs of jets over the points of a prestack are natural. -/
theorem map_jetArc_elements
    {x y : (elementsPrestack E (mapsOutOf (.of k (JetAlgebra k H m)) Φ)).obj} (f : x ⟶ y) :
    pointsMap k H (PowerSeries.mapAlgHom (Φ.map f.1).1.hom) (jetArc x.2) = jetArc y.2 :=
  (map_jetArc _ _).trans (congrArg jetArc f.2)

end Prestack

section Jets

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
  (hH : IsReductive k H)

/-- A point over the open with its trivialisation moved by an arc. -/
def movedOpen (a : (openGrassmannian H V).obj)
    (γ : ArcGroup k H a.obj.obj.point.chain.algebra) : (openGrassmannian H V).obj :=
  ⟨⟨movedBy hV hs a.property γ, LanglandsTheory.Grassmannian.hasBaseChanges_point hH _⟩, a.property⟩

/-- Maps of points are maps of the moved points. -/
def movedOpenHom {a b : (openGrassmannian H V).obj} (f : a ⟶ b)
    {γ : ArcGroup k H a.obj.obj.point.chain.algebra}
    {δ : ArcGroup k H b.obj.obj.point.chain.algebra}
    (h : pointsMap k H (PowerSeries.mapAlgHom f.hom.hom.hom.chain.map.hom) γ = δ) :
    movedOpen hV hs hH a γ ⟶ movedOpen hV hs hH b δ :=
  ObjectProperty.homMk (ObjectProperty.homMk (movedFrameHom f.hom.hom
    ((functionsTestHom_comp_discArc hV hs a.property b.property (pushOn f.hom.hom) γ).trans
      (congrArg (discArc hV hs b.property) h))))

variable [Algebra.FinitePresentation k H] (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  {ρ : MatrixRealisation k H} {N : ℕ}

/-- A charted point moved by an arc. -/
@[reducible] def movedCharted (a : (chartedOpen V 𝒜 F hH).obj)
    (γ : ArcGroup k H a.obj.obj.obj.point.chain.algebra) : (chartedOpen V 𝒜 F hH).obj :=
  ⟨movedOpen hV hs hH a.obj γ, a.property⟩

/-- **Arcs keep the level and move the lattice** of a charted point. -/
theorem exists_level_movedCharted {a : (chartedOpen V 𝒜 F hH).obj}
    (ha : (chartedMovingClass hV hs hH 𝒜 F).level ρ N a)
    (γ : ArcGroup k H a.obj.obj.obj.point.chain.algebra) :
    ∃ h : (chartedMovingClass hV hs hH 𝒜 F).level ρ N (movedCharted hV hs hH 𝒜 F a γ),
      classWindow h = (ρ.discJetPoints N).act a.obj.obj.obj.point.chain.algebra
        ((DiscChange.id _).jet (2 * N) γ) (classWindow ha) := by
  obtain ⟨i, hi⟩ := a.property
  obtain ⟨t, ht⟩ := hi.exists_frame (ChainPoint.endNode a.obj.obj.obj.isHecke)
  obtain ⟨g, hg, h⟩ := exists_openClass_movedBy hV hs a.obj.property ht
  exact exists_classWindow_eq_act ha hg γ (h γ)

variable (ρ N)

/-- The points of the level with an isomorphism from the canonical root. -/
@[reducible] def openSource : ClassicalPrestack k :=
  elementsPrestack ((chartedMovingClass hV hs hH 𝒜 F).levelPart ρ N)
    (openLevelRoots hV hs hH 𝒜 F ρ N)

/-- Their images in the product of the open and the ambient. -/
@[reducible] def openSourceMap : (openSource hV hs hH 𝒜 F ρ N).toBasedCategory ⥤ᵇ
    (schemePrestack (openCurve V ⨯ ρ.latticeAmbient N k)).toBasedCategory :=
  (elementsProj _ (openLevelRoots hV hs hH 𝒜 F ρ N)).comp (chartedOpenWindow hV hs hH 𝒜 F)

/-- Those with a jet. -/
@[reducible] def jetSource : ClassicalPrestack k :=
  elementsPrestack (openSource hV hs hH 𝒜 F ρ N)
    (mapsOutOf (.of k (JetAlgebra k H (2 * N))) (openSourceMap hV hs hH 𝒜 F ρ N))

variable [Algebra.FormallySmooth k H]

omit [Algebra.FormallySmooth k H] in
/-- Maps of points with a root are equal if those of the chains with roots are. -/
private theorem sourceHom_ext {x y : (openSource hV hs hH 𝒜 F ρ N).obj} {f g : x ⟶ y}
    (h : f.1.hom.hom.hom.hom.hom = g.1.hom.hom.hom.hom.hom) : f = g :=
  Subtype.ext (ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
    (ObjectProperty.hom_ext _ (RootedGrassmannianPoint.Hom.ext h)))))

/-- A point with a root, moved by its jet. -/
private def movedSource (x : (jetSource hV hs hH 𝒜 F ρ N).obj) :
    (openSource hV hs hH 𝒜 F ρ N).obj :=
  ⟨⟨movedCharted hV hs hH 𝒜 F x.1.1.obj (jetArc x.2),
    (exists_level_movedCharted hV hs hH 𝒜 F x.1.1.property _).choose⟩, x.1.2⟩

/-- A map of points with a root and a jet is one of the moved points. -/
private def movedSourceHom {x y : (jetSource hV hs hH 𝒜 F ρ N).obj} (f : x ⟶ y) :
    movedSource hV hs hH 𝒜 F ρ N x ⟶ movedSource hV hs hH 𝒜 F ρ N y :=
  ⟨ObjectProperty.homMk (ObjectProperty.homMk (movedOpenHom hV hs hH f.1.1.hom.hom
    (map_jetArc_elements f))), f.1.2⟩

/-- Moving a point does not change the map of chains with roots. -/
private theorem movedSourceHom_hom {x y : (jetSource hV hs hH 𝒜 F ρ N).obj} (f : x ⟶ y) :
    (movedSourceHom hV hs hH 𝒜 F ρ N f).1.hom.hom.hom.hom.hom = f.1.1.hom.hom.hom.hom.hom :=
  rfl

omit [Algebra.FormallySmooth k H] in
/-- Composites of points with a root are those of the chains with roots. -/
private theorem sourceHom_comp {x y z : (openSource hV hs hH 𝒜 F ρ N).obj} (f : x ⟶ y)
    (g : y ⟶ z) : (f ≫ g).1.hom.hom.hom.hom.hom =
      f.1.hom.hom.hom.hom.hom ≫ g.1.hom.hom.hom.hom.hom :=
  rfl

/-- The functor on points. -/
private def moveJetsFunctor :
    (jetSource hV hs hH 𝒜 F ρ N).obj ⥤ (openSource hV hs hH 𝒜 F ρ N).obj where
  obj := movedSource hV hs hH 𝒜 F ρ N
  map := movedSourceHom hV hs hH 𝒜 F ρ N
  map_id x := sourceHom_ext hV hs hH 𝒜 F ρ N (movedSourceHom_hom hV hs hH 𝒜 F ρ N (𝟙 x))
  map_comp f g := sourceHom_ext hV hs hH 𝒜 F ρ N
    ((movedSourceHom_hom hV hs hH 𝒜 F ρ N (f ≫ g)).trans
      ((sourceHom_comp hV hs hH 𝒜 F ρ N _ _).trans (congrArg₂ (· ≫ ·)
        (movedSourceHom_hom hV hs hH 𝒜 F ρ N f) (movedSourceHom_hom hV hs hH 𝒜 F ρ N g))).symm)

/-- The jets move the trivialisations. -/
def moveJets : (jetSource hV hs hH 𝒜 F ρ N).toBasedCategory ⥤ᵇ
    (openSource hV hs hH 𝒜 F ρ N).toBasedCategory where
  toFunctor := moveJetsFunctor hV hs hH 𝒜 F ρ N
  w := CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- **The images of the moved points** are those under the action of the jets. -/
theorem moveJets_comp : (moveJets hV hs hH 𝒜 F ρ N).comp (openSourceMap hV hs hH 𝒜 F ρ N) =
    (productPoints (.of k (JetAlgebra k H (2 * N))) (openSourceMap hV hs hH 𝒜 F ρ N)).comp
      (ofFunctorMap ((Scheme.schemePoints (.of k)).map
        (prod.map (𝟙 (openCurve V)) (ρ.ambientAction N)))) := by
  refine eq_productPoints_comp _ fun x => congrArg (Sigma.mk _) ?_
  obtain ⟨⟨⟨a, ha⟩, r⟩, φ⟩ := x
  exact congrArg₂ prod.lift (prod.lift_fst _ _).symm
    ((exists_level_movedCharted hV hs hH 𝒜 F ha (jetArc φ)).choose_spec.trans
      ((familyPoint_ambientAction ρ φ (classWindow ha)).symm.trans
        (congrArg (fun z => familyPoint ρ N z φ ≫ ρ.ambientAction N) (prod.lift_snd _ _).symm)))

end Jets

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {V : X.left.Opens} {s : Γ(X.left, V)} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)
  (hH : IsReductive k H) (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (P : BorelTorus k H Λ)
  {ρ : MatrixRealisation k H}
  (hL : SSet.leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- The chains with roots of the points of the window. -/
@[reducible] def windowChains (hρ : IsSelfDual ρ) (N : ℕ) :
    (openSchemeWindow hV hs hH 𝒜 F P hρ N).source.toBasedCategory ⥤ᵇ
      (localFibre hL (FactorisationOperation.identity (heckeColour.{u} 0))).toBasedCategory :=
  (openSchemeWindow hV hs hH 𝒜 F P hρ N).toPoints.comp
    ((restrictPointsι (openGrassmannian H V) (isChartedIn V 𝒜 F) (isChartedIn.map hH)).comp
      ((openGrassmannianι H V).comp (LocalHecke.grassmannianChains hL 0)))

/-- The points of the open with a lattice and a jet. -/
@[reducible] def jetFamily (V : X.left.Opens) (ρ : MatrixRealisation k H) (N : ℕ) :
    Over (Spec (CommRingCat.of k)) :=
  openCurve V ⨯ ambientFamily ρ N (.of k (JetAlgebra k H (2 * N)))

/-- Functors over a base are equal if they agree on objects and maps. -/
private theorem basedFunctor_eq {𝒮 : Type*} [Category* 𝒮] {𝒳 𝒴 : BasedCategory 𝒮} {A B : 𝒳 ⥤ᵇ 𝒴}
    (h : ∀ x, A.obj x = B.obj x) (h' : ∀ {x y : 𝒳.obj} (f : x ⟶ y), A.map f ≍ B.map f) : A = B := by
  obtain ⟨A, _⟩ := A
  obtain ⟨B, _⟩ := B
  obtain rfl : A = B := CategoryTheory.Functor.hext h fun _ _ => h'
  rfl

/-- **Jets move the trivialisations of the points of the window**: the points with a jet are those
of the product of the open with the ambient over the jets, and the moved points have the same chains
with roots. -/
theorem exists_jetPoints (hρ : IsSelfDual ρ) (N : ℕ) :
    ∃ (S : ClassicalPrestack k)
      (w : S.toBasedCategory ⥤ᵇ (schemePrestack (jetFamily V ρ N)).toBasedCategory)
      (A B : S.toBasedCategory ⥤ᵇ (openSchemeWindow hV hs hH 𝒜 F P hρ N).source.toBasedCategory),
      (∀ b c : S.obj, Function.Bijective (w.map : (b ⟶ c) → _)) ∧
      CoversLocus w {x | Set.range x.2.left ⊆ (((prod.map (𝟙 (openCurve V))
        (ρ.ambientAction N)).left ⁻¹ᵁ openCompl V ρ N : (jetFamily V ρ N).left.Opens) : Set _)ᶜ} ∧
      A.comp (openSchemeWindow hV hs hH 𝒜 F P hρ N).toScheme = w.comp (ofFunctorMap
        ((Scheme.schemePoints (.of k)).map
          (prod.map (𝟙 (openCurve V)) (ρ.ambientAction N)))) ∧
      B.comp (openSchemeWindow hV hs hH 𝒜 F P hρ N).toScheme = w.comp (ofFunctorMap
        ((Scheme.schemePoints (.of k)).map
          (prod.map (𝟙 (openCurve V)) (ρ.ambientProjection N (JetAlgebra k H (2 * N)))))) ∧
      A.comp (windowChains hV hs hH 𝒜 F P hL hρ N) =
        B.comp (windowChains hV hs hH 𝒜 F P hL hρ N) := by
  have : Algebra.Smooth k H := hH.1
  refine ⟨jetSource hV hs hH 𝒜 F ρ N, productPoints _ (openSourceMap hV hs hH 𝒜 F ρ N),
    moveJets hV hs hH 𝒜 F ρ N, elementsProj _ _, fun b c => bijective_productPoints_map
      (bijective_map_openWindow hV hs hH 𝒜 F ρ b.1 c.1), ?_, moveJets_comp hV hs hH 𝒜 F ρ N,
    elementsProj_comp_eq _, ?_⟩
  · rw [preimage_openCompl hH P X V]
    exact coversLocus_productPoints
      (openSchemeWindow hV hs hH 𝒜 F P hρ N).coversLocus_toScheme
  · exact basedFunctor_eq (fun _ => rfl) fun _ => HEq.rfl

end SatakeTheory.OpenWindow

end
