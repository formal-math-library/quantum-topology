import Canon.Lemmas.LanglandsTheory.Grassmannian.BaseChange
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.HeckeAt
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.CutOnDisc
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.DiscSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.Proofs.PointColour
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ColourDetection
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ColourLabels
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.CurvePoints

/-!
# The Hecke stack over a bundle with a section on the disc

Let one Hecke colour act at a rational point.  A section of a bundle over the disc at this point
trivialises the first bundle of each chain under the bundle on the disc of the colour.  So the slice
of the Hecke stack at the bundle maps to the affine Grassmannian at the point, and the sheaf of the
colour is the one pulled back from there.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.startMapOver`: the first bundle on the disc, in the given bundle.
* `SatakeTheory.CoarseFunctor.fibrePoint`: the point of the Grassmannian of a chain.
* `SatakeTheory.CoarseFunctor.toGrassmannianFibre`: the map to the affine Grassmannian.
* `SatakeTheory.CoarseFunctor.pullbackClass_toGrassmannianFibre`: the sheaf of the colour.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral InfinityCat DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori

namespace SatakeTheory.CoarseFunctor

section Disc

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {e : Fin 1 → Fin s}

/-- The operation of the disc of the colour of a chain. -/
theorem colourDisc_operation (a : (actionFibre L e).obj) :
    (colourDisc hG a).point.chain.operation =
      FactorisationOperation.identity (FactorisationColour.whole 0 true) :=
  discPoint_operation hG s ((chainColour hG e).obj a)

/-- It is of Hecke kind. -/
theorem colourDisc_isHecke (a : (actionFibre L e).obj) :
    (FactorisationOperation.colour (colourDisc hG a).point.chain.operation).isHecke = true := by
  rw [colourDisc_operation]
  rfl

/-- The node of the disc before the modification. -/
abbrev discStart (a : (actionFibre L e).obj) :
    ChainNode (colourDisc hG a).colourChain.chain.operation :=
  (ChainPoint.startNode (colourDisc_isHecke hG a)).around Set.univ

/-- It sees the first bundle. -/
theorem lift_discStart (a : (actionFibre L e).obj) :
    (crossDisc hG a).chain.operation.lift ((colourDisc hG a).colourChain.node (discStart hG a)) =
      (cutAt ((forgetCurveRoots L _).obj a) (GlobalCut.start _)).1 :=
  (lift_colourNodes ((forgetCurveRoots L _).obj a) (crossDisc hG a).chain
    (operation_crossDisc hG a).1 (operation_crossDisc hG a).2 (colourDisc_isHecke hG a)).1

variable {b : (squareRootGerbe L).obj}

/-- **The first bundle on the disc of the colour**, in a bundle that maps to it. -/
def startMapOver {a : (actionFibre L e).obj}
    (m : b ⟶ (rootFunctor L (GlobalCut.start _)).obj a) :
    MapOver (((crossDisc hG a).chain.restriction (discStart hG a)).base ≫
        nodeι a.1.chain.points _ ≫ X ◁ testHom ((squareRootGerbeProj L).map m).map)
      ((colourDisc hG a).point.chain.torsor (discStart hG a))
      ((squareRootGerbeProj L).obj b).torsor :=
  (discToCut (crossDisc hG a).chain (discStart hG a) (lift_discStart hG a).ge).compOver
    ((squareRootGerbeProj L).map m).torsor (Category.assoc _ _ _)

theorem isDiscToCurve_startMapOver {a : (actionFibre L e).obj}
    (m : b ⟶ (rootFunctor L (GlobalCut.start _)).obj a) :
    IsDiscToCurve ((colourDisc hG a).point.chain.discOn Set.univ)
      (((squareRootGerbeProj L).map m).map ≫ (crossDisc hG a).chain.map)
      (((crossDisc hG a).chain.restriction (discStart hG a)).base ≫
        nodeι a.1.chain.points _ ≫ X ◁ testHom ((squareRootGerbeProj L).map m).map) := by
  have h := ((crossDisc hG a).chain.restriction (discStart hG a)).isDiscToCurve.comp_testHom
    ((squareRootGerbeProj L).map m).map
  rw [Category.assoc] at h
  exact h

/-- The map of the discs of a map of chains. -/
abbrev discHom {a a' : (actionFibre L e).obj} (φ : a ⟶ a') :
    (colourDisc hG a).point ⟶ (colourDisc hG a').point :=
  ((discPoint hG s).map ((chainColour hG e).map φ)).point

/-- The restriction to the disc is natural, without roots. -/
theorem crossDisc_chain_naturality {a a' : (actionFibre L e).obj} (φ : a ⟶ a') :
    (crossDisc hG a').chain.precomp (RootedGlobalChain.Hom.chain φ.1) =
      (crossDisc hG a).chain.postcomp
        (RootedColourChain.Hom.colourChain ((discPoint hG s).map ((chainColour hG e).map φ))) :=
  congrArg (fun x => x.chain) (crossDisc_naturality hG φ)

omit [Algebra.FiniteType k H] in
/-- The map of algebras of a map to the first bundle, after a map of chains. -/
theorem map_proj_comp_rootHom {a a' : (actionFibre L e).obj} (φ : a ⟶ a')
    {m : b ⟶ (rootFunctor L (GlobalCut.start _)).obj a}
    {m' : b ⟶ (rootFunctor L (GlobalCut.start _)).obj a'}
    (h : m ≫ (rootFunctor L (GlobalCut.start _)).map φ = m') :
    ((squareRootGerbeProj L).map m).map ≫
      GlobalChain.Hom.map (RootedGlobalChain.Hom.chain φ.1) =
        ((squareRootGerbeProj L).map m').map := by
  subst h
  have e₀ := RootedGlobalChain.Hom.root_point φ.1 (cutAt_lift ((forgetCurveRoots L _).map φ)
    (GlobalCut.start (mapOperation (colourAction.{u + 1} 0 e))))
  exact congrArg (((squareRootGerbeProj L).map m).map ≫ ·) (congrArg BunPoint.Hom.map e₀.symm)

omit [Algebra.FiniteType k H] in
/-- The map of bundles of a map to the first bundle, after a map of chains. -/
theorem torsor_proj_comp_rootHom {a a' : (actionFibre L e).obj} (φ : a ⟶ a')
    {m : b ⟶ (rootFunctor L (GlobalCut.start _)).obj a}
    {m' : b ⟶ (rootFunctor L (GlobalCut.start _)).obj a'}
    (h : m ≫ (rootFunctor L (GlobalCut.start _)).map φ = m') :
    (BunPoint.Hom.torsor ((squareRootGerbeProj L).map m')).hom =
      (cutTorsor (RootedGlobalChain.Hom.chain φ.1) (congrArg Subtype.val
        (cutAt_lift ((forgetCurveRoots L _).map φ) (GlobalCut.start _))).le).hom ≫
          (BunPoint.Hom.torsor ((squareRootGerbeProj L).map m)).hom := by
  subst h
  have e₀ := RootedGlobalChain.Hom.root_point φ.1 (cutAt_lift ((forgetCurveRoots L _).map φ)
    (GlobalCut.start (mapOperation (colourAction.{u + 1} 0 e))))
  have key : ∀ {A B : BunPoint X (hopfGroup k H)} {p q : BunPoint.Hom A B}, p = q →
      p.torsor.hom = q.torsor.hom := by
    rintro A B p _ rfl
    rfl
  exact congrArg (· ≫ (BunPoint.Hom.torsor ((squareRootGerbeProj L).map m)).hom)
    ((key e₀).trans (torsor_cutMap_hom _ _))

/-- **The maps of the first bundles on the discs are natural.** -/
theorem startMapOver_naturality {a a' : (actionFibre L e).obj} {φ : a ⟶ a'}
    {m : b ⟶ (rootFunctor L (GlobalCut.start _)).obj a}
    {m' : b ⟶ (rootFunctor L (GlobalCut.start _)).obj a'}
    (h : m ≫ (rootFunctor L (GlobalCut.start _)).map φ = m')
    (hn : discStart hG a ≤ (discStart hG a').lift
      (ChainPoint.Hom.operation (RootedChainPoint.Hom.chain (discHom hG φ)))) :
    (ChainPoint.pushTorsor (RootedChainPoint.Hom.chain (discHom hG φ)) (L := Set.univ)
        (L' := Set.univ) (n := ChainPoint.startNode (colourDisc_isHecke hG a))
        (n' := ChainPoint.startNode (colourDisc_isHecke hG a')) hn).hom ≫
      (startMapOver hG m).hom = (startMapOver hG m').hom := by
  have key := discToCut_naturality (x := (crossDisc hG a).chain) (y := (crossDisc hG a').chain)
    (f := RootedGlobalChain.Hom.chain φ.1)
    (ψ := ((discPoint hG s).map ((chainColour hG e).map φ)).colourChain)
    (crossDisc_chain_naturality hG φ) hn
    Set.univ_nonempty (lift_discStart hG a).ge (lift_discStart hG a').ge
    (congrArg Subtype.val (cutAt_lift ((forgetCurveRoots L _).map φ) (GlobalCut.start _))).le
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) key).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (torsor_proj_comp_rootHom φ h).symm)))

variable {x : ULift.{u} (Fin (mapOperation (colourAction.{u + 1} 0 e)).tgt.size) →
  (testScheme (CommAlgCat.of k k) ⟶ X)}

/-- The labelled point on the disc of the colour. -/
theorem colourDisc_points (w : (heckeAt L (mapOperation (colourAction.{u + 1} 0 e)) x).obj) (i) :
    (colourDisc hG w.1).point.chain.points i =
      constPoint (x ⟨e 0⟩) (colourDisc hG w.1).point.chain.algebra := by
  obtain ⟨hB, ho⟩ := operation_crossDisc hG w.1
  obtain ⟨j, rfl⟩ := exists_label_eq (colourDisc hG w.1).colourChain i
  refine ((crossDisc hG w.1).chain.points_eq j).trans ((congrArg
    (fun j => testHom (crossDisc hG w.1).chain.map ≫ w.1.1.chain.points j)
      (labelMap_of_heq ((forgetCurveRoots L _).obj w.1) (crossDisc hG w.1).chain hB ho j)).trans ?_)
  have h : testHom w.2.1 ≫ x ⟨e 0⟩ = w.1.1.chain.points
    (labelAt ((forgetCurveRoots L _).obj w.1) (e 0)) := congrFun w.2.2 ⟨e 0⟩
  refine (congrArg (testHom (crossDisc hG w.1).chain.map ≫ ·) h.symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ x ⟨e 0⟩) ?_))
  exact (PuncturedDiscData.testHom_comp _ _).symm.trans
    (congrArg testHom (CommAlgCat.hom_ext (Subsingleton.elim _ _)))

/-- It is the only point of the disc. -/
theorem eq_constPoint_of_mem
    (w : (heckeAt L (mapOperation (colourAction.{u + 1} 0 e)) x).obj)
    {q : testScheme (colourDisc hG w.1).point.chain.algebra ⟶ X}
    (hq : q ∈ ((colourDisc hG w.1).point.chain.discOn Set.univ).points) :
    q = constPoint (x ⟨e 0⟩) (colourDisc hG w.1).point.chain.algebra := by
  obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
  exact colourDisc_points hG w i

end Disc

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {e : Fin 1 → Fin s}
  {x : ULift.{u} (Fin (mapOperation (colourAction.{u + 1} 0 e)).tgt.size) →
    (testScheme (CommAlgCat.of k k) ⟶ X)}
  {b : (squareRootGerbe L).obj} (σ : DiscSection (x ⟨e 0⟩) ((squareRootGerbeProj L).obj b))

/-- The section of the first bundle of a chain on the disc of its colour. -/
def sliceFrame
    (z : (sliceTotal (firstBundle L (mapOperation (colourAction.{u + 1} 0 e)) x) b).obj) :
    testScheme (functionsFunctor.obj ((colourDisc hG z.1.1).point.chain.discOn Set.univ)) ⟶
      ((colourDisc hG z.1.1).point.chain.torsor (discStart hG z.1.1)).tot :=
  σ.frame (D := (colourDisc hG z.1.1).point.chain.discOn Set.univ)
    (fun _ hq => eq_constPoint_of_mem hG z.1 hq) (startMapOver hG z.2)
    (isDiscToCurve_startMapOver hG z.2)

variable (z : (sliceTotal (firstBundle L (mapOperation (colourAction.{u + 1} 0 e)) x) b).obj)

theorem sliceFrame_proj : sliceFrame hG σ z ≫
    ((colourDisc hG z.1.1).point.chain.torsor (discStart hG z.1.1)).proj = 𝟙 _ :=
  σ.frame_proj (D := (colourDisc hG z.1.1).point.chain.discOn Set.univ)
    (fun _ hq => eq_constPoint_of_mem hG z.1 hq) (startMapOver hG z.2)
    (isDiscToCurve_startMapOver hG z.2)

/-- **The point of the Grassmannian** of a chain whose first bundle has a section on the disc. -/
def fibrePoint : RootedGrassmannianPoint k H X 0 where
  point := (colourDisc hG z.1.1).point
  operation_eq := colourDisc_operation hG z.1.1
  frame := sliceFrame hG σ z
  frame_proj := sliceFrame_proj hG σ z

variable {z} {z' : (sliceTotal (firstBundle L (mapOperation (colourAction.{u + 1} 0 e)) x) b).obj}

omit [IsAlgClosed k] in
/-- The map of algebras of a map of discs. -/
theorem crossDisc_map_comp (φ : z ⟶ z') :
    (((squareRootGerbeProj L).map z.2).map ≫ (crossDisc hG z.1.1).chain.map) ≫
        ChainPoint.Hom.map (RootedChainPoint.Hom.chain (discHom hG φ.1.1)) =
      ((squareRootGerbeProj L).map z'.2).map ≫ (crossDisc hG z'.1.1).chain.map := by
  have h : GlobalChain.Hom.map (RootedGlobalChain.Hom.chain φ.1.1.1) ≫
      (crossDisc hG z'.1.1).chain.map = (crossDisc hG z.1.1).chain.map ≫
        ChainPoint.Hom.map (RootedChainPoint.Hom.chain (discHom hG φ.1.1)) :=
    congrArg (fun x => x.map) (crossDisc_chain_naturality hG φ.1.1)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h.symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (map_proj_comp_rootHom φ.1.1 φ.2))))

/-- The sections of the first bundles are natural. -/
theorem sliceFrame_naturality (φ : z ⟶ z')
    (hn : discStart hG z.1.1 ≤ (discStart hG z'.1.1).lift
      (ChainPoint.Hom.operation (RootedChainPoint.Hom.chain (discHom hG φ.1.1)))) :
    sliceFrame hG σ z' ≫ (ChainPoint.pushTorsor (RootedChainPoint.Hom.chain (discHom hG φ.1.1))
        (L := Set.univ) (L' := Set.univ) (n := ChainPoint.startNode (colourDisc_isHecke hG z.1.1))
        (n' := ChainPoint.startNode (colourDisc_isHecke hG z'.1.1)) hn).hom =
      functionsTestHom X (ChainPoint.pushDiscHom
        (RootedChainPoint.Hom.chain (discHom hG φ.1.1)) (Set.subset_univ _)) ≫ sliceFrame hG σ z :=
  σ.frame_naturality (D := (colourDisc hG z.1.1).point.chain.discOn Set.univ)
    (fun _ hq => eq_constPoint_of_mem hG z.1 hq) (startMapOver hG z.2)
    (isDiscToCurve_startMapOver hG z.2)
    (D' := (colourDisc hG z'.1.1).point.chain.discOn Set.univ)
    (fun _ hq => eq_constPoint_of_mem hG z'.1 hq) (startMapOver hG z'.2)
    (isDiscToCurve_startMapOver hG z'.2) (ChainPoint.pushTorsor _ hn)
    (crossDisc_map_comp hG φ) (startMapOver_naturality hG φ.2 hn)

/-- The map of points of the Grassmannian of a map of chains. -/
def fibrePointMap (φ : z ⟶ z') : fibrePoint hG σ z ⟶ fibrePoint hG σ z' where
  hom := discHom hG φ.1.1
  operation_eq := discPoint_map_point_operation hG s ((chainColour hG e).map φ.1.1)
  frame_eq := sliceFrame_naturality hG σ φ _

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))

/-- **The Hecke stack over a bundle with a section on the disc** maps to the affine Grassmannian. -/
def toGrassmannianFibre :
    (sliceTotal (firstBundle L (mapOperation (colourAction.{u + 1} 0 e)) x) b).toBasedCategory ⥤ᵇ
      (grassmannianGerbeAt (H := H) (x ⟨e 0⟩)).toBasedCategory where
  obj z := ⟨⟨fibrePoint hG σ z, Grassmannian.hasBaseChanges_point hH _⟩, colourDisc_points hG z.1⟩
  map φ := ObjectProperty.homMk (ObjectProperty.homMk (fibrePointMap hG σ φ))
  map_id z := ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (RootedGrassmannianPoint.Hom.ext
    (congrArg RootedColourChain.Hom.point
      (((chainColour hG e).toFunctor ⋙ discPoint hG s).map_id z.1.1))))
  map_comp φ ψ := ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
    (RootedGrassmannianPoint.Hom.ext (congrArg RootedColourChain.Hom.point
      (((chainColour hG e).toFunctor ⋙ discPoint hG s).map_comp φ.1.1 ψ.1.1))))
  w := congrArg ((ClassicalPrestack.elementsProj _ _).comp
    (ClassicalPrestack.elementsProj _ _)).toFunctor.comp
      ((chainColour hG e).comp (discChain hL hG s)).w

variable (L e x b) in
/-- The chains of the slice. -/
abbrev sliceChains :
    (sliceTotal (firstBundle L (mapOperation (colourAction.{u + 1} 0 e)) x) b).toBasedCategory ⥤ᵇ
      (actionFibre L e).toBasedCategory :=
  (ClassicalPrestack.elementsProj _ _).comp (ClassicalPrestack.elementsProj _ _)

/-- **The sheaf of the colour on the slice is that of the affine Grassmannian.** -/
theorem pullbackClass_toGrassmannianFibre
    {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
    (hv₀ : IsCorrespondenceSection
      (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X)
      (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
      (colourChain.{u} 0) v₀) :
    Prestack.pullbackClass (ClassicalPrestack.deRhamMap (toGrassmannianFibre hG σ hH hL))
        (Prestack.sheafClass (fibreRestriction ⟨_, v₀, hv₀⟩ rfl (x ⟨e 0⟩))) =
      Prestack.pullbackClass (ClassicalPrestack.deRhamMap (sliceChains L e x b))
        (Prestack.sheafClass (chainSheaf hG hv₀)) :=
  (pullbackClass_chainSheaf hL hG hv₀ (𝟙 (((sliceChains L e x b).comp (chainColour hG e)).comp
    (discChain hL hG s)))).symm

end SatakeTheory.CoarseFunctor

end
