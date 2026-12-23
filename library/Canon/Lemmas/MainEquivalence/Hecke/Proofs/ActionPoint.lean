import Canon.Lemmas.MainEquivalence.Hecke.PointFrames
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.Proofs.SlicePoint
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ColourLabels

/-!
# The point of the Grassmannian of a chain at a moving point

A chain with one label of the first colour modifies its first bundle at a moving point. A section
of the first bundle on the disc at this point turns the chain into a point of the Grassmannian, and
one section does this for all chains over the bundle.

## Main definitions and results

* `SatakeTheory.MainEquivalence.actingPoint`: the moving point of a chain.
* `SatakeTheory.MainEquivalence.actionFrame`: the section of the first bundle on the disc of a chain.
* `SatakeTheory.MainEquivalence.actionPoint`: the point of the Grassmannian of a chain.
* `SatakeTheory.MainEquivalence.actionPointMap`: the map of points of a map of chains.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral InfinityCat DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

section Points

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {e : Fin 1 → Fin s}

/-- The point of a chain at the label of the colour. -/
abbrev actingPoint (c : (actionFibre L e).obj) : testScheme c.1.chain.algebra ⟶ X :=
  c.1.chain.points (labelAt ((forgetCurveRoots L _).obj c) (e 0))

omit [Algebra.FiniteType k H] in
/-- The points of a map of chains. -/
theorem actingPoint_eq {c d : (actionFibre L e).obj} (φ : c ⟶ d) : actingPoint d =
    testHom (GlobalChain.Hom.map (RootedGlobalChain.Hom.chain φ.1)) ≫ actingPoint c :=
  (GlobalChain.Hom.points_eq ((forgetCurveRoots L _).map φ).1
    (labelAt ((forgetCurveRoots L _).obj d) (e 0))).trans (congrArg
      (fun j => _ ≫ c.1.chain.points j) (labelAt_eq ((forgetCurveRoots L _).map φ) (e 0)).symm)

/-- The points of the disc of the colour. -/
theorem colourDisc_points_eq (c : (actionFibre L e).obj) (i) :
    (colourDisc hG c).point.chain.points i =
      testHom (crossDisc hG c).chain.map ≫ actingPoint c := by
  obtain ⟨hB, ho⟩ := operation_crossDisc hG c
  obtain ⟨j, rfl⟩ := exists_label_eq (colourDisc hG c).colourChain i
  exact ((crossDisc hG c).chain.points_eq j).trans (congrArg
    (fun j => testHom (crossDisc hG c).chain.map ≫ c.1.chain.points j)
      (labelMap_of_heq ((forgetCurveRoots L _).obj c) (crossDisc hG c).chain hB ho j))

variable {b : (squareRootGerbe L).obj} {x : testScheme ((squareRootGerbeProj L).obj b).algebra ⟶ X}
  {c : (actionFibre L e).obj} {m : b ⟶ (rootFunctor L (GlobalCut.start _)).obj c}
  (hm : actingPoint c = testHom ((squareRootGerbeProj L).map m).map ≫ x)

include hm in
/-- The point of the disc of a chain whose point comes from one under the first bundle. -/
theorem eq_of_mem_colourDisc {q : testScheme (colourDisc hG c).point.chain.algebra ⟶ X}
    (hq : q ∈ ((colourDisc hG c).point.chain.discOn Set.univ).points) :
    q = testHom (((squareRootGerbeProj L).map m).map ≫ (crossDisc hG c).chain.map) ≫ x := by
  obtain ⟨i, -, rfl⟩ := (ChainNode.mem_pointsAt _).1 hq
  exact (colourDisc_points_eq hG c i).trans ((congrArg (_ ≫ ·) hm).trans
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ x) (PuncturedDiscData.testHom_comp _ _).symm)))

variable {c' : (actionFibre L e).obj} (φ : c ⟶ c')
  {m' : b ⟶ (rootFunctor L (GlobalCut.start _)).obj c'}
  (h : m ≫ (rootFunctor L (GlobalCut.start _)).map φ = m')

omit [Algebra.FiniteType k H] in
include hm h in
/-- The points of chains under the first bundle come from its point. -/
theorem actingPoint_eq_of_comp :
    actingPoint c' = testHom ((squareRootGerbeProj L).map m').map ≫ x := by
  rw [← map_proj_comp_rootHom φ h]
  exact (actingPoint_eq φ).trans ((congrArg (_ ≫ ·) hm).trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ x) (PuncturedDiscData.testHom_comp _ _).symm)))

include h in
/-- The map of algebras of a map of discs. -/
theorem crossDisc_map_comp_discHom :
    (((squareRootGerbeProj L).map m).map ≫ (crossDisc hG c).chain.map) ≫
        ChainPoint.Hom.map (RootedChainPoint.Hom.chain (discHom hG φ)) =
      ((squareRootGerbeProj L).map m').map ≫ (crossDisc hG c').chain.map := by
  have h₁ : GlobalChain.Hom.map (RootedGlobalChain.Hom.chain φ.1) ≫ (crossDisc hG c').chain.map =
      (crossDisc hG c).chain.map ≫ ChainPoint.Hom.map (RootedChainPoint.Hom.chain (discHom hG φ)) :=
    congrArg (fun x => x.map) (crossDisc_chain_naturality hG φ)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁.symm).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (map_proj_comp_rootHom φ h))))

end Points

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {e : Fin 1 → Fin s}
  {b : (squareRootGerbe L).obj} {x : testScheme ((squareRootGerbeProj L).obj b).algebra ⟶ X}
  (τ : PointSection ((squareRootGerbeProj L).obj b) x)
  {c : (actionFibre L e).obj} {m : b ⟶ (rootFunctor L (GlobalCut.start _)).obj c}
  (hm : actingPoint c = testHom ((squareRootGerbeProj L).map m).map ≫ x)

/-- The section of the first bundle of a chain on the disc of its colour. -/
def actionFrame :
    testScheme (functionsFunctor.obj ((colourDisc hG c).point.chain.discOn Set.univ)) ⟶
      ((colourDisc hG c).point.chain.torsor (discStart hG c)).tot :=
  τ.frame (D := (colourDisc hG c).point.chain.discOn Set.univ)
    (fun _ hq => eq_of_mem_colourDisc hG hm hq) (startMapOver hG m)
    (isDiscToCurve_startMapOver hG m)

theorem actionFrame_proj : actionFrame hG τ hm ≫
    ((colourDisc hG c).point.chain.torsor (discStart hG c)).proj = 𝟙 _ :=
  τ.frame_proj (D := (colourDisc hG c).point.chain.discOn Set.univ)
    (fun _ hq => eq_of_mem_colourDisc hG hm hq) (startMapOver hG m)
    (isDiscToCurve_startMapOver hG m)

/-- **The point of the Grassmannian** of a chain whose first bundle has a section on the disc. -/
def actionPoint : RootedGrassmannianPoint k H X 0 where
  point := (colourDisc hG c).point
  operation_eq := colourDisc_operation hG c
  frame := actionFrame hG τ hm
  frame_proj := actionFrame_proj hG τ hm

variable {c' : (actionFibre L e).obj} {φ : c ⟶ c'}
  {m' : b ⟶ (rootFunctor L (GlobalCut.start _)).obj c'}
  (h : m ≫ (rootFunctor L (GlobalCut.start _)).map φ = m')
  (hm' : actingPoint c' = testHom ((squareRootGerbeProj L).map m').map ≫ x)

include h in
/-- The sections of the first bundles are natural. -/
theorem actionFrame_naturality (hn : discStart hG c ≤ (discStart hG c').lift
      (ChainPoint.Hom.operation (RootedChainPoint.Hom.chain (discHom hG φ)))) :
    actionFrame hG τ hm' ≫ (ChainPoint.pushTorsor (RootedChainPoint.Hom.chain (discHom hG φ))
        (L := Set.univ) (L' := Set.univ) (n := ChainPoint.startNode (colourDisc_isHecke hG c))
        (n' := ChainPoint.startNode (colourDisc_isHecke hG c')) hn).hom =
      functionsTestHom X (ChainPoint.pushDiscHom
        (RootedChainPoint.Hom.chain (discHom hG φ)) (Set.subset_univ _)) ≫ actionFrame hG τ hm :=
  τ.frame_naturality (D := (colourDisc hG c).point.chain.discOn Set.univ)
    (fun _ hq => eq_of_mem_colourDisc hG hm hq) (startMapOver hG m)
    (isDiscToCurve_startMapOver hG m)
    (D' := (colourDisc hG c').point.chain.discOn Set.univ)
    (fun _ hq => eq_of_mem_colourDisc hG hm' hq) (startMapOver hG m')
    (isDiscToCurve_startMapOver hG m') (ChainPoint.pushTorsor _ hn)
    (crossDisc_map_comp_discHom hG φ h) (startMapOver_naturality hG h hn)

/-- The map of points of the Grassmannian of a map of chains. -/
def actionPointMap : actionPoint hG τ hm ⟶ actionPoint hG τ hm' where
  hom := discHom hG φ
  operation_eq := discPoint_map_point_operation hG s ((chainColour hG e).map φ)
  frame_eq := actionFrame_naturality hG τ hm h hm' _

end SatakeTheory.MainEquivalence

end
