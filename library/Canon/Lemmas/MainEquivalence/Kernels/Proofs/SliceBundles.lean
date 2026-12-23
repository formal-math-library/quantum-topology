import Canon.Lemmas.MainEquivalence.Kernels.LastBundles
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LoopPoints
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ModifiedRoot
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ColourLabels

/-!
# The last bundles of the chains of a slice

Let a bundle `b` on a curve have a frame on the disc at a rational point.  A chain of Hecke
modifications there, with a map from `b` to its first bundle, has a class in the affine
Grassmannian.  If this is the class of a loop, then the bundle that the loop makes of `b` maps to
the last bundle of the chain, naturally in the chain.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsSliceMap`: such a map is the given one off the point.
* `SatakeTheory.MainEquivalence.exists_isSliceMap`: there is one.
* `SatakeTheory.MainEquivalence.IsSliceMap.comp_eq`: they are natural.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral SSet LanglandsTheory.Hecke
open AlgebraicGeometry.SchemeTorsor (MapOver)
open SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel SatakeTheory.Tori
open SatakeTheory.PointFibre (ratPoint constantPoint pointClass chartOn testHom_ofId_comp firstNode
  lastNode)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {s : ℕ} {e : Fin 1 → Fin s}
  {x : ULift.{u} (Fin (mapOperation (colourAction.{u + 1} 0 e)).tgt.size) →
    (testScheme (CommAlgCat.of k k) ⟶ X)}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint (x ⟨e 0⟩)))}
  {ht : IsUniformizerAt (ratPoint (x ⟨e 0⟩)) t}
  {b : (squareRootGerbe L).obj} (r : DiscFrame ht ((squareRootGerbeProj L).obj b))

section Point

variable (z : (sliceTotal (firstBundle L (mapOperation (colourAction.{u + 1} 0 e)) x) b).obj)
  (σ : DiscSection (x ⟨e 0⟩) ((squareRootGerbeProj L).obj b))

/-- The chain on the curve of a point of the slice. -/
abbrev curveChain : GlobalChain.{u, u + 1} X (hopfGroup k H) :=
  z.1.1.1.chain

/-- The map of algebras to it. -/
abbrev startHom : ((squareRootGerbeProj L).obj b).algebra ⟶ (curveChain z).algebra :=
  ((squareRootGerbeProj L).map z.2).map

/-- The map from its first bundle. -/
abbrev startTorsor : MapOver (X ◁ testHom (startHom z))
    (cutWhole (curveChain z) (cutAt ((forgetCurveRoots L _).obj z.1.1) (GlobalCut.start _)))
    ((squareRootGerbeProj L).obj b).torsor :=
  ((squareRootGerbeProj L).map z.2).torsor

/-- The chain on the disc of its colour, in the one on the curve. -/
abbrev discCross : CrossChain (curveChain z) ⟨(colourDisc hG z.1.1).operation,
    (fibrePoint hG σ z).point.chain, (colourDisc hG z.1.1).colourChain.operation_eq⟩ :=
  (crossDisc hG z.1.1).chain

theorem start_le_firstNode : (cutAt ((forgetCurveRoots L _).obj z.1.1) (GlobalCut.start _)).1 ≤
    (discCross hG z σ).operation.lift (ColourChain.node _ (firstNode (fibrePoint hG σ z))) :=
  (lift_colourNodes ((forgetCurveRoots L _).obj z.1.1) (crossDisc hG z.1.1).chain
    (operation_crossDisc hG z.1.1).1 (operation_crossDisc hG z.1.1).2
      (colourDisc_isHecke hG z.1.1)).1.ge

theorem finish_le_lastNode : (cutAt ((forgetCurveRoots L _).obj z.1.1) (finish _)).1 ≤
    (discCross hG z σ).operation.lift (ColourChain.node _ (lastNode (fibrePoint hG σ z))) :=
  (lift_colourNodes ((forgetCurveRoots L _).obj z.1.1) (crossDisc hG z.1.1).chain
    (operation_crossDisc hG z.1.1).1 (operation_crossDisc hG z.1.1).2
      (colourDisc_isHecke hG z.1.1)).2.ge

theorem start_le_offNode : (cutAt ((forgetCurveRoots L _).obj z.1.1) (GlobalCut.start _)).1 ≤
    (discCross hG z σ).operation.lift
      (ColourChain.node _ (PointFibre.offNode (fibrePoint hG σ z))) :=
  (start_le_firstNode hG z σ).trans ((discCross hG z σ).operation.lift_mono
    (ColourChain.node_mono _ (PointFibre.firstNode_le_offNode _))
      (ColourChain.node_support_nonempty _ ⟨0, trivial⟩))

theorem finish_le_offNode : (cutAt ((forgetCurveRoots L _).obj z.1.1) (finish _)).1 ≤
    (discCross hG z σ).operation.lift
      (ColourChain.node _ (PointFibre.offNode (fibrePoint hG σ z))) :=
  (finish_le_lastNode hG z σ).trans ((discCross hG z σ).operation.lift_mono
    (ColourChain.node_mono _
      ((ChainPoint.endNode (fibrePoint hG σ z).isHecke).around_le_offPoints Set.univ))
      (ColourChain.node_support_nonempty _ ⟨0, trivial⟩))

theorem puncturedPoints_offNode : ((discCross hG z σ).operation.lift (ColourChain.node _
    (PointFibre.offNode (fibrePoint hG σ z)))).puncturedPoints (curveChain z).points =
      {constantPoint (ratPoint (x ⟨e 0⟩)) (curveChain z).algebra} := by
  refine (puncturedPoints_offNode_eq (discCross hG z σ)).trans (congrArg _ ?_)
  obtain ⟨hB, ho⟩ := operation_crossDisc hG z.1.1
  have h₁ := labelMap_of_heq ((forgetCurveRoots L _).obj z.1.1) (crossDisc hG z.1.1).chain hB ho 0
  have h₂ : testHom z.1.2.1 ≫ x ⟨e 0⟩ = (curveChain z).points
    (labelAt ((forgetCurveRoots L _).obj z.1.1) (e 0)) := congrFun z.1.2.2 ⟨e 0⟩
  refine (congrArg (curveChain z).points h₁).trans (h₂.symm.trans ?_)
  refine Eq.trans ?_ (testHom_ofId_comp _ _)
  exact congrArg (testHom · ≫ x ⟨e 0⟩) (CommAlgCat.hom_ext (Subsingleton.elim _ _))

/-- The chart of the disc of a point of the Grassmannian is natural. -/
theorem chartOn_discAtHom {y : testScheme (CommAlgCat.of k k) ⟶ X}
    {t : X.left.presheaf.stalk (ratPointImage (ratPoint y))} (ht : IsUniformizerAt (ratPoint y) t)
    {C : RootedGrassmannianPoint k H X 0} (hC : ∀ i, C.point.chain.points i =
      testHom (CommAlgCat.ofHom (Algebra.ofId k C.point.chain.algebra)) ≫ y)
    {R : CommAlgCat.{u} k} (φ : R ⟶ C.point.chain.algebra)
    (h : ∀ q ∈ (C.point.chain.discOn Set.univ).points, q = constPoint y C.point.chain.algebra) :
    chartOn C ht hC ≫ functionsTestHom X
        (discAtHom (D := C.point.chain.discOn Set.univ) φ h) =
      discOverMap φ ≫ seriesDisc ht R :=
  let := uniqueDiscAt y R
  let := PointFibre.uniquePoint C hC
  PointFibre.discChart_naturality (D := discAt y R) (E := C.point.chain.discOn Set.univ) ht
    (testHom_ofId_comp R y) rfl rfl (PointFibre.discOn_punctured _) (discAtHom φ h)

/-- The frame of the first bundle on the disc. -/
theorem frame_fibrePoint :
    chartOn (fibrePoint hG r.discSection z) ht (colourDisc_points hG z.1) ≫
        (fibrePoint hG r.discSection z).frame ≫
          (discToCut (discCross hG z r.discSection) (firstNode _)
            (start_le_firstNode hG z r.discSection)).hom ≫ (startTorsor z).hom =
      discOverMap (startHom z ≫ toDiscAlgebra (discCross hG z r.discSection)) ≫ r.hom := by
  have h₁ := r.discSection.frame_hom (D := (colourDisc hG z.1.1).point.chain.discOn Set.univ)
    (fun _ hq => eq_constPoint_of_mem hG z.1 hq) (startMapOver hG z.2)
    (isDiscToCurve_startMapOver hG z.2)
  have h₂ := chartOn_discAtHom ht (C := fibrePoint hG r.discSection z) (colourDisc_points hG z.1)
    (startHom z ≫ toDiscAlgebra (discCross hG z r.discSection))
    (fun _ hq => eq_constPoint_of_mem hG z.1 hq)
  refine (congrArg (_ ≫ ·) h₁).trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) h₂).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_))))
  exact IsIso.hom_inv_id_assoc _ _

theorem isIso_toDiscAlgebra : IsIso (toDiscAlgebra (discCross hG z σ)) := by
  obtain ⟨h, hm⟩ := exists_map_crossDisc hG z.1.1
  exact (congrArg (fun f => IsIso f) hm).mpr inferInstance

variable {B : CommAlgCat.{u} k} {f : ((squareRootGerbeProj L).obj b).algebra ⟶ B}
  (ψ : B ⟶ (curveChain z).algebra) (hφ : f ≫ ψ = startHom z) {g : LoopGroup k H B}
  {F : Glueing ((r.offPoint.push f).move (loopSection k H B g))}

/-- A map from a bundle made by a loop to the last one of a chain is the given one off the point. -/
def IsSliceMap
    (u : F.toBun ⟶ (squareRootGerbeProj L).obj ((lastBundle L _ x).obj z.1)) : Prop :=
  IsLastMap (Q := r.offPoint)
    (Glueing.ofFrame (C := pointCover ht) ((squareRootGerbeProj L).obj b) r.hom r.hom_proj)
    (puncturedPoints_offNode hG z r.discSection) (start_le_offNode hG z r.discSection)
    (finish_le_offNode hG z r.discSection) (startTorsor z) ψ hφ u

variable {r z hG ψ hφ} in
theorem IsSliceMap.map_eq {u} (hu : IsSliceMap (F := F) hG r z ψ hφ u) : u.map = ψ :=
  IsLastMap.map_eq hu

/-- **The last bundle of a chain** with the class of a loop. -/
theorem exists_isSliceMap [Algebra.FinitePresentation k H]
    (h : pointClass (fibrePoint hG r.discSection z) ht (colourDisc_points hG z.1) =
      loopTorsorClass k H _ ((loopGroupPresheaf k H).map
        (toDiscAlgebra (discCross hG z r.discSection)) ((loopGroupPresheaf k H).map ψ g)))
    (F : Glueing ((r.offPoint.push f).move (loopSection k H B g))) :
    ∃ u, IsSliceMap (F := F) hG r z ψ hφ u :=
  exists_isLastMap (Q := r.offPoint)
    (G := Glueing.ofFrame (C := pointCover ht) ((squareRootGerbeProj L).obj b) r.hom r.hom_proj)
    (j := startTorsor z) (start_le_firstNode hG z r.discSection)
    (finish_le_lastNode hG z r.discSection) (start_le_offNode hG z r.discSection)
    (finish_le_offNode hG z r.discSection) (puncturedPoints_offNode hG z r.discSection) hφ
    (isIso_toDiscAlgebra hG z r.discSection) (frame_fibrePoint hG r z) h F

end Point

section Map

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The nodes of two chains on discs, on the curve. -/
theorem lift_le_lift {A A' : GlobalChain.{u, u + 1} X (hopfGroup k H)}
    {B B' : ColourChain.{u, u + 1} X (hopfGroup k H)} {f : A ⟶ A'} {ψ : B ⟶ B'}
    {x : CrossChain A B} {y : CrossChain A' B'} (h : y.precomp f = x.postcomp ψ)
    {n : ChainNode B.chain.operation} {n' : ChainNode B'.chain.operation}
    (hn : n ≤ n'.lift (ChainPoint.Hom.operation (ColourChain.Hom.chain ψ)))
    (hs : n'.support.Nonempty) : x.operation.lift (B.node n) ≤
      (y.operation.lift (B'.node n')).lift (GlobalChain.Hom.operation f) := by
  refine (x.operation.lift_mono (B.node_mono hn)
    (B.node_support_nonempty (hs.image _))).trans (Eq.le ?_)
  rw [ColourChain.node_lift ψ n']
  refine (x.operation.lift_postcomp (ColourChain.Hom.operation ψ) (B'.node n')).symm.trans
    (Eq.trans ?_ (y.operation.lift_precomp (GlobalChain.Hom.operation f) (B'.node n')))
  exact congrArg (fun w => w.operation.lift (B'.node n')) h.symm

variable {z z' : (sliceTotal (firstBundle L (mapOperation (colourAction.{u + 1} 0 e)) x) b).obj}
  (φ : z ⟶ z')

/-- The map of chains on the curve of a map of the slice. -/
abbrev curveMap : curveChain z ⟶ curveChain z' :=
  RootedGlobalChain.Hom.chain φ.1.1.1

theorem offNode_le_lift (σ : DiscSection (x ⟨e 0⟩) ((squareRootGerbeProj L).obj b)) :
    (discCross hG z σ).operation.lift
        (ColourChain.node _ (PointFibre.offNode (fibrePoint hG σ z))) ≤
      ((discCross hG z' σ).operation.lift (ColourChain.node _
        (PointFibre.offNode (fibrePoint hG σ z')))).lift
          (GlobalChain.Hom.operation (curveMap φ)) :=
  lift_le_lift (ψ := ((discPoint hG s).map ((chainColour hG e).map φ.1.1)).colourChain)
    (crossDisc_chain_naturality hG φ.1.1)
    (PointFibre.le_lift_of_eqToHom (fun _ h => (ChainPoint.endNode h).offPoints Set.univ) _ _
      (fibrePointMap hG σ φ).operation_eq (fibrePoint hG σ z).isHecke (fibrePoint hG σ z').isHecke)
    ⟨0, trivial⟩

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
theorem cutAt_le_lift (c : GlobalCut (mapOperation (colourAction.{u + 1} 0 e))) :
    (cutAt ((forgetCurveRoots L _).obj z.1.1) c).1 ≤
      (cutAt ((forgetCurveRoots L _).obj z'.1.1) c).1.lift
        (GlobalChain.Hom.operation (curveMap φ)) :=
  (congrArg Subtype.val (cutAt_lift ((forgetCurveRoots L _).map φ.1.1) c)).le

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
theorem torsor_rootFunctor (c : GlobalCut (mapOperation (colourAction.{u + 1} 0 e))) :
    ((squareRootGerbeProj L).map ((rootFunctor L c).map φ.1.1)).torsor.hom =
      (cutTorsor (curveMap φ) (cutAt_le_lift φ c)).hom := by
  have e₀ := RootedGlobalChain.Hom.root_point φ.1.1.1
    (cutAt_lift ((forgetCurveRoots L _).map φ.1.1) c)
  have key : ∀ {A B : BunPoint X (hopfGroup k H)} {p q : BunPoint.Hom A B}, p = q →
      p.torsor.hom = q.torsor.hom := by
    rintro A B p _ rfl
    rfl
  exact (key e₀).trans (torsor_cutMap_hom _ _)

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
theorem startTorsor_comp :
    (cutTorsor (curveMap φ) (cutAt_le_lift φ (GlobalCut.start _))).hom ≫ (startTorsor z).hom =
      (startTorsor z').hom :=
  comp_torsorHom_eq ((((squareRootGerbeProj L).map_comp _ _).symm.trans (congrArg _ φ.2)))
    (torsor_rootFunctor φ (GlobalCut.start _)) rfl rfl

omit [IsAlgClosed k] [Algebra.FiniteType k H] in
theorem map_rootFunctor (c : GlobalCut (mapOperation (colourAction.{u + 1} 0 e))) :
    ((squareRootGerbeProj L).map ((rootFunctor L c).map φ.1.1)).map =
      GlobalChain.Hom.map (curveMap φ) :=
  congrArg BunPoint.Hom.map (RootedGlobalChain.Hom.root_point φ.1.1.1
    (cutAt_lift ((forgetCurveRoots L _).map φ.1.1) c))

variable {r} {B : CommAlgCat.{u} k} {f : ((squareRootGerbeProj L).obj b).algebra ⟶ B}
  {ψ : B ⟶ (curveChain z).algebra} {hφ : f ≫ ψ = startHom z} {ψ' : B ⟶ (curveChain z').algebra}
  {hφ' : f ≫ ψ' = startHom z'} {g : LoopGroup k H B}
  {F : Glueing ((r.offPoint.push f).move (loopSection k H B g))}

/-- **The maps to the last bundles are natural.** -/
theorem IsSliceMap.comp_eq {u} {u'} (hu : IsSliceMap (F := F) hG r z ψ hφ u)
    (hu' : IsSliceMap (F := F) hG r z' ψ' hφ' u')
    (hψ : ψ ≫ ((squareRootGerbeProj L).map ((lastBundle L _ x).map φ.1)).map = ψ') :
    u ≫ (squareRootGerbeProj L).map ((lastBundle L _ x).map φ.1) = u' :=
  IsLastMap.comp_eq (Q := r.offPoint)
    (G := Glueing.ofFrame (C := pointCover ht) ((squareRootGerbeProj L).obj b) r.hom r.hom_proj)
    (A := curveChain z) (A' := curveChain z') (q := curveMap φ)
    (hN := puncturedPoints_offNode hG z r.discSection)
    (hN' := puncturedPoints_offNode hG z' r.discSection)
    (h₀ := start_le_offNode hG z r.discSection) (h₁ := finish_le_offNode hG z r.discSection)
    (h₀' := start_le_offNode hG z' r.discSection) (h₁' := finish_le_offNode hG z' r.discSection)
    (j := startTorsor z) (j' := startTorsor z') (hφ := hφ) (hφ' := hφ') hu hu'
    (cutAt_le_lift φ (GlobalCut.start _)) (cutAt_le_lift φ (finish _))
    (offNode_le_lift hG φ r.discSection) (startTorsor_comp φ)
    ((congrArg (ψ ≫ ·) (map_rootFunctor φ (finish _)).symm).trans hψ)
    (map_rootFunctor φ (finish _)) (torsor_rootFunctor φ (finish _))

end Map

end SatakeTheory.MainEquivalence

end
