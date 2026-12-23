import Canon.Lemmas.MainEquivalence.Hecke.GluedClass
import Canon.Lemmas.MainEquivalence.Kernels.OffBundles
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Slice.CutOnDisc
import Canon.Lemmas.SatakeTheory.PointFibre.LoopClass

/-!
# The last bundle of a chain with the class of a loop

Let a chain on a curve have one modification at a rational point, and its first bundle a frame on
the disc there.  If the modification has the class of a loop, then the last bundle has a frame that
the loop makes of that of the first one.

## Main results

* `SatakeTheory.MainEquivalence.exists_frame_of_pointClass`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement LanglandsSpectral
open AlgebraicGeometry.SchemeTorsor (MapOver)
open LanglandsTheory (ChainMoves.sectionAt_proj)
open LanglandsTheory.ChainMoves (discMap)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.CoarseFunctor SatakeTheory.HeckeKernel SatakeTheory.PointFibre SatakeTheory.Tori
open scoped MonObj

namespace SatakeTheory.MainEquivalence

/-- The chart of a disc lies over the curve. -/
theorem discChart_comp {k : Type u} [Field k] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    {t : X.left.presheaf.stalk (ratPointImage x)} (ht : IsUniformizerAt x t)
    {D : PuncturedDiscData X} [Unique {p // p ∈ D.points}]
    (hx : pointTuple D default = constantPoint x D.algebra) (hD : D.punctured = ∅)
    {R : CommAlgCat.{u} k} {φ : R ⟶ D.algebra} {b} (hb : IsDiscToCurve D φ b) :
    discChart ht hx hD ≫ b = discOverMap φ ≫ discMapOver ht R := by
  obtain ⟨i, hi, rfl⟩ := exists_eq_toDisc_comp hb
  obtain rfl := hi.unique (isDiscInclusion_discInclusion (pointTuple D))
  have h := discChart_toDisc ht hx hD
  refine Eq.trans ?_ (discOverMap_discMapOver ht φ).symm
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ X ◁ testHom φ) h)

/-- A section of a torsor, moved by an inverse point of the group to a given one. -/
theorem lift_act_comp_eq {B : Scheme.{u}} {G Y Y' Z U U' D D' : Over B} [GrpObj G]
    {P : SchemeTorsor G Y} {P' : SchemeTorsor G Y'} {M : SchemeTorsor G Z} {f : Y' ⟶ Y}
    (m : MapOver f P' P) {b : Z ⟶ Y} (d : MapOver b M P) {i : U ⟶ D} {i' : U' ⟶ D'} {a : U' ⟶ U}
    {v : D' ⟶ D} (h : a ≫ i = i' ≫ v) {s : D ⟶ M.tot} {c : U ⟶ G} {c' : U' ⟶ G}
    (hc : (a ≫ c) * c' = 1) {p : U' ⟶ P'.tot}
    (hp : p ≫ m.hom = a ≫ (lift (i ≫ s) c ≫ M.act) ≫ d.hom) :
    (lift p c' ≫ P'.act) ≫ m.hom = i' ≫ v ≫ s ≫ d.hom := by
  rw [← lift_act_mapOver, hp, ← lift_act_mapOver, comp_lift_assoc, ← P.action.act_mul, hc,
    P.action.act_one_point, ← Category.assoc i', ← h]
  simp only [Category.assoc]

theorem puncturedDiscOverMap_inv_mul {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    {R S : CommAlgCat.{u} k} (φ : R ⟶ S) [IsIso φ] (g : LoopGroup k H R) :
    (puncturedDiscOverMap (inv φ) ≫ loopSection k H S ((loopGroupPresheaf k H).map φ g)⁻¹) *
      loopSection k H R g = 1 := by
  let F := loopGroupPresheaf k H
  have h₁ : F.map φ ≫ F.map (inv φ) = 𝟙 _ := by rw [← F.map_comp, IsIso.hom_inv_id, F.map_id]
  have h₂ : F.map (inv φ) (F.map φ g)⁻¹ = (g⁻¹ : LoopGroup k H R) :=
    (map_inv (F.map (inv φ)).hom _).trans (congrArg (fun m => (m.hom g)⁻¹) h₁)
  refine (congrArg (· * _) ((puncturedDiscOverMap_loopSection k H (inv φ) _).trans
    (congrArg (loopSection k H R) h₂))).trans ?_
  exact (loopSection_mul k H R g⁻¹ g).symm.trans
    ((congrArg _ (inv_mul_cancel g)).trans algHomEquivSpec_one)

section Frame

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : testScheme (CommAlgCat.of k k) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))} (ht : IsUniformizerAt (ratPoint x) t)
  {C : RootedGrassmannianPoint k H X 0} (hC : ∀ i, C.point.chain.points i =
    testHom (CommAlgCat.ofHom (Algebra.ofId k C.point.chain.algebra)) ≫ x)

variable (C) in
/-- The frame of the first bundle, in the last one off the point. -/
abbrev lastFrame : testScheme (functionsFunctor.obj (C.offNode.disc C.point.chain.points)) ⟶
    (C.point.chain.torsor (lastNode C)).tot :=
  offFrame C ≫
    (C.point.chain.restrict ((ChainPoint.endNode C.isHecke).around_le_offPoints Set.univ)).hom

/-- A point of the Grassmannian with the class of a point of the group has a section of the last
bundle on the disc that this one moves to the first one. -/
theorem exists_section_of_pointClass_eq [Algebra.FinitePresentation k H]
    {c : puncturedDiscOver k C.point.chain.algebra ⟶ hopfGroup k H}
    (h : pointClass C ht hC =
      (TrivialisedTorsor.ofSection (puncturedDiscInclusion k C.point.chain.algebra) c).toClass) :
    ∃ s : discOver k C.point.chain.algebra ⟶ (C.point.chain.torsor (lastNode C)).tot,
      s ≫ (C.point.chain.torsor (lastNode C)).proj = chartOn C ht hC ∧
        lift (puncturedDiscInclusion k _ ≫ s) c ≫ (C.point.chain.torsor (lastNode C)).act =
          chartOff C ht hC ≫ lastFrame C := by
  obtain ⟨s, hs, hs'⟩ := TrivialisedTorsor.exists_section_of_toClass_eq
    (a := (modification C).pullback (chartOn C ht hC) (chartOff C ht hC) (chartOff_comp C ht hC)) h
  have hp := ((modification C).torsor.isPullback_pullbackFst (chartOn C ht hC)).w
  refine ⟨s ≫ (modification C).torsor.pullbackFst (chartOn C ht hC), ?_, ?_⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (s ≫ ·) hp).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hs).trans (Category.id_comp _))))
  · have h₁ := lift_act_mapOver (MapOver.ofPullback (modification C).torsor (chartOn C ht hC))
      (puncturedDiscInclusion k _ ≫ s) c
    refine (congrArg (fun f => lift f _ ≫ _) (Category.assoc _ _ _).symm).trans (h₁.trans ?_)
    exact (congrArg (· ≫ _) hs').trans ((modification C).pullback_triv_fst _ _ _)

/-- The chart of the disc of a point of the Grassmannian lies over the curve. -/
theorem chartOn_comp {R : CommAlgCat.{u} k} {φ : R ⟶ C.point.chain.algebra} {b}
    (hb : IsDiscToCurve (C.point.chain.discOn Set.univ) φ b) :
    chartOn C ht hC ≫ b = discOverMap φ ≫ discMapOver ht R :=
  letI := uniquePoint C hC
  discChart_comp ht rfl (discOn_punctured _) hb

variable {A : GlobalChain.{u, u + 1} X (hopfGroup k H)} {τ : ColourOperation.{u + 1}}
  {e : C.point.chain.operation = ColourOperation.toFactorisation.obj τ}
  (y : CrossChain A ⟨τ, C.point.chain, e⟩)

/-- The map of algebras from a chain on a curve to one on a disc. -/
abbrev toDiscAlgebra : A.algebra ⟶ C.point.chain.algebra :=
  y.map

/-- The maps of discs to the curve commute with the inclusion of the disc off the point. -/
theorem discMap_restriction {n n' : ChainNode C.point.chain.operation} (h : n ≤ n') :
    discMap h ≫ (y.restriction n).base ≫ nodeι A.points _ =
      (y.restriction n').base ≫ nodeι A.points _ := by
  have h₁ := (y.restriction n).isDiscToCurve.functionsTestHom_comp
    (ChainNode.discHom C.point.chain.disjoint h)
  have h₂ : y.map ≫ (ChainNode.discHom C.point.chain.disjoint h).map = y.map := Category.comp_id _
  exact discToCurve_eq ((congrArg (fun f => IsDiscToCurve (n'.disc C.point.chain.points) f _)
    h₂).mp h₁) (y.restriction n').isDiscToCurve

variable {c₀ c₁ : GlobalCut A.operation}
  (h₀ : c₀.1 ≤ y.operation.lift (ColourChain.node ⟨τ, C.point.chain, e⟩ (firstNode C)))
  (h₁ : c₁.1 ≤ y.operation.lift (ColourChain.node ⟨τ, C.point.chain, e⟩ (lastNode C)))
  (h₀' : c₀.1 ≤ y.operation.lift (ColourChain.node ⟨τ, C.point.chain, e⟩ C.offNode))
  (h₁' : c₁.1 ≤ y.operation.lift (ColourChain.node ⟨τ, C.point.chain, e⟩ C.offNode))
  (hN : (y.operation.lift (ColourChain.node ⟨τ, C.point.chain, e⟩ C.offNode)).puncturedPoints
    A.points = {constantPoint (ratPoint x) A.algebra})
  {R : CommAlgCat.{u} k} {T : SchemeTorsor (hopfGroup k H) ((pointCover ht).off.obj (op R))}
  {E : SchemeTorsor (hopfGroup k H) (X ⊗ testScheme R)}
  (q : MapOver (offInclusion (pointCover ht) R) T E)
  {φ : R ⟶ A.algebra} (j : MapOver (X ◁ testHom φ) (cutWhole A c₀) E)
  {r : discOver k R ⟶ E.tot} {p : puncturedDiscOver k R ⟶ T.tot}
  (hp : p ≫ q.hom = puncturedDiscInclusion k R ≫ r)
  (hr : chartOn C ht hC ≫ C.frame ≫ (discToCut y (firstNode C) h₀).hom ≫ j.hom =
    discOverMap (φ ≫ toDiscAlgebra y) ≫ r)
  {p' : puncturedDiscOver k A.algebra ⟶ (T.pullback ((pointCover ht).off.map φ.op)).tot}
  (hp₁ : p' ≫ T.pullbackFst ((pointCover ht).off.map φ.op) = puncturedDiscOverMap φ ≫ p)
  (hp₂ : p' ≫ (T.pullback ((pointCover ht).off.map φ.op)).proj =
    (pointCover ht).toOff.app (op A.algebra))

include hp hr hp₁ hp₂ in
/-- Off the point the frames agree. -/
theorem point_nodeMapOver :
    puncturedDiscOverMap (toDiscAlgebra y) ≫ p' ≫ (nodeMapOver q hN h₀' j).hom =
      chartOff C ht hC ≫ offFrame C ≫ (y.restriction C.offNode).torsor.hom := by
  refine ((nodeToCut h₀').comp j).isPullback.hom_ext ?_ ?_
  · have h₁ := nodeMapOver_hom q hN h₀' j
    have h₂ : offFrame C ≫ (y.restriction C.offNode).torsor.hom ≫ (nodeToCut h₀').hom =
        discMap (firstNode_le_offNode C) ≫ C.frame ≫
          (discToCut y (firstNode C) h₀).hom := by
      have := sectionAt_nodeToCut y h₀ C.frame_proj (firstNode_le_offNode C) ⟨0, trivial⟩ h₀'
      exact (Category.assoc _ _ _).symm.trans this
    have h₃ : chartOff C ht hC ≫ discMap (firstNode_le_offNode C) =
        puncturedDiscInclusion k _ ≫ chartOn C ht hC := chartOff_comp C ht hC
    show (puncturedDiscOverMap (toDiscAlgebra y) ≫ p' ≫ (nodeMapOver q hN h₀' j).hom) ≫
        (nodeToCut h₀').hom ≫ j.hom =
      (chartOff C ht hC ≫ offFrame C ≫ (y.restriction C.offNode).torsor.hom) ≫
        (nodeToCut h₀').hom ≫ j.hom
    have h₄ : puncturedDiscOverMap (toDiscAlgebra y) ≫ puncturedDiscOverMap φ ≫ p ≫ q.hom =
        puncturedDiscInclusion k _ ≫ discOverMap (φ ≫ toDiscAlgebra y) ≫ r := by
      rw [hp, ← Category.assoc, ← puncturedDiscOverMap_comp', ← Category.assoc,
        puncturedDiscOverMap_comp, Category.assoc]
    rw [Category.assoc, Category.assoc, h₁, ← Category.assoc p', hp₁, Category.assoc, h₄, ← hr,
      Category.assoc, Category.assoc]
    have h₅ := congrArg (chartOff C ht hC ≫ · ≫ j.hom) h₂
    simp only [Category.assoc] at h₅
    refine Eq.trans ?_ h₅.symm
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h₃.symm).trans (Category.assoc _ _ _))
  · have h₁ := (nodeMapOver q hN h₀' j).isPullback.w
    have h₂ := (y.restriction C.offNode).torsor.isPullback.w
    show (puncturedDiscOverMap (toDiscAlgebra y) ≫ p' ≫ (nodeMapOver q hN h₀' j).hom) ≫
        (A.torsor _).proj =
      (chartOff C ht hC ≫ offFrame C ≫ (y.restriction C.offNode).torsor.hom) ≫ (A.torsor _).proj
    have h₃ : (offFrame C ≫ (y.restriction C.offNode).torsor.hom) ≫ (A.torsor _).proj =
        (y.restriction C.offNode).base := by
      rw [Category.assoc, h₂, ← Category.assoc]
      exact (congrArg (· ≫ _) (ChainMoves.sectionAt_proj (firstNode_le_offNode C) _
        C.frame_proj)).trans (Category.id_comp _)
    have h₄ := (exists_offToNode ht hN).choose_spec
    have h₅ := ((pointCover ht).isPullback (op A.algebra)).w
    have h₆ : chartOn C ht hC ≫ (y.restriction (firstNode C)).base ≫ nodeι A.points _ =
        discOverMap (toDiscAlgebra y) ≫ discMapOver ht A.algebra :=
      chartOn_comp ht hC (y.restriction (firstNode C)).isDiscToCurve
    have h₇ := discMap_restriction y (firstNode_le_offNode C)
    have h₈ : chartOff C ht hC ≫ discMap (firstNode_le_offNode C) =
        puncturedDiscInclusion k _ ≫ chartOn C ht hC := chartOff_comp C ht hC
    rw [Category.assoc, Category.assoc, h₁, ← Category.assoc p', hp₂, Category.assoc, h₃]
    refine graphsComplement.hom_ext ?_
    have h₉ : ((pointCover ht).toOff.app (op A.algebra) ≫ (exists_offToNode ht hN).choose) ≫
        nodeι A.points _ = puncturedDiscInclusion k A.algebra ≫ discMapOver ht A.algebra :=
      (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₄).trans h₅)
    refine (Category.assoc _ _ _).trans
      ((congrArg (puncturedDiscOverMap (toDiscAlgebra y) ≫ ·) h₉).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ discMapOver ht A.algebra)
      (puncturedDiscOverMap_comp (toDiscAlgebra y))).trans ((Category.assoc _ _ _).trans ?_))
    refine (congrArg (_ ≫ ·) h₆.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) h₈.symm).trans ((Category.assoc _ _ _).trans ?_)))
    exact (congrArg (_ ≫ ·) h₇).trans (Category.assoc _ _ _).symm

/-- The last bundle on the disc in that on the curve. -/
def lastToCut : MapOver ((y.restriction (lastNode C)).base ≫ nodeι A.points _)
    (C.point.chain.torsor (lastNode C)) (cutWhole A c₁) :=
  discToCut y (lastNode C) h₁

omit [IsAlgClosed k] in
/-- The bundle off the point of a disc in the last one, through its restriction to the disc. -/
theorem offNode_nodeToCut : (y.restriction C.offNode).torsor.hom ≫ (nodeToCut h₁').hom =
    (C.point.chain.restrict ((ChainPoint.endNode C.isHecke).around_le_offPoints Set.univ)).hom ≫
      (lastToCut y h₁).hom := by
  have h₂ := y.naturality ((ChainPoint.endNode C.isHecke).around_le_offPoints Set.univ)
    ⟨0, trivial⟩
  have h₃ := restrict_nodeToCut h₁ (y.operation.lift_mono (ColourChain.node_mono _
    ((ChainPoint.endNode C.isHecke).around_le_offPoints Set.univ))
      (ColourChain.node_support_nonempty _ ⟨0, trivial⟩))
  rw [← h₃, ← Category.assoc, ← h₂]
  exact Category.assoc _ _ _

include hp hr hp₁ hp₂ in
/-- The frame off the point, in the last bundle. -/
theorem point_cutMapOver :
    puncturedDiscOverMap (toDiscAlgebra y) ≫ p' ≫ (cutMapOver q hN h₀' h₁' j).hom =
      (chartOff C ht hC ≫ lastFrame C) ≫ (lastToCut y h₁).hom := by
  have h₂ := point_nodeMapOver ht hC y h₀ h₀' hN q j hp hr hp₁ hp₂
  have h₃ := offNode_nodeToCut y h₁ h₁'
  rw [cutMapOver_hom, ← Category.assoc p', ← Category.assoc, h₂, Category.assoc, Category.assoc, h₃]
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm

/-- A section of the last bundle on the disc gives one on the disc of power series. -/
theorem disc_section_proj [IsIso (toDiscAlgebra y)]
    {s : discOver k C.point.chain.algebra ⟶ (C.point.chain.torsor (lastNode C)).tot}
    (hs : s ≫ (C.point.chain.torsor (lastNode C)).proj = chartOn C ht hC) :
    (discOverMap (inv (toDiscAlgebra y)) ≫ s ≫ (lastToCut y h₁).hom) ≫ (cutWhole A c₁).proj =
      discMapOver ht A.algebra := by
  have hi : discOverMap (inv (toDiscAlgebra y)) ≫ discOverMap (toDiscAlgebra y) =
      𝟙 (discOver k A.algebra) := by
    rw [← discOverMap_comp, IsIso.hom_inv_id, discOverMap_id]
  have h₂ := (lastToCut y h₁).isPullback.w
  have h₃ := chartOn_comp ht hC (y.restriction (lastNode C)).isDiscToCurve
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans ((congrArg (s ≫ ·) h₂).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hs).trans h₃))))).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hi).trans (Category.id_comp _))

include h₁ hp hr hp₁ hp₂ in
/-- **The last bundle has a frame** that the loop makes of that of the first one. -/
theorem exists_frame_of_pointClass [Algebra.FinitePresentation k H] [IsIso (toDiscAlgebra y)]
    {c : puncturedDiscOver k C.point.chain.algebra ⟶ hopfGroup k H}
    {c' : puncturedDiscOver k A.algebra ⟶ hopfGroup k H}
    (hc : (puncturedDiscOverMap (inv (toDiscAlgebra y)) ≫ c) * c' = 1)
    (h : pointClass C ht hC =
      (TrivialisedTorsor.ofSection (puncturedDiscInclusion k C.point.chain.algebra) c).toClass) :
    ∃ s : discOver k A.algebra ⟶ (cutWhole A c₁).tot,
      s ≫ (cutWhole A c₁).proj = discMapOver ht A.algebra ∧
        (lift p' c' ≫ (T.pullback ((pointCover ht).off.map φ.op)).act) ≫
          (cutMapOver q hN h₀' h₁' j).hom = puncturedDiscInclusion k _ ≫ s := by
  obtain ⟨s, hs, hs'⟩ := exists_section_of_pointClass_eq ht hC h
  have hi : puncturedDiscOverMap (inv (toDiscAlgebra y)) ≫ puncturedDiscOverMap (toDiscAlgebra y) =
      𝟙 (puncturedDiscOver k A.algebra) := by
    rw [← puncturedDiscOverMap_comp', IsIso.hom_inv_id, puncturedDiscOverMap_id]
  refine ⟨_, disc_section_proj ht hC y h₁ hs, ?_⟩
  have h₂ := point_cutMapOver ht hC y h₀ h₁ h₀' h₁' hN q j hp hr hp₁ hp₂
  refine lift_act_comp_eq (cutMapOver q hN h₀' h₁' j) (lastToCut y h₁)
    (puncturedDiscOverMap_comp (inv (toDiscAlgebra y))) hc ?_
  rw [hs', ← h₂, ← Category.assoc, hi, Category.id_comp]

end Frame

end SatakeTheory.MainEquivalence
