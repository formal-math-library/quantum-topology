import Canon.LanglandsStatement.CrossChain
import Canon.Lemmas.SatakeTheory.HeckeKernel.ChainModification
import Canon.Lemmas.SatakeTheory.Tori.Modification.DiscOrder

/-!
# The position of a modification of bundles on a curve and their degrees

A chain on a curve at a rational point with one modification restricts to the disc around the point
of the curve, where a trivialisation of the first bundle makes it a point of the Grassmannian.  If
that has position `l`, then the degree of the first bundle along a character is that of the last one
plus the pairing of the character with `l`.

## Main results

* `SatakeTheory.Tori.degree_eq_add_of_shape`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
open AlgebraicGeometry AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands LanglandsStatement LanglandsTheory LanglandsSpectral
open SatakeTheory.HeckeKernel
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open scoped MonObj

namespace SatakeTheory.Tori

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Maps of torsors commute with the translations of points. -/
theorem lift_act_mapOver {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' Z : Over B}
    {Q : SchemeTorsor G Y'} {P : SchemeTorsor G Y} {f : Y' ⟶ Y} (m : MapOver f Q P) (q : Z ⟶ Q.tot)
    (g : Z ⟶ G) : lift (q ≫ m.hom) g ≫ P.act = (lift q g ≫ Q.act) ≫ m.hom := by
  rw [Category.assoc, m.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd]

section Restriction

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {A : GlobalChain.{u, u + 1} X G}
  {d : GlobalCut A.operation} {N N' : GlobalNode A.operation}

/-- The maps to the bundle at a cut commute with restriction. -/
theorem restrict_nodeToCut (h : d.1 ≤ N) (h' : N ≤ N') :
    (A.restrict h').hom ≫ (nodeToCut h).hom = (nodeToCut (h.trans h')).hom := by
  refine ((A.torsor d.1).isPullback_pullbackFst (d.1.wholeCurve A.points d.2)).hom_ext ?_ ?_
  · rw [Category.assoc, nodeToCut_fst, nodeToCut_fst, A.restrict_trans]
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (nodeToCut h).isPullback.w).trans ?_)
    rw [← Category.assoc, (A.restrict h').isPullback.w, Category.assoc, restrictDomain_nodeι]
    exact (nodeToCut (h.trans h')).isPullback.w.symm

variable {C : ChainPoint.{u, u + 1} X G} {τ : ColourOperation.{u + 1}}
  {e : C.operation = ColourOperation.toFactorisation.obj τ} (x : CrossChain A ⟨τ, C, e⟩)
  {n m : ChainNode C.operation} (hm : d.1 ≤ x.operation.lift (ColourChain.node ⟨τ, C, e⟩ m))
  {t : ChainMoves.Disc C m ⟶ (C.torsor m).tot} (ht : t ≫ (C.torsor m).proj = 𝟙 _)

include ht in
/-- A section of a bundle on the disc, read on the whole curve. -/
theorem section_nodeToCut_proj :
    (t ≫ (x.restriction m).torsor.hom ≫ (nodeToCut hm).hom) ≫ (cutWhole A d).proj =
      (x.restriction m).base ≫ graphsComplementι _ := by
  rw [Category.assoc, Category.assoc, (nodeToCut hm).isPullback.w,
    ← Category.assoc (x.restriction m).torsor.hom, (x.restriction m).torsor.isPullback.w,
    Category.assoc, ← Category.assoc t, ht]
  exact Category.id_comp _

/-- Sections restrict on the disc as on the curve. -/
theorem sectionAt_nodeToCut (h : m ≤ n) (hn : n.support.Nonempty)
    (hn' : d.1 ≤ x.operation.lift (ColourChain.node ⟨τ, C, e⟩ n)) :
    (ChainMoves.sectionAt h t ht ≫ (x.restriction n).torsor.hom) ≫ (nodeToCut hn').hom =
      ChainMoves.discMap h ≫ t ≫ (x.restriction m).torsor.hom ≫ (nodeToCut hm).hom := by
  rw [← restrict_nodeToCut hm (x.operation.lift_mono (ColourChain.node_mono ⟨τ, C, e⟩ h)
    (ColourChain.node_support_nonempty ⟨τ, C, e⟩ hn)), Category.assoc,
    ← Category.assoc (x.restriction n).torsor.hom]
  refine (congrArg (fun f => _ ≫ f ≫ (nodeToCut hm).hom) (x.naturality h hn).symm).trans ?_
  rw [Category.assoc, ← Category.assoc, ChainMoves.sectionAt_restrict, Category.assoc]

end Restriction

section Points

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {ρ : ModuleOperation.{u + 1}} {R : CommAlgCat.{u} k} {y : Fin ρ.tgt.size → (testScheme R ⟶ X)}
  {N : GlobalNode ρ} {z : testScheme R ⟶ X}

/-- The part of the curve of a node with one punctured point is the complement of its graph. -/
theorem range_nodeι (h : N.puncturedPoints y = {z}) :
    Set.range (nodeι y N).left.base = (Set.range (lift z (𝟙 (testScheme R))).left.base)ᶜ := by
  refine (Scheme.Opens.range_ι _).trans (Set.ext fun t =>
    (mem_graphsComplementOpens (fun p : {p // p ∈ N.puncturedPoints y} => p.1) t).trans ?_)
  rw [Set.mem_compl_iff, Over.lift_left]
  exact ⟨fun ht => ht ⟨z, h ▸ Finset.mem_singleton_self _⟩, fun ht p =>
    (congrArg (fun q : testScheme R ⟶ X => t ∉ Set.range
      (Limits.pullback.lift q.left (𝟙 _) (by simp) : _ ⟶ Limits.pullback X.hom _).base)
      (Finset.mem_singleton.1 (h ▸ p.2))).mpr ht⟩

end Points

section Position

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {l : Λ →+ ℤ} {C : RootedGrassmannianPoint k H X 0}
  {A : GlobalChain.{u, u + 1} X (hopfGroup k H)} {τ : ColourOperation.{u + 1}}
  {e : C.point.chain.operation = ColourOperation.toFactorisation.obj τ}
  (x : CrossChain A ⟨τ, C.point.chain, e⟩)

include e in
omit [IsAlgClosed k] in
/-- The colour has one label. -/
theorem subsingleton_label : Subsingleton
    (FactorisationOperation.Label (ColourOperation.toFactorisation.obj τ)) := by
  rw [← e, C.operation_eq]
  exact inferInstanceAs (Subsingleton (Fin 1))

omit [IsAlgClosed k] in
/-- The disc is that around the point of the curve at the label. -/
theorem points_discOn_eq :
    (C.point.chain.discOn Set.univ).points =
      {testHom x.map ≫ A.points (x.operation.labelMap 0)} := by
  obtain ⟨y, hy⟩ := Finset.card_eq_one.1 (card_points_eq_one C)
  have hm : C.point.chain.points (ColourChain.label ⟨τ, C.point.chain, e⟩ 0) ∈
      (C.point.chain.discOn Set.univ).points := (ChainNode.mem_pointsAt _).2 ⟨_, trivial, rfl⟩
  rw [hy, Finset.mem_singleton] at hm
  exact hy.trans (congrArg _ (hm.symm.trans (x.points_eq 0)))

omit [IsAlgClosed k] in
/-- Off the points of the disc the curve is punctured at that point. -/
theorem puncturedPoints_offNode_eq :
    (x.operation.lift (ColourChain.node ⟨τ, C.point.chain, e⟩ C.offNode)).puncturedPoints
      A.points = {A.points (x.operation.labelMap 0)} := by
  have := subsingleton_label (e := e)
  refine Finset.ext fun p => (GlobalNode.mem_puncturedPoints _).trans ?_
  rw [Finset.mem_singleton]
  constructor
  · rintro ⟨_, ⟨i, -, rfl⟩, rfl⟩
    rw [Subsingleton.elim i 0]
  · rintro rfl
    exact ⟨_, ⟨0, (ColourChain.mem_node_punctured _).2 trivial, rfl⟩, rfl⟩

variable [Nontrivial C.point.chain.algebra] [IsReduced (testScheme A.algebra).left]
  [Subsingleton (testScheme A.algebra).left] {c₀ c₁ : GlobalCut A.operation}
  (h₀ : c₀.1 ≤ x.operation.lift (ColourChain.node ⟨τ, C.point.chain, e⟩
    ((ChainPoint.startNode C.isHecke).around Set.univ)))
  (h₁ : c₁.1 ≤ x.operation.lift (ColourChain.node ⟨τ, C.point.chain, e⟩
    ((ChainPoint.endNode C.isHecke).around Set.univ)))

include h₀ h₁

/-- **The position is the difference of the degrees along every character.** -/
theorem degree_eq_add_of_shape (hC : HasPositionShape C P l) {χ : AddMonoidAlgebra k ℤ →ₐc[k] H}
    {n : ℤ}
    (hn : P.cocharacterHom l (χ (AddMonoidAlgebra.single 1 1)) = AddMonoidAlgebra.single n 1)
    {d d' : ℤ} (hd : HasFibreDegree (characterTorsor χ (cutWhole A c₀)).characterLine d)
    (hd' : HasFibreDegree (characterTorsor χ (cutWhole A c₁)).characterLine d') : d = d' + n := by
  obtain ⟨s, hs, a, ϖ, v, hϖ, hv, hb⟩ := hC
  have hN : C.offNode.support.Nonempty := ⟨0, trivial⟩
  have h₀' := h₀.trans (x.operation.lift_mono (ColourChain.node_mono _ C.startNode_le_offNode)
    (ColourChain.node_support_nonempty _ hN))
  have h₁' := h₁.trans (x.operation.lift_mono (ColourChain.node_mono _
    ((ChainPoint.endNode C.isHecke).around_le_offPoints Set.univ))
      (ColourChain.node_support_nonempty _ hN))
  let N₀ := (ChainPoint.startNode C.isHecke).around Set.univ
  let N₁ := (ChainPoint.endNode C.isHecke).around Set.univ
  have hq := (section_nodeToCut_proj x h₁ hs).trans (discToCurve_eq
    (x.restriction N₁).isDiscToCurve (x.restriction N₀).isDiscToCurve)
  refine degree_eq_add_of_disc χ (punctured_discOn C) (i := C.offHom) rfl (points_discOn_eq x)
    (range_nodeι (puncturedPoints_offNode_eq x)) (nodeToCut h₀') (nodeToCut h₁') hd hd'
    (x.restriction N₀).isDiscToCurve (section_nodeToCut_proj x h₀ C.frame_proj)
    hq
    (g := (functionsTestHom X C.offHom ≫ a) * GrassmannianPoint.cocharacterPoint P l v)
    ((sectionAt_nodeToCut x h₀ C.frame_proj C.startNode_le_offNode hN h₀').trans
      (congrArg (· ≫ _) (discMap_start C))) ?_ (graphsFunctionsIdeal_eq_span hϖ)
    (hv.trans (toPuncturedAt_offHom ϖ).symm) (isUnit_characterAt χ a).unit ?_
  · rw [lift_act_mapOver]
    refine Eq.trans (congrArg (fun f => (f ≫ _) ≫ _) hb) ?_
    exact sectionAt_nodeToCut x h₁ hs _ hN h₁'
  · rw [characterAt_mul, characterAt_cocharacterPoint χ hn]
    exact congrArg (· * _) (characterAt_testHom χ _ a)

end Position

end SatakeTheory.Tori

end
