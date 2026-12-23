import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.PairProfile
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FrameLoopPoints
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TorsorClosed

/-!
# The charts of the torsor of the family

The twisted graphs with lattice in the chart at `t ^ l` are the graphs of the chart over the points
of loops.  So the closed points of the torsor are the twisted graphs, its lattices lie in the
included closure of the points of loops, and the charts of graphs are source charts for its
complement over the complement of that closure.

## Main definitions

* `LanglandsSatake.familyTorsorChart`: the source chart over a cell.

## Main results

* `LanglandsSatake.familyTorsor_inter_closedPoints`: the closed points of the torsor.
* `LanglandsSatake.familyLattice_mem_of_mem_familyTorsor`: the lattices of the torsor.
* `LanglandsSatake.exists_finite_cover_cellOpen`: finitely many cells suffice.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement ClassicalLanglands DerivedGeometry
  HopfAlgebra ClassicalLanglands.ProperComparison

open scoped Polynomial

open Polynomial (X)

open LanglandsStatement.MatrixRealisation (cellColumns cellFrame cellOpen cellColumns_injective)

open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] smooth_line smooth_coordinates

attribute [local instance] AlgebraicGeometry.zariskiTopologyPoints

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  (ρ : MatrixRealisation k H) {N : ℕ} {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) (a : ℕ)

omit [IsAlgClosed k] [CharZero k] in
/-- A rational point of the line is the value of its coordinate. -/
theorem baseMap_eq_of_apply_X {φ φ' : k[X] →ₐ[k] k} (h : φ X = φ' X) :
    baseMap k φ = baseMap k φ' := by
  rw [Polynomial.algHom_ext h]

include hG in
/-- **A twisted graph of a loop with point in a chart is a graph of the chart over that point.** -/
theorem exists_point_chartGraph_eq {l : Λ →+ ℤ} (hl : ρ.IsBounded N (P.loopPoint l))
    {φ : k[X] →ₐ[k] k} {x : baseOver k k ⟶ graphAmbient ρ a (N + a)} {y : LoopGroup k H k}
    {η : ArcGroup k H k} (hy : y ∈ polynomialLoops k H) (hyN : ρ.IsBounded N y)
    (hmem : ρ.loopClosedPoint N y ∈ cellOpen F l N)
    (hx : ∀ j, ∃ B, scaledFrame N B = ρ.matrix y j ∧
      IsPointOf
        (x ≫ graphProj ρ a (N + a) j ≫
          graphFactorι k (ρ.Slots j a) (ρ.Slots j (N + a))).left
        (Grassmannian.orth (twistedGraph ρ a (N + a) N j (φ X) B η))) :
    ∃ z : baseOver k k ⟶
        (affineJetScheme k H (2 * a) ⨯ baseOver k (ChartRing ρ (cellColumns F l N))) ⨯
          baseOver k k[X],
      z ≫ chartGraph ρ F hl a = prod.lift x (baseMap k φ) ∧
        z ≫ chartPoint' ρ F a = prod.lift (ρ.loopPoint N y) (baseMap k φ) := by
  obtain ⟨φ', ψ, hfst, hX, hpt⟩ :=
    exists_chartJetPoint_eq ρ F hl a hG hy hyN hmem (φ X) η x hx
  have hsnd : chartJetPoint ρ F a φ' ψ ≫ prod.snd = baseMap k φ := by
    rw [chartJetPoint_snd ρ F hl a φ' ψ]
    exact baseMap_eq_of_apply_X (by simpa using hX)
  refine ⟨chartJetPoint ρ F a φ' ψ, Limits.prod.hom_ext ?_ ?_, Limits.prod.hom_ext ?_ ?_⟩
  · rw [prod.lift_fst, Category.assoc]
    exact hfst
  · rw [prod.lift_snd, Category.assoc, chartGraph_snd]
    exact hsnd
  · rw [prod.lift_fst, Category.assoc, chartPoint', prod.map_fst]
    refine Over.OverMorphism.ext (ext_of_apply_closedPoint_eq (ρ.latticeAmbient N k).hom
      (by rw [Over.w]; simp) (by rw [Over.w]; simp) ?_)
    exact hpt
  · rw [prod.lift_snd, Category.assoc, chartPoint', prod.map_snd, Category.comp_id]
    exact hsnd

include hG in
/-- **The graphs of a chart over the points of loops are twisted graphs.** -/
theorem chartGraph_mem_twistedPoints {l : Λ →+ ℤ} (hl : ρ.IsBounded N (P.loopPoint l))
    (z : baseOver k k ⟶
      (affineJetScheme k H (2 * a) ⨯ baseOver k (ChartRing ρ (cellColumns F l N))) ⨯
        baseOver k k[X]) {g : LoopGroup k H k} (hg : ρ.IsBounded N g)
    (hz : z ≫ chartPoint' ρ F a ≫ prod.fst = ρ.loopPoint N g) :
    (z ≫ chartGraph ρ F hl a).left (IsLocalRing.closedPoint k) ∈
      twistedPoints ρ a (N + a) N (X : k[X]) := by
  obtain ⟨φ, ψ, rfl⟩ := exists_chartJetPoint ρ F a z
  refine ⟨ψ.comp (Polynomial.aeval (R := k) X),
    chartJetPoint ρ F a φ ψ ≫ chartGraph ρ F hl a ≫ prod.fst, ?_, ?_⟩
  · rw [AlgHom.comp_apply, Polynomial.aeval_X]
    refine isTwistedLoopGraph_chartJetPoint ρ F hl a φ ψ hG hg ?_
    rw [← chartJetPoint_chartHom ρ F a φ ψ, MatrixRealisation.loopClosedPoint, ← hz, chartPoint',
      prod.map_fst]
  · have h : chartJetPoint ρ F a φ ψ ≫ chartGraph ρ F hl a =
        prod.lift (chartJetPoint ρ F a φ ψ ≫ chartGraph ρ F hl a ≫ prod.fst)
          (baseMap k (ψ.comp (Polynomial.aeval (R := k) X))) := by
      refine Limits.prod.hom_ext ?_ ?_
      · rw [prod.lift_fst, Category.assoc]
      · rw [prod.lift_snd, Category.assoc, chartGraph_snd, chartJetPoint_snd ρ F hl a φ ψ]
    rw [h]

variable [Algebra.Smooth k (JetAlgebra k H (2 * a))]

include F hG in
/-- **The closed points of the torsor are the twisted graphs.** -/
theorem familyTorsor_inter_closedPoints :
    (familyTorsor ρ a (N + a) N (X : k[X]) :
        Set (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]).left) ∩ closedPoints _ ⊆
      twistedPoints ρ a (N + a) N (X : k[X]) :=
  familyTorsor_inter_closedPoints_subset ρ F a hG
    (fun _ hl _ _ _ _ hy hyN hmem hx => exists_point_chartGraph_eq hG ρ F a hl hy hyN hmem hx)
    fun _ hl z _ hg hz => chartGraph_mem_twistedPoints hG ρ F a hl z hg hz

variable (hf : (rootPolynomial (X : k[X]) a).Monic)
  (hfa : (rootPolynomial (X : k[X]) a).natDegree = a)

include F hG in
omit [Algebra.Smooth k (JetAlgebra k H (2 * a))] in
/-- The lattice of a twisted graph is the included point of its loop. -/
theorem exists_loop_of_mem_twistedPoints {o : (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]).left}
    (ho : o ∈ twistedPoints ρ a (N + a) N (X : k[X])) :
    ∃ (b : (ρ.latticeAmbient N k ⨯ baseOver k k[X]).left) (y : LoopGroup k H k), ρ.IsBounded N y ∧
      (familyLattice ρ (N + a) (rootPolynomial (X : k[X]) a) hf hfa).left o =
        (familyInclusion ρ rfl (X ^ N) (rootPolynomial (X : k[X]) a)
          (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa).left b ∧
      (prod.fst : ρ.latticeAmbient N k ⨯ baseOver k k[X] ⟶ _).left b = ρ.loopClosedPoint N y ∧
      ∀ {l : Λ →+ ℤ} (hl : ρ.IsBounded N (P.loopPoint l)),
        ρ.loopClosedPoint N y ∈ cellOpen F l N → o ∈ Set.range (chartGraph ρ F hl a).left := by
  obtain ⟨φ, x, ⟨y, hy, hyN, η, hx⟩, rfl⟩ := ho
  obtain ⟨l, hl, hcell⟩ := exists_cellOpen_of_isBounded ρ F hG hyN
  obtain ⟨z, hz, hzp⟩ := exists_point_chartGraph_eq hG ρ F a hl hy hyN hcell hx
  refine ⟨(prod.lift (ρ.loopPoint N y) (baseMap k φ)).left (IsLocalRing.closedPoint k), y, hyN,
    ?_, ?_, fun hl' hmem => ?_⟩
  · change (prod.lift x (baseMap k φ) ≫ familyLattice ρ (N + a) _ hf hfa).left _ =
      (prod.lift (ρ.loopPoint N y) (baseMap k φ) ≫ familyInclusion ρ rfl _ _ _ _ hf hfa).left _
    rw [← hz, Category.assoc, chartGraph_familyLattice ρ F hl a hf hfa, reassoc_of% hzp]
  · change (prod.lift (ρ.loopPoint N y) (baseMap k φ) ≫ prod.fst).left _ = _
    rw [prod.lift_fst]
    rfl
  · obtain ⟨z', hz', -⟩ := exists_point_chartGraph_eq hG ρ F a hl' hy hyN hmem hx
    exact ⟨_, congrArg (fun f : baseOver k k ⟶ _ => f.left (IsLocalRing.closedPoint k)) hz'⟩

include F hG in
omit [Algebra.Smooth k (JetAlgebra k H (2 * a))] in
/-- **The lattices of the torsor** lie in the included closure of the points of loops. -/
theorem familyLattice_mem_of_mem_familyTorsor
    {o : (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]).left}
    (ho : o ∈ familyTorsor ρ a (N + a) N (X : k[X])) :
    (familyLattice ρ (N + a) (rootPolynomial (X : k[X]) a) hf hfa).left o ∈
      (familyInclusion ρ rfl (X ^ N) (rootPolynomial (X : k[X]) a)
          (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa).left ''
        ((prod.fst : ρ.latticeAmbient N k ⨯ baseOver k k[X] ⟶ _).left ⁻¹'
          closure (ρ.levelPoints N Set.univ)) := by
  have : IsClosedImmersion (familyInclusion ρ rfl (X ^ N) (rootPolynomial (X : k[X]) a)
      (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa).left :=
    isClosedImmersion_familyInclusion ρ rfl _ _ _ _ _ _
  refine closure_minimal (fun o' ho' => ?_)
    (((Scheme.Hom.isClosedEmbedding _).isClosedMap _
      (isClosed_closure.preimage (Scheme.Hom.continuous _))).preimage (Scheme.Hom.continuous _)) ho
  obtain ⟨b, y, hy, hb, hπ, -⟩ := exists_loop_of_mem_twistedPoints hG ρ F a hf hfa ho'
  exact ⟨b, show _ ∈ closure _ from hπ ▸ subset_closure ⟨y, ⟨hy, trivial⟩, rfl⟩, hb.symm⟩

/-- The complement of the closure of the points of loops. -/
def loopFreeOpen (ρ : MatrixRealisation k H) (N : ℕ) : (ρ.latticeAmbient N k).left.Opens :=
  ⟨(closure (ρ.levelPoints N Set.univ))ᶜ, isClosed_closure.isOpen_compl⟩

/-- The complement of the torsor. -/
def torsorFreeOpen (ρ : MatrixRealisation k H) (N a : ℕ) :
    (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]).left.Opens :=
  ⟨(familyTorsor ρ a (N + a) N (X : k[X]) : Set _)ᶜ,
    (familyTorsor ρ a (N + a) N (X : k[X])).isClosed.isOpen_compl⟩

include hG in
/-- Over a cell the torsor is in the chart of graphs. -/
theorem mem_range_chartGraphMap_of_mem_familyTorsor {l : Λ →+ ℤ}
    (hl : ρ.IsBounded N (P.loopPoint l))
    {o : (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj.left}
    (hoU : o ∈ chartGraphOpen (N := N) ρ F (l := l) a hf hfa)
    (ho : o ∈ (torsorFreeOpen ρ N a : Set (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]).left)ᶜ) :
    o ∈ Set.range (toSchemeHom (chartGraphMap ρ F hl a)) := by
  have := isClosedImmersion_openLift_chartGraphMap ρ F hl a hf hfa
  have hcl := closure_range_inter_subset _ (openLift (chartGraphMap ρ F hl a)
    (chartGraphOpen (N := N) ρ F (l := l) a hf hfa) (range_chartGraphMap_subset ρ F hl a hf hfa))
  rw [openLift_comp] at hcl
  refine hcl ⟨?_, hoU⟩
  refine mem_closure_iff.2 fun V hV hoV => ?_
  obtain ⟨o', ⟨hV', hU'⟩, ho'⟩ := mem_closure_iff.1 (not_not.1 ho) _
    (hV.inter (chartGraphOpen (N := N) ρ F (l := l) a hf hfa).2) ⟨hoV, hoU⟩
  obtain ⟨b, y, -, hb, hπ, hrange⟩ := exists_loop_of_mem_twistedPoints hG ρ F a hf hfa ho'
  exact ⟨o', hV', hrange hl (hπ ▸ (mem_familyOpen _ _ _).1 hU' b hb.symm)⟩

omit [IsAlgClosed k] [CharZero k] in
/-- A point of a variety as a point over the base, with its values. The two spectra of the field
are only compared through `Spec k`: comparing their structure maps is dear for the kernel. -/
theorem exists_basePoint {W : SmoothVariety k} (x : point (k := k) ⟶ W) :
    ∃ z : baseOver k k ⟶ W.obj, ∀ {W' : SmoothVariety k} (f : W ⟶ W'),
      pointImage (x ≫ f) = (z ≫ f.hom).left (IsLocalRing.closedPoint k) := by
  let g : Spec (CommRingCat.of k) ⟶ W.obj.left := toSchemeHom x
  have hg : g ≫ W.obj.hom = 𝟙 (Spec (CommRingCat.of k)) := Over.w x.hom
  have h1 : Spec.map (CommRingCat.ofHom (algebraMap k k)) = 𝟙 (Spec (CommRingCat.of k)) := by simp
  refine ⟨Over.homMk g (hg.trans h1.symm), fun {W'} f => ?_⟩
  exact congrArg (fun p : Spec (CommRingCat.of k) => f.hom.left (g p))
    (Subsingleton.elim (α := Spec (CommRingCat.of k)) _ _)

include hG in
/-- A point of a chart with graph off the torsor is off the points of loops. -/
theorem pointImage_mem_loopFreeOpen {l : Λ →+ ℤ} (hl : ρ.IsBounded N (P.loopPoint l))
    (x : point (k := k) ⟶
      prodVariety (chartSourceVariety (N := N) ρ F (l := l) a) (parameterVariety k k[X]))
    (hx : pointImage (x ≫ chartGraphMap ρ F hl a) ∈ torsorFreeOpen ρ N a) :
    pointImage (x ≫ prodVarietyFst _ _ ≫ chartPointMap ρ F a) ∈ loopFreeOpen ρ N := by
  by_contra hoff
  have hpt : pointImage (x ≫ prodVarietyFst _ _ ≫ chartPointMap ρ F a) ∈
      closure (ρ.levelPoints N Set.univ) := by_contra fun h => hoff h
  obtain ⟨g, ⟨hg, -⟩, hgx⟩ :=
    (ρ.closure_levelPoints_inter_closedPoints_eq hG P isClosed_univ).subset
      ⟨hpt, pointImage_mem_closedPoints (x ≫ prodVarietyFst _ _ ≫ chartPointMap ρ F a)⟩
  obtain ⟨z, hz⟩ := exists_basePoint x
  refine hx ((hz (chartGraphMap ρ F hl a)).symm ▸ subset_closure ?_)
  refine chartGraph_mem_twistedPoints hG ρ F a hl z hg (Over.OverMorphism.ext
    (ext_of_apply_closedPoint_eq (ρ.latticeAmbient N k).hom (by rw [Over.w]; simp)
      (by rw [Over.w]; simp) ?_))
  rw [chartPoint', prod.map_fst]
  exact (hz (prodVarietyFst _ _ ≫ chartPointMap ρ F a)).symm.trans hgx.symm

include hG in
/-- The graphs over a cell are off the torsor or in the chart. -/
theorem mem_torsorFreeOpen_or_mem_range {l : Λ →+ ℤ} (hl : ρ.IsBounded N (P.loopPoint l))
    (o : (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj.left)
    (ho : o ∈ chartGraphOpen (N := N) ρ F (l := l) a hf hfa) :
    o ∈ torsorFreeOpen ρ N a ∨ o ∈ Set.range (toSchemeHom (chartGraphMap ρ F hl a)) :=
  or_iff_not_imp_left.2 fun hD =>
    mem_range_chartGraphMap_of_mem_familyTorsor hG ρ F a hf hfa hl ho hD

include hG in
/-- **The source chart of the torsor over a cell.** -/
def familyTorsorChart {l : Λ →+ ℤ} (hl : ρ.IsBounded N (P.loopPoint l)) :
    SourceChart (rootLatticeMap ρ a hf hfa) (rootInclusionMap ρ a hf hfa) (torsorFreeOpen ρ N a)
      (loopFreeOpen ρ N) (cellOpen F l N) :=
  chartSourceChart ρ F hl a hf hfa _ _ (pointImage_mem_loopFreeOpen hG ρ F a hl)
    (mem_torsorFreeOpen_or_mem_range hG ρ F a hf hfa hl)

omit [Algebra.Smooth k (JetAlgebra k H (2 * a))] in
include hG in
/-- **Finitely many cells and the complement of the points of loops cover the ambient.** -/
theorem exists_finite_cover_cellOpen (N : ℕ) :
    ∃ t : Finset (Λ →+ ℤ), (∀ l ∈ t, ρ.IsBounded N (P.loopPoint l)) ∧
      ∀ v : (ρ.latticeAmbient N k).left,
        v ∈ loopFreeOpen ρ N ∨ ∃ l ∈ t, v ∈ cellOpen F l N := by
  classical
  have : QuasiCompact (ρ.latticeAmbient N k).hom := (ambientVariety ρ N).property.2.2
  have : CompactSpace (ρ.latticeAmbient N k).left :=
    (quasiCompact_iff_compactSpace _).1 (ambientVariety ρ N).property.2.2
  obtain ⟨t, ht⟩ := isClosed_closure.isCompact.elim_finite_subcover
    (fun l : {l : Λ →+ ℤ // ρ.IsBounded N (P.loopPoint l)} =>
      (cellOpen F l.1 N : Set (ρ.latticeAmbient N k).left))
    (fun l => (cellOpen F l.1 N).2) (s := closure (ρ.levelPoints N Set.univ)) fun v hv => by
      obtain ⟨l, hl, hvl⟩ := exists_cellOpen_of_mem_closure ρ F hG hv
      exact Set.mem_iUnion.2 ⟨⟨l, hl⟩, hvl⟩
  refine ⟨t.image Subtype.val, fun l hl => ?_, fun v => ?_⟩
  · obtain ⟨⟨l', hl'⟩, -, rfl⟩ := Finset.mem_image.1 hl
    exact hl'
  · refine or_iff_not_imp_left.2 fun hv => ?_
    obtain ⟨l, hlt, hvl⟩ := Set.mem_iUnion₂.1 (ht (not_not.1 hv))
    exact ⟨l.1, Finset.mem_image_of_mem _ hlt, hvl⟩

end SatakePackage.LanglandsSatake

end
