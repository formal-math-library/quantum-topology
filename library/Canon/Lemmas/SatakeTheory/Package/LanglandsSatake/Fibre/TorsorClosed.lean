import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FamilyTorsorSlices
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.FrameChartImmersion

/-!
# The closed points of the torsor of the family

Suppose that in the charts at translations the twisted graphs are the graphs of the chart over
the points of loops.  The lattices of twisted graphs lie in the closed included locus of loops,
that the charts cover, and a chart is closed in the open over it: so the closure of the twisted
graphs has no other closed points.

## Main results

* `LanglandsSatake.exists_point_of_mem_closedPoints`: rational points at closed points.
* `LanglandsSatake.familyTorsor_inter_closedPoints_subset`.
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

attribute [local instance] smooth_line smooth_coordinates

/-- A closed point of a scheme of finite type is a rational point. -/
theorem exists_point_of_mem_closedPoints {k : Type u} [Field k] [IsAlgClosed k]
    {Z : Over (Spec (CommRingCat.of k))} [LocallyOfFiniteType Z.hom] {x : Z.left}
    (hx : x ∈ closedPoints Z.left) :
    ∃ z : baseOver k k ⟶ Z, z.left (IsLocalRing.closedPoint k) = x :=
  ⟨Over.homMk (pointOfClosedPoint Z.hom x hx) (by
    refine (pointOfClosedPoint_comp Z.hom x hx).trans ?_
    simp), pointOfClosedPoint_apply Z.hom x hx _⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (ρ : MatrixRealisation k H) {N : ℕ} {Λ : Type u}
  [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) (a : ℕ)
  [Algebra.Smooth k (JetAlgebra k H (2 * a))]

/-- **The closed points of the torsor are twisted graphs**, if in each chart the twisted graphs
of the loops of the chart are the graphs of the chart over their points. -/
theorem familyTorsor_inter_closedPoints_subset (hG : HopfAlgebra.IsReductive k H)
    (hin : ∀ (l : Λ →+ ℤ) (hl : ρ.IsBounded N (P.loopPoint l)) (φ : k[X] →ₐ[k] k)
      (x : baseOver k k ⟶ graphAmbient ρ a (N + a)) (y : LoopGroup k H k) (η : ArcGroup k H k),
      y ∈ polynomialLoops k H → ρ.IsBounded N y → ρ.loopClosedPoint N y ∈ cellOpen F l N →
      (∀ j, ∃ B, scaledFrame N B = ρ.matrix y j ∧
        IsPointOf
          (x ≫ graphProj ρ a (N + a) j ≫
            graphFactorι k (ρ.Slots j a) (ρ.Slots j (N + a))).left
          (Grassmannian.orth (twistedGraph ρ a (N + a) N j (φ X) B η))) →
      ∃ z : baseOver k k ⟶
          (affineJetScheme k H (2 * a) ⨯ baseOver k (ChartRing ρ (cellColumns F l N))) ⨯
            baseOver k k[X],
        z ≫ chartGraph ρ F hl a = prod.lift x (baseMap k φ) ∧
          z ≫ chartPoint' ρ F a = prod.lift (ρ.loopPoint N y) (baseMap k φ))
    (hout : ∀ (l : Λ →+ ℤ) (hl : ρ.IsBounded N (P.loopPoint l))
      (z : baseOver k k ⟶
        (affineJetScheme k H (2 * a) ⨯ baseOver k (ChartRing ρ (cellColumns F l N))) ⨯
          baseOver k k[X]) (g : LoopGroup k H k),
      ρ.IsBounded N g → z ≫ chartPoint' ρ F a ≫ prod.fst = ρ.loopPoint N g →
        (z ≫ chartGraph ρ F hl a).left (IsLocalRing.closedPoint k) ∈
          twistedPoints ρ a (N + a) N (X : k[X])) :
    (familyTorsor ρ a (N + a) N (X : k[X]) :
        Set (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]).left) ∩ closedPoints _ ⊆
      twistedPoints ρ a (N + a) N (X : k[X]) := by
  set hf := monic_rootPolynomial (X : k[X]) a
  set hfa := natDegree_rootPolynomial (X : k[X]) a
  let q := familyLattice ρ (N + a) (rootPolynomial (X : k[X]) a) hf hfa
  let e := familyInclusion ρ rfl (X ^ N) (rootPolynomial (X : k[X]) a)
    (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa
  have he : IsClosedImmersion e.left := isClosedImmersion_familyInclusion ρ rfl _ _ _ _ _ _
  have hA : LocallyOfFiniteType (ρ.latticeAmbient N k ⨯ baseOver k k[X]).hom := by
    have := (prodVariety (ambientVariety ρ N) (parameterVariety k k[X])).property.1
    exact inferInstanceAs (LocallyOfFiniteType
      (prodVariety (ambientVariety ρ N) (parameterVariety k k[X])).obj.hom)
  have hB : LocallyOfFiniteType (ρ.latticeAmbient (N + a) k ⨯ baseOver k k[X]).hom := by
    have := (prodVariety (ambientVariety ρ (N + a)) (parameterVariety k k[X])).property.1
    exact inferInstanceAs (LocallyOfFiniteType
      (prodVariety (ambientVariety ρ (N + a)) (parameterVariety k k[X])).obj.hom)
  have hO : LocallyOfFiniteType (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]).hom := by
    have := (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).property.1
    exact inferInstanceAs (LocallyOfFiniteType
      (prodVariety (graphVariety ρ a (N + a)) (parameterVariety k k[X])).obj.hom)
  set L := closure (ρ.loopClosedPoint N '' {g | ρ.IsBounded N g})
  let π : (ρ.latticeAmbient N k ⨯ baseOver k k[X]).left ⟶ (ρ.latticeAmbient N k).left :=
    (prod.fst : ρ.latticeAmbient N k ⨯ baseOver k k[X] ⟶ _).left
  -- the lattice of a twisted graph is the point of its loop
  have hlat : ∀ o ∈ twistedPoints ρ a (N + a) N (X : k[X]), ∃ b g, ρ.IsBounded N g ∧
      q.left o = e.left b ∧ π b = ρ.loopClosedPoint N g ∧
      ∀ (l : Λ →+ ℤ) (hl : ρ.IsBounded N (P.loopPoint l)), π b ∈ cellOpen F l N →
        o ∈ Set.range (chartGraph ρ F hl a).left := by
    rintro _ ⟨φ, x, ⟨y, hy, hyN, η, hx⟩, rfl⟩
    have hπ : π ((prod.lift (ρ.loopPoint N y) (baseMap k φ)).left (IsLocalRing.closedPoint k)) =
        ρ.loopClosedPoint N y := by
      change (prod.lift (ρ.loopPoint N y) (baseMap k φ) ≫ prod.fst).left _ = _
      rw [prod.lift_fst]
      rfl
    obtain ⟨l, hl, hcell⟩ := exists_cellOpen_of_isBounded ρ F hG hyN
    obtain ⟨z, hz, hzp⟩ := hin l hl φ x y η hy hyN hcell hx
    refine ⟨_, y, hyN, ?_, hπ, fun l' hl' hmem => ?_⟩
    · change (prod.lift x (baseMap k φ) ≫ q).left (IsLocalRing.closedPoint k) =
        (prod.lift (ρ.loopPoint N y) (baseMap k φ) ≫ e).left (IsLocalRing.closedPoint k)
      rw [← hz, Category.assoc, chartGraph_familyLattice ρ F hl a hf hfa, reassoc_of% hzp]
    · rw [hπ] at hmem
      obtain ⟨z', hz', -⟩ := hin l' hl' φ x y η hy hyN hmem hx
      exact ⟨_, congrArg (fun f : baseOver k k ⟶ _ => f.left (IsLocalRing.closedPoint k)) hz'⟩
  rintro o ⟨hoE, hoc⟩
  -- the lattice of a limit is the point of a loop
  obtain ⟨b, hbL, hqb⟩ : q.left o ∈ e.left '' (π ⁻¹' L) := by
    refine closure_minimal (s := twistedPoints ρ a (N + a) N (X : k[X])) ?_
      ((e.left.isClosedEmbedding.isClosedMap _ (isClosed_closure.preimage π.continuous)).preimage
        q.left.continuous) hoE
    intro o' ho'
    obtain ⟨b', g, hg, hb', hπ, -⟩ := hlat o' ho'
    exact ⟨b', show π b' ∈ L from hπ ▸ subset_closure ⟨g, hg, rfl⟩, hb'.symm⟩
  obtain ⟨zo, hzo⟩ := exists_point_of_mem_closedPoints hoc
  have hbc : b ∈ closedPoints (ρ.latticeAmbient N k ⨯ baseOver k k[X]).left := by
    have hq : (zo ≫ q).left (IsLocalRing.closedPoint k) = e.left b :=
      (congrArg q.left hzo).trans hqb.symm
    have h := (mem_closedPoints_iff.1 (closedPoint_mem_closedPoints (zo ≫ q))).preimage
      e.left.continuous
    rw [show (zo ≫ q).left.base (IsLocalRing.closedPoint k) = e.left b from hq] at h
    rw [mem_closedPoints_iff]
    convert h using 1
    ext w
    exact ⟨fun h => congrArg e.left h, fun h => e.left.isClosedEmbedding.injective h⟩
  obtain ⟨zb, hzb⟩ := exists_point_of_mem_closedPoints hbc
  obtain ⟨g, hg, hgb⟩ : π b ∈ ρ.loopClosedPoint N '' {g | ρ.IsBounded N g} := by
    refine (closure_boundedPoints_inter_closedPoints hG P ρ le_rfl).subset ⟨hbL, ?_⟩
    have := MatrixRealisation.smooth_latticeAmbient (k := k) ρ N
    rw [← hzb]
    exact closedPoint_mem_closedPoints (zb ≫ prod.fst)
  obtain ⟨l, hl, hcell⟩ := exists_cellOpen_of_isBounded ρ F hG hg
  set U := chartGraphOpen (N := N) ρ F (l := l) a hf hfa
  have hmemU : ∀ {o' : (graphAmbient ρ a (N + a) ⨯ baseOver k k[X]).left}
      {b' : (ρ.latticeAmbient N k ⨯ baseOver k k[X]).left}, q.left o' = e.left b' →
      (o' ∈ U ↔ π b' ∈ cellOpen F l N) := fun {o' b'} h => by
    refine (mem_familyOpen _ _ _).trans ⟨fun hU => hU b' h.symm, fun hb b'' hb'' => ?_⟩
    rwa [e.left.isClosedEmbedding.injective (hb''.trans h)]
  have hoU : o ∈ U := (hmemU hqb.symm).2 (hgb ▸ hcell)
  have hci := isClosedImmersion_openLift_chartGraphMap ρ F hl a hf hfa
  set γ := toSchemeHom (openLift (chartGraphMap ρ F hl a) U
    (range_chartGraphMap_subset ρ F hl a hf hfa))
  have hγ : ∀ z, U.ι (γ z) = (chartGraph ρ F hl a).left z := fun z =>
    congr(toSchemeHom $(openLift_comp (chartGraphMap ρ F hl a) U
      (range_chartGraphMap_subset ρ F hl a hf hfa)) z)
  -- the chart is closed in its open
  obtain ⟨z₀, hz₀⟩ : (⟨o, hoU⟩ : U.toScheme) ∈ Set.range γ := by
    refine hci.isClosedEmbedding.isClosed_range.closure_subset_iff.2 ?_
      (U.ι.isOpenEmbedding.isOpenMap.preimage_closure_subset_closure_preimage hoE :
        (⟨o, hoU⟩ : U.toScheme) ∈ closure (U.ι ⁻¹' twistedPoints ρ a (N + a) N (X : k[X])))
    intro w hw
    obtain ⟨b', g', -, hb', -, hrange⟩ := hlat _ hw
    obtain ⟨z, hz⟩ := hrange l hl ((hmemU hb').1 w.2)
    exact ⟨z, U.ι.isOpenEmbedding.injective ((hγ z).trans hz)⟩
  have hzz : (chartGraph ρ F hl a).left z₀ = o := by
    rw [← hγ, hz₀]
    rfl
  have hS : LocallyOfFiniteType ((affineJetScheme k H (2 * a) ⨯
      baseOver k (ChartRing ρ (cellColumns F l N))) ⨯ baseOver k k[X]).hom := by
    have := (prodVariety (chartSourceVariety (N := N) ρ F (l := l) a)
      (parameterVariety k k[X])).property.1
    exact inferInstanceAs (LocallyOfFiniteType (prodVariety (chartSourceVariety (N := N) ρ F
      (l := l) a) (parameterVariety k k[X])).obj.hom)
  have hz₀c : z₀ ∈ closedPoints ((affineJetScheme k H (2 * a) ⨯
      baseOver k (ChartRing ρ (cellColumns F l N))) ⨯ baseOver k k[X]).left := by
    refine mem_closedPoints_iff.2 ?_
    have h := ((mem_closedPoints_iff.1 hoc).preimage (U.ι.continuous)).preimage γ.continuous
    have hset : γ ⁻¹' (U.ι ⁻¹' {o}) = {z₀} := by
      ext w
      refine ⟨fun hw => hci.isClosedEmbedding.injective ?_, fun hw => ?_⟩
      · rw [hz₀]
        exact U.ι.isOpenEmbedding.injective hw
      · rw [Set.mem_singleton_iff] at hw
        rw [hw]
        exact congrArg U.ι hz₀
    exact (hset ▸ h :)
  obtain ⟨z, hz⟩ := exists_point_of_mem_closedPoints (Z := (affineJetScheme k H (2 * a) ⨯
    baseOver k (ChartRing ρ (cellColumns F l N))) ⨯ baseOver k k[X]) hz₀c
  rw [← hzz, ← hz]
  refine hout l hl z g hg (Over.OverMorphism.ext (ext_of_apply_closedPoint_eq
    (ρ.latticeAmbient N k).hom (by rw [Over.w]; simp) (by rw [Over.w]; simp) ?_))
  have hsq : q.left o = e.left ((chartPoint' (N := N) ρ F (l := l) a).left z₀) := by
    rw [← hzz]
    exact congr($(congrArg Over.Hom.left (chartGraph_familyLattice ρ F hl a hf hfa)) z₀)
  have hb : (chartPoint' (N := N) ρ F (l := l) a).left z₀ = b :=
    e.left.isClosedEmbedding.injective (hsq.symm.trans hqb.symm)
  exact ((congrArg (fun w => π ((chartPoint' (N := N) ρ F (l := l) a).left w)) hz).trans
    (congrArg π hb)).trans hgb.symm

end SatakePackage.LanglandsSatake

end
