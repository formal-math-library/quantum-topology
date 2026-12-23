import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Pinning.CellChartTrace
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.SchubertCells.IwahoriChart

/-!
# The orbit of the arcs on the chart of any translation

For `t^l` in the orbit of a dominant `ν` there are `⟨2ρ, ν⟩` affine roots `(i, s)` with
`0 ≤ s < l(α_i)`.  So in slice coordinates of the big-cell chart at `t^l` the orbit is `σ = 0`, and
in the same coordinates the Iwahori orbit of `t^l` is a smaller coordinate subspace.

## Main results

* `HopfAlgebra.CellDatum.ncard_setOf_lt_eq_twoRho`: the count.
* `LanglandsStatement.MatrixRealisation.schubertCell_inter_cellOpen_eq`: the orbit in the chart.
* `LanglandsStatement.MatrixRealisation.exists_iwahoriTraceChart`: both in one chart.
-/

universe u

noncomputable section

open CategoryTheory AlgebraicGeometry HopfAlgebra SatakePackage.HopfAlgebra DerivedGeometry
  MvPolynomial ClassicalLanglands

namespace SatakePackage.HopfAlgebra.CellDatum

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {ι : Type u} [Finite ι]
  {P : BorelTorus k H X} {D : CellDatum k H ι X (X →+ ℤ)} {b : D.P.Base} [D.P.IsReduced]
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus)
  (hsurj : Function.Surjective D.torus)
  (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i})

include hev htor hsurj hpos in
/-- A translation in the orbit of `ν` has `⟨2ρ, ν⟩` affine roots that move it. -/
theorem ncard_setOf_lt_eq_twoRho {l ν : X →+ ℤ} (hν : P.IsDominant ν)
    (hl : P.grassmannianPoint l ∈ P.arcOrbit ν) :
    ({q : ι × ℕ | (q.2 : ℤ) < l (D.P.root q.1)}.ncard : ℤ) = ν P.twoRho := by
  classical
  have := Fintype.ofFinite ι
  have hνb := (BorelTorus.isDominant_iff hev hpos).1 hν
  obtain ⟨f, hf, rfl⟩ := BorelTorus.exists_apply_eq_of_mem_arcOrbit hev htor hsurj hνb hl
  obtain ⟨σ, hσ⟩ := b.exists_perm_of_mem_coweightWeyl hf
  have hval : ∀ i, f ν (D.P.root (σ i)) = ν (D.P.root i) := fun i => by
    have h := (hσ i).2 ν
    simp only [RootPairing.root'] at h
    rwa [hev, hev] at h
  let E : (Σ i : ι, Fin (ν (D.P.root i)).toNat) ≃
      {q : ι × ℕ | (q.2 : ℤ) < f ν (D.P.root q.1)} :=
    { toFun := fun q => ⟨(σ q.1, q.2.1), by
        have := q.2.2
        simp only [Set.mem_ofPred_eq, hval]
        omega⟩
      invFun := fun q => ⟨σ.symm q.1.1, q.1.2, by
        have h : (q.1.2 : ℤ) < f ν (D.P.root q.1.1) := q.2
        rw [← σ.apply_symm_apply q.1.1, hval] at h
        omega⟩
      left_inv := fun q => by
        obtain ⟨i, s, hs⟩ := q
        refine Sigma.ext (σ.symm_apply_apply i) ?_
        simp [Fin.heq_ext_iff (congrArg (fun i => (ν (D.P.root i)).toNat) (σ.symm_apply_apply i))]
      right_inv := fun q => Subtype.ext (Prod.ext (σ.apply_symm_apply q.1.1) rfl) }
  rw [← Nat.card_coe_set_eq, ← Nat.card_congr E, Nat.card_sigma, Nat.cast_sum,
    BorelTorus.twoRho_eq hpos, finsum_mem_eq_toFinset_sum, map_sum, Set.toFinset_ofPred,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.card_fin]
  split_ifs with hi
  · have h := b.root'_nonneg_of_isPos hνb hi
    simp only [RootPairing.root', hev] at h
    exact Int.toNat_of_nonneg h
  · let := D.P.indexNeg
    have h := b.root'_nonneg_of_isPos hνb ((RootPairing.Base.IsPos.neg_iff_not b i).2 hi)
    simp only [RootPairing.root', RootPairing.indexNeg_neg, RootPairing.root_reflectionPerm,
      RootPairing.reflection_apply_self, map_neg, LinearMap.neg_apply, hev] at h
    rw [Int.toNat_of_nonpos (by omega), Nat.cast_zero]

end SatakePackage.HopfAlgebra.CellDatum

namespace SatakePackage.LanglandsStatement.MatrixRealisation

open _root_.LanglandsStatement _root_.LanglandsStatement.MatrixRealisation

open SatakePackage

attribute [local instance] zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient
  sectionsAlgebra

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {ρ : MatrixRealisation k H} {P : BorelTorus k H X}
  (hG : IsReductive k H) (Fw : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) {l ν : X →+ ℤ}
  {N : ℕ} {ι : Type u} [Finite ι] {D : CellDatum k H ι X (X →+ ℤ)} {b : D.P.Base}
  [D.P.IsReduced] (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus)
  (hsurj : Function.Surjective D.torus)
  (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i})
  (F : RootDecomposition P.torus D.P) {d p : ℕ} {r : Fin d → ι × ℕ}
  (φ : MvPolynomial (Fin d ⊕ Fin p) k ≃ₐ[k]
    MvPolynomial (Σ j, LatticeSlot Fw l N j × OtherSlot Fw l N j) k)

include hG hev htor hsurj hpos in
/-- **The orbit of `ν` meets the chart of `t^l` in `σ = 0`**, and so does its closure. -/
theorem schubertCell_inter_cellOpen_eq (hν : P.IsDominant ν)
    (hl : P.grassmannianPoint l ∈ P.arcOrbit ν) (hb : ρ.IsBounded N (P.loopPoint l))
    (hinj : Function.Injective r)
    (hrange : ∀ q : ι × ℕ, q ∈ Set.range r ↔ (q.2 : ℤ) < l (D.P.root q.1))
    (hφ0 : ∀ i, constantCoeff (φ (MvPolynomial.X i)) = 0)
    (hφσ : ∀ a i, GrassmannianChart.blockField (cellBlock Fw l N (F.rootVec (r a).1) (r a).2)
      (φ (MvPolynomial.X (Sum.inr i))) = 0)
    (hφz : ∀ a a', a' < a → GrassmannianChart.blockField
      (cellBlock Fw l N (F.rootVec (r a).1) (r a).2) (φ (MvPolynomial.X (Sum.inl a'))) = 0)
    (hφ1 : ∀ a, GrassmannianChart.blockField (cellBlock Fw l N (F.rootVec (r a).1) (r a).2)
      (φ (MvPolynomial.X (Sum.inl a))) = 1) :
    ρ.schubertCell P N ν ∩ cellOpen Fw l N = coordinateLocus Fw l N φ (Set.range Sum.inr) ∧
      closure (ρ.schubertCell P N ν) ∩ cellOpen Fw l N =
        ρ.schubertCell P N ν ∩ cellOpen Fw l N ∧
      (d : ℤ) = ν P.twoRho := by
  classical
  have : Algebra.Smooth k H := hG.1
  have hd : (d : ℤ) = ν P.twoRho := by
    rw [← CellDatum.ncard_setOf_lt_eq_twoRho hev htor hsurj hpos hν hl,
      show {q : ι × ℕ | (q.2 : ℤ) < l (D.P.root q.1)} = Set.range r from
        Set.ext fun q => (hrange q).symm,
      Set.ncard_range_of_injective hinj, Nat.card_fin]
  choose v hv using fun a => exists_vectorField_chart (isAffineOpen_cellOpen Fw l N)
    (cellEquiv Fw l N) (GrassmannianChart.blockField (cellBlock Fw l N (F.rootVec (r a).1) (r a).2))
  let e := φ.trans (cellEquiv Fw l N)
  have hvσ : ∀ a i, vectorFieldApply (v a) (e (MvPolynomial.X (Sum.inr i))) = 0 := fun a i => by
    rw [AlgEquiv.trans_apply, hv, hφσ, map_zero]
  have hvz : ∀ a, vectorFieldApply (v a) (e (MvPolynomial.X (Sum.inl a))) = 1 := fun a => by
    rw [AlgEquiv.trans_apply, hv, hφ1, map_one]
  have hvz' : ∀ a a', a' < a → vectorFieldApply (v a) (e (MvPolynomial.X (Sum.inl a'))) = 0 :=
    fun a a' h => by rw [AlgEquiv.trans_apply, hv, hφz a a' h, map_zero]
  have htanY : ∀ Y : Set (ρ.latticeAmbient N k).left,
      (ρ.ambientAction N).left ⁻¹' Y =
        (ρ.ambientProjection N (JetAlgebra k H (2 * N))).left ⁻¹' Y →
      ∀ a f, (∀ (x) (hx : x ∈ cellOpen Fw l N), x ∈ Y →
          f ∈ ((isAffineOpen_cellOpen Fw l N).primeIdealOf ⟨x, hx⟩).asIdeal) →
        ∀ (x) (hx : x ∈ cellOpen Fw l N), x ∈ Y → vectorFieldApply (v a) f ∈
          ((isAffineOpen_cellOpen Fw l N).primeIdealOf ⟨x, hx⟩).asIdeal :=
    fun Y hY a => (cellField_nilpotent_tangent Fw l N
      (P.mem_weightSpace_iff_forall_lie.2 fun t => F.lie_torus t _)
      ((hrange _).1 ⟨a, rfl⟩) (v a) (hv a)).2 Y hY
  have hx₀ : ρ.loopClosedPoint N (P.loopPoint l) ∈ ρ.schubertCell P N ν :=
    ((ρ.schubertCell_inter_closedPoints hG P hν).superset ⟨_, ⟨hb, hl⟩, rfl⟩).1
  have hne : (ρ.schubertPoints P N ν).Nonempty := ⟨_, _, ⟨hb, hl⟩, rfl⟩
  have hbν := (ρ.schubertPoints_nonempty_iff P).1 hne
  have hU₀ := loopClosedPoint_mem_cellOpen Fw l hb
  have horigin : ∀ i, ρ.loopClosedPoint N (P.loopPoint l) ∉
      (ρ.latticeAmbient N k).left.basicOpen (e (MvPolynomial.X i)) := fun i =>
    Semipurity.notMem_basicOpen_of_constantCoeff_eq_zero (cellEquiv Fw l N) hU₀
      (loopClosedPoint_not_mem_basicOpen Fw l hb) (hφ0 i)
  have hirr := ρ.isIrreducible_schubertCell hG P hν hbν
  have hcl : closure (ρ.schubertCell P N ν) = ρ.schubertVariety P N ν := by
    refine subset_antisymm (closure_minimal Set.sdiff_subset isClosed_closure) (closure_mono ?_)
    rintro _ ⟨g, hg, rfl⟩
    exact ((ρ.schubertCell_inter_closedPoints hG P hν).superset ⟨g, hg, rfl⟩).1
  have hdim : topologicalKrullDim ↥(closure (ρ.schubertCell P N ν)) ≤ (d : ℕ) := by
    rw [hcl]
    exact ρ.topologicalKrullDim_schubertVariety_le hG P hν hne hd
  have hiff := fun {x} (hx : x ∈ cellOpen Fw l N) =>
    Semipurity.mem_closure_iff_of_slice (isAffineOpen_cellOpen Fw l N) e hvσ hvz hvz'
      (htanY _ (ρ.preimage_ambientAction_schubertCell hG P hν)) hU₀ hx₀ horigin hirr hdim hx
  have hdisj : Disjoint (closure (ρ.schubertCell P N ν) \ ρ.schubertCell P N ν)
      (cellOpen Fw l N : Set (ρ.latticeAmbient N k).left) := by
    refine LanglandsSatake.disjoint_of_slice (isAffineOpen_cellOpen Fw l N) e hvσ hvz hvz' ?_
      (htanY _ (LanglandsSatake.preimage_ambientAction_boundary hG P ρ hν))
      (fun x hx hxC => (hiff hx).1 hxC.1) hU₀ (fun h => h.2 hx₀) fun i => horigin _
    have hopen := (ρ.isLocallyClosed_schubertCell P (N := N) ν).isOpen_coborder
    rw [coborder] at hopen
    exact ⟨hopen⟩
  have heq : closure (ρ.schubertCell P N ν) ∩ cellOpen Fw l N =
      ρ.schubertCell P N ν ∩ cellOpen Fw l N :=
    subset_antisymm (fun x hx => ⟨by_contra fun h => Set.disjoint_left.1 hdisj ⟨hx.1, h⟩ hx.2,
      hx.2⟩) (Set.inter_subset_inter_left _ subset_closure)
  refine ⟨?_, heq, hd⟩
  rw [← heq]
  ext x
  simp only [coordinateLocus, Set.mem_inter_iff, Set.mem_sdiff, SetLike.mem_coe, Set.mem_iUnion,
    not_exists, Set.forall_mem_range]
  exact ⟨fun h => ⟨h.2, (hiff h.2).1 h.1⟩, fun h => ⟨(hiff h.1).2 h.2, h.1⟩⟩

include hG hev htor hsurj hpos in
/-- **The Iwahori orbit and the orbit of the arcs in one chart.** -/
theorem exists_iwahoriTraceChart (hroot : D.root = F.rootCurve) (hν : P.IsDominant ν)
    (hl : P.grassmannianPoint l ∈ P.arcOrbit ν) (hb : ρ.IsBounded N (P.loopPoint l)) :
    ∃ (d p : ℕ) (r : Fin d → ι × ℕ) (φ : MvPolynomial (Fin d ⊕ Fin p) k ≃ₐ[k]
        MvPolynomial (Σ j, LatticeSlot Fw l N j × OtherSlot Fw l N j) k),
      (d : ℤ) = ν P.twoRho ∧ (∀ i, constantCoeff (φ (MvPolynomial.X i)) = 0) ∧
      Function.Injective r ∧
      (∀ q : ι × ℕ, q ∈ Set.range r ↔ (q.2 : ℤ) < l (D.P.root q.1)) ∧
      ρ.schubertCell P N ν ∩ cellOpen Fw l N = coordinateLocus Fw l N φ (Set.range Sum.inr) ∧
      closure (ρ.schubertCell P N ν) ∩ cellOpen Fw l N =
        ρ.schubertCell P N ν ∩ cellOpen Fw l N ∧
      coordinateLocus Fw l N φ (cellEquations D b r) ∩ closedPoints (ρ.latticeAmbient N k).left =
        ρ.levelPoints N ((fun g => loopQuotientPoint k H (CommAlgCat.of k k) (g * P.loopPoint l)) ''
          (D.iwahori b : Set (LoopGroup k H k))) := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨d, p, r, φ, hinj, hrange, hsep, -, h0, hσ, hz, h1⟩ := exists_rootSlice Fw l N D b F hb
  obtain ⟨hW, hcl, hd⟩ := schubertCell_inter_cellOpen_eq hG Fw hev htor hsurj hpos F φ hν hl hb
    hinj hrange h0 hσ hz h1
  exact ⟨d, p, r, φ, hd, h0, hinj, hrange, hW, hcl,
    coordinateLocus_inter_closedPoints_eq Fw l N D F b hev r φ hroot hrange hsep h0 hσ hz h1
      hG htor hb⟩

end SatakePackage.LanglandsStatement.MatrixRealisation
