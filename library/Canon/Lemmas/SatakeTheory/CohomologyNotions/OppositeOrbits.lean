import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.OppositeCells
import Canon.Lemmas.LanglandsStatement.Satake.CellOrder

/-!
# Semi-infinite orbits of opposite Borel subgroups

For Borel subgroups with the same torus and opposite positive roots let `S_l` and `S_m⁻` be the
semi-infinite orbits. If `S_l` meets `S_m⁻`, then `m ≤ l`. So at each level the closure of `S_m⁻`
misses the closure of `S_l` unless `m ≤ l`, and the boundary of `S_l` unless `m < l`.

## Main results

* `HopfAlgebra.BorelTorus.dominanceLE_of_mem_opposite`: orbits that meet are comparable.
* `LanglandsStatement.MatrixRealisation.disjoint_opposite_closure`,
  `LanglandsStatement.MatrixRealisation.disjoint_opposite_boundary`: closures at a level.
-/

noncomputable section

open Multiplicative (ofAdd)
open AlgebraicGeometry (LoopGroup loopQuotient loopQuotientPoint zariskiTopologyPoints)
open Topology RootPairing

universe u

namespace HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P P' : BorelTorus k H X}

/-- A Borel subgroup with the torus of a root decomposition is that of a base. -/
theorem exists_base_of_torus_eq [Algebra.FiniteType k H] {ι : Type u} [Finite ι]
    {φ : H →ₐc[k] AddMonoidAlgebra k X} {R : RootPairing ι ℤ X (X →+ ℤ)} [R.IsReduced]
    (F : RootDecomposition φ R) (h : P'.torus = φ) :
    ∃ b : R.Base, P'.radical = F.radicalIdeal b ∧ P'.HasBasedRootDatum R b ∧
      P'.positiveRoots = R.root '' {i | b.IsPos i} := by
  subst h
  obtain ⟨b, hb⟩ := F.exists_base_borel_eq (P := P')
  exact ⟨b, P'.isUnipotentRadical.unique (by rw [hb]; exact F.isUnipotentRadical b),
    F.hasBasedRootDatum hb, F.positiveRoots_eq hb⟩

omit [CharZero k] in
/-- The positive roots of bases of opposite Borel subgroups are opposite. -/
theorem isPos_iff_of_opposite {ι : Type u} {R : RootPairing ι ℤ X (X →+ ℤ)} {b b' : R.Base}
    (hneg : ∀ α, α ∈ P'.positiveRoots ↔ -α ∈ P.positiveRoots)
    (hpos : P.positiveRoots = R.root '' {i | b.IsPos i})
    (hpos' : P'.positiveRoots = R.root '' {i | b'.IsPos i}) (i : ι) :
    b'.IsPos i ↔ b.IsPos (R.reflectionPerm i i) := by
  have h := hneg (R.root i)
  rw [hpos, hpos', ← R.reflection_apply_self, ← R.root_reflectionPerm] at h
  exact (R.root.injective.mem_set_image (s := {i | b'.IsPos i})).symm.trans
    (h.trans (R.root.injective.mem_set_image (s := {i | b.IsPos i})))

variable [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H)
  (htorus : P'.torus = P.torus) (hneg : ∀ α, α ∈ P'.positiveRoots ↔ -α ∈ P.positiveRoots)
include hG htorus hneg

/-- The dominance order of the opposite Borel subgroup is the opposite order. -/
theorem dominanceLE_opposite_iff {l m : X →+ ℤ} : P'.DominanceLE l m ↔ P.DominanceLE m l := by
  have := hG.1
  obtain ⟨ι, _, D, b, F, -, -, -, _, hev, -, -, -, hbrd, hpos⟩ := P.exists_cellDatum hG
  obtain ⟨b', -, hbrd', hpos'⟩ := exists_base_of_torus_eq F htorus
  have hb := isPos_iff_of_opposite hneg hpos hpos'
  have hneg' : ∀ i, D.P.coroot (D.P.reflectionPerm i i) = -D.P.coroot i := fun i => by
    rw [D.P.coroot_reflectionPerm, D.P.coreflection_apply_self]
  have h : P'.positiveCoroots = -P.positiveCoroots := by
    rw [positiveCoroots_eq hev hbrd hpos, positiveCoroots_eq hev hbrd' hpos']
    ext v
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨_, (hb i).1 hi, hneg' i⟩
    · rintro ⟨i, hi, hv⟩
      let := D.P.indexNeg
      exact ⟨-i, (hb _).2 ((congrArg b.IsPos (neg_neg i)).mpr hi),
        by rw [← neg_neg v, ← hv]; exact hneg' i⟩
  rw [DominanceLE, DominanceLE, h, AddSubmonoid.closure_neg, AddSubmonoid.mem_neg, neg_sub]

/-- **Semi-infinite orbits of opposite Borel subgroups that meet are comparable**: if `S_l` meets
`S_m⁻`, then `m ≤ l`. -/
theorem dominanceLE_of_mem_opposite {x : (loopQuotient k H).obj (CommAlgCat.of k k)}
    {l m : X →+ ℤ} (hl : x ∈ P.semiInfiniteOrbit l) (hm : x ∈ P'.semiInfiniteOrbit m) :
    P.DominanceLE m l := by
  classical
  have := hG.1
  obtain ⟨ι, _, D, b, F, htor, hroot, -, _, hev, hlpos, -, hrad, hbrd, hpos⟩ :=
    P.exists_cellDatum hG
  obtain ⟨b', hrad', -, hpos'⟩ := exists_base_of_torus_eq F htorus
  let := D.P.indexNeg
  have hb : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i := fun i =>
    (isPos_iff_of_opposite hneg hpos hpos' i).trans (Base.IsPos.neg_iff_not b i)
  let D' : CellDatum k H ι X (X →+ ℤ) :=
    { D with
      lneg := D.lpos
      lpos := D.lneg
      lneg_nodup := D.lpos_nodup
      lpos_nodup := D.lneg_nodup
      mem_lneg_iff := fun i => by rw [D.mem_lneg_iff, not_not]
      cell := by
        have h := F.isDenseBasicOpenImmersion_bigCellMap b' D.lpos D.lneg D.lpos_nodup D.lneg_nodup
          (fun i => by rw [hb, not_not, hlpos]) fun i => by rw [hb, D.mem_lneg_iff, hlpos]
        rwa [← hroot, ← htor] at h }
  obtain ⟨q, hq, rfl⟩ := hm
  have hq' : q ∈ D.rootSubgroup (R := LaurentSeries k) {i | ¬ b.IsPos i} := by
    have h : q ∈ (D'.loopUnipotent b' : Set (LoopGroup k H k)) := by
      rw [← D'.setOf_radicalIdeal_eq_loopUnipotent F htor b' fun i => by
        rw [hb, D.mem_lneg_iff, hlpos], ← hrad']
      exact hq
    refine (Subgroup.closure_le _).2 ?_ h
    rintro _ ⟨i, hi, r, rfl⟩
    exact D.x_mem_rootSubgroup ((hb i).1 hi) r
  obtain ⟨L, hL⟩ := b.exists_convexOrder
  obtain ⟨n, hn⟩ := D.exists_mem_oppositeCell b hL m hq'
  have he : l = m + D.shift n L := by
    refine P.eq_of_mem_semiInfiniteOrbit hG hl ?_
    rw [semiInfiniteOrbit_eq_image_semiOrbit hev htor hlpos hrad]
    exact ⟨_, D.oppositeCell_subset_semiOrbit b hn,
      by rw [loopPoint_eq_tpow hev (htor.trans htorus.symm)]⟩
  rw [dominanceLE_iff hev hbrd hpos, he, add_sub_cancel_left, CellDatum.shift]
  refine AddSubmonoid.list_sum_mem _ fun v hv => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
  exact nsmul_mem (b.coroot_mem_corootCone_of_isPos ((hL.2.1 i).1 hi)) _

end HopfAlgebra.BorelTorus

namespace LanglandsStatement.MatrixRealisation

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (ρ : MatrixRealisation k H)

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
theorem isClosed_semiInfiniteBoundary (P : HopfAlgebra.BorelTorus k H X) (N : ℕ) (l : X →+ ℤ) :
    IsClosed (ρ.semiInfiniteBoundary P N l) :=
  isClosed_closure

variable (N : ℕ) {P P' : HopfAlgebra.BorelTorus k H X}
include hG

/-- The closed points of the closure of an orbit at a level lie in orbits below it. -/
theorem exists_mem_of_mem_semiInfiniteClosure {l : X →+ ℤ} {x : (ρ.latticeAmbient N k).left}
    (hx : x ∈ ρ.semiInfiniteClosure P N l) (hc : x ∈ closedPoints (ρ.latticeAmbient N k).left) :
    ∃ g : LoopGroup k H k, ρ.IsBounded N g ∧ ρ.loopClosedPoint N g = x ∧
      ∃ m, P.DominanceLE m l ∧
        loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.semiInfiniteOrbit m := by
  obtain ⟨g, ⟨hg, hgl⟩, rfl⟩ :=
    (ρ.closure_levelPoints_inter_closedPoints_eq hG P isClosed_closure).subset ⟨hx, hc⟩
  rw [P.closure_semiInfiniteOrbit_eq hG] at hgl
  obtain ⟨m, hm, hgm⟩ := Set.mem_iUnion₂.1 hgl
  exact ⟨g, hg, rfl, m, hm, hgm⟩

/-- The closed points of the boundary of an orbit at a level lie in smaller orbits. -/
theorem exists_mem_of_mem_semiInfiniteBoundary {l : X →+ ℤ} {x : (ρ.latticeAmbient N k).left}
    (hx : x ∈ ρ.semiInfiniteBoundary P N l) (hc : x ∈ closedPoints (ρ.latticeAmbient N k).left) :
    ∃ g : LoopGroup k H k, ρ.IsBounded N g ∧ ρ.loopClosedPoint N g = x ∧
      ∃ m, P.DominanceLE m l ∧ m ≠ l ∧
        loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.semiInfiniteOrbit m := by
  have hbd : IsClosed (closure (P.semiInfiniteOrbit l) \ P.semiInfiniteOrbit l) := by
    have h := isLocallyClosed_iff_isOpen_coborder.1
      (P.isLocallyClosed_semiInfiniteOrbit_of_isReductive hG l)
    simpa [coborder, isOpen_compl_iff] using h
  obtain ⟨g, ⟨hg, hgl, hgn⟩, rfl⟩ :=
    (ρ.closure_levelPoints_inter_closedPoints_eq hG P hbd).subset ⟨hx, hc⟩
  rw [P.closure_semiInfiniteOrbit_eq hG] at hgl
  obtain ⟨m, hm, hgm⟩ := Set.mem_iUnion₂.1 hgl
  exact ⟨g, hg, rfl, m, hm, fun h => hgn (h ▸ hgm), hgm⟩

/-- The closure of a smaller orbit lies in the closure. -/
theorem semiInfiniteClosure_mono {l m : X →+ ℤ} (h : P.DominanceLE l m) :
    ρ.semiInfiniteClosure P N l ⊆ ρ.semiInfiniteClosure P N m := by
  rw [ρ.semiInfiniteClosure_eq_iUnion_cells hG P, ρ.semiInfiniteClosure_eq_iUnion_cells hG P]
  exact Set.biUnion_subset_biUnion_left fun c hc => (P.dominanceOrder hG).le_trans _ _ _ hc h

/-- The closure of a strictly smaller orbit lies in the boundary. -/
theorem semiInfiniteClosure_subset_boundary {l m : X →+ ℤ} (h : P.DominanceLE l m) (hne : l ≠ m) :
    ρ.semiInfiniteClosure P N l ⊆ ρ.semiInfiniteBoundary P N m := by
  refine closure_mono (Set.image_mono fun g ⟨hg, hgl⟩ => ⟨hg, ?_⟩)
  rw [P.closure_semiInfiniteOrbit_eq hG] at hgl ⊢
  obtain ⟨c, hc, hgc⟩ := Set.mem_iUnion₂.1 hgl
  refine ⟨Set.mem_biUnion ((P.dominanceOrder hG).le_trans _ _ _ hc h) hgc, fun hgm => hne ?_⟩
  obtain rfl := P.eq_of_mem_semiInfiniteOrbit hG hgc hgm
  exact (P.dominanceOrder hG).le_antisymm _ _ h hc

variable (htorus : P'.torus = P.torus)
  (hneg : ∀ α, α ∈ P'.positiveRoots ↔ -α ∈ P.positiveRoots)
include htorus hneg

/-- A point of the closure of `S_m⁻` in the orbit `S_l` has `m ≤ l`. -/
theorem dominanceLE_of_mem_semiInfiniteClosure {l m : X →+ ℤ} {g : LoopGroup k H k}
    (hg : ρ.IsBounded N g) (hm : ρ.loopClosedPoint N g ∈ ρ.semiInfiniteClosure P' N m)
    (hc : ρ.loopClosedPoint N g ∈ closedPoints (ρ.latticeAmbient N k).left)
    (hl : loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.semiInfiniteOrbit l) :
    P.DominanceLE m l := by
  obtain ⟨g', hg', he, d, hd, hgd⟩ := exists_mem_of_mem_semiInfiniteClosure hG ρ N hm hc
  rw [(ρ.loopClosedPoint_eq_iff_class hG P hg' hg).1 he] at hgd
  exact (P.dominanceOrder hG).le_trans _ _ _
    ((HopfAlgebra.BorelTorus.dominanceLE_opposite_iff hG htorus hneg).1 hd)
    (HopfAlgebra.BorelTorus.dominanceLE_of_mem_opposite hG htorus hneg hl hgd)

/-- **At a level the closure of `S_m⁻` misses the closure of `S_l` unless `m ≤ l`.** -/
theorem disjoint_opposite_closure {l m : X →+ ℤ} (h : ¬ P.DominanceLE m l) :
    Disjoint (ρ.semiInfiniteClosure P' N m) (ρ.semiInfiniteClosure P N l) := by
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  refine Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 fun hne => h ?_)
  obtain ⟨x, ⟨hxm, hxl⟩, hx⟩ := nonempty_inter_closedPoints hne
    ((ρ.isClosed_semiInfiniteClosure P' N m).inter
      (ρ.isClosed_semiInfiniteClosure P N l)).isLocallyClosed
  obtain ⟨g, hg, rfl, c, hc, hgc⟩ := exists_mem_of_mem_semiInfiniteClosure hG ρ N hxl hx
  exact (P.dominanceOrder hG).le_trans _ _ _
    (dominanceLE_of_mem_semiInfiniteClosure hG ρ N htorus hneg hg hxm hx hgc) hc

/-- **At a level the closure of `S_m⁻` misses the boundary of `S_l` unless `m < l`.** -/
theorem disjoint_opposite_boundary {l m : X →+ ℤ} (h : P.DominanceLE m l → m = l) :
    Disjoint (ρ.semiInfiniteClosure P' N m) (ρ.semiInfiniteBoundary P N l) := by
  have := jacobsonSpace_latticeAmbient ρ (N := N)
  refine Set.disjoint_iff_inter_eq_empty.2 (Set.not_nonempty_iff_eq_empty.1 fun hne => ?_)
  obtain ⟨x, ⟨hxm, hxl⟩, hx⟩ := nonempty_inter_closedPoints hne
    ((ρ.isClosed_semiInfiniteClosure P' N m).inter isClosed_closure).isLocallyClosed
  obtain ⟨g, hg, rfl, c, hc, hcl, hgc⟩ := exists_mem_of_mem_semiInfiniteBoundary hG ρ N hxl hx
  have hmc := dominanceLE_of_mem_semiInfiniteClosure hG ρ N htorus hneg hg hxm hx hgc
  have hml := h ((P.dominanceOrder hG).le_trans _ _ _ hmc hc)
  exact hcl ((P.dominanceOrder hG).le_antisymm _ _ hc (hml ▸ hmc))

end LanglandsStatement.MatrixRealisation
