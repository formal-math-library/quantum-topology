import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.BarycentricCells
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.Subdivision.LocalComplex
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Data.Finset.Sort

/-!
# Cell complexes whose cells are simplices

A finite CW complex has simplicial cells when coordinates embed it in the realisation of a set of
vertices, taking each open cell onto an open simplex of its dimension. A triangulated space with
the cells of its triangulation is one, and so is each of its subcomplexes. The closed cells are
then the closed simplices, and the incidence numbers are the simplicial ones up to a sign of each
cell.

## Main definitions

* `Canon.simplexIncidence`: the incidence number of two simplices, vertices in increasing order;
* `Canon.IsSimplicialCells`: the coordinates and the simplex of each cell;
* `Canon.IsSimplicialCells.simplexOf`: the affine singular simplex of a cell.

## Main results

* `Canon.IsSimplicialCells.exists_sign_cellCongr_simplexOf`
* `Canon.Triangulation.isSimplicialCells`, `Canon.IsSimplicialCells.exists_fullSubcomplex`
-/

noncomputable section

open Metric Set Topology

namespace Canon

variable {V : Type} [Fintype V] [LinearOrder V]

/-- The incidence number of `r` in `s`: when `r` is `s` without a vertex, minus one to the number
of vertices of `s` before that one. -/
def simplexIncidence (r s : Finset V) : ℤ :=
  ∑ v ∈ s with s.erase v = r, (-1) ^ (s.filter (· < v)).card

omit [Fintype V] in
/-- The sum over the vertices in increasing order. -/
theorem simplexIncidence_eq_sum {k : ℕ} {s : Finset V} (hk : s.card = k) (r : Finset V) :
    simplexIncidence r s =
      ∑ p : Fin k, if s.erase (s.orderEmbOfFin hk p) = r then (-1) ^ (p : ℕ) else 0 := by
  have hp : ∀ p : Fin k, (s.filter (· < s.orderEmbOfFin hk p)).card = (p : ℕ) := fun p => by
    have hset : s.filter (· < s.orderEmbOfFin hk p) =
        (Finset.Iio p).map (s.orderEmbOfFin hk).toEmbedding := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_Iio]
      refine ⟨fun ⟨hv, hlt⟩ => ?_, ?_⟩
      · obtain ⟨q, rfl⟩ : v ∈ range (s.orderEmbOfFin hk) := by
          rw [s.range_orderEmbOfFin hk]; exact hv
        exact ⟨q, (s.orderEmbOfFin hk).lt_iff_lt.1 hlt, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem _ _ _, (s.orderEmbOfFin hk).lt_iff_lt.2 hq⟩
    rw [hset, Finset.card_map, Fin.card_Iio]
  conv_lhs => rw [simplexIncidence, Finset.sum_filter,
    show ∀ f : V → ℤ, ∑ v ∈ s, f v = ∑ p : Fin k, f (s.orderEmbOfFin hk p) from fun f => by
      conv_lhs => rw [← s.map_orderEmbOfFin_univ hk, Finset.sum_map]
      rfl]
  simp only [hp]

omit [Fintype V] in
/-- A simplex with a nonzero incidence is a facet. -/
theorem exists_erase_of_simplexIncidence_ne_zero {r s : Finset V}
    (h : simplexIncidence r s ≠ 0) : ∃ v ∈ s, s.erase v = r := by
  obtain ⟨v, hv, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨v, Finset.mem_filter.1 hv⟩

/-- The incidence numbers of a set of simplices that holds what lies between its members square
to zero. -/
theorem simplexIncidence_sum_mul {ι : Type*} [Fintype ι] (f : ι → Finset V)
    (hf : Function.Injective f) (r s : ι)
    (hmid : ∀ t : Finset V, f r ⊆ t → t ⊆ f s → t.card = (f r).card + 1 → t ∈ range f) :
    ∑ t, simplexIncidence (f r) (f t) * simplexIncidence (f t) (f s) = 0 := by
  set R := f r
  set S := f s
  have hall : ∑ t, simplexIncidence R (f t) * simplexIncidence (f t) S =
      ∑ T : Finset V, simplexIncidence R T * simplexIncidence T S := by
    refine Fintype.sum_of_injective f hf _ _ (fun T hT => ?_) fun t => rfl
    by_contra h
    obtain ⟨v, hv, hvR⟩ := exists_erase_of_simplexIncidence_ne_zero (left_ne_zero_of_mul h)
    obtain ⟨u, -, huT⟩ := exists_erase_of_simplexIncidence_ne_zero (right_ne_zero_of_mul h)
    refine hT (hmid T (hvR ▸ Finset.erase_subset v T) (huT ▸ Finset.erase_subset u S) ?_)
    rw [← hvR, Finset.card_erase_add_one hv]
  -- as a sum over the ordered pairs of vertices left out, the swap changes the sign
  let F : V × V → ℤ := fun q =>
    if q.2 ≠ q.1 ∧ (S.erase q.1).erase q.2 = R then
      (-1) ^ ((S.erase q.1).filter (· < q.2)).card * (-1) ^ (S.filter (· < q.1)).card else 0
  have hpairs : ∑ T : Finset V, simplexIncidence R T * simplexIncidence T S =
      ∑ q ∈ S ×ˢ S, F q := by
    simp only [simplexIncidence, Finset.sum_filter, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single (S.erase u) (fun T _ hT => by simp [Ne.symm hT]) (by simp),
      if_pos rfl, Finset.sum_mul]
    rw [← Finset.sum_erase S (f := fun v => F (u, v)) (a := u) (by simp [F])]
    refine Finset.sum_congr rfl fun v hv => ?_
    simp [F, Finset.ne_of_mem_erase hv, ite_mul]
  rw [hall, hpairs]
  refine Finset.sum_involution (fun q _ => q.swap) (fun q hq => ?_) (fun q _ hne hswap => ?_)
    (fun q hq => by simpa [and_comm] using hq) (fun q _ => Prod.swap_swap q)
  · obtain ⟨u, v⟩ := q
    have hmem := Finset.mem_product.1 hq
    by_cases huv : v = u
    · subst huv; simp [F]
    have key : ∀ a b : V, a ∈ S → a < b →
        ((S.erase a).filter (· < b)).card + 1 = (S.filter (· < b)).card ∧
          (S.erase b).filter (· < a) = S.filter (· < a) := fun a b ha hab => by
      refine ⟨?_, ?_⟩
      · rw [Finset.filter_erase, Finset.card_erase_add_one (by simp [ha, hab])]
      · rw [Finset.filter_erase, Finset.erase_eq_of_notMem]
        simp [hab.le.not_gt]
    simp only [F, Prod.swap_prod_mk, Finset.erase_right_comm (a := v), ne_eq, huv, Ne.symm huv,
      not_false_eq_true, true_and]
    split_ifs
    · rcases lt_or_gt_of_ne huv with h | h
      · obtain ⟨h1, h2⟩ := key v u hmem.2 h
        rw [h2, ← h1, pow_succ]
        ring
      · obtain ⟨h1, h2⟩ := key u v hmem.1 h
        rw [h2, ← h1, pow_succ]
        ring
    · simp
  · obtain ⟨u, v⟩ := q
    obtain rfl : v = u := (Prod.ext_iff.1 hswap).1
    simp [F] at hne

variable {X : Type} [TopologicalSpace X] [CWComplex (univ : Set X)]

/-- The coordinates `h` embed the complex in a space of weights and take the open cell `a` onto
the open simplex on `face a`, of the same dimension. -/
structure IsSimplicialCells (h : X → V → ℝ) (face : ∀ n, Cell X n → Finset V) : Prop where
  /-- The coordinates are continuous. -/
  continuous : Continuous h
  /-- The coordinates separate points. -/
  injective : Function.Injective h
  /-- An `n`-cell has `n + 1` vertices. -/
  card_face : ∀ n a, (face n a).card = n + 1
  /-- The open cells are the open simplices. -/
  image_openCell : ∀ n a, h '' RelCWComplex.openCell n a = openSimplex (face n a)

namespace IsSimplicialCells

variable [T2Space X] {h : X → V → ℝ} {face : ∀ n, Cell X n → Finset V}
  (hs : IsSimplicialCells h face)
include hs

/-- The closed cells are the closed simplices. -/
theorem image_closedCell {n : ℕ} (a : Cell X n) :
    h '' RelCWComplex.closedCell n a = closedSimplex (face n a) := by
  refine subset_antisymm ?_ fun y hy => ?_
  · rw [← RelCWComplex.closure_openCell_eq_closedCell]
    refine (image_closure_subset_closure_image hs.continuous).trans
      (closure_minimal ?_ (isClosed_closedSimplex _))
    rw [hs.image_openCell]
    exact sep_subset _ _
  · have hb := simplexBarycentre_mem_openSimplex (s := face n a)
      (Finset.card_pos.1 (by rw [hs.card_face]; omega))
    have hseg : openSegment ℝ y (simplexBarycentre (face n a)) ⊆
        h '' RelCWComplex.closedCell n a := by
      rintro _ ⟨c, d, hc, hd, hcd, rfl⟩
      refine image_mono (RelCWComplex.openCell_subset_closedCell n a) ?_
      rw [hs.image_openCell]
      refine ⟨⟨convex_stdSimplex ℝ V hy.1 hb.1.1 hc.le hd.le hcd, fun v hv => ?_⟩, fun v hv => ?_⟩
      · simp [hy.2 v hv, hb.1.2 v hv]
      · exact add_pos_of_nonneg_of_pos (mul_nonneg hc.le (hy.1.1 v)) (mul_pos hd (hb.2 v hv))
    exact (RelCWComplex.isCompact_closedCell.image hs.continuous).isClosed.closure_subset
      (closure_mono hseg (segment_subset_closure_openSegment (left_mem_segment ℝ _ _)))

omit [LinearOrder V] [T2Space X] in
/-- A cell is known by its vertices. -/
theorem face_injective : Function.Injective fun a : Σ n, Cell X n => face a.1 a.2 := by
  rintro ⟨n, a⟩ ⟨m, b⟩ (e : face n a = face m b)
  obtain ⟨p, hp⟩ := RelCWComplex.openCell_nonempty (C := (univ : Set X)) n a
  refine RelCWComplex.eq_of_not_disjoint_openCell (C := (univ : Set X)) fun hd => ?_
  have hq : h p ∈ h '' RelCWComplex.openCell m b := by
    rw [hs.image_openCell, ← e, ← hs.image_openCell]
    exact mem_image_of_mem h hp
  exact hd.le_bot ⟨hp, (hs.injective.mem_set_image).1 hq⟩

/-- Every nonempty part of the vertices of a cell is that of a cell. -/
theorem exists_face_eq {n : ℕ} (a : Cell X n) {r : Finset V} (hr : r ⊆ face n a)
    (hne : r.Nonempty) : ∃ b : Σ m, Cell X m, face b.1 b.2 = r := by
  have hb := simplexBarycentre_mem_openSimplex hne
  obtain ⟨p, -, hp⟩ := (hs.image_closedCell a).ge (closedSimplex_mono hr hb.1)
  obtain ⟨m, b, hpb⟩ : ∃ (m : ℕ) (b : Cell X m), p ∈ RelCWComplex.openCell m b := by
    simpa using (CWComplex.iUnion_openCell_eq_complex (C := (univ : Set X))).ge (mem_univ p)
  refine ⟨⟨m, b⟩, eq_of_mem_openSimplex (x := h p) ?_ (hp ▸ hb)⟩
  rw [← hs.image_openCell]
  exact mem_image_of_mem h hpb

/-- The centre of a cell is in a closed cell only as one of its faces. -/
theorem cellCenter_mem_closedCell_iff {n m : ℕ} (a : Cell X n) (b : Cell X m) :
    cellCenter m b ∈ RelCWComplex.closedCell n a ↔ face m b ⊆ face n a := by
  have hc : h (cellCenter m b) ∈ openSimplex (face m b) := by
    rw [← hs.image_openCell]
    exact mem_image_of_mem h (cellCenter_mem_openCell (⟨m, b⟩ : Σ m, Cell X m))
  rw [← hs.injective.mem_set_image (s := RelCWComplex.closedCell n a), hs.image_closedCell]
  exact ⟨fun ha v hv => by_contra fun hv' => (hc.2 v hv).ne' (ha.2 v hv'),
    fun hba => closedSimplex_mono hba hc.1⟩

/-- A closed cell is homeomorphic to its closed simplex by the coordinates. -/
def closedCellHomeomorph {n : ℕ} (a : Cell X n) :
    (RelCWComplex.closedCell n a : Set X) ≃ₜ closedSimplex (face n a) :=
  haveI : CompactSpace (RelCWComplex.closedCell n a : Set X) :=
    isCompact_iff_compactSpace.1 RelCWComplex.isCompact_closedCell
  Continuous.homeoOfEquivCompactToT2
    (f := (Equiv.Set.image h _ hs.injective).trans (Equiv.setCongr (hs.image_closedCell a)))
    ((hs.continuous.comp continuous_subtype_val).subtype_mk _)

/-- Closed cells are simply connected. -/
theorem isSimplyConnected_closedCell {n : ℕ} (a : Cell X n) :
    IsSimplyConnected (RelCWComplex.closedCell n a : Set X) := by
  have hconv : Convex ℝ (closedSimplex (face n a)) := fun y hy z hz c d hc hd hcd =>
    ⟨convex_stdSimplex ℝ V hy.1 hz.1 hc hd hcd, fun v hv => by simp [hy.2 v hv, hz.2 v hv]⟩
  have := hconv.contractibleSpace
    ((hs.image_closedCell a) ▸ (RelCWComplex.closedCell_nonempty n a).image h)
  have := (hs.closedCellHomeomorph a).contractibleSpace
  exact SimplyConnectedSpace.ofContractible (RelCWComplex.closedCell n a : Set X)

/-- A singular simplex in a closed cell that is affine in the coordinates, on the vertices of the
cell in increasing order. -/
theorem exists_simplexOf {n : ℕ} (a : Cell X n) :
    ∃ σ : SingularSimplex X n, range σ ⊆ RelCWComplex.closedCell n a ∧ ∀ t,
      h (σ t) = stdSimplex.map ((face n a).orderEmbOfFin (hs.card_face n a)) t := by
  let v := (face n a).orderEmbOfFin (hs.card_face n a)
  have hv : ∀ t : stdSimplex ℝ (Fin (n + 1)),
      (stdSimplex.map v t : V → ℝ) ∈ closedSimplex (face n a) := fun t => by
    refine ⟨(stdSimplex.map v t).2, fun w hw => ?_⟩
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_eq_zero fun p hp =>
      absurd ((Finset.mem_filter.1 hp).2 ▸ Finset.orderEmbOfFin_mem _ _ p) hw
  let g : C(stdSimplex ℝ (Fin (n + 1)), closedSimplex (face n a)) :=
    ⟨fun t => ⟨stdSimplex.map v t, hv t⟩,
      (continuous_subtype_val.comp (stdSimplex.continuous_map v)).subtype_mk _⟩
  refine ⟨⟨fun t => ((hs.closedCellHomeomorph a).symm (g t) : X),
    continuous_subtype_val.comp ((Homeomorph.continuous _).comp g.continuous)⟩, ?_, fun t => ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact ((hs.closedCellHomeomorph a).symm (g t)).2
  · exact congrArg Subtype.val ((hs.closedCellHomeomorph a).apply_symm_apply (g t))

/-- The affine singular simplex of a cell. -/
def simplexOf {n : ℕ} (a : Cell X n) : SingularSimplex X n :=
  (hs.exists_simplexOf a).choose

/-- The affine simplex of a cell lies in its closed cell. -/
theorem range_simplexOf_subset {n : ℕ} (a : Cell X n) :
    range (hs.simplexOf a) ⊆ RelCWComplex.closedCell n a :=
  (hs.exists_simplexOf a).choose_spec.1

/-- The coordinates of the affine simplex of a cell. -/
theorem simplexOf_apply {n : ℕ} (a : Cell X n) (t : stdSimplex ℝ (Fin (n + 1))) :
    h (hs.simplexOf a t) = stdSimplex.map ((face n a).orderEmbOfFin (hs.card_face n a)) t :=
  (hs.exists_simplexOf a).choose_spec.2 t

/-- The facets of the affine simplex are those of the facets of the cell. -/
theorem exists_facet {n : ℕ} (a : Cell X (n + 1)) (p : Fin (n + 2)) :
    ∃ b : Cell X n, face n b =
        (face (n + 1) a).erase ((face (n + 1) a).orderEmbOfFin (hs.card_face (n + 1) a) p) ∧
      (hs.simplexOf a).face p = hs.simplexOf b := by
  set s := face (n + 1) a
  set v := s.orderEmbOfFin (hs.card_face (n + 1) a)
  have hcard : (s.erase (v p)).card = n + 1 := by
    rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem _ _ p), hs.card_face]
    omega
  obtain ⟨⟨m, b⟩, hb⟩ := hs.exists_face_eq a (r := s.erase (v p)) (Finset.erase_subset _ _)
    (Finset.card_pos.1 (by omega))
  dsimp only at hb
  obtain rfl : m = n := by
    have := hs.card_face m b
    rw [hb, hcard] at this
    omega
  refine ⟨b, hb, ContinuousMap.ext fun t => hs.injective ?_⟩
  have hcomp : (v ∘ p.succAbove : Fin (m + 1) → V) =
      (face m b).orderEmbOfFin (hs.card_face m b) :=
    Finset.orderEmbOfFin_unique _ (fun q => by
      rw [hb, Finset.mem_erase]
      exact ⟨v.injective.ne (Fin.succAbove_ne p q), Finset.orderEmbOfFin_mem _ _ _⟩)
      (v.strictMono.comp (Fin.strictMono_succAbove p))
  show h (hs.simplexOf a (stdSimplex.map p.succAbove t)) = _
  rw [hs.simplexOf_apply, hs.simplexOf_apply, stdSimplex.map_comp_apply, ← hcomp]

variable [RelCWComplex.Finite (univ : Set X)]

/-- The affine simplex of a cell is congruent to a multiple of the cell. -/
theorem exists_cellCongr_simplexOf {n : ℕ} (a : Cell X n) :
    ∃ m : ℤ, CellCongr (hs.simplexOf a).toChain
      (m • SingularSimplex.toChain ((cellMap n a).comp (simplexToCube n))) := by
  set E := CellularSubdivision.cellWithSkeleton a
  have hE : (hs.simplexOf a).toChain ∈ chainsWithin (E : Set X) n := toChain_mem_chainsOf
    ((hs.range_simplexOf_subset a).trans
      (RelCWComplex.Subcomplex.closedCell_subset_of_mem E (Or.inr rfl)))
  obtain ⟨v, hv, w, hw, hr⟩ := exists_cellCongr_subcomplex E
    (mem_chainsWithin_skeletonLT E hE (chainsWithin_mono
      (CellularSubdivision.cellWithSkeleton_subset a) hE)) (by
    cases n with
    | zero => simp
    | succ n =>
      show singularBoundary X n _ ∈ _
      refine mem_chainsWithin_skeletonLT E (singularBoundary_mem_chainsWithin hE) ?_
      rw [singularBoundary_toChain]
      refine sum_mem fun p _ => zsmul_mem ?_ _
      obtain ⟨b, -, hb⟩ := hs.exists_facet a p
      rw [hb]
      exact toChain_mem_chainsOf ((hs.range_simplexOf_subset b).trans
        (RelCWComplex.closedCell_subset_skeletonLT n b)))
  refine ⟨v a, w, chainsWithin_skeletonLT_le E _ hw, ?_⟩
  rw [← cellSum_eq_single a fun b hb => hv b fun hbE => hbE.elim (lt_irrefl n)
    fun e => hb (eq_of_heq (Sigma.mk.inj_iff.1 e).2)]
  exact chainsWithin_skeletonLT_le E _ hr

/-- With congruences to the facets, the incidence numbers are those of the simplex. -/
theorem mul_cellIncidence {n : ℕ} {a : Cell X (n + 1)} {m : ℤ}
    (ha : CellCongr (hs.simplexOf a).toChain
      (m • SingularSimplex.toChain ((cellMap (n + 1) a).comp (simplexToCube (n + 1)))))
    {μ : Cell X n → ℤ}
    (hμ : ∀ b, CellCongr (hs.simplexOf b).toChain
      (μ b • SingularSimplex.toChain ((cellMap n b).comp (simplexToCube n))))
    (b : Cell X n) :
    m * cellIncidence a b = μ b * simplexIncidence (face n b) (face (n + 1) a) := by
  classical
  choose f hf hf' using hs.exists_facet a
  have h1 : CellCongr (singularBoundary X n (hs.simplexOf a).toChain)
      (cellSum (∑ p : Fin (n + 2), Pi.single (f p) ((-1) ^ (p : ℕ) * μ (f p)))) := by
    rw [singularBoundary_toChain, cellSum_sum]
    refine CellCongr.sum _ fun p _ => ?_
    rw [cellSum_eq_single (f p) fun c hc => Pi.single_eq_of_ne hc _, Pi.single_eq_same, mul_zsmul,
      hf' p]
    exact (hμ (f p)).zsmul _
  have h2 : CellCongr (singularBoundary X n (hs.simplexOf a).toChain)
      (cellSum (m • cellIncidence a)) := by
    refine ha.boundary.trans ?_
    rw [map_zsmul, cellSum_smul]
    exact (cellCongr_cellIncidence a).zsmul m
  have e := congrFun (h2.symm.trans h1).eq b
  rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at e
  rw [e, simplexIncidence_eq_sum (hs.card_face (n + 1) a), Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hb : f p = b
  · subst hb
    rw [Pi.single_eq_same, if_pos (hf p).symm, mul_comm]
  · rw [Pi.single_eq_of_ne (Ne.symm hb), if_neg, mul_zero]
    intro e'
    exact hb (eq_of_heq (Sigma.mk.inj_iff.1
      (hs.face_injective (a₁ := ⟨n, f p⟩) (a₂ := ⟨n, b⟩) ((hf p).trans e'))).2)

/-- The affine simplex of a cell is congruent to the cell or its negative. -/
theorem exists_unit_cellCongr_simplexOf {n : ℕ} (a : Cell X n) :
    ∃ m : ℤˣ, CellCongr (hs.simplexOf a).toChain
      ((m : ℤ) • SingularSimplex.toChain ((cellMap n a).comp (simplexToCube n))) := by
  classical
  induction n with
  | zero =>
    refine ⟨1, ?_⟩
    rw [Units.val_one, one_zsmul]
    refine CellCongr.of_eq (congrArg SingularSimplex.toChain (ContinuousMap.ext fun t => ?_))
    have h1 := hs.range_simplexOf_subset a ⟨t, rfl⟩
    rw [RelCWComplex.closedCell_zero_eq_singleton] at h1
    exact h1.trans (congrArg (RelCWComplex.map (C := (univ : Set X)) 0 a)
      (Subsingleton.elim _ _))
  | succ n ih =>
    choose μ hμ using @ih
    obtain ⟨m, hm⟩ := hs.exists_cellCongr_simplexOf a
    obtain ⟨b, hb, -⟩ := hs.exists_facet a 0
    have h := hs.mul_cellIncidence hm hμ b
    rw [simplexIncidence_eq_sum (hs.card_face (n + 1) a), Finset.sum_eq_single 0
      (fun p _ hp => if_neg fun e => hp ((Finset.orderEmbOfFin (face (n + 1) a)
        (hs.card_face (n + 1) a)).injective ((Finset.erase_inj _
          (Finset.orderEmbOfFin_mem _ _ p)).1 (e.trans hb))))
      (fun h0 => absurd (Finset.mem_univ _) h0), if_pos hb.symm, Fin.val_zero, pow_zero,
      mul_one] at h
    obtain ⟨u, hu⟩ : IsUnit m := isUnit_of_mul_isUnit_left (h ▸ (μ b).isUnit)
    exact ⟨u, by rwa [hu]⟩

/-- The affine simplex of each cell is congruent to the cell up to a sign, and with these signs
the incidence numbers are those of the simplices. -/
theorem exists_sign_cellCongr_simplexOf :
    ∃ m : ∀ n, Cell X n → ℤˣ,
      (∀ n a, CellCongr (hs.simplexOf a).toChain
        ((m n a : ℤ) • SingularSimplex.toChain ((cellMap n a).comp (simplexToCube n)))) ∧
      ∀ n (a : Cell X (n + 1)) (b : Cell X n), cellIncidence a b =
        (m n b : ℤ) * (m (n + 1) a : ℤ) * simplexIncidence (face n b) (face (n + 1) a) := by
  choose m hm using fun n a => hs.exists_unit_cellCongr_simplexOf (n := n) a
  refine ⟨m, hm, fun n a b => ?_⟩
  have h := hs.mul_cellIncidence (hm (n + 1) a) (fun c => hm n c) b
  rw [mul_comm (m n b : ℤ), mul_assoc, ← h, ← mul_assoc, ← Units.val_mul, Int.units_mul_self,
    Units.val_one, one_mul]

omit [RelCWComplex.Finite (univ : Set X)] in
/-- The simplicial incidence numbers of the cells square to zero. -/
theorem simplexIncidence_cells_sum_mul [Fintype (Σ n, Cell X n)] (r s : Σ n, Cell X n) :
    ∑ t : Σ n, Cell X n, simplexIncidence (face r.1 r.2) (face t.1 t.2) *
      simplexIncidence (face t.1 t.2) (face s.1 s.2) = 0 :=
  simplexIncidence_sum_mul _ hs.face_injective r s fun _ _ hts hcard =>
    hs.exists_face_eq s.2 hts (Finset.card_pos.1 (by omega))

end IsSimplicialCells

/-- A triangulated space with the cells of its triangulation has simplicial cells. -/
theorem Triangulation.isSimplicialCells {M : Type} [TopologicalSpace M]
    [CWComplex (univ : Set M)] (T : Triangulation M)
    (cell : (Σ k, Cell M k) ≃ {s // s ∈ T.complex.faces})
    (hcell : ∀ a, (cell a).1.card = a.1 + 1 ∧
      RelCWComplex.openCell a.1 a.2 = T.openSimplexImage (cell a).1) :
    IsSimplicialCells (fun p => (T.homeo.symm p : Fin T.numVertices → ℝ))
      fun k a => (cell ⟨k, a⟩).1 where
  continuous := continuous_subtype_val.comp T.homeo.symm.continuous
  injective := Subtype.val_injective.comp T.homeo.symm.injective
  card_face k a := (hcell ⟨k, a⟩).1
  image_openCell k a := by
    rw [(hcell ⟨k, a⟩).2, Triangulation.openSimplexImage, image_image]
    simp only [Homeomorph.symm_apply_apply]
    exact Subtype.image_preimage_coe _ _ |>.trans (inter_eq_right.2 fun y hy =>
      mem_iUnion₂.2 ⟨_, (cell ⟨k, a⟩).2, hy.1⟩)

omit [LinearOrder V] in
/-- The subcomplexes of a complex with simplicial cells have simplicial cells. -/
theorem IsSimplicialCells.subcomplex [T2Space X] {h : X → V → ℝ}
    {face : ∀ n, Cell X n → Finset V} (hs : IsSimplicialCells h face)
    (E : RelCWComplex.Subcomplex (univ : Set X)) :
    letI := cwComplexSubtype (E : Set X)
    IsSimplicialCells (fun p : (E : Set X) => h p)
      fun n (a : {a : Cell X n // a ∈ E.I n}) => face n a.1 := by
  classical
  let _ := cwComplexSubtype (E : Set X)
  refine ⟨hs.continuous.comp continuous_subtype_val, hs.injective.comp Subtype.val_injective,
    fun n a => hs.card_face n _, fun n a => ?_⟩
  rw [← image_image h Subtype.val, ← hs.image_openCell n]
  refine congrArg (h '' ·) ?_
  show Subtype.val '' (RelCWComplex.map (C := (univ : Set (E : Set X))) n a '' ball 0 1) =
    RelCWComplex.map (C := (univ : Set X)) n a.1 '' ball 0 1
  rw [image_image]
  refine image_congr fun v hv => ?_
  show Subtype.val (dite _ _ _) = _
  rw [dif_pos (RelCWComplex.closedCell_subset_complex (C := (E : Set X)) n a
    ⟨v, ball_subset_closedBall hv, rfl⟩)]
  rfl

/-- The full subcomplex on a set of vertices, as a space in its own right, has simplicial cells:
those on these vertices. -/
theorem IsSimplicialCells.exists_fullSubcomplex [T2Space X] [RelCWComplex.Finite (univ : Set X)]
    {h : X → V → ℝ} {face : ∀ n, Cell X n → Finset V} (hs : IsSimplicialCells h face)
    (Q : Finset V) {S : Set X} (hS : S = h ⁻¹' closedSimplex Q) :
    ∃ (_ : CWComplex (univ : Set S)) (_ : RelCWComplex.Finite (univ : Set S))
      (face' : ∀ n, Cell S n → Finset V),
        IsSimplicialCells (fun p : S => h p) face' ∧ ∀ n a, face' n a ⊆ Q := by
  have hsub : ∀ n (a : Cell X n), face n a ⊆ Q → RelCWComplex.closedCell n a ⊆ S := fun n a ha =>
    fun p hp => hS ▸ closedSimplex_mono ha ((hs.image_closedCell a).le (mem_image_of_mem h hp))
  let E : RelCWComplex.Subcomplex (univ : Set X) := CWComplex.Subcomplex.mk' (univ : Set X) S
    (fun n => {a | face n a ⊆ Q}) (fun n a => hsub n a.1 a.2) (by
      refine subset_antisymm (iUnion₂_subset fun n a =>
        (RelCWComplex.openCell_subset_closedCell n _).trans (hsub n a.1 a.2)) fun p hp => ?_
      obtain ⟨n, a, ha⟩ : ∃ (n : ℕ) (a : Cell X n), p ∈ RelCWComplex.openCell n a := by
        simpa using (CWComplex.iUnion_openCell_eq_complex (C := (univ : Set X))).ge (mem_univ p)
      have hp' : h p ∈ openSimplex (face n a) := hs.image_openCell n a ▸ mem_image_of_mem h ha
      rw [hS] at hp
      exact mem_iUnion₂.2 ⟨n, ⟨a, fun v hv =>
        by_contra fun hv' => (hp'.2 v hv).ne' (hp.2 v hv')⟩, ha⟩)
  have : _root_.Finite (Σ n, Cell X n) := RelCWComplex.finite_iff_finite_cells.mp ‹_›
  have : RelCWComplex.Finite (E : Set X) := RelCWComplex.finite_of_finite_cells
    (_root_.Finite.of_injective
      (fun a : Σ n, {a : Cell X n // a ∈ E.I n} => (⟨a.1, a.2.1⟩ : Σ n, Cell X n))
      fun ⟨_, a⟩ ⟨_, b⟩ e => by
        obtain ⟨rfl, e⟩ := Sigma.mk.inj_iff.1 e
        exact congrArg _ (Subtype.ext (eq_of_heq e)))
  exact ⟨cwComplexSubtype (E : Set X), finite_cwComplexSubtype (E : Set X), _, hs.subcomplex E,
    fun n a => a.2⟩

end Canon
