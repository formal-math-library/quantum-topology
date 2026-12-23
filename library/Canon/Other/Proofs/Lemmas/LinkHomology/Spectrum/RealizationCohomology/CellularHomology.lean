import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RealizationCohomology.CubeBoundary
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.BasedChains

/-!
# The cubical complex computes the homology of a realisation

The cubical complex of a realisation maps to the singular chains modulo those at the base point
by the chains of the cubes, corrected in lower skeleta, and the map is an isomorphism on homology.
-/

noncomputable section

open Set Metric Topology

namespace Canon.LinkHomology.RealizationCohomology

open ElementComplex

variable {n k : ℕ} {F : BurnsideCubeFunctor n} (r : SpatialRefinement F k)

/-- The base point of a realisation. -/
abbrev base : r.Realization := SpatialRefinement.Realization.basePoint r

theorem skeleton_zero : skeleton r 0 = ∅ :=
  (skeletonLT_eq_lowerCells r 0).trans (eq_empty_of_forall_notMem fun w hw => by
    obtain ⟨j, hj, -⟩ := mem_iUnion₂.1 hw
    exact Nat.not_lt_zero j hj)

theorem skeleton_one_subset (hk : 0 < k) : skeleton r 1 ⊆ {base r} := fun w hw => by
  obtain ⟨j, hj, hw⟩ := mem_iUnion₂.1 ((mem_skeleton_iff r).1 hw)
  obtain rfl : j = 0 := by omega
  obtain ⟨a, v, -, rfl⟩ := mem_iUnion.1 hw
  rcases a with z | _
  · exact absurd z.2 (by omega)
  · rfl

theorem skeleton_eq_univ : skeleton r (n + k + 1) = univ := eq_univ_of_forall fun w => by
  obtain ⟨q, a, hw⟩ := exists_mem_closedCell r w
  refine (mem_skeleton_iff r).2 (mem_iUnion₂.2 ⟨q, ?_, mem_iUnion.2 ⟨a, hw⟩⟩)
  by_contra h
  exact (isEmpty_realizationCell (by omega : n + k < q)).false a

/-- The chains modulo those at the base point that come from a skeleton. -/
def skeletonPart (q m : ℕ) : AddSubgroup (OffBase (base r) m →₀ ℤ) :=
  (chainsWithin (skeleton r q) m).map (offBasePart (base r) m)

theorem skeletonPart_mono {q q' m : ℕ} (h : q ≤ q') : skeletonPart r q m ≤ skeletonPart r q' m :=
  AddSubgroup.map_mono (chainsWithin_mono (skeleton_mono r h))

theorem part_mem_skeletonPart {q m : ℕ} {c : singularChains r.Realization m}
    (h : c ∈ chainsWithin (skeleton r q) m) : offBasePart (base r) m c ∈ skeletonPart r q m :=
  AddSubgroup.mem_map_of_mem _ h

theorem mem_chainsWithin_of_part_mem {q m : ℕ} (hq : 0 < q) {c : singularChains r.Realization m}
    (h : offBasePart (base r) m c ∈ skeletonPart r q m) : c ∈ chainsWithin (skeleton r q) m :=
  mem_chainsWithin_of_offBasePart_mem _ (basePoint_mem_skeleton r hq) h

/-- A chain of a skeleton below its degree with boundary at the base point is, up to a boundary in
the skeleton, a chain at the base point. -/
theorem exists_descent (hk : 0 < k) : ∀ {q m : ℕ}, q ≤ m → ∀ {t : singularChains r.Realization m},
    t ∈ chainsWithin (skeleton r q) m →
    (singularChainComplex r.Realization).d m (m - 1) t ∈ chainsWithin {base r} (m - 1) →
    ∃ u ∈ chainsWithin (skeleton r q) (m + 1),
      t - singularBoundary r.Realization m u ∈ chainsWithin {base r} m := by
  intro q
  induction q with
  | zero =>
    intro m _ t ht _
    refine ⟨0, zero_mem _, ?_⟩
    rw [skeleton_zero, chainsWithin_empty, AddSubgroup.mem_bot] at ht
    rw [ht, map_zero, sub_zero]
    exact zero_mem _
  | succ q ih =>
    intro m hqm t ht hd
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · refine ⟨0, zero_mem _, ?_⟩
      rw [map_zero, sub_zero]
      exact chainsWithin_mono (skeleton_one_subset r hk) ht
    obtain ⟨w, hw, hlow⟩ := exists_sub_boundary_mem_preimage_skeletonLT (X := r.Realization)
      (p := id) isCoveringMap_id (n := m) (k := q) (by omega) ht
      (chainsWithin_mono (singleton_subset_iff.2 (basePoint_mem_skeleton r hq)) hd)
    obtain ⟨u, hu, hfin⟩ := ih (m := m) (by omega) hlow (by
      rcases m with - | m
      · simp
      · show singularBoundary _ m _ ∈ _
        rw [map_sub, singularBoundary_boundary, sub_zero]
        exact hd)
    refine ⟨w + u, add_mem hw (chainsWithin_mono (skeleton_mono r q.le_succ) hu), ?_⟩
    rwa [map_add, ← sub_sub]

theorem toUnitCube_cubeToBall {q : ℕ} {y : Fin q → ℝ} (hy : y ∈ Icc (0 : Fin q → ℝ) 1) :
    toUnitCube q (cubeToBall q y) = y :=
  ballToCube_cubeToBall hy

/-- The chain of a cube is a unit multiple of the radial simplex of its cell, up to a boundary
and chains of the skeleton below. -/
theorem exists_cellChain_sub_mem {q : ℕ} (z : CubeIndex F k q) : ∃ u : ℤˣ,
    ∃ w ∈ chainsWithin (skeleton r (q + 1)) (q + 1),
      cellChain r q (Finsupp.single z 1) -
        (u : ℤ) • SingularSimplex.toChain
          ((cellMap (X := r.Realization) q (.inl z : RealizationCell F k q)).comp
              (simplexToCube q)) -
        singularBoundary r.Realization q w ∈ chainsWithin (skeleton r q) q := by
  obtain ⟨u, hu⟩ := exists_isNullAway_cubeToBall_sub q
  let a : Cell r.Realization q := (.inl z : RealizationCell F k q)
  let φ := cellMap (X := r.Realization) q a
  have hcube : pushChain φ q (pushChain (cubeToBall q) q (cubeChain q)) =
      cellChain r q (Finsupp.single z 1) := by
    rw [cellChain_single, ← pushChain_comp]
    exact pushChain_congr (f := φ.comp (cubeToBall q)) (g := cubeMap r z)
      (fun y hy => congrArg (cubeMap r z) (toUnitCube_cubeToBall hy))
      (cubeChain_mem_chainsWithin q)
  have hpush : pushChain φ q (pushChain (cubeToBall q) q (cubeChain q) -
      (u : ℤ) • SingularSimplex.toChain (simplexToCube q)) = cellChain r q (Finsupp.single z 1) -
        (u : ℤ) • SingularSimplex.toChain (φ.comp (simplexToCube q)) := by
    rw [map_sub, map_zsmul, pushChain_toChain, hcube]
  obtain ⟨w, hw, hmem⟩ := exists_pushChain_sub_boundary_mem (X := r.Realization) (q := q) φ
    (fun v => range_cellMap_subset a ⟨v, rfl⟩) (P := {ballOrigin q}) (fun v a' e => by
      have h := sigma_eq_of_cellMap_eq (a := a') (b := a)
        (v := ⟨0, mem_closedBall_self zero_le_one⟩) (w := v) (by simp) e
      obtain ⟨rfl, hv⟩ := Sigma.mk.inj h
      exact eq_of_heq hv) hu (by
      rw [hpush, map_sub, map_zsmul]
      refine sub_mem ?_ (zsmul_mem ?_ _)
      · rw [cellChain_single]
        exact boundary_pushChain_cubeChain_mem _ fun y i hi =>
          cubeMap_mem_skeleton_of_boundary r z hi
      · rcases q with - | q
        · simp
        · show singularBoundary _ q _ ∈ _
          rw [← ContinuousMap.comp_id (φ.comp _), ← pushChain_toChain,
            ← pushChain_singularBoundary]
          refine pushChain_mem_chainsWithin _ ?_ (singularBoundary_id_mem_simplexFrontier q)
          intro t ht
          obtain ⟨i, hi⟩ := ht
          exact cellMap_mem_skeletonLT_of_norm_eq a (norm_simplexToCube_of_eq_zero t hi))
  exact ⟨u, w, hw, hpush ▸ hmem⟩

theorem exists_boundary_cellChain_sub_mem' (hk : 0 < k) {q : ℕ}
    (y : CubeIndex F k (q + 1) →₀ ℤ) :
    ∃ b ∈ chainsWithin (skeleton r (q + 1)) (q + 1),
      singularBoundary r.Realization q (cellChain r (q + 1) y) -
        cellChain r q (cubicalBoundary F k q y) -
        singularBoundary r.Realization q b ∈ chainsWithin (skeleton r q) q := by
  induction y using Finsupp.induction_linear with
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add y y' hy hy' =>
    obtain ⟨b, hb, h⟩ := hy
    obtain ⟨b', hb', h'⟩ := hy'
    refine ⟨b + b', add_mem hb hb', ?_⟩
    convert add_mem h h' using 1
    simp only [map_add]
    abel
  | single z t =>
    obtain ⟨b, hb, h⟩ := exists_boundary_cellChain_sub_mem r hk z
    refine ⟨t • b, zsmul_mem hb t, ?_⟩
    convert zsmul_mem h t using 1
    rw [← Finsupp.smul_single_one z t]
    simp only [map_zsmul, zsmul_sub]

/-- A combination of cubes whose chain is a boundary in its skeleton modulo the skeleton below is
zero. -/
theorem eq_zero_of_cellChain_mem (hk : 0 < k) {q : ℕ} (y : CubeIndex F k q →₀ ℤ)
    {w : singularChains r.Realization (q + 1)}
    (hw : w ∈ chainsWithin (skeleton r (q + 1)) (q + 1))
    (h : cellChain r q y - singularBoundary r.Realization q w ∈ chainsWithin (skeleton r q) q) :
    y = 0 := by
  classical
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact Finsupp.ext fun z => absurd z.2 (by omega)
  have := finite_cubeIndex F k q
  have := Fintype.ofFinite (CubeIndex F k q)
  have : IsEmpty (PLift (q = 0)) := ⟨fun h => by have := h.down; omega⟩
  choose u w' hw' hu using fun z : CubeIndex F k q => exists_cellChain_sub_mem r z
  let m : Cell r.Realization q → ℤ := Sum.elim (fun z => y z * (u z : ℤ)) fun e => isEmptyElim e
  let : Fintype (Cell r.Realization q) :=
    inferInstanceAs (Fintype (CubeIndex F k q ⊕ PLift (q = 0)))
  have hy : cellChain r q y = ∑ z, y z • cellChain r q (Finsupp.single z 1) := by
    conv_lhs => rw [← Finsupp.univ_sum_single y]
    rw [map_sum]
    exact Finset.sum_congr rfl fun z _ => by rw [← map_zsmul, Finsupp.smul_single_one]
  have hm := eq_zero_of_sum_cells_mem (X := r.Realization) m
    (w := w - ∑ z, y z • w' z) (sub_mem hw (sum_mem fun z _ => zsmul_mem (hw' z) _)) (by
      have e : ∑ a, m a • SingularSimplex.toChain
          ((cellMap (X := r.Realization) q a).comp (simplexToCube q)) =
          ∑ z, y z • ((u z : ℤ) • SingularSimplex.toChain ((cellMap (X := r.Realization) q
            (.inl z : RealizationCell F k q)).comp (simplexToCube q))) := by
        show ∑ a : CubeIndex F k q ⊕ PLift (q = 0), _ = _
        rw [Fintype.sum_sum_type, Fintype.sum_empty (ι := PLift (q = 0)), add_zero]
        exact Finset.sum_congr rfl fun z _ => mul_smul (y z) (u z : ℤ) _
      rw [e]
      convert sub_mem h (sum_mem (t := Finset.univ) fun z _ => zsmul_mem (hu z) (y z)) using 1
      simp only [map_sub, map_sum, map_zsmul, hy, zsmul_sub, Finset.sum_sub_distrib]
      abel)
  refine Finsupp.ext fun z => ?_
  have := congrFun hm (.inl z : RealizationCell F k q)
  exact (mul_eq_zero.1 this).resolve_right (Units.ne_zero (u z))

/-- The cubical differential squares to zero. -/
theorem cubicalBoundary_cubicalBoundary (r : SpatialRefinement F k) (hk : 0 < k) (q : ℕ)
    (x : CubeIndex F k (q + 1 + 1) →₀ ℤ) :
    cubicalBoundary F k q (cubicalBoundary F k (q + 1) x) = 0 := by
  obtain ⟨b, hb, h⟩ := exists_boundary_cellChain_sub_mem' r hk x
  obtain ⟨b', hb', h'⟩ := exists_boundary_cellChain_sub_mem' r hk (cubicalBoundary F k (q + 1) x)
  set c := singularBoundary r.Realization (q + 1) (cellChain r (q + 1 + 1) x) -
    cellChain r (q + 1) (cubicalBoundary F k (q + 1) x) -
      singularBoundary r.Realization (q + 1) b with hc
  have e : singularBoundary r.Realization q c =
      -singularBoundary r.Realization q
        (cellChain r (q + 1) (cubicalBoundary F k (q + 1) x)) := by
    rw [hc, map_sub, map_sub, singularBoundary_boundary, singularBoundary_boundary, zero_sub,
      sub_zero]
  refine eq_zero_of_cellChain_mem r hk _ (w := -b' - c) (sub_mem (neg_mem hb') h) ?_
  convert neg_mem h' using 1
  rw [map_sub, map_neg, e]
  abel

/-- A map from a degree of the cubical complex to the chains modulo those at the base point that
is the chain of each cube up to lower skeleta and sends boundaries to cycles. -/
structure Stage (q : ℕ) where
  /-- The map. -/
  map : (CubeIndex F k q →₀ ℤ) →+ (OffBase (base r) q →₀ ℤ)
  approx : ∀ x, map x - offBasePart (base r) q (cellChain r q x) ∈ skeletonPart r q q
  cycle : ∀ x, (offBaseComplex (base r)).d q (q - 1) (map (cubicalBoundary F k q x)) = 0

theorem exists_lift (hk : 0 < k) {q : ℕ} (S : Stage r q) (z : CubeIndex F k (q + 1)) :
    ∃ c : OffBase (base r) (q + 1) →₀ ℤ,
      offBaseBoundary (base r) q c = S.map (cubicalBoundary F k q (Finsupp.single z 1)) ∧
        c - offBasePart (base r) (q + 1) (cellChain r (q + 1) (Finsupp.single z 1)) ∈
          skeletonPart r (q + 1) (q + 1) := by
  obtain ⟨b, hb, h⟩ := exists_boundary_cellChain_sub_mem r hk z
  obtain ⟨s, hs, hsm⟩ := AddSubgroup.mem_map.1
    (S.approx (cubicalBoundary F k q (Finsupp.single z 1)))
  set e := cellChain r (q + 1) (Finsupp.single z 1)
  set d := cellChain r q (cubicalBoundary F k q (Finsupp.single z 1))
  set t := singularBoundary r.Realization q e - d - singularBoundary r.Realization q b - s with ht
  have hpart : offBasePart (base r) q t =
      offBaseBoundary (base r) q (offBasePart (base r) (q + 1) (e - b)) -
        S.map (cubicalBoundary F k q (Finsupp.single z 1)) := by
    rw [offBaseBoundary_part, ht]
    simp only [map_sub, hsm]
    abel
  have hd : (singularChainComplex r.Realization).d q (q - 1) t ∈
      chainsWithin {base r} (q - 1) := by
    rcases q with - | q
    · simp
    refine mem_chainsWithin_of_offBasePart_eq_zero _ ?_
    show offBasePart (base r) q (singularBoundary r.Realization q t) = 0
    rw [← offBaseBoundary_part, hpart, map_sub, offBaseBoundary_offBaseBoundary,
      show offBaseBoundary (base r) q (S.map _) = 0 from
        (ofBasis_d (δ := offBaseBoundary (base r)) q _).symm.trans
          (S.cycle (Finsupp.single z 1)), sub_zero]
  obtain ⟨v, hv, hvt⟩ := exists_descent r hk le_rfl (sub_mem h hs) hd
  refine ⟨offBasePart (base r) (q + 1) (e - b - v), ?_, ?_⟩
  · have h0 := offBasePart_eq_zero (base r) hvt
    rw [map_sub, ← offBaseBoundary_part, hpart, sub_sub, sub_eq_zero] at h0
    rw [map_sub (offBasePart (base r) (q + 1)), map_sub (offBaseBoundary (base r) q), h0,
      add_sub_cancel_right]
  · rw [← map_sub, show e - b - v - e = -(b + v) by abel]
    exact part_mem_skeletonPart r
      (neg_mem (add_mem hb (chainsWithin_mono (skeleton_mono r q.le_succ) hv)))

/-- The stage in degree zero. -/
def Stage.initial : Stage r 0 where
  map := (offBasePart (base r) 0).comp (cellChain r 0)
  approx x := by simp
  cycle x := DFunLike.congr_fun ((offBaseComplex (base r)).shape 0 (0 - 1) (by omega)) _

/-- The next stage. -/
def Stage.next (hk : 0 < k) {q : ℕ} (S : Stage r q) : Stage r (q + 1) where
  map := ofValues fun z => (exists_lift r hk S z).choose
  approx x := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, add_sub_add_comm]
      exact add_mem hx hy
    | single z t =>
      rw [← Finsupp.smul_single_one z t]
      simp only [map_zsmul, ← zsmul_sub]
      rw [ofValues_single, one_smul]
      exact zsmul_mem (exists_lift r hk S z).choose_spec.2 t
  cycle x := by
    have key : ∀ y : CubeIndex F k (q + 1) →₀ ℤ, offBaseBoundary (base r) q
        (ofValues (fun z => (exists_lift r hk S z).choose) y) =
          S.map (cubicalBoundary F k q y) := fun y => by
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y y' hy hy' => simp [hy, hy']
      | single z t =>
        rw [← Finsupp.smul_single_one z t]
        simp only [map_zsmul, ofValues_single, one_smul]
        rw [(exists_lift r hk S z).choose_spec.1]
    refine (ofBasis_d (δ := offBaseBoundary (base r)) q _).trans ?_
    rw [key, cubicalBoundary_cubicalBoundary r hk, map_zero]

theorem Stage.boundary_next (hk : 0 < k) {q : ℕ} (S : Stage r q)
    (y : CubeIndex F k (q + 1) →₀ ℤ) :
    offBaseBoundary (base r) q ((S.next r hk).map y) = S.map (cubicalBoundary F k q y) := by
  induction y using Finsupp.induction_linear with
  | zero => simp
  | add y y' hy hy' => simp [hy, hy']
  | single z t =>
    rw [← Finsupp.smul_single_one z t]
    simp only [map_zsmul, Stage.next, ofValues_single, one_smul]
    rw [(exists_lift r hk S z).choose_spec.1]

/-- The stages. -/
def stage (hk : 0 < k) : ∀ q, Stage r q
  | 0 => Stage.initial r
  | q + 1 => (stage hk q).next r hk

/-- The cubes as chains modulo those at the base point. -/
def cubeHom (hk : 0 < k) :
    Hom (cubicalComplex (cubicalBoundary_cubicalBoundary r hk)) (offBaseComplex (base r)) where
  f q := (stage r hk q).map
  comm i j x := by
    rcases eq_or_ne (j + 1) i with rfl | h
    · rw [ofBasis_d, ofBasis_d]
      exact ((stage r hk j).boundary_next r hk x).symm
    · rw [(cubicalComplex _).shape i j h, (offBaseComplex (base r)).shape i j h]
      exact map_zero _

/-- The filtration by the skeleta. -/
def skeletonFiltration : Filtration (offBaseComplex (base r)) where
  F := skeletonPart r
  F_zero m := by
    rw [skeletonPart, skeleton_zero, chainsWithin_empty, AddSubgroup.map_bot]
  mono q m := skeletonPart_mono r q.le_succ
  d_mem q i j x hx := by
    rcases eq_or_ne (j + 1) i with rfl | h
    · obtain ⟨c, hc, rfl⟩ := AddSubgroup.mem_map.1 hx
      rw [ofBasis_d, offBaseBoundary_part]
      exact part_mem_skeletonPart r (singularBoundary_mem_chainsWithin hc)
    · rw [(offBaseComplex (base r)).shape i j h]
      exact zero_mem _
  exhaustive m y := ⟨n + k + 1, by
    rw [← offBasePart_lift (base r) y]
    exact part_mem_skeletonPart r (by simp [skeleton_eq_univ, chainsWithin_univ])⟩

theorem exists_sub_cubes_mem {q : ℕ} (hq : 0 < q)
    {z : singularChains r.Realization q} (hz : z ∈ chainsWithin (skeleton r (q + 1)) q)
    (hd : (singularChainComplex r.Realization).d q (q - 1) z ∈
      chainsWithin (skeleton r q) (q - 1)) :
    ∃ s : CubeIndex F k q →₀ ℤ, ∃ w ∈ chainsWithin (skeleton r (q + 1)) (q + 1),
      z - cellChain r q s - singularBoundary r.Realization q w ∈
        chainsWithin (skeleton r q) q := by
  classical
  have := finite_cubeIndex F k q
  have := Fintype.ofFinite (CubeIndex F k q)
  have : IsEmpty (PLift (q = 0)) := ⟨fun h => by have := h.down; omega⟩
  let : Fintype (Cell r.Realization q) :=
    inferInstanceAs (Fintype (CubeIndex F k q ⊕ PLift (q = 0)))
  obtain ⟨m, w, hw, h⟩ := exists_sub_sum_cells_mem (X := r.Realization) hz hd
  choose u w' hw' hu using fun z : CubeIndex F k q => exists_cellChain_sub_mem r z
  let a : CubeIndex F k q → ℤ := fun c => m (.inl c : RealizationCell F k q) * (u c : ℤ)
  refine ⟨∑ c, Finsupp.single c (a c), w - ∑ c, a c • w' c,
    sub_mem hw (sum_mem fun c _ => zsmul_mem (hw' c) _), ?_⟩
  have hu2 : ∀ c, a c * (u c : ℤ) = m (.inl c : RealizationCell F k q) := fun c => by
    rw [show a c = _ * _ from rfl, mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      mul_one]
  have e : ∑ b, m b • SingularSimplex.toChain
      ((cellMap (X := r.Realization) q b).comp (simplexToCube q)) =
      ∑ c, (a c) • ((u c : ℤ) • SingularSimplex.toChain ((cellMap (X := r.Realization) q
        (.inl c : RealizationCell F k q)).comp (simplexToCube q))) := by
    show ∑ b : CubeIndex F k q ⊕ PLift (q = 0), _ = _
    rw [Fintype.sum_sum_type, Fintype.sum_empty (ι := PLift (q = 0)), add_zero]
    exact Finset.sum_congr rfl fun c _ => by rw [smul_smul, hu2]
  rw [e] at h
  convert sub_mem h (sum_mem (t := Finset.univ) fun c _ => zsmul_mem (hu c) (a c)) using 1
  have hs : cellChain r q (∑ c, Finsupp.single c (a c)) =
      ∑ c, a c • cellChain r q (Finsupp.single c 1) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [← map_zsmul, Finsupp.smul_single_one]
  simp only [hs, map_sub, map_sum, map_zsmul, zsmul_sub, Finset.sum_sub_distrib]
  abel

/-- The cubical complex has the homology of the realisation relative to its base point. -/
theorem isHomologyIso_cubeHom (hk : 0 < k) : (cubeHom r hk).IsHomologyIso := by
  refine (cubeHom r hk).isHomologyIso_of_filtration (degreeFiltration _) (skeletonFiltration r)
    (fun q m s hs => ?_) (fun q m => ?_) fun q m => ?_
  · by_cases h : m < q
    · obtain ⟨c, hc, hcs⟩ := AddSubgroup.mem_map.1 ((stage r hk m).approx s)
      show (stage r hk m).map s ∈ skeletonPart r q m
      rw [eq_add_of_sub_eq hcs.symm]
      refine add_mem (skeletonPart_mono r h.le (part_mem_skeletonPart r hc))
        (skeletonPart_mono r (Nat.succ_le_of_lt h) (part_mem_skeletonPart r ?_))
      refine map_mem_of_mem_supportedOn (P := fun _ => True) (cellChain r m) (fun z _ => ?_)
        fun z hz => absurd trivial hz
      rw [cellChain_single]
      exact pushChain_mem _ (cubeMap_mem_skeleton r z) _
    · simp only [degreeFiltration, if_neg h, AddSubgroup.mem_bot] at hs
      rw [hs, map_zero]
      exact zero_mem _
  · intro (y : OffBase (base r) m →₀ ℤ) hy hdy
    obtain ⟨z, hz, rfl⟩ := AddSubgroup.mem_map.1 hy
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · refine ⟨0, zero_mem _, 0, zero_mem _, ?_⟩
      rw [map_zero, map_zero, sub_zero, sub_zero,
        offBasePart_eq_zero (base r) (chainsWithin_mono (skeleton_one_subset r hk) hz)]
      exact zero_mem _
    have hd : (singularChainComplex r.Realization).d m (m - 1) z ∈
        chainsWithin (skeleton r q) (m - 1) := by
      rcases m with - | m
      · simp
      refine mem_chainsWithin_of_part_mem r hq ?_
      show offBasePart (base r) m (singularBoundary r.Realization m z) ∈ skeletonPart r q m
      rw [← offBaseBoundary_part, ← ofBasis_d]
      exact hdy m
    rcases eq_or_ne m q with rfl | hmq
    · obtain ⟨s, w, hw, h⟩ := exists_sub_cubes_mem r hq hz hd
      obtain ⟨c, hc, hcs⟩ := AddSubgroup.mem_map.1 ((stage r hk m).approx s)
      refine ⟨s, by simp [degreeFiltration], offBasePart (base r) (m + 1) w,
        part_mem_skeletonPart r hw, ?_⟩
      rw [ofBasis_d, offBaseBoundary_part]
      show offBasePart (base r) m z - (stage r hk m).map s -
        offBasePart (base r) m _ ∈ skeletonPart r m m
      convert part_mem_skeletonPart r (sub_mem h hc) using 1
      rw [map_sub, map_sub, map_sub, hcs]
      abel
    · obtain ⟨w, hw, h⟩ := exists_sub_boundary_mem_preimage_skeletonLT (X := r.Realization)
        (p := id) isCoveringMap_id (n := m) (k := q) hmq hz hd
      refine ⟨0, zero_mem _, offBasePart (base r) (m + 1) w, part_mem_skeletonPart r hw, ?_⟩
      rw [map_zero, sub_zero, ofBasis_d, offBaseBoundary_part, ← map_sub]
      exact part_mem_skeletonPart r h
  · intro (s : CubeIndex F k m →₀ ℤ) hs b hb he
    by_cases hm : m < q
    · simp [degreeFiltration, hm]
    simp only [degreeFiltration, if_neg hm, AddSubgroup.mem_bot]
    by_cases hm' : m < q + 1
    swap
    · simp only [degreeFiltration, if_neg hm', AddSubgroup.mem_bot] at hs
      exact hs
    obtain rfl : m = q := by omega
    rcases Nat.eq_zero_or_pos m with rfl | hq
    · exact Finsupp.ext fun z => absurd z.2 (by omega)
    obtain ⟨w, hw, rfl⟩ := AddSubgroup.mem_map.1 hb
    obtain ⟨c, hc, hcs⟩ := AddSubgroup.mem_map.1 ((stage r hk m).approx s)
    rw [ofBasis_d, offBaseBoundary_part] at he
    change (stage r hk m).map s - _ ∈ skeletonPart r m m at he
    rw [eq_add_of_sub_eq hcs.symm, add_sub_assoc, ← map_sub] at he
    have h := mem_chainsWithin_of_part_mem r hq
      ((AddSubgroup.add_mem_cancel_left _ (part_mem_skeletonPart r hc)).1 he)
    exact eq_zero_of_cellChain_mem r hk s hw h

end Canon.LinkHomology.RealizationCohomology

end
