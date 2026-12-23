/-
Trees of clusters of points in a half space and their coordinates.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Model trees of clusters in the half space

Finitely many points of the closed half space `x₀ ≥ 0`, some of them bound to the hyperplane
`x₀ = 0`, degenerate along trees of clusters.  A cluster is a set of points together with a flag
which says whether its centre is bound to the hyperplane.  A tree gives coordinates on such
configurations: a scale for each cluster relative to the next larger one and a position of each
cluster and point relative to it.  The scale and the centre of any cluster, relative to any larger
one, are polynomials in these coordinates and compose along inclusions.

## Main definitions

* `QuantisationTheory.BVBFV.ModelTree`: the trees.
* `QuantisationTheory.BVBFV.ModelTree.ratio`, `QuantisationTheory.BVBFV.ModelTree.offset`: the scale
  and the centre of a cluster relative to a larger one or to the whole space.
* `QuantisationTheory.BVBFV.ModelTree.position`: the positions of the points.
* `QuantisationTheory.BVBFV.ModelTree.IsAdmissible`: the coordinates at which distinct points stay
  distinct after rescaling.

## Main results

* `QuantisationTheory.BVBFV.ModelTree.ratio_mul_ratio`,
  `QuantisationTheory.BVBFV.ModelTree.offset_add_ratio_smul_offset`: composition along inclusions.
* `QuantisationTheory.BVBFV.ModelTree.position_injective`: with positive scales admissible
  coordinates give distinct points.
-/

open scoped ContDiff

noncomputable section

namespace QuantisationTheory.BVBFV

/-- A cluster: a set of points and whether its centre is bound to the hyperplane. -/
abbrev PointCluster (P : Type*) : Type _ :=
  Finset P × Bool

/-- The coordinates of trees of clusters: a relative scale and a relative position of every
cluster, of which a tree uses those of its own. -/
abbrev TreeCoords (P : Type*) (n : ℕ) : Type _ :=
  (PointCluster P → ℝ) × (PointCluster P → EuclideanSpace ℝ (Fin (n + 1)))

/-- The orthogonal projection to the hyperplane `x₀ = 0`. -/
def hyperplaneProjection (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  ContinuousLinearMap.id ℝ _ -
    (EuclideanSpace.proj (0 : Fin (n + 1))).smulRight (EuclideanSpace.single 0 (1 : ℝ))

@[simp] theorem hyperplaneProjection_apply_zero {n : ℕ} (v : EuclideanSpace ℝ (Fin (n + 1))) :
    hyperplaneProjection n v 0 = 0 := by
  simp [hyperplaneProjection]

theorem hyperplaneProjection_eq_self {n : ℕ} {v : EuclideanSpace ℝ (Fin (n + 1))} (h : v 0 = 0) :
    hyperplaneProjection n v = v := by
  simp [hyperplaneProjection, h]

variable {P : Type*} [DecidableEq P] {wall : Finset P} {n : ℕ}

/-- The cluster of one point, bound to the hyperplane exactly when the point is. -/
def leafCluster (wall : Finset P) (i : P) : PointCluster P :=
  ({i}, decide (i ∈ wall))

/-- The least cluster with two points. -/
def joinCluster (wall : Finset P) (i j : P) : PointCluster P :=
  ({i, j}, decide (i ∈ wall) || decide (j ∈ wall))

theorem leafCluster_le_iff {i : P} {B : PointCluster P} :
    leafCluster wall i ≤ B ↔ i ∈ B.1 ∧ (i ∈ wall → B.2 = true) := by
  simp [leafCluster, Prod.le_def, Bool.le_iff_imp]

theorem leafCluster_le_wallCluster (i : P) : leafCluster wall i ≤ (({i}, true) : PointCluster P) :=
  ⟨le_rfl, Bool.le_true _⟩

theorem leafCluster_le_joinCluster_left (i j : P) :
    leafCluster wall i ≤ joinCluster wall i j :=
  leafCluster_le_iff.2 ⟨by simp [joinCluster], fun h => by simp [joinCluster, h]⟩

theorem leafCluster_le_joinCluster_right (i j : P) :
    leafCluster wall j ≤ joinCluster wall i j :=
  leafCluster_le_iff.2 ⟨by simp [joinCluster], fun h => by simp [joinCluster, h]⟩

/-- A **model tree**: a family of clusters any two of which are nested or disjoint, none of them
that of one point, the clusters with free centre having no points on the hyperplane. -/
structure ModelTree (P : Type*) [DecidableEq P] (wall : Finset P) where
  /-- The clusters. -/
  nodes : Finset (PointCluster P)
  /-- They are not empty. -/
  nonempty_fst : ∀ B ∈ nodes, B.1.Nonempty
  /-- Two of them are nested or disjoint. -/
  nested : ∀ B ∈ nodes, ∀ C ∈ nodes, B ≤ C ∨ C ≤ B ∨ Disjoint B.1 C.1
  /-- The free ones avoid the points bound to the hyperplane. -/
  free_disjoint_wall : ∀ B ∈ nodes, B.2 = false → Disjoint B.1 wall
  /-- None is that of one point. -/
  ne_leaf : ∀ i, leafCluster wall i ∉ nodes

/-- The relative position of a cluster, projected to the hyperplane if the cluster is bound to
it. -/
def placedPosition (c : TreeCoords P n) (A : PointCluster P) : EuclideanSpace ℝ (Fin (n + 1)) :=
  if A.2 then hyperplaneProjection n (c.2 A) else c.2 A

omit [DecidableEq P] in
theorem placedPosition_apply_zero (c : TreeCoords P n) {A : PointCluster P} (h : A.2 = true) :
    placedPosition c A 0 = 0 := by
  simp [placedPosition, h]

omit [DecidableEq P] in
theorem contDiff_placedPosition [Fintype P] (A : PointCluster P) :
    ContDiff ℝ ∞ fun c : TreeCoords P n => placedPosition c A := by
  unfold placedPosition
  cases A.2
  all_goals simp only [Bool.false_eq_true, if_false, if_true]
  · fun_prop
  · fun_prop

namespace ModelTree

variable [Fintype P] (𝒯 : ModelTree P wall)

/-- The clusters of the tree and those of single points. -/
def items : Finset (PointCluster P) :=
  𝒯.nodes ∪ Finset.univ.image (leafCluster wall)

/-- The scale of the cluster `C` relative to `C'`, `⊤` standing for the whole space: the product
of the relative scales of the clusters of the tree containing `C` and not `C'`. -/
def ratio (C : PointCluster P) (C' : WithTop (PointCluster P)) (c : TreeCoords P n) : ℝ :=
  ∏ B ∈ 𝒯.nodes.filter (fun B => C ≤ B ∧ ¬C' ≤ (B : WithTop (PointCluster P))), c.1 B

/-- The centre of the cluster `C` relative to `C'`, in units of the scale of `C'`. -/
def offset (C : PointCluster P) (C' : WithTop (PointCluster P)) (c : TreeCoords P n) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  ∑ A ∈ 𝒯.items.filter (fun A => C ≤ A ∧ ¬C' ≤ (A : WithTop (PointCluster P))),
    (∏ B ∈ 𝒯.nodes.filter (fun B => (A ≤ B ∧ A ≠ B) ∧ ¬C' ≤ (B : WithTop (PointCluster P))), c.1 B) •
      placedPosition c A

/-- The position of a point. -/
def position (c : TreeCoords P n) (i : P) : EuclideanSpace ℝ (Fin (n + 1)) :=
  𝒯.offset (leafCluster wall i) ⊤ c

/-- The height of a point over the hyperplane in units of the scale of its projection. -/
def heightOffset (i : P) (c : TreeCoords P n) : ℝ :=
  𝒯.offset (leafCluster wall i) ((({i}, true) : PointCluster P) : WithTop (PointCluster P)) c 0

/-- The difference of two points in units of the scale of their least cluster. -/
def pairOffset (i j : P) (c : TreeCoords P n) : EuclideanSpace ℝ (Fin (n + 1)) :=
  𝒯.offset (leafCluster wall j) (joinCluster wall i j : WithTop (PointCluster P)) c -
    𝒯.offset (leafCluster wall i) (joinCluster wall i j : WithTop (PointCluster P)) c

/-- The coordinates are **admissible**: the scales are not negative, the points not bound to the
hyperplane are above it and different points differ, in units of the scales in question. -/
def IsAdmissible (c : TreeCoords P n) : Prop :=
  (∀ B ∈ 𝒯.nodes, 0 ≤ c.1 B) ∧ (∀ i ∉ wall, 0 < 𝒯.heightOffset i c) ∧
    ∀ i j, i ≠ j → 𝒯.pairOffset i j c ≠ 0

theorem mem_items {A : PointCluster P} :
    A ∈ 𝒯.items ↔ A ∈ 𝒯.nodes ∨ ∃ i, leafCluster wall i = A := by
  simp [items]

theorem leafCluster_mem_items (i : P) : leafCluster wall i ∈ 𝒯.items :=
  𝒯.mem_items.2 (Or.inr ⟨i, rfl⟩)

theorem items_nonempty_fst {A : PointCluster P} (hA : A ∈ 𝒯.items) : A.1.Nonempty := by
  rcases 𝒯.mem_items.1 hA with h | ⟨i, rfl⟩
  exacts [𝒯.nonempty_fst A h, Finset.singleton_nonempty i]

/-- A point of a free cluster of the tree is not bound to the hyperplane. -/
theorem eq_true_of_mem {B : PointCluster P} (hB : B ∈ 𝒯.items) {i : P} (hi : i ∈ B.1)
    (hw : i ∈ wall) : B.2 = true := by
  rcases 𝒯.mem_items.1 hB with h | ⟨j, rfl⟩
  · by_contra hf
    exact Finset.disjoint_left.1 (𝒯.free_disjoint_wall B h (by simpa using hf)) hi hw
  · simp only [leafCluster, Finset.mem_singleton] at hi
    subst hi
    simp [leafCluster, hw]

/-- Two items are nested or disjoint. -/
theorem items_nested {A B : PointCluster P} (hA : A ∈ 𝒯.items) (hB : B ∈ 𝒯.items) :
    A ≤ B ∨ B ≤ A ∨ Disjoint A.1 B.1 := by
  have key : ∀ i, ∀ B ∈ 𝒯.items, leafCluster wall i ≤ B ∨ Disjoint (leafCluster wall i).1 B.1 := by
    intro i B hB
    by_cases hi : i ∈ B.1
    · exact Or.inl (leafCluster_le_iff.2 ⟨hi, 𝒯.eq_true_of_mem hB hi⟩)
    · exact Or.inr (by simp [leafCluster, hi])
  rcases 𝒯.mem_items.1 hA with h | ⟨i, rfl⟩
  · rcases 𝒯.mem_items.1 hB with h' | ⟨j, rfl⟩
    · exact 𝒯.nested A h B h'
    · rcases key j A hA with h' | h'
      exacts [Or.inr (Or.inl h'), Or.inr (Or.inr h'.symm)]
  · rcases key i B hB with h' | h'
    exacts [Or.inl h', Or.inr (Or.inr h')]

/-- Two items with a point in common are nested. -/
theorem le_or_le_of_mem {A B : PointCluster P} (hA : A ∈ 𝒯.items) (hB : B ∈ 𝒯.items) {i : P}
    (hiA : i ∈ A.1) (hiB : i ∈ B.1) : A ≤ B ∨ B ≤ A := by
  rcases 𝒯.items_nested hA hB with h | h | h
  exacts [Or.inl h, Or.inr h, absurd hiB (Finset.disjoint_left.1 h hiA)]

theorem node_mem_items {B : PointCluster P} (hB : B ∈ 𝒯.nodes) : B ∈ 𝒯.items :=
  𝒯.mem_items.2 (Or.inl hB)

variable {C C' : PointCluster P} {C'' : WithTop (PointCluster P)}

omit [Fintype P] in
/-- A cluster has the scale one relative to itself. -/
@[simp] theorem ratio_self (C : PointCluster P) (c : TreeCoords P n) :
    𝒯.ratio C C c = 1 := by
  simp [ratio]

/-- A cluster is centred at itself. -/
@[simp] theorem offset_self (C : PointCluster P) (c : TreeCoords P n) :
    𝒯.offset C C c = 0 := by
  simp [offset]

omit [Fintype P] in
/-- Scales multiply along inclusions. -/
theorem ratio_mul_ratio (h : C ≤ C') (h' : (C' : WithTop (PointCluster P)) ≤ C'')
    (c : TreeCoords P n) :
    𝒯.ratio C C' c * 𝒯.ratio C' C'' c = 𝒯.ratio C C'' c := by
  unfold ratio
  rw [← Finset.prod_union (Finset.disjoint_filter.2 fun B _ h1 h2 =>
    h1.2 (WithTop.coe_le_coe.2 h2.1))]
  refine Finset.prod_congr ?_ fun _ _ => rfl
  rw [← Finset.filter_or]
  refine Finset.filter_congr fun B _ => ?_
  simp only [WithTop.coe_le_coe]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, fun h3 => h2 (WithTop.coe_le_coe.1 (h'.trans h3))⟩
    · exact ⟨h.trans h1, h2⟩
  · rintro ⟨h1, h2⟩
    by_cases h3 : C' ≤ B
    exacts [Or.inr ⟨h3, h2⟩, Or.inl ⟨h1, h3⟩]

/-- Centres compose along inclusions. -/
theorem offset_add_ratio_smul_offset (hC : C.1.Nonempty) (h : C ≤ C')
    (h' : (C' : WithTop (PointCluster P)) ≤ C'') (c : TreeCoords P n) :
    𝒯.offset C' C'' c + 𝒯.ratio C' C'' c • 𝒯.offset C C' c = 𝒯.offset C C'' c := by
  obtain ⟨i, hi⟩ := hC
  unfold offset
  rw [Finset.smul_sum, ← Finset.sum_filter_add_sum_filter_not
    (𝒯.items.filter fun A => C ≤ A ∧ ¬C'' ≤ (A : WithTop (PointCluster P))) (fun A => C' ≤ A),
    Finset.filter_filter, Finset.filter_filter]
  refine congrArg₂ (· + ·) (Finset.sum_congr (Finset.filter_congr fun A _ => ?_) fun _ _ => rfl)
    (Finset.sum_congr (Finset.filter_congr fun A _ => ?_) fun A hA => ?_)
  · exact ⟨fun h1 => ⟨⟨h.trans h1.1, h1.2⟩, h1.1⟩, fun h1 => ⟨h1.2, h1.1.2⟩⟩
  · simp only [WithTop.coe_le_coe]
    exact ⟨fun h1 => ⟨⟨h1.1, fun h3 => h1.2 (WithTop.coe_le_coe.1 (h'.trans h3))⟩, h1.2⟩,
      fun h1 => ⟨h1.1.1, h1.2⟩⟩
  simp only [Finset.mem_filter] at hA
  obtain ⟨hA, ⟨hCA, -⟩, hC'A⟩ := hA
  rw [smul_smul, ratio, ← Finset.prod_union (Finset.disjoint_filter.2 fun B _ h1 h2 =>
    h2.2 (WithTop.coe_le_coe.2 h1.1))]
  congr 1
  refine Finset.prod_congr ?_ fun _ _ => rfl
  rw [← Finset.filter_or]
  refine Finset.filter_congr fun B hB => ?_
  simp only [WithTop.coe_le_coe]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨?_, h2⟩
      rcases 𝒯.le_or_le_of_mem hA (𝒯.node_mem_items hB) (hCA.1 hi) (h.1.trans h1.1 hi) with
        h3 | h3
      · refine ⟨h3, ?_⟩
        rintro rfl
        exact hC'A h1
      · exact absurd (h1.trans h3) hC'A
    · exact ⟨h1, fun h3 => h2 (WithTop.coe_le_coe.1 (h'.trans h3))⟩
  · rintro ⟨h1, h2⟩
    by_cases h3 : C' ≤ B
    exacts [Or.inl ⟨h3, h2⟩, Or.inr ⟨h1, h3⟩]

/-- The position of a point through the centre and scale of a cluster with it. -/
theorem position_eq {i : P} (h : leafCluster wall i ≤ C) (c : TreeCoords P n) :
    𝒯.position c i = 𝒯.offset C ⊤ c + 𝒯.ratio C ⊤ c • 𝒯.offset (leafCluster wall i) C c :=
  (𝒯.offset_add_ratio_smul_offset (Finset.singleton_nonempty i) h le_top c).symm

/-- A cluster bound to the hyperplane has its centre there. -/
theorem offset_apply_zero (hC : C.2 = true) (C' : WithTop (PointCluster P)) (c : TreeCoords P n) :
    𝒯.offset C C' c 0 = 0 := by
  simp only [offset, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply]
  refine Finset.sum_eq_zero fun A hA => ?_
  rw [placedPosition_apply_zero c (Bool.eq_true_of_true_le (hC ▸ (Finset.mem_filter.1 hA).2.1.2)),
    smul_zero]

/-- The height of a point is its height relative to its projection times the scale of this. -/
theorem position_apply_zero (i : P) (c : TreeCoords P n) :
    𝒯.position c i 0 =
      𝒯.ratio ({i}, true) ⊤ c * 𝒯.heightOffset i c := by
  rw [𝒯.position_eq (leafCluster_le_wallCluster i) c]
  simp [heightOffset, 𝒯.offset_apply_zero (C := (({i}, true) : PointCluster P)) rfl]

/-- Points bound to the hyperplane lie on it. -/
theorem position_apply_zero_of_mem {i : P} (hi : i ∈ wall) (c : TreeCoords P n) :
    𝒯.position c i 0 = 0 :=
  𝒯.offset_apply_zero (by simp [leafCluster, hi]) _ c

/-- Two points differ by their relative difference times the scale of their least cluster. -/
theorem position_sub_position (i j : P) (c : TreeCoords P n) :
    𝒯.position c j - 𝒯.position c i =
      𝒯.ratio (joinCluster wall i j) ⊤ c • 𝒯.pairOffset i j c := by
  rw [𝒯.position_eq (leafCluster_le_joinCluster_left i j) c,
    𝒯.position_eq (leafCluster_le_joinCluster_right i j) c, pairOffset, smul_sub]
  abel

omit [Fintype P] in
theorem ratio_nonneg {c : TreeCoords P n} (hc : ∀ B ∈ 𝒯.nodes, 0 ≤ c.1 B) :
    0 ≤ 𝒯.ratio C C'' c :=
  Finset.prod_nonneg fun B hB => hc B (Finset.mem_filter.1 hB).1

omit [Fintype P] in
theorem ratio_pos {c : TreeCoords P n} (hc : ∀ B ∈ 𝒯.nodes, 0 < c.1 B) :
    0 < 𝒯.ratio C C'' c :=
  Finset.prod_pos fun B hB => hc B (Finset.mem_filter.1 hB).1

/-- With positive scales admissible coordinates give distinct points. -/
theorem position_injective {c : TreeCoords P n} (hc : 𝒯.IsAdmissible c)
    (ht : ∀ B ∈ 𝒯.nodes, 0 < c.1 B) : Function.Injective (𝒯.position c) := by
  intro i j h
  by_contra hne
  refine hc.2.2 i j hne ?_
  have := 𝒯.position_sub_position i j c
  rw [h, sub_self] at this
  exact (smul_eq_zero.1 this.symm).resolve_left (𝒯.ratio_pos ht).ne'

/-- With positive scales the points not bound to the hyperplane are above it. -/
theorem position_apply_zero_pos {c : TreeCoords P n} (hc : 𝒯.IsAdmissible c)
    (ht : ∀ B ∈ 𝒯.nodes, 0 < c.1 B) {i : P} (hi : i ∉ wall) : 0 < 𝒯.position c i 0 := by
  rw [𝒯.position_apply_zero]
  exact mul_pos (𝒯.ratio_pos ht) (hc.2.1 i hi)

theorem contDiff_ratio (C : PointCluster P) (C'' : WithTop (PointCluster P)) :
    ContDiff ℝ ∞ (𝒯.ratio (n := n) C C'') :=
  contDiff_prod fun B _ => (contDiff_apply ℝ ℝ B).comp contDiff_fst

theorem contDiff_offset (C : PointCluster P) (C'' : WithTop (PointCluster P)) :
    ContDiff ℝ ∞ (𝒯.offset (n := n) C C'') :=
  ContDiff.sum fun A _ => (contDiff_prod fun B _ => (contDiff_apply ℝ ℝ B).comp contDiff_fst).smul
    (contDiff_placedPosition A)

theorem contDiff_position (i : P) : ContDiff ℝ ∞ fun c : TreeCoords P n => 𝒯.position c i :=
  𝒯.contDiff_offset _ _

theorem contDiff_pairOffset (i j : P) : ContDiff ℝ ∞ (𝒯.pairOffset (n := n) i j) :=
  (𝒯.contDiff_offset _ _).sub (𝒯.contDiff_offset _ _)

theorem contDiff_heightOffset (i : P) : ContDiff ℝ ∞ (𝒯.heightOffset (n := n) i) :=
  (EuclideanSpace.proj (0 : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ).contDiff.comp (𝒯.contDiff_offset _ _)

/-- Near admissible coordinates those with no negative scale are admissible. -/
theorem exists_isOpen_isAdmissible {c : TreeCoords P n} (hc : 𝒯.IsAdmissible c) :
    ∃ U : Set (TreeCoords P n), IsOpen U ∧ c ∈ U ∧
      ∀ c' ∈ U, (∀ B ∈ 𝒯.nodes, 0 ≤ c'.1 B) → 𝒯.IsAdmissible c' := by
  refine ⟨(⋂ i ∈ {i | i ∉ wall}, {c' | 0 < 𝒯.heightOffset i c'}) ∩
    ⋂ p ∈ {p : P × P | p.1 ≠ p.2}, {c' | 𝒯.pairOffset p.1 p.2 c' ≠ 0}, ?_, ?_, ?_⟩
  · exact ((Set.toFinite _).isOpen_biInter fun i _ =>
        isOpen_lt continuous_const (𝒯.contDiff_heightOffset i).continuous).inter
      ((Set.toFinite _).isOpen_biInter fun p _ =>
        isOpen_ne_fun (𝒯.contDiff_pairOffset p.1 p.2).continuous continuous_const)
  · simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨hc.2.1, fun p hp => hc.2.2 p.1 p.2 hp⟩
  · intro c' hc' ht
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq] at hc'
    exact ⟨ht, hc'.1, fun i j hij => hc'.2 (i, j) hij⟩

end ModelTree

end QuantisationTheory.BVBFV

end
