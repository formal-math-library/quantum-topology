/-
The holes of a design with their discs: disjoint, null, with a nowhere dense image.
-/
import Canon.Lemmas.TopologicalFour.Skyscraper.DesignGaps
import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Holes of a design

Over a tree of tori in a compact space `X` and a choice of gaps in an interval, the hole of a cut
torus is the torus times its closed gap; with it goes a disc, a set in the slice at the upper end
of the gap inside the parent torus.  These closed sets are pairwise disjoint and null, they
accumulate only at the limit of the boxes torus × interval, and a quotient map which collapses
them maps them, with their limit points, to a nowhere dense closed set.

* `TopologicalFour.Skyscraper.IsTorusTree.pairwise_disjoint_holeDisc`
* `TopologicalFour.Skyscraper.IsTorusTree.finite_setOf_le_diam_holeDisc`
* `TopologicalFour.Skyscraper.IsTorusTree.isClosed_designBad`
* `TopologicalFour.Skyscraper.IsTorusTree.isNowhereDense_image_designBad`
-/

open Set Filter Topology

namespace TopologicalFour.Skyscraper

universe u

variable {X : Type*} {S : ℕ → Type u} {par : ∀ n, S n → DesignNode S n} {a b : ℝ}
  {l r : ∀ n, S n → ℝ} {tor A : ∀ n, S n → Set X}

/-- The torus of a node: the whole space for the root, the cut torus for the others. -/
def nodeTorus (tor : ∀ n, S n → Set X) : ∀ n, DesignNode S n → Set X
  | 0, _ => univ
  | n + 1, v => tor n v.1

/-- The tori cut at one stage lie in the tori of their nodes, those in one node are disjoint, and
each has a disc in the torus of its node. -/
structure IsTorusTree (par : ∀ n, S n → DesignNode S n) (tor A : ∀ n, S n → Set X) : Prop where
  /-- A cut torus lies in the torus of its node. -/
  subset : ∀ n k, tor n k ⊆ nodeTorus tor n (par n k)
  /-- The disc of a cut torus lies in the torus of its node. -/
  disc_subset : ∀ n k, A n k ⊆ nodeTorus tor n (par n k)
  /-- Tori cut in one node are disjoint. -/
  disjoint : ∀ n k k', k ≠ k' → par n k = par n k' → Disjoint (tor n k) (tor n k')

/-- The box of a node: its torus times its closed interval. -/
def nodeBox (par : ∀ n, S n → DesignNode S n) (a b : ℝ) (l r : ∀ n, S n → ℝ)
    (tor : ∀ n, S n → Set X) (n : ℕ) (v : DesignNode S n) : Set (X × ℝ) :=
  nodeTorus tor n v ×ˢ Icc (nodeInterval par a b l r n v).1 (nodeInterval par a b l r n v).2

/-- The hole of a cut torus together with its disc. -/
def holeDisc (l r : ∀ n, S n → ℝ) (tor A : ∀ n, S n → Set X) (p : Σ n, S n) : Set (X × ℝ) :=
  tor p.1 p.2 ×ˢ Icc (l p.1 p.2) (r p.1 p.2) ∪ A p.1 p.2 ×ˢ {r p.1 p.2}

/-- The holes with their discs, and the limit of the boxes. -/
def designBad (par : ∀ n, S n → DesignNode S n) (a b : ℝ) (l r : ∀ n, S n → ℝ)
    (tor A : ∀ n, S n → Set X) : Set (X × ℝ) :=
  (⋃ p, holeDisc l r tor A p) ∪ ⋂ n, ⋃ v, nodeBox par a b l r tor n v

theorem snd_mem_of_mem_holeDisc {p : Σ n, S n} {z : X × ℝ} (hlr : l p.1 p.2 ≤ r p.1 p.2)
    (hz : z ∈ holeDisc l r tor A p) : z.2 ∈ Icc (l p.1 p.2) (r p.1 p.2) := by
  rcases hz with ⟨-, h⟩ | ⟨-, h⟩
  · exact h
  · rw [mem_singleton_iff.1 h]; exact right_mem_Icc.2 hlr

namespace IsTorusTree

variable {ε : ℕ → ℝ} (ht : IsTorusTree par tor A) (hg : IsGapChoice par a b l r ε) (hab : a < b)

include ht hg hab

/-- The box of a node lies in the box of the node above it. -/
theorem nodeBox_succ_subset (n : ℕ) (k : S n) (s : Bool) :
    nodeBox par a b l r tor (n + 1) (k, s) ⊆ nodeBox par a b l r tor n (par n k) := by
  refine prod_mono (ht.subset n k) ?_
  obtain ⟨h₁, h₂⟩ := hg.lt_left_and_right_lt hab n k
  have h₃ := hg.lt n k
  cases s
  · rw [(nodeInterval_succ par a b l r n k).1]; exact Icc_subset_Icc le_rfl (h₃.le.trans h₂.le)
  · rw [(nodeInterval_succ par a b l r n k).2]; exact Icc_subset_Icc (h₁.le.trans h₃.le) le_rfl

/-- A hole with its disc lies in the box of its node. -/
theorem holeDisc_subset (p : Σ n, S n) :
    holeDisc l r tor A p ⊆ nodeBox par a b l r tor p.1 (par p.1 p.2) := fun z hz => by
  obtain ⟨h₁, h₂⟩ := hg.lt_left_and_right_lt hab p.1 p.2
  have h := snd_mem_of_mem_holeDisc (hg.lt p.1 p.2).le hz
  refine ⟨?_, h₁.le.trans h.1, h.2.trans h₂.le⟩
  rcases hz with ⟨hx, -⟩ | ⟨hx, -⟩
  · exact ht.subset _ _ hx
  · exact ht.disc_subset _ _ hx

/-- The boxes of a stage are pairwise disjoint. -/
theorem disjoint_nodeBox : ∀ n v v', v ≠ v' →
    Disjoint (nodeBox par a b l r tor n v) (nodeBox par a b l r tor n v')
  | 0, _, _, hne => absurd rfl hne
  | n + 1, (k, s), (k', s'), hne => by
    rcases ne_or_eq (par n k) (par n k') with hp | hp
    · exact (disjoint_nodeBox n _ _ hp).mono (ht.nodeBox_succ_subset hg hab n k s)
        (ht.nodeBox_succ_subset hg hab n k' s')
    rcases ne_or_eq k k' with hk | rfl
    · exact disjoint_left.2 fun z hz hz' => disjoint_left.1 (ht.disjoint n k k' hk hp) hz.1 hz'.1
    refine disjoint_left.2 fun z hz hz' => ?_
    have e := nodeInterval_succ par a b l r n k
    have := hg.lt n k
    cases s <;> cases s' <;>
      first
      | exact hne rfl
      | (have h := hz.2; have h' := hz'.2; simp only [e.1, e.2, mem_Icc] at h h'; linarith)

/-- A box of a stage lies in some box of each earlier stage. -/
theorem exists_nodeBox_subset {m n : ℕ} (hmn : m ≤ n) :
    ∀ v, ∃ w, nodeBox par a b l r tor n v ⊆ nodeBox par a b l r tor m w := by
  induction hmn with
  | refl => exact fun v => ⟨v, subset_rfl⟩
  | step _ ih =>
    rintro ⟨k, s⟩
    obtain ⟨w, hw⟩ := ih (par _ k)
    exact ⟨w, (ht.nodeBox_succ_subset hg hab _ k s).trans hw⟩

/-- A point of a hole with its disc which lies in a later box is at the height of an end of the
gap. -/
theorem eq_left_or_eq_right {m n : ℕ} (hmn : m < n) {j : S m} {z : X × ℝ} {v : DesignNode S n}
    (hz : z ∈ holeDisc l r tor A ⟨m, j⟩) (hv : z ∈ nodeBox par a b l r tor n v) :
    z.2 = l m j ∨ z.2 = r m j := by
  obtain ⟨⟨j', s⟩, hw⟩ := ht.exists_nodeBox_subset hg hab (Nat.succ_le_of_lt hmn) v
  have hzw : z ∈ nodeBox par a b l r tor (m + 1) (j', s) := hw hv
  rcases hz with ⟨hx, hs⟩ | ⟨-, hs⟩
  swap
  · exact Or.inr hs
  have hp : par m j' = par m j := by
    by_contra hp
    exact disjoint_left.1 (ht.disjoint_nodeBox hg hab m _ _ hp)
      (ht.nodeBox_succ_subset hg hab m j' s hzw)
      (ht.holeDisc_subset hg hab ⟨m, j⟩ (Or.inl ⟨hx, hs⟩))
  obtain rfl : j' = j := by
    by_contra hne
    exact disjoint_left.1 (ht.disjoint m j' j hne hp) hzw.1 hx
  have e := nodeInterval_succ par a b l r m j'
  have h := hzw.2
  cases s
  · rw [e.1] at h; exact Or.inl (le_antisymm h.2 hs.1)
  · rw [e.2] at h; exact Or.inr (le_antisymm hs.2 h.1)

/-- The holes with their discs are pairwise disjoint. -/
theorem pairwise_disjoint_holeDisc : Pairwise fun p q : Σ n, S n =>
    Disjoint (holeDisc l r tor A p) (holeDisc l r tor A q) := by
  have key : ∀ m n, m < n → ∀ j k,
      Disjoint (holeDisc l r tor A ⟨m, j⟩) (holeDisc l r tor A ⟨n, k⟩) := fun m n hmn j k => by
    refine disjoint_left.2 fun z hz hz' => ?_
    have hs := snd_mem_of_mem_holeDisc (hg.lt n k).le hz'
    rcases ht.eq_left_or_eq_right hg hab hmn hz (ht.holeDisc_subset hg hab ⟨n, k⟩ hz') with h | h
    · exact hg.left_notMem m n hmn j k (h ▸ hs)
    · exact hg.right_notMem m n hmn j k (h ▸ hs)
  rintro ⟨m, j⟩ ⟨n, k⟩ hne
  rcases lt_trichotomy m n with h | rfl | h
  · exact key m n h j k
  · refine disjoint_left.2 fun z hz hz' => disjoint_left.1 (hg.disjoint m j k fun h => hne (h ▸ rfl))
      (snd_mem_of_mem_holeDisc (hg.lt m j).le hz) (snd_mem_of_mem_holeDisc (hg.lt m k).le hz')
  · exact (key n m h k j).symm

/-- A point of a node's box outside the tori cut there, at a height which is no end of a gap up
to that stage, is in no hole or disc and is no limit of boxes. -/
theorem notMem_designBad {n : ℕ} {v : DesignNode S n} {x : X} {s : ℝ}
    (hx : x ∈ nodeTorus tor n v) (hfree : ∀ k, par n k = v → x ∉ tor n k)
    (hs : s ∈ Icc (nodeInterval par a b l r n v).1 (nodeInterval par a b l r n v).2)
    (hends : ∀ m ≤ n, ∀ j, s ≠ l m j ∧ s ≠ r m j) :
    (x, s) ∉ designBad par a b l r tor A := by
  have hbox : (x, s) ∈ nodeBox par a b l r tor n v := ⟨hx, hs⟩
  have hnot : ∀ w, (x, s) ∉ nodeBox par a b l r tor (n + 1) w := by
    rintro ⟨k, t⟩ hk
    refine hfree k ?_ hk.1
    by_contra hp
    exact disjoint_left.1 (ht.disjoint_nodeBox hg hab n _ _ hp)
      (ht.nodeBox_succ_subset hg hab n k t hk) hbox
  rintro (hz | hz)
  · obtain ⟨⟨m, j⟩, hz⟩ := mem_iUnion.1 hz
    rcases lt_trichotomy m n with h | rfl | h
    · rcases ht.eq_left_or_eq_right hg hab h hz hbox with e | e
      exacts [(hends m h.le j).1 e, (hends m h.le j).2 e]
    · have hp : par m j = v := by
        by_contra hp
        exact disjoint_left.1 (ht.disjoint_nodeBox hg hab m _ _ hp)
          (ht.holeDisc_subset hg hab ⟨m, j⟩ hz) hbox
      rcases hz with ⟨hz, -⟩ | ⟨-, hz⟩
      exacts [hfree j hp hz, (hends m le_rfl j).2 hz]
    · obtain ⟨w, hw⟩ := ht.exists_nodeBox_subset hg hab (Nat.succ_le_of_lt h) (par m j)
      exact hnot w (hw (ht.holeDisc_subset hg hab ⟨m, j⟩ hz))
  · obtain ⟨w, hw⟩ := mem_iUnion.1 (mem_iInter.1 hz (n + 1))
    exact hnot w hw

end IsTorusTree

namespace IsTorusTree

variable [PseudoMetricSpace X] [CompactSpace X] [∀ n, Finite (S n)] {ε : ℕ → ℝ}
  (ht : IsTorusTree par tor A) (hg : IsGapChoice par a b l r ε) (hab : a < b)
  (hsmall : ∀ δ > 0, ∀ᶠ n in atTop, ∀ v, Metric.diam (nodeTorus tor n v) < δ)

include ht hg hab hsmall

omit ht hab [∀ n, Finite (S n)] in
/-- The boxes of late stages are small. -/
theorem eventually_dist_lt_of_mem_nodeBox {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ v, ∀ y ∈ nodeBox par a b l r tor n v, ∀ z ∈ nodeBox par a b l r tor n v,
      dist y z < δ := by
  have h : Tendsto (fun n => (2 / 3 : ℝ) ^ n * (b - a)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 3)
      (by norm_num)).mul_const (b - a)
  filter_upwards [hsmall δ hδ, h.eventually_lt_const hδ] with n hn hn' v y hy z hz
  rw [Prod.dist_eq, max_lt_iff]
  refine ⟨(Metric.dist_le_diam_of_mem (Metric.isBounded_of_compactSpace) hy.1 hz.1).trans_lt
    (hn v), ?_⟩
  have := hg.nodeInterval_length_le n v
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hy.2.1, hy.2.2, hz.2.1, hz.2.2]

/-- The holes with their discs form a null family. -/
theorem finite_setOf_le_diam_holeDisc {δ : ℝ} (hδ : 0 < δ) :
    {p : Σ n, S n | δ ≤ Metric.diam (holeDisc l r tor A p)}.Finite := by
  obtain ⟨N, hN⟩ :=
    eventually_atTop.1 (eventually_dist_lt_of_mem_nodeBox hg hsmall (half_pos hδ))
  refine ((finite_Iio N).biUnion fun n _ => finite_range fun k => (⟨n, k⟩ : Σ n, S n)).subset
    fun ⟨n, k⟩ hp => ?_
  simp only [mem_iUnion, mem_range, mem_Iio, exists_prop]
  refine ⟨n, lt_of_not_ge fun hle => ?_, k, rfl⟩
  have : Metric.diam (holeDisc l r tor A ⟨n, k⟩) ≤ δ / 2 :=
    Metric.diam_le_of_forall_dist_le (half_pos hδ).le fun y hy z hz =>
      (hN n hle _ y (ht.holeDisc_subset hg hab ⟨n, k⟩ hy)
        z (ht.holeDisc_subset hg hab ⟨n, k⟩ hz)).le
  exact absurd hp (by simp only [mem_ofPred_eq, not_le]; linarith)

omit hsmall [CompactSpace X] in
/-- The holes with their discs and the limit of the boxes form a closed set. -/
theorem isClosed_designBad (hc : ∀ n k, IsClosed (tor n k)) (hA : ∀ n k, IsClosed (A n k)) :
    IsClosed (designBad par a b l r tor A) := by
  have hbox : ∀ n, IsClosed (⋃ v, nodeBox par a b l r tor n v) := fun n =>
    isClosed_iUnion_of_finite fun v => IsClosed.prod
      (match n, v with | 0, _ => isClosed_univ | n + 1, v => hc n v.1) isClosed_Icc
  have e : designBad par a b l r tor A =
      ⋂ N, (⋃ n ∈ Finset.range N, ⋃ k, holeDisc l r tor A ⟨n, k⟩) ∪
        ⋃ v, nodeBox par a b l r tor N v := by
    refine Subset.antisymm (fun z hz => mem_iInter.2 fun N => ?_) fun z hz => ?_
    · rcases hz with hz | hz
      · obtain ⟨⟨n, k⟩, hz⟩ := mem_iUnion.1 hz
        rcases lt_or_ge n N with h | h
        · exact Or.inl (mem_biUnion (Finset.mem_range.2 h) (mem_iUnion.2 ⟨k, hz⟩))
        · obtain ⟨w, hw⟩ := ht.exists_nodeBox_subset hg hab h (par n k)
          exact Or.inr (mem_iUnion.2 ⟨w, hw (ht.holeDisc_subset hg hab ⟨n, k⟩ hz)⟩)
      · exact Or.inr (mem_iInter.1 hz N)
    · by_cases hU : z ∈ ⋃ p, holeDisc l r tor A p
      · exact Or.inl hU
      refine Or.inr (mem_iInter.2 fun N => (mem_iInter.1 hz N).resolve_left fun h => hU ?_)
      obtain ⟨n, -, h⟩ := mem_iUnion₂.1 h
      obtain ⟨k, h⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨⟨n, k⟩, h⟩
  rw [e]
  refine isClosed_iInter fun N => IsClosed.union ?_ (hbox N)
  exact (Finset.range N).finite_toSet.isClosed_biUnion fun n _ => isClosed_iUnion_of_finite
    fun k => ((hc n k).prod isClosed_Icc).union ((hA n k).prod isClosed_singleton)

/-- **The image of the holes is nowhere dense.**  If a continuous surjection of `X × [a, b]`
collapses each hole with its disc and identifies nothing else, and every node has a point outside
the tori cut in it, the holes, discs and limit points go to a closed nowhere dense set. -/
theorem isNowhereDense_image_designBad {Q : Type*} [TopologicalSpace Q] [T2Space Q]
    (hc : ∀ n k, IsClosed (tor n k)) (hA : ∀ n k, IsClosed (A n k))
    (hfree : ∀ n v, ∃ x ∈ nodeTorus tor n v, ∀ k, par n k = v → x ∉ tor n k)
    {π : X × ℝ → Q} (hπ : ContinuousOn π (univ ×ˢ Icc a b))
    (hsurj : SurjOn π (univ ×ˢ Icc a b) univ)
    (hconst : ∀ p, ∀ y ∈ holeDisc l r tor A p, ∀ z ∈ holeDisc l r tor A p, π y = π z)
    (hfib : ∀ y ∈ univ ×ˢ Icc a b, ∀ z ∈ univ ×ˢ Icc a b, π y = π z →
      y = z ∨ ∃ p, y ∈ holeDisc l r tor A p ∧ z ∈ holeDisc l r tor A p) :
    IsClosed (π '' designBad par a b l r tor A) ∧
      IsNowhereDense (π '' designBad par a b l r tor A) := by
  set B := designBad par a b l r tor A with hB
  set K : Set (X × ℝ) := univ ×ˢ Icc a b with hK
  have hBK : B ⊆ K := by
    rintro z (hz | hz)
    · obtain ⟨p, hz⟩ := mem_iUnion.1 hz
      obtain ⟨w, hw⟩ := ht.exists_nodeBox_subset hg hab (Nat.zero_le p.1) (par p.1 p.2)
      exact ⟨trivial, (hw (ht.holeDisc_subset hg hab p hz)).2⟩
    · obtain ⟨w, hw⟩ := mem_iUnion.1 (mem_iInter.1 hz 0)
      exact ⟨trivial, hw.2⟩
  have hcl : IsClosed (π '' B) := ((isCompact_univ.prod isCompact_Icc).of_isClosed_subset
    (ht.isClosed_designBad hg hab hc hA) hBK).image_of_continuousOn (hπ.mono hBK) |>.isClosed
  refine ⟨hcl, (IsClosed.isNowhereDense_iff hcl).2 (eq_empty_iff_forall_notMem.2 fun y hy => ?_)⟩
  obtain ⟨U, hUB, hUo, hyU⟩ := mem_interior.1 hy
  obtain ⟨z, hzK, rfl⟩ := hsurj (mem_univ y)
  obtain ⟨W, hWo, hW⟩ := continuousOn_iff'.1 hπ U hUo
  have hmemW : ∀ q ∈ K, q ∈ W ↔ π q ∈ U := fun q hq =>
    ⟨fun h => (show q ∈ π ⁻¹' U ∩ K from hW ▸ ⟨h, hq⟩).1,
      fun h => (show q ∈ W ∩ K from hW ▸ ⟨h, hq⟩).1⟩
  -- no point outside `B` is in `W`
  have hout : ∀ q ∈ K, q ∈ W → q ∈ B := fun q hq hqW => by
    obtain ⟨q', hq', he⟩ := hUB ((hmemW q hq).1 hqW)
    rcases hfib q' (hBK hq') q hq he with rfl | ⟨p, -, hp⟩
    exacts [hq', Or.inl (mem_iUnion.2 ⟨p, hp⟩)]
  -- so it suffices that `W` meets the free part of some box
  have hend : ∀ n, {s : ℝ | ∃ m ≤ n, ∃ j, s = l m j ∨ s = r m j}.Finite := fun n =>
    ((finite_Iic n).biUnion fun m _ => (finite_range (l m)).union (finite_range (r m))).subset
      fun s ⟨m, hm, j, hj⟩ => mem_biUnion (show m ∈ Iic n from hm)
        (hj.imp (fun h => ⟨j, h.symm⟩) fun h => ⟨j, h.symm⟩)
  have hK' : ∀ n v, nodeBox par a b l r tor n v ⊆ K := fun n v q hq => by
    obtain ⟨h₁, -, h₃⟩ := hg.nodeInterval_mem hab n v
    exact ⟨trivial, h₁.trans hq.2.1, hq.2.2.trans h₃⟩
  obtain ⟨q, hqK, hqW, hqB⟩ : ∃ q ∈ K, q ∈ W ∧ q ∉ B := by
    have hzW : z ∈ W := (hmemW z hzK).2 hyU
    rcases hout z hzK hzW with hz | hz
    · -- next to the lower face of a hole
      obtain ⟨⟨n, k⟩, hz⟩ := mem_iUnion.1 hz
      obtain ⟨x, hx, hxf⟩ := hfree (n + 1) (k, false)
      obtain ⟨h₁, -⟩ := hg.lt_left_and_right_lt hab n k
      have hmem : (x, l n k) ∈ holeDisc l r tor A ⟨n, k⟩ :=
        Or.inl ⟨hx, left_mem_Icc.2 (hg.lt n k).le⟩
      have hxW : (x, l n k) ∈ W :=
        (hmemW _ (hBK (Or.inl (mem_iUnion.2 ⟨⟨n, k⟩, hmem⟩)))).2
          (hconst ⟨n, k⟩ _ hmem z hz ▸ hyU)
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hWo _ hxW
      obtain ⟨s, hs, hsf⟩ := ((Ioo_infinite (show max (nodeInterval par a b l r n (par n k)).1
        (l n k - δ) < l n k from max_lt h₁ (by linarith))).sdiff (hend (n + 1))).nonempty
      have hbox : (x, s) ∈ nodeBox par a b l r tor (n + 1) (k, false) := by
        refine ⟨hx, ?_⟩
        rw [(nodeInterval_succ par a b l r n k).1]
        exact ⟨(le_max_left _ _).trans hs.1.le, hs.2.le⟩
      refine ⟨(x, s), hK' _ _ hbox, hball ?_, ht.notMem_designBad hg hab hx hxf hbox.2 ?_⟩
      · rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_lt_iff, Real.dist_eq, abs_lt]
        exact ⟨hδ, by linarith [(le_max_right _ _).trans_lt hs.1], by linarith [hs.2]⟩
      · exact fun m hm j => ⟨fun h => hsf ⟨m, hm, j, Or.inl h⟩, fun h => hsf ⟨m, hm, j, Or.inr h⟩⟩
    · -- inside a small box around a limit point
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hWo z hzW
      obtain ⟨n, hn⟩ := (eventually_dist_lt_of_mem_nodeBox hg hsmall hδ).exists
      obtain ⟨v, hv⟩ := mem_iUnion.1 (mem_iInter.1 hz n)
      obtain ⟨x, hx, hxf⟩ := hfree n v
      obtain ⟨s, hs, hsf⟩ :=
        ((Ioo_infinite (hg.nodeInterval_mem hab n v).2.1).sdiff (hend n)).nonempty
      have hbox : (x, s) ∈ nodeBox par a b l r tor n v := ⟨hx, Ioo_subset_Icc_self hs⟩
      exact ⟨(x, s), hK' _ _ hbox, hball (hn v _ hbox z hv),
        ht.notMem_designBad hg hab hx hxf hbox.2
          fun m hm j => ⟨fun h => hsf ⟨m, hm, j, Or.inl h⟩, fun h => hsf ⟨m, hm, j, Or.inr h⟩⟩⟩
  exact hqB (hout q hqK hqW)

end IsTorusTree

end TopologicalFour.Skyscraper
