import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CutFunction

/-!
# The rounded cut is the manifold cut along the surface

The manifold is pushed into itself up the collar, and over the rim the slab is widened at the same
time to the width of the rounded cut. This injection takes what is left off the open unit slab
onto the superlevel set of the cut function at one half. The injection is homotopic to the
identity, as it fixes what is above the depth of the collar.

## Main results

* `Canon.CutFrame.exists_homeomorph_core`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

/-- A map given on an open piece agrees with another off a closed part of it, so together they are
continuous. -/
theorem continuous_extend_of_isOpenEmbedding {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {j : X → Y} (hj : IsOpenEmbedding j) {g : X → Z}
    (hg : Continuous g) {q : Y → Z} (hq : Continuous q) {K : Set Y} (hK : IsClosed K)
    (hKj : K ⊆ range j) (hgq : ∀ x, j x ∉ K → g x = q (j x)) :
    Continuous (Function.extend j g q) := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y ∈ range j
  · obtain ⟨x, rfl⟩ := hy
    rw [← hj.continuousAt_iff, show extend j g q ∘ j = g from
      funext fun x => hj.injective.extend_apply _ _ _]
    exact hg.continuousAt
  · refine hq.continuousAt.congr (eventuallyEq_of_mem (hK.isOpen_compl.mem_nhds fun h => hy (hKj h))
      fun z hz => ?_)
    by_cases hzr : ∃ x, j x = z
    · obtain ⟨x, rfl⟩ := hzr
      rw [hj.injective.extend_apply, hgq x hz]
    · rw [extend_apply' _ _ _ hzr]

/-- A tent on each side of zero, the identity up to one and zero from two on. -/
def oddTent (q : ℝ) : ℝ :=
  max (min q (2 - q)) 0 + min (max q (-2 - q)) 0

/-- The widening of the unit slab to half width `w` that fixes what lies outside width two. -/
def widen (w q : ℝ) : ℝ :=
  q + (w - 1) * oddTent q

theorem oddTent_eq_zero {q : ℝ} (h : 2 ≤ |q|) : oddTent q = 0 := by
  rcases le_abs.1 h with h | h
  · rw [oddTent, min_eq_right (by linarith : 2 - q ≤ q), max_eq_right (by linarith : 2 - q ≤ 0),
      min_eq_right (le_max_of_le_left (by linarith)), add_zero]
  · rw [oddTent, max_eq_right ((min_le_left _ _).trans (by linarith)),
      max_eq_right (by linarith : q ≤ -2 - q), min_eq_right (by linarith), add_zero]

theorem widen_eq_self {w q : ℝ} (h : 2 ≤ |q|) : widen w q = q := by
  rw [widen, oddTent_eq_zero h, mul_zero, add_zero]

theorem widen_neg_one {w : ℝ} : widen w (-1) = -w := by
  rw [widen, show oddTent (-1) = -1 by norm_num [oddTent]]
  ring

theorem widen_pos_one {w : ℝ} : widen w 1 = w := by
  norm_num [widen, oddTent]

theorem abs_oddTent_sub_le (a b : ℝ) : |oddTent b - oddTent a| ≤ |b - a| := by
  have hpos : ∀ q : ℝ, 0 ≤ q → oddTent q = max (min q (2 - q)) 0 := fun q hq => by
    rw [oddTent, min_eq_right (le_max_of_le_left hq), add_zero]
  have hneg : ∀ q : ℝ, q ≤ 0 → oddTent q = min (max q (-2 - q)) 0 := fun q hq => by
    rw [oddTent, max_eq_right ((min_le_left _ _).trans hq), zero_add]
  have := le_abs_self (b - a)
  have := neg_abs_le (b - a)
  simp only [abs_le]
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb <;>
    (try rw [hpos a ha]) <;> (try rw [hneg a ha]) <;> (try rw [hpos b hb]) <;>
    (try rw [hneg b hb]) <;> simp only [max_def, min_def] <;>
    split_ifs <;> constructor <;> linarith

theorem widen_strictMono {w : ℝ} (hw : w ∈ Icc (1 : ℝ) (3 / 2)) : StrictMono (widen w) := by
  intro a b hab
  have h := abs_le.1 (abs_oddTent_sub_le a b)
  rw [abs_of_pos (sub_pos.2 hab)] at h
  simp only [widen]
  nlinarith [hw.1, hw.2, h.1]

theorem continuous_widen : Continuous fun p : ℝ × ℝ => widen p.1 p.2 := by
  unfold widen oddTent
  fun_prop

theorem widen_mem_Ioo {w q : ℝ} (hw : w ∈ Icc (1 : ℝ) (3 / 2)) :
    widen w q ∈ Ioo (-3 : ℝ) 3 ↔ q ∈ Ioo (-3 : ℝ) 3 := by
  have h := widen_strictMono hw
  have h3 : widen w 3 = 3 := widen_eq_self (by norm_num)
  have h3' : widen w (-3) = -3 := widen_eq_self (by norm_num)
  rw [mem_Ioo, mem_Ioo, ← h.lt_iff_lt (a := -3) (b := q), ← h.lt_iff_lt (a := q) (b := 3), h3',
    h3]

theorem le_abs_widen_iff {w q : ℝ} (hw : w ∈ Icc (1 : ℝ) (3 / 2)) :
    w ≤ |widen w q| ↔ 1 ≤ |q| := by
  rw [le_abs', le_abs']
  have h := widen_strictMono hw
  constructor <;> rintro (h' | h')
  · exact .inl (h.le_iff_le.1 (h'.trans_eq widen_neg_one.symm))
  · exact .inr (h.le_iff_le.1 (widen_pos_one.le.trans h'))
  · exact .inl ((h.monotone h').trans_eq widen_neg_one)
  · exact .inr (widen_pos_one.ge.trans (h.monotone h'))

theorem exists_widen_eq {w q : ℝ} (hw : w ∈ Icc (1 : ℝ) (3 / 2)) (hq : q ∈ Ioo (-3 : ℝ) 3) :
    ∃ z ∈ Ioo (-3 : ℝ) 3, widen w z = q := by
  have hc : Continuous (widen w) := continuous_widen.comp (by fun_prop : Continuous fun z => (w, z))
  obtain ⟨z, -, hz⟩ := intermediate_value_Icc (show (-3 : ℝ) ≤ 3 by norm_num) hc.continuousOn
    (show q ∈ Icc (widen w (-3)) (widen w 3) by
      rw [widen_eq_self (by norm_num), widen_eq_self (by norm_num)]
      exact Ioo_subset_Icc_self hq)
  exact ⟨z, (widen_mem_Ioo hw).1 (hz ▸ hq), hz⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

namespace CutFrame

variable {S : Set M} (D : CutFrame S)

/-- The height of the pushed point. -/
def pushHeight (t : ℝ) : ℝ :=
  max t (3 * D.depth / 4 + t / 4)

/-- The width to which the slab is widened at a height. -/
def pushWidth (t : ℝ) : ℝ :=
  cutWidth D.depth (D.pushHeight t)

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem pushHeight_mem {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : D.pushHeight t ∈ Ico (0 : ℝ) 1 :=
  ⟨le_max_of_le_left ht.1, max_lt ht.2 (by linarith [D.depth_lt, ht.2])⟩

/-- The widening of the slab by `cutWidth`, on the whole manifold. -/
def widenSlab (t : ℝ) : M → M :=
  Function.extend D.slab (fun p => D.slab (p.1, ⟨widen (D.pushWidth t) p.2,
    (widen_mem_Ioo (cutWidth_mem _ _)).2 p.2.2⟩)) id

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem widenSlab_slab (t : ℝ) (p : S × Ioo (-3 : ℝ) 3) :
    D.widenSlab t (D.slab p) = D.slab (p.1, ⟨widen (D.pushWidth t) p.2,
      (widen_mem_Ioo (cutWidth_mem _ _)).2 p.2.2⟩) :=
  D.isOpenEmbedding.injective.extend_apply _ _ _

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem widenSlab_of_notMem (t : ℝ) {x : M} (hx : x ∉ range D.slab) : D.widenSlab t x = x :=
  extend_apply' _ _ _ hx

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem widenSlab_mem_range_iff (t : ℝ) (x : M) :
    D.widenSlab t x ∈ range D.slab ↔ x ∈ range D.slab := by
  by_cases hx : x ∈ range D.slab
  · obtain ⟨p, rfl⟩ := hx
    rw [widenSlab_slab]
    exact iff_of_true (mem_range_self _) (mem_range_self _)
  · rw [D.widenSlab_of_notMem t hx]

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem widenSlab_mem_boundary_iff (t : ℝ) (x : M) :
    D.widenSlab t x ∈ manifoldBoundary 3 M ↔ x ∈ manifoldBoundary 3 M := by
  by_cases hx : x ∈ range D.slab
  · obtain ⟨p, rfl⟩ := hx
    rw [widenSlab_slab, D.slab_mem_boundary, D.slab_mem_boundary]
  · rw [D.widenSlab_of_notMem t hx]

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem bijective_widenSlab (t : ℝ) : Bijective (D.widenSlab t) := by
  refine ⟨fun x y h => ?_, fun y => ?_⟩
  · by_cases hx : x ∈ range D.slab
    · obtain ⟨q, rfl⟩ := hx
      obtain ⟨r, rfl⟩ := (D.widenSlab_mem_range_iff t y).1
        (h ▸ (D.widenSlab_mem_range_iff t _).2 (mem_range_self q))
      rw [widenSlab_slab, widenSlab_slab] at h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (D.isOpenEmbedding.injective h)
      rw [show q = r from Prod.ext h1 (Subtype.ext ((widen_strictMono (w := D.pushWidth t)
        (cutWidth_mem _ _)).injective (congrArg Subtype.val h2)))]
    · have hy : y ∉ range D.slab := fun hy =>
        hx ((D.widenSlab_mem_range_iff t x).1 (h.symm ▸ (D.widenSlab_mem_range_iff t y).2 hy))
      rwa [D.widenSlab_of_notMem t hx, D.widenSlab_of_notMem t hy] at h
  · by_cases hy : y ∈ range D.slab
    · obtain ⟨q, rfl⟩ := hy
      obtain ⟨z, hz, hzq⟩ := exists_widen_eq (cutWidth_mem D.depth (D.pushHeight t)) q.2.2
      refine ⟨D.slab (q.1, ⟨z, hz⟩), ?_⟩
      rw [widenSlab_slab]
      exact congrArg D.slab (Prod.ext rfl (Subtype.ext hzq))
    · exact ⟨y, D.widenSlab_of_notMem t hy⟩

variable [T2Space M] [CompactSpace M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem continuous_widenSlab (hS : IsClosed S) :
    Continuous fun p : ℝ × M => D.widenSlab p.1 p.2 := by
  let g : ℝ × (S × Ioo (-3 : ℝ) 3) → M := fun p => D.slab (p.2.1, ⟨widen (D.pushWidth p.1) p.2.2,
    (widen_mem_Ioo (cutWidth_mem _ _)).2 p.2.2.2⟩)
  have hw : Continuous D.pushWidth :=
    (continuous_cutWidth D.depth).comp (by unfold pushHeight; fun_prop)
  have hg : Continuous g := D.isOpenEmbedding.continuous.comp
    (Continuous.prodMk (by fun_prop) (Continuous.subtype_mk
      (continuous_widen.comp (Continuous.prodMk (hw.comp continuous_fst) (by fun_prop))) _))
  have h := continuous_extend_of_isOpenEmbedding (IsOpenEmbedding.id.prodMap D.isOpenEmbedding) hg
    (continuous_snd (X := ℝ) (Y := M))
    ((D.isCompact_slab_le hS (show (2 : ℝ) < 3 by norm_num)).isClosed.preimage continuous_snd)
    (fun p hp => by
      obtain ⟨q, -, hq⟩ := hp
      exact ⟨(p.1, q), Prod.ext rfl hq⟩)
    fun p hp => congrArg D.slab (Prod.ext rfl (Subtype.ext (widen_eq_self
      (le_of_not_ge fun hle => hp ⟨p.2, hle, rfl⟩))))
  refine h.congr fun p => ?_
  by_cases hp : p.2 ∈ range D.slab
  · obtain ⟨q, hq⟩ := hp
    obtain ⟨t, x⟩ := p
    obtain rfl : D.slab q = x := hq
    rw [widenSlab_slab]
    exact (IsOpenEmbedding.id.prodMap D.isOpenEmbedding).injective.extend_apply g _ (t, q)
  · rw [D.widenSlab_of_notMem _ hp]
    exact extend_apply' _ _ _ fun ⟨q, hq⟩ => hp ⟨q.2, congrArg Prod.snd hq⟩

/-- The push of a point of the collar. -/
def collarPush (p : manifoldBoundary 3 M × Ico (0 : ℝ) 1) : manifoldBoundary 3 M × Ico (0 : ℝ) 1 :=
  (⟨D.widenSlab p.2 p.1, (D.widenSlab_mem_boundary_iff _ _).2 p.1.2⟩,
    ⟨D.pushHeight p.2, D.pushHeight_mem p.2.2⟩)

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- From the depth on the push is the identity. -/
theorem collarPush_eq_self {p : manifoldBoundary 3 M × Ico (0 : ℝ) 1}
    (hp : D.depth ≤ (p.2 : ℝ)) : D.collarPush p = p := by
  have ht : D.pushHeight p.2 = p.2 := max_eq_left (by linarith)
  have hw : D.pushWidth p.2 = 1 := by rw [pushWidth, ht, cutWidth_eq_one D.depth_pos hp]
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ht)
  show D.widenSlab p.2 p.1 = p.1
  by_cases hq : (p.1 : M) ∈ range D.slab
  · obtain ⟨q, hq⟩ := hq
    rw [← hq, widenSlab_slab]
    exact congrArg D.slab (Prod.ext rfl (Subtype.ext (by
      show widen (D.pushWidth p.2) q.2 = q.2
      rw [hw, widen, sub_self, zero_mul, add_zero])))
  · exact D.widenSlab_of_notMem _ hq

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- The push of the collar is injective. -/
theorem injective_collarPush : Injective D.collarPush := fun p q h => by
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  have hmono : StrictMono D.pushHeight := fun a b hab => by
    rw [pushHeight, pushHeight]
    exact max_lt_max hab (by linarith)
  have h2' : p.2 = q.2 := Subtype.ext (hmono.injective (congrArg Subtype.val h2))
  refine Prod.ext (Subtype.ext ((D.bijective_widenSlab p.2).1 ?_)) h2'
  have h1' : D.widenSlab p.2 p.1 = D.widenSlab q.2 q.1 := congrArg Subtype.val h1
  rwa [← h2'] at h1'

/-- The push of the manifold into itself. -/
def cutPush : M → M :=
  Function.extend D.collar (D.collar ∘ D.collarPush) id

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] in
theorem cutPush_collar (p : manifoldBoundary 3 M × Ico (0 : ℝ) 1) :
    D.cutPush (D.collar p) = D.collar (D.collarPush p) :=
  D.isCollar.isOpenEmbedding.injective.extend_apply _ _ _

theorem continuous_cutPush (hS : IsClosed S) : Continuous D.cutPush :=
  continuous_extend_of_isOpenEmbedding D.isCollar.isOpenEmbedding
    (D.isCollar.isOpenEmbedding.continuous.comp (Continuous.prodMk
      (Continuous.subtype_mk ((D.continuous_widenSlab hS).comp
        (by fun_prop : Continuous fun p : manifoldBoundary 3 M × Ico (0 : ℝ) 1 =>
          ((p.2 : ℝ), (p.1 : M)))) _)
      (Continuous.subtype_mk (by unfold pushHeight; fun_prop) _)))
    continuous_id (D.isCompact_collar_le D.depth_lt).isClosed (image_subset_range _ _)
    fun p hp => congrArg D.collar
      (D.collarPush_eq_self (le_of_not_ge fun hle => hp ⟨p, hle, rfl⟩))

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] in
theorem injective_cutPush : Injective D.cutPush := fun x y h => by
  by_cases hx : x ∈ range D.collar <;> by_cases hy : y ∈ range D.collar
  · obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    rw [cutPush_collar, cutPush_collar] at h
    rw [D.injective_collarPush (D.isCollar.isOpenEmbedding.injective h)]
  · obtain ⟨p, rfl⟩ := hx
    rw [cutPush_collar, cutPush, extend_apply' _ _ _ hy, id] at h
    exact absurd ⟨_, h⟩ hy
  · obtain ⟨q, rfl⟩ := hy
    rw [cutPush_collar, cutPush, extend_apply' _ _ _ hx, id] at h
    exact absurd ⟨_, h.symm⟩ hx
  · rwa [cutPush, extend_apply' _ _ _ hx, extend_apply' _ _ _ hy] at h

/-- The manifold off the open unit slab. -/
def cutCore : Set M :=
  (D.slab '' {p | |(p.2 : ℝ)| < 1})ᶜ

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- Off the depth of the collar the cut side and the core agree. -/
theorem half_le_slabFactor_iff (x : M) : 1 / 2 ≤ D.slabFactor x ↔ x ∈ D.cutCore := by
  by_cases hx : x ∈ range D.slab
  · obtain ⟨p, rfl⟩ := hx
    have h := half_le_mul_iff (q := (p.2 : ℝ)) D.depth_pos
      (show 3 * D.depth / 4 ≤ D.depth by linarith [D.depth_pos])
    rw [collarProfile_eq_one D.depth_pos le_rfl, one_mul, cutWidth_eq_one D.depth_pos le_rfl] at h
    rw [slabFactor_slab, h, cutCore, mem_compl_iff, D.isOpenEmbedding.injective.mem_set_image]
    exact not_lt.symm
  · rw [slabFactor, if_neg hx]
    exact iff_of_true (by norm_num) fun h => hx (image_subset_range _ _ h)

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- Up to the depth the slab factor is constant along the collar. -/
theorem slabFactor_collar {p : manifoldBoundary 3 M × Ico (0 : ℝ) 1} (hp : (p.2 : ℝ) ≤ D.depth) :
    D.slabFactor (D.collar p) = D.slabFactor p.1 := by
  rw [slabFactor, slabFactor]
  by_cases h : (p.1 : M) ∈ range D.slab
  · rw [if_pos h, if_pos ((D.collar_mem_slab p hp).2 h),
      show D.level (D.collar p) = D.level p.1 from by
        rw [← (D.level_proj p hp h).self_of_nhds, D.isCollar.proj_apply]]
  · rw [if_neg h, if_neg fun h' => h ((D.collar_mem_slab p hp).1 h')]

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- Up to the depth a collar point and its foot are together in the core. -/
theorem collar_mem_cutCore_iff {p : manifoldBoundary 3 M × Ico (0 : ℝ) 1}
    (hp : (p.2 : ℝ) ≤ D.depth) : D.collar p ∈ D.cutCore ↔ (p.1 : M) ∈ D.cutCore := by
  rw [← half_le_slabFactor_iff, ← half_le_slabFactor_iff, D.slabFactor_collar hp]

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- The pushed point lies in the cut side exactly when the point lies in the core. -/
theorem half_le_cutFunction_cutPush_iff (x : M) :
    1 / 2 ≤ D.cutFunction (D.cutPush x) ↔ x ∈ D.cutCore := by
  by_cases hx : x ∈ range D.collar
  swap
  · rw [cutPush, extend_apply' _ _ _ hx, id, cutFunction, collarFactor, if_neg hx, one_mul,
      half_le_slabFactor_iff]
  obtain ⟨p, rfl⟩ := hx
  rw [cutPush_collar]
  rcases le_total D.depth (p.2 : ℝ) with hp | hp
  · rw [D.collarPush_eq_self hp, cutFunction, collarFactor_collar,
      collarProfile_eq_one D.depth_pos hp, one_mul, half_le_slabFactor_iff]
  rw [D.collar_mem_cutCore_iff hp]
  have ht : D.pushHeight p.2 = 3 * D.depth / 4 + p.2 / 4 := max_eq_right (by linarith)
  have ht' : ((D.collarPush p).2 : ℝ) ≤ D.depth := by
    show D.pushHeight p.2 ≤ D.depth
    rw [ht]
    linarith
  have hu : 3 * D.depth / 4 ≤ D.pushHeight p.2 := by
    rw [ht]
    linarith [p.2.2.1]
  rw [cutFunction, collarFactor_collar]
  show 1 / 2 ≤ collarProfile D.depth (D.pushHeight p.2) * _ ↔ _
  by_cases h : (p.1 : M) ∈ range D.slab
  · have h' : ((D.collarPush p).1 : M) ∈ range D.slab := (D.widenSlab_mem_range_iff _ _).2 h
    obtain ⟨q, hq⟩ := h
    rw [slabFactor, if_pos ((D.collar_mem_slab _ ht').2 h'),
      ← (D.level_proj _ ht' h').self_of_nhds, D.isCollar.proj_apply,
      show ((D.collarPush p).1 : M) = D.widenSlab p.2 p.1 from rfl, ← hq, widenSlab_slab,
      D.level_slab, half_le_mul_iff D.depth_pos hu, cutCore, mem_compl_iff,
      D.isOpenEmbedding.injective.mem_set_image]
    exact (le_abs_widen_iff (cutWidth_mem _ _)).trans not_lt.symm
  · have h' : ((D.collarPush p).1 : M) ∉ range D.slab := fun hm =>
      h ((D.widenSlab_mem_range_iff _ _).1 hm)
    rw [slabFactor, if_neg fun hm => h' ((D.collar_mem_slab _ ht').1 hm), mul_one,
      half_le_collarProfile_iff D.depth_pos]
    exact iff_of_true hu fun hm => h (image_subset_range _ _ hm)

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- The cut side lies in the image of the push. -/
theorem setOf_half_le_subset_range_cutPush :
    {x | 1 / 2 ≤ D.cutFunction x} ⊆ range D.cutPush := fun y hy => by
  by_cases hc : y ∈ range D.collar
  swap
  · exact ⟨y, by rw [cutPush, extend_apply' _ _ _ hc, id]⟩
  obtain ⟨q, rfl⟩ := hc
  suffices h : ∃ p, D.collarPush p = q by
    obtain ⟨p, hp⟩ := h
    exact ⟨D.collar p, by rw [cutPush_collar, hp]⟩
  rcases le_total D.depth (q.2 : ℝ) with hq | hq
  · exact ⟨q, D.collarPush_eq_self hq⟩
  have hη : 1 / 2 ≤ collarProfile D.depth q.2 := le_trans hy (by
    rw [cutFunction, collarFactor_collar]
    exact mul_le_of_le_one_right (Real.smoothTransition.nonneg _) (D.slabFactor_mem _).2)
  have hu := (half_le_collarProfile_iff D.depth_pos).1 hη
  set t : ℝ := 4 * ((q.2 : ℝ) - 3 * D.depth / 4) with ht
  have ht0 : t ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith [D.depth_lt]⟩
  have htq : D.pushHeight t = q.2 := by
    rw [pushHeight, max_eq_right (by linarith)]
    linarith
  obtain ⟨x, hx⟩ := (D.bijective_widenSlab t).2 q.1
  refine ⟨(⟨x, (D.widenSlab_mem_boundary_iff t x).1 (hx ▸ q.1.2)⟩, ⟨t, ht0⟩), ?_⟩
  exact Prod.ext (Subtype.ext hx) (Subtype.ext htq)

/-- The push is homotopic to the identity: both agree after raising the collar to its depth. -/
theorem homotopic_id_cutPush (hS : IsClosed S) :
    ContinuousMap.Homotopic (ContinuousMap.id M) ⟨D.cutPush, D.continuous_cutPush hS⟩ := by
  let j : unitInterval × (manifoldBoundary 3 M × Ico (0 : ℝ) 1) → unitInterval × M :=
    Prod.map id D.collar
  let g : unitInterval × (manifoldBoundary 3 M × Ico (0 : ℝ) 1) → M := fun z =>
    D.collar (z.2.1, ⟨max (z.2.2 : ℝ) (z.1 * D.depth), le_max_of_le_left z.2.2.2.1,
      max_lt z.2.2.2.2 (lt_of_le_of_lt
        (mul_le_of_le_one_left D.depth_pos.le z.1.2.2) D.depth_lt)⟩)
  let R : C(unitInterval × M, M) := ⟨extend j g Prod.snd,
    continuous_extend_of_isOpenEmbedding (IsOpenEmbedding.id.prodMap D.isCollar.isOpenEmbedding)
      (D.isCollar.isOpenEmbedding.continuous.comp (by fun_prop))
      continuous_snd ((D.isCompact_collar_le D.depth_lt).isClosed.preimage continuous_snd)
      (fun p ⟨q, _, hq⟩ => ⟨(p.1, q), Prod.ext rfl hq⟩)
      fun z hz => congrArg D.collar (Prod.ext rfl (Subtype.ext (max_eq_left
        ((mul_le_of_le_one_left D.depth_pos.le z.1.2.2).trans
          (le_of_not_ge fun hle => hz ⟨z.2, hle, rfl⟩)))))⟩
  have hin : ∀ s q, R (s, D.collar q) = g (s, q) := fun s q =>
    (IsOpenEmbedding.id.prodMap D.isCollar.isOpenEmbedding).injective.extend_apply g _ (s, q)
  have hout : ∀ s x, x ∉ range D.collar → R (s, x) = x := fun s x hx =>
    extend_apply' g _ _ fun ⟨q, hq⟩ => hx ⟨q.2, congrArg Prod.snd hq⟩
  let r : C(M, M) := ⟨fun x => R (1, x), by fun_prop⟩
  let H : (ContinuousMap.id M).Homotopy r :=
    { toContinuousMap := R
      map_zero_left := fun x => by
        by_cases hx : x ∈ range D.collar
        · obtain ⟨q, rfl⟩ := hx
          show R (0, D.collar q) = D.collar q
          rw [hin]
          exact congrArg D.collar (Prod.ext rfl (Subtype.ext (by simp [q.2.2.1])))
        · exact hout 0 x hx
      map_one_left := fun x => rfl }
  have hfix : (⟨D.cutPush, D.continuous_cutPush hS⟩ : C(M, M)).comp r = r := by
    ext x
    by_cases hx : x ∈ range D.collar
    · obtain ⟨q, rfl⟩ := hx
      show D.cutPush (R (1, D.collar q)) = R (1, D.collar q)
      rw [hin, cutPush_collar]
      exact congrArg D.collar (D.collarPush_eq_self (le_max_of_le_right (by simp)))
    · show D.cutPush (R (1, x)) = R (1, x)
      rw [hout 1 x hx, cutPush, extend_apply' _ _ _ hx, id]
  have h1 : ContinuousMap.Homotopic (ContinuousMap.id M) r := ⟨H⟩
  have h2 := ContinuousMap.Homotopic.comp
    (ContinuousMap.Homotopic.refl (⟨D.cutPush, D.continuous_cutPush hS⟩ : C(M, M))) h1
  rw [hfix, ContinuousMap.comp_id] at h2
  exact ContinuousMap.Homotopic.trans h1 (ContinuousMap.Homotopic.symm h2)

/-- What is left off the open unit slab is carried by the push onto the cut side. -/
theorem exists_homeomorph_core (hS : IsClosed S) :
    ∃ Φ : D.cutCore ≃ₜ {x | 1 / 2 ≤ D.cutFunction x},
      ∀ x : D.cutCore, (Φ x : M) = D.cutPush x := by
  have he := ((D.continuous_cutPush hS).isClosedEmbedding D.injective_cutPush).isEmbedding
  have himg : D.cutPush '' D.cutCore = {x | 1 / 2 ≤ D.cutFunction x} := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact (D.half_le_cutFunction_cutPush_iff x).2 hx
    · obtain ⟨x, rfl⟩ := D.setOf_half_le_subset_range_cutPush hy
      exact ⟨x, (D.half_le_cutFunction_cutPush_iff x).1 hy, rfl⟩
  exact ⟨(he.homeomorphImage D.cutCore).trans (Homeomorph.setCongr himg), fun x => rfl⟩

end CutFrame

end Canon
