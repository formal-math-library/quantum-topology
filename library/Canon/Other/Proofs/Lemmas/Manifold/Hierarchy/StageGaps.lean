import Canon.Other.Proofs.Lemmas.Analysis.SimpleZeros
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageMesh
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.StageTraces
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Traces

/-!
# Gaps of a stage on the edges of the mesh

On an edge of the mesh the stage `j` less the next one consists of closed segments between points
of the edges `j` and `j + 1`, the gaps, as long as no vertex lies there. Every such point is an end
of exactly one gap, and the sign of a function at a point of an edge is read from the parity of
its zeros before the point.

## Main definitions

* `Canon.Chartwise.IsStageGap`
* `Canon.Chartwise.IsPlainStage`: no vertex, and strips lead from gap to gap.

## Main results

* `Canon.Chartwise.IsTransverseTo.pos_iff_even`: the sign from the parity.
* `Canon.Chartwise.IsStageGap.apply_ne_zero`: a gap is crossed by no stage.
* `Canon.Chartwise.IsStageChain.existsUnique_gap`: each point is an end of one gap.
-/

open Set Filter Topology Geometry
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- The stage `j` less the next one holds the open segment from `a` to `b` on an edge of `K`, and
both ends are on its two edges. -/
def IsStageGap (K : SimplicialComplex ℝ E)
    (h : ℕ → E → ℝ) (j : ℕ) (a b : E) : Prop :=
  (∃ p q, p ≠ q ∧ {p, q} ∈ K.faces ∧ a ∈ segment ℝ p q ∧ b ∈ segment ℝ p q) ∧ a ≠ b ∧
    (h j a = 0 ∨ h (j + 1) a = 0) ∧ (h j b = 0 ∨ h (j + 1) b = 0) ∧
    ∀ x ∈ openSegment ℝ a b, 0 < h j x ∧ h (j + 1) x < 0

/-- The stage `j` less the next one holds no vertex of `K`, and on each triangle the partners of
the two ends of a gap are the two ends of a gap. -/
def IsPlainStage (K : SimplicialComplex ℝ E)
    (h : ℕ → E → ℝ) (j : ℕ) : Prop :=
  (∀ v, {v} ∈ K.faces → ¬ (0 ≤ h j v ∧ h (j + 1) v ≤ 0)) ∧
    ∀ s ∈ K.faces, s.card = 3 → ∀ a b, IsStageGap K h j a b → ∀ i k a' b',
      (i = j ∨ i = j + 1) → (k = j ∨ k = j + 1) → ArePartners h i s a a' →
        ArePartners h k s b b' → IsStageGap K h j a' b'

variable {K : SimplicialComplex ℝ E}
  {f : E → ℝ} {p q a b : E}

theorem IsStageGap.symm {h : ℕ → E → ℝ} {j : ℕ}
    (hg : IsStageGap K h j a b) : IsStageGap K h j b a :=
  ⟨let ⟨p, q, h1, h2, h3, h4⟩ := hg.1; ⟨p, q, h1, h2, h4, h3⟩, hg.2.1.symm, hg.2.2.2.1, hg.2.2.1,
    fun x hx => hg.2.2.2.2 x (openSegment_symm ℝ a b ▸ hx)⟩

/-- Gaps depend only on the two functions on the space of the complex. -/
theorem isStageGap_congr {h h' : ℕ → E → ℝ} {j : ℕ}
    (heq : ∀ x ∈ K.space, h j x = h' j x ∧ h (j + 1) x = h' (j + 1) x) :
    IsStageGap K h j a b ↔ IsStageGap K h' j a b := by
  refine and_congr_right fun ⟨p, q, _, hpq, ha, hb⟩ => and_congr_right fun _ => ?_
  have hsub : segment ℝ p q ⊆ K.space := fun x hx =>
    K.convexHull_subset_space hpq (by rwa [Finset.coe_pair, convexHull_pair])
  rw [(heq a (hsub ha)).1, (heq a (hsub ha)).2, (heq b (hsub hb)).1, (heq b (hsub hb)).2]
  refine and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun x hx => ?_
  have hxK := hsub ((convex_segment p q).segment_subset ha hb (openSegment_subset_segment ℝ a b hx))
  rw [(heq x hxK).1, (heq x hxK).2]

/-- The segment up to a point of a line, in its coordinate. -/
theorem segment_lineMap_zero {V : Type*} [AddCommGroup V] [Module ℝ V] (p q : V) {t : ℝ}
    (ht : 0 ≤ t) : segment ℝ p (AffineMap.lineMap p q t) = AffineMap.lineMap p q '' Icc 0 t := by
  rw [← segment_eq_Icc ht, image_segment, AffineMap.lineMap_apply_zero]

/-- The open segment between two points of a line, in its coordinate. -/
theorem openSegment_lineMap {V : Type*} [AddCommGroup V] [Module ℝ V] (p q : V) {s t : ℝ}
    (hst : s < t) : openSegment ℝ (AffineMap.lineMap p q s) (AffineMap.lineMap p q t) =
      AffineMap.lineMap p q '' Ioo s t := by
  rw [← openSegment_eq_Ioo hst, image_openSegment]

/-- The derivative along an edge at a zero does not vanish. -/
theorem IsTransverseTo.deriv_lineMap_ne_zero (hf : IsTransverseTo K f) (hd : IsSmoothNear K f)
    (hpq : {p, q} ∈ K.faces) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (h0 : f (AffineMap.lineMap p q t) = 0) :
    deriv (fun t => f (AffineMap.lineMap p q t)) t ≠ 0 := by
  have hmem : AffineMap.lineMap p q t ∈ segment ℝ p q :=
    segment_eq_image_lineMap ℝ p q ▸ mem_image_of_mem _ ht
  have hder : HasDerivAt (fun t => f (AffineMap.lineMap p q t))
      (fderiv ℝ f (AffineMap.lineMap p q t) (q - p)) t :=
    ((hd.contDiffAt (K.convexHull_subset_space hpq (by
      rwa [Finset.coe_pair, convexHull_pair]))).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt t AffineMap.hasDerivAt_lineMap
  rw [hder.deriv]
  exact hf.fderiv_edge_ne_zero hpq hmem h0

/-- The end of an edge is a vertex. -/
theorem left_mem_faces (hpq : {p, q} ∈ K.faces) : {p} ∈ K.faces :=
  K.isRelLowerSet_faces.mem_of_le hpq (by simp) (by simp)

/-- The sign at a point of an edge is the sign at the start, or not, as the number of zeros
before it is even or odd. -/
theorem IsTransverseTo.pos_iff_even (hf : IsTransverseTo K f) (hd : IsSmoothNear K f)
    (hne : p ≠ q) (hpq : {p, q} ∈ K.faces) {x : E}
    (hx : x ∈ segment ℝ p q) (h0 : f x ≠ 0) :
    (0 < f x ↔ 0 < f p) ↔ Even {y ∈ segment ℝ p x | f y = 0}.ncard := by
  have hp := hf.apply_vertex_ne_zero (left_mem_faces hpq)
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  rcases ht.1.eq_or_lt with rfl | htpos
  · simp only [AffineMap.lineMap_apply_zero, true_iff, segment_same]
    rw [show {y ∈ ({p} : Set E) | f y = 0} = ∅ from
      eq_empty_of_forall_notMem fun y hy => hp ((mem_singleton_iff.1 hy.1) ▸ hy.2)]
    simp
  have hsub : Icc (0 : ℝ) t ⊆ Icc 0 1 := Icc_subset_Icc le_rfl ht.2
  have key := even_ncard_zeros_iff (g := fun s => f (AffineMap.lineMap p q s)) htpos
    (hd.continuousOn.comp AffineMap.lineMap_continuous.continuousOn fun z hz =>
      K.convexHull_subset_space hpq (by
        rw [Finset.coe_pair, convexHull_pair, segment_eq_image_lineMap]
        exact mem_image_of_mem _ (hsub hz))) (by simpa using hp) h0
    fun z hz hz0 => hf.deriv_lineMap_ne_zero hd hpq (hsub hz) hz0
  have hset : {y ∈ segment ℝ p (AffineMap.lineMap p q t) | f y = 0} =
      AffineMap.lineMap p q '' {s ∈ Ioo 0 t | f (AffineMap.lineMap p q s) = 0} := by
    ext y
    simp only [segment_lineMap_zero p q ht.1, mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨⟨s, hs, rfl⟩, hy⟩
      refine ⟨s, ⟨⟨hs.1.lt_of_ne' fun h => hp ?_, hs.2.lt_of_ne fun h => h0 (h ▸ hy)⟩, hy⟩, rfl⟩
      simpa [h] using hy
    · rintro ⟨s, ⟨hs, hy⟩, rfl⟩
      exact ⟨⟨s, Ioo_subset_Icc_self hs, rfl⟩, hy⟩
  rw [hset, Set.ncard_image_of_injective _ (AffineMap.lineMap_injective ℝ hne), key,
    AffineMap.lineMap_apply_zero]
  constructor
  · intro hiff
    rcases hp.lt_or_gt with h | h
    · exact mul_pos_of_neg_of_neg h
        (h0.lt_or_gt.resolve_right fun h' => h.not_gt (hiff.1 h'))
    · exact mul_pos h (hiff.2 h)
  · intro hm
    exact ⟨fun h' => (pos_iff_pos_of_mul_pos hm).2 h', fun h' => (pos_iff_pos_of_mul_pos hm).1 h'⟩

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {O : Set N} {φ : E → N} {h : ℕ → E → ℝ} {H : ℕ → N → ℝ} {g : ℕ → N → Circle} {n i j : ℕ}

/-- Two edges through a zero are the same edge. -/
theorem IsTransverseTo.pair_eq {p' q' x : E} (hf : IsTransverseTo K f)
    (hpq : {p, q} ∈ K.faces) (hne : p ≠ q) (hpq' : {p', q'} ∈ K.faces) (hne' : p' ≠ q')
    (hx : x ∈ segment ℝ p q) (hx' : x ∈ segment ℝ p' q') (h0 : f x = 0) :
    ({p, q} : Finset E) = {p', q'} := by
  classical
  by_contra hdiff
  rw [← convexHull_pair] at hx hx'
  have hmem := K.inter_subset_convexHull hpq hpq' ⟨by simpa using hx, by simpa using hx'⟩
  rw [← Finset.coe_inter] at hmem
  have hcard : (({p, q} : Finset _) ∩ {p', q'}).card ≤ 1 := by
    by_contra hgt
    have h1 := Finset.eq_of_subset_of_card_le
      (Finset.inter_subset_left (s₁ := ({p, q} : Finset _)) (s₂ := {p', q'}))
      (by rw [Finset.card_pair hne]; omega)
    have h2 := Finset.eq_of_subset_of_card_le
      (Finset.inter_subset_right (s₁ := ({p, q} : Finset _)) (s₂ := {p', q'}))
      (by rw [Finset.card_pair hne']; omega)
    exact hdiff (h1.symm.trans h2)
  rcases Finset.card_le_one_iff_subset_singleton.1 hcard with ⟨v, hv⟩
  rcases Finset.subset_singleton_iff.1 hv with he | he
  · simp [he] at hmem
  · rw [he, Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hmem
    subst hmem
    have : x ∈ ({p, q} : Finset _) := Finset.inter_subset_left (he ▸ Finset.mem_singleton_self x)
    exact hf.apply_vertex_ne_zero
      (K.isRelLowerSet_faces.mem_of_le hpq (by simpa using this) (by simp)) h0

/-- No edge of a later stage crosses a gap. -/
theorem IsStageGap.apply_ne_zero (hg : IsStageGap K (fun m => H m ∘ φ) j a b)
    (hc : IsStageChain O H g n) (hj : j < n) (hi : i ≤ n) {x : E} (hx : x ∈ openSegment ℝ a b) :
    H i (φ x) ≠ 0 := by
  intro h0
  obtain ⟨hpos, hneg⟩ : 0 < H j (φ x) ∧ H (j + 1) (φ x) < 0 := hg.2.2.2.2 x hx
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · exact (show 0 < H i (φ x) from hc.nested i (by omega)
      (hc.subset_of_le (Nat.succ_le_of_lt hij) (by omega)
        (show 0 ≤ H j (φ x) from le_of_lt hpos))).ne' h0
  · exact hpos.ne' h0
  · exact (show 0 ≤ H (j + 1) (φ x) from
      hc.subset_of_le (Nat.succ_le_of_lt hij) hi (Eq.ge h0)).not_gt hneg

/-- From a zero on an edge towards one of its ends, a gap runs if the stage is on that side and
the end is outside it. -/
theorem exists_gap_toward (hpq : {p, q} ∈ K.faces) (hne : p ≠ q) {r t : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (ht : t = 0 ∨ t = 1) (hc : ∀ i, i = j ∨ i = j + 1 → Continuous (h i))
    (hz : h j (AffineMap.lineMap p q r) = 0 ∨ h (j + 1) (AffineMap.lineMap p q r) = 0)
    (hside : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < h j (AffineMap.lineMap p q (r + s * (t - r))) ∧
      h (j + 1) (AffineMap.lineMap p q (r + s * (t - r))) < 0)
    (hend : ¬ (0 ≤ h j (AffineMap.lineMap p q t) ∧ h (j + 1) (AffineMap.lineMap p q t) ≤ 0)) :
    ∃ b, IsStageGap K h j (AffineMap.lineMap p q r) b := by
  let u : ℝ → E := fun s => AffineMap.lineMap p q (r + s * (t - r))
  have hu : Continuous u := AffineMap.lineMap_continuous.comp (by fun_prop)
  let S := {s ∈ Ioi (0 : ℝ) | ¬ (0 < h j (u s) ∧ h (j + 1) (u s) < 0)} ∩ Iic 1
  have h1 : (1 : ℝ) ∈ S := ⟨⟨mem_Ioi.2 one_pos, fun h' => hend ⟨by simpa [u] using h'.1.le,
    by simpa [u] using h'.2.le⟩⟩, mem_Iic.2 le_rfl⟩
  obtain ⟨ε, hε, hεS⟩ := (Metric.mem_nhdsWithin_iff.1 hside)
  have hbdd : BddBelow S := ⟨0, fun s hs => hs.1.1.le⟩
  set m := sInf S
  have hm0 : ε ≤ m := le_csInf ⟨1, h1⟩ fun s hs => le_of_not_gt fun hlt => hs.1.2
    (hεS ⟨by simp [abs_of_pos (show 0 < s from hs.1.1), hlt], hs.1.1⟩)
  have hm1 : m ≤ 1 := csInf_le hbdd h1
  have hmpos : 0 < m := hε.trans_le hm0
  have hbefore : ∀ s ∈ Ioo 0 m, 0 < h j (u s) ∧ h (j + 1) (u s) < 0 := fun s hs =>
    by_contra fun hn => hs.2.not_ge (csInf_le hbdd ⟨⟨hs.1, hn⟩, (hs.2.trans_le hm1).le⟩)
  have hat : ¬ (0 < h j (u m) ∧ h (j + 1) (u m) < 0) := by
    intro hopen
    have hopen' : IsOpen {s | 0 < h j (u s) ∧ h (j + 1) (u s) < 0} :=
      (isOpen_lt continuous_const ((hc j (.inl rfl)).comp hu)).inter
        (isOpen_lt ((hc (j + 1) (.inr rfl)).comp hu) continuous_const)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hopen' m hopen
    obtain ⟨s, hs, hsm⟩ := exists_lt_of_csInf_lt ⟨1, h1⟩ (show m < m + δ by linarith)
    refine hs.1.2 (hball ?_)
    have hms : m ≤ s := csInf_le hbdd hs
    simp [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hle : 0 ≤ h j (u m) ∧ h (j + 1) (u m) ≤ 0 := by
    have hmem : m ∈ closure (Ioo 0 m) := by
      rw [closure_Ioo hmpos.ne]
      exact right_mem_Icc.2 hmpos.le
    exact ⟨closure_minimal (fun s hs => (hbefore s hs).1.le)
        (isClosed_le continuous_const ((hc j (.inl rfl)).comp hu)) hmem,
      closure_minimal (fun s hs => (hbefore s hs).2.le)
        (isClosed_le ((hc (j + 1) (.inr rfl)).comp hu) continuous_const) hmem⟩
  have hrt : r ≠ t := by
    rintro rfl
    simp only [sub_self, mul_zero, add_zero] at hside
    obtain ⟨s, hs⟩ := hside.exists
    rcases hz with hz | hz
    · exact hs.1.ne' hz
    · exact hs.2.ne hz
  have hmem : r + m * (t - r) ∈ Icc (0 : ℝ) 1 := by
    rcases ht with rfl | rfl <;> constructor <;> nlinarith [hr.1, hr.2, hmpos, hm1]
  have hne' : r ≠ r + m * (t - r) := fun h' =>
    mul_ne_zero hmpos.ne' (sub_ne_zero.2 hrt.symm) (by linarith)
  refine ⟨u m, ⟨p, q, hne, hpq, segment_eq_image_lineMap ℝ p q ▸ mem_image_of_mem _ hr,
    segment_eq_image_lineMap ℝ p q ▸ mem_image_of_mem _ hmem⟩,
    fun h' => hne' (AffineMap.lineMap_injective ℝ hne h'), hz, ?_, fun x hx => ?_⟩
  · rcases hle.1.lt_or_eq with h2 | h2
    · exact .inr (hle.2.lt_or_eq.resolve_left fun h3 => hat ⟨h2, h3⟩)
    · exact .inl h2.symm
  · rw [openSegment_eq_image_lineMap] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    have := hbefore (v * m) ⟨mul_pos hv.1 hmpos, by nlinarith [hv.2, hmpos]⟩
    convert this using 3 <;>
      simp only [u, AffineMap.lineMap_apply_module] <;> module

/-- For smooth functions, nested on the complex and transverse to it, each of their zeros on an
edge is an end of exactly one gap. -/
private theorem existsUnique_gap_of_contDiff
    (hd : ∀ i, i = j ∨ i = j + 1 → ContDiff ℝ ∞ (h i))
    (htr' : ∀ i, i = j ∨ i = j + 1 → IsTransverseTo K (h i))
    (hnest : ∀ x ∈ K.space, 0 ≤ h (j + 1) x → 0 < h j x)
    (hvert : ∀ v, {v} ∈ K.faces → ¬ (0 ≤ h j v ∧ h (j + 1) v ≤ 0))
    (hpq : {p, q} ∈ K.faces) (hne : p ≠ q) (ha : a ∈ segment ℝ p q)
    (hz : h j a = 0 ∨ h (j + 1) a = 0) : ∃! b, IsStageGap K h j a b := by
  have hcont : ∀ i, i = j ∨ i = j + 1 → Continuous (h i) := fun i hi => (hd i hi).continuous
  have haK : a ∈ K.space :=
    K.convexHull_subset_space hpq (by rwa [Finset.coe_pair, convexHull_pair])
  rw [segment_eq_image_lineMap] at ha
  obtain ⟨r, hr, rfl⟩ := ha
  set x := AffineMap.lineMap p q r with hx
  -- along the edge exactly one of the functions changes sign at `x`
  obtain ⟨i, hi, hi0, hother⟩ : ∃ i, (i = j ∨ i = j + 1) ∧ h i x = 0 ∧
      ((i = j → h (j + 1) x < 0) ∧ (i = j + 1 → 0 < h j x)) := by
    rcases hz with hz | hz
    · refine ⟨j, .inl rfl, hz, fun _ => ?_, by omega⟩
      by_contra hge
      exact (hnest x haK (not_lt.1 hge)).ne' hz
    · exact ⟨j + 1, .inr rfl, hz, by omega, fun _ => hnest x haK hz.ge⟩
  have htr := htr' i hi
  set g₀ : ℝ → ℝ := fun t => h i (AffineMap.lineMap p q t)
  have hsign := exists_mul_neg_of_deriv_ne_zero (g := g₀) (z := r) hi0
    (htr.deriv_lineMap_ne_zero (.of_contDiff (hd i hi)) hpq hr hi0)
  have hnear : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ e : ℝ, (e = δ ∨ e = -δ) →
      (i = j → h (j + 1) (AffineMap.lineMap p q (r + e)) < 0) ∧
      (i = j + 1 → 0 < h j (AffineMap.lineMap p q (r + e))) := by
    have hline : Continuous fun e : ℝ => AffineMap.lineMap p q (r + e) :=
      AffineMap.lineMap_continuous.comp (continuous_const.add continuous_id)
    have hA : ∀ᶠ e in 𝓝 (0 : ℝ), (i = j → h (j + 1) (AffineMap.lineMap p q (r + e)) < 0) ∧
        (i = j + 1 → 0 < h j (AffineMap.lineMap p q (r + e))) := by
      refine Eventually.and ?_ ?_
      · by_cases hij : i = j
        · filter_upwards [((hcont (j + 1) (.inr rfl)).comp hline).continuousAt.eventually_lt
            continuousAt_const (by simpa [hx] using hother.1 hij)] with e he _ using he
        · exact .of_forall fun e h' => absurd h' hij
      · by_cases hij : i = j + 1
        · filter_upwards [continuousAt_const.eventually_lt
            ((hcont j (.inl rfl)).comp hline).continuousAt
            (by simpa [hx] using hother.2 hij)] with e he _ using he
        · exact .of_forall fun e h' => absurd h' hij
    filter_upwards [nhdsWithin_le_nhds hA,
      nhdsWithin_le_nhds ((continuous_neg.tendsto' 0 0 neg_zero).eventually hA)] with δ h1 h2 e he
    rcases he with rfl | rfl
    exacts [h1, h2]
  -- so exactly one side of `x` is in the stage
  set W : ℝ → Prop := fun t =>
    0 < h j (AffineMap.lineMap p q t) ∧ h (j + 1) (AffineMap.lineMap p q t) < 0
  have hall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (W (r + δ) ↔ (i = j ↔ 0 < g₀ (r + δ))) ∧
      (W (r - δ) ↔ (i = j ↔ 0 < g₀ (r - δ))) ∧ g₀ (r - δ) * g₀ (r + δ) < 0 := by
    filter_upwards [hnear, hsign] with δ hδ hs
    have key : ∀ e, (e = δ ∨ e = -δ) → g₀ (r + e) ≠ 0 →
        (W (r + e) ↔ (i = j ↔ 0 < g₀ (r + e))) := fun e he hne0 => by
      obtain ⟨h1, h2⟩ := hδ e he
      rcases hi with rfl | rfl
      · simp only [W, g₀, true_iff]
        exact ⟨fun h' => h'.1, fun h' => ⟨h', h1 rfl⟩⟩
      · simp only [W, g₀, show j + 1 ≠ j by omega, false_iff, not_lt]
        exact ⟨fun h' => h'.2.le, fun h' => ⟨h2 rfl, h'.lt_of_ne hne0⟩⟩
    exact ⟨key δ (.inl rfl) (right_ne_zero_of_mul hs.ne),
      by simpa [sub_eq_add_neg] using
        key (-δ) (.inr rfl) (by simpa [sub_eq_add_neg] using left_ne_zero_of_mul hs.ne), hs⟩
  have hflip : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (W (r + δ) ↔ ¬ W (r - δ)) := by
    filter_upwards [hall] with δ ⟨h1, h2, h3⟩
    rw [h1, h2]
    rcases mul_neg_iff.1 h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> simp [h4, h5, h4.not_gt, h5.not_gt]
  have hconst : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (W (r + δ) ↔ (i = j ↔ 0 < deriv g₀ r)) := by
    have hder : HasDerivAt g₀ (deriv g₀ r) r := (differentiableAt_of_deriv_ne_zero
      (htr.deriv_lineMap_ne_zero (.of_contDiff (hd i hi)) hpq hr hi0)).hasDerivAt
    have hsl : Tendsto (fun δ => slope g₀ r (r + δ)) (𝓝[>] (0 : ℝ)) (𝓝 (deriv g₀ r)) :=
      hder.tendsto_slope.comp (tendsto_nhdsWithin_iff.2
        ⟨((continuous_const.add continuous_id).tendsto' 0 r (add_zero r)).mono_left
          nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with δ hδ using by simpa using (mem_Ioi.1 hδ).ne'⟩)
    have hg0 : g₀ r = 0 := hi0
    rcases (htr.deriv_lineMap_ne_zero (.of_contDiff (hd i hi)) hpq hr hi0).lt_or_gt with hd0 | hd0
    · filter_upwards [hall, hsl.eventually_lt_const hd0, self_mem_nhdsWithin] with δ h1 h2 hδ
      rw [slope_def_field, hg0, sub_zero, add_sub_cancel_left, div_lt_iff₀ (mem_Ioi.1 hδ),
        zero_mul] at h2
      rw [h1.1, iff_false_intro h2.not_gt, iff_false_intro (show ¬ 0 < deriv g₀ r from hd0.not_gt)]
    · filter_upwards [hall, hsl.eventually_const_lt hd0, self_mem_nhdsWithin] with δ h1 h2 hδ
      rw [slope_def_field, hg0, sub_zero, add_sub_cancel_left, lt_div_iff₀ (mem_Ioi.1 hδ),
        zero_mul] at h2
      rw [h1.1, iff_true_intro h2, iff_true_intro (show 0 < deriv g₀ r from hd0)]
  have hends : ∀ t : ℝ, (t = 0 ∨ t = 1) →
      ¬ (0 ≤ h j (AffineMap.lineMap p q t) ∧ h (j + 1) (AffineMap.lineMap p q t) ≤ 0) := by
    rintro t (rfl | rfl)
    · simpa using hvert p (left_mem_faces hpq)
    · simpa using hvert q (left_mem_faces (Finset.pair_comm p q ▸ hpq))
  have hrIoo : r ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨hr.1.lt_of_ne' fun h' => ?_, hr.2.lt_of_ne fun h' => ?_⟩
    · exact htr.apply_vertex_ne_zero (left_mem_faces hpq) (by simpa [hx, h'] using hi0)
    · exact htr.apply_vertex_ne_zero (left_mem_faces (Finset.pair_comm p q ▸ hpq))
        (by simpa [hx, h'] using hi0)
  refine existsUnique_of_exists_of_unique ?_ fun b b' hb hb' => ?_
  · have htend : ∀ c : ℝ, 0 < c →
        Tendsto (fun s => s * c) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := fun c hc' =>
      tendsto_nhdsWithin_iff.2 ⟨((continuous_id.mul continuous_const).tendsto' 0 0
        (zero_mul c)).mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with s hs using mul_pos hs hc'⟩
    by_cases hright : i = j ↔ 0 < deriv g₀ r
    · refine exists_gap_toward hpq hne hr (.inr rfl) hcont hz ?_ (hends 1 (.inr rfl))
      filter_upwards [(htend (1 - r) (by linarith [hrIoo.2])).eventually hconst] with s hs
        using hs.2 hright
    · refine exists_gap_toward hpq hne hr (.inl rfl) hcont hz ?_ (hends 0 (.inl rfl))
      filter_upwards [(htend r hrIoo.1).eventually (hconst.and hflip)] with s ⟨h1, h2⟩
      have : W (r - s * r) := by_contra fun hn => hright (h1.1 (h2.2 hn))
      simpa [W, sub_eq_add_neg] using this
  · obtain ⟨⟨p₁, q₁, hne₁, hpq₁, hx₁, hb₁⟩, hxb, -, hbz, hW⟩ := hb
    obtain ⟨⟨p₂, q₂, hne₂, hpq₂, hx₂, hb₂⟩, hxb', -, hbz', hW'⟩ := hb'
    have hxmem : x ∈ segment ℝ p q := segment_eq_image_lineMap ℝ p q ▸ mem_image_of_mem _ hr
    have hon : ∀ {p' q' c}, p' ≠ q' → {p', q'} ∈ K.faces → x ∈ segment ℝ p' q' →
        c ∈ segment ℝ p' q' → ∃ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap p q t = c :=
      fun {p' q' c} hne' hpq' hx' hc' => by
      have hs := htr.pair_eq hpq hne hpq' hne' hxmem hx' hi0
      have : segment ℝ p' q' = segment ℝ p q := by
        rw [← convexHull_pair, ← convexHull_pair, ← Finset.coe_pair, ← Finset.coe_pair, hs]
      rw [this, segment_eq_image_lineMap] at hc'
      exact hc'
    obtain ⟨t, ht, rfl⟩ := hon hne₁ hpq₁ hx₁ hb₁
    obtain ⟨t', ht', rfl⟩ := hon hne₂ hpq₂ hx₂ hb₂
    have hopen : ∀ {s : ℝ}, (∀ y ∈ openSegment ℝ x (AffineMap.lineMap p q s),
        0 < h j y ∧ h (j + 1) y < 0) → ∀ u, (r < u ∧ u < s ∨ s < u ∧ u < r) → W u :=
      fun {s} hs u hu => hs _ <| by
        rcases hu with hu | hu
        · rw [hx, openSegment_lineMap p q (hu.1.trans hu.2)]
          exact mem_image_of_mem _ ⟨hu.1, hu.2⟩
        · rw [openSegment_symm, hx, openSegment_lineMap p q (hu.1.trans hu.2)]
          exact mem_image_of_mem _ ⟨hu.1, hu.2⟩
    have hnot : ∀ {s : ℝ}, (h j (AffineMap.lineMap p q s) = 0 ∨
        h (j + 1) (AffineMap.lineMap p q s) = 0) → ¬ W s := fun hs hW' => by
      rcases hs with hs | hs
      · exact hW'.1.ne' hs
      · exact hW'.2.ne hs
    have hrt : r ≠ t := fun e => hxb (by rw [hx, e])
    have hrt' : r ≠ t' := fun e => hxb' (by rw [hx, e])
    congr 1
    obtain ⟨δ, hδ, hf⟩ : ∃ δ : ℝ, (0 < δ ∧ δ < min |t - r| |t' - r|) ∧
        (W (r + δ) ↔ ¬ W (r - δ)) :=
      ((eventually_of_mem (Ioo_mem_nhdsGT (lt_min (abs_pos.2 (sub_ne_zero.2 hrt.symm))
        (abs_pos.2 (sub_ne_zero.2 hrt'.symm)))) fun δ hδ => hδ).and hflip).exists
    obtain ⟨hδ₁, hδ₂⟩ := lt_min_iff.1 hδ.2
    rcases hrt.lt_or_gt with h1 | h1 <;> rcases hrt'.lt_or_gt with h2 | h2
    · by_contra hne2
      rcases Ne.lt_or_gt hne2 with h3 | h3
      · exact hnot hbz (hopen hW' t (.inl ⟨h1, h3⟩))
      · exact hnot hbz' (hopen hW t' (.inl ⟨h2, h3⟩))
    · rw [abs_of_pos (sub_pos.2 h1)] at hδ₁
      rw [abs_of_neg (sub_neg.2 h2)] at hδ₂
      exact absurd (hopen hW' _ (.inr ⟨by linarith, by linarith⟩))
        (hf.1 (hopen hW _ (.inl ⟨by linarith [hδ.1], by linarith⟩)))
    · rw [abs_of_neg (sub_neg.2 h1)] at hδ₁
      rw [abs_of_pos (sub_pos.2 h2)] at hδ₂
      exact absurd (hopen hW _ (.inr ⟨by linarith, by linarith [hδ.1]⟩))
        (hf.1 (hopen hW' _ (.inl ⟨by linarith [hδ.1], by linarith⟩)))
    · by_contra hne2
      rcases Ne.lt_or_gt hne2 with h3 | h3
      · exact hnot hbz' (hopen hW t' (.inr ⟨h3, h2⟩))
      · exact hnot hbz (hopen hW' t (.inr ⟨h3, h1⟩))

/-- Each point of the edges `j`, `j + 1` on an edge of the mesh is an end of exactly one gap. -/
theorem IsStageChain.existsUnique_gap [FiniteDimensional ℝ E] (hc : IsStageChain O H g n)
    (hm : IsMeshed K φ H n) (hj₀ : 1 ≤ j) (hj : j < n)
    (hvert : ∀ v, {v} ∈ K.faces → ¬ (0 ≤ H j (φ v) ∧ H (j + 1) (φ v) ≤ 0))
    (hpq : {p, q} ∈ K.faces) (hne : p ≠ q) (ha : a ∈ segment ℝ p q)
    (hz : H j (φ a) = 0 ∨ H (j + 1) (φ a) = 0) :
    ∃! b, IsStageGap K (fun m => H m ∘ φ) j a b := by
  choose! F hF heq htr using fun i (hi : i = j ∨ i = j + 1) =>
    hm.exists_contDiff hc (j := i) (Finset.mem_Icc.2 ⟨by omega, by omega⟩)
  have hval : ∀ x ∈ K.space, F j x = H j (φ x) ∧ F (j + 1) x = H (j + 1) (φ x) := fun x hx =>
    ⟨(heq j (.inl rfl)).self_of_nhdsSet hx, (heq (j + 1) (.inr rfl)).self_of_nhdsSet hx⟩
  refine (existsUnique_congr fun b => isStageGap_congr hval).1
    (existsUnique_gap_of_contDiff hF htr (fun x hx h' => ?_) (fun v hv h' => ?_) hpq hne ha ?_)
  · rw [(hval x hx).1]
    exact hc.nested j hj (show 0 ≤ H (j + 1) (φ x) from (hval x hx).2 ▸ h')
  · have hvK : v ∈ K.space := K.convexHull_subset_space hv (by simp)
    rw [(hval v hvK).1, (hval v hvK).2] at h'
    exact hvert v hv h'
  · have haK : a ∈ K.space :=
      K.convexHull_subset_space hpq (by rwa [Finset.coe_pair, convexHull_pair])
    rwa [(hval a haK).1, (hval a haK).2]

end Canon.Chartwise
