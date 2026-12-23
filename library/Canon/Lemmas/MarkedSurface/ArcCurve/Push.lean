/-
Pushing an arc through a double cell into one of its two halves.
-/
import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.MarkedSurface.ArcCurve.DoubleCell

/-!
# Pushing arcs through double cells

A set which meets a double cell in one crosscut, the crosscut ending on the chord of the second
segment or at the ends of the diameter, is ambient isotopic to the set in which the crosscut is
replaced by an arc of the second segment with the same ends.

## Main results

* `Surface.TriangleDisc.CapData.exists_mem_chord`: a segment crossing a chord.
* `Surface.TriangleDisc.CapData.isArc_bent`: two segments through an inner point.
* `MarkedSurface.DoubleCell.CellMap.ambientIsotopic_push`: the move.
-/

open Set Metric Topology Surface Surface.TriangleDisc

/-- The preimage of an arc under a map injective on a compact set is an arc. -/
theorem Jordan.IsArc.inter_preimage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [Nonempty X] {f : X → Y} {s : Set X} (hs : IsCompact s) (hf : ContinuousOn f s)
    (hinj : InjOn f s) {A : Set Y} {x y : Y} (hA : Jordan.IsArc A x y) (hAs : A ⊆ f '' s)
    {z w : X} (hz : z ∈ s) (hw : w ∈ s) (hfz : f z = x) (hfw : f w = y) :
    Jordan.IsArc (s ∩ f ⁻¹' A) z w := by
  obtain ⟨γ, hγc, hγi, hγA, hγ0, hγ1⟩ := hA
  have hmaps : MapsTo γ (Icc (0 : ℝ) 1) (f '' s) := fun t ht =>
    hAs (hγA ▸ mem_image_of_mem γ ht)
  have hback : ∀ t ∈ Icc (0 : ℝ) 1, f (Function.invFunOn f s (γ t)) = γ t := fun t ht =>
    Function.invFunOn_eq (hmaps ht)
  refine ⟨Function.invFunOn f s ∘ γ, (Jordan.continuousOn_invFunOn hs hf hinj).comp hγc hmaps,
    fun t ht u hu h => hγi ht hu ?_, ?_, ?_, ?_⟩
  · rw [← hback t ht, ← hback u hu]
    exact congrArg f h
  · ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨Function.invFunOn_mem (hmaps ht), ?_⟩
      show f (Function.invFunOn f s (γ t)) ∈ A
      rw [hback t ht, ← hγA]
      exact mem_image_of_mem γ ht
    · rintro ⟨hu, huA⟩
      rw [mem_preimage, ← hγA] at huA
      obtain ⟨t, ht, e⟩ := huA
      exact ⟨t, ht, by rw [Function.comp_apply, e, hinj.leftInvOn_invFunOn hu]⟩
  · rw [Function.comp_apply, hγ0, ← hfz, hinj.leftInvOn_invFunOn hz]
  · rw [Function.comp_apply, hγ1, ← hfw, hinj.leftInvOn_invFunOn hw]

namespace Surface.TriangleDisc.CapData

variable (D : CapData)

/-- **A segment crossing a chord.**  A segment of the closed disc from a point beyond a chord to a
point before it crosses the chord at one point of the open disc, which cuts it into the part
beyond and the part before. -/
theorem exists_mem_chord {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1) (hzp : 0 < D.form z)
    (hwn : D.form w < 0) :
    ∃ q, ‖q‖ < 1 ∧ D.form q = 0 ∧ q ∈ segment ℝ D.left D.right ∧ q ∈ segment ℝ z w ∧
      segment ℝ z w = segment ℝ z q ∪ segment ℝ q w ∧ segment ℝ z q ⊆ D.region ∧
      (∀ x ∈ segment ℝ z q, D.form x = 0 → x = q) ∧
      ∀ x ∈ segment ℝ q w, D.form x ≤ 0 := by
  have hd : 0 < D.form z - D.form w := sub_pos.2 (hwn.trans hzp)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t * (D.form z - D.form w) = D.form z :=
    ⟨_, div_mul_cancel₀ _ hd.ne'⟩
  have ht0 : 0 < t := pos_of_mul_pos_left (ht.symm ▸ hzp) hd.le
  have ht1 : t < 1 := lt_of_mul_lt_mul_right (by linarith) hd.le
  set q := (1 - t) • z + t • w with hq
  have hzw : z ≠ w := fun e => (hwn.trans hzp).ne' (by rw [e])
  have hqn : ‖q‖ < 1 := norm_combo_lt_of_ne hz hw hzw (by linarith) ht0 (by ring)
  have hq0 : D.form q = 0 := by
    rw [hq, D.form_combo _ _ (by ring)]
    linarith
  have hqs : q ∈ segment ℝ z w := ⟨1 - t, t, by linarith, ht0.le, by ring, rfl⟩
  have hzq : ∀ x ∈ segment ℝ z q, 0 ≤ D.form x := by
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    rw [D.form_combo _ _ hab, hq0, mul_zero, add_zero]
    exact mul_nonneg ha hzp.le
  refine ⟨q, hqn, hq0, mem_segment_of_chordForm_eq_zero D.norm_left D.norm_right D.left_ne_right
    hqn.le ((mul_eq_zero.1 hq0).resolve_left D.σ_ne_zero), hqs, ?_, fun x hx =>
    ⟨mem_closedBall_zero_iff.1 ((convex_closedBall (0 : ℂ) 1).segment_subset
      (mem_closedBall_zero_iff.2 hz) (mem_closedBall_zero_iff.2 hqn.le) hx), hzq x hx⟩, ?_, ?_⟩
  · refine Subset.antisymm ?_ (union_subset
      ((convex_segment z w).segment_subset (left_mem_segment ℝ z w) hqs)
      ((convex_segment z w).segment_subset hqs (right_mem_segment ℝ z w)))
    rw [segment_eq_image ℝ z w]
    rintro _ ⟨u, hu, rfl⟩
    rcases le_total u t with h | h
    · obtain ⟨r, rfl⟩ : ∃ r, r * t = u := ⟨_, div_mul_cancel₀ _ ht0.ne'⟩
      refine Or.inl ((segment_eq_image ℝ z q).symm ▸ ⟨r, ⟨nonneg_of_mul_nonneg_left hu.1 ht0,
        le_of_mul_le_mul_right (by linarith) ht0⟩, ?_⟩)
      simp only [hq, Complex.real_smul]
      push_cast
      ring
    · obtain ⟨r, hr⟩ : ∃ r, r * (1 - t) = u - t := ⟨_, div_mul_cancel₀ _ (sub_pos.2 ht1).ne'⟩
      obtain rfl : u = r * (1 - t) + t := by linarith
      refine Or.inr ((segment_eq_image ℝ q w).symm ▸ ⟨r, ⟨nonneg_of_mul_nonneg_left (by linarith)
        (sub_pos.2 ht1), le_of_mul_le_mul_right (by linarith [hu.2]) (sub_pos.2 ht1)⟩, ?_⟩)
      simp only [hq, Complex.real_smul]
      push_cast
      ring
  · rintro _ ⟨a, b, ha, hb, hab, rfl⟩ h0
    rw [D.form_combo _ _ hab, hq0, mul_zero, add_zero] at h0
    rw [(mul_eq_zero.1 h0).resolve_right hzp.ne', show b = 1 by
      linarith [(mul_eq_zero.1 h0).resolve_right hzp.ne']]
    simp
  · rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    rw [D.form_combo _ _ hab, hq0, mul_zero, zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos hb hwn.le

/-- **Two segments through an inner point.**  Two different points of the chord are joined by the
two segments to an inner point of the segment of the disc, which form an arc inside it. -/
theorem isArc_bent {p q m : ℂ} (hp : p ∈ segment ℝ D.left D.right)
    (hq : q ∈ segment ℝ D.left D.right) (hm : m ∈ interior D.region) (hpq : p ≠ q) :
    Jordan.IsArc (segment ℝ p m ∪ segment ℝ m q) p q ∧
      segment ℝ p m ∪ segment ℝ m q ⊆ D.region ∧
      (segment ℝ p m ∪ segment ℝ m q) \ {p, q} ⊆ interior D.region := by
  have hchord : segment ℝ D.left D.right ⊆ D.region := fun x hx =>
    D.isCompact_region.isClosed.closure_eq ▸
      subset_closure (D.convex_region.segment_subset
        ⟨D.norm_left.le, (D.form_eq_zero (left_mem_segment ℝ _ _)).ge⟩
        ⟨D.norm_right.le, (D.form_eq_zero (right_mem_segment ℝ _ _)).ge⟩ hx)
  have hm' : m ∈ D.region := interior_subset hm
  have hmf : 0 < D.form m := by
    rw [D.interior_region] at hm
    exact hm.2
  have hin : ∀ x ∈ segment ℝ D.left D.right, ∀ y ∈ segment ℝ x m, y ≠ x →
      y ∈ interior D.region := by
    rintro x hx _ ⟨a, b, ha, hb, hab, rfl⟩ hne
    refine D.convex_region.combo_self_interior_mem_interior (hchord hx) hm ha
      (lt_of_le_of_ne hb fun e => hne ?_) hab
    rw [← e, show a = 1 by linarith]
    simp
  have hpm : p ≠ m := fun e => hmf.ne' (by rw [← e, D.form_eq_zero hp])
  have hmq : m ≠ q := fun e => hmf.ne' (by rw [e, D.form_eq_zero hq])
  have hint : segment ℝ p m ∩ segment ℝ m q = {m} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2
      ⟨right_mem_segment ℝ p m, left_mem_segment ℝ m q⟩)
    rintro x ⟨⟨a, b, ha, hb, hab, rfl⟩, ⟨c, d, hc, hd, hcd, e⟩⟩
    have hf := congrArg D.form e
    rw [D.form_combo _ _ hab, D.form_combo _ _ hcd, D.form_eq_zero hp, D.form_eq_zero hq,
      mul_zero, mul_zero, zero_add, add_zero] at hf
    have hcb : c = b := mul_right_cancel₀ hmf.ne' hf
    have hda : d = a := by linarith
    rw [hcb, hda, add_comm, add_left_inj] at e
    rcases eq_or_ne a 0 with h0 | h0
    · rw [h0, show b = 1 by linarith]
      simp
    · exact absurd (smul_right_injective ℂ h0 e).symm hpq
  refine ⟨(Jordan.isArc_segment hpm).union (Jordan.isArc_segment hmq) hint, union_subset
    (D.convex_region.segment_subset (hchord hp) hm')
    (D.convex_region.segment_subset hm' (hchord hq)), ?_⟩
  rintro x ⟨hx | hx, hne⟩
  · exact hin p hp x hx fun e => hne (Or.inl e)
  · exact hin q hq x (segment_symm ℝ m q ▸ hx) fun e => hne (Or.inr e)

end Surface.TriangleDisc.CapData

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [T2Space S] {M : Set S}

/-- **Replacing a crosscut beside other points.**  If a cell meets a set in no point and contains a
crosscut, the union of the set with the crosscut is ambient isotopic to its union with any other
crosscut with the same ends. -/
theorem ambientIsotopic_union_of_crosscuts {ψ : ℂ → S}
    (hc : ContinuousOn ψ (closedBall (0 : ℂ) 1))
    (hinj : InjOn ψ (ball (0 : ℂ) 1)) (hopen : IsOpen (ψ '' ball (0 : ℂ) 1))
    (hdis : Disjoint (ψ '' ball (0 : ℂ) 1) (ψ '' sphere (0 : ℂ) 1))
    (hM : Disjoint (ψ '' ball (0 : ℂ) 1) M) {O : Set S}
    (hO : Disjoint O (ψ '' ball (0 : ℂ) 1)) {L L' : Set ℂ} {p q : ℂ}
    (hL : Jordan.IsArc L p q) (hL' : Jordan.IsArc L' p q) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1)
    (hLb : L ⊆ ball (0 : ℂ) 1 ∪ {p, q}) (hL'b : L' ⊆ ball (0 : ℂ) 1 ∪ {p, q}) :
    AmbientIsotopic M (O ∪ ψ '' L) (O ∪ ψ '' L') := by
  have hends : ∀ w ∈ ({p, q} : Set ℂ), ψ w ∈ ψ '' L ∧ ψ w ∈ ψ '' L' ∧
      ψ w ∉ ψ '' ball (0 : ℂ) 1 := by
    intro w hw
    have hws : w ∈ sphere (0 : ℂ) 1 := by
      rcases hw with rfl | rfl <;> simpa
    refine ⟨mem_image_of_mem ψ ?_, mem_image_of_mem ψ ?_,
      fun h => disjoint_left.1 hdis h (mem_image_of_mem ψ hws)⟩
    · rcases hw with rfl | rfl
      exacts [hL.left_mem, hL.right_mem]
    · rcases hw with rfl | rfl
      exacts [hL'.left_mem, hL'.right_mem]
  have hC : ∀ z ∈ ball (0 : ℂ) 1, ψ z ∈ O ∪ ψ '' L ↔ z ∈ L := by
    refine fun z hz => ⟨?_, fun h => Or.inr (mem_image_of_mem ψ h)⟩
    rintro (h | ⟨w, hw, e⟩)
    · exact absurd (mem_image_of_mem ψ hz) (disjoint_left.1 hO h)
    · rcases hLb hw with hwb | hwe
      · exact hinj hwb hz e ▸ hw
      · exact absurd (e.symm ▸ mem_image_of_mem ψ hz) (hends w hwe).2.2
  have hiso := ambientIsotopic_of_crosscuts hc hinj hopen hdis hM hL hL' hp hq hLb hL'b hC
  have himg : (O ∪ ψ '' L) \ ψ '' ball (0 : ℂ) 1 ∪ ψ '' (L' ∩ ball (0 : ℂ) 1) = O ∪ ψ '' L' := by
    refine Subset.antisymm ?_ ?_
    · rintro _ (⟨hx | ⟨z, hz, rfl⟩, hxb⟩ | ⟨z, hz, rfl⟩)
      · exact Or.inl hx
      · rcases hLb hz with hzb | hze
        · exact absurd (mem_image_of_mem ψ hzb) hxb
        · exact Or.inr (hends z hze).2.1
      · exact Or.inr (mem_image_of_mem ψ hz.1)
    · rintro _ (hx | ⟨z, hz, rfl⟩)
      · exact Or.inl ⟨Or.inl hx, disjoint_left.1 hO hx⟩
      · rcases hL'b hz with hzb | hze
        · exact Or.inr (mem_image_of_mem ψ ⟨hz, hzb⟩)
        · exact Or.inl ⟨Or.inr (hends z hze).1, (hends z hze).2.2⟩
  rwa [himg] at hiso

namespace DoubleCell.CellMap

variable [CompactSpace S] {F E : Type*} {T : Surface.IdealTriangulation {x : S // x ∉ M} F E}
  {W : DoubleCell T} (Φ : W.CellMap)

/-- The closed upper and lower half discs are compact. -/
theorem isCompact_half (ε : ℝ) : IsCompact {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ ε * z.im} :=
  (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    ((isClosed_le continuous_norm continuous_const).inter
      (isClosed_le continuous_const (continuous_const.mul Complex.continuous_im)))
    fun _ hz => mem_closedBall_zero_iff.2 hz.1

omit [T2Space S] [CompactSpace S] in
/-- The point of the diameter over a parameter of the common interval. -/
theorem exists_diameter {t : ℝ} (ht : t ∈ Icc W.D.a W.D.b) :
    ∃ x : ℝ, x ∈ Icc (-1 : ℝ) 1 ∧ Φ.P x = sideArc W.D.k t ∧
      Φ.N x = sideArc W.D'.k (1 - t) ∧ (t ∈ Ioo W.D.a W.D.b ↔ x ∈ Ioo (-1 : ℝ) 1) := by
  have hd : 0 < W.D.b - W.D.a := sub_pos.2 W.D.lt
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x * (W.D.b - W.D.a) = 2 * t - W.D.a - W.D.b :=
    ⟨_, div_mul_cancel₀ _ hd.ne'⟩
  have ht' : (W.D.a * (1 - x) + W.D.b * (1 + x)) / 2 = t := by linarith
  have hxI : x ∈ Icc (-1 : ℝ) 1 :=
    ⟨le_of_mul_le_mul_right (by linarith [ht.1]) hd, le_of_mul_le_mul_right (by linarith [ht.2]) hd⟩
  refine ⟨x, hxI, by rw [Φ.P_diameter x hxI, ht'], by rw [Φ.N_diameter x hxI, ht'], ?_⟩
  refine ⟨fun h => ⟨lt_of_mul_lt_mul_right (by linarith [h.1]) hd.le,
    lt_of_mul_lt_mul_right (by linarith [h.2]) hd.le⟩, fun h => ?_⟩
  have h1 := mul_lt_mul_of_pos_right h.1 hd
  have h2 := mul_lt_mul_of_pos_right h.2 hd
  exact ⟨by linarith, by linarith⟩

omit [T2Space S] [CompactSpace S] in
/-- The two halves meet on the diameter. -/
theorem exists_eq_diameter {z : ℂ} (hz : ‖z‖ ≤ 1) (hzi : z.im = 0) :
    ∃ t ∈ Icc W.D.a W.D.b, Φ.P z = sideArc W.D.k t ∧ Φ.N z = sideArc W.D'.k (1 - t) := by
  have hx : z.re ∈ Icc (-1 : ℝ) 1 := abs_le.1 ((Complex.abs_re_le_norm z).trans hz)
  rw [show z = (z.re : ℂ) from Complex.ext rfl hzi]
  refine ⟨_, ?_, Φ.P_diameter _ hx, Φ.N_diameter _ hx⟩
  have := mul_le_mul_of_nonneg_right W.D.lt.le (sub_nonneg.2 hx.2)
  have := mul_le_mul_of_nonneg_right W.D.lt.le (neg_le_iff_add_nonneg'.1 hx.1)
  constructor <;> linarith

omit [T2Space S] [CompactSpace S] in
/-- The parameter of an inner point of the diameter is an inner parameter. -/
theorem param_mem_Ioo {z : ℂ} (hz : ‖z‖ < 1) :
    (W.D.a * (1 - z.re) + W.D.b * (1 + z.re)) / 2 ∈ Ioo W.D.a W.D.b := by
  obtain ⟨h1, h2⟩ := abs_lt.1 ((Complex.abs_re_le_norm z).trans_lt hz)
  have := mul_lt_mul_of_pos_right W.D.lt (sub_pos.2 h2)
  have := mul_lt_mul_of_pos_right W.D.lt (neg_lt_iff_pos_add'.1 h1)
  constructor <;> linarith

omit [T2Space S] [CompactSpace S] in
/-- In the upper half the form of the first segment vanishes exactly on the circle. -/
theorem form_P_pos_iff {z : ℂ} (hz : z ∈ {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ 1 * z.im}) :
    0 < W.D.form (Φ.P z) ↔ ‖z‖ < 1 := by
  obtain ⟨hn, hi⟩ := hz
  rw [one_mul] at hi
  refine ⟨fun h => lt_of_le_of_ne hn fun e => h.ne' (W.D.form_eq_zero (Φ.P_circle z e hi)),
    fun h => ?_⟩
  rcases eq_or_lt_of_le hi with h0 | h0
  · rw [show z = (z.re : ℂ) from Complex.ext rfl h0.symm,
      Φ.P_diameter _ (abs_le.1 ((Complex.abs_re_le_norm z).trans hn))]
    exact W.D.form_pos (param_mem_Ioo h)
  · have h' := Φ.P_interior z h h0
    rw [W.D.interior_region] at h'
    exact h'.2

omit [T2Space S] [CompactSpace S] in
/-- In the lower half the form of the second segment vanishes exactly on the circle. -/
theorem form_N_pos_iff {z : ℂ} (hz : z ∈ {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ (-1) * z.im}) :
    0 < W.D'.form (Φ.N z) ↔ ‖z‖ < 1 := by
  obtain ⟨hn, hi⟩ := hz
  have hi' : z.im ≤ 0 := by linarith
  refine ⟨fun h => lt_of_le_of_ne hn fun e => h.ne' (W.D'.form_eq_zero (Φ.N_circle z e hi')),
    fun h => ?_⟩
  rcases eq_or_lt_of_le hi' with h0 | h0
  · rw [show z = (z.re : ℂ) from Complex.ext rfl h0,
      Φ.N_diameter _ (abs_le.1 ((Complex.abs_re_le_norm z).trans hn))]
    have ht := param_mem_Ioo (W := W) h
    exact W.D'.form_pos ⟨by linarith [W.left_eq, ht.2], by linarith [W.right_eq, ht.1]⟩
  · have h' := Φ.N_interior z h h0
    rw [W.D'.interior_region] at h'
    exact h'.2

omit [T2Space S] [CompactSpace S] in
/-- The image of a part of the first segment. -/
theorem image_inter_preimage_P {A : Set ℂ} (hA : A ⊆ W.D.region) :
    Φ.ψ '' ({z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ 1 * z.im} ∩ Φ.P ⁻¹' A) = discMap T W.f '' A := by
  ext x
  constructor
  · rintro ⟨z, ⟨⟨hz, hi⟩, hzA⟩, rfl⟩
    exact ⟨Φ.P z, hzA, (Φ.eq_P z hz (by linarith)).symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨z, hz, rfl⟩ : w ∈ Φ.P '' {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ 1 * z.im} := Φ.image_P ▸ hA hw
    exact ⟨z, ⟨hz, hw⟩, Φ.eq_P z hz.1 (by linarith [hz.2])⟩

omit [T2Space S] [CompactSpace S] in
/-- The image of a part of the second segment. -/
theorem image_inter_preimage_N {A : Set ℂ} (hA : A ⊆ W.D'.region) :
    Φ.ψ '' ({z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ (-1) * z.im} ∩ Φ.N ⁻¹' A) = discMap T W.g '' A := by
  ext x
  constructor
  · rintro ⟨z, ⟨⟨hz, hi⟩, hzA⟩, rfl⟩
    exact ⟨Φ.N z, hzA, (Φ.eq_N z hz (by linarith)).symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨z, hz, rfl⟩ : w ∈ Φ.N '' {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ (-1) * z.im} := Φ.image_N ▸ hA hw
    exact ⟨z, ⟨hz, hw⟩, Φ.eq_N z hz.1 (by linarith [hz.2])⟩

/-- **Pushing a crosscut into the second segment.**  A crosscut of the double cell with ends in
the lower half, beside a set off the open cell, is replaced by an arc of the second segment with
the same ends. -/
theorem ambientIsotopic_push (hM : M.Finite) {O : Set S} (hO : Disjoint O W.openCell)
    {A₁ A₂ A : Set ℂ} {p q : ℂ} (hA₁ : A₁ ⊆ W.D.region) (hA₂ : A₂ ⊆ W.D'.region)
    (hL : Jordan.IsArc ({z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ 1 * z.im} ∩ Φ.P ⁻¹' A₁ ∪
      {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ (-1) * z.im} ∩ Φ.N ⁻¹' A₂) p q)
    (hLb : {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ 1 * z.im} ∩ Φ.P ⁻¹' A₁ ∪
      {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ (-1) * z.im} ∩ Φ.N ⁻¹' A₂ ⊆ ball (0 : ℂ) 1 ∪ {p, q})
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpi : p.im ≤ 0) (hqi : q.im ≤ 0)
    (hA : Jordan.IsArc A (Φ.N p) (Φ.N q)) (hAr : A ⊆ W.D'.region)
    (hAi : A \ {Φ.N p, Φ.N q} ⊆ interior W.D'.region) :
    AmbientIsotopic M (O ∪ (discMap T W.f '' A₁ ∪ discMap T W.g '' A₂))
      (O ∪ discMap T W.g '' A) := by
  have hpH : p ∈ {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ (-1) * z.im} := ⟨hp.le, by linarith⟩
  have hqH : q ∈ {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ (-1) * z.im} := ⟨hq.le, by linarith⟩
  have hL' : Jordan.IsArc ({z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ (-1) * z.im} ∩ Φ.N ⁻¹' A) p q :=
    hA.inter_preimage (isCompact_half _) Φ.continuousOn_N Φ.injOn_N
      (Φ.image_N.symm ▸ hAr) hpH hqH rfl rfl
  have hL'b : {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ (-1) * z.im} ∩ Φ.N ⁻¹' A ⊆ ball (0 : ℂ) 1 ∪ {p, q} := by
    rintro z ⟨hz, hzA⟩
    by_cases he : Φ.N z ∈ ({Φ.N p, Φ.N q} : Set ℂ)
    · exact Or.inr (he.imp (Φ.injOn_N hz hpH) fun e => Φ.injOn_N hz hqH e)
    · have h := hAi ⟨hzA, he⟩
      rw [W.D'.interior_region] at h
      exact Or.inl (mem_ball_zero_iff.2 ((Φ.form_N_pos_iff hz).1 h.2))
  have hiso := ambientIsotopic_union_of_crosscuts (M := M) Φ.continuousOn Φ.injOn
    (Φ.image_ball ▸ W.isOpen_openCell hM) Φ.disjoint_sphere
    (Φ.image_ball ▸ W.disjoint_openCell hM) (Φ.image_ball.symm ▸ hO) hL hL' hp hq hLb hL'b
  rwa [image_union, Φ.image_inter_preimage_P hA₁, Φ.image_inter_preimage_N hA₂,
    Φ.image_inter_preimage_N hAr] at hiso

end DoubleCell.CellMap

end MarkedSurface
