/-
What one sees from a point of a diagram.
-/
import Canon.Lemmas.Skein.Spider.Drawing.Charts
import Canon.Lemmas.Skein.Spider.Drawing.Strands
import Canon.Lemmas.Topology.StarGerm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# The edges and faces around a point of a diagram

Near a vertex a diagram in the lower half plane consists of its legs, and near another point of a
strand it consists of two rays. Along them one sees edges, and between them one sees faces.

## Main results

* `Skein.WebDrawing.Numbers.IsGraph.seesComponents_point`: the edges and faces at a vertex.
* `Skein.WebDrawing.Numbers.eventually_face_eq`: the face around a vertex without legs.
* `Skein.WebDrawing.Numbers.IsGraph.seesComponents_strand`: the edge and the faces at a point of a
  strand.
-/

open Set Topology Filter Complex

namespace Skein.WebDrawing.Numbers

variable {W : Numbers} {V : Set ℕ}

/-! ### Rays with given slopes -/

/-- The angle of the ray that goes up and moves to the right by `s` for each unit of height. -/
noncomputable def slopeAngle (s : ℝ) : ℝ := Real.pi / 2 - Real.arctan s

/-- The points of a ray that goes up. -/
theorem add_mul_exp_slopeAngle (z : ℂ) (r s : ℝ) : z + r * exp (slopeAngle s * I) =
    ⟨z.re + r * Real.cos (Real.arctan s) * s, z.im + r * Real.cos (Real.arctan s)⟩ := by
  have h : Real.sin (Real.arctan s) = Real.cos (Real.arctan s) * s := by
    rw [Real.sin_arctan, Real.cos_arctan, one_div_mul_eq_div]
  refine Complex.ext ?_ ?_
  · rw [add_re, re_ofReal_mul, exp_ofReal_mul_I_re, slopeAngle, Real.cos_pi_div_two_sub, h,
      mul_assoc]
  · rw [add_im, im_ofReal_mul, exp_ofReal_mul_I_im, slopeAngle, Real.sin_pi_div_two_sub]

/-- The points of a ray that goes down. -/
theorem add_mul_exp_slopeAngle_sub_pi (z : ℂ) (r s : ℝ) :
    z + r * exp ((slopeAngle s - Real.pi : ℝ) * I) =
      ⟨z.re - r * Real.cos (Real.arctan s) * s, z.im - r * Real.cos (Real.arctan s)⟩ := by
  have h := add_mul_exp_slopeAngle z (-r) s
  rw [ofReal_sub, sub_mul, exp_sub, exp_pi_mul_I, div_neg, div_one, mul_neg, ← neg_mul,
    ← ofReal_neg, h]
  refine Complex.ext ?_ ?_ <;> simp only <;> ring

/-- Steeper rays to the right have smaller angles. -/
theorem slopeAngle_strictAnti : StrictAnti slopeAngle := fun _ _ h =>
  sub_lt_sub_left (Real.arctan_strictMono h) _

/-- Rays that go up have angles between zero and half a turn. -/
theorem slopeAngle_mem (s : ℝ) : slopeAngle s ∈ Ioo 0 Real.pi :=
  ⟨sub_pos.2 (Real.arctan_lt_pi_div_two s), by
    have := Real.neg_pi_div_two_lt_arctan s
    unfold slopeAngle
    linarith⟩

/-- Full turns do not change a direction. -/
theorem exp_sub_mul_two_pi (a : ℝ) (q : ℤ) :
    exp ((a - q * (2 * Real.pi) : ℝ) * I) = exp (a * I) :=
  exp_eq_exp_iff_exists_int.2 ⟨-q, by push_cast; ring⟩

/-! ### Vertices and faces -/

/-- Near a vertex there is no other vertex. -/
theorem eventually_eq_of_mem_nodes (j : ℕ) :
    ∀ᶠ w in 𝓝 (W.point j), w ∈ W.nodes V → w = W.point j := by
  have him : (W.point j).im = W.height j + 1 := rfl
  have h₁ := continuous_im.continuousAt.eventually_const_lt
    (by linarith : W.height j - 1 < (W.point j).im)
  have h₂ := continuous_im.continuousAt.eventually_lt_const
    (by linarith : (W.point j).im < W.height j + 3)
  filter_upwards [h₁, h₂] with w h₁ h₂
  rintro ⟨l, -, -, rfl⟩
  have e₁ : W.height j < W.height (l + 1) := by
    rw [height_succ]
    simp only [point] at h₁
    linarith
  have e₂ : W.height l < W.height (j + 1) := by
    rw [height_succ]
    simp only [point] at h₂
    linarith
  have e₁ := height_lt_height.1 e₁
  have e₂ := height_lt_height.1 e₂
  rw [show l = j by omega]

/-- Beside the height of a piece there is no vertex. -/
theorem notMem_nodes {j : ℕ} {z : ℂ} (h : W.height j + 1 < z.im)
    (h' : z.im < W.height (j + 1) + 1) : z ∉ W.nodes V := by
  rintro ⟨l, -, -, rfl⟩
  simp only [point] at h h'
  have h₁ := height_lt_height.1 (lt_of_add_lt_add_right h)
  have h₂ := height_lt_height.1 (lt_of_add_lt_add_right h')
  omega

/-- The face of a point in a region. -/
theorem face_eq_face_gap {L i : ℕ} {z : ℂ} (hL : L ≤ W.length) (hz : z ∈ W.outside)
    (h : z ∈ W.region L i) : W.face z = W.face (W.gap L i) :=
  face_eq ((gap_mem_face_iff hL hz h).2 (mem_connectedComponentIn hz))

/-- The faces on the left of a piece go on. -/
theorem face_gap_succ {j i : ℕ} (hj : j < W.length) (hi : i ≤ W.left j) :
    W.face (W.gap (j + 1) i) = W.face (W.gap j i) := by
  have hw := W.width_eq j hj
  have hw' := W.width_succ j hj
  have h := (isColouring_face (W := W) (p := W.gap j i) j hj).1 i hi
  refine (face_eq ?_).symm
  have h₁ : W.colour (W.face (W.gap j i)) j i = true := by
    rw [colour_eq_true_iff, min_eq_left (by omega)]
    exact mem_connectedComponentIn (gap_mem hj.le i)
  rw [← h, colour_eq_true_iff, min_eq_left (by omega)] at h₁
  exact h₁

/-- **Around a vertex without legs** there is one face. -/
theorem eventually_face_eq {j : ℕ} (hj : j < W.length) (hl : W.lower j = 0) (hu : W.upper j = 0) :
    ∀ᶠ z in 𝓝[≠] W.point j, z ∈ W.outside ∧ W.face z = W.face (W.gap j (W.left j)) := by
  have hR : W.point j ∉ W.regions fun L i => W.face (W.gap L i) ≠ W.face (W.gap j (W.left j)) := by
    rw [mem_regions_iff]
    rintro ⟨L, -, i, hi, hne, h⟩
    have h₁ : W.height j + 1 - W.height L ≤ 1 := h.2.1
    have h₂ : L = 0 ∨ W.height L ≤ W.height (j + 1) := h.1.imp_right fun h => by
      rw [height_succ]
      simp only [point] at h
      linarith
    have h₁ := height_le_height.1 (show W.height j ≤ W.height L by linarith)
    rw [height_le_height] at h₂
    obtain rfl | rfl : L = j ∨ L = j + 1 := by omega
    · rw [point_mem_region_iff hj hi, hl] at h
      exact hne (by rw [show i = W.left L by omega])
    · rw [point_mem_region_succ_iff hj hi, hu] at h
      rw [show i = W.left j by omega] at hne
      exact hne (face_gap_succ hj le_rfl)
  have h0 : (W.point j).im < 0 := by
    have h : W.height (j + 1) ≤ W.height W.length := height_le_height.2 hj
    rw [height_succ, height_length] at h
    simp only [point]
    linarith
  filter_upwards [nhdsWithin_le_nhds (eventually_point hj),
    nhdsWithin_le_nhds (continuous_im.continuousAt.eventually_lt_const h0),
    nhdsWithin_le_nhds ((isClosed_regions _).isOpen_compl.mem_nhds hR), self_mem_nhdsWithin]
    with z h₁ h₂ h₃ h₄
  have hz : z ∈ W.outside := ⟨h₂.le, fun h => h₄ (by simpa [hl, hu] using h₁.1 h)⟩
  obtain ⟨L, hL, i, hi, h⟩ := exists_region h₂.le
  refine ⟨hz, (face_eq_face_gap hL hz h).trans ?_⟩
  by_contra hne
  exact h₃ (mem_regions_iff.2 ⟨L, hL, i, hi, hne, h⟩)

/-! ### Vertices -/

/-- The angles of the `n` legs of a vertex, from the left to the right. -/
noncomputable def legAngle (n i : ℕ) : ℝ := slopeAngle (i - (n - 1) / 2)

/-- Near a vertex the drawing consists of its legs. -/
theorem isStarGerm_point {j : ℕ} (hj : j < W.length) (hl : W.lower j = 0) (hu : 0 < W.upper j) :
    IsStarGerm W.drawing (W.point j) (W.upper j) (rayAngle (W.upper j) (legAngle (W.upper j))) := by
  refine isStarGerm_rayAngle hu (fun i _ => slopeAngle_strictAnti (by push_cast; linarith)) ?_ ?_
  · have h₁ := (slopeAngle_mem ((0 : ℕ) - ((W.upper j : ℝ) - 1) / 2)).2
    have h₂ := (slopeAngle_mem ((W.upper j - 1 : ℕ) - ((W.upper j : ℝ) - 1) / 2)).1
    unfold legAngle
    linarith [Real.pi_pos]
  filter_upwards [eventually_point hj] with w hw
  rw [hw]
  simp only [hl, Nat.not_lt_zero, false_and, exists_false, and_false, false_or, Nat.cast_zero,
    zero_add]
  refine or_congr_right' fun hne => ⟨?_, ?_⟩
  · rintro ⟨h, i, hi, e⟩
    have h : (W.point j).im < w.im := h.lt_of_ne fun h' =>
      hne (Complex.ext (by rw [e, h', sub_self, zero_mul, add_zero]) h'.symm)
    have hc := Real.cos_arctan_pos (i - ((W.upper j : ℝ) - 1) / 2)
    refine ⟨i, hi, (w.im - (W.point j).im) / Real.cos (Real.arctan (i - ((W.upper j : ℝ) - 1) / 2)),
      div_pos (sub_pos.2 h) hc, ?_⟩
    rw [legAngle, add_mul_exp_slopeAngle, div_mul_cancel₀ _ hc.ne']
    exact Complex.ext e (by simp)
  · rintro ⟨i, hi, r, hr, rfl⟩
    rw [legAngle, add_mul_exp_slopeAngle]
    have hc := mul_pos hr (Real.cos_arctan_pos (i - ((W.upper j : ℝ) - 1) / 2))
    exact ⟨by simp only; linarith, i, hi, by simp only; ring⟩

/-- **The edges and faces at a vertex.** -/
theorem IsGraph.seesComponents_point (hW : W.IsGraph V) {j : ℕ} (hj : j < W.length) (hV : j ∈ V)
    (hu : 0 < W.upper j) : SeesComponents (W.drawing \ W.nodes V) W.outside (W.point j)
      (rayAngle (W.upper j) (legAngle (W.upper j)))
      (fun i => W.component V (j + 1, W.left j + (i % W.upper j).toNat))
      fun i => W.face (W.gap (j + 1) (W.left j + ((i + 1) % W.upper j).toNat)) := by
  have hl : W.lower j = 0 := (hW j hj).elim (fun h => h.2) fun h => absurd hV h.1
  have hw' := W.width_succ j hj
  have hstar := isStarGerm_point hj hl hu
  have hh : W.height (j + 1) = W.height j + 2 := height_succ j
  have h0 : W.height j + 2 ≤ 0 := by
    rw [← hh, ← height_length (W := W)]
    exact height_le_height.2 hj
  have him : (W.point j).im = W.height j + 1 := rfl
  have hre : (W.point j).re = W.left j + ((W.upper j : ℝ) - 1) / 2 := by
    rw [point, place_left, hl, Nat.cast_zero, zero_add]
  -- the strands near the vertex
  have hstrand {k : ℕ} (hk : k < W.upper j) {y : ℝ} (hy : y ≤ 1) :
      W.strand (j + 1) (W.left j + k) (y - 1) =
        (W.point j).re + y * (k - ((W.upper j : ℝ) - 1) / 2) := by
    rw [strand, strand_of_nonpos (by linarith), Nat.add_sub_cancel, up,
      merge_of_le (by omega) (by omega), place_left, hl, hre]
    push_cast
    ring
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r < 1 := Ioo_mem_nhdsGT one_pos
  have hcos {r : ℝ} (hr : 0 < r ∧ r < 1) (s : ℝ) : 0 < r * Real.cos (Real.arctan s) ∧
      r * Real.cos (Real.arctan s) < 1 :=
    ⟨mul_pos hr.1 (Real.cos_arctan_pos s),
      (mul_le_of_le_one_right hr.1.le (Real.cos_le_one _)).trans_lt hr.2⟩
  have hnear : ∀ᶠ w in 𝓝 (W.point j), w.im < 0 :=
    continuous_im.continuousAt.eventually_lt_const (by linarith)
  refine hstar.seesComponents ?_ ?_ (fun i => Eventually.frequently ?_) fun i => ?_
  · filter_upwards [nhdsWithin_le_nhds (eventually_eq_of_mem_nodes (V := V) j), self_mem_nhdsWithin]
      with w hw hne
    exact ⟨fun h => h.1, fun h => ⟨h, fun h' => hne (hw h')⟩⟩
  · filter_upwards [nhdsWithin_le_nhds hnear] with w hw
    exact ⟨fun h => h.2, fun h => ⟨hw.le, h⟩⟩
  · obtain ⟨k, hk, q, rfl⟩ := exists_eq_natCast_add_mul hu i
    filter_upwards [hsmall] with r hr
    have hy := hcos hr (k - ((W.upper j : ℝ) - 1) / 2)
    rw [rayAngle_add_mul hk, exp_sub_mul_two_pi, legAngle, add_mul_exp_slopeAngle,
      Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
    have hi : W.left j + k < W.width (j + 1) := by omega
    refine (connectedComponentIn_eq (hW.mem_component (x := (j + 1, W.left j + k)) ⟨hj, hi⟩
      ((mem_strandSet_iff hi).2 ⟨?_, ?_, ?_, ?_⟩) (notMem_nodes (j := j) ?_ ?_))).symm
    · simp only
      linarith
    · simp only
      linarith
    · simp only
      linarith
    · simp only
      rw [show (W.point j).im + r * Real.cos (Real.arctan (k - ((W.upper j : ℝ) - 1) / 2)) -
        W.height (j + 1) = r * Real.cos (Real.arctan (k - ((W.upper j : ℝ) - 1) / 2)) - 1 by
          rw [him, hh]; ring, hstrand hk hy.2.le]
    · simp only
      linarith
    · simp only
      linarith
  · obtain ⟨k, hk, q, rfl⟩ := exists_eq_natCast_add_mul hu i
    -- a direction between two legs has no points of the drawing
    have key {t : ℝ} (ht : t ∈ Ioo
        (rayAngle (W.upper j) (legAngle (W.upper j)) (k + W.upper j * q + 1))
        (rayAngle (W.upper j) (legAngle (W.upper j)) (k + W.upper j * q))) :
        ∀ᶠ r : ℝ in 𝓝[>] 0, W.point j + r * exp (t * I) ∉ W.drawing := by
      filter_upwards [hstar.eventually_iff] with r hr
      rw [hr t]
      rintro ⟨l, rfl⟩
      have h₁ := hstar.strictAnti.lt_iff_gt.1 ht.1
      have h₂ := hstar.strictAnti.lt_iff_gt.1 ht.2
      omega
    rw [rayAngle_add_mul hk] at key ⊢
    rcases (Nat.succ_le_of_lt hk).eq_or_lt with h | h
    · -- below the vertex
      have e : (k + W.upper j * q + 1 : ℤ) = (0 : ℕ) + W.upper j * (q + 1) := by
        rw [mul_add]
        omega
      rw [e, rayAngle_add_mul hu] at key ⊢
      rw [Int.add_mul_emod_self_left, Nat.cast_zero, Int.zero_emod, Int.toNat_zero, add_zero,
        face_gap_succ hj le_rfl]
      have h₁ := slopeAngle_mem ((0 : ℕ) - ((W.upper j : ℝ) - 1) / 2)
      have h₂ := slopeAngle_mem (k - ((W.upper j : ℝ) - 1) / 2)
      have ht : -(Real.pi / 2) - q * (2 * Real.pi) ∈ Ioo (legAngle (W.upper j) 0 -
          ((q + 1 : ℤ) : ℝ) * (2 * Real.pi)) (legAngle (W.upper j) k - q * (2 * Real.pi)) := by
        unfold legAngle
        push_cast at h₁ ⊢
        constructor
        · linarith [h₁.2, Real.pi_pos]
        · linarith [h₂.1, Real.pi_pos]
      refine ⟨_, ht, Eventually.frequently ?_⟩
      have hn : (0 : ℝ) < 1 / W.upper j := by positivity
      filter_upwards [key ht, hsmall, Ioo_mem_nhdsGT hn] with r hr hr' hrn
      have hrn : r * W.upper j < 1 := (lt_div_iff₀ (by positivity)).1 hrn.2
      have he : W.point j + r * exp ((-(Real.pi / 2) - q * (2 * Real.pi) : ℝ) * I) =
          ⟨(W.point j).re, (W.point j).im - r⟩ := by
        rw [exp_sub_mul_two_pi]
        refine Complex.ext ?_ ?_
        · rw [add_re, re_ofReal_mul, exp_ofReal_mul_I_re, Real.cos_neg, Real.cos_pi_div_two,
            mul_zero, add_zero]
        · rw [add_im, im_ofReal_mul, exp_ofReal_mul_I_im, Real.sin_neg, Real.sin_pi_div_two]
          ring
      rw [he] at hr ⊢
      refine face_eq_face_gap hj.le ⟨?_, hr⟩ ⟨.inr ?_, ?_, fun l hl' => ?_, fun l hlw hl' => ?_⟩
      · change (W.point j).im - r ≤ 0
        linarith
      · simp only
        linarith
      · simp only
        linarith
      · have hl' : (l : ℝ) + 1 ≤ W.left j := by exact_mod_cast hl'
        have hup : (1 : ℝ) ≤ W.upper j := by exact_mod_cast hu
        simp only
        rw [strand_of_nonneg (by linarith), low, place_merge_of_lt (by assumption), hre]
        linarith
      · have hl'' : (W.left j : ℝ) ≤ l := by exact_mod_cast hl'
        simp only
        rw [strand_of_nonneg (by linarith), low, place_merge_of_le (by omega), hre, hl, him]
        push_cast
        linarith
    · -- between two legs
      have e : (k + W.upper j * q + 1 : ℤ) = (k + 1 : ℕ) + W.upper j * q := by
        push_cast
        ring
      rw [e, rayAngle_add_mul h] at key ⊢
      have ht : slopeAngle (k + 1 / 2 - ((W.upper j : ℝ) - 1) / 2) - q * (2 * Real.pi) ∈
          Ioo (legAngle (W.upper j) (k + 1) - q * (2 * Real.pi))
            (legAngle (W.upper j) k - q * (2 * Real.pi)) := by
        unfold legAngle
        push_cast
        exact ⟨sub_lt_sub_right (slopeAngle_strictAnti (by linarith)) _,
          sub_lt_sub_right (slopeAngle_strictAnti (by linarith)) _⟩
      refine ⟨_, ht, Eventually.frequently ?_⟩
      filter_upwards [key ht, hsmall] with r hr hr'
      have hy := hcos hr' (k + 1 / 2 - ((W.upper j : ℝ) - 1) / 2)
      rw [exp_sub_mul_two_pi, add_mul_exp_slopeAngle] at hr ⊢
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
      set y := r * Real.cos (Real.arctan (k + 1 / 2 - ((W.upper j : ℝ) - 1) / 2)) with hy'
      have e₁ : (W.point j).im + y - W.height (j + 1) = y - 1 := by
        rw [him, hh]
        ring
      have hmono : Monotone fun i => W.strand (j + 1) i (y - 1) :=
        strand_mono (W.low_mono (j + 1)) (W.up_mono j) (by linarith) (by linarith)
      refine face_eq_face_gap hj ⟨?_, hr⟩ ⟨.inr ?_, ?_, fun l hl' => ?_, fun l hlw hl' => ?_⟩
      · change (W.point j).im + y ≤ 0
        linarith
      · simp only
        linarith
      · simp only
        linarith
      · simp only
        rw [e₁]
        refine (hmono (show l ≤ W.left j + k by omega)).trans ?_
        beta_reduce
        rw [hstrand hk hy.2.le]
        nlinarith [hy.1]
      · simp only
        rw [e₁]
        refine le_trans ?_ (hmono (show W.left j + (k + 1) ≤ l by omega))
        beta_reduce
        rw [hstrand h hy.2.le]
        push_cast
        nlinarith [hy.1]

/-! ### Points of strands -/

/-- Two opposite rays. -/
theorem isStarGerm_line {G : Set ℂ} {z : ℂ} {s : ℝ}
    (hG : ∀ᶠ w in 𝓝 z, w ∈ G ↔ w.re = z.re + (w.im - z.im) * s) :
    IsStarGerm G z 2 fun i => slopeAngle s - i * Real.pi := by
  have e : (fun i : ℤ => slopeAngle s - i * Real.pi) =
      rayAngle 2 fun i => slopeAngle s - i * Real.pi := by
    funext i
    obtain ⟨k, hk, q, rfl⟩ := exists_eq_natCast_add_mul two_pos i
    rw [rayAngle_add_mul hk]
    push_cast
    ring
  have hc := Real.cos_arctan_pos s
  rw [e]
  refine isStarGerm_rayAngle two_pos (fun i _ => ?_) ?_ ?_
  · push_cast
    linarith [Real.pi_pos]
  · push_cast
    linarith [Real.pi_pos]
  filter_upwards [hG] with w hw
  rw [hw]
  constructor
  · intro h
    rcases lt_trichotomy w.im z.im with hlt | heq | hgt
    · refine .inr ⟨1, one_lt_two, (z.im - w.im) / Real.cos (Real.arctan s),
        div_pos (sub_pos.2 hlt) hc, ?_⟩
      rw [Nat.cast_one, one_mul, add_mul_exp_slopeAngle_sub_pi, div_mul_cancel₀ _ hc.ne']
      exact Complex.ext (by simp only [h]; ring) (by simp)
    · exact .inl (Complex.ext (by rw [h, heq, sub_self, zero_mul, add_zero]) heq)
    · refine .inr ⟨0, two_pos, (w.im - z.im) / Real.cos (Real.arctan s),
        div_pos (sub_pos.2 hgt) hc, ?_⟩
      rw [Nat.cast_zero, zero_mul, sub_zero, add_mul_exp_slopeAngle, div_mul_cancel₀ _ hc.ne']
      exact Complex.ext h (by simp)
  · rintro (rfl | ⟨i, hi, r, hr, rfl⟩)
    · simp
    · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · rw [Nat.cast_zero, zero_mul, sub_zero, add_mul_exp_slopeAngle]
        simp only
        ring
      · rw [Nat.cast_one, one_mul, add_mul_exp_slopeAngle_sub_pi]
        simp only
        ring

/-- A drawing has countably many points at integral heights. -/
theorem IsGraph.countable_im_eq (hW : W.IsGraph V) :
    {z | z ∈ W.drawing ∧ ∃ n : ℤ, z.im = n}.Countable := by
  refine ((countable_range W.point).union (countable_range fun x : (ℕ × ℕ) × ℤ =>
    (⟨W.strand x.1.1 x.1.2 (x.2 - W.height x.1.1), x.2⟩ : ℂ))).mono ?_
  rintro z ⟨hz, n, hn⟩
  by_cases hv : z ∈ W.nodes V
  · obtain ⟨j, -, -, rfl⟩ := hv
    exact .inl ⟨j, rfl⟩
  · obtain ⟨x, hx, h⟩ := hW.exists_strandSet ⟨hz, hv⟩
    refine .inr ⟨(x, n), Complex.ext ?_ hn.symm⟩
    rw [(re_eq_of_mem_strandSet hx.2 h).2.2, hn]

/-- **A point of a strand in general position**: when a homeomorphism carries one drawing to
another, each strand has a point at no integral height which comes from such a point. -/
theorem IsGraph.exists_mem_strandSet {W' : Numbers} (hW : W.IsGraph V) {ψ : ℂ ≃ₜ ℂ}
    (hD : ψ '' W.drawing = W'.drawing) {x : ℕ × ℕ} (hx : x ∈ W'.strandIndex) :
    ∃ z, ψ z ∈ W'.strandSet x.1 x.2 ∧ (∀ n : ℤ, z.im ≠ n) ∧ ∀ n : ℤ, (ψ z).im ≠ n := by
  let γ (t : ℝ) : ℂ := ⟨W'.strand x.1 x.2 t, W'.height x.1 + t⟩
  have hγ : Function.Injective γ := fun s t h => add_left_cancel (congrArg im h)
  have hmem {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 0) : γ t ∈ W'.strandSet x.1 x.2 := by
    have h₀ : W'.height x.1 ≤ 0 := height_length (W := W') ▸ height_le_height.2 hx.1
    rw [mem_strandSet_iff hx.2]
    simp only [γ, add_sub_cancel_left, and_true]
    exact ⟨by linarith [ht.2], ht.1.le, by linarith [ht.2]⟩
  obtain ⟨t, ht, ht'⟩ := ((hW.countable_im_eq.preimage_of_injOn
    (ψ.symm.injective.comp hγ).injOn).dense_compl ℝ).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.2 (by norm_num : (-1 : ℝ) < 0))
  refine ⟨ψ.symm (γ t), ?_, fun n hn => ht ⟨?_, n, hn⟩, fun n hn => ?_⟩
  · rw [ψ.apply_symm_apply]
    exact hmem ht'
  · rw [← ψ.injective.mem_set_image, hD, Function.comp_apply, ψ.apply_symm_apply]
    exact strandSet_subset_drawing hx (hmem ht')
  · rw [ψ.apply_symm_apply] at hn
    obtain ⟨h₁, h₂⟩ := ht'
    obtain rfl : t = (n - 2 * x.1 + 2 * W'.length : ℤ) := by
      simp only [γ, height] at hn
      push_cast
      linarith
    norm_cast at h₁ h₂
    omega

/-- **The edge and the faces at a point of a strand** at no integral height. -/
theorem IsGraph.seesComponents_strand (hW : W.IsGraph V) {x : ℕ × ℕ} (hx : x ∈ W.strandIndex)
    {z : ℂ} (hz : z ∈ W.strandSet x.1 x.2) (hz' : ∀ n : ℤ, z.im ≠ n) :
    ∃ s : ℝ, IsStarGerm W.drawing z 2 (fun i => slopeAngle s - i * Real.pi) ∧
      SeesComponents (W.drawing \ W.nodes V) W.outside z (fun i => slopeAngle s - i * Real.pi)
        (fun _ => W.component V x)
        fun i => W.face (W.gap x.1 (if Even i then x.2 + 1 else x.2)) := by
  obtain ⟨L, l⟩ := x
  obtain ⟨hL, hl⟩ := hx
  simp only at hL hl hz ⊢
  obtain ⟨h0, h₁, h₂, hre⟩ := (mem_strandSet_iff hl).1 hz
  have hint (n : ℤ) : z.im - W.height L ≠ n := fun h => hz' (n + 2 * L - 2 * W.length) (by
    rw [height] at h
    push_cast
    linarith)
  have h0 : z.im < 0 := h0.lt_of_ne fun h => hz' 0 (by simpa using h)
  have h₁ : -1 < z.im - W.height L := h₁.lt_of_ne fun h => hint (-1) (by rw [← h]; simp)
  have h₂ : z.im - W.height L < 1 := h₂.lt_of_ne fun h => hint 1 (by rw [h]; simp)
  have h₃ : z.im - W.height L ≠ 0 := fun h => hint 0 (by rw [h]; simp)
  -- the strand is straight near the point
  obtain ⟨s, hs⟩ : ∃ s : ℝ, ∀ᶠ w in 𝓝 z,
      W.strand L l (w.im - W.height L) = z.re + (w.im - z.im) * s := by
    have hc : ContinuousAt (fun w : ℂ => w.im - W.height L) z :=
      (continuous_im.sub continuous_const).continuousAt
    rcases h₃.lt_or_gt with h | h
    · refine ⟨l - W.up (L - 1) l, ?_⟩
      filter_upwards [hc.eventually_lt_const h] with w hw
      rw [hre, strand, strand_of_nonpos h.le, strand_of_nonpos (le_of_lt hw)]
      ring
    · refine ⟨W.low L l - l, ?_⟩
      filter_upwards [hc.eventually_const_lt h] with w hw
      rw [hre, strand, strand_of_nonneg h.le, strand_of_nonneg (le_of_lt hw)]
      ring
  have him : ∀ᶠ w in 𝓝 z, w.im < 0 := continuous_im.continuousAt.eventually_lt_const h0
  have hD := eventually_mem_drawing_iff hL hl hre h₁ h₂
  have hstar : IsStarGerm W.drawing z 2 fun i => slopeAngle s - i * Real.pi := by
    refine isStarGerm_line ?_
    filter_upwards [hs, hD, him] with w h₁ h₂ h₃
    rw [h₂ h₃.le, h₁]
  have hN : ∀ᶠ w in 𝓝 z, w ∉ W.nodes V := by
    refine (((finite_Iio W.length).image W.point).subset ?_).isClosed.isOpen_compl.mem_nhds ?_
    · rintro _ ⟨j, hj, -, rfl⟩
      exact ⟨j, hj, rfl⟩
    · rintro ⟨j, -, -, rfl⟩
      exact hz' (2 * j - 2 * W.length + 1) (by simp [point, height])
  have hray (t : ℝ) : Tendsto (fun r : ℝ => z + r * exp (t * I)) (𝓝[>] 0) (𝓝 z) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have : Continuous fun r : ℝ => z + r * exp (t * I) := by fun_prop
    simpa using this.tendsto 0
  refine ⟨s, hstar, hstar.seesComponents ?_ ?_ (fun i => Eventually.frequently ?_) fun i => ?_⟩
  · filter_upwards [nhdsWithin_le_nhds hN] with w hw
    exact ⟨fun h => h.1, fun h => ⟨h, hw⟩⟩
  · filter_upwards [nhdsWithin_le_nhds him] with w hw
    exact ⟨fun h => h.2, fun h => ⟨hw.le, h⟩⟩
  · have hI : ∀ᶠ w in 𝓝 z, -1 < w.im - W.height L ∧ w.im - W.height L < 1 :=
      ((continuous_im.sub continuous_const).continuousAt.eventually_const_lt h₁).and
        ((continuous_im.sub continuous_const).continuousAt.eventually_lt_const h₂)
    filter_upwards [(hray (slopeAngle s - i * Real.pi)).eventually (hN.and (him.and (hD.and hI))),
      hstar.eventually_iff] with r ⟨h₁, h₂, h₃, h₄, h₅⟩ h₆
    refine (connectedComponentIn_eq (hW.mem_component (x := (L, l)) ⟨hL, hl⟩
      ((mem_strandSet_iff hl).2 ⟨h₂.le, h₄.le, h₅.le, (h₃ h₂.le).1 ?_⟩) h₁)).symm
    exact (h₆ _).2 ⟨i, rfl⟩
  · have hsl := slopeAngle_mem s
    have ht : -(i * Real.pi) ∈ Ioo (slopeAngle s - (i + 1 : ℤ) * Real.pi)
        (slopeAngle s - i * Real.pi) := by
      push_cast
      constructor
      · linarith [hsl.2]
      · linarith [hsl.1]
    refine ⟨_, ht, Eventually.frequently ?_⟩
    have hout : ∀ᶠ r : ℝ in 𝓝[>] 0, z + r * exp ((-(i * Real.pi) : ℝ) * I) ∈ W.outside := by
      filter_upwards [(hray (-(i * Real.pi))).eventually him, hstar.eventually_iff] with r h₁ h₂
      refine ⟨le_of_lt h₁, fun h => ?_⟩
      obtain ⟨k, hk⟩ := (h₂ _).1 h
      rw [← hk] at ht
      have h₃ := hstar.strictAnti.lt_iff_gt.1 ht.1
      have h₄ := hstar.strictAnti.lt_iff_gt.1 ht.2
      omega
    have hmono := strand_strictMono (W := W) L h₁ h₂
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' i
    · -- on the right of the strand
      rw [if_pos (even_two_mul m)]
      have hη : 0 < W.strand L (l + 1) (z.im - W.height L) - z.re :=
        sub_pos.2 (hre.trans_lt (hmono l.lt_succ_self))
      filter_upwards [hout, Ioo_mem_nhdsGT hη] with r hr hr'
      have e : (-((2 * m : ℤ) * Real.pi) : ℝ) = 0 - m * (2 * Real.pi) := by push_cast; ring
      rw [e, exp_sub_mul_two_pi, ofReal_zero, zero_mul, exp_zero, mul_one] at hr ⊢
      refine face_eq_face_gap hL hr ⟨.inr ?_, ?_, fun k hk => ?_, fun k _ hk => ?_⟩
      · simpa using h₁.le
      · simpa using h₂.le
      · have := hmono.monotone (Nat.lt_succ_iff.1 hk)
        simp only [add_im, ofReal_im, add_zero, add_re, ofReal_re]
        exact (this.trans_eq hre.symm).trans (le_add_of_nonneg_right hr'.1.le)
      · have := hmono.monotone hk
        simp only [add_im, ofReal_im, add_zero, add_re, ofReal_re]
        exact le_trans (by linarith [hr'.2]) this
    · -- on the left of the strand
      rw [if_neg (by simp)]
      obtain ⟨η, hη, hη'⟩ : ∃ η > 0, ∀ k < l, W.strand L k (z.im - W.height L) ≤ z.re - η := by
        obtain - | l := l
        · exact ⟨1, one_pos, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
        · refine ⟨z.re - W.strand L l (z.im - W.height L),
            sub_pos.2 ((hmono l.lt_succ_self).trans_eq hre.symm), fun k hk => ?_⟩
          rw [sub_sub_cancel]
          exact hmono.monotone (Nat.lt_succ_iff.1 hk)
      filter_upwards [hout, Ioo_mem_nhdsGT hη] with r hr hr'
      have e : (-((2 * m + 1 : ℤ) * Real.pi) : ℝ) = -Real.pi - m * (2 * Real.pi) := by
        push_cast
        ring
      rw [e, exp_sub_mul_two_pi, ofReal_neg, neg_mul, exp_neg_pi_mul_I, mul_neg_one,
        ← sub_eq_add_neg] at hr ⊢
      refine face_eq_face_gap hL hr ⟨.inr ?_, ?_, fun k hk => ?_, fun k _ hk => ?_⟩
      · simpa using h₁.le
      · simpa using h₂.le
      · simp only [sub_im, ofReal_im, sub_zero, sub_re, ofReal_re]
        exact (hη' k hk).trans (by linarith [hr'.2])
      · have := hmono.monotone hk
        simp only [sub_im, ofReal_im, sub_zero, sub_re, ofReal_re]
        exact le_trans (by linarith [hr'.1]) this

end Skein.WebDrawing.Numbers
