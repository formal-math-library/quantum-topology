/-
The image of a flat picture under the plane model of a crossing.
-/
import Canon.Lemmas.Skein.ChebyshevFrobenius.PlaneBand
import Canon.Lemmas.Skein.ChebyshevFrobenius.FlatPicture
import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.Pictures

/-!
# The image of a flat picture under the plane model of a crossing

The plane model of a crossing of two bands (`Skein.KCF.planeModel`) carries the region
`Skein.KCF.planeBand T` of the plane, which is a flat picture `T` in the window and the two
strips outside it, onto the picture seen through the ball together with the two bands outside
the ball.  With the other bands of the family this is the set swept out by the smoothing of the
crossing with the picture `T`.

## Main results

* `Skein.KCF.IsPlaneData.image_planeBand`: the image of `planeBand T` under the plane model,
  together with the other bands, is `Skein.KCF.smoothingSet φ b T`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.KCF

/-- Off the window, on the strip along the first line, the plane model is the first band. -/
theorem planeModel_of_lt_abs_fst {M : Type*} (φ : EuclideanSpace ℝ (Fin 3) → M)
    (b₁ b₂ : ℝ × ℝ → M) (S₁ S₂ : ℝ → ℝ) (e₁ e₂ : ℝ) {q : ℝ × ℝ} (h1 : 5 / 16 < |offHalf q.1|)
    (h2 : |offHalf q.2| ≤ 1 / 32) :
    planeModel φ b₁ b₂ S₁ S₂ e₁ e₂ q = b₁ (S₁ q.1, 32 * e₁ * offHalf q.2) := by
  unfold planeModel
  rw [if_neg fun h => absurd h.1 (not_le.2 h1), if_pos (by linarith)]

/-- Off the window, on the strip along the second line, the plane model is the second band. -/
theorem planeModel_of_lt_abs_snd {M : Type*} (φ : EuclideanSpace ℝ (Fin 3) → M)
    (b₁ b₂ : ℝ × ℝ → M) (S₁ S₂ : ℝ → ℝ) (e₁ e₂ : ℝ) {q : ℝ × ℝ} (h1 : 5 / 16 < |offHalf q.2|)
    (h2 : |offHalf q.1| ≤ 1 / 32) :
    planeModel φ b₁ b₂ S₁ S₂ e₁ e₂ q = b₂ (S₂ q.2, 32 * e₂ * offHalf q.1) := by
  unfold planeModel
  rw [if_neg fun h => absurd h.2 (not_le.2 h1), if_neg (by linarith)]

/-- The signed distance from the nearest half-integer of a point near `1/2`. -/
private theorem offHalf_half_add {a : ℝ} (ha : |a| < 1 / 2) : offHalf (1 / 2 + a) = a :=
  offHalf_eq 0 (by push_cast; ring) ha

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ}
  {b : Fin n → ℝ × ℝ → M} {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} {S₁ S₂ : ℝ → ℝ}

/-- A point of the first band which lies in the ball is a point of the upper band of the
standard crossing. -/
theorem IsPlaneData.exists_overStrip_of_mem (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂)
    {s w : ℝ} (hw : |w| ≤ 1) (hmem : b i₁ (s, w) ∈ φ '' standardBall) :
    ∃ X ∈ Icc (-3 : ℝ) 3, ∃ v ∈ Icc (-1 : ℝ) 1, ∃ k : ℤ, s = t₁ + c₁ * X + k ∧
      b i₁ (s, w) = φ (overStrip (X, v)) := by
  rcases h.crossing.exists_of_mem_ball hw hmem with ⟨-, X, hX, v, hv, k, hs, hwv⟩ | ⟨hi, -⟩
  · refine ⟨X, hX, v, hv, k, hs, ?_⟩
    rw [hs, hwv, h.crossing.bands.apply_add_int, h.crossing.upper X hX v hv]
  · exact absurd hi h.ne

/-- A point of the second band which lies in the ball is a point of the lower band of the
standard crossing. -/
theorem IsPlaneData.exists_underStrip_of_mem
    (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂) {s w : ℝ} (hw : |w| ≤ 1)
    (hmem : b i₂ (s, w) ∈ φ '' standardBall) :
    ∃ Y ∈ Icc (-3 : ℝ) 3, ∃ v ∈ Icc (-1 : ℝ) 1, ∃ k : ℤ, s = t₂ + c₂ * Y + k ∧
      b i₂ (s, w) = φ (underStrip (Y, v)) := by
  rcases h.crossing.exists_of_mem_ball hw hmem with ⟨hi, -⟩ | ⟨-, Y, hY, v, hv, k, hs, hwv⟩
  · exact absurd hi.symm h.ne
  · refine ⟨Y, hY, v, hv, k, hs, ?_⟩
    rw [hs, hwv, h.crossing.bands.apply_add_int, h.crossing.lower Y hY v hv]

/-- The square of a transverse sign is `1`. -/
private theorem mul_self_eq_one_of_abs {e : ℝ} (he : |e| = 1) : e * e = 1 := by
  rcases abs_eq (zero_le_one' ℝ) |>.1 he with rfl | rfl <;> norm_num

/-- **The image of a flat picture under the plane model.**  For a flat picture `T`, the plane
model carries the region `planeBand T` onto the picture `T` seen through the ball together with
the parts outside the ball of the two bands of the crossing; with the other bands of the family
this is the set swept out by the smoothing of the crossing with the picture `T`. -/
theorem IsPlaneData.image_planeBand (h : IsPlaneData o φ b i₁ i₂ t₁ c₁ e₁ t₂ c₂ e₂ S₁ S₂)
    {T : Set (EuclideanSpace ℝ (Fin 3))} (hT : IsFlatPicture T) :
    planeModel φ (b i₁) (b i₂) S₁ S₂ e₁ e₂ '' planeBand T ∪
        ⋃ i ∈ ({i₁, i₂}ᶜ : Set (Fin n)), band b i = smoothingSet φ b T := by
  have hc := h.crossing
  have hb := hc.bands
  have he₁ := mul_self_eq_one_of_abs hc.sign₁
  have he₂ := mul_self_eq_one_of_abs hc.sign₂
  have hwidth : ∀ {e y : ℝ}, |e| = 1 → |y| ≤ 1 / 32 → |32 * e * y| ≤ 1 := fun {e y} he hy => by
    rw [abs_mul, abs_mul, he, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
    linarith
  apply Subset.antisymm
  · rintro P (⟨q, hq, rfl⟩ | hP)
    · rcases hq with ⟨h1, h2, hmem⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · -- the window
        right
        rw [planeModel, if_pos ⟨h1, h2⟩]
        refine ⟨_, ⟨hmem, ?_⟩, rfl⟩
        rw [mem_standardBall_iff]
        have a1 : |8 * offHalf q.1| ≤ 3 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
          linarith
        have a2 : |8 * offHalf q.2| ≤ 3 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
          linarith
        exact ⟨by simpa using a1, by simpa using a2, by simp⟩
      · -- the strip along the first line
        rw [planeModel_of_lt_abs_fst _ _ _ _ _ _ _ h1 h2]
        have hw := hwidth hc.sign₁ h2
        by_cases hball : b i₁ (S₁ q.1, 32 * e₁ * offHalf q.2) ∈ φ '' standardBall
        · right
          obtain ⟨X, hX, v, hv, k, hs, hP⟩ := h.exists_overStrip_of_mem hw hball
          have hX2 : 5 / 2 < |X| := by
            by_contra hcon
            have hoff := h.isWindowParam₁.offHalf_eq_of_apply_eq (not_lt.1 hcon) hs
            rw [hoff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h1
            linarith [not_lt.1 hcon]
          have hmemB : overStrip (X, v) ∈ standardBall := overStrip_mem_standardBall ⟨hX, hv⟩
          rw [hP]
          refine ⟨_, ⟨?_, hmemB⟩, rfl⟩
          rw [hT.first _ hmemB (by rw [overStrip_apply_zero]; linarith)]
          refine ⟨?_, ?_⟩
          · rw [overStrip_apply_two]
            exact hill_of_one_le (by linarith)
          · rw [overStrip_apply_one, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
            have := abs_le.2 hv
            change |v| / 4 ≤ 1 / 4
            linarith
        · left
          exact ⟨⟨i₁, S₁ q.1, _, hw, rfl⟩, hball⟩
      · -- the strip along the second line
        rw [planeModel_of_lt_abs_snd _ _ _ _ _ _ _ h1 h2]
        have hw := hwidth hc.sign₂ h2
        by_cases hball : b i₂ (S₂ q.2, 32 * e₂ * offHalf q.1) ∈ φ '' standardBall
        · right
          obtain ⟨Y, hY, v, hv, k, hs, hP⟩ := h.exists_underStrip_of_mem hw hball
          have hY2 : 5 / 2 < |Y| := by
            by_contra hcon
            have hoff := h.isWindowParam₂.offHalf_eq_of_apply_eq (not_lt.1 hcon) hs
            rw [hoff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h1
            linarith [not_lt.1 hcon]
          have hmemB : underStrip (Y, v) ∈ standardBall := underStrip_mem_standardBall ⟨hY, hv⟩
          rw [hP]
          refine ⟨_, ⟨?_, hmemB⟩, rfl⟩
          rw [hT.second _ hmemB (by rw [underStrip_apply_one]; linarith)]
          refine ⟨?_, ?_⟩
          · rw [underStrip_apply_two, hill_of_one_le (by linarith), neg_zero]
          · rw [underStrip_apply_zero, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
            have := abs_le.2 hv
            change |v| / 4 ≤ 1 / 4
            linarith
        · left
          exact ⟨⟨i₂, S₂ q.2, _, hw, rfl⟩, hball⟩
    · -- the other bands
      left
      simp only [mem_iUnion, exists_prop] at hP
      obtain ⟨k, hk, ⟨s, u⟩, ⟨-, hu⟩, rfl⟩ := hP
      refine ⟨⟨k, s, u, abs_le.2 hu, rfl⟩, fun hmem => hk ?_⟩
      rcases hc.exists_of_mem_ball (abs_le.2 hu) hmem with ⟨hk1, -⟩ | ⟨hk2, -⟩
      · exact Or.inl hk1
      · exact Or.inr hk2
  · rintro P (⟨⟨k, σ, w, hw, rfl⟩, hball⟩ | ⟨p, ⟨hpT, hpB⟩, rfl⟩)
    · by_cases hk1 : k = i₁
      · -- a point of the first band outside the ball
        left
        rw [hk1] at hball ⊢
        obtain ⟨x, hx⟩ := h.isWindowParam₁.surjective σ
        have hwa : |e₁ * w / 32| ≤ 1 / 32 := by
          rw [abs_div, abs_mul, hc.sign₁, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
          linarith
        have hoff : offHalf (1 / 2 + e₁ * w / 32) = e₁ * w / 32 :=
          offHalf_half_add (hwa.trans_lt (by norm_num))
        have hval : 32 * e₁ * (e₁ * w / 32) = w := by
          rw [show 32 * e₁ * (e₁ * w / 32) = e₁ * e₁ * w by ring, he₁, one_mul]
        have hlt : 5 / 16 < |offHalf x| := by
          by_contra hcon
          obtain ⟨m, hm⟩ := h.isWindowParam₁.exists_apply_eq (not_lt.1 hcon)
          have hX : 8 * offHalf x ∈ Icc (-3 : ℝ) 3 := by
            have := abs_le.1 (not_lt.1 hcon)
            constructor <;> linarith
          have hv : e₁ * w ∈ Icc (-1 : ℝ) 1 := by
            apply abs_le.1
            rw [abs_mul, hc.sign₁, one_mul]
            exact hw
          apply hball
          refine ⟨overStrip (8 * offHalf x, e₁ * w), overStrip_mem_standardBall ⟨hX, hv⟩, ?_⟩
          rw [← hc.upper _ hX _ hv, ← hx, hm, hb.apply_add_int,
            show e₁ * (e₁ * w) = w by rw [← mul_assoc, he₁, one_mul]]
        refine ⟨(x, 1 / 2 + e₁ * w / 32), Or.inr (Or.inl ⟨hlt, ?_⟩), ?_⟩
        · rw [hoff]
          exact hwa
        · rw [planeModel_of_lt_abs_fst _ _ _ _ _ _ _ hlt (by rw [hoff]; exact hwa), hoff, hval, hx]
      · by_cases hk2 : k = i₂
        · -- a point of the second band outside the ball
          left
          rw [hk2] at hball ⊢
          obtain ⟨y, hy⟩ := h.isWindowParam₂.surjective σ
          have hwa : |e₂ * w / 32| ≤ 1 / 32 := by
            rw [abs_div, abs_mul, hc.sign₂, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
            linarith
          have hoff : offHalf (1 / 2 + e₂ * w / 32) = e₂ * w / 32 :=
            offHalf_half_add (hwa.trans_lt (by norm_num))
          have hval : 32 * e₂ * (e₂ * w / 32) = w := by
            rw [show 32 * e₂ * (e₂ * w / 32) = e₂ * e₂ * w by ring, he₂, one_mul]
          have hlt : 5 / 16 < |offHalf y| := by
            by_contra hcon
            obtain ⟨m, hm⟩ := h.isWindowParam₂.exists_apply_eq (not_lt.1 hcon)
            have hY : 8 * offHalf y ∈ Icc (-3 : ℝ) 3 := by
              have := abs_le.1 (not_lt.1 hcon)
              constructor <;> linarith
            have hv : e₂ * w ∈ Icc (-1 : ℝ) 1 := by
              apply abs_le.1
              rw [abs_mul, hc.sign₂, one_mul]
              exact hw
            apply hball
            refine ⟨underStrip (8 * offHalf y, e₂ * w), underStrip_mem_standardBall ⟨hY, hv⟩, ?_⟩
            rw [← hc.lower _ hY _ hv, ← hy, hm, hb.apply_add_int,
              show e₂ * (e₂ * w) = w by rw [← mul_assoc, he₂, one_mul]]
          refine ⟨(1 / 2 + e₂ * w / 32, y), Or.inr (Or.inr ⟨hlt, ?_⟩), ?_⟩
          · rw [hoff]
            exact hwa
          · rw [planeModel_of_lt_abs_snd _ _ _ _ _ _ _ hlt (by rw [hoff]; exact hwa), hoff, hval,
              hy]
        · right
          simp only [mem_iUnion, exists_prop]
          refine ⟨k, fun hk => ?_, (σ, w), ⟨mem_univ _, abs_le.1 hw⟩, rfl⟩
          rcases hk with hk | hk
          · exact hk1 hk
          · exact hk2 hk
    · -- a point of the picture in the ball
      left
      have hp2 : p 2 = 0 := hT.flat p hpT
      obtain ⟨hB0, hB1, -⟩ := (mem_standardBall_iff p).1 hpB
      by_cases hx : 5 / 2 < |p 0|
      · -- on the first band
        have hp1 : |p 1| ≤ 1 / 4 := ((hT.first p hpB (by linarith)).1 hpT).2
        have hX : p 0 ∈ Icc (-3 : ℝ) 3 := abs_le.1 hB0
        have hv : 4 * p 1 ∈ Icc (-1 : ℝ) 1 := by
          have := abs_le.1 hp1
          constructor <;> linarith
        have hpe : p = overStrip (p 0, 4 * p 1) := by
          ext k
          fin_cases k
          · simp
          · simp
          · simp [hp2, hill_of_one_le (show 1 ≤ |p 0| by linarith)]
        obtain ⟨x, hx'⟩ := h.isWindowParam₁.surjective (t₁ + c₁ * p 0)
        have hwa : |p 1 / 8| ≤ 1 / 32 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
          linarith
        have hoff : offHalf (1 / 2 + p 1 / 8) = p 1 / 8 :=
          offHalf_half_add (hwa.trans_lt (by norm_num))
        have hlt : 5 / 16 < |offHalf x| := by
          by_contra hcon
          obtain ⟨m, hm⟩ := h.isWindowParam₁.exists_apply_eq (not_lt.1 hcon)
          have hX' : 8 * offHalf x ∈ Icc (-3 : ℝ) 3 := by
            have := abs_le.1 (not_lt.1 hcon)
            constructor <;> linarith
          have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
          have heq : φ (overStrip (p 0, 0)) = φ (overStrip (8 * offHalf x, 0)) := by
            rw [← hc.upper _ hX _ h0, ← hc.upper _ hX' _ h0, ← hx', hm, hb.apply_add_int]
          have hinj := hc.ball.2.2 (overStrip_mem_standardBall ⟨hX, h0⟩)
            (overStrip_mem_standardBall ⟨hX', h0⟩) heq
          have h00 := congrFun (congrArg (fun f : EuclideanSpace ℝ (Fin 3) => (f : Fin 3 → ℝ))
            hinj) 0
          simp only [overStrip_apply_zero] at h00
          rw [h00, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at hx
          linarith [not_lt.1 hcon]
        refine ⟨(x, 1 / 2 + p 1 / 8), Or.inr (Or.inl ⟨hlt, ?_⟩), ?_⟩
        · rw [hoff]
          exact hwa
        · rw [planeModel_of_lt_abs_fst _ _ _ _ _ _ _ hlt (by rw [hoff]; exact hwa), hoff, hx',
            show 32 * e₁ * (p 1 / 8) = e₁ * (4 * p 1) by ring, hc.upper _ hX _ hv, ← hpe]
      · by_cases hy : 5 / 2 < |p 1|
        · -- on the second band
          have hp0 : |p 0| ≤ 1 / 4 := ((hT.second p hpB (by linarith)).1 hpT).2
          have hY : p 1 ∈ Icc (-3 : ℝ) 3 := abs_le.1 hB1
          have hv : 4 * p 0 ∈ Icc (-1 : ℝ) 1 := by
            have := abs_le.1 hp0
            constructor <;> linarith
          have hpe : p = underStrip (p 1, 4 * p 0) := by
            ext k
            fin_cases k
            · simp
            · simp
            · simp [hp2, hill_of_one_le (show 1 ≤ |p 1| by linarith)]
          obtain ⟨y, hy'⟩ := h.isWindowParam₂.surjective (t₂ + c₂ * p 1)
          have hwa : |p 0 / 8| ≤ 1 / 32 := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
            linarith
          have hoff : offHalf (1 / 2 + p 0 / 8) = p 0 / 8 :=
            offHalf_half_add (hwa.trans_lt (by norm_num))
          have hlt : 5 / 16 < |offHalf y| := by
            by_contra hcon
            obtain ⟨m, hm⟩ := h.isWindowParam₂.exists_apply_eq (not_lt.1 hcon)
            have hY' : 8 * offHalf y ∈ Icc (-3 : ℝ) 3 := by
              have := abs_le.1 (not_lt.1 hcon)
              constructor <;> linarith
            have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
            have heq : φ (underStrip (p 1, 0)) = φ (underStrip (8 * offHalf y, 0)) := by
              rw [← hc.lower _ hY _ h0, ← hc.lower _ hY' _ h0, ← hy', hm, hb.apply_add_int]
            have hinj := hc.ball.2.2 (underStrip_mem_standardBall ⟨hY, h0⟩)
              (underStrip_mem_standardBall ⟨hY', h0⟩) heq
            have h11 := congrFun (congrArg (fun f : EuclideanSpace ℝ (Fin 3) => (f : Fin 3 → ℝ))
              hinj) 1
            simp only [underStrip_apply_one] at h11
            rw [h11, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at hy
            linarith [not_lt.1 hcon]
          refine ⟨(1 / 2 + p 0 / 8, y), Or.inr (Or.inr ⟨hlt, ?_⟩), ?_⟩
          · rw [hoff]
            exact hwa
          · rw [planeModel_of_lt_abs_snd _ _ _ _ _ _ _ hlt (by rw [hoff]; exact hwa), hoff, hy',
              show 32 * e₂ * (p 0 / 8) = e₂ * (4 * p 0) by ring, hc.lower _ hY _ hv, ← hpe]
        · -- in the window
          have hx8 : |p 0 / 8| ≤ 5 / 16 := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
            linarith [not_lt.1 hx]
          have hy8 : |p 1 / 8| ≤ 5 / 16 := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
            linarith [not_lt.1 hy]
          have hoffx : offHalf (1 / 2 + p 0 / 8) = p 0 / 8 :=
            offHalf_half_add (hx8.trans_lt (by norm_num))
          have hoffy : offHalf (1 / 2 + p 1 / 8) = p 1 / 8 :=
            offHalf_half_add (hy8.trans_lt (by norm_num))
          have hpe : (!₂[8 * (p 0 / 8), 8 * (p 1 / 8), 0] : EuclideanSpace ℝ (Fin 3)) = p := by
            ext k
            fin_cases k
            · simp; ring
            · simp; ring
            · simp [hp2]
          refine ⟨(1 / 2 + p 0 / 8, 1 / 2 + p 1 / 8), Or.inl ⟨?_, ?_, ?_⟩, ?_⟩
          · rw [hoffx]
            exact hx8
          · rw [hoffy]
            exact hy8
          · rw [hoffx, hoffy, hpe]
            exact hpT
          · rw [planeModel, if_pos ⟨by rw [hoffx]; exact hx8, by rw [hoffy]; exact hy8⟩]
            simp only [hoffx, hoffy, hpe]

end Skein.KCF
