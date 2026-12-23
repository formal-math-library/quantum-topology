/-
The change of scale at one singular value in the ball-to-ball theorem.
-/
import Canon.Lemmas.TopologicalFour.Decomposition.BallToBall.Moves
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Maps of the ball with few singular values, and a change of scale at a singular value

* `TopologicalFour.BallToBall.IsBallMap`: a map of the ball, the model of all singular values.
* `TopologicalFour.BallToBall.exists_shift`: a homeomorphism carrying the ball onto a small
  neighbourhood `B` of a singular value, fixed near it and in general position to the singular
  values.
-/

open Set Metric Filter
open scoped Topology NNReal

noncomputable section

namespace TopologicalFour.BallToBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The values with more than one preimage in the closed unit ball. -/
def singular (f : E → E) : Set E :=
  {y | ¬ (closedBall 0 1 ∩ f ⁻¹' {y}).Subsingleton}

/-- A map of the closed ball onto itself over whose boundary sphere lie single points of the
sphere and whose singular values are countable and nowhere dense. -/
structure IsBallMap (f : E → E) : Prop where
  continuousOn : ContinuousOn f (closedBall 0 1)
  mapsTo : MapsTo f (closedBall 0 1) (closedBall 0 1)
  surjOn : SurjOn f (closedBall 0 1) (closedBall 0 1)
  sphere_iff : ∀ x ∈ closedBall (0 : E) 1, f x ∈ sphere (0 : E) 1 ↔ x ∈ sphere (0 : E) 1
  countable_singular : (singular f).Countable
  singular_subset : singular f ⊆ ball 0 1
  nowhereDense : interior (closure (singular f)) = ∅

variable {f : E → E}

omit [NormedSpace ℝ E] in
theorem injective_over {y : E} (hy : y ∉ singular f) {x x' : E}
    (hx : x ∈ closedBall (0 : E) 1) (hx' : x' ∈ closedBall (0 : E) 1) (h : f x = y)
    (h' : f x' = y) : x = x' :=
  (not_not.1 hy : Set.Subsingleton _) ⟨hx, h⟩ ⟨hx', h'⟩

omit [NormedSpace ℝ E] in
theorem IsBallMap.bijOn_sphere (hf : IsBallMap f) : BijOn f (sphere 0 1) (sphere 0 1) := by
  refine ⟨fun x hx => (hf.sphere_iff x (sphere_subset_closedBall hx)).2 hx,
    fun x hx x' hx' e => ?_, fun y hy => ?_⟩
  · refine injective_over (fun h => ?_) (sphere_subset_closedBall hx)
      (sphere_subset_closedBall hx') rfl e.symm
    exact (mem_ball_zero_iff.1 (hf.singular_subset h)).ne
      (mem_sphere_zero_iff_norm.1 ((hf.sphere_iff x (sphere_subset_closedBall hx)).2 hx))
  · obtain ⟨x, hx, rfl⟩ := hf.surjOn (sphere_subset_closedBall hy)
    exact ⟨x, (hf.sphere_iff x hx).1 hy, rfl⟩

theorem slide_notMem {φ : E → ℝ} {v : E} {h : E ≃ₜ E} (hh : ∀ p, h p = p + φ p • v) {p : E}
    (hp : φ p ≠ 0) : φ (h p) ≠ 0 := by
  intro h0
  have e : h (h p) = h p := by rw [hh (h p), h0]; simp
  exact hp (by rwa [h.injective e] at h0)

/-- **Change of scale at a singular value.**  For a singular value `w` there is a homeomorphism
`j` carrying the ball into the `ρ`-ball of `w`, fixed on a closed neighbourhood `B'` of `w` with
regular frontier, sending the sphere to regular values and such that singular values off `B'`
and their images and preimages under `j` are apart. -/
theorem IsBallMap.exists_shift [FiniteDimensional ℝ E] (hf : IsBallMap f) {w : E}
    (hw : w ∈ singular f) {ρ : ℝ} (hρ : 0 < ρ) {K : Set E} (hK : IsClosed K)
    (hKS : K ⊆ singular f) :
    ∃ (j : E ≃ₜ E) (B' U' : Set E), IsClosed B' ∧ IsOpen U' ∧ w ∈ U' ∧ U' ⊆ B' ∧
      B' ⊆ j '' ball 0 1 ∧ j '' closedBall 0 1 ⊆ closedBall w ρ ∩ ball 0 1 ∧
      K ∩ j '' closedBall 0 1 ⊆ U' ∧
      EqOn j id B' ∧ (∀ u ∈ B', u ∉ U' → u ∉ singular f) ∧
      (∀ u ∈ sphere (0 : E) 1, j u ∉ singular f) ∧
      (∀ u ∈ closedBall (0 : E) 1, u ∉ B' → j u ∈ singular f → u ∉ closure (singular f)) ∧
      ∀ u ∈ singular f, u ∉ B' → j u ∉ closure (singular f) := by
  set S := singular f with hS
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 (hf.singular_subset hw)
  -- a homeomorphism of the ball carrying the centre to `w`
  have hφ₀ : LipschitzWith 1 fun p : E => max (1 - ‖p‖) 0 := by
    refine LipschitzWith.max_const ?_ 0
    simpa using (LipschitzWith.const (1 : ℝ)).sub (lipschitzWith_one_norm (E := E))
  obtain ⟨P, hP⟩ := exists_slide hφ₀ (v := w) (by
    rw [one_mul, ← NNReal.coe_lt_coe]; simpa using hw1)
  have hP0 : P 0 = w := by simp [hP]
  have hPout : ∀ p : E, 1 ≤ ‖p‖ → P p = p := fun p hp => by
    simp [hP, max_eq_right (sub_nonpos.2 hp)]
  have hPball : ∀ p : E, ‖p‖ < 1 → ‖P p‖ < 1 := fun p hp => by
    by_contra! hcon
    have e := P.injective (hPout _ hcon)
    exact hcon.not_gt (by rwa [e])
  -- a small radius with regular spheres
  obtain ⟨r₀, hr₀, hr₀P⟩ : ∃ r₀ > 0, ∀ p, ‖p‖ < r₀ → P p ∈ closedBall w ρ := by
    obtain ⟨r₀, hr₀, h⟩ := Metric.continuous_iff.1 P.continuous 0 ρ hρ
    refine ⟨r₀, hr₀, fun p hp => ?_⟩
    have := h p (by simpa using hp)
    rw [hP0] at this
    exact mem_closedBall.2 this.le
  set N := (fun s => ‖P.symm s‖) '' S
  have hd : Dense Nᶜ := (hf.countable_singular.image _).dense_compl ℝ
  obtain ⟨r, ⟨hr, hr'⟩, hrS⟩ : ∃ r ∈ Ioo 0 (min r₀ 1), r ∉ N := by
    obtain ⟨r, hr, hr'⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 (lt_min hr₀ one_pos))
    exact ⟨r, hr', hr⟩
  have hr1 : r < 1 := hr'.trans_le (min_le_right _ _)
  obtain ⟨b, hb0, hbr, hKb⟩ : ∃ b, 0 ≤ b ∧ b < r ∧ ∀ p, ‖p‖ ≤ r → P p ∈ K → ‖p‖ ≤ b := by
    have hc : IsCompact (closedBall (0 : E) r ∩ P ⁻¹' K) :=
      (isCompact_closedBall _ _).inter_right (hK.preimage P.continuous)
    obtain hemp | hne := (closedBall (0 : E) r ∩ P ⁻¹' K).eq_empty_or_nonempty
    · exact ⟨0, le_rfl, hr, fun p hp hpK => absurd (hemp ▸
        (⟨mem_closedBall_zero_iff.2 hp, hpK⟩ : p ∈ closedBall (0 : E) r ∩ P ⁻¹' K))
        (notMem_empty p)⟩
    · obtain ⟨p₀, hp₀, hmax⟩ := hc.exists_isMaxOn hne continuous_norm.continuousOn
      exact ⟨‖p₀‖, norm_nonneg _, (mem_closedBall_zero_iff.1 hp₀.1).lt_of_ne fun e =>
        hrS ⟨P p₀, hKS hp₀.2, by simpa using e⟩,
        fun p hp hpK => hmax ⟨mem_closedBall_zero_iff.2 hp, hpK⟩⟩
  obtain ⟨a, haS, hab, har⟩ := hd.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hbr)
  have ha0 : 0 < a := hb0.trans_lt hab
  have hSr : ∀ p : E, (‖p‖ = r ∨ ‖p‖ = a) → P p ∉ S := fun p hp hs => by
    rcases hp with hp | hp
    · exact hrS ⟨_, hs, by simpa using hp⟩
    · exact haS ⟨_, hs, by simpa using hp⟩
  -- the radial map onto the small ball
  have hc : 0 < (r - a) / (1 - a) := div_pos (by linarith) (by linarith)
  set J := radial (E := E) ha0 hc
  have hJa : ∀ p : E, ‖p‖ ≤ a → J p = p := fun p hp => radial_of_norm_le ha0 hc hp
  have hJn : ∀ p : E, a ≤ ‖p‖ → ‖J p‖ = a + (r - a) / (1 - a) * (‖p‖ - a) := fun p hp =>
    norm_radial ha0 hc hp
  have hJ1 : ∀ p : E, ‖p‖ = 1 → ‖J p‖ = r := fun p hp => by
    rw [hJn p (by linarith), hp, div_mul_cancel₀ _ (by linarith)]
    ring
  have hJshell : ∀ p : E, a < ‖p‖ → ‖p‖ < 1 → a < ‖J p‖ ∧ ‖J p‖ < r := fun p h1 h2 => by
    rw [hJn p h1.le]
    constructor
    · nlinarith [mul_pos hc (sub_pos.2 h1)]
    · have : (r - a) / (1 - a) * (‖p‖ - a) < (r - a) / (1 - a) * (1 - a) := by
        gcongr
      rw [div_mul_cancel₀ _ (by linarith)] at this
      linarith
  have hJball : ∀ p : E, ‖p‖ < 1 → ‖J p‖ < r := fun p hp => by
    rcases le_or_gt ‖p‖ a with h | h
    · rw [hJa p h]; linarith
    · exact (hJshell p h hp).2
  -- the slide in the shell
  set φ : E → ℝ := fun p => max (min (‖p‖ - a) (r - ‖p‖)) 0
  have hφ : LipschitzWith 1 φ := by
    refine LipschitzWith.max_const ?_ 0
    have h1 : LipschitzWith 1 fun p : E => ‖p‖ - a := by
      simpa using (lipschitzWith_one_norm (E := E)).sub (LipschitzWith.const a)
    have h2 : LipschitzWith 1 fun p : E => r - ‖p‖ := by
      simpa using (LipschitzWith.const r).sub (lipschitzWith_one_norm (E := E))
    simpa using h1.min h2
  have hφ0 : ∀ p : E, φ p ≠ 0 ↔ a < ‖p‖ ∧ ‖p‖ < r := fun p => by
    simp only [φ, ne_eq, max_eq_right_iff, min_le_iff, sub_nonpos, not_or, not_le]
  have hsupp : HasCompactSupport φ :=
    HasCompactSupport.intro (isCompact_closedBall (0 : E) r) fun p hp => by
      by_contra h
      exact hp (mem_closedBall_zero_iff.2 ((hφ0 p).1 h).2.le)
  have hcl : IsClosed (P ⁻¹' closure S) := isClosed_closure.preimage P.continuous
  have hcl0 : interior (P ⁻¹' closure S) = ∅ := by
    rw [← P.preimage_interior, hf.nowhereDense, preimage_empty]
  obtain ⟨v, h, -, hh, hA, hA'⟩ := exists_generic_slide hφ hsupp
    (A := J '' (P ⁻¹' S)) (A' := P ⁻¹' S) (K := P ⁻¹' closure S)
    (K' := J '' (P ⁻¹' closure S))
    ((hf.countable_singular.preimage P.injective).image _)
    (hf.countable_singular.preimage P.injective) hcl hcl0
    (J.isClosedMap _ hcl) (by rw [← J.image_interior, hcl0, image_empty]) one_pos
  have hhfix : ∀ p : E, ‖p‖ ≤ a ∨ r ≤ ‖p‖ → h p = p := fun p hp => by
    have h0 : φ p = 0 := by
      by_contra h0
      obtain ⟨h1, h2⟩ := (hφ0 p).1 h0
      rcases hp with hp | hp <;> linarith
    simp [hh, h0]
  have hhball : ∀ p : E, ‖p‖ < r → ‖h p‖ < r := fun p hp => by
    by_contra! hcon
    have e := h.injective (hhfix _ (Or.inr hcon))
    exact hcon.not_gt (by rwa [e])
  -- their composite
  set j : E ≃ₜ E := P.symm.trans (J.trans (h.trans P))
  have hj : ∀ p, j (P p) = P (h (J p)) := fun p => by simp [j]
  have hjball : ∀ p : E, ‖p‖ < 1 → ‖h (J p)‖ < r := fun p hp => hhball _ (hJball p hp)
  have hjsph : ∀ p : E, ‖p‖ = 1 → ‖h (J p)‖ = r := fun p hp => by
    rw [hhfix _ (Or.inr (hJ1 p hp).ge), hJ1 p hp]
  refine ⟨j, P '' closedBall 0 a, P '' ball 0 a, P.isClosedMap _ isClosed_closedBall,
    P.isOpenMap _ isOpen_ball, ⟨0, mem_ball_self ha0, hP0⟩, image_mono ball_subset_closedBall,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    have hp' := mem_closedBall_zero_iff.1 hp
    refine ⟨P p, mem_ball_zero_iff.2 (hPball p (by linarith)), ?_⟩
    rw [hj, hJa p hp', hhfix p (Or.inl hp')]
  · rintro _ ⟨u, hu, rfl⟩
    obtain ⟨p, rfl⟩ := P.surjective u
    have hp : ‖p‖ ≤ 1 := by
      by_contra! hcon
      rw [hPout p hcon.le, mem_closedBall_zero_iff] at hu
      linarith
    have hle : ‖h (J p)‖ ≤ r := by
      rcases hp.lt_or_eq with h' | h'
      · exact (hjball p h').le
      · exact (hjsph p h').le
    rw [hj]
    exact ⟨hr₀P _ (hle.trans_lt (hr'.trans_le (min_le_left _ _))),
      mem_ball_zero_iff.2 (hPball _ (hle.trans_lt hr1))⟩
  · rintro _ ⟨hzK, u, hu, rfl⟩
    obtain ⟨p, rfl⟩ := P.surjective u
    rw [hj] at hzK ⊢
    have hp : ‖p‖ ≤ 1 := by
      by_contra! hcon
      rw [hPout p hcon.le, mem_closedBall_zero_iff] at hu
      linarith
    have hle : ‖h (J p)‖ ≤ r := by
      rcases hp.lt_or_eq with h' | h'
      · exact (hjball p h').le
      · exact (hjsph p h').le
    exact mem_image_of_mem _ (mem_ball_zero_iff.2 ((hKb _ hle hzK).trans_lt hab))
  · rintro _ ⟨p, hp, rfl⟩
    have hp' := mem_closedBall_zero_iff.1 hp
    rw [hj, hJa p hp', hhfix p (Or.inl hp'), id_eq]
  · rintro _ ⟨p, hp, rfl⟩ hpU
    refine hSr p (Or.inr ((mem_closedBall_zero_iff.1 hp).eq_or_lt.resolve_right fun hlt => ?_))
    exact hpU ⟨p, mem_ball_zero_iff.2 hlt, rfl⟩
  · intro u hu
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu
    rw [← hPout u hu1.ge, hj]
    exact hSr _ (Or.inl (hjsph u hu1))
  · intro u hu hB hjS hcl
    obtain ⟨p, rfl⟩ := P.surjective u
    rw [hj] at hjS
    have hp : ‖p‖ < 1 := by
      by_contra! hcon
      rw [hPout p hcon, mem_closedBall_zero_iff] at hu
      exact hSr _ (Or.inl (hjsph p (le_antisymm hu hcon))) hjS
    have hpa : a < ‖p‖ := by
      by_contra! hcon
      exact hB ⟨p, mem_closedBall_zero_iff.2 hcon, rfl⟩
    refine hA' _ hjS (slide_notMem hh ((hφ0 _).2 (hJshell p hpa hp))) ?_
    rw [h.symm_apply_apply]
    exact mem_image_of_mem _ hcl
  · intro u hu hB
    obtain ⟨p, rfl⟩ := P.surjective u
    have hp : ‖p‖ < 1 := by
      by_contra! hcon
      have := mem_ball_zero_iff.1 (hf.singular_subset hu)
      rw [hPout p hcon] at this
      linarith
    have hpa : a < ‖p‖ := by
      by_contra! hcon
      exact hB ⟨p, mem_closedBall_zero_iff.2 hcon, rfl⟩
    rw [hj]
    exact hA _ (mem_image_of_mem _ hu) ((hφ0 _).2 (hJshell p hpa hp))

end TopologicalFour.BallToBall
