/-
Homeomorphisms of the plane and finitely many rays from a point.
-/
import Canon.Lemmas.FurtherNotions.LegoGraph.HoleWinding
import Mathlib.Algebra.AddConstMap.Basic
import Mathlib.Topology.Separation.Lemmas

/-!
# Rays from a point and homeomorphisms

Near a point `z` a set of the plane consists of finitely many rays from `z`. A map that preserves
orientation at `z` and carries the set onto another one of this kind shifts the rays and the sectors
between them cyclically.

## Main definitions

* `IsStarGerm`: near a point a set consists of finitely many rays.
* `SeesComponents`: the components of two sets that one sees along the rays and between them.

## Main results

* `exists_shift_of_lift`: lifts of maps of degree one.
* `IsStarGerm.exists_shift`: maps of the plane.
* `isStarGerm_rayAngle`: rays with given angles.
* `SeesComponents.exists_shift`: homeomorphisms shift the components that one sees.
-/

open Set Filter Topology

/-- **Lifts of maps of degree one.** The points `e i` of the real line, and the points `e' i`, are
repeated after `n` steps and one turn. A lift of a map of the circle of degree one which carries
only the points `e i` to points `e' i` shifts the numbers, and the intervals between the points. -/
theorem exists_shift_of_lift {n : ℕ} {T : ℝ} {e e' : ℤ → ℝ} (hT : 0 < T) (he : StrictAnti e)
    (hn : ∀ i, e (i + n) = e i - T) (he' : StrictAnti e') (hn' : ∀ i, e' (i + n) = e' i - T)
    {F : ℝ → ℝ} (hF : Continuous F) (h1 : ∀ t, F (t + T) = F t + T)
    (h : ∀ t, F t ∈ range e' ↔ t ∈ range e) :
    ∃ k : ℤ, ∀ i, F (e i) = e' (i + k) ∧
      ∀ t ∈ Ioo (e (i + 1)) (e i), F t ∈ Ioo (e' (i + k + 1)) (e' (i + k)) := by
  -- each real number off the points lies between two of them
  have hmul : ∀ q : ℤ, e' (q * n) = e' 0 - q * T := fun q => by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [add_one_mul, hn', ih]
      push_cast
      ring
    | pred q ih =>
      have := hn' ((-q - 1) * n)
      rw [show (-(q : ℤ) - 1) * n + n = -q * n by ring, ih] at this
      push_cast at this ⊢
      linarith
  have hbetween : ∀ x, x ∉ range e' → ∃ m, x ∈ Ioo (e' (m + 1)) (e' m) := by
    intro x hx
    obtain ⟨a, ha⟩ := exists_int_lt ((e' 0 - x) / T)
    obtain ⟨b, hb⟩ := exists_int_gt ((e' 0 - x) / T)
    rw [lt_div_iff₀ hT] at ha
    rw [div_lt_iff₀ hT] at hb
    obtain ⟨m, hm, hm'⟩ := Int.exists_greatest_of_bdd (P := fun m => x < e' m)
      ⟨b * n, fun m hm => by
        by_contra hlt
        have := he'.antitone (not_le.1 hlt).le
        rw [hmul] at this
        linarith⟩ ⟨a * n, by rw [hmul]; linarith⟩
    refine ⟨m, lt_of_le_of_ne (not_lt.1 fun hlt => ?_) fun hne => hx ⟨_, hne⟩, hm⟩
    have := hm' _ hlt
    omega
  -- each interval between two points goes into one
  have hmid : ∀ i, ∃ m, ∀ t ∈ Ioo (e (i + 1)) (e i), F t ∈ Ioo (e' (m + 1)) (e' m) := by
    intro i
    obtain ⟨t, ht⟩ := exists_between (he (lt_add_one i))
    have hoff : ∀ t ∈ Ioo (e (i + 1)) (e i), F t ∉ range e' := fun t ht hr => by
      obtain ⟨j, rfl⟩ := (h t).1 hr
      have h₁ := he.lt_iff_gt.1 ht.1
      have h₂ := he.lt_iff_gt.1 ht.2
      omega
    obtain ⟨m, hm⟩ := hbetween _ (hoff t ht)
    refine ⟨m, fun s hs => ?_⟩
    have hc : IsPreconnected (F '' Ioo (e (i + 1)) (e i)) := isPreconnected_Ioo.image _
      hF.continuousOn
    have hoc := hc.ordConnected
    refine ⟨lt_of_not_ge fun hle => ?_, lt_of_not_ge fun hle => ?_⟩
    · obtain ⟨u, hu, hu'⟩ := hoc.out (mem_image_of_mem F hs) (mem_image_of_mem F ht) ⟨hle, hm.1.le⟩
      exact hoff u hu ⟨_, hu'.symm⟩
    · obtain ⟨u, hu, hu'⟩ := hoc.out (mem_image_of_mem F ht) (mem_image_of_mem F hs) ⟨hm.2.le, hle⟩
      exact hoff u hu ⟨_, hu'.symm⟩
  choose m hm using hmid
  -- neighbouring intervals go to neighbouring ones
  have hIcc : ∀ i, ∀ t ∈ Icc (e (i + 1)) (e i), F t ∈ Icc (e' (m i + 1)) (e' (m i)) := by
    intro i t ht
    rw [← closure_Ioo (he (lt_add_one i)).ne] at ht
    exact closure_minimal (t := F ⁻¹' Icc (e' (m i + 1)) (e' (m i)))
      (fun s hs => Ioo_subset_Icc_self (hm i s hs)) (isClosed_Icc.preimage hF) ht
  have hstep : ∀ i, ∃ q, F (e (i + 1)) = e' q ∧ q ≤ m i + 1 ∧ m (i + 1) ≤ q := by
    intro i
    obtain ⟨q, hq⟩ := (h (e (i + 1))).2 ⟨_, rfl⟩
    refine ⟨q, hq.symm, ?_, ?_⟩
    · have := (hIcc i _ ⟨le_rfl, (he (lt_add_one i)).le⟩).1
      rw [← hq] at this
      exact he'.le_iff_ge.1 this
    · have := (hIcc (i + 1) _ ⟨(he (lt_add_one (i + 1))).le, le_rfl⟩).2
      rw [← hq] at this
      exact he'.le_iff_ge.1 this
  have hperiod : ∀ i, m (i + n) = m i + n := by
    intro i
    obtain ⟨t, ht⟩ := exists_between (he (lt_add_one i))
    have h₁ := hm i t ht
    have h₂ := hm (i + n) (t - T) (by
      rw [add_right_comm, hn, hn]
      exact ⟨sub_lt_sub_right ht.1 T, sub_lt_sub_right ht.2 T⟩)
    have h₃ : F (t - T) = F t - T := by
      have := h1 (t - T)
      rw [sub_add_cancel] at this
      linarith
    rw [h₃] at h₂
    have h₄ : F t - T ∈ Ioo (e' (m i + n + 1)) (e' (m i + n)) := by
      rw [add_right_comm, hn', hn']
      exact ⟨sub_lt_sub_right h₁.1 T, sub_lt_sub_right h₁.2 T⟩
    have h₅ := he'.lt_iff_gt.1 (h₂.1.trans h₄.2)
    have h₆ := he'.lt_iff_gt.1 (h₄.1.trans h₂.2)
    omega
  have hn0 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · have := hn 0
      simp at this
      linarith
    · exact h
  have hanti : Antitone fun i => m i - i := antitone_int_of_succ_le fun i => by
    obtain ⟨q, -, h₁, h₂⟩ := hstep i
    omega
  have hconst : ∀ i, m (i + 1) = m i + 1 := fun i => by
    have h₁ : m (i + 1) - (i + 1) ≤ m i - i := hanti (by omega)
    have h₂ : m (i + n) - (i + n) ≤ m (i + 1) - (i + 1) := hanti (by omega)
    rw [hperiod] at h₂
    omega
  have hk : ∀ i, m i = i + m 0 := fun i => by
    induction i with
    | zero => simp
    | succ i ih => rw [hconst, ih]; ring
    | pred i ih =>
      have := hconst (-i - 1)
      rw [sub_add_cancel, ih] at this
      omega
  refine ⟨m 0, fun i => ⟨?_, fun t ht => hk i ▸ hm i t ht⟩⟩
  obtain ⟨q, h₁, h₂, h₃⟩ := hstep (i - 1)
  rw [sub_add_cancel] at h₁ h₃
  rw [h₁, ← hk]
  have := hk (i - 1)
  have := hk i
  exact congrArg e' (by omega)

/-- Near the point `z` the set `G` consists of `n` rays from `z`. Their angles are the `e i`,
numbered clockwise and repeated after one turn. -/
structure IsStarGerm (G : Set ℂ) (z : ℂ) (n : ℕ) (e : ℤ → ℝ) : Prop where
  /-- The rays are numbered clockwise. -/
  strictAnti : StrictAnti e
  /-- After `n` rays there is one turn. -/
  add_eq : ∀ i, e (i + n) = e i - 2 * Real.pi
  /-- The points on small circles. -/
  eventually_iff : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t : ℝ,
    z + r * Complex.exp (t * Complex.I) ∈ G ↔ t ∈ range e

/-- A map which preserves orientation at `z` turns once around its value there on small circles. -/
theorem IsOrientationPreservingAt.eventually_lift {φ : ℂ → ℂ} {z : ℂ}
    (h : IsOrientationPreservingAt φ z) : ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ F : ℝ → ℝ, Continuous F ∧
      (∀ t, F (t + 2 * Real.pi) = F t + 2 * Real.pi) ∧
      ∀ t : ℝ, ∃ ρ > (0 : ℝ), φ (z + r * Complex.exp (t * Complex.I)) =
        φ z + ρ * Complex.exp (F t * Complex.I) := by
  obtain ⟨ε, hε, hlog⟩ := FurtherNotions.LegoGraph.exists_hasLogOn_div
    (isOrientationPreservingAt_iff_zero.1 h)
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  obtain ⟨l, hl, hle⟩ := hlog r hr
  let c : ℝ → ℂ := fun t => r * Complex.exp (t * Complex.I)
  have hcn : ∀ t, ‖c t‖ = r := fun t => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr.1.le]
  have hcs : ∀ t, c t ∈ Metric.sphere (0 : ℂ) r := fun t => mem_sphere_zero_iff_norm.2 (hcn t)
  have hlc : Continuous fun t => l (c t) := hl.comp_continuous (by fun_prop) hcs
  have hper : ∀ t, c (t + 2 * Real.pi) = c t := fun t => by
    simp only [c]
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  refine ⟨fun t => t + (l (c t)).im, continuous_id.add (Complex.continuous_im.comp hlc),
    fun t => by beta_reduce; rw [hper]; ring,
    fun t => ⟨Real.exp (l (c t)).re * r, mul_pos (Real.exp_pos _) hr.1, ?_⟩⟩
  have h1 := hle _ (hcs t)
  simp only [add_zero, sub_self, sub_zero] at h1
  rw [div_eq_iff (norm_pos_iff.1 (hcn t ▸ hr.1)), sub_eq_iff_eq_add'] at h1
  rw [show (r : ℂ) * Complex.exp (t * Complex.I) = c t from rfl, h1, ← Complex.re_add_im (l (c t)),
    Complex.exp_add]
  simp only [c]
  push_cast
  rw [add_mul, Complex.exp_add]
  simp
  ring

theorem IsStarGerm.add_mul_eq {G : Set ℂ} {z : ℂ} {n : ℕ} {e : ℤ → ℝ} (h : IsStarGerm G z n e)
    (i q : ℤ) : e (i + q * n) = e i - q * (2 * Real.pi) := by
  have := AddConstMapClass.map_add_zsmul (⟨e, fun i => (h.add_eq i).trans (sub_eq_add_neg _ _)⟩ :
    AddConstMap ℤ ℝ n (-(2 * Real.pi))) i q
  simpa [sub_eq_add_neg] using this

/-- **Homeomorphisms shift the rays.** A map of the plane that preserves orientation at a point and
carries the rays from there onto as many rays from its image shifts the numbers of the rays, and the
sectors between them. -/
theorem IsStarGerm.exists_shift {G G' : Set ℂ} {z : ℂ} {n : ℕ} {e e' : ℤ → ℝ} {φ : ℂ → ℂ}
    (h : IsStarGerm G z n e) (h' : IsStarGerm G' (φ z) n e') (ho : IsOrientationPreservingAt φ z)
    (hG : ∀ᶠ w in 𝓝 z, φ w ∈ G' ↔ w ∈ G) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℤ, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ t : ℝ, ∃ ρ ∈ Ioo 0 δ, ∃ s : ℝ,
      φ (z + r * Complex.exp (t * Complex.I)) = φ z + ρ * Complex.exp (s * Complex.I) ∧
      (∀ i, t = e i → s = e' (i + k)) ∧
      ∀ i, t ∈ Ioo (e (i + 1)) (e i) → s ∈ Ioo (e' (i + k + 1)) (e' (i + k)) := by
  obtain ⟨ε, hε, hG'⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 h'.eventually_iff
  have hnear : ∀ᶠ w in 𝓝 z, φ w ∈ Metric.ball (φ z) (min ε δ) :=
    ho.eventually_continuousAt.self_of_nhds.eventually_mem (Metric.ball_mem_nhds _ (lt_min hε hδ))
  obtain ⟨η, hη, hη'⟩ := Metric.eventually_nhds_iff.1
    ((hnear.and hG).and ho.eventually_continuousAt)
  have hdist : ∀ r ∈ Ioo 0 η, ∀ t : ℝ, dist (z + r * Complex.exp (t * Complex.I)) z < η :=
    fun r hr t => by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact hr.2
  -- on every small circle the numbers are shifted
  have key : ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ k : ℤ, ∀ t : ℝ, ∃ ρ ∈ Ioo 0 δ, ∃ s : ℝ,
      φ (z + r * Complex.exp (t * Complex.I)) = φ z + ρ * Complex.exp (s * Complex.I) ∧
      (∀ i, t = e i → s = e' (i + k)) ∧
      ∀ i, t ∈ Ioo (e (i + 1)) (e i) → s ∈ Ioo (e' (i + k + 1)) (e' (i + k)) := by
    filter_upwards [ho.eventually_lift, h.eventually_iff, Ioo_mem_nhdsGT hη] with r h₁ h₂ h₃
    obtain ⟨F, hF, hF', hφ⟩ := h₁
    choose ρ hρ hφ using hφ
    have hlt : ∀ t, ρ t < min ε δ := fun t => by
      have := (hη' (hdist r h₃ t)).1.1
      rwa [hφ, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul,
        Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (hρ t).le]
        at this
    obtain ⟨k, hk⟩ := exists_shift_of_lift Real.two_pi_pos h.strictAnti h.add_eq h'.strictAnti
      h'.add_eq hF hF' fun t => by
        rw [← h₂ t, ← (hη' (hdist r h₃ t)).1.2, hφ]
        exact (hG' ⟨hρ t, (hlt t).trans_le (min_le_left _ _)⟩ (F t)).symm
    refine ⟨k, fun t => ⟨ρ t, ⟨hρ t, (hlt t).trans_le (min_le_right _ _)⟩, F t, hφ t, ?_,
      fun i ht => (hk i).2 t ht⟩⟩
    rintro i rfl
    exact (hk i).1
  obtain ⟨κ, hκ, key⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 (key.and (Ioo_mem_nhdsGT hη))
  choose! k hk using fun r hr => (@key r hr).1
  -- the image of a ray is connected, so it lies in one ray
  let d : ℝ → ℂ := fun r => φ (z + r * Complex.exp (e 0 * Complex.I)) - φ z
  have hd : ∀ r ∈ Ioo 0 κ, d r ≠ 0 ∧ d r / ‖d r‖ = Complex.exp (e' (k r) * Complex.I) := by
    intro r hr
    obtain ⟨ρ, hρ, s, hs, h1, -⟩ := hk r hr (e 0)
    have h2 : d r = ρ * Complex.exp (e' (k r) * Complex.I) := by
      rw [← zero_add (k r), ← h1 0 rfl]
      exact sub_eq_of_eq_add' hs
    have h3 : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.1.ne'
    rw [h2, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hρ.1.le, mul_div_cancel_left₀ _ h3]
    exact ⟨mul_ne_zero h3 (Complex.exp_ne_zero _), rfl⟩
  have hdc : ContinuousOn d (Ioo 0 κ) := fun r hr =>
    ((ContinuousAt.comp (f := fun r : ℝ => z + r * Complex.exp (e 0 * Complex.I))
      (hη' (hdist r (key hr).2 _)).2 (by fun_prop)).sub continuousAt_const).continuousWithinAt
  have hsub := (countable_range fun j => Complex.exp (e' j * Complex.I)).isTotallyDisconnected
    ((fun r => d r / ‖d r‖) '' Ioo 0 κ) (by
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨k r, (hd r hr).2.symm⟩) (isPreconnected_Ioo.image _ (hdc.div (by fun_prop) fun r hr =>
        Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hd r hr).1)))
  obtain ⟨r₀, hr₀⟩ := nonempty_Ioo.2 hκ
  refine ⟨k r₀, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hκ] with r hr t
  have h1 := hsub (mem_image_of_mem _ hr) (mem_image_of_mem _ hr₀)
  rw [(hd r hr).2, (hd r₀ hr₀).2, Complex.exp_eq_exp_iff_exists_int] at h1
  obtain ⟨q, hq⟩ := h1
  have h2 : e' (k r) = e' (k r₀) + q * (2 * Real.pi) := by
    have := congrArg Complex.im hq
    simpa [mul_assoc] using this
  have h3 : k r = k r₀ + -q * n := h'.strictAnti.injective (by
    rw [h2, h'.add_mul_eq, Int.cast_neg, neg_mul, sub_neg_eq_add])
  have h4 : ∀ i, e' (i + k r) = e' (i + k r₀) + q * (2 * Real.pi) := fun i => by
    rw [h3, ← add_assoc, h'.add_mul_eq, Int.cast_neg, neg_mul, sub_neg_eq_add]
  obtain ⟨ρ, hρ, s, hs, h5, h6⟩ := hk r hr t
  refine ⟨ρ, hρ, s - q * (2 * Real.pi), ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hs]
    congr 2
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨q, by push_cast; ring⟩
  · rw [h5 i hi, h4, add_sub_cancel_right]
  · have h7 := h6 i hi
    rw [h4, add_right_comm, h4, add_right_comm] at h7
    exact ⟨lt_sub_iff_add_lt.2 h7.1, sub_lt_iff_lt_add.2 h7.2⟩

/-! ### Rays with given angles -/

/-- The angles of `n` rays with the angles `α 0`, …, `α (n - 1)`, numbered on over all turns. -/
noncomputable def rayAngle (n : ℕ) (α : ℕ → ℝ) (i : ℤ) : ℝ :=
  α (i % n).toNat - (i / n : ℤ) * (2 * Real.pi)

variable {n : ℕ} {α : ℕ → ℝ} {z : ℂ}

/-- The angles in one turn. -/
theorem rayAngle_add_mul {k : ℕ} (hk : k < n) (q : ℤ) :
    rayAngle n α (k + n * q) = α k - q * (2 * Real.pi) := by
  have hn : (n : ℤ) ≠ 0 := by omega
  rw [rayAngle, Int.add_mul_emod_self_left, Int.add_mul_ediv_left _ _ hn,
    Int.emod_eq_of_lt (by omega) (by omega), Int.ediv_eq_zero_of_lt (by omega) (by omega),
    Int.toNat_natCast, zero_add]

/-- Every number belongs to a ray in some turn. -/
theorem exists_eq_natCast_add_mul (hn : 0 < n) (i : ℤ) : ∃ k < n, ∃ q : ℤ, i = k + n * q := by
  have h₁ := Int.emod_nonneg i (by omega : (n : ℤ) ≠ 0)
  have h₂ := Int.emod_lt_of_pos i (by omega : (0 : ℤ) < n)
  exact ⟨(i % n).toNat, by omega, i / n, by
    rw [Int.toNat_of_nonneg h₁, Int.emod_add_mul_ediv]⟩

/-- The direction of a ray. -/
theorem exp_rayAngle (n : ℕ) (α : ℕ → ℝ) (i : ℤ) : Complex.exp (rayAngle n α i * Complex.I) =
    Complex.exp (α (i % n).toNat * Complex.I) := by
  rw [rayAngle, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-(i / n), by push_cast; ring⟩

/-- The rays are numbered clockwise. -/
theorem strictAnti_rayAngle (hn : 0 < n) (hα : ∀ i, i + 1 < n → α (i + 1) < α i)
    (hα' : α 0 - 2 * Real.pi < α (n - 1)) : StrictAnti (rayAngle n α) := by
  refine strictAnti_int_of_succ_lt fun i => ?_
  obtain ⟨k, hk, q, rfl⟩ := exists_eq_natCast_add_mul hn i
  rw [rayAngle_add_mul hk]
  rcases (Nat.succ_le_of_lt hk).eq_or_lt with h | h
  · have e : (k + n * q + 1 : ℤ) = (0 : ℕ) + n * (q + 1) := by
      rw [mul_add]
      omega
    rw [e, rayAngle_add_mul hn]
    obtain rfl : k = n - 1 := by omega
    push_cast
    linarith
  · have e : (k + n * q + 1 : ℤ) = (k + 1 : ℕ) + n * q := by
      push_cast
      ring
    rw [e, rayAngle_add_mul h]
    linarith [hα k h]

/-- **Rays with given angles.** -/
theorem isStarGerm_rayAngle {G : Set ℂ} (hn : 0 < n) (hα : ∀ i, i + 1 < n → α (i + 1) < α i)
    (hα' : α 0 - 2 * Real.pi < α (n - 1)) (hG : ∀ᶠ w in 𝓝 z, w ∈ G ↔ w = z ∨
      ∃ i < n, ∃ r : ℝ, 0 < r ∧ w = z + r * Complex.exp (α i * Complex.I)) :
    IsStarGerm G z n (rayAngle n α) where
  strictAnti := strictAnti_rayAngle hn hα hα'
  add_eq i := by
    obtain ⟨k, hk, q, rfl⟩ := exists_eq_natCast_add_mul hn i
    rw [rayAngle_add_mul hk, add_assoc, ← mul_add_one, rayAngle_add_mul hk]
    push_cast
    ring
  eventually_iff := by
    obtain ⟨ε, hε, hG⟩ := Metric.eventually_nhds_iff.1 hG
    filter_upwards [Ioo_mem_nhdsGT hε] with r hr t
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.1.ne'
    rw [hG (by rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I,
      mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]; exact hr.2), add_eq_left,
      mul_eq_zero, or_iff_right (not_or_intro hr0 (Complex.exp_ne_zero _))]
    constructor
    · rintro ⟨i, hi, r', hr', h⟩
      rw [add_right_inj] at h
      obtain rfl : r = r' := by
        have := congrArg norm h
        rwa [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
          mul_one, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
          Real.norm_of_nonneg hr'.le] at this
      obtain ⟨q, hq⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ hr0 h)
      refine ⟨i + n * -q, ?_⟩
      rw [rayAngle_add_mul hi]
      have h' : (t : ℂ) = α i + q * (2 * Real.pi) := by
        refine mul_right_cancel₀ Complex.I_ne_zero ?_
        rw [hq]
        ring
      have : t = α i + q * (2 * Real.pi) := by exact_mod_cast h'
      push_cast
      linarith
    · rintro ⟨i, rfl⟩
      obtain ⟨k, hk, q, rfl⟩ := exists_eq_natCast_add_mul hn i
      refine ⟨k, hk, r, hr.1, ?_⟩
      rw [exp_rayAngle, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega),
        Int.toNat_natCast]

/-! ### Components between the rays -/

/-- From the point `z` one sees, along the ray number `i`, the component `E i` of the set `S`, and
between this ray and the next one the component `F i` of the set `O`. -/
def SeesComponents (S O : Set ℂ) (z : ℂ) (e : ℤ → ℝ) (E F : ℤ → Set ℂ) : Prop :=
  ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ i,
    (z + r * Complex.exp (e i * Complex.I) ∈ S ∧
      connectedComponentIn S (z + r * Complex.exp (e i * Complex.I)) = E i) ∧
    ∀ t ∈ Ioo (e (i + 1)) (e i), z + r * Complex.exp (t * Complex.I) ∈ O ∧
      connectedComponentIn O (z + r * Complex.exp (t * Complex.I)) = F i

variable {G S O S' O' : Set ℂ} {e e' : ℤ → ℝ} {E F E' F' : ℤ → Set ℂ}

/-- The components are known from one point on each ray and one point between two rays, as near to
`z` as one likes. -/
theorem IsStarGerm.seesComponents (h : IsStarGerm G z n e)
    (hS : ∀ᶠ w in 𝓝[≠] z, w ∈ S ↔ w ∈ G) (hO : ∀ᶠ w in 𝓝[≠] z, w ∈ O ↔ w ∉ G)
    (hE : ∀ i, ∃ᶠ r : ℝ in 𝓝[>] 0,
      connectedComponentIn S (z + r * Complex.exp (e i * Complex.I)) = E i)
    (hF : ∀ i, ∃ t ∈ Ioo (e (i + 1)) (e i), ∃ᶠ r : ℝ in 𝓝[>] 0,
      connectedComponentIn O (z + r * Complex.exp (t * Complex.I)) = F i) :
    SeesComponents S O z e E F := by
  obtain ⟨ε₁, hε₁, h₁⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 h.eventually_iff
  obtain ⟨ε₂, hε₂, h₂⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hS.and hO))
  have hδ : 0 < min ε₁ ε₂ := lt_min hε₁ hε₂
  have hmem {r : ℝ} (hr : r ∈ Ioo 0 (min ε₁ ε₂)) (t : ℝ) :
      (z + r * Complex.exp (t * Complex.I) ∈ S ↔ t ∈ range e) ∧
        (z + r * Complex.exp (t * Complex.I) ∈ O ↔ t ∉ range e) := by
    have h₃ := h₁ ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩ t
    have h₄ := @h₂ (z + r * Complex.exp (t * Complex.I)) (by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hr.1.le]
      exact hr.2.trans_le (min_le_right _ _)) (by
      rw [mem_compl_singleton_iff, ne_eq, add_eq_left, mul_eq_zero]
      exact not_or_intro (Complex.ofReal_ne_zero.2 hr.1.ne') (Complex.exp_ne_zero _))
    exact ⟨h₄.1.trans h₃, h₄.2.trans (not_congr h₃)⟩
  -- a connected set of small radii and angles lies in one component
  have key {A : Set ℂ} {J : Set ℝ} (hJ : IsPreconnected J) {t t' : ℝ} (ht : t ∈ J) (ht' : t' ∈ J)
      (hA : ∀ r ∈ Ioo 0 (min ε₁ ε₂), ∀ t ∈ J, z + r * Complex.exp (t * Complex.I) ∈ A) {D : Set ℂ}
      (hD : ∃ᶠ r : ℝ in 𝓝[>] 0, connectedComponentIn A (z + r * Complex.exp (t * Complex.I)) = D)
      {r : ℝ} (hr : r ∈ Ioo 0 (min ε₁ ε₂)) :
      connectedComponentIn A (z + r * Complex.exp (t' * Complex.I)) = D := by
    obtain ⟨r', rfl, hr'⟩ := (hD.and_eventually (Ioo_mem_nhdsGT hδ)).exists
    have hc : IsPreconnected ((fun x : ℝ × ℝ => z + x.1 * Complex.exp (x.2 * Complex.I)) ''
        Ioo 0 (min ε₁ ε₂) ×ˢ J) :=
      (isPreconnected_Ioo.prod hJ).image _ (by fun_prop)
    refine (connectedComponentIn_eq (hc.subset_connectedComponentIn (x := _) ⟨(r', t), ⟨hr', ht⟩,
      rfl⟩ ?_ ⟨(r, t'), ⟨hr, ht'⟩, rfl⟩)).symm
    rintro _ ⟨x, hx, rfl⟩
    exact hA _ hx.1 _ hx.2
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr i
  refine ⟨⟨(hmem hr _).1.2 ⟨i, rfl⟩,
    key (J := {e i}) isPreconnected_singleton rfl rfl ?_ (hE i) hr⟩, fun t ht => ?_⟩
  · rintro r hr _ rfl
    exact (hmem hr _).1.2 ⟨i, rfl⟩
  · have hnot : ∀ t ∈ Ioo (e (i + 1)) (e i), t ∉ range e := by
      rintro _ ht ⟨j, rfl⟩
      have h₃ := h.strictAnti.lt_iff_gt.1 ht.1
      have h₄ := h.strictAnti.lt_iff_gt.1 ht.2
      omega
    obtain ⟨t', ht', hF⟩ := hF i
    exact ⟨(hmem hr _).2.2 (hnot t ht), key isPreconnected_Ioo ht' ht
      (fun r hr t ht => (hmem hr _).2.2 (hnot t ht)) hF hr⟩

/-- **Homeomorphisms shift the components** that one sees from a point, and the rays. -/
theorem SeesComponents.exists_shift {ψ : ℂ ≃ₜ ℂ} {G' : Set ℂ} (hg : IsStarGerm G z n e)
    (hg' : IsStarGerm G' (ψ z) n e') (ho : IsOrientationPreservingAt ψ z) (hG : ψ '' G = G')
    (hS : ψ '' S = S') (hO : ψ '' O = O') (h : SeesComponents S O z e E F)
    (h' : SeesComponents S' O' (ψ z) e' E' F') : ∃ k : ℤ, ∀ i,
      Tendsto (fun r : ℝ => ψ (z + r * Complex.exp (e i * Complex.I))) (𝓝[>] 0)
        (map (fun r : ℝ => ψ z + r * Complex.exp (e' (i + k) * Complex.I)) (𝓝[>] 0)) ∧
      ψ '' E i = E' (i + k) ∧ ψ '' F i = F' (i + k) := by
  obtain ⟨ε, hε, h'⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 h'
  obtain ⟨k, hk⟩ := hg.exists_shift hg' ho (.of_forall fun w => by
    rw [← hG, ψ.injective.mem_set_image]) hε
  refine ⟨k, fun i => ?_⟩
  have hray : ∀ᶠ r : ℝ in 𝓝[>] 0, ∃ ρ ∈ Ioo 0 ε, ψ (z + r * Complex.exp (e i * Complex.I)) =
      ψ z + ρ * Complex.exp (e' (i + k) * Complex.I) := hk.mono fun r hr => by
    obtain ⟨ρ, hρ, s, hs, hray, -⟩ := hr (e i)
    exact ⟨ρ, hρ, hray i rfl ▸ hs⟩
  refine ⟨?_, ?_⟩
  · let g : ℝ → ℝ := fun r => ‖ψ (z + r * Complex.exp (e i * Complex.I)) - ψ z‖
    have h1 : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < g r ∧ ψ z + g r * Complex.exp (e' (i + k) * Complex.I) =
        ψ (z + r * Complex.exp (e i * Complex.I)) := hray.mono fun r ⟨ρ, hρ, hr⟩ => by
      have h2 : g r = ρ := by
        simp only [g]
        rw [hr, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg hρ.1.le]
      rw [h2, hr]
      exact ⟨hρ.1, rfl⟩
    have h3 : Tendsto g (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
      ⟨(Continuous.tendsto' (by fun_prop) 0 0 (by simp [g])).mono_left nhdsWithin_le_nhds,
        h1.mono fun r hr => hr.1⟩
    exact (tendsto_map.comp h3).congr' (h1.mono fun r hr => hr.2)
  · obtain ⟨r, ⟨hr, hr'⟩, ρ, hρ, hs⟩ := ((hk.and h).and hray).exists
    obtain ⟨t, ht⟩ := exists_between (hg.strictAnti (lt_add_one i))
    obtain ⟨ρ', hρ', s', hs', -, hsec⟩ := hr t
    obtain ⟨h₁, h₂⟩ := (hr' i).2 t ht
    constructor
    · rw [← (hr' i).1.2, ψ.image_connectedComponentIn (hr' i).1.1, hS, hs]
      exact (h' hρ (i + k)).1.2
    · rw [← h₂, ψ.image_connectedComponentIn h₁, hO, hs']
      exact ((h' hρ' (i + k)).2 s' (hsec i ht)).2
