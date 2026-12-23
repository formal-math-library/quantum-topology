/-
Horizontal rays from a transversal, swept past special points.
-/
import Canon.Lemmas.Surface.FlatCover.Continuation
import Canon.Lemmas.Surface.FlatCover.Germs

/-!
# Sweeping out horizontal rays

A ray at height `y` of a natural map `F` is a horizontal segment starting as `x ↦ F (x + y i)`.
Nearby rays of a ray which is defined up to the length `T` fill a natural rectangle around it.
If the ray runs into a special point at length `L`, the rays on one side of it fill a natural map
of a rectangle without one point, which continues along the neighbouring prong; with no saddle
connection a prong is a ray of infinite length.

* `Surface.FlatCover.eqOn_of_line`, `IsHSeg.eqOn_of_start`.
* `Surface.FlatCover.exists_prong`: the prongs are infinite rays.
* `Surface.FlatCover.exists_ray`: a ray is infinite or runs into a special point.
* `Surface.FlatCover.exists_sweep`, `exists_sweep_past`: the rays near a given one.
-/

open Complex Filter Topology Set Metric

namespace Surface.FlatCover

variable {X : Type*} [TopologicalSpace X] [T2Space X] {G : Type*} [Group G] [MulAction G X]
  {D : FlatCover G X} {F f g : ℂ → X} {S U : Set ℂ} {h p : ℝ → X} {L T y w : ℝ}

omit [T2Space X] in
/-- The horizontal lines of a natural map are segments. -/
theorem isHSeg_line (hf : IsNatural D.charts f U) (c : ℂ) {s : Set ℝ}
    (hs : ∀ x ∈ s, (x : ℂ) + c ∈ U) : D.IsHSeg (fun x => f ((x : ℂ) + c)) s := by
  simpa using isHSeg_comp hf 1 c fun x hx => show (((1 : ℤˣ) : ℤ) : ℂ) * x + c ∈ U by
    simpa using hs x hx

/-- Two natural maps on a preconnected set which agree on a piece of a horizontal line agree. -/
theorem eqOn_of_line (hf : IsNatural D.charts f S) (hg : IsNatural D.charts g S)
    (hS : IsPreconnected S) {z : ℂ} (hz : z ∈ S)
    (h : ∀ᶠ x : ℝ in 𝓝[>] 0, z + x ∈ S ∧ f (z + x) = g (z + x)) : EqOn f g S := by
  refine D.eqOn_of_eventuallyEq hf hg hS hz (D.eventuallyEq_of_frequently hf hg hz ?_)
  have ht : Tendsto (fun x : ℝ => z + x) (𝓝[>] 0) (𝓝[S \ {z}] z) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Continuous.tendsto' (by fun_prop) 0 z (by simp)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [h, self_mem_nhdsWithin] with x hx (hx0 : 0 < x)
    exact ⟨hx.1, fun e => hx0.ne' (by simpa using e)⟩
  exact ht.frequently (h.mono fun x hx => hx.2).frequently

/-- Two horizontal segments with the same start agree. -/
theorem IsHSeg.eqOn_of_start {h' : ℝ → X} {s : Set ℝ} (hh : D.IsHSeg h s) (hh' : D.IsHSeg h' s)
    (hs : IsPreconnected s) (h0 : (0 : ℝ) ∈ s) (hs0 : s ⊆ Ici 0)
    (he : h =ᶠ[𝓝[≥] 0] h') : EqOn h h' s :=
  hh.eqOn hh' hs h0 (he.filter_mono (nhdsWithin_mono _ hs0))

/-- **The prongs are infinite rays.** -/
theorem exists_prong (hns : D.NoSaddle) (q : D.Special) (j : ℤ) :
    ∃ p, D.IsHSeg p (Ioi 0) ∧ ∀ t ∈ Ioo 0 D.radius, p t = D.quarter q (2 * j) t := by
  set r := D.radius
  have hr : 0 < r := D.radius_pos
  set g₀ : ℝ → X := fun t => D.quarter q (2 * j) t
  have hg₀ : D.IsHSeg g₀ (Ioo 0 r) := by
    refine (isHSeg_line (D.isNatural_halfMap q j) 0 (s := Ioo 0 r) fun x hx => ?_).congr
      fun x hx => ?_
    · exact ⟨by simp, by simp [hx.1.ne'], by simpa [abs_of_pos hx.1] using hx.2⟩
    · simp only [add_zero]
      exact D.halfMap_ofReal q j hx.1.le
  set u := r / 2 with hu
  have hg₁ : D.IsHSeg (fun t => g₀ (t + u)) (Ico 0 u) :=
    hg₀.comp_add_const u fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- the prong followed by a continuation `m` from the parameter `u`
  have glue : ∀ (m : ℝ → X) (b : ℝ), u ≤ b → D.IsHSeg m (Ico 0 b) →
      EqOn m (fun t => g₀ (t + u)) (Ico 0 u) →
      D.IsHSeg (fun t => if t < r then g₀ t else m (t - u)) (Ioo 0 (b + u)) ∧
        ∀ t ∈ Ioo u (b + u), (if t < r then g₀ t else m (t - u)) = m (t - u) := by
    intro m b hb hm hme
    have hEq : ∀ t ∈ Ioo u (b + u), (if t < r then g₀ t else m (t - u)) = m (t - u) := fun t ht => by
      split_ifs with h
      · rw [hme ⟨by linarith [ht.1], by linarith⟩]
        simp
      · rfl
    refine ⟨IsHSeg.of_nhdsWithin fun t ht => ?_, hEq⟩
    rcases lt_or_ge t r with htr | htr
    · exact ⟨Ioo 0 r, ⟨ht.1, htr⟩, mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht.1 htr),
        hg₀.congr fun v hv => (if_pos hv.2).symm⟩
    · refine ⟨Ioo u (b + u), ⟨by linarith, ht.2⟩,
        mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) ht.2), ?_⟩
      exact (hm.comp_add_const (-u) fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩).congr
        fun v hv => by rw [hEq v hv, sub_eq_add_neg]
  rcases hg₁.exists_ray_or_germ (half_pos hr) with
    ⟨m, hm, hme⟩ | ⟨b, hb, m, hm, hme, q', k', hgerm⟩
  · refine ⟨fun t => if t < r then g₀ t else m (t - u), IsHSeg.of_nhdsWithin fun t ht => ?_,
      fun t ht => if_pos ht.2⟩
    have hb : u ≤ max u (t + 1) := le_max_left _ _
    exact ⟨Ioo 0 (max u (t + 1) + u), ⟨ht, by linarith [le_max_right u (t + 1), half_pos hr]⟩,
      mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds ht (by linarith [le_max_right u (t + 1)])),
      (glue m _ hb (hm.mono Ico_subset_Ici_self) hme).1⟩
  · obtain ⟨h1, h2⟩ := glue m b hb hm hme
    refine absurd ?_ (hns _ (b + u) q q' (2 * j) k' (by linarith) h1 ?_)
    · filter_upwards [hgerm, Ioo_mem_nhdsGT (show (0 : ℝ) < b by linarith)] with t ht ht'
      rw [h2 _ ⟨by linarith [ht'.2], by linarith [ht'.1]⟩, ← ht]
      congr 1
      ring
    · filter_upwards [Ioo_mem_nhdsGT hr] with t ht
      exact if_pos ht.2

/-- **A ray is infinite or runs into a special point.** -/
theorem exists_ray (hU : IsOpen U) (hF : IsNatural D.charts F U) {c : ℂ} (hc : c ∈ U) :
    (∃ h, D.IsHSeg h (Ici 0) ∧ h =ᶠ[𝓝[≥] 0] fun x : ℝ => F (x + c)) ∨
      ∃ L > 0, ∃ h, D.IsHSeg h (Ico 0 L) ∧ (h =ᶠ[𝓝[≥] 0] fun x : ℝ => F (x + c)) ∧
        ∃ q j, ∀ᶠ u in 𝓝[>] (0 : ℝ), h (L - u) = D.quarter q (2 * j) u := by
  obtain ⟨η, hη, hsub⟩ := Metric.isOpen_iff.1 hU c hc
  have hg : D.IsHSeg (fun x => F ((x : ℂ) + c)) (Ico 0 η) :=
    isHSeg_line hF c fun x hx => hsub (by
      simpa [dist_eq_norm, abs_of_nonneg hx.1] using hx.2)
  have hnear : ∀ {m : ℝ → X}, EqOn m (fun x => F ((x : ℂ) + c)) (Ico 0 η) →
      m =ᶠ[𝓝[≥] 0] fun x => F ((x : ℂ) + c) :=
    fun h => Filter.mem_of_superset (Ico_mem_nhdsGE hη) h
  rcases hg.exists_ray_or_germ hη with ⟨m, hm, he⟩ | ⟨b, hb, m, hm, he, q, k, hgerm⟩
  · exact Or.inl ⟨m, hm, hnear he⟩
  · obtain ⟨j, hj⟩ := D.even_of_germ hm
      (mem_of_superset (Ioo_mem_nhdsLT (hη.trans_le hb)) Ioo_subset_Ico_self) hgerm
    exact Or.inr ⟨b, hη.trans_le hb, m, hm, hnear he, q, j, by
      rw [two_mul, ← hj]; exact hgerm⟩

/-- **The rays near a ray of length `T` fill a natural rectangle.** -/
theorem exists_sweep (hU : IsOpen U) (hF : IsNatural D.charts F U) (hy : (y : ℂ) * I ∈ U)
    (hT : 0 < T) (hh : D.IsHSeg h (Icc 0 T))
    (hstart : h =ᶠ[𝓝[≥] 0] fun x : ℝ => F (x + y * I)) :
    ∃ δ > 0, ∃ Ψ : ℂ → X,
      IsNatural D.charts Ψ {z | z.re ∈ Ioo (-δ) (T + δ) ∧ |z.im - y| < δ} ∧
      Ψ =ᶠ[𝓝 ((y : ℂ) * I)] F ∧ ∀ x ∈ Icc 0 T, Ψ (x + y * I) = h x := by
  obtain ⟨δ, hδ, G₀, hG₀, hG₀h⟩ := hh.exists_strip hT.le
  set R := {z : ℂ | z.re ∈ Ioo (-δ) (T + δ) ∧ |z.im - y| < δ}
  have hΨ : IsNatural D.charts (fun z => G₀ (z - y * I)) R := by
    simpa [sub_eq_add_neg] using hG₀.comp_affine 1 (-(y * I)) (U := R) fun z hz => by
      simpa [R, sub_eq_add_neg] using hz
  refine ⟨δ, hδ, fun z => G₀ (z - y * I), hΨ, ?_, fun x hx => by simpa using hG₀h x hx⟩
  have hRo : IsOpen R := (isOpen_Ioo.preimage continuous_re).inter
    (isOpen_lt (continuous_im.sub continuous_const).abs continuous_const)
  have hc : (y : ℂ) * I ∈ R ∩ U := ⟨⟨⟨by simpa using hδ, by simp; linarith⟩, by simpa using hδ⟩, hy⟩
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 (hRo.inter hU) _ hc
  refine Filter.mem_of_superset (ball_mem_nhds _ hη) (eqOn_of_line
    (hΨ.mono fun z hz => (hball hz).1) (hF.mono fun z hz => (hball hz).2)
    (convex_ball _ _).isPreconnected (mem_ball_self hη) ?_)
  filter_upwards [hstart.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self),
    Ioo_mem_nhdsGT (lt_min hη hT)] with x hx hx'
  refine ⟨by simpa [dist_eq_norm, abs_of_pos hx'.1] using hx'.2.trans_le (min_le_left _ _), ?_⟩
  rw [add_sub_cancel_left, hG₀h x ⟨hx'.1.le, (hx'.2.trans_le (min_le_right _ _)).le⟩, hx,
    add_comm]

/-- **The rays past a special point.** The ray at height `w` runs into the special point `q` at
length `L` along the negative axis of the half disc `j'`, turned by `τ`; on the side `τ` the rays
continue along the positive axis, the prong `p`. -/
theorem exists_sweep_past (hU : IsOpen U) (hF : IsNatural D.charts F U) (hw : (w : ℂ) * I ∈ U)
    (hL : 0 < L) (hh : D.IsHSeg h (Ico 0 L))
    (hstart : h =ᶠ[𝓝[≥] 0] fun x : ℝ => F (x + w * I)) {q : D.Special} {j' : ℤ} {τ : ℤˣ}
    (hgerm : ∀ᶠ u : ℝ in 𝓝[>] 0, h (L - u) = D.halfMap q j' (-(((τ : ℤ) : ℂ) * u)))
    (hp : D.IsHSeg p (Ioi 0))
    (hpgerm : ∀ᶠ v : ℝ in 𝓝[>] 0, p v = D.halfMap q j' (((τ : ℤ) : ℂ) * v))
    (V : ℝ) :
    ∃ δ > 0, ∃ Ψ : ℂ → X, ∃ dom : Set ℂ,
      dom = {z | z.re ∈ Ioo (-δ) (L + V) ∧ ((τ : ℤ) : ℝ) * (z.im - w) ∈ Ico 0 δ ∧
        z ≠ L + w * I} ∧
      IsNatural D.charts Ψ dom ∧ Ψ =ᶠ[𝓝[dom] ((w : ℂ) * I)] F ∧
      (∀ x ∈ Ico 0 L, Ψ (x + w * I) = h x) ∧ ∀ v ∈ Ioo 0 V, Ψ (L + v + w * I) = p v := by
  set r := D.radius
  have hr : 0 < r := D.radius_pos
  obtain ⟨ε, hε, hεsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hgerm.and hpgerm)
  set u₀ := min (min (ε / 2) (r / 4)) (L / 2) with hu₀def
  have hu₀ : 0 < u₀ := lt_min (lt_min (half_pos hε) (by linarith)) (half_pos hL)
  have hu₁ : 2 * u₀ ≤ ε := by
    have := (min_le_left _ _).trans (min_le_left (ε / 2) (r / 4)) (a := u₀); linarith
  have hu₂ : 4 * u₀ ≤ r := by
    have := (min_le_left _ _).trans (min_le_right (ε / 2) (r / 4)) (a := u₀); linarith
  have hu₃ : 2 * u₀ ≤ L := by
    have := min_le_right (min (ε / 2) (r / 4)) (L / 2); linarith
  set V' := max V (2 * u₀)
  obtain ⟨δA, hδA, A, hA, hAF, hAh⟩ := exists_sweep hU hF hw (by linarith : 0 < L - u₀)
    (hh.mono fun x hx => ⟨hx.1, by linarith [hx.2]⟩) hstart
  obtain ⟨δB, hδB, B, hB, hBp⟩ := (hp.mono (s' := Icc u₀ V') fun v hv =>
    lt_of_lt_of_le hu₀ hv.1).exists_strip (by linarith [le_max_right V (2 * u₀)])
  set η := min (min δA δB) (u₀ / 2) with hηdef
  have hη : 0 < η := lt_min (lt_min hδA hδB) (half_pos hu₀)
  have hηA : η ≤ δA := (min_le_left _ _).trans (min_le_left _ _)
  have hηB : η ≤ δB := (min_le_left _ _).trans (min_le_right _ _)
  have hηu : 2 * η ≤ u₀ := by linarith [min_le_right (min δA δB) (u₀ / 2)]
  set t : ℂ := ((τ : ℤ) : ℂ)
  set c : ℂ := L + w * I with hc
  have hτ : ∀ x : ℝ, |((τ : ℤ) : ℝ) * x| = |x| := fun x => by
    rcases Int.units_eq_one_or τ with rfl | rfl <;> simp
  -- the three pieces on the band
  set band : Set ℂ := {z | ((τ : ℤ) : ℝ) * (z.im - w) ∈ Ico 0 η ∧ z ≠ c}
  have hband : ∀ z ∈ band, |z.im - w| < η := fun z hz => by
    rw [← hτ, abs_of_nonneg hz.1.1]; exact hz.1.2
  have hM : IsNatural D.charts (fun z => D.halfMap q j' (t * (z - c)))
      (band ∩ {z | |z.re - L| < u₀ + η}) := by
    refine ((D.isNatural_halfMap q j').comp_affine τ (-(t * c))
      fun z hz => ⟨?_, ?_, ?_⟩).congr fun z _ => by rw [mul_sub, sub_eq_add_neg]
    · have e : (t * z + -(t * c)).im = ((τ : ℤ) : ℝ) * (z.im - w) := by
        simp [t, hc]; ring
      rw [e]; exact hz.1.1.1
    · simp only
      rw [← sub_eq_add_neg, ← mul_sub]
      exact mul_ne_zero (Int.cast_ne_zero.2 τ.ne_zero) (sub_ne_zero.2 hz.1.2)
    · simp only
      rw [← sub_eq_add_neg, ← mul_sub, norm_mul,
        show ‖t‖ = 1 by rcases Int.units_eq_one_or τ with rfl | rfl <;> simp [t], one_mul]
      refine (norm_le_abs_re_add_abs_im _).trans_lt ?_
      have h1 : |z.re - L| < u₀ + η := hz.2
      have h2 := hband z hz.1
      simp only [hc, sub_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, sub_im,
        add_im, mul_im, mul_one, sub_zero, zero_add, add_zero]
      linarith
  have hA' : IsNatural D.charts A (band ∩ {z | z.re ∈ Ioo (-η) (L - u₀ + η)}) :=
    hA.mono fun z hz => ⟨⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩,
      (hband z hz.1).trans_le hηA⟩
  have hB' : IsNatural D.charts (fun z => B (z - c))
      (band ∩ {z | z.re ∈ Ioo (L + u₀ - η) (L + V')}) := by
    simpa [sub_eq_add_neg] using hB.comp_affine 1 (-c)
      (U := band ∩ {z | z.re ∈ Ioo (L + u₀ - η) (L + V')}) fun z hz => by
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · have := hz.2.1; simp [hc]; linarith
        · have := hz.2.2; simp [hc]; linarith
        · simpa [hc, sub_eq_add_neg] using (hband z hz.1).trans_le hηB
  have hpre : ∀ a b : ℝ, b ≤ L ∨ L ≤ a →
      IsPreconnected (band ∩ {z | z.re ∈ Ioo a b}) := by
    intro a b hab
    have : band ∩ {z | z.re ∈ Ioo a b} =
        (fun z : ℂ => ((τ : ℤ) : ℝ) * (z.im - w)) ⁻¹' Ico 0 η ∩ re ⁻¹' Ioo a b := by
      ext z
      refine ⟨fun hz => ⟨hz.1.1, hz.2⟩, fun hz => ⟨⟨hz.1, fun e => ?_⟩, hz.2⟩⟩
      have h2 := hz.2
      rw [mem_preimage, e] at h2
      simp [hc] at h2
      rcases hab with h | h <;> linarith [h2.1, h2.2]
    rw [this]
    refine Convex.isPreconnected (Convex.inter ?_ ((convex_Ioo _ _).linear_preimage reLm))
    intro z hz z' hz' a b ha hb hab
    have e : ((τ : ℤ) : ℝ) * ((a • z + b • z').im - w) =
        a * (((τ : ℤ) : ℝ) * (z.im - w)) + b * (((τ : ℤ) : ℝ) * (z'.im - w)) := by
      simp
      linear_combination ((τ : ℤ) : ℝ) * w * hab
    simp only [mem_preimage] at hz hz' ⊢
    rw [e]
    exact convex_Ico (0 : ℝ) η hz hz' ha hb hab
  -- the pieces agree on the overlaps
  have hAM : EqOn A (fun z => D.halfMap q j' (t * (z - c)))
      (band ∩ {z | z.re ∈ Ioo (L - u₀ - η) (L - u₀ + η)}) := by
    refine eqOn_of_line (z := ((L - u₀ : ℝ) : ℂ) + w * I)
      (hA'.mono fun z hz => ⟨hz.1, by linarith [hz.2.1], hz.2.2⟩)
      (hM.mono fun z hz => ⟨hz.1, show |z.re - L| < u₀ + η from
        abs_lt.2 ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩)
      (hpre _ _ (Or.inl (by linarith))) ?_ ?_
    · refine ⟨⟨by simp [hη], fun e => ?_⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
      have := congrArg re e
      simp [hc] at this
      linarith
    · filter_upwards [Ioo_mem_nhdsGT hη] with x hx
      have e : ((L - u₀ : ℝ) : ℂ) + w * I + x = ((L - u₀ + x : ℝ) : ℂ) + w * I := by push_cast; ring
      rw [e]
      refine ⟨⟨⟨by simp [hη], fun e' => ?_⟩, ⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩⟩,
        ?_⟩
      · have := congrArg re e'
        simp [hc] at this
        linarith [hx.2]
      -- to the right of `L - u₀` the map `A` is still the segment
      have hcon : EqOn (fun v : ℝ => A ((v : ℂ) + w * I)) h (Ico 0 (L - u₀ + η)) := by
        refine (isHSeg_line hA _ fun v hv => ⟨?_, ?_⟩).eqOn_of_start
          (hh.mono fun v hv => ⟨hv.1, by linarith [hv.2]⟩) isPreconnected_Ico
          ⟨le_rfl, by linarith⟩ Ico_subset_Ici_self ?_
        · simp; constructor <;> linarith [hv.1, hv.2]
        · simpa using hδA
        · filter_upwards [Ico_mem_nhdsGE (show (0 : ℝ) < L - u₀ by linarith)] with v hv
          exact hAh v ⟨hv.1, hv.2.le⟩
      rw [show A (((L - u₀ + x : ℝ) : ℂ) + w * I) = h (L - u₀ + x) from
        hcon ⟨by linarith [hx.1], by linarith [hx.2]⟩]
      have := (hεsub (show u₀ - x ∈ Ioo 0 ε from ⟨by linarith [hx.2], by linarith [hx.1]⟩)).1
      rw [show L - u₀ + x = L - (u₀ - x) by ring, this]
      congr 1
      simp [t, hc]
      ring
  have hMB : EqOn (fun z => D.halfMap q j' (t * (z - c))) (fun z => B (z - c))
      (band ∩ {z | z.re ∈ Ioo (L + u₀ - η) (L + u₀ + η)}) := by
    refine eqOn_of_line (z := ((L + u₀ : ℝ) : ℂ) + w * I)
      (hM.mono fun z hz => ⟨hz.1, show |z.re - L| < u₀ + η from
        abs_lt.2 ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩)
      (hB'.mono fun z hz => ⟨hz.1, hz.2.1, by linarith [hz.2.2, le_max_right V (2 * u₀)]⟩)
      (hpre _ _ (Or.inr (by linarith))) ?_ ?_
    · refine ⟨⟨by simp [hη], fun e => ?_⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
      have := congrArg re e
      simp [hc] at this
      linarith
    · filter_upwards [Ioo_mem_nhdsGT hη] with x hx
      have e : ((L + u₀ : ℝ) : ℂ) + w * I + x = ((L + u₀ + x : ℝ) : ℂ) + w * I := by push_cast; ring
      rw [e]
      refine ⟨⟨⟨by simp [hη], fun e' => ?_⟩, ⟨by simp; linarith [hx.1], by simp; linarith [hx.2]⟩⟩,
        ?_⟩
      · have := congrArg re e'
        simp [hc] at this
        linarith [hx.1]
      have h1 := (hεsub (show u₀ + x ∈ Ioo 0 ε from ⟨by linarith [hx.1], by linarith [hx.2]⟩)).2
      have e2 : ((L + u₀ + x : ℝ) : ℂ) + w * I - c = ((u₀ + x : ℝ) : ℂ) := by
        rw [hc]; push_cast; ring
      rw [e2, hBp _ ⟨by linarith [hx.1], by linarith [hx.2, le_max_right V (2 * u₀)]⟩, h1]
  -- the glued map
  set Ψ : ℂ → X := fun z => if z.re < L - u₀ then A z else
    if z.re ≤ L + u₀ then D.halfMap q j' (t * (z - c)) else B (z - c) with hΨdef
  set dom := {z : ℂ | z.re ∈ Ioo (-η) (L + V) ∧ ((τ : ℤ) : ℝ) * (z.im - w) ∈ Ico 0 η ∧ z ≠ c}
  have eA : ∀ z ∈ band, z.re < L - u₀ + η → Ψ z = A z := fun z hz hlt => by
    by_cases h1 : z.re < L - u₀
    · simp [hΨdef, h1]
    · simp only [hΨdef, h1, if_false, if_pos (by linarith : z.re ≤ L + u₀)]
      exact (hAM ⟨hz, by linarith, hlt⟩).symm
  have eM : ∀ z ∈ band, |z.re - L| < u₀ + η → Ψ z = D.halfMap q j' (t * (z - c)) := fun z hz h2 => by
    rw [abs_lt] at h2
    by_cases h1 : z.re < L - u₀
    · simp only [hΨdef, h1, if_true]
      exact hAM ⟨hz, by linarith [h2.1], by linarith⟩
    · by_cases h3 : z.re ≤ L + u₀
      · simp [hΨdef, h1, h3]
      · simp only [hΨdef, h1, h3, if_false]
        exact (hMB ⟨hz, by linarith, by linarith [h2.2]⟩).symm
  refine ⟨η, hη, Ψ, dom, rfl, ?_, ?_, fun x hx => ?_, fun v hv => ?_⟩
  · refine IsNatural.of_nhdsWithin fun z hz => ?_
    have hzb : z ∈ band := hz.2
    have hopen : ∀ {P : ℝ → Prop}, IsOpen {x | P x} → P z.re →
        {v | v ∈ dom ∧ P v.re} ∈ 𝓝[dom] z := fun {P} hP hPz =>
      inter_mem_nhdsWithin dom ((hP.preimage continuous_re).mem_nhds hPz)
    rcases lt_or_ge z.re (L - u₀ + η) with h1 | h1
    · exact ⟨{v | v ∈ dom ∧ v.re < L - u₀ + η}, ⟨hz, h1⟩, hopen isOpen_Iio h1,
        (hA'.mono fun v (hv : _ ∧ _) => ⟨hv.1.2, hv.1.1.1, hv.2⟩).congr
          fun v (hv : _ ∧ _) => (eA v hv.1.2 hv.2).symm⟩
    rcases lt_or_ge (|z.re - L|) (u₀ + η) with h2 | h2
    · exact ⟨{v | v ∈ dom ∧ |v.re - L| < u₀ + η}, ⟨hz, h2⟩,
        hopen (isOpen_lt (continuous_id.sub continuous_const).abs continuous_const) h2,
        (hM.mono fun v (hv : _ ∧ _) => ⟨hv.1.2, hv.2⟩).congr
          fun v (hv : _ ∧ _) => (eM v hv.1.2 hv.2).symm⟩
    have h3 : L + u₀ < z.re := by
      rcases le_total (z.re - L) 0 with h | h
      · rw [abs_of_nonpos h] at h2; linarith
      · rw [abs_of_nonneg h] at h2; linarith
    refine ⟨{v | v ∈ dom ∧ L + u₀ < v.re}, ⟨hz, h3⟩, hopen isOpen_Ioi h3,
      (hB'.mono fun v (hv : _ ∧ _) => ⟨hv.1.2, by linarith [hv.2],
        by linarith [hv.1.1.2, le_max_left V (2 * u₀)]⟩).congr fun v (hv : _ ∧ _) => ?_⟩
    simp [hΨdef, show ¬ v.re < L - u₀ by linarith [hv.2], not_le.2 hv.2]
  · filter_upwards [eventually_mem_nhdsWithin, hAF.filter_mono nhdsWithin_le_nhds,
      mem_nhdsWithin_of_mem_nhds ((isOpen_Iio.preimage continuous_re).mem_nhds
        (show ((w : ℂ) * I).re ∈ Iio (L - u₀) by simp; linarith))] with z hz h1 h2
    rw [eA z hz.2 (by linarith [show z.re < L - u₀ from h2]), h1]
  · have hb : ((x : ℂ) + w * I) ∈ band := by
      refine ⟨by simp [hη], fun e => ?_⟩
      have := congrArg re e
      simp [hc] at this
      linarith [hx.2]
    rcases le_or_gt x (L - u₀) with h1 | h1
    · rw [eA _ hb (by simp; linarith)]
      exact hAh x ⟨hx.1, h1⟩
    · rw [eM _ hb (by simp [abs_lt]; constructor <;> linarith [hx.2])]
      have := (hεsub (show L - x ∈ Ioo 0 ε from ⟨by linarith [hx.2], by linarith⟩)).1
      rw [sub_sub_cancel] at this
      rw [this]
      congr 1
      simp [t, hc]
      ring
  · have e2 : ((L : ℂ) + v + w * I) - c = (v : ℂ) := by rw [hc]; ring
    have hb : ((L : ℂ) + v + w * I) ∈ band := by
      refine ⟨by simp [hη], fun e => ?_⟩
      rw [e, sub_self] at e2
      exact hv.1.ne (by exact_mod_cast e2)
    rcases le_or_gt v u₀ with h1 | h1
    · rw [eM _ hb (by simp [abs_lt]; constructor <;> linarith [hv.1]), e2]
      exact ((hεsub (show v ∈ Ioo 0 ε from ⟨hv.1, by linarith⟩)).2).symm
    · have : Ψ ((L : ℂ) + v + w * I) = B ((L : ℂ) + v + w * I - c) := by
        simp [hΨdef, show ¬ L + v < L - u₀ by linarith, not_le.2 h1]
      rw [this, e2]
      exact hBp v ⟨h1.le, hv.2.le.trans (le_max_left _ _)⟩

end Surface.FlatCover
