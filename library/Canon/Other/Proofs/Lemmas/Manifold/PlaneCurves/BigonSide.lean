import Canon.Other.Proofs.Lemmas.Manifold.PlaneCurves.ArcTube
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscSuperset
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.Bigon
import Canon.Other.Proofs.Lemmas.Topology.Plane.DiscChain

/-!
# The lower side of a bigon

A bigon of two sets of the plane which are regular curves crossing at the corners, with no points of
the first on the open lower side or running into a corner from inside, lies on one side of its lower
side: in suitable coordinates of the plane the lower side is the segment `[-1, 1]` of the axis, near
it the second set is the axis and the disc lies above.

## Main definitions

* `Canon.PlaneCurves.IsPushBigon`

## Main results

* `Canon.PlaneCurves.IsPushBigon.exists_straight_side`
-/

noncomputable section

open Complex Set Filter Function Metric
open scoped Topology ContDiff Manifold ComplexConjugate

namespace Canon.PlaneCurves

/-- A bigon in the plane that can be pushed: its sides lie on regular curves which cross at the
corners, the first set misses the open lower side and runs into no corner from inside. -/
structure IsPushBigon (A B : Set ℂ) (g : ℂ → ℂ) : Prop where
  isBigon : Sutured.IsBigon A B g
  isClosed_left : IsClosed A
  isClosed_right : IsClosed B
  regular_left : ∀ x ∈ A, IsRegularCurveAt A x
  regular_right : ∀ x ∈ B, IsRegularCurveAt B x
  crosses : ∀ z : ℂ, z = 1 ∨ z = -1 → CrossesAt A B (g z)
  lower_notMem : ∀ z : ℂ, ‖z‖ = 1 → z.im < 0 → g z ∉ A
  notMem_closure : ∀ z : ℂ, z = 1 ∨ z = -1 → g z ∉ closure (A ∩ g '' ball 0 1)

/-- The segment `[-1, 1]` of the axis. -/
abbrev unitSegment : Set ℂ := ofReal '' Icc (-1 : ℝ) 1

variable {A B : Set ℂ} {g : ℂ → ℂ}

/-- A point of the segment is real and between `-1` and `1`. -/
theorem mem_unitSegment {z : ℂ} : z ∈ unitSegment ↔ z.im = 0 ∧ z.re ∈ Icc (-1 : ℝ) 1 :=
  ⟨fun ⟨x, hx, e⟩ => e ▸ ⟨ofReal_im x, by simpa using hx⟩,
    fun h => ⟨z.re, h.2, Complex.ext (by simp) (by simp [h.1])⟩⟩

/-- A change of coordinates carries such a bigon to one of the pulled back sets. -/
theorem IsPushBigon.preimage (h : IsPushBigon A B g) (J : ℂ ≃ₘ[ℝ] ℂ) :
    IsPushBigon (J ⁻¹' A) (J ⁻¹' B) (J.symm ∘ g) := by
  have hJ : ContDiff ℝ ∞ J := J.contMDiff.contDiff
  have hd : ∀ x, Surjective (fderiv ℝ J x) := fun x => by
    have := (J.mfderivToContinuousLinearEquiv (by simp) x).surjective
    rwa [← mfderiv_eq_fderiv]
  have hb : J.symm '' (g '' ball 0 1) = J.symm ∘ g '' ball 0 1 := (image_comp _ _ _).symm
  exact
    { isBigon :=
        ⟨⟨J.symm.continuous.comp_continuousOn h.isBigon.isDiscMap.continuousOn,
            J.symm.injective.comp_injOn h.isBigon.isDiscMap.injOn⟩,
          fun z hz => by simpa using h.isBigon.upper hz,
          fun z hz => by simpa using h.isBigon.lower hz⟩
      isClosed_left := h.isClosed_left.preimage J.continuous
      isClosed_right := h.isClosed_right.preimage J.continuous
      regular_left := fun x hx =>
        (h.regular_left _ hx).preimage isOpen_univ hJ.contDiffOn (mem_univ x) (hd x)
      regular_right := fun x hx =>
        (h.regular_right _ hx).preimage isOpen_univ hJ.contDiffOn (mem_univ x) (hd x)
      crosses := fun z hz => CrossesAt.preimage isOpen_univ hJ.contDiffOn (mem_univ _) (hd _)
        (by simpa using h.crosses z hz)
      lower_notMem := fun z h1 h2 => by simpa using h.lower_notMem z h1 h2
      notMem_closure := fun z hz hc => h.notMem_closure z hz <| by
        have := image_closure_subset_closure_image J.continuous (mem_image_of_mem J hc)
        rw [comp_apply, J.apply_symm_apply] at this
        refine closure_mono ?_ this
        rintro _ ⟨_, ⟨hxA, w, hw, rfl⟩, rfl⟩
        exact ⟨hxA, w, hw, by simp⟩ }

variable (h : IsPushBigon A B g) (hg0 : g (-1) = -1) (hg1 : g 1 = 1)
  (hlow : g '' {z | ‖z‖ = 1 ∧ z.im ≤ 0} = unitSegment)
  (hB : ∀ᶠ z in 𝓝ˢ unitSegment, z ∈ B ↔ z.im = 0)

include h hlow in
private lemma sphere_cases {z : ℂ} (hz : ‖z‖ = 1) :
    g z ∈ unitSegment ∨ (0 < z.im ∧ g z ∈ A ∧ g z ∉ unitSegment) := by
  rcases le_or_gt z.im 0 with hi | hi
  · exact .inl (hlow ▸ mem_image_of_mem g ⟨hz, hi⟩)
  · refine .inr ⟨hi, h.isBigon.upper ⟨hz, hi.le⟩, fun hs => ?_⟩
    obtain ⟨w, ⟨hw, hwi⟩, e⟩ := hlow.symm ▸ hs
    have := h.isBigon.isDiscMap.injOn (by simp [hw]) (by simp [hz]) e
    exact hi.not_ge (this ▸ hwi)

include h in
private lemma subset_ball_or_disjoint {L : Set ℂ} (hL : IsPreconnected L)
    (hdisj : Disjoint L (g '' sphere 0 1)) :
    L ⊆ g '' ball 0 1 ∨ Disjoint L (g '' closedBall 0 1) := by
  have hd := h.isBigon.isDiscMap
  have ho : IsOpen (g '' ball 0 1) := isOpen_image_of_continuousOn_injOn isOpen_ball
    (hd.continuousOn.mono ball_subset_closedBall) (hd.injOn.mono ball_subset_closedBall)
  have hc : IsClosed (g '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image_of_continuousOn hd.continuousOn).isClosed
  refine (hL.subset_or_subset ho hc.isOpen_compl
    (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) fun x hx => ?_).imp id
      fun h' => disjoint_left.2 fun x hx => h' hx
  by_cases hxD : x ∈ g '' closedBall 0 1
  · obtain ⟨z, hz, rfl⟩ := hxD
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hlt | he
    · exact .inl (mem_image_of_mem g (mem_ball_zero_iff.2 hlt))
    · exact absurd (mem_image_of_mem g (mem_sphere_zero_iff_norm.2 he)) (disjoint_left.1 hdisj hx)
  · exact .inr hxD

include h hg0 hg1 hlow hB in
/-- Near a corner the disc is on one side of the axis. -/
private lemma eventually_side_corner {c : ℝ} (hc : c = 1 ∨ c = -1) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ᶠ z : ℂ in 𝓝 (c : ℂ),
      z ∈ g '' closedBall 0 1 → z ∈ unitSegment ∨ 0 < s * z.im := by
  have hd := h.isBigon.isDiscMap
  have hgc : g c = c := by rcases hc with rfl | rfl <;> simp [hg0, hg1]
  have hc2 : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  have hcσ : (c : ℂ) ∈ unitSegment :=
    ⟨c, by rcases hc with rfl | rfl <;> norm_num, rfl⟩
  have hx : CrossesAt A B (c : ℂ) := by
    rw [← hgc]
    exact h.crosses _ (by rcases hc with rfl | rfl <;> simp)
  obtain ⟨ψ, hcψ, -, -, hψA, hψB⟩ := hx.exists_crossChart
  have hψc : ψ c = (0, 0) := Prod.ext
    ((hψA _ hcψ).1 (hgc ▸ h.isBigon.upper
      (show ‖(c : ℂ)‖ = 1 ∧ (0 : ℝ) ≤ (c : ℂ).im by rcases hc with rfl | rfl <;> simp)))
    ((hψB _ hcψ).1 (hgc ▸ h.isBigon.lower
      (show ‖(c : ℂ)‖ = 1 ∧ (c : ℂ).im ≤ 0 by rcases hc with rfl | rfl <;> simp)))
  -- the two germs of the rim
  set p : ℝ → ℝ → ℂ := fun k t => ⟨c * Real.cos t, k * Real.sin t⟩
  have hpn : ∀ k : ℝ, (k = 1 ∨ k = -1) → ∀ t, ‖p k t‖ = 1 := fun k hk t => by
    rw [Complex.norm_def, normSq_mk]
    rw [show c * Real.cos t * (c * Real.cos t) + k * Real.sin t * (k * Real.sin t) = 1 by
      rcases hk with rfl | rfl <;> linear_combination
        (Real.cos t) ^ 2 * hc2 + Real.sin_sq_add_cos_sq t]
    exact Real.sqrt_one
  have hpc : ∀ k, Continuous (p k) := fun k => by
    have : p k = fun t => ((c * Real.cos t : ℝ) : ℂ) + ((k * Real.sin t : ℝ) : ℂ) * I :=
      funext fun t => mk_eq_add_mul_I _ _
    rw [this]; fun_prop
  have hgp : ∀ k : ℝ, (k = 1 ∨ k = -1) → Continuous fun t => g (p k t) := fun k hk =>
    hd.continuousOn.comp_continuous (hpc k) fun t => mem_closedBall_zero_iff.2 (hpn k hk t).le
  have hp0 : ∀ k, g (p k 0) = c := fun k => by
    rw [show p k 0 = (c : ℂ) by apply Complex.ext <;> simp [p]]
    exact hgc
  have hev : ∀ k : ℝ, (k = 1 ∨ k = -1) → ∀ᶠ t in 𝓝 (0 : ℝ), g (p k t) ∈ ψ.source := fun k hk =>
    (hgp k hk).continuousAt.preimage_mem_nhds ((hp0 k).symm ▸ ψ.open_source.mem_nhds hcψ)
  obtain ⟨η, hη, hηs⟩ := Metric.eventually_nhds_iff.1 ((hev 1 (.inl rfl)).and (hev (-1) (.inr rfl)))
  set θ := min (η / 2) 1
  have hθ : 0 < θ := lt_min (half_pos hη) one_pos
  have hθπ : θ < Real.pi := (min_le_right _ _).trans_lt (by linarith [Real.two_le_pi])
  have hsrc : ∀ t ∈ Icc 0 θ, g (p 1 t) ∈ ψ.source ∧ g (p (-1) t) ∈ ψ.source := fun t ht =>
    hηs (by rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]; linarith [ht.2, min_le_left (η / 2) 1])
  have hsin : ∀ t ∈ Ioc 0 θ, 0 < Real.sin t := fun t ht =>
    Real.sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans_lt hθπ)
  have hne : ∀ k : ℝ, (k = 1 ∨ k = -1) → ∀ t ∈ Ioc 0 θ, g (p k t) ≠ c := fun k hk t ht e => by
    rw [← hp0 k] at e
    have := congrArg Complex.im (hd.injOn (mem_closedBall_zero_iff.2 (hpn k hk t).le)
      (mem_closedBall_zero_iff.2 (hpn k hk 0).le) e)
    simp [p] at this
    rcases this with h' | h'
    · rcases hk with rfl | rfl <;> norm_num at h'
    · exact (hsin t ht).ne' h'
  set a : ℝ → ℝ := fun t => (ψ (g (p (-1) t))).1
  set b : ℝ → ℝ := fun t => (ψ (g (p 1 t))).2
  have hab : ContinuousOn a (Icc 0 θ) ∧ ContinuousOn b (Icc 0 θ) :=
    ⟨continuous_fst.comp_continuousOn
      (ψ.continuousOn.comp (hgp (-1) (.inr rfl)).continuousOn fun t ht => (hsrc t ht).2),
    continuous_snd.comp_continuousOn
      (ψ.continuousOn.comp (hgp 1 (.inl rfl)).continuousOn fun t ht => (hsrc t ht).1)⟩
  have hup : ∀ t ∈ Icc 0 θ, (ψ (g (p 1 t))).1 = 0 ∧ (ψ (g (p (-1) t))).2 = 0 := fun t ht => by
    have hs : 0 ≤ Real.sin t :=
      Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans hθπ.le)
    exact ⟨(hψA _ (hsrc t ht).1).1 (h.isBigon.upper ⟨hpn 1 (.inl rfl) t, by simpa [p] using hs⟩),
      (hψB _ (hsrc t ht).2).1 (h.isBigon.lower ⟨hpn _ (.inr rfl) t, by simpa [p] using hs⟩)⟩
  have ha0 : ∀ t ∈ Ioc 0 θ, a t ≠ 0 ∧ b t ≠ 0 := fun t ht => by
    have hI := Ioc_subset_Icc_self ht
    refine ⟨fun e => hne (-1) (.inr rfl) t ht (ψ.injOn (hsrc t hI).2 hcψ ?_),
      fun e => hne 1 (.inl rfl) t ht (ψ.injOn (hsrc t hI).1 hcψ ?_)⟩ <;> rw [hψc]
    exacts [Prod.ext e (hup t hI).2, Prod.ext (hup t hI).1 e]
  have hsgn : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 θ) → (∀ t ∈ Ioc 0 θ, f t ≠ 0) →
      ∃ σ : ℝ, σ ≠ 0 ∧ ∀ t ∈ Ioc 0 θ, 0 < σ * f t := fun f hf hf0 => by
    refine ⟨f θ, hf0 θ (right_mem_Ioc.2 hθ), fun t ht => ?_⟩
    by_contra hle
    obtain ⟨r, hr, hr0⟩ : (0 : ℝ) ∈ (fun u => f θ * f u) '' uIcc t θ :=
      intermediate_value_uIcc (continuousOn_const.mul (hf.mono
        (by rw [uIcc_of_le ht.2]; exact Icc_subset_Icc ht.1.le le_rfl)))
        (mem_uIcc.2 (.inl ⟨not_lt.1 hle, mul_self_nonneg _⟩))
    rw [uIcc_of_le ht.2] at hr
    exact hf0 r ⟨ht.1.trans_le hr.1, hr.2⟩
      ((mul_eq_zero.1 hr0).resolve_left (hf0 θ (right_mem_Ioc.2 hθ)))
  obtain ⟨σa, hσa, hapos⟩ := hsgn a hab.1 fun t ht => (ha0 t ht).1
  obtain ⟨σb, hσb, hbpos⟩ := hsgn b hab.2 fun t ht => (ha0 t ht).2
  -- a square that meets the rim only in the germs
  set R := g '' {z | ‖z‖ = 1 ∧ c * z.re ≤ Real.cos θ}
  have hRc : IsClosed R := by
    refine (IsCompact.image_of_continuousOn ?_ (hd.continuousOn.mono fun z hz => ?_)).isClosed
    · exact (isCompact_sphere (0 : ℂ) 1).of_isClosed_subset
        ((isClosed_eq continuous_norm continuous_const).inter
          (isClosed_le (continuous_const.mul continuous_re) continuous_const))
        fun z hz => mem_sphere_zero_iff_norm.2 hz.1
    · exact mem_closedBall_zero_iff.2 hz.1.le
  have hcR : (c : ℂ) ∉ R := by
    rintro ⟨z, ⟨hz, hz'⟩, e⟩
    obtain rfl := hd.injOn (mem_closedBall_zero_iff.2 hz.le) (mem_closedBall_zero_iff.2
      (show ‖(c : ℂ)‖ ≤ 1 by rcases hc with rfl | rfl <;> simp)) (e.trans hgc.symm)
    rw [ofReal_re, hc2, ← Real.cos_zero] at hz'
    exact (Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hθπ.le hθ).not_ge hz'
  have hσN : ∀ᶠ z in 𝓝 (c : ℂ), z ∈ B ↔ z.im = 0 := eventually_nhdsSet_iff_forall.1 hB _ hcσ
  have haim : ∀ᶠ x in 𝓝 (0 : ℝ), 0 < σa * x → ∃ t ∈ Icc 0 θ, a t = x := by
    have hθa : 0 < σa * a θ := hapos θ (right_mem_Ioc.2 hθ)
    have hlim : Tendsto (fun x => σa * x) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_mul σa).tendsto 0
    filter_upwards [hlim.eventually (eventually_lt_nhds hθa)] with x hx hx0
    have h0 : σa * a 0 = 0 := by simp [a, hp0, hψc]
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc hθ.le (continuousOn_const.mul hab.1)
      (show σa * x ∈ Icc (σa * a 0) (σa * a θ) from ⟨by rw [h0]; exact hx0.le, hx.le⟩)
    exact ⟨t, ht, mul_left_cancel₀ hσa he⟩
  have hgood : ∀ᶠ q in 𝓝 ((0, 0) : ℝ × ℝ), q ∈ ψ.target ∧ ψ.symm q ∉ R ∧
      (ψ.symm q ∈ B ↔ (ψ.symm q).im = 0) ∧ (0 < σa * q.1 → ∃ t ∈ Icc 0 θ, a t = q.1) := by
    rw [← hψc]
    have ht : Tendsto ψ.symm (𝓝 (ψ c)) (𝓝 (c : ℂ)) := by
      have := (ψ.continuousAt_symm (ψ.map_source hcψ)).tendsto
      rwa [ψ.left_inv hcψ] at this
    refine (ψ.open_target.eventually_mem (ψ.map_source hcψ)).and
      ((ht.eventually (hRc.isOpen_compl.eventually_mem hcR)).and ((ht.eventually hσN).and ?_))
    rw [hψc]
    exact (continuous_fst.tendsto' ((0, 0) : ℝ × ℝ) (0 : ℝ) rfl).eventually haim
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hgood
  -- the part of the square off the germs
  set L : Set (ℝ × ℝ) :=
    (ball 0 r ∩ {q | σa * q.1 < 0}) ∪ (ball 0 r ∩ {q | σb * q.2 < 0})
  have hL : IsPreconnected L := by
    have key : ∀ s : ℝ × ℝ →ₗ[ℝ] ℝ, Convex ℝ (ball (0 : ℝ × ℝ) r ∩ {q | s q < 0}) := fun s =>
      (convex_ball _ _).inter (convex_halfSpace_lt s.isLinear 0)
    have hx : ((-(r / 2) * σa / |σa|, -(r / 2) * σb / |σb|) : ℝ × ℝ) ∈ ball (0 : ℝ × ℝ) r := by
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
      simp [abs_of_pos hr, hσa, hσb]
      linarith
    have hmem : ∀ σ : ℝ, σ ≠ 0 → σ * (-(r / 2) * σ / |σ|) < 0 := fun σ hσ => by
      rw [show σ * (-(r / 2) * σ / |σ|) = -(r / 2) * (σ * σ / |σ|) by ring]
      exact mul_neg_of_neg_of_pos (by linarith) (div_pos (mul_self_pos.2 hσ) (abs_pos.2 hσ))
    exact IsPreconnected.union (-(r / 2) * σa / |σa|, -(r / 2) * σb / |σb|) ⟨hx, hmem σa hσa⟩
      ⟨hx, hmem σb hσb⟩ (key (σa • LinearMap.fst ℝ ℝ ℝ)).isPreconnected
      (key (σb • LinearMap.snd ℝ ℝ ℝ)).isPreconnected
  have hLrim : ∀ q ∈ L, ψ.symm q ∉ g '' sphere 0 1 := fun q hq ⟨z, hz, e⟩ => by
    rw [mem_sphere_zero_iff_norm] at hz
    have hqb : q ∈ ball (0 : ℝ × ℝ) r := hq.elim And.left And.left
    obtain ⟨hqt, hqR, -⟩ := hball q hqb
    rcases le_or_gt (c * z.re) (Real.cos θ) with hle | hgt
    · exact hqR ⟨z, ⟨hz, hle⟩, e⟩
    set t := Real.arccos (c * z.re)
    have hle1 : c * z.re ≤ 1 := by
      have := abs_re_le_norm z
      rcases hc with rfl | rfl <;> linarith [(abs_le.1 (hz ▸ this)).1, (abs_le.1 (hz ▸ this)).2]
    have hge1 : -1 ≤ c * z.re := by linarith [Real.neg_one_le_cos θ]
    have ht : t ∈ Icc 0 θ := by
      refine ⟨Real.arccos_nonneg _, ?_⟩
      rw [← Real.arccos_cos hθ.le hθπ.le]
      exact Real.arccos_le_arccos hgt.le
    have hsin' : Real.sin t = |z.im| := by
      rw [Real.sin_arccos, ← Real.sqrt_sq_eq_abs]
      congr 1
      have := normSq_eq_norm_sq z
      rw [hz, normSq_apply] at this
      linear_combination -this - z.re ^ 2 * hc2
    have hzp : z = p 1 t ∨ z = p (-1) t := by
      have hre : c * Real.cos t = z.re := by
        rw [Real.cos_arccos hge1 hle1, ← mul_assoc, hc2, one_mul]
      rcases le_total 0 z.im with hi | hi
      · exact .inl (Complex.ext (by simp [p, hre]) (by simp [p, hsin', abs_of_nonneg hi]))
      · exact .inr (Complex.ext (by simp [p, hre]) (by simp [p, hsin', abs_of_nonpos hi]))
    have hqψ : ψ (ψ.symm q) = q := ψ.right_inv hqt
    rcases eq_or_lt_of_le ht.1 with ht0 | ht0
    · have : g z = c := by rcases hzp with hz' | hz' <;> rw [hz', ← ht0, hp0]
      rw [← e, this, hψc] at hqψ
      subst hqψ
      rcases hq with ⟨-, h'⟩ | ⟨-, h'⟩ <;> simp at h'
    rw [← e] at hqψ
    rcases hzp with hz' | hz' <;> rw [hz'] at hqψ <;> rcases hq with ⟨-, h'⟩ | ⟨-, h'⟩ <;>
      rw [mem_ofPred_eq, ← hqψ] at h'
    · simp [(hup t ht).1] at h'
    · exact (hbpos t ⟨ht0, ht.2⟩).le.not_gt h'
    · exact (hapos t ⟨ht0, ht.2⟩).le.not_gt h'
    · simp [(hup t ht).2] at h'
  have hLsub : L ⊆ ψ.target := fun q hq => (hball q (hq.elim And.left And.left)).1
  have hLout : Disjoint (ψ.symm '' L) (g '' closedBall 0 1) := by
    refine (subset_ball_or_disjoint h (hL.image _ (ψ.continuousOn_symm.mono hLsub))
      (disjoint_left.2 ?_)).resolve_left fun hin => ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact hLrim q hq
    refine h.notMem_closure c (by rcases hc with rfl | rfl <;> simp) ?_
    rw [hgc]
    refine mem_closure_of_tendsto (f := fun x : ℝ => ψ.symm (0, -(x * σb))) (b := 𝓝[>] (0 : ℝ))
      ?_ ?_
    · have h1 : Tendsto (fun x : ℝ => ((0 : ℝ), -(x * σb))) (𝓝[>] 0) (𝓝 ((0, 0) : ℝ × ℝ)) :=
        Tendsto.mono_left ((by fun_prop : Continuous fun x : ℝ => ((0 : ℝ), -(x * σb))).tendsto' 0 _
          (by simp)) nhdsWithin_le_nhds
      have h2 := (ψ.continuousAt_symm (ψ.map_source hcψ)).tendsto
      rw [ψ.left_inv hcψ, hψc] at h2
      exact h2.comp h1
    · have hev' : ∀ᶠ x : ℝ in 𝓝[>] 0, ((0 : ℝ), -(x * σb)) ∈ ball (0 : ℝ × ℝ) r :=
        (Tendsto.mono_left ((by fun_prop : Continuous fun x : ℝ => ((0 : ℝ), -(x * σb))).tendsto' 0
          (0 : ℝ × ℝ) (by simp)) nhdsWithin_le_nhds).eventually (ball_mem_nhds _ hr)
      filter_upwards [hev', self_mem_nhdsWithin] with x hx (hx0 : 0 < x)
      have hmem : ((0 : ℝ), -(x * σb)) ∈ L := .inr ⟨hx, by
        show σb * -(x * σb) < 0
        nlinarith [mul_pos hx0 (mul_self_pos.2 hσb)]⟩
      refine ⟨(hψA _ (ψ.map_target (hLsub hmem))).2 ?_, hin (mem_image_of_mem _ hmem)⟩
      rw [ψ.right_inv (hLsub hmem)]
  -- the side in the plane
  set T : Set (ℝ × ℝ) := ball 0 r ∩ {q | 0 < σb * q.2}
  have hT : IsPreconnected ((fun q => (ψ.symm q).im) '' T) := by
    refine (((convex_ball _ _).inter (convex_halfSpace_gt (σb • LinearMap.snd ℝ ℝ ℝ).isLinear
      0)).isPreconnected.image _ (continuous_im.comp_continuousOn
        (ψ.continuousOn_symm.mono fun q hq => (hball q hq.1).1)))
  have hT0 : ∀ q ∈ T, (ψ.symm q).im ≠ 0 := fun q hq e => by
    obtain ⟨hqt, -, hqB, -⟩ := hball q hq.1
    have := (hψB _ (ψ.map_target hqt)).1 (hqB.2 e)
    rw [ψ.right_inv hqt] at this
    simp [T, this] at hq
  obtain ⟨s, hs, hsT⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ q ∈ T, 0 < s * (ψ.symm q).im := by
    rcases hT.subset_or_subset isOpen_Ioi isOpen_Iio
      (disjoint_left.2 fun x (h1 : 0 < x) (h2 : x < 0) => lt_asymm h1 h2)
      (by rintro _ ⟨q, hq, rfl⟩; exact (hT0 q hq).lt_or_gt.symm) with h' | h'
    · exact ⟨1, .inl rfl, fun q hq => by simpa using h' ⟨q, hq, rfl⟩⟩
    · exact ⟨-1, .inr rfl, fun q hq => by simpa using h' ⟨q, hq, rfl⟩⟩
  refine ⟨s, hs, ?_⟩
  filter_upwards [ψ.open_source.mem_nhds hcψ, (ψ.continuousAt hcψ).preimage_mem_nhds
    (isOpen_ball.mem_nhds (show ψ c ∈ ball (0 : ℝ × ℝ) r by rw [hψc]; exact mem_ball_self hr))]
    with z hz (hzr : ψ z ∈ ball (0 : ℝ × ℝ) r) hzD
  have hzL : ψ z ∉ L := fun hl =>
    disjoint_left.1 hLout ⟨_, hl, ψ.left_inv hz⟩ hzD
  simp only [L, mem_union, mem_inter_iff, hzr, true_and, mem_ofPred_eq, not_or, not_lt] at hzL
  rcases hzL.2.lt_or_eq with h2 | h2
  · right
    simpa [ψ.left_inv hz] using hsT (ψ z) ⟨hzr, h2⟩
  left
  have hz2 : (ψ z).2 = 0 := (mul_eq_zero.1 h2.symm).resolve_left hσb
  rcases hzL.1.lt_or_eq with h1 | h1
  · obtain ⟨t, ht, hta⟩ := (hball _ hzr).2.2.2 h1
    have : g (p (-1) t) = z := ψ.injOn (hsrc t ht).2 hz
      (Prod.ext hta (by rw [(hup t ht).2, hz2]))
    rw [← this]
    exact hlow ▸ mem_image_of_mem g ⟨hpn _ (.inr rfl) t, by
      simpa [p] using Real.sin_nonneg_of_nonneg_of_le_pi ht.1 (ht.2.trans hθπ.le)⟩
  · have : z = c := ψ.injOn hz hcψ
      (by rw [hψc]; exact Prod.ext ((mul_eq_zero.1 h1.symm).resolve_left hσa) hz2)
    exact this ▸ hcσ

include h hg0 hg1 hlow hB in
/-- Near a point of the lower side the disc is on one side of the axis. -/
private lemma eventually_side {x : ℂ} (hx : x ∈ unitSegment) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ᶠ z : ℂ in 𝓝 x,
      z ∈ g '' closedBall 0 1 → z ∈ unitSegment ∨ 0 < s * z.im := by
  have hd := h.isBigon.isDiscMap
  obtain ⟨t, ht, rfl⟩ := hx
  rcases ht.1.eq_or_lt with rfl | h1
  · exact eventually_side_corner h hg0 hg1 hlow hB (.inr rfl)
  rcases ht.2.eq_or_lt with rfl | h2
  · exact eventually_side_corner h hg0 hg1 hlow hB (.inl rfl)
  set U := g '' {z | ‖z‖ = 1 ∧ 0 ≤ z.im}
  have hU : IsClosed U :=
    (((isCompact_sphere (0 : ℂ) 1).of_isClosed_subset
      ((isClosed_eq continuous_norm continuous_const).inter
        (isClosed_le continuous_const continuous_im))
      fun z hz => mem_sphere_zero_iff_norm.2 hz.1).image_of_continuousOn
        (hd.continuousOn.mono fun z hz => mem_closedBall_zero_iff.2 hz.1.le)).isClosed
  have htU : (t : ℂ) ∉ U := by
    rintro ⟨z, ⟨hz, hzi⟩, e⟩
    obtain ⟨w, ⟨hw, hwi⟩, ew⟩ := hlow.superset (mem_image_of_mem ofReal ht)
    obtain rfl : w = z := hd.injOn (by simp [hw]) (by simp [hz]) (ew.trans e.symm)
    have hre : w.re = 1 ∨ w.re = -1 := by
      have := normSq_eq_norm_sq w
      rw [hw, normSq_apply, le_antisymm hwi hzi] at this
      exact sq_eq_one_iff.1 (by linarith)
    rcases hre with hre | hre
    · rw [show w = 1 from Complex.ext hre (le_antisymm hwi hzi), hg1] at e
      exact h2.ne (by simpa using (congrArg Complex.re e).symm)
    · rw [show w = -1 from Complex.ext (by simp [hre]) (by simp [le_antisymm hwi hzi]), hg0] at e
      exact h1.ne' (by simpa using (congrArg Complex.re e).symm)
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 (hU.isOpen_compl.mem_nhds htU)
  have hhalf : ∀ s : ℝ, (s = 1 ∨ s = -1) →
      ball (t : ℂ) r ∩ {z | 0 < s * z.im} ⊆ g '' ball 0 1 ∨
        Disjoint (ball (t : ℂ) r ∩ {z | 0 < s * z.im}) (g '' closedBall 0 1) := fun s hs => by
    refine subset_ball_or_disjoint h (((convex_ball _ _).inter
      (convex_halfSpace_gt (f := fun z : ℂ => s * z.im) ⟨fun a b => by simp; ring,
        fun a b => by simp; ring⟩ 0)).isPreconnected)
      (disjoint_left.2 ?_)
    rintro w ⟨hw, hwi⟩ ⟨z, hz, rfl⟩
    rcases sphere_cases h hlow (mem_sphere_zero_iff_norm.1 hz) with hσ | ⟨hzi, -, -⟩
    · simp [(mem_unitSegment.1 hσ).1] at hwi
    · exact hrU hw ⟨z, ⟨mem_sphere_zero_iff_norm.1 hz, hzi.le⟩, rfl⟩
  obtain ⟨s, hs, hsd⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      Disjoint (ball (t : ℂ) r ∩ {z | 0 < -s * z.im}) (g '' closedBall 0 1) := by
    rcases hhalf 1 (.inl rfl) with ha | ha
    swap; · exact ⟨-1, .inr rfl, by simpa using ha⟩
    rcases hhalf (-1) (.inr rfl) with hb | hb
    swap; · exact ⟨1, .inl rfl, by simpa using hb⟩
    exfalso
    have hclosed : IsClosed (g '' closedBall 0 1) :=
      ((isCompact_closedBall _ _).image_of_continuousOn hd.continuousOn).isClosed
    have hball : ball (t : ℂ) r ⊆ g '' closedBall 0 1 := by
      refine Subset.trans (fun z hz => ?_ : ball (t : ℂ) r ⊆
        closure (ball (t : ℂ) r ∩ {z | z.im ≠ 0})) (closure_minimal ?_ hclosed)
      · rcases eq_or_ne z.im 0 with h0 | h0
        swap; · exact subset_closure ⟨hz, h0⟩
        have hlim : Tendsto (fun δ : ℝ => z + δ * I) (𝓝[>] 0) (𝓝 z) :=
          Tendsto.mono_left ((by fun_prop : Continuous fun δ : ℝ => z + δ * I).tendsto' 0 _
            (by simp)) nhdsWithin_le_nhds
        refine mem_closure_of_tendsto hlim ?_
        filter_upwards [hlim.eventually (isOpen_ball.mem_nhds hz), self_mem_nhdsWithin]
          with δ hδ (hδ0 : 0 < δ)
        exact ⟨hδ, by simp [h0, hδ0.ne']⟩
      · rintro z ⟨hz, hzi⟩
        rcases (show z.im ≠ 0 from hzi).lt_or_gt with h' | h'
        · exact image_mono ball_subset_closedBall (hb ⟨hz, by simpa using h'⟩)
        · exact image_mono ball_subset_closedBall (ha ⟨hz, by simpa using h'⟩)
    obtain ⟨z, hz, hzt⟩ := IsDiscMap.interior_image_subset hd hasPlaneCharts_plane
      (interior_maximal hball isOpen_ball (mem_ball_self hr))
    obtain ⟨w, ⟨hw, -⟩, ew⟩ := hlow.superset (mem_image_of_mem ofReal ht)
    rw [hd.injOn (ball_subset_closedBall hz) (by simp [hw]) (hzt.trans ew.symm),
      mem_ball_zero_iff, hw] at hz
    exact lt_irrefl _ hz
  refine ⟨s, hs, ?_⟩
  filter_upwards [ball_mem_nhds _ hr, continuous_re.continuousAt.preimage_mem_nhds
    (Ioo_mem_nhds (show -1 < (t : ℂ).re by simpa using h1) (show (t : ℂ).re < 1 by simpa using h2))]
    with z hz hzre hzD
  rcases lt_trichotomy 0 (s * z.im) with h' | h' | h'
  · exact .inr h'
  · refine .inl (mem_unitSegment.2 ⟨?_, Ioo_subset_Icc_self hzre⟩)
    rcases hs with rfl | rfl <;> simpa using h'.symm
  · exact absurd hzD (disjoint_left.1 hsd ⟨hz, show 0 < -s * z.im by linarith⟩)

include h hg0 hg1 hlow hB in
/-- The disc is on one side of all of the lower side. -/
private lemma exists_side :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ᶠ z : ℂ in 𝓝ˢ unitSegment,
      z ∈ g '' closedBall 0 1 → z ∈ unitSegment ∨ 0 < s * z.im := by
  have hd := h.isBigon.isDiscMap
  set P : ℝ → ℂ → Prop := fun s x => ∀ᶠ z : ℂ in 𝓝 x,
    z ∈ g '' closedBall 0 1 → z ∈ unitSegment ∨ 0 < s * z.im
  have huniq : ∀ x ∈ unitSegment, P 1 x → ¬P (-1) x := fun x hx h1 h2 => by
    obtain ⟨z, ⟨hz, -⟩, e⟩ := hlow.superset hx
    have hcl : x ∈ closure (g '' ball 0 1) := by
      rw [← e]
      refine ContinuousWithinAt.mem_closure_image
        ((hd.continuousOn z ?_).mono ball_subset_closedBall) ?_
      · simp [hz]
      · rw [closure_ball _ one_ne_zero]
        simp [hz]
    obtain ⟨w, hw, ⟨y, hy, rfl⟩⟩ := mem_closure_iff_nhds.1 hcl _ (h1.and h2)
    have hyD : g y ∈ g '' closedBall 0 1 := mem_image_of_mem g (ball_subset_closedBall hy)
    obtain ⟨hw1, hw2⟩ := hw
    have hσ : g y ∈ unitSegment := by
      rcases hw1 hyD with h' | h'
      · exact h'
      rcases hw2 hyD with h'' | h''
      · exact h''
      · linarith
    obtain ⟨v, ⟨hv, -⟩, ev⟩ := hlow.superset hσ
    rw [← hd.injOn (show v ∈ closedBall 0 1 by simp [hv]) (ball_subset_closedBall hy) ev,
      mem_ball_zero_iff, hv] at hy
    exact lt_irrefl _ hy
  have hσc : IsPreconnected unitSegment :=
    isPreconnected_Icc.image _ continuous_ofReal.continuousOn
  have hor : ∀ x ∈ unitSegment, P 1 x ∨ P (-1) x := fun x hx => by
    obtain ⟨s, rfl | rfl, hs⟩ := eventually_side h hg0 hg1 hlow hB hx
    exacts [.inl hs, .inr hs]
  by_cases hall : ∀ x ∈ unitSegment, P 1 x
  · exact ⟨1, .inl rfl, eventually_nhdsSet_iff_forall.2 hall⟩
  push Not at hall
  obtain ⟨x₀, hx₀, hn₀⟩ := hall
  refine ⟨-1, .inr rfl, eventually_nhdsSet_iff_forall.2 fun x hx => ?_⟩
  by_contra hn
  obtain ⟨y, hy, hy1, hy2⟩ := hσc {x | P 1 x} {x | P (-1) x}
    (isOpen_setOfPred_eventually_nhds) (isOpen_setOfPred_eventually_nhds) (fun x hx => hor x hx)
    ⟨x, hx, (hor x hx).resolve_right hn⟩ ⟨x₀, hx₀, (hor x₀ hx₀).resolve_left hn₀⟩
  exact huniq y hy hy1 hy2

/-- **The lower side of a bigon straightened**: in suitable coordinates of the plane the lower side
is the segment `[-1, 1]`, near it the second set is the axis and the disc lies above. -/
theorem IsPushBigon.exists_straight_side (h : IsPushBigon A B g) :
    ∃ J : ℂ ≃ₘ[ℝ] ℂ, IsPushBigon (J ⁻¹' A) (J ⁻¹' B) (J.symm ∘ g) ∧
      J.symm (g (-1)) = -1 ∧ J.symm (g 1) = 1 ∧
      (J.symm ∘ g) '' {z | ‖z‖ = 1 ∧ z.im ≤ 0} = unitSegment ∧
      (∀ᶠ z in 𝓝ˢ unitSegment, J z ∈ B ↔ z.im = 0) ∧
      ∀ᶠ z in 𝓝ˢ unitSegment,
        z ∈ (J.symm ∘ g) '' closedBall 0 1 → z ∈ unitSegment ∨ 0 < z.im := by
  set L := {z : ℂ | ‖z‖ = 1 ∧ z.im ≤ 0}
  have hl : ∀ t ∈ Icc (0 : ℝ) 1, lowerSemicirclePoint t ∈ L ∧
      (1 + (lowerSemicirclePoint t).re) / 2 = t := fun t ht => by
    obtain ⟨h1, h2, h3⟩ := lowerSemicirclePoint_spec ht
    exact ⟨⟨h1, h2⟩, h3⟩
  have hlc : ContinuousOn lowerSemicirclePoint (Icc 0 1) := by
    have : lowerSemicirclePoint = fun t => ((2 * t - 1 : ℝ) : ℂ) +
        ((-Real.sqrt (1 - (2 * t - 1) ^ 2) : ℝ) : ℂ) * I := funext fun t => mk_eq_add_mul_I _ _
    rw [this]; fun_prop
  have hl0 : lowerSemicirclePoint 0 = -1 ∧ lowerSemicirclePoint 1 = 1 := by
    constructor <;> apply Complex.ext <;> norm_num [lowerSemicirclePoint]
  set e : ℝ → ℂ := g ∘ lowerSemicirclePoint
  have hmaps : MapsTo lowerSemicirclePoint (Icc 0 1) (closedBall 0 1) := fun t ht =>
    mem_closedBall_zero_iff.2 (hl t ht).1.1.le
  have hec : ContinuousOn e (Icc 0 1) := h.isBigon.isDiscMap.continuousOn.comp hlc hmaps
  have hei : InjOn e (Icc 0 1) := fun a ha b hb hab => by
    rw [← (hl a ha).2, ← (hl b hb).2, h.isBigon.isDiscMap.injOn (hmaps ha) (hmaps hb) hab]
  have heB : MapsTo e (Icc 0 1) B := fun t ht => h.isBigon.lower (hl t ht).1
  obtain ⟨J, hJ0, hJ1, hJσ, hJB⟩ := exists_diffeomorph_straight_arc hec hei heB
    fun t ht => h.regular_right _ (heB ht)
  have himg : g '' L = e '' Icc 0 1 := by
    refine subset_antisymm ?_ (by rintro _ ⟨t, ht, rfl⟩; exact mem_image_of_mem g (hl t ht).1)
    rintro _ ⟨z, ⟨hz, hzi⟩, rfl⟩
    have htI := half_re_mem_Icc hz.le
    refine ⟨(1 + z.re) / 2, htI, congrArg g ?_⟩
    obtain ⟨⟨h1, h2⟩, h3⟩ := hl _ htI
    exact eq_of_re_eq_of_im_nonpos h1 hz h2 hzi (by linarith)
  have h' := h.preimage J
  have hgm1 : J.symm (g (-1)) = -1 :=
    J.injective (show J _ = J _ by rw [J.apply_symm_apply, hJ0]; simp [e, hl0])
  have hg1 : J.symm (g 1) = 1 :=
    J.injective (show J _ = J _ by rw [J.apply_symm_apply, hJ1]; simp [e, hl0])
  have hlow : (J.symm ∘ g) '' L = unitSegment := by
    rw [image_comp, himg, ← hJσ, image_image]
    simp
  obtain ⟨s, rfl | rfl, hs⟩ := exists_side h' hgm1 hg1 hlow (by simpa using hJB)
  · exact ⟨J, h', hgm1, hg1, hlow, hJB, by simpa using hs⟩
  set J' : ℂ ≃ₘ[ℝ] ℂ := conjCLE.toDiffeomorph.trans J
  have hJ' : ∀ z, J' z = J (conj z) := fun z => rfl
  have hJs : J'.symm ∘ g = conj ∘ (J.symm ∘ g) := rfl
  have hconjσ : ∀ z ∈ unitSegment, conj z = z := fun z hz =>
    conj_eq_iff_im.2 (mem_unitSegment.1 hz).1
  refine ⟨J', h.preimage J', ?_, ?_, ?_, ?_, ?_⟩
  · show conj (J.symm (g (-1))) = -1
    simp [hgm1]
  · show conj (J.symm (g 1)) = 1
    simp [hg1]
  · rw [hJs, image_comp, hlow, image_congr hconjσ, image_id']
  all_goals
    refine eventually_nhdsSet_iff_forall.2 fun x hx => ?_
    have hlim : Tendsto conj (𝓝 x) (𝓝 x) := by
      simpa [hconjσ x hx] using (continuous_conj.tendsto x)
  · filter_upwards [hlim.eventually (eventually_nhdsSet_iff_forall.1 hJB x hx)] with z hz
    simpa [hJ'] using hz
  · filter_upwards [hlim.eventually (eventually_nhdsSet_iff_forall.1 hs x hx)] with z hz hzD
    rw [hJs, image_comp] at hzD
    obtain ⟨w, hw, rfl⟩ := hzD
    rw [conj_conj] at hz
    exact (hz hw).imp (fun h => by rwa [hconjσ w h]) fun h => by simpa using h

end Canon.PlaneCurves

end
