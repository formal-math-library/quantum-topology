import Canon.Lemmas.Port.Topology.Plane.LengthArea
import Canon.Lemmas.Port.Topology.Plane.Separation
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
/-!
# Carathéodory's theorem for Jordan domains

A conformal map from the disc onto a bounded domain whose frontier lies in a Jordan curve extends
to an embedding of the closed disc that carries the unit circle onto the curve. Short crosscuts and
Janiszewski's theorem give continuity; the maximum principle gives injectivity on the circle.
-/

noncomputable section

open Complex Set Filter Metric Bornology Function
open scoped Topology Real ComplexConjugate

namespace Port

variable {Ω : Set ℂ} {γ : Circle → ℂ} {f g : ℂ → ℂ}

/-- The circle without a point is connected. -/
lemma isConnected_compl_singleton_circle (u : Circle) : IsConnected ({u}ᶜ : Set Circle) := by
  have h : ({u}ᶜ : Set Circle) = (fun t ↦ u * Circle.exp π * Circle.exp t) '' Ioo (-π) π := by
    ext w
    constructor
    · intro hw
      set v := (u * Circle.exp π)⁻¹ * w with hv
      refine ⟨arg v, ⟨neg_pi_lt_arg _, (arg_le_pi _).lt_of_ne fun h ↦ hw ?_⟩, ?_⟩
      · have : v = Circle.exp π := by rw [← Circle.exp_arg v, h]
        have h2 : Circle.exp π * Circle.exp π = 1 := by
          rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
        rw [mem_singleton_iff, show w = u * (Circle.exp π * Circle.exp π) by
          rw [← mul_assoc]; nth_rewrite 2 [← this]; rw [hv, mul_inv_cancel_left], h2, mul_one]
      · simp only [Circle.exp_arg, hv, mul_inv_cancel_left]
    · rintro ⟨t, ht, rfl⟩ h
      simp only [mem_singleton_iff] at h
      rw [mul_assoc, mul_eq_left, ← Circle.exp_add, Circle.exp_eq_one] at h
      obtain ⟨n, hn⟩ := h
      have h1 : (0 : ℝ) < n := by nlinarith [ht.1, Real.pi_pos]
      have h2 : (n : ℝ) < 1 := by nlinarith [ht.2, Real.pi_pos]
      have h1' : (0 : ℤ) < n := by exact_mod_cast h1
      have h2' : n < 1 := by exact_mod_cast h2
      omega
  rw [h]
  exact (isConnected_Ioo (by linarith [Real.pi_pos])).image _ (by fun_prop)

/-- Close points of a curve near a given Jordan curve lie in a small connected piece of it, with
bounds depending only on the given curve. -/
lemma exists_small_connected_subset (hγ : Continuous γ) (hinj : Injective γ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ γ' : Circle → ℂ, Continuous γ' → (∀ u, dist (γ' u) (γ u) ≤ δ) →
      ∀ a ∈ range γ', ∀ b ∈ range γ', dist a b < δ → ∃ B : Set ℂ, IsCompact B ∧
        IsPreconnected B ∧ B ⊆ range γ' ∧ a ∈ B ∧ b ∈ B ∧ B ⊆ closedBall a ε := by
  obtain ⟨η, hη, hηε⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hγ) (ε / 3) (by positivity)
  have h1 : ContinuousAt arg (1 : ℂ) := continuousAt_arg (by simp)
  obtain ⟨ρ, hρ, hρη⟩ := Metric.continuousAt_iff.1 h1 η hη
  let e := (hγ.isClosedEmbedding hinj).isEmbedding.toHomeomorph
  obtain ⟨δ, hδ, hδρ⟩ := Metric.uniformContinuous_iff.1
    ((isCompact_range hγ).uniformContinuousOn_of_continuous
      (f := invFun γ) (by
        rw [continuousOn_iff_continuous_domRestrict]
        refine e.symm.continuous.congr fun x ↦ ?_
        obtain ⟨u, rfl⟩ := e.surjective x
        simp [e, leftInverse_invFun hinj u]) |> uniformContinuousOn_iff_restrict.1) ρ hρ
  refine ⟨min (δ / 3) (ε / 3), by positivity, fun γ' hγ' hnear ↦ ?_⟩
  have hnear1 : ∀ u, dist (γ' u) (γ u) ≤ δ / 3 := fun u ↦ (hnear u).trans (min_le_left _ _)
  have hnear2 : ∀ u, dist (γ' u) (γ u) ≤ ε / 3 := fun u ↦ (hnear u).trans (min_le_right _ _)
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ hab
  have hγuv : dist (γ u) (γ v) < δ := by
    linarith [dist_triangle4 (γ u) (γ' u) (γ' v) (γ v), dist_comm (γ u) (γ' u), hnear1 u,
      hnear1 v, min_le_left (δ / 3) (ε / 3)]
  have huv : dist u v < ρ := by
    have := hδρ (a := ⟨γ u, mem_range_self u⟩) (b := ⟨γ v, mem_range_self v⟩) hγuv
    simpa [leftInverse_invFun hinj u, leftInverse_invFun hinj v] using this
  set t := arg ((u⁻¹ * v : Circle) : ℂ) with ht
  have ht' : |t| < η := by
    have hd : dist ((u⁻¹ * v : Circle) : ℂ) 1 < ρ := by
      have : ((u⁻¹ * v : Circle) : ℂ) - 1 = (u : ℂ)⁻¹ * ((v : ℂ) - u) := by
        rw [mul_sub, inv_mul_cancel₀ (Circle.coe_ne_zero u)]
        push_cast
        ring
      rw [dist_eq_norm, this, norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul,
        ← dist_eq_norm, dist_comm]
      exact huv
    simpa [ht] using hρη hd
  have hv : u * Circle.exp t = v := by rw [ht, Circle.exp_arg, mul_inv_cancel_left]
  refine ⟨(fun s ↦ γ' (u * Circle.exp s)) '' uIcc 0 t, isCompact_uIcc.image (by fun_prop),
    isPreconnected_uIcc.image _ (by fun_prop), image_subset_iff.2 fun s _ ↦ mem_range_self _,
    ⟨0, left_mem_uIcc, by simp⟩, ⟨t, right_mem_uIcc, by simp only [hv]⟩, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  have hst : |s| ≤ |t| := by simpa using abs_sub_left_of_mem_uIcc hs
  have hdist : dist (u * Circle.exp s) u < η :=
    calc dist (u * Circle.exp s) u = ‖((Circle.exp s : Circle) : ℂ) - 1‖ := by
          change dist ((u * Circle.exp s : Circle) : ℂ) u = _
          rw [dist_eq_norm, Circle.coe_mul, ← mul_sub_one, norm_mul, Circle.norm_coe, one_mul]
      _ ≤ |s| := by
          rw [Circle.coe_exp, mul_comm]
          exact Real.norm_exp_I_mul_ofReal_sub_one_le
      _ < η := hst.trans_lt ht'
  rw [mem_closedBall]
  linarith [hηε hdist, hnear2 u, hnear2 (u * Circle.exp s), dist_comm (γ u) (γ' u),
    dist_triangle4 (γ' (u * Circle.exp s)) (γ (u * Circle.exp s)) (γ u) (γ' u)]

variable (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hfr : frontier Ω ⊆ range γ)
  (hdisj : Disjoint Ω (range γ))

include hΩ hΩc hfr hdisj in
/-- Two points of a Jordan domain outside a compact set that meets the curve in a connected set
are joined off that set inside the domain, once they are joined off it in the plane. -/
lemma exists_isPreconnected_subset_diff (hγ : Continuous γ) {S : Set ℂ} (hS : IsCompact S)
    (hI : IsPreconnected (range γ ∩ S)) {u v : ℂ} (hu : u ∈ Ω) (hv : v ∈ Ω)
    (hS' : u ∈ connectedComponentIn Sᶜ v) :
    ∃ O : Set ℂ, IsPreconnected O ∧ O ⊆ Ω \ S ∧ u ∈ O ∧ v ∈ O := by
  have hC : u ∈ connectedComponentIn (range γ)ᶜ v :=
    hΩc.subset_connectedComponentIn hv hdisj.subset_compl_right hu
  have h := mem_connectedComponentIn_compl_union (isCompact_range hγ) hS hI hC hS'
  set O := connectedComponentIn (range γ ∪ S)ᶜ v
  have hv' : v ∈ (range γ ∪ S)ᶜ := connectedComponentIn_nonempty_iff.1 ⟨u, h⟩
  have hsub : O ⊆ (range γ ∪ S)ᶜ := connectedComponentIn_subset _ _
  refine ⟨O, isPreconnected_connectedComponentIn, fun x hx ↦ ⟨?_, fun hxS ↦ hsub hx (Or.inr hxS)⟩,
    h, mem_connectedComponentIn hv'⟩
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (v := (closure Ω)ᶜ) hΩ
    isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) (fun y hy ↦ ?_)
    ⟨v, mem_connectedComponentIn hv', hv⟩ hx
  by_contra h'
  rw [mem_union, mem_compl_iff, not_or, not_not] at h'
  exact hsub hy (Or.inl (hfr (by rw [hΩ.frontier_eq]; exact ⟨h'.2, h'.1⟩)))

/-- Near the boundary point `1` maps into Jordan domains stay in small balls, uniformly in the
domains in a given ball with a curve near a given one and at a given distance from the image of
zero. -/
lemma exists_mapsTo_closedBall (hγ : Continuous γ) (hinj : Injective γ) (R : ℝ) {d ε : ℝ}
    (hd : 0 < d) (hε : 0 < ε) :
    ∃ δ > 0, ∃ ρ > 0, ∀ {γ' : Circle → ℂ} {f g : ℂ → ℂ} {Ω : Set ℂ}, Continuous γ' →
      (∀ u, dist (γ' u) (γ u) ≤ δ) → IsOpen Ω → IsPreconnected Ω → frontier Ω ⊆ range γ' →
      Disjoint Ω (range γ') → Ω ⊆ closedBall 0 R → DifferentiableOn ℂ f (ball 0 1) →
      MapsTo f (ball 0 1) Ω → ContinuousOn g Ω → MapsTo g Ω (ball 0 1) →
      InvOn g f (ball 0 1) Ω → (∀ u, d ≤ dist (f 0) (γ' u)) →
      ∃ a, MapsTo f (ball 0 1 ∩ ball 1 ρ) (closedBall a ε) := by
  set e := min ε (d / 2) with he
  have hepos : 0 < e := lt_min hε (half_pos hd)
  obtain ⟨δ, hδ, hB⟩ := exists_small_connected_subset hγ hinj hepos
  obtain ⟨ρ, hρ, hcross⟩ :=
    exists_crosscut R (lt_min hepos (half_pos hδ)) (zero_lt_one (α := ℝ))
  refine ⟨δ, hδ, ρ, hρ, fun {γ' f g Ω} hγ' hnear hΩ hΩc hfr hdisj hΩR hf hm hg hgm hinv hd₀ ↦ ?_⟩
  have hd' : ∀ c ∈ range γ', d ≤ dist (f 0) c := forall_mem_range.2 hd₀
  have h0 : f 0 ∈ Ω := hm (mem_ball_self one_pos)
  obtain ⟨r, hr, hr1, L, a, b, hLc, hLp, haL, hbL, ha, hb, hLsub, hLball, hfL⟩ :=
    hcross hf hm hΩR hg hgm hinv.1
  have hfrC : closure Ω \ Ω ⊆ range γ' := hΩ.frontier_eq ▸ hfr
  have hab : dist a b < δ := by
    have := mem_closedBall'.1 (hLball hbL)
    linarith [min_le_right e (δ / 2)]
  obtain ⟨B, hBc, hBp, hBsub, haB, hbB, hBball⟩ := hB γ' hγ' hnear a (hfrC ha) b (hfrC hb) hab
  have hI : range γ' ∩ (B ∪ L) = B := by
    refine subset_antisymm ?_ fun x hx ↦ ⟨hBsub hx, Or.inl hx⟩
    rintro x ⟨hxC, hx | hx⟩
    · exact hx
    rcases hLsub hx with h | rfl | rfl
    exacts [absurd hxC (disjoint_left.1 hdisj h), haB, hbB]
  have hSball : B ∪ L ⊆ closedBall a e :=
    union_subset hBball (hLball.trans (closedBall_subset_closedBall (min_le_left _ _)))
  refine ⟨a, fun z hz ↦ by_contra fun hfz ↦ ?_⟩
  have hv : f 0 ∈ (closedBall a e)ᶜ := fun h ↦ by
    linarith [hd' a (hfrC ha), mem_closedBall.1 h, min_le_right ε (d / 2)]
  have hu : f z ∈ (closedBall a e)ᶜ := fun h ↦
    hfz (closedBall_subset_closedBall (min_le_left _ _) h)
  obtain ⟨O, hOp, hOsub, hzO, h0O⟩ := exists_isPreconnected_subset_diff hΩ hΩc hfr hdisj hγ'
    (hBc.union hLc) (by rwa [hI]) (hm hz.1) h0
    ((isPreconnected_compl_closedBall a e).subset_connectedComponentIn hv
      (compl_subset_compl.2 hSball) hu)
  have hgc : ContinuousOn (fun x ↦ dist (g x) 1) O :=
    (continuous_id.dist continuous_const).comp_continuousOn (hg.mono fun x hx ↦ (hOsub hx).1)
  obtain ⟨x, hx, hxr⟩ := hOp.intermediate_value hzO h0O hgc
    (show r ∈ Icc (dist (g (f z)) 1) (dist (g (f 0)) 1) by
      rw [hinv.1 hz.1, hinv.1 (mem_ball_self one_pos)]
      exact ⟨((mem_ball.1 hz.2).trans hr.1).le, by simpa using hr1.le⟩)
  exact (hOsub hx).2 (Or.inr (hfL ⟨g x, ⟨hgm (hOsub hx).1, hxr⟩, hinv.2 (hOsub hx).1⟩))

include hΩ hΩc hfr hdisj in
/-- The map has a limit at every point of the unit circle. -/
lemma exists_tendsto_nhdsWithin_ball (hγ : Continuous γ) (hinj : Injective γ) (hΩb : IsBounded Ω)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hm : MapsTo f (ball 0 1) Ω)
    (hg : ContinuousOn g Ω) (hgm : MapsTo g Ω (ball 0 1)) (hinv : InvOn g f (ball 0 1) Ω)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) : ∃ y, Tendsto f (𝓝[ball 0 1] ζ) (𝓝 y) := by
  have : (𝓝[ball (0 : ℂ) 1] ζ).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by
    rw [closure_ball _ one_ne_zero]; simp [hζ])
  refine CompleteSpace.complete (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε ↦ ?_⟩)
  have hζ0 : ζ ≠ 0 := fun h ↦ by simp [h] at hζ
  have hrot : MapsTo (fun z ↦ ζ * z) (ball (0 : ℂ) 1) (ball 0 1) := fun z hz ↦ by
    simpa [hζ] using hz
  obtain ⟨R, hR⟩ := hΩb.subset_closedBall 0
  obtain ⟨d, hd, hball⟩ := Metric.isOpen_iff.1 hΩ _ (hm (mem_ball_self one_pos))
  obtain ⟨δ, hδ, r, hr, h⟩ := exists_mapsTo_closedBall hγ hinj R hd (by linarith : 0 < ε / 3)
  obtain ⟨a, hra⟩ := h (f := fun z ↦ f (ζ * z)) (g := fun x ↦ ζ⁻¹ * g x) hγ
    (fun u ↦ by simp [hδ.le]) hΩ hΩc hfr hdisj hR
    (hf.comp (by fun_prop) hrot) (hm.comp hrot) (continuousOn_const.mul hg)
    (fun x hx ↦ by simpa [hζ] using hgm hx)
    ⟨fun z hz ↦ by simp [hinv.1 (hrot hz), hζ0], fun x hx ↦ by simp [hζ0, hinv.2 hx]⟩
    (fun u ↦ by
      rw [mul_zero]
      exact not_lt.1 fun h ↦ disjoint_left.1 hdisj (hball (mem_ball'.2 h)) (mem_range_self u))
  refine ⟨f '' (ball 0 1 ∩ ball ζ r), image_mem_map (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hr))), ?_⟩
  have key : ∀ z ∈ ball 0 1 ∩ ball ζ r, f z ∈ closedBall a (ε / 3) := fun z hz ↦ by
    have := hra (x := ζ⁻¹ * z) ⟨by simpa [hζ] using hz.1, by
      have hz2 := mem_ball.1 hz.2
      rw [mem_ball, dist_eq_norm, show ζ⁻¹ * z - 1 = ζ⁻¹ * (z - ζ) by field_simp, norm_mul,
        norm_inv, hζ, inv_one, one_mul, ← dist_eq_norm]
      exact hz2⟩
    simpa [hζ0] using this
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  linarith [dist_triangle_right (f x) (f y) a, mem_closedBall.1 (key x hx),
    mem_closedBall.1 (key y hy)]

include hΩ hΩc hfr hdisj in
/-- The extension of the map to the closed disc is injective on the circle. -/
lemma eq_of_apply_eq_of_norm_eq_one (hγ : Continuous γ) (hinj : Injective γ) {F : ℂ → ℂ}
    (hF : ContinuousOn F (closedBall 0 1)) (hd : DifferentiableOn ℂ F (ball 0 1))
    (hm : MapsTo F (ball 0 1) Ω) (hS : MapsTo F (sphere 0 1) (range γ))
    (hg : ContinuousOn g Ω) (hgm : MapsTo g Ω (ball 0 1)) (hinv : InvOn g F (ball 0 1) Ω)
    {ζ₁ ζ₂ : ℂ} (h1 : ‖ζ₁‖ = 1) (h2 : ‖ζ₂‖ = 1) (heq : F ζ₁ = F ζ₂) : ζ₁ = ζ₂ := by
  by_contra hne
  set a := F ζ₁ with ha
  set d := ζ₂ - ζ₁ with hd'
  have hd0 : d ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
  set φ : ℂ → ℝ := fun w ↦ ((w - ζ₁) * conj d).im with hφ
  have hφc : Continuous φ := by simp only [hφ]; fun_prop
  have hrel : 2 * (conj ζ₁ * d).re = -normSq d := by
    have e1 : normSq ζ₁ = 1 := by rw [Complex.normSq_eq_norm_sq, h1, one_pow]
    have e2 : normSq (ζ₁ + d) = 1 := by
      rw [hd', add_sub_cancel, Complex.normSq_eq_norm_sq, h2, one_pow]
    rw [normSq_add] at e2
    simp only [mul_re, conj_re, conj_im] at e2 ⊢
    linarith
  -- the line through the two points meets the circle nowhere else
  have hzero : ∀ w, ‖w‖ = 1 → φ w = 0 → w = ζ₁ ∨ w = ζ₂ := by
    intro w hw hφw
    set t : ℝ := ((w - ζ₁) * conj d).re / normSq d with ht
    have hwt : w - ζ₁ = t * d := by
      apply mul_right_cancel₀ ((map_ne_zero (starRingEnd ℂ)).2 hd0)
      rw [mul_assoc, mul_conj, ← ofReal_mul, ht, div_mul_cancel₀ _ (normSq_pos.2 hd0).ne']
      exact Complex.ext (by simp) (by simpa [hφ] using hφw)
    have hw' : normSq (ζ₁ + t * d) = 1 := by
      rw [← hwt, add_sub_cancel, Complex.normSq_eq_norm_sq, hw, one_pow]
    rw [normSq_add, Complex.normSq_eq_norm_sq ζ₁, h1] at hw'
    simp only [map_mul, conj_ofReal, normSq_ofReal, mul_re, conj_re, conj_im, ofReal_re,
      ofReal_im, mul_im] at hw' hrel
    have : t * (t - 1) * normSq d = 0 := by linear_combination hw' - t * hrel
    rcases mul_eq_zero.1 this with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact Or.inl (sub_eq_zero.1 (by simp [hwt, h]))
      · refine Or.inr ?_
        rw [sub_eq_iff_eq_add.1 hwt, sub_eq_zero.1 h]; simp [hd']
    · exact absurd h (normSq_pos.2 hd0).ne'
  -- both sides of the line contain points of the circle
  have hsign : ∀ s : ℝ, s ^ 2 = 1 → ∃ w ∈ sphere (0 : ℂ) 1, 0 < s * φ w := by
    intro s hs
    have hn : 0 < ‖d‖ := norm_pos_iff.2 hd0
    refine ⟨(s : ℂ) * I * d / ‖d‖, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_div, norm_mul, norm_mul, norm_I, mul_one, norm_real,
        norm_real, norm_norm, Real.norm_eq_abs]
      rw [show |s| = 1 by nlinarith [sq_abs s, abs_nonneg s], one_mul, div_self hn.ne']
    · have hlt : |(ζ₁ * conj d).im| < ‖d‖ := by
        have hr : (ζ₁ * conj d).re ≠ 0 := by
          have hpos := normSq_pos.2 hd0
          simp only [mul_re, conj_re, conj_im] at hrel ⊢
          intro h; linarith
        calc |(ζ₁ * conj d).im| < ‖ζ₁ * conj d‖ := abs_im_lt_norm.2 hr
          _ = ‖d‖ := by rw [norm_mul, norm_conj, h1, one_mul]
      have : φ ((s : ℂ) * I * d / ‖d‖) = s * ‖d‖ - (ζ₁ * conj d).im := by
        simp only [hφ, sub_mul, sub_im]
        rw [div_mul_eq_mul_div, mul_assoc, mul_conj, Complex.normSq_eq_norm_sq, sq]
        rw [show (s : ℂ) * I * ((‖d‖ * ‖d‖ : ℝ) : ℂ) / ‖d‖ = ((s * ‖d‖ : ℝ) : ℂ) * I by
          push_cast; field_simp]
        simp
      rw [this, mul_sub, ← mul_assoc, ← sq, hs, one_mul]
      nlinarith [abs_lt.1 hlt, sq_abs s, abs_mul_abs_self s, le_abs_self (s * (ζ₁ * conj d).im),
        abs_mul s (ζ₁ * conj d).im, abs_nonneg s]
  -- one of the two arcs is mapped to `a`
  obtain ⟨s, hs, hconst⟩ : ∃ s : ℝ, s ^ 2 = 1 ∧ ∀ w ∈ sphere (0 : ℂ) 1, 0 < s * φ w → F w = a := by
    by_contra! h
    obtain ⟨x, hx, hxs, hxa⟩ := h 1 (one_pow 2)
    obtain ⟨y, hy, hys, hya⟩ := h (-1) (by norm_num)
    rw [one_mul] at hxs
    rw [neg_one_mul, neg_pos] at hys
    set J := F '' (segment ℝ 0 ζ₁ ∪ segment ℝ 0 ζ₂) with hJ
    have hseg : ∀ w : ℂ, ‖w‖ = 1 → segment ℝ 0 w ⊆ closedBall 0 1 := fun w hw ↦
      (convex_closedBall 0 1).segment_subset (by simp) (by simp [hw])
    have hsegball : ∀ w : ℂ, ‖w‖ = 1 → ∀ z ∈ segment ℝ 0 w, z = w ∨ z ∈ ball 0 1 := by
      rintro w hw z ⟨p, q, hp, hq, hpq, rfl⟩
      rcases (show q ≤ 1 by linarith).eq_or_lt with rfl | hq1
      · left; simp
      · right; simpa [norm_smul, hw, abs_of_nonneg hq] using hq1
    have hJc : IsCompact J := by
      refine IsCompact.image_of_continuousOn ?_ (hF.mono (union_subset (hseg _ h1) (hseg _ h2)))
      rw [segment_eq_image', segment_eq_image']
      exact (isCompact_Icc.image (by fun_prop)).union (isCompact_Icc.image (by fun_prop))
    have hJI : range γ ∩ J = {a} := by
      refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨hS (by simp [h1]),
        ζ₁, Or.inl (right_mem_segment ℝ 0 ζ₁), rfl⟩)
      rintro _ ⟨hC, z, hz | hz, rfl⟩
      · rcases hsegball _ h1 z hz with rfl | h'
        exacts [rfl, absurd hC (disjoint_left.1 hdisj (hm h'))]
      · rcases hsegball _ h2 z hz with rfl | h'
        exacts [heq.symm, absurd hC (disjoint_left.1 hdisj (hm h'))]
    obtain ⟨u, hu⟩ := hS (show ζ₁ ∈ sphere (0 : ℂ) 1 by simp [h1])
    have hT : IsConnected (γ '' {u}ᶜ) :=
      (isConnected_compl_singleton_circle u).image _ hγ.continuousOn
    have hTJ : γ '' {u}ᶜ ⊆ Jᶜ := by
      rintro _ ⟨v, hv, rfl⟩ hvJ
      exact hv (hinj ((hJI.le ⟨mem_range_self v, hvJ⟩ : γ v = a).trans hu.symm))
    have hTmem : ∀ w ∈ sphere (0 : ℂ) 1, F w ≠ a → F w ∈ γ '' {u}ᶜ := fun w hw hwa ↦ by
      obtain ⟨v, hv⟩ := hS hw
      exact ⟨v, fun h ↦ hwa (by rw [← hv, mem_singleton_iff.1 h, hu]), hv⟩
    -- radial segments from the two arcs join the half-way points off `J`
    have hrad : ∀ w ∈ sphere (0 : ℂ) 1, φ w ≠ 0 → F w ∉ J →
        F '' segment ℝ ((1 / 2 : ℝ) • w) w ⊆ Jᶜ := by
      rintro w hw hφw hwJ _ ⟨z, ⟨p, q, hp, hq, hpq, rfl⟩, rfl⟩ hzJ
      have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
      have hz : p • (1 / 2 : ℝ) • w + q • w = (p / 2 + q) • w := by module
      rw [hz] at hzJ
      set c := p / 2 + q with hc
      have hcpos : 0 < c := by linarith
      rcases (show c ≤ 1 by linarith).eq_or_lt with hc1 | hc1
      · rw [hc1, one_smul] at hzJ; exact hwJ hzJ
      have hzb : c • w ∈ ball (0 : ℂ) 1 := by simpa [norm_smul, hw1, abs_of_pos hcpos] using hc1
      obtain ⟨j, hj, hjF⟩ := hzJ
      obtain ⟨v, hv, hjv⟩ : ∃ v : ℂ, (v = ζ₁ ∨ v = ζ₂) ∧ j ∈ segment ℝ 0 v := by
        rcases hj with hj | hj
        exacts [⟨ζ₁, Or.inl rfl, hj⟩, ⟨ζ₂, Or.inr rfl, hj⟩]
      have hv1 : ‖v‖ = 1 := by rcases hv with rfl | rfl <;> assumption
      rcases hsegball _ hv1 j hjv with rfl | hjb
      · exact disjoint_left.1 hdisj (hjF ▸ hm hzb) (hS (mem_sphere_zero_iff_norm.2 hv1))
      have hjw : j = c • w := hinv.1.injOn hjb hzb hjF
      obtain ⟨p', q', hp', hq', hpq', rfl⟩ := hjv
      simp only [smul_zero, zero_add] at hjw
      have : q' = c := by
        simpa [norm_smul, hv1, hw1, abs_of_pos hcpos, abs_of_nonneg hq'] using congrArg (‖·‖) hjw
      rw [this] at hjw
      refine hφw ?_
      rw [← smul_right_injective ℂ hcpos.ne' hjw]
      rcases hv with rfl | rfl
      · simp [hφ]
      · simp [hφ, hd']; ring
    have hxJ : F x ∉ J := hTJ (hTmem x hx hxa)
    have hyJ : F y ∉ J := hTJ (hTmem y hy hya)
    have hhalf : ∀ w ∈ sphere (0 : ℂ) 1, (1 / 2 : ℝ) • w ∈ ball (0 : ℂ) 1 := fun w hw ↦ by
      norm_num [norm_smul, mem_sphere_zero_iff_norm.1 hw]
    have hconn : ∀ w ∈ sphere (0 : ℂ) 1, IsPreconnected (F '' segment ℝ ((1 / 2 : ℝ) • w) w) :=
      fun w hw ↦ (convex_segment _ _).isPreconnected.image _ (hF.mono
        ((convex_closedBall 0 1).segment_subset (ball_subset_closedBall (hhalf w hw))
          (sphere_subset_closedBall hw)))
    have hU : IsPreconnected (F '' segment ℝ ((1 / 2 : ℝ) • x) x ∪ γ '' {u}ᶜ ∪
        F '' segment ℝ ((1 / 2 : ℝ) • y) y) :=
      ((hconn x hx).union (F x) (mem_image_of_mem F (right_mem_segment ℝ _ x)) (hTmem x hx hxa)
        hT.isPreconnected).union (F y) (Or.inr (hTmem y hy hya))
        (mem_image_of_mem F (right_mem_segment ℝ _ y)) (hconn y hy)
    obtain ⟨O, hOp, hOsub, hxO, hyO⟩ := exists_isPreconnected_subset_diff hΩ hΩc hfr hdisj hγ hJc
      (by rw [hJI]; exact isPreconnected_singleton) (hm (hhalf x hx)) (hm (hhalf y hy))
      (hU.subset_connectedComponentIn (Or.inr (mem_image_of_mem F (left_mem_segment ℝ _ y)))
        (union_subset (union_subset (hrad x hx hxs.ne' hxJ) hTJ) (hrad y hy hys.ne hyJ))
        (Or.inl (Or.inl (mem_image_of_mem F (left_mem_segment ℝ _ x)))))
    have hne0 : ∀ z ∈ O, g z ≠ 0 := fun z hz h ↦ by
      refine (hOsub hz).2 ⟨0, Or.inl (left_mem_segment ℝ 0 ζ₁), ?_⟩
      rw [← h]; exact hinv.2 (hOsub hz).1
    set ψ : ℂ → ℝ := fun z ↦ φ (g z / ‖g z‖) with hψ
    have hψc : ContinuousOn ψ O := hφc.comp_continuousOn
      ((hg.mono fun z hz ↦ (hOsub hz).1).div (continuous_ofReal.comp_continuousOn
        (hg.mono fun z hz ↦ (hOsub hz).1).norm) fun z hz ↦ by simpa using hne0 z hz)
    have hψhalf : ∀ w ∈ sphere (0 : ℂ) 1, ψ (F ((1 / 2 : ℝ) • w)) = φ w := fun w hw ↦ by
      simp only [hψ, hinv.1 (hhalf w hw)]
      congr 1
      rw [norm_smul, mem_sphere_zero_iff_norm.1 hw, Complex.real_smul]
      norm_num
    obtain ⟨z, hz, hz0⟩ := hOp.intermediate_value hyO hxO hψc
      (show (0 : ℝ) ∈ Icc _ _ by rw [hψhalf x hx, hψhalf y hy]; exact ⟨hys.le, hxs.le⟩)
    have hnz : ‖g z‖ ≠ 0 := norm_ne_zero_iff.2 (hne0 z hz)
    have hmemseg : ∀ v, g z / ‖g z‖ = v → g z ∈ segment ℝ 0 v := fun v hv ↦ by
      refine ⟨1 - ‖g z‖, ‖g z‖,
        by linarith [mem_ball_zero_iff.1 (hgm (hOsub hz).1)], norm_nonneg _, by ring, ?_⟩
      rw [← hv, smul_zero, zero_add, Complex.real_smul,
        mul_div_cancel₀ _ (ofReal_ne_zero.2 hnz)]
    refine (hOsub hz).2 ⟨g z, ?_, hinv.2 (hOsub hz).1⟩
    rcases hzero _ (by simp [hnz]) hz0 with h' | h'
    exacts [Or.inl (hmemseg _ h'), Or.inr (hmemseg _ h')]
  -- rotations of that arc cover the circle, so a product of rotated maps vanishes there
  set U := {w : ℂ | 0 < s * φ w}
  have hUo : IsOpen U := isOpen_lt continuous_const (continuous_const.mul hφc)
  obtain ⟨w₀, hw₀, hw₀U⟩ := hsign s hs
  obtain ⟨T, hT⟩ := (isCompact_sphere (0 : ℂ) 1).elim_finite_subcover
    (fun ω : sphere (0 : ℂ) 1 ↦ (fun x ↦ (ω : ℂ) * x) ⁻¹' U)
    (fun ω ↦ hUo.preimage (by fun_prop)) fun x hx ↦ by
      have hx0 : x ≠ 0 := ne_of_mem_sphere hx one_ne_zero
      refine mem_iUnion.2 ⟨⟨w₀ / x, ?_⟩, by simpa [U, hx0] using hw₀U⟩
      simp [mem_sphere_zero_iff_norm.1 hx, mem_sphere_zero_iff_norm.1 hw₀]
  set P : ℂ → ℂ := fun z ↦ ∏ ω ∈ T, (F (ω * z) - a) with hP
  have hrot : ∀ ω : sphere (0 : ℂ) 1, MapsTo (fun z ↦ (ω : ℂ) * z) (closedBall (0 : ℂ) 1)
      (closedBall 0 1) ∧ MapsTo (fun z ↦ (ω : ℂ) * z) (ball (0 : ℂ) 1) (ball 0 1) := fun ω ↦
    ⟨fun z hz ↦ by simpa [mem_sphere_zero_iff_norm.1 ω.2] using hz,
      fun z hz ↦ by simpa [mem_sphere_zero_iff_norm.1 ω.2] using hz⟩
  have hPd : DiffContOnCl ℂ P (ball 0 1) := DiffContOnCl.mk_ball
    (DifferentiableOn.fun_finsetProd fun ω _ ↦ (hd.comp (by fun_prop) (hrot ω).2).sub_const a)
    (continuousOn_finsetProd _ fun ω _ ↦ (hF.comp (by fun_prop) (hrot ω).1).sub continuousOn_const)
  have hP0 := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hPd (C := 0)
    (fun z hz ↦ by
      rw [frontier_ball _ one_ne_zero] at hz
      obtain ⟨ω, hω, hωU⟩ := mem_iUnion₂.1 (hT hz)
      have : F (ω * z) = a := hconst _ (by
        simp [mem_sphere_zero_iff_norm.1 ω.2, mem_sphere_zero_iff_norm.1 hz]) hωU
      simp only [hP]
      rw [Finset.prod_eq_zero hω (by simp [this]), norm_zero])
    (subset_closure (mem_ball_self one_pos))
  obtain ⟨ω, -, hω⟩ := Finset.prod_eq_zero_iff.1 (norm_le_zero_iff.1 hP0)
  rw [mul_zero, sub_eq_zero] at hω
  exact disjoint_left.1 hdisj (hm (mem_ball_self one_pos)) (hω ▸ hS (by simp [h1]))

include hΩ hΩc hfr hdisj in
/-- **Carathéodory's theorem**: the map extends to an embedding of the closed disc that takes the
circle onto the Jordan curve. -/
theorem exists_continuousOn_closedBall_extension (hγ : Continuous γ) (hinj : Injective γ)
    (hΩb : IsBounded Ω) (hf : DifferentiableOn ℂ f (ball 0 1)) (hm : MapsTo f (ball 0 1) Ω)
    (hg : ContinuousOn g Ω) (hgm : MapsTo g Ω (ball 0 1)) (hinv : InvOn g f (ball 0 1) Ω) :
    ∃ F : ℂ → ℂ, ContinuousOn F (closedBall 0 1) ∧ InjOn F (closedBall 0 1) ∧
      EqOn F f (ball 0 1) ∧ MapsTo F (sphere 0 1) (range γ) := by
  set F := extendFrom (ball 0 1) f with hFdef
  have hlim : ∀ x ∈ closedBall (0 : ℂ) 1, ∃ y, Tendsto f (𝓝[ball 0 1] x) (𝓝 y) := fun x hx ↦ by
    rcases (mem_closedBall_zero_iff.1 hx).eq_or_lt with h | h
    · exact exists_tendsto_nhdsWithin_ball hΩ hΩc hfr hdisj hγ hinj hΩb hf hm hg hgm hinv h
    · exact ⟨f x, hf.continuousOn x (mem_ball_zero_iff.2 h)⟩
  have hFc : ContinuousOn F (closedBall 0 1) :=
    continuousOn_extendFrom (by rw [closure_ball _ one_ne_zero]) hlim
  have hFeq : EqOn F f (ball 0 1) := fun x hx ↦ extendFrom_extends hf.continuousOn x hx
  have hFS : MapsTo F (sphere 0 1) (range γ) := fun ζ hζ ↦ by
    have hζ' : ζ ∈ closure (ball (0 : ℂ) 1) := by
      rw [closure_ball _ one_ne_zero]; exact sphere_subset_closedBall hζ
    have := mem_closure_iff_nhdsWithin_neBot.1 hζ'
    have ht : Tendsto f (𝓝[ball 0 1] ζ) (𝓝 (F ζ)) :=
      tendsto_extendFrom (hlim ζ (sphere_subset_closedBall hζ))
    refine hfr (hΩ.frontier_eq ▸ ⟨mem_closure_of_tendsto ht
      (eventually_of_mem self_mem_nhdsWithin hm), fun hΩmem ↦ ?_⟩)
    have h1 : Tendsto (fun z ↦ g (f z)) (𝓝[ball 0 1] ζ) (𝓝 (g (F ζ))) :=
      (hg _ hΩmem).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨ht, eventually_of_mem self_mem_nhdsWithin hm⟩)
    have h2 : ζ = g (F ζ) := tendsto_nhds_unique (tendsto_id'.2 nhdsWithin_le_nhds)
      (h1.congr' (eventually_of_mem self_mem_nhdsWithin hinv.1))
    exact (mem_ball_zero_iff.1 (hgm hΩmem)).ne (h2 ▸ mem_sphere_zero_iff_norm.1 hζ)
  have hFm : MapsTo F (ball 0 1) Ω := hm.congr hFeq.symm
  have hFinv : InvOn g F (ball 0 1) Ω :=
    ⟨fun x hx ↦ by rw [hFeq hx, hinv.1 hx], fun x hx ↦ by rw [hFeq (hgm hx), hinv.2 hx]⟩
  refine ⟨F, hFc, ?_, hFeq, hFS⟩
  rw [← ball_union_sphere, injOn_union sphere_disjoint_ball.symm]
  exact ⟨hFinv.1.injOn, fun x hx y hy h ↦ eq_of_apply_eq_of_norm_eq_one hΩ hΩc hfr hdisj hγ hinj
    hFc (hf.congr hFeq) hFm hFS hg hgm hFinv (mem_sphere_zero_iff_norm.1 hx)
    (mem_sphere_zero_iff_norm.1 hy) h,
    fun x hx y hy h ↦ disjoint_left.1 hdisj (hFm hx) (h ▸ hFS hy)⟩

end Port

end
