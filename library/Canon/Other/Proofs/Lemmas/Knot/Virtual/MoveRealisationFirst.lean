import Canon.Other.Proofs.Lemmas.Analysis.MonotoneExtension
import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Knot.Virtual.ClearPiece
import Canon.Other.Proofs.Lemmas.Knot.Virtual.FaceLoop

/-!
# A first move that removes a kink by an isotopy

When the projection of a link cuts its surface into discs, an arrow with neighbouring ends is a
loop that bounds a disc off the rest of the projection. So the loop contracts to its crossing and
the corner left there is rounded off: the diagram without the arrow is that of an isotopic link.

## Main result

* `Canon.GaussDiagram.IsGaussDiagramOf.exists_isotopic_of_firstMove`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon

/-- An arm, a corner rounded off and an arm: the path that replaces the loop of a kink, in units
of the length of the arms. -/
def roundedCorner (τ : ℝ) : ℝ × ℝ :=
  ((τ - 1) * (1 - Real.smoothTransition (3 * τ - 1)), τ * Real.smoothTransition (3 * τ - 1))

/-- The rounded corner is smooth. -/
theorem contDiff_roundedCorner : ContDiff ℝ ∞ roundedCorner := by
  have h : ContDiff ℝ ∞ fun τ => Real.smoothTransition (3 * τ - 1) :=
    Real.smoothTransition.contDiff.comp (by fun_prop)
  exact ((contDiff_id.sub contDiff_const).mul (contDiff_const.sub h)).prodMk (contDiff_id.mul h)

/-- The rounded corner runs inside the square of the two arms. -/
theorem roundedCorner_mem {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    roundedCorner τ ∈ Icc (-1 : ℝ) 0 ×ˢ Icc (0 : ℝ) 1 := by
  have h0 := Real.smoothTransition.nonneg (3 * τ - 1)
  have h1 := Real.smoothTransition.le_one (3 * τ - 1)
  obtain ⟨t0, t1⟩ := hτ
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [roundedCorner] <;> nlinarith

/-- The sum of the coordinates of the rounded corner increases with a positive rate. -/
theorem deriv_roundedCorner_sum_pos (τ : ℝ) :
    0 < (deriv roundedCorner τ).1 + (deriv roundedCorner τ).2 := by
  have hd := (contDiff_roundedCorner.differentiable (by simp) τ).hasDerivAt
  have hσ : Monotone fun τ : ℝ => Real.smoothTransition (3 * τ - 1) := fun x y hxy =>
    Real.smoothTransition.monotone (by linarith)
  have hsum : HasDerivAt (fun τ => (roundedCorner τ).1 + (roundedCorner τ).2)
      ((deriv roundedCorner τ).1 + (deriv roundedCorner τ).2) τ :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ hd).add
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ hd)
  have hf : (fun τ => (roundedCorner τ).1 + (roundedCorner τ).2) =
      fun τ => (τ - 1) + Real.smoothTransition (3 * τ - 1) := by
    funext τ; simp only [roundedCorner]; ring
  have hs : HasDerivAt (fun τ => Real.smoothTransition (3 * τ - 1))
      (deriv (fun τ => Real.smoothTransition (3 * τ - 1)) τ) τ :=
    (((Real.smoothTransition.contDiff (n := 1)).comp (by fun_prop :
      ContDiff ℝ 1 fun τ : ℝ => 3 * τ - 1)).differentiable (by simp) τ).hasDerivAt
  rw [hf] at hsum
  rw [hsum.unique (((hasDerivAt_id' τ).sub_const 1).add hs)]
  have : 0 ≤ deriv (fun τ => Real.smoothTransition (3 * τ - 1)) τ := hσ.deriv_nonneg
  linarith

/-- The rounded corner has no double points. -/
theorem injective_roundedCorner : Injective roundedCorner := fun x y e => by
  have hmono : StrictMono fun τ => (τ - 1) + Real.smoothTransition (3 * τ - 1) := fun a b hab => by
    have := Real.smoothTransition.monotone (show 3 * a - 1 ≤ 3 * b - 1 by linarith)
    simp only
    linarith
  refine hmono.injective ?_
  have h1 := congrArg (fun z : ℝ × ℝ => z.1 + z.2) e
  simp only [roundedCorner] at h1
  linear_combination h1

/-- A cellular link with a diagram from which a first move rubs out an arrow is isotopic to one
with the diagram left. -/
theorem GaussDiagram.IsGaussDiagramOf.exists_isotopic_of_firstMove {G H : GaussDiagram}
    {S : ClosedOrientedManifold 2} {M : SurfaceLink S} (hG : G.IsGaussDiagramOf M)
    (hc : M.IsCellular) (h : G.IsFirstMove H) :
    ∃ M', M.IsIsotopic M' ∧ H.IsGaussDiagramOf M' := by
  obtain ⟨hgen, v, hv, hdouble, harr⟩ := isGaussDiagramOf_iff_followsParameters.1 hG
  obtain ⟨a, β, hnext, hE⟩ := h
  set i := (v (a, β)).1 with hi
  set t₀ := (v (a, β)).2 with ht₀
  have hi' : (v (a, !β)).1 = i := by rw [← hnext, hv.next_component]
  set d := circleGap t₀ (v (a, !β)).2 with hd
  set t₁ := t₀ + d with ht₁
  obtain ⟨k₁, hk₁⟩ := exists_add_circleGap t₀ (v (a, !β)).2
  have hq : SameParam (v (a, !β)) (i, t₁) := ⟨hi', k₁, hk₁⟩
  have hd0 : 0 < d := circleGap_pos _ _
  have hd1 : d < 1 := (circleGap_le_one _ _).lt_of_ne fun e => by
    obtain ⟨-, k, hk⟩ := hq
    have h' : SameParam (v (a, !β)) (v (a, β)) :=
      ⟨hi', k - 1, by push_cast; simp only at hk; linarith⟩
    simpa using hv.eq_of_sameParam _ _ h'
  -- the crossing
  have hpq : M.shadow i t₀ = M.shadow i t₁ := by
    rw [show M.shadow i t₁ = _ from (M.shadow_eq_of_sameParam hq).symm]
    cases β <;> [exact (harr a).1.symm; exact (harr a).1]
  have hne : ¬SameParam (i, t₀) (i, t₁) := fun e => by
    simpa using hv.eq_of_sameParam _ _ (e.trans hq.symm)
  obtain ⟨ψ, r, hψ⟩ := hgen.exists_isCrossingMap (p := (i, t₀)) (q := (i, t₁)) hpq hne
  have hr := hψ.pos
  set η := min (r / 4) ((1 - d) / 8) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hηr : η ≤ r / 4 := min_le_left _ _
  have hηd : η ≤ (1 - d) / 8 := min_le_right _ _
  -- the only double points near the loop
  have hinner : ∀ u ∈ Ioo 0 d, ¬M.IsDoublePoint (i, t₀ + 1 * u) := fun u hu hdp => by
    rw [one_mul] at hdp
    obtain ⟨z, hz⟩ := (hdouble _).1 hdp
    obtain ⟨hc', k, hk⟩ := hz
    have hgap : circleGap t₀ (v z).2 = u := circleGap_eq hu.1 (by linarith [hu.2]) ⟨k, hk⟩
    have := hv.next_le (a, β) z hc'
    rw [hnext, hgap] at this
    exact absurd this (not_le.2 hu.2)
  have honly : ∀ t ∈ Icc (t₀ - 3 * η) (t₁ + 3 * η), M.IsDoublePoint (i, t) → t = t₀ ∨ t = t₁ := by
    intro t ht hdp
    by_contra hno
    push Not at hno
    obtain ⟨hn₀, hn₁⟩ := hno
    rcases hn₀.lt_or_gt with h₀ | h₀
    · exact hψ.not_isDoublePoint_left (u := t - t₀)
        (abs_lt.2 ⟨by linarith [ht.1], by linarith⟩) (sub_ne_zero.2 hn₀) (by simpa using hdp)
    rcases hn₁.lt_or_gt with h₁ | h₁
    · exact hinner (t - t₀) ⟨sub_pos.2 h₀, by linarith⟩ (by simpa using hdp)
    · exact hψ.swap.not_isDoublePoint_left (u := t - t₁)
        (abs_lt.2 ⟨by linarith, by linarith [ht.2]⟩) (sub_ne_zero.2 hn₁) (by simpa using hdp)
  have hsame : ∀ {s t : ℝ}, s ∈ Icc (t₀ - 3 * η) (t₁ + 3 * η) →
      t ∈ Icc (t₀ - 3 * η) (t₁ + 3 * η) → SameParam (i, s) (i, t) → s = t := by
    rintro s t hs ht ⟨-, k, hk⟩
    simp only at hk
    have h1 : |((k : ℤ) : ℝ)| < 1 := abs_lt.2
      ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
    rw [← Int.cast_abs] at h1
    norm_cast at h1
    rw [Int.abs_lt_one_iff.1 h1] at hk
    simpa using hk.symm
  -- the surface off the ramps
  set W : Set S.carrier := (M.shadow i '' (Icc (t₀ - 3 * η) (t₀ - 2 * η) ∪
    Icc (t₁ + 2 * η) (t₁ + 3 * η)))ᶜ with hWdef
  have hW : M.shadowImageᶜ ⊆ W := compl_subset_compl.2 (image_subset_iff.2 fun u _ =>
    mem_iUnion.2 ⟨i, mem_range_self u⟩)
  have hpiece : ∀ t ∈ Icc (t₀ - η) (t₁ + η), M.shadow i t ∈ W := by
    rintro t ht ⟨u, hu, hut⟩
    have huI : u ∈ Icc (t₀ - 3 * η) (t₁ + 3 * η) := by
      rcases hu with hu | hu <;> constructor <;> linarith [hu.1, hu.2]
    have htI : t ∈ Icc (t₀ - 3 * η) (t₁ + 3 * η) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hut' : u ≠ t := by rcases hu with hu | hu <;> linarith [hu.1, hu.2, ht.1, ht.2]
    rcases honly u huI ⟨(i, Int.fract t), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
        fun e => hut' (hsame huI htI (SameParam.trans (SameParam.symm e) (M.sameParam_fract (i, t)))),
        (M.shadow_eq_of_sameParam (M.sameParam_fract (i, t))).trans hut.symm⟩ with e | e <;>
      rcases hu with hu | hu <;> linarith [hu.1, hu.2]
  -- the square at the crossing that holds the two arms
  set Q : Set (ℝ × ℝ) := Icc (-η) 0 ×ˢ Icc (0 : ℝ) η with hQdef
  have hQball : Q ⊆ ball (0 : ℝ × ℝ) r := fun z hz => mem_ball_zero_prod.2
    ⟨abs_lt.2 ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      abs_lt.2 ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩
  have hQmeet : ∀ z ∈ Q, ∀ x : Fin M.numComponents × ℝ, M.shadow x.1 x.2 = ψ z →
      ∃ t ∈ Icc (t₀ - η) (t₁ + η), SameParam x (i, t) := fun z hz x hx => by
    rcases hψ.eq_shadow z (hQball hz) x hx with ⟨-, e⟩ | ⟨-, e⟩
    · exact ⟨t₀ + z.1, ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, e⟩
    · exact ⟨t₁ + z.2, ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩, e⟩
  have hQW : MapsTo ψ Q W := by
    rintro z hz ⟨u, hu, hut⟩
    obtain ⟨t, ht, e⟩ := hQmeet z hz (i, u) hut
    have huI : u ∈ Icc (t₀ - 3 * η) (t₁ + 3 * η) := by
      rcases hu with hu | hu <;> constructor <;> linarith [hu.1, hu.2]
    obtain rfl := hsame huI ⟨by linarith [ht.1], by linarith [ht.2]⟩ e
    rcases hu with hu | hu <;> linarith [hu.1, hu.2, ht.1, ht.2]
  have hψQ : ContinuousOn ψ Q := hψ.smoothOn.continuousOn.mono hQball
  -- the loop contracts
  have hloop : IntervalHomotopic W t₀ t₁ (M.shadow i) fun _ => M.shadow i t₀ := by
    have h₁ : M.IsCrossingMap (i, t₀ + 1 * d) (i, t₀) (ψ ∘ Prod.swap) r := by
      rw [one_mul]; exact hψ.swap
    obtain ⟨c, s, ε₁, -, -, hε₁, hrule, hstrip, -⟩ := hgen.exists_isEdgeStrip (δ := 1) (ε₀ := -1)
      (.inl rfl) (.inr rfl) hd0 hd1.le hψ h₁ hinner
    have hε : ε₁ = 1 := hε₁.resolve_right fun e => hψ.isPositiveMapAt_swap (hrule.1 e)
    have haxis : ∀ u ∈ Icc 0 d, c (u, 0) = M.shadow i (t₀ + u) := fun u hu => by
      have := hstrip.axis u ⟨by linarith [hstrip.pos, hu.1], by linarith [hstrip.pos, hu.2]⟩
      simpa using this
    have hbot : ∀ u ∈ Icc 0 d, c (u, 0) ∈ W := fun u hu => by
      rw [haxis u hu]
      exact hpiece _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hmono := hc.intervalHomotopic_monogon hstrip hW hbot fun v hv =>
      hstrip.corner (ψ₂ := ψ ∘ Prod.swap) hstrip hε rfl (by rwa [min_self])
    refine (hmono.comp (σ := fun t => (t - t₀) / d) (by fun_prop) (fun t ht => ?_) (by simp)
      (by simp [t₁, hd0.ne'])).congr (by linarith) (fun t ht => ?_) fun t _ => ?_
    · exact ⟨div_nonneg (by linarith [ht.1]) hd0.le, (div_le_one hd0).2 (by linarith [ht.2])⟩
    · beta_reduce
      rw [mul_div_cancel₀ _ hd0.ne', haxis _ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        add_sub_cancel]
    · beta_reduce
      rw [haxis 0 ⟨le_rfl, hd0.le⟩, add_zero]
  -- what is left is the two arms
  set A₀ : ℝ → ℝ × ℝ := fun t => (min 0 (t - t₀), max 0 (t - t₁)) with hA₀
  have harms : IntervalHomotopic W (t₀ - η) (t₁ + η) (M.shadow i) (ψ ∘ A₀) := by
    have hside : ∀ {x y : ℝ}, Icc x y ⊆ Icc (t₀ - η) (t₁ + η) →
        IntervalHomotopic W x y (M.shadow i) (M.shadow i) := fun hsub =>
      .refl (M.contMDiff_shadow i).continuous.continuousOn fun t ht => hpiece t (hsub ht)
    refine (((hside (Icc_subset_Icc le_rfl (by linarith))).congr (by linarith) (fun _ _ => rfl)
      fun t ht => ?_).concat (hloop.congr (by linarith) (fun _ _ => rfl) fun t ht => ?_)
      (by linarith) (by linarith)).concat ((hside (Icc_subset_Icc (by linarith) le_rfl)).congr
      (by linarith) (fun _ _ => rfl) fun t ht => ?_) (by linarith) (by linarith)
    · simp only [comp_apply, hA₀, min_eq_right (sub_nonpos.2 ht.2),
        max_eq_left (show t - t₁ ≤ 0 by linarith [ht.2])]
      rw [hψ.left _ (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
      simp
    · simp only [comp_apply, hA₀, min_eq_left (sub_nonneg.2 ht.1),
        max_eq_left (sub_nonpos.2 ht.2), Prod.mk_zero_zero]
      exact hψ.apply_zero.symm
    · simp only [comp_apply, hA₀, max_eq_right (sub_nonneg.2 ht.1),
        min_eq_left (show 0 ≤ t - t₀ by linarith [ht.1])]
      rw [hψ.right _ (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
      simp
  -- the new piece
  obtain ⟨τ, hτ, hτa, hτb, hτd⟩ := exists_increasing_germs
    (f := fun t => (t - (t₀ - η)) / η) (g := fun t => 1 + (t - (t₁ + η)) / η)
    (show t₀ - η < t₁ + η by linarith) isOpen_univ (mem_univ _)
    (ContDiff.contDiffOn (by fun_prop)) isOpen_univ (mem_univ _)
    (ContDiff.contDiffOn (by fun_prop)) (by simp [hη0]) (by simp [hη0]) (by simp)
  have hτmono : StrictMonoOn τ (Icc (t₀ - η) (t₁ + η)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hτ.continuous.continuousOn fun t ht =>
      hτd t (interior_subset ht)
  have hτI : ∀ t ∈ Icc (t₀ - η) (t₁ + η), τ t ∈ Icc (0 : ℝ) 1 := fun t ht => by
    have h0 : τ (t₀ - η) = 0 := by rw [hτa.eq_of_nhds]; simp
    have h1 : τ (t₁ + η) = 1 := by rw [hτb.eq_of_nhds]; simp
    exact ⟨h0 ▸ hτmono.monotoneOn ⟨le_rfl, by linarith⟩ ht ht.1,
      h1 ▸ hτmono.monotoneOn ht ⟨by linarith, le_rfl⟩ ht.2⟩
  set B₀ : ℝ → ℝ × ℝ := fun t => η • roundedCorner (τ t) with hB₀
  have hB₀Q : MapsTo B₀ (Icc (t₀ - η) (t₁ + η)) Q := fun t ht => by
    obtain ⟨⟨x0, x1⟩, y0, y1⟩ := roundedCorner_mem (hτI t ht)
    simp only [hB₀, hQdef, mem_prod, mem_Icc, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  have hB₀s : ContDiff ℝ ∞ B₀ := (contDiff_roundedCorner.comp hτ).const_smul η
  have hσ0 : ∀ x : ℝ, x ≤ 1 / 3 → Real.smoothTransition (3 * x - 1) = 0 := fun x hx =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  have hσ1 : ∀ x : ℝ, 2 / 3 ≤ x → Real.smoothTransition (3 * x - 1) = 1 := fun x hx =>
    Real.smoothTransition.one_of_one_le (by linarith)
  have hgerm₀ : ψ ∘ B₀ =ᶠ[𝓝 (t₀ - η)] M.shadow i := by
    filter_upwards [hτa, Ioo_mem_nhds (show t₀ - η - η / 3 < t₀ - η by linarith)
      (show t₀ - η < t₀ - η + η / 3 by linarith)] with t hτt ht
    have hσ : Real.smoothTransition (3 * τ t - 1) = 0 := hσ0 _ (by
      rw [hτt, div_le_iff₀ hη0]; linarith [ht.2])
    have hB : B₀ t = (t - t₀, 0) := by
      simp only [hB₀, roundedCorner, hσ, Prod.smul_mk, smul_eq_mul, sub_zero, mul_one, mul_zero]
      rw [hτt]
      refine Prod.ext ?_ rfl
      field_simp
      ring
    rw [comp_apply, hB, hψ.left _ (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
    simp
  have hgerm₁ : ψ ∘ B₀ =ᶠ[𝓝 (t₁ + η)] M.shadow i := by
    filter_upwards [hτb, Ioo_mem_nhds (show t₁ + η - η / 3 < t₁ + η by linarith)
      (show t₁ + η < t₁ + η + η / 3 by linarith)] with t hτt ht
    have hσ : Real.smoothTransition (3 * τ t - 1) = 1 := hσ1 _ (by
      have : -(1 / 3) ≤ (t - (t₁ + η)) / η := by
        rw [le_div_iff₀ hη0]; linarith [ht.1]
      rw [hτt]; linarith)
    have hB : B₀ t = (0, t - t₁) := by
      simp only [hB₀, roundedCorner, hσ, Prod.smul_mk, smul_eq_mul, sub_self, mul_zero, mul_one]
      rw [hτt]
      refine Prod.ext rfl ?_
      field_simp
      ring
    rw [comp_apply, hB, hψ.right _ (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)]
    simp
  have hψat : ∀ t ∈ Icc (t₀ - η) (t₁ + η), ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ ψ (B₀ t) :=
    fun t ht => hψ.smoothOn.contMDiffAt (isOpen_ball.mem_nhds (hQball (hB₀Q ht)))
  have hper0 : Periodic (M.shadow i) 1 := fun t => by simpa using M.shadow_add_int i t 1
  obtain ⟨P', hP', hP'per, hP'out, hP'in⟩ := exists_periodic_piece (M.contMDiff_shadow i) hper0
    (show t₀ - η < t₁ + η by linarith) (by linarith)
    (fun t ht => (hψat t ht).comp t hB₀s.contMDiff.contMDiffAt) hgerm₀ hgerm₁
  -- it is immersed and injective
  have hB₀inj : InjOn B₀ (Icc (t₀ - η) (t₁ + η)) := fun x hx y hy e =>
    hτmono.injOn hx hy (injective_roundedCorner (smul_right_injective _ hη0.ne' e))
  have himm : ∀ t ∈ Icc (t₀ - η) (t₁ + η),
      (curveVelocity (𝓡 2) P' t : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun t ht h0 => by
    have hv1 : HasDerivAt B₀ (η • deriv τ t • deriv roundedCorner (τ t)) t :=
      (((contDiff_roundedCorner.differentiable (by simp) _).hasDerivAt.scomp t
        (hτ.differentiable (by simp) t).hasDerivAt).const_smul η)
    rw [curveVelocity, (hP'in t ht).mfderiv_eq] at h0
    have h1 := (curveVelocity_comp_plane ((hψat t ht).mdifferentiableAt (by simp)) hv1).symm.trans
      (show curveVelocity (𝓡 2) (ψ ∘ B₀) t = (0 : EuclideanSpace ℝ (Fin 2)) from h0)
    have h2 := (hψ.bijective _ (hQball (hB₀Q ht))).injective (h1.trans (map_zero _).symm)
    have h3 := deriv_roundedCorner_sum_pos (τ t)
    have h4 : deriv roundedCorner (τ t) = 0 := by
      simpa [hη0.ne', (hτd t ht).ne'] using h2
    simp [h4] at h3
  have hnew : ∀ t ∈ Icc (t₀ - η) (t₁ + η), ∀ x : Fin M.numComponents × ℝ,
      Function.update M.shadow i P' x.1 x.2 = P' t → SameParam x (i, t) := by
    intro t ht x hx
    rw [(hP'in t ht).eq_of_nhds, comp_apply] at hx
    by_cases hxin : x.1 = i ∧ ∃ k : ℤ, x.2 + k ∈ Icc (t₀ - η) (t₁ + η)
    · obtain ⟨h1, k, hk⟩ := hxin
      rw [h1, Function.update_self, ← (hP'per.int_mul k) x.2,
        show x.2 + k * 1 = x.2 + k by ring, (hP'in _ hk).eq_of_nhds, comp_apply] at hx
      have e := hB₀inj hk ht (hψ.injOn (hQball (hB₀Q hk)) (hQball (hB₀Q ht)) hx)
      exact ⟨h1, k, by simp only; linarith⟩
    · exfalso
      push Not at hxin
      have hupd : Function.update M.shadow i P' x.1 x.2 = M.shadow x.1 x.2 := by
        by_cases h1 : x.1 = i
        · rw [h1, Function.update_self]
          set k := -⌊x.2 - (t₁ + η)⌋ with hk
          have hk1 : x.2 + k ∈ Ico (t₁ + η) (t₁ + η + 1) := by
            simp only [hk, Int.cast_neg]
            constructor <;> linarith [Int.floor_le (x.2 - (t₁ + η)),
              Int.lt_floor_add_one (x.2 - (t₁ + η))]
          have hk2 : x.2 + k ≤ t₀ - η + 1 := by
            by_contra! hgt
            exact hxin h1 (k - 1) ⟨by push_cast; linarith, by push_cast; linarith [hk1.2]⟩
          rw [← M.shadow_add_int i x.2 k, ← hP'out _ ⟨hk1.1, hk2⟩]
          simpa using ((hP'per.int_mul k) x.2).symm
        · rw [Function.update_of_ne h1]
      obtain ⟨u, hu, h1, k, hk⟩ := hQmeet _ (hB₀Q ht) x (hupd ▸ hx)
      exact hxin h1 k (by simp only at hk; rwa [← hk])
  -- the homotopy
  obtain ⟨K, hK, hKW, hK', hKe⟩ := (harms.trans (IntervalHomotopic.of_convex
    ((convex_Icc (-η) 0).prod (convex_Icc 0 η)) hψQ hQW (by linarith)
    (α := A₀) (β := B₀) (by simp only [hA₀]; fun_prop) hB₀s.continuous.continuousOn
    (fun t ht => ⟨⟨le_min (by linarith) (by linarith [ht.1]), min_le_left _ _⟩,
      le_max_left _ _, max_le hη0.le (by linarith [ht.2])⟩) hB₀Q
    (hψ.injOn (hQball ⟨⟨le_min (by linarith) (by linarith), min_le_left _ _⟩,
        le_max_left _ _, max_le hη0.le (by linarith)⟩)
      (hQball (hB₀Q ⟨le_rfl, by linarith⟩))
      ((harms.ends (by linarith)).1.trans hgerm₀.eq_of_nhds.symm))
    (hψ.injOn (hQball ⟨⟨le_min (by linarith) (by linarith), min_le_left _ _⟩,
        le_max_left _ _, max_le hη0.le (by linarith)⟩)
      (hQball (hB₀Q ⟨by linarith, le_rfl⟩))
      ((harms.ends (by linarith)).2.trans hgerm₁.eq_of_nhds.symm))
    (fun _ _ => rfl) fun t ht => (hP'in t ht).eq_of_nhds) (by linarith))
  refine exists_isotopic_of_clearPiece hgen hv hdouble harr hE i
    (A := t₀ - 3 * η) (a' := t₀ - 2 * η) (a := t₀ - η) (b := t₁ + η) (b' := t₁ + 2 * η)
    (B := t₁ + 3 * η) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (decide (M.height i t₀ < M.height i t₁)) (fun t ht hdp => ?_) ?_ ?_ ?_
    hP' hP'per hP'out himm hnew K hK
    (fun p hp u hu e => hKW hp ⟨u, hu, e⟩) (fun t ht => (hK' t ht).1)
    (fun t ht => (hK' t ht).2) (fun s hs => (hKe s hs).1) fun s hs => (hKe s hs).2
  · rcases honly t ht hdp with rfl | rfl <;> constructor <;> linarith
  · intro t ht x hx hout
    exfalso
    by_cases he : SameParam x (i, t)
    · obtain ⟨h1, k, hk⟩ := he
      exact hout h1 k (by simp only at hk; rw [← hk]; constructor <;> linarith [ht.1, ht.2])
    have hne' : ¬SameParam (i, t₀) (i, t₁) := hne
    have hdp : M.IsDoublePoint (i, t) := ⟨(x.1, Int.fract x.2),
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
      fun e => he ((M.sameParam_fract x).symm.trans e),
      (M.shadow_eq_of_sameParam (M.sameParam_fract x)).trans hx.symm⟩
    have hs : M.shadow x.1 x.2 = M.shadow i t₀ := by
      rcases honly t ⟨by linarith [ht.1], by linarith [ht.2]⟩ hdp with rfl | rfl
      exacts [hx.symm, hx.symm.trans hpq.symm]
    rcases hgen.sameParam_or_of_shadow_eq (p := (i, t₀)) (q := (i, t₁)) hpq hne' hs with
      ⟨h1, k, hk⟩ | ⟨h1, k, hk⟩ <;>
      exact hout h1 k (by simp only at hk; rw [← hk]; constructor <;> linarith)
  · intro x hx y hy hxy he
    have hdp : ∀ {x y : ℝ}, x ∈ Icc (t₀ - η) (t₁ + η) → y ∈ Icc (t₀ - η) (t₁ + η) → x ≠ y →
        M.shadow i x = M.shadow i y → x = t₀ ∨ x = t₁ := fun {x y} hx hy hne e =>
      honly x ⟨by linarith [hx.1], by linarith [hx.2]⟩
        ⟨(i, Int.fract y), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩,
          fun e' => hne (hsame ⟨by linarith [hx.1], by linarith [hx.2]⟩
            ⟨by linarith [hy.1], by linarith [hy.2]⟩
            (SameParam.trans (SameParam.symm e') (M.sameParam_fract (i, y)))),
          (M.shadow_eq_of_sameParam (M.sameParam_fract (i, y))).trans e.symm⟩
    rcases hdp hx hy hxy.ne he with rfl | rfl <;>
      rcases hdp hy hx hxy.ne' he.symm with rfl | rfl
    · exact absurd hxy (lt_irrefl _)
    · rcases (M.height_ne_of_shadow_eq (p := (i, t₀)) (q := (i, t₁)) hpq hne).lt_or_gt with h | h
      · simp [h]
      · simp [h, h.not_gt]
    · linarith
    · exact absurd hxy (lt_irrefl _)
  · refine fun c => ⟨fun hc' => ⟨β, ?_⟩, ?_⟩
    · rw [Finset.mem_singleton.1 hc']
      exact ⟨hi.symm, 0, by push_cast; constructor <;> linarith⟩
    · rintro ⟨γ, hγi, k, hk⟩
      have hdp : M.IsDoublePoint (i, (v (c, γ)).2 + k) :=
        (hdouble _).2 ⟨(c, γ), hγi, k, rfl⟩
      have hs : SameParam (v (c, γ)) (i, (v (c, γ)).2 + k) := ⟨hγi, k, rfl⟩
      rcases honly _ ⟨by linarith [hk.1], by linarith [hk.2]⟩ hdp with e | e <;> rw [e] at hs
      · exact Finset.mem_singleton.2 (congrArg Prod.fst (hv.eq_of_sameParam (c, γ) (a, β) hs))
      · exact Finset.mem_singleton.2
          (congrArg Prod.fst (hv.eq_of_sameParam (c, γ) (a, !β) (hs.trans hq.symm)))

end Canon
