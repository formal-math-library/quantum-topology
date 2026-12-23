import Canon.Other.Proofs.Lemmas.Analysis.PartialDeriv
import Canon.Other.Proofs.Lemmas.Knot.Concordance
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Concordance is transitive

Near an end, an annulus can be flattened into a product collar of any small slope, by pushing its
parameter into the end and shearing the level. Two flattened annuli then glue smoothly.
-/

noncomputable section

open scoped ContDiff Topology
open Filter Set

namespace Canon

namespace Concordance

variable {K K' K'' : Knot} (F : Concordance K K')

lemma map_zero_curve (s : ℝ) : F.toFun (s, 0) = ((toSphereThree (K.curve s)).1, 0) := by
  rw [F.map_zero ⟨0, Nat.one_pos.trans_eq (K.2 : K.1.numComponents = 1).symm⟩ s, K.curve_apply]

lemma map_one_curve (s : ℝ) : F.toFun (s, 1) = ((toSphereThree (K'.curve s)).1, 1) := by
  rw [F.map_one ⟨0, Nat.one_pos.trans_eq (K'.2 : K'.1.numComponents = 1).symm⟩ s, K'.curve_apply]

lemma periodic_int (k : ℤ) (s t : ℝ) : F.toFun (s + k, t) = F.toFun (s, t) := by
  have h : Function.Periodic (fun u => F.toFun (u, t)) 1 := fun u => F.periodic u t
  simpa using h.int_mul k s

lemma periodic_fract (s t : ℝ) : F.toFun (Int.fract s, t) = F.toFun (s, t) := by
  conv_rhs => rw [← Int.fract_add_floor s, F.periodic_int]

lemma differentiableAt_toFun (p : ℝ × ℝ) : DifferentiableAt ℝ F.toFun p :=
  F.smooth.differentiable (by simp) p

/-- At the far end the annulus runs along the knot and crosses the level transversely. -/
lemma partials_one (s : ℝ) : (partialTime F.toFun (s, 1)).1 ≠ 0 ∧
    (partialTime F.toFun (s, 1)).2 = 0 ∧ 0 < (partialParam F.toFun (s, 1)).2 := by
  have h := hasDerivAt_along (f := F.toFun) (hasDerivAt_const s (1 : ℝ))
    (F.differentiableAt_toFun (s, 1))
  rw [zero_smul, add_zero] at h
  have e : (fun u => F.toFun (u, 1)) = fun u => ((toSphereThree (K'.curve u)).1, (1 : ℝ)) :=
    funext F.map_one_curve
  rw [e] at h
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    refine deriv_coe_toSphereThree_comp_ne_zero (K'.contDiff_curve.differentiable (by simp) s)
      (K'.deriv_curve_ne_zero s) ?_
    exact ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 4)) ℝ).hasFDerivAt.comp_hasDerivAt s
      h).deriv.trans h0
  · exact ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 4)) ℝ).hasFDerivAt.comp_hasDerivAt s
      h).unique (hasDerivAt_const s (1 : ℝ))
  · have h2 : HasDerivAt (fun t => (F.toFun (s, t)).2) (partialParam F.toFun (s, 1)).2 1 :=
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 4)) ℝ).hasFDerivAt.comp_hasDerivAt 1
        (hasDerivAt_param (F.differentiableAt_toFun _))
    exact h2.deriv ▸ F.transverse_one s

/-- Near a point of the far end, two points over the same point of the sphere are ordered in
level as in parameter, with a definite slope. -/
lemma eventually_ordered (s : ℝ) :
    ∀ᶠ z in 𝓝 ((((s, 1) : ℝ × ℝ), ((s, 1) : ℝ × ℝ)), (0 : ℝ)),
      (F.toFun z.1.1).1 = (F.toFun z.1.2).1 → z.1.2.2 ≤ z.1.1.2 →
        z.1.1 = z.1.2 ∨ z.1.2.2 < z.1.1.2 ∧
          z.2 * (z.1.1.2 - z.1.2.2) < (F.toFun z.1.1).2 - (F.toFun z.1.2).2 := by
  obtain ⟨hu, ht, hm⟩ := F.partials_one s
  set u := (partialTime F.toFun (s, 1)).1 with hu'
  set w := (partialParam F.toFun (s, 1)).1 with hw'
  set m := (partialParam F.toFun (s, 1)).2 with hm'
  have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
  set C := (2 * ‖w‖ + ‖u‖) / ‖u‖ with hC
  have hC0 : 0 < C := by positivity
  set ε := min (‖u‖ / 2) (m / (4 * (C + 1))) with hε
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hstrict := ((F.smooth.contDiffAt (x := (s, 1))).hasStrictFDerivAt (by simp)).isLittleO.def hε0
  filter_upwards [(continuous_fst.tendsto _).eventually hstrict,
    (continuous_snd.tendsto _).eventually (eventually_lt_nhds (half_pos hm))] with z hz hc he hle
  obtain ⟨⟨p, q⟩, c⟩ := z
  simp only at hz hc he hle ⊢
  rw [fderiv_apply_eq] at hz
  set a := (p - q).1 with ha
  set b := (p - q).2 with hb
  have hd : ‖p - q‖ ≤ |a| + |b| :=
    max_le (le_add_of_nonneg_right (abs_nonneg b)) (le_add_of_nonneg_left (abs_nonneg a))
  have hd' : ε * ‖p - q‖ ≤ ε * (|a| + |b|) := mul_le_mul_of_nonneg_left hd hε0.le
  have hb0 : 0 ≤ b := sub_nonneg.2 hle
  have h1 := ((norm_fst_le _).trans hz).trans hd'
  have h2 := ((norm_snd_le _).trans hz).trans hd'
  simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, he, sub_self, zero_sub, norm_neg,
    ← hu', ← hw'] at h1
  simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, ht, ← hm', Real.norm_eq_abs, smul_eq_mul,
    mul_zero, zero_add] at h2
  rw [abs_of_nonneg hb0] at h1 h2
  have h3 : |a| * ‖u‖ ≤ ε * (|a| + b) + b * ‖w‖ := by
    have := norm_sub_norm_le (a • u) (-(b • w))
    rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hb0,
      sub_neg_eq_add] at this
    linarith
  have h4 : |a| ≤ C * b := by
    rw [hC, div_mul_eq_mul_div, le_div_iff₀ hu0]
    have := mul_le_mul_of_nonneg_right (min_le_left (‖u‖ / 2) (m / (4 * (C + 1))))
      (add_nonneg (abs_nonneg a) hb0)
    rw [← hε] at this
    linarith
  rcases hb0.eq_or_lt with hb1 | hb1
  · left
    have : |a| ≤ 0 := by rw [← hb1, mul_zero] at h4; exact h4
    refine sub_eq_zero.1 (Prod.ext ?_ hb1.symm)
    exact abs_nonpos_iff.1 this
  right
  refine ⟨sub_pos.1 hb1, ?_⟩
  have h5 : ε * (|a| + b) ≤ m / 4 * b := by
    have e1 : ε * (C + 1) ≤ m / 4 := by
      have := min_le_right (‖u‖ / 2) (m / (4 * (C + 1)))
      rw [← hε, le_div_iff₀ (by positivity)] at this
      linarith
    calc ε * (|a| + b) ≤ ε * ((C + 1) * b) := by gcongr; linarith
      _ = ε * (C + 1) * b := by ring
      _ ≤ m / 4 * b := by gcongr
  have h6 := (abs_le.1 h2).1
  show c * b < _
  nlinarith

/-- The same on the whole collar, up to the period. -/
lemma eventually_collar : ∀ᶠ z in 𝓝 ((((1 : ℝ), (1 : ℝ))), (0 : ℝ)),
    ∀ y ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      (F.toFun (y.1, z.1.1)).1 = (F.toFun (y.2, z.1.2)).1 → z.1.2 ≤ z.1.1 →
        (z.1.1 = z.1.2 ∧ ∃ k : ℤ, y.2 = y.1 + k) ∨ z.1.2 < z.1.1 ∧
          z.2 * (z.1.1 - z.1.2) < (F.toFun (y.1, z.1.1)).2 - (F.toFun (y.2, z.1.2)).2 := by
  refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
    (P := fun (z : (ℝ × ℝ) × ℝ) (y : ℝ × ℝ) =>
      (F.toFun (y.1, z.1.1)).1 = (F.toFun (y.2, z.1.2)).1 → z.1.2 ≤ z.1.1 →
        (z.1.1 = z.1.2 ∧ ∃ k : ℤ, y.2 = y.1 + k) ∨ z.1.2 < z.1.1 ∧
          z.2 * (z.1.1 - z.1.2) < (F.toFun (y.1, z.1.1)).2 - (F.toFun (y.2, z.1.2)).2) ?_
  rintro ⟨s, s'⟩ -
  by_cases h : (F.toFun (s, 1)).1 = (F.toFun (s', 1)).1
  · have h' : F.toFun (s, 1) = F.toFun (s', 1) :=
      Prod.ext h (by rw [F.map_one_curve, F.map_one_curve])
    obtain ⟨k, rfl⟩ := (F.eq_imp s s' 1 (by simp) 1 (by simp) h').2
    have hg : Continuous fun z : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) =>
        (((z.2.1 + (k : ℝ), z.1.1.1), (z.2.2, z.1.1.2)), z.1.2) := by fun_prop
    filter_upwards [(hg.tendsto' ((((1 : ℝ), (1 : ℝ)), (0 : ℝ)), (s, s + k)) _ rfl).eventually
      (F.eventually_ordered (s + k))] with z hz he hle
    simp only [F.periodic_int] at hz
    rcases hz he hle with h1 | h1
    · simp only [Prod.mk.injEq] at h1
      exact Or.inl ⟨h1.2, k, h1.1.symm⟩
    · exact Or.inr h1
  · have hc := F.smooth.continuous
    have hf : Continuous fun z : ((ℝ × ℝ) × ℝ) × (ℝ × ℝ) =>
        ((F.toFun (z.2.1, z.1.1.1)).1, (F.toFun (z.2.2, z.1.1.2)).1) := by fun_prop
    filter_upwards [hf.continuousAt.eventually_mem
      ((isClosed_diagonal.isOpen_compl).mem_nhds (show _ ∈ (diagonal _)ᶜ from h))] with z hz he
    exact absurd he hz

/-- In a collar the annulus crosses the levels faster than a small slope. -/
lemma eventually_slope : ∀ᶠ z in 𝓝 (((1 : ℝ), (0 : ℝ))), ∀ s ∈ Icc (0 : ℝ) 1,
    (partialTime F.toFun (s, z.1)).1 ≠ 0 ∧ 3 / 4 < (F.toFun (s, z.1)).2 ∧
      z.2 < (partialParam F.toFun (s, z.1)).2 - |(partialTime F.toFun (s, z.1)).2| *
        ‖(partialParam F.toFun (s, z.1)).1‖ / ‖(partialTime F.toFun (s, z.1)).1‖ := by
  refine isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun (z : ℝ × ℝ) (s : ℝ) => (partialTime F.toFun (s, z.1)).1 ≠ 0 ∧
      3 / 4 < (F.toFun (s, z.1)).2 ∧
      z.2 < (partialParam F.toFun (s, z.1)).2 - |(partialTime F.toFun (s, z.1)).2| *
        ‖(partialParam F.toFun (s, z.1)).1‖ / ‖(partialTime F.toFun (s, z.1)).1‖) fun s _ => ?_
  obtain ⟨hu, ht, hm⟩ := F.partials_one s
  have hT := (contDiff_partialTime F.smooth).continuous
  have hP := (contDiff_partialParam F.smooth).continuous
  have hF := F.smooth.continuous
  refine Filter.Eventually.and ?_ (Filter.Eventually.and ?_ ?_)
  · exact (show Continuous fun z : (ℝ × ℝ) × ℝ => (partialTime F.toFun (z.2, z.1.1)).1 by
      fun_prop).continuousAt.eventually_ne hu
  · exact (show Continuous fun z : (ℝ × ℝ) × ℝ => (F.toFun (z.2, z.1.1)).2 by
      fun_prop).continuousAt.eventually (lt_mem_nhds (by simp only [F.map_one_curve]; norm_num))
  · refine ContinuousAt.eventually_lt (by fun_prop)
      (ContinuousAt.sub (by fun_prop) (ContinuousAt.div (by fun_prop) (by fun_prop)
        (norm_ne_zero_iff.2 hu))) ?_
    simp only [ht, abs_zero, zero_mul, zero_div, sub_zero]
    exact hm

/-- A thin collar, sheared a little, misses the rest of the annulus. -/
lemma eventually_apart {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ z in 𝓝 (((1 : ℝ), (0 : ℝ))),
    ∀ y ∈ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) (1 - δ),
      F.toFun (y.1.2, y.2) ≠ ((F.toFun (y.1.1, z.1)).1, (F.toFun (y.1.1, z.1)).2 - z.2) := by
  refine ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).eventually_forall_of_forall_eventually
    (P := fun (z : ℝ × ℝ) (y : (ℝ × ℝ) × ℝ) =>
      F.toFun (y.1.2, y.2) ≠ ((F.toFun (y.1.1, z.1)).1, (F.toFun (y.1.1, z.1)).2 - z.2)) ?_
  rintro ⟨⟨s, s'⟩, t⟩ ⟨-, ht⟩
  have hF := F.smooth.continuous
  have hf : Continuous fun z : (ℝ × ℝ) × ((ℝ × ℝ) × ℝ) => (F.toFun (z.2.1.2, z.2.2),
      ((F.toFun (z.2.1.1, z.1.1)).1, (F.toFun (z.2.1.1, z.1.1)).2 - z.1.2)) := by fun_prop
  refine hf.continuousAt.eventually_mem ((isClosed_diagonal.isOpen_compl).mem_nhds ?_)
  intro h
  simp only [Set.mem_diagonal_iff, sub_zero] at h
  have h' := (F.eq_imp s' s t ⟨ht.1, by linarith [ht.2]⟩ 1 (by simp) h).1
  linarith [ht.2, h']

/-- The parameter pushed into the far end over an interval of length `η`. -/
def pushEnd (η t : ℝ) : ℝ := t + Real.smoothTransition ((t - (1 - η)) / (η / 2)) * (1 - t)

section pushEnd

variable {η : ℝ}

lemma contDiff_pushEnd (η : ℝ) : ContDiff ℝ ∞ (pushEnd η) :=
  contDiff_id.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)).mul (contDiff_const.sub contDiff_id))

lemma pushEnd_of_le (hη : 0 < η) {t : ℝ} (ht : t ≤ 1 - η) : pushEnd η t = t := by
  rw [pushEnd, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))]
  ring

lemma pushEnd_of_ge (hη : 0 < η) {t : ℝ} (ht : 1 - η / 2 ≤ t) : pushEnd η t = 1 := by
  rw [pushEnd, Real.smoothTransition.one_of_one_le
    ((one_le_div (by linarith)).2 (by linarith))]
  ring

lemma pushEnd_mem {t : ℝ} (ht : t ≤ 1) : pushEnd η t ∈ Icc t 1 := by
  have h := Real.smoothTransition.le_one ((t - (1 - η)) / (η / 2))
  have h' := Real.smoothTransition.nonneg ((t - (1 - η)) / (η / 2))
  unfold pushEnd
  exact ⟨by nlinarith, by nlinarith⟩

lemma monotone_pushEnd (hη : 0 < η) : Monotone (pushEnd η) := by
  refine monotone_of_deriv_nonneg ((contDiff_pushEnd η).differentiable (by simp)) fun t => ?_
  set g : ℝ → ℝ := fun t => Real.smoothTransition ((t - (1 - η)) / (η / 2)) with hg
  have hgd : HasDerivAt g (deriv g t) t :=
    ((Real.smoothTransition.contDiff (n := 1)).comp
      ((contDiff_id.sub contDiff_const).div_const _) |>.differentiable one_ne_zero t).hasDerivAt
  have hmono : Monotone g := fun a b hab => Real.smoothTransition.monotone
    (div_le_div_of_nonneg_right (sub_le_sub_right hab _) (by linarith))
  have hd : HasDerivAt (pushEnd η) (1 + (deriv g t * (1 - t) + g t * (-1))) t :=
    (hasDerivAt_id t).add (hgd.mul ((hasDerivAt_id t).const_sub 1))
  rcases le_or_gt t 1 with ht | ht
  · rw [hd.deriv]
    have h1 : g t ≤ 1 := Real.smoothTransition.le_one _
    have h2 : 0 ≤ deriv g t * (1 - t) := mul_nonneg hmono.deriv_nonneg (sub_nonneg.2 ht)
    linarith
  · have e : pushEnd η =ᶠ[𝓝 t] fun _ => 1 :=
      (eventually_gt_nhds ht).mono fun x hx => pushEnd_of_ge hη (by linarith)
    rw [e.deriv_eq, deriv_const]

end pushEnd

include F in
/-- Any small slope is that of a product collar at the far end of some concordance. -/
theorem exists_collar : ∃ ε > 0, ∀ c ∈ Ioo (0 : ℝ) ε, ∃ (G : Concordance K K') (η : ℝ), 0 < η ∧
    ∀ s t, 1 - η ≤ t → G.toFun (s, t) = ((toSphereThree (K'.curve s)).1, 1 + c * (t - 1)) := by
  obtain ⟨ε₁, hε₁, h₁⟩ := Metric.eventually_nhds_iff.1 F.eventually_collar
  obtain ⟨ε₂, hε₂, h₂⟩ := Metric.eventually_nhds_iff.1 F.eventually_slope
  set δ := min (min (ε₁ / 2) (ε₂ / 2)) (1 / 4) with hδdef
  have hδ : 0 < δ := lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  have hδ₁ : δ < ε₁ := by
    linarith [(min_le_left _ _).trans (min_le_left (ε₁ / 2) (ε₂ / 2)) |> hδdef.le.trans]
  have hδ₂ : δ < ε₂ := by
    linarith [(min_le_left _ _).trans (min_le_right (ε₁ / 2) (ε₂ / 2)) |> hδdef.le.trans]
  have hδ₄ : δ ≤ 1 / 4 := min_le_right _ _
  obtain ⟨ε₃, hε₃, h₃⟩ := Metric.eventually_nhds_iff.1 (F.eventually_apart hδ)
  set η := min (δ / 2) (ε₃ / 2) with hηdef
  have hη : 0 < η := lt_min (by linarith) (by linarith)
  have hηδ : η < δ := by linarith [min_le_left (δ / 2) (ε₃ / 2)]
  have hη₃ : η < ε₃ := by linarith [min_le_right (δ / 2) (ε₃ / 2)]
  refine ⟨min (min ε₁ ε₂) 1, lt_min (lt_min hε₁ hε₂) one_pos, fun c hc => ?_⟩
  have hc0 := hc.1
  obtain ⟨⟨hc₁, hc₂⟩, hc1⟩ : (c < ε₁ ∧ c < ε₂) ∧ c < 1 := by
    simpa [lt_min_iff] using hc.2
  set γ := pushEnd η with hγ
  let g : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × ℝ := fun p =>
    ((F.toFun (p.1, γ p.2)).1, (F.toFun (p.1, γ p.2)).2 - c * (γ p.2 - p.2))
  have hgs : ContDiff ℝ ∞ g := by
    have h := F.smooth.comp (contDiff_fst.prodMk ((contDiff_pushEnd η).comp contDiff_snd))
    exact h.fst.prodMk (h.snd.sub (contDiff_const.mul
      (((contDiff_pushEnd η).comp contDiff_snd).sub contDiff_snd)))
  have hlow : ∀ {t}, t ≤ 1 - η → ∀ s, g (s, t) = F.toFun (s, t) := fun {t} ht s => by
    simp [g, hγ, pushEnd_of_le hη ht]
  have hhigh : ∀ {t}, 1 - η / 2 ≤ t → ∀ s,
      g (s, t) = ((toSphereThree (K'.curve s)).1, 1 + c * (t - 1)) := fun {t} ht s => by
    simp only [g, hγ, pushEnd_of_ge hη ht, F.map_one_curve, Prod.mk.injEq, true_and]
    ring
  have hwin : ∀ {t}, t ∈ Icc (0 : ℝ) 1 → 1 - η < t →
      γ t ∈ Ioc (1 - η) 1 ∧ c * (γ t - t) < η := fun {t} ht hlt => by
    obtain ⟨ha, hb⟩ := pushEnd_mem (η := η) ht.2
    refine ⟨⟨hlt.trans_le ha, hb⟩, ?_⟩
    calc c * (γ t - t) ≤ 1 * (γ t - t) := mul_le_mul_of_nonneg_right hc1.le (sub_nonneg.2 ha)
      _ < η := by linarith
  have hslope : ∀ v ∈ Ioc (1 - δ) 1, ∀ s, (partialTime F.toFun (Int.fract s, v)).1 ≠ 0 ∧
      3 / 4 < (F.toFun (Int.fract s, v)).2 ∧
      c < (partialParam F.toFun (Int.fract s, v)).2 -
        |(partialTime F.toFun (Int.fract s, v)).2| *
          ‖(partialParam F.toFun (Int.fract s, v)).1‖ /
            ‖(partialTime F.toFun (Int.fract s, v)).1‖ := fun v hv s => by
    refine h₂ (y := (v, c)) ?_ _ ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff, abs_lt]
    exact ⟨⟨by linarith [hv.1], by linarith [hv.2]⟩, by linarith, hc₂⟩
  let G : Concordance K K' :=
  { toFun := g
    smooth := hgs
    periodic := fun s t => by simp [g, F.periodic]
    mem_cylinder := fun s t ht => by
      obtain ⟨ha, hb⟩ := pushEnd_mem (η := η) ht.2
      have hv : γ t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans ha, hb⟩
      obtain ⟨hn, h0, h1⟩ := F.mem_cylinder s (γ t) hv
      refine ⟨hn, ?_, ?_⟩
      · rcases le_or_gt t (1 - η) with h | h
        · rw [hlow h]; exact (F.mem_cylinder s t ht).2.1
        · obtain ⟨hw, hs⟩ := hwin ht h
          have h3 := (hslope _ ⟨by linarith [hw.1], hw.2⟩ s).2.1
          rw [F.periodic_fract] at h3
          show 0 ≤ (F.toFun (s, γ t)).2 - c * (γ t - t)
          linarith
      · show (F.toFun (s, γ t)).2 - c * (γ t - t) ≤ 1
        nlinarith
    mem_interior := fun s t ht => by
      rcases le_or_gt t (1 - η) with h | h
      · rw [hlow h]; exact F.mem_interior s t ht
      obtain ⟨hw, hs⟩ := hwin ⟨ht.1.le, ht.2.le⟩ h
      have ha := (pushEnd_mem (η := η) ht.2.le).1
      have h3 := (hslope _ ⟨by linarith [hw.1], hw.2⟩ s).2.1
      rw [F.periodic_fract] at h3
      refine ⟨show 0 < (F.toFun (s, γ t)).2 - c * (γ t - t) by linarith,
        show (F.toFun (s, γ t)).2 - c * (γ t - t) < 1 from ?_⟩
      rcases hw.2.eq_or_lt with h1 | h1
      · rw [h1, F.map_one_curve]; nlinarith [ht.2]
      · have := (F.mem_interior s (γ t) ⟨by linarith [hw.1], h1⟩).2
        nlinarith
    map_zero := fun i s => by rw [hlow (by linarith)]; exact F.map_zero i s
    map_one := fun i s => by
      rw [hhigh (by linarith), ← K'.curve_apply i]
      simp
    eq_imp := by
      have key : ∀ s s', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, 1 - δ < γ t →
          γ t' ≤ γ t → g (s, t) = g (s', t') → t = t' ∧ ∃ k : ℤ, s' = s + k := by
        intro s s' t ht t' ht' hv hle h
        have hb := (pushEnd_mem (η := η) ht.2).2
        rcases lt_or_ge (1 - δ) (γ t') with hv' | hv'
        · have hb' := (pushEnd_mem (η := η) ht'.2).2
          obtain ⟨hA, hτ⟩ : (F.toFun (s, γ t)).1 = (F.toFun (s', γ t')).1 ∧
              (F.toFun (s, γ t)).2 - c * (γ t - t) = (F.toFun (s', γ t')).2 - c * (γ t' - t') :=
            Prod.ext_iff.1 h
          have := h₁ (y := ((γ t, γ t'), c)) (by
            simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff, abs_lt]
            exact ⟨⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, by linarith, hc₁⟩)
            (Int.fract s, Int.fract s') ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
              ⟨Int.fract_nonneg s', (Int.fract_lt_one s').le⟩⟩
            (by simpa only [F.periodic_fract] using hA) hle
          simp only [F.periodic_fract] at this
          rcases this with ⟨he, k, hk⟩ | ⟨hlt, hsl⟩
          · have e : F.toFun (s, γ t) = F.toFun (s', γ t') := by
              rw [← F.periodic_fract s, ← F.periodic_fract s', he, hk, F.periodic_int]
            refine ⟨?_, k + ⌊s'⌋ - ⌊s⌋, ?_⟩
            · rw [e, he] at hτ
              have : c * (t - t') = 0 := by linarith
              linarith [(mul_eq_zero.1 this).resolve_left hc0.ne']
            · push_cast
              linarith [Int.fract_add_floor s, Int.fract_add_floor s']
          · exfalso
            have htt : t' < t := by
              by_contra hn
              exact absurd (monotone_pushEnd hη (not_lt.1 hn)) (not_le.2 hlt)
            nlinarith
        · have ht1 : t' ≤ 1 - δ := (pushEnd_mem (η := η) ht'.2).1.trans hv'
          rw [hlow (by linarith) s'] at h
          rcases le_or_gt t (1 - η) with h0 | h0
          · rw [hlow h0] at h
            exact F.eq_imp s s' t ht t' ht' h
          exfalso
          obtain ⟨hw, hs⟩ := hwin ht h0
          have ha := (pushEnd_mem (η := η) ht.2).1
          refine h₃ (y := (γ t, c * (γ t - t))) ?_ ((Int.fract s, Int.fract s'), t')
            ⟨⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩,
              ⟨Int.fract_nonneg s', (Int.fract_lt_one s').le⟩⟩, ht'.1, ht1⟩ ?_
          · simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff, abs_lt]
            exact ⟨⟨by linarith [hw.1], by linarith [hw.2]⟩, by nlinarith, by linarith⟩
          · simp only [F.periodic_fract]
            exact h.symm
      intro s s' t ht t' ht' h
      rcases le_or_gt (γ t) (1 - δ) with hv | hv
      · rcases le_or_gt (γ t') (1 - δ) with hv' | hv'
        · rw [hlow (by linarith [(pushEnd_mem (η := η) ht.2).1]),
            hlow (by linarith [(pushEnd_mem (η := η) ht'.2).1])] at h
          exact F.eq_imp s s' t ht t' ht' h
        · obtain ⟨e, k, hk⟩ := key s' s t' ht' t ht hv' (by linarith) h.symm
          exact ⟨e.symm, -k, by push_cast; linarith⟩
      · rcases le_total (γ t') (γ t) with hle | hle
        · exact key s s' t ht t' ht' hv hle h
        · obtain ⟨e, k, hk⟩ := key s' s t' ht' t ht (hv.trans_le hle) hle h.symm
          exact ⟨e.symm, -k, by push_cast; linarith⟩
    immersion := fun s t ht => by
      rcases lt_or_ge t (1 - η) with hlt | hge
      · have e : g =ᶠ[𝓝 (s, t)] F.toFun :=
          ((continuous_snd.tendsto (s, t)).eventually (eventually_lt_nhds hlt)).mono
            fun p hp => hlow hp.le p.1
        rw [e.fderiv_eq]
        exact F.immersion s t ht
      · obtain ⟨ha, hb⟩ := pushEnd_mem (η := η) ht.2
        have hγd : HasDerivAt γ (deriv γ t) ((s, t) : ℝ × ℝ).2 :=
          ((contDiff_pushEnd η).differentiable (by simp) t).hasDerivAt
        have hγ0 : 0 ≤ deriv γ t := (monotone_pushEnd hη).deriv_nonneg
        have hq : HasFDerivAt (fun p : ℝ × ℝ => (p.1, γ p.2))
            ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
              (deriv γ t • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, t) :=
          hasFDerivAt_fst.prodMk (hγd.comp_hasFDerivAt (s, t) hasFDerivAt_snd)
        have hF := (F.differentiableAt_toFun (s, γ t)).hasFDerivAt.comp (s, t) hq
        have hcor : HasFDerivAt (fun p : ℝ × ℝ => c * (γ p.2 - p.2))
            (c • (deriv γ t • ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ))
            (s, t) :=
          ((hγd.comp_hasFDerivAt (s, t) hasFDerivAt_snd).fun_sub hasFDerivAt_snd).const_mul c
        have hd : HasFDerivAt g _ (s, t) := hF.fst.prodMk (hF.snd.fun_sub hcor)
        rw [hd.fderiv]
        refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
        obtain ⟨hv1, hv2⟩ := Prod.ext_iff.1 hv
        simp only [ContinuousLinearMap.prod_apply, FunLike.coe_sub, Pi.sub_apply,
          ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd', FunLike.coe_smul, Pi.smul_apply,
          smul_eq_mul, fderiv_apply_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
          Prod.smul_snd, Prod.fst_zero, Prod.snd_zero] at hv1 hv2
        have hT : ∀ p : ℝ × ℝ, fderiv ℝ F.toFun (p.1 + (-⌊s⌋ : ℤ), p.2) = fderiv ℝ F.toFun p := by
          intro p
          have := fderiv_comp_add_right (𝕜 := ℝ) (f := F.toFun) (x := p) (((-⌊s⌋ : ℤ) : ℝ), 0)
          rw [show (fun x : ℝ × ℝ => F.toFun (x + (((-⌊s⌋ : ℤ) : ℝ), 0))) = F.toFun from
            funext fun x => by simpa [Prod.add_def] using F.periodic_int (-⌊s⌋) x.1 x.2] at this
          simpa [Prod.add_def] using this.symm
        have hfr : ∀ w, fderiv ℝ F.toFun (Int.fract s, γ t) w = fderiv ℝ F.toFun (s, γ t) w := by
          intro w
          rw [← hT (s, γ t)]
          simp [Int.fract, sub_eq_add_neg]
        obtain ⟨hu, -, hsl⟩ := hslope (γ t) ⟨by linarith, hb⟩ s
        simp only [partialTime, partialParam, hfr] at hu hsl
        simp only [partialTime, partialParam] at hv1 hv2
        set u := (fderiv ℝ F.toFun (s, γ t) (1, 0)).1
        set w := (fderiv ℝ F.toFun (s, γ t) (0, 1)).1
        set ts := (fderiv ℝ F.toFun (s, γ t) (1, 0)).2
        set tt := (fderiv ℝ F.toFun (s, γ t) (0, 1)).2
        set e := deriv γ t * v.2 with he
        have hu0 : 0 < ‖u‖ := norm_pos_iff.2 hu
        have hav : |v.1| = |e| * ‖w‖ / ‖u‖ := by
          have := congrArg norm (eq_neg_of_add_eq_zero_left hv1)
          rw [norm_neg, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at this
          rw [eq_div_iff hu0.ne', this]
        by_cases he0 : e = 0
        · have h1 : v.1 = 0 := by
            rw [he0, abs_zero, zero_mul, zero_div] at hav
            exact abs_eq_zero.1 hav
          refine Prod.ext h1 ((mul_eq_zero.1 ?_).resolve_left hc0.ne')
          rw [h1, he0] at hv2
          linarith
        exfalso
        have h5 : 0 < e * e := mul_self_pos.2 he0
        have h6 : -(e * e * (|ts| * ‖w‖ / ‖u‖)) ≤ v.1 * ts * e := by
          have h7 : |v.1 * ts * e| = e * e * (|ts| * ‖w‖ / ‖u‖) := by
            rw [abs_mul, abs_mul, hav, ← abs_mul_abs_self e]; ring
          linarith [neg_abs_le (v.1 * ts * e)]
        have h8 : 0 ≤ e * v.2 := by rw [he]; nlinarith [mul_self_nonneg v.2]
        have h9 : v.1 * ts + e * tt = c * (e - v.2) := by linarith
        have h10 := mul_lt_mul_of_pos_left hsl h5
        have h11 := mul_nonneg hc0.le h8
        have h12 : v.1 * ts * e + e * e * tt = c * (e * e) - c * (e * v.2) := by
          linear_combination e * h9
        linarith
    transverse_zero := fun s => by
      rw [Filter.EventuallyEq.deriv_eq ((eventually_lt_nhds (show (0 : ℝ) < 1 - η by linarith)).mono
        fun t ht => congrArg Prod.snd (hlow ht.le s))]
      exact F.transverse_zero s
    transverse_one := fun s => by
      rw [Filter.EventuallyEq.deriv_eq
        ((eventually_gt_nhds (show 1 - η / 2 < (1 : ℝ) by linarith)).mono
          fun t ht => congrArg Prod.snd (hhigh ht.le s))]
      have := ((((hasDerivAt_id (1 : ℝ)).sub_const 1).const_mul c).const_add 1).deriv
      simp only [id_eq] at this
      rw [this]
      simpa using hc0 }
  exact ⟨G, η / 2, by linarith, fun s t ht => hhigh ht s⟩

/-- Two concordances in succession: they are flattened where they meet and glued. -/
theorem nonempty_trans (F₁ : Concordance K K') (F₂ : Concordance K' K'') :
    Nonempty (Concordance K K'') := by
  obtain ⟨ε₁, hε₁, h₁⟩ := F₁.exists_collar
  obtain ⟨ε₂, hε₂, h₂⟩ := F₂.symm.exists_collar
  set c := min ε₁ ε₂ / 2 with hc
  obtain ⟨G₁, η₁, hη₁, e₁⟩ := h₁ c ⟨by positivity, by
    linarith [min_le_left ε₁ ε₂, lt_min hε₁ hε₂]⟩
  obtain ⟨G', η₂, hη₂, e'⟩ := h₂ c ⟨by positivity, by
    linarith [min_le_right ε₁ ε₂, lt_min hε₁ hε₂]⟩
  set G₂ := G'.symm with hG₂
  have e₂ : ∀ s u, u ≤ η₂ → G₂.toFun (s, u) = ((toSphereThree (K'.curve s)).1, c * u) := by
    intro s u hu
    show ((G'.toFun (s, 1 - u)).1, 1 - (G'.toFun (s, 1 - u)).2) = _
    rw [e' s (1 - u) (by linarith)]
    exact Prod.ext rfl (by show 1 - (1 + c * (1 - u - 1)) = c * u; ring)
  set η := min η₁ η₂
  have hη : 0 < η := lt_min hη₁ hη₂
  let P₁ : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × ℝ := fun p =>
    ((G₁.toFun (p.1, 2 * p.2)).1, (G₁.toFun (p.1, 2 * p.2)).2 / 2)
  let P₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × ℝ := fun p =>
    ((G₂.toFun (p.1, 2 * p.2 - 1)).1, (1 + (G₂.toFun (p.1, 2 * p.2 - 1)).2) / 2)
  let H : ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × ℝ := fun p =>
    if p.2 < 1 / 2 then P₁ p else P₂ p
  have hagree : ∀ s t, |2 * t - 1| ≤ η → P₁ (s, t) = P₂ (s, t) := fun s t ht => by
    obtain ⟨h3, h4⟩ := abs_le.1 ht
    simp only [P₁, P₂, e₁ s (2 * t) (by linarith [min_le_left η₁ η₂]),
      e₂ s (2 * t - 1) (by linarith [min_le_right η₁ η₂])]
  have hH₁ : ∀ {t}, t < 1 / 2 + η / 2 → ∀ s, H (s, t) = P₁ (s, t) := fun {t} ht s => by
    simp only [H]
    split_ifs with h
    · rfl
    · exact (hagree s t (abs_le.2 ⟨by linarith, by linarith⟩)).symm
  have hH₂ : ∀ {t}, 1 / 2 - η / 2 < t → ∀ s, H (s, t) = P₂ (s, t) := fun {t} ht s => by
    simp only [H]
    split_ifs with h
    · exact hagree s t (abs_le.2 ⟨by linarith, by linarith⟩)
    · rfl
  have hnear₁ : ∀ {s t : ℝ}, t < 1 / 2 + η / 2 → H =ᶠ[𝓝 (s, t)] P₁ := fun {s t} ht =>
    ((continuous_snd.tendsto (s, t)).eventually (eventually_lt_nhds ht)).mono
      fun p hp => hH₁ hp p.1
  have hnear₂ : ∀ {s t : ℝ}, 1 / 2 - η / 2 < t → H =ᶠ[𝓝 (s, t)] P₂ := fun {s t} ht =>
    ((continuous_snd.tendsto (s, t)).eventually (eventually_gt_nhds ht)).mono
      fun p hp => hH₂ hp p.1
  have hP₁ : ContDiff ℝ ∞ P₁ := by
    have h := G₁.smooth.comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd) :
      ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, 2 * p.2))
    exact h.fst.prodMk (h.snd.div_const 2)
  have hP₂ : ContDiff ℝ ∞ P₂ := by
    have h := G₂.smooth.comp (contDiff_fst.prodMk
      ((contDiff_const.mul contDiff_snd).sub contDiff_const) :
      ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, 2 * p.2 - 1))
    exact h.fst.prodMk ((contDiff_const.add h.snd).div_const 2)
  have hside : ∀ s, ∀ t ∈ Icc (0 : ℝ) 1, ((H (s, t)).2 < 1 / 2 ↔ t < 1 / 2) := by
    intro s t ht
    constructor
    · intro h
      by_contra hn
      rw [hH₂ (by linarith) s] at h
      have := (G₂.mem_cylinder s (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩).2.1
      simp only [P₂] at h
      linarith
    · intro h
      rw [hH₁ (by linarith) s]
      show (G₁.toFun (s, 2 * t)).2 / 2 < 1 / 2
      rcases ht.1.eq_or_lt with h0 | h0
      · rw [← h0, mul_zero, G₁.map_zero_curve]; norm_num
      · have := (G₁.mem_interior s (2 * t) ⟨by linarith, by linarith⟩).2
        linarith
  refine ⟨{
    toFun := H
    smooth := contDiff_iff_contDiffAt.2 fun p => ?_
    periodic := fun s t => by simp [H, P₁, P₂, G₁.periodic, G₂.periodic]
    mem_cylinder := fun s t ht => ?_
    mem_interior := fun s t ht => ?_
    map_zero := fun i s => ?_
    map_one := fun i s => ?_
    eq_imp := fun s s' t ht t' ht' h => ?_
    immersion := fun s t ht => ?_
    transverse_zero := fun s => ?_
    transverse_one := fun s => ?_ }⟩
  · rcases lt_or_ge p.2 (1 / 2 + η / 2) with h | h
    · exact hP₁.contDiffAt.congr_of_eventuallyEq (hnear₁ h)
    · exact hP₂.contDiffAt.congr_of_eventuallyEq (hnear₂ (by linarith : 1 / 2 - η / 2 < p.2))
  · rcases lt_or_ge t (1 / 2) with h | h
    · rw [hH₁ (by linarith) s]
      obtain ⟨hn, h0, h1⟩ := G₁.mem_cylinder s (2 * t) ⟨by linarith [ht.1], by linarith⟩
      exact ⟨hn, by show 0 ≤ _ / 2; linarith, by show _ / 2 ≤ 1; linarith⟩
    · rw [hH₂ (by linarith) s]
      obtain ⟨hn, h0, h1⟩ := G₂.mem_cylinder s (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
      exact ⟨hn, by show 0 ≤ (1 + _) / 2; linarith, by show (1 + _) / 2 ≤ 1; linarith⟩
  · rcases lt_or_ge t (1 / 2) with h | h
    · rw [hH₁ (by linarith) s]
      obtain ⟨h0, h1⟩ := G₁.mem_interior s (2 * t) ⟨by linarith [ht.1], by linarith⟩
      exact ⟨by show 0 < _ / 2; linarith, by show _ / 2 < 1; linarith⟩
    · rw [hH₂ (by linarith) s]
      refine ⟨?_, ?_⟩
      · show 0 < (1 + _) / 2
        linarith [(G₂.mem_cylinder s (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩).2.1]
      · show (1 + _) / 2 < 1
        rcases h.eq_or_lt with h0 | h0
        · rw [show 2 * t - 1 = 0 by linarith, G₂.map_zero_curve]; norm_num
        · linarith [(G₂.mem_interior s (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩).2]
  · rw [hH₁ (by linarith) s]
    simp [P₁, G₁.map_zero i s]
  · rw [hH₂ (by linarith) s]
    simp only [P₂, show (2 : ℝ) * 1 - 1 = 1 by norm_num, G₂.map_one i s, Prod.mk.injEq, true_and]
    norm_num
  · have h2 : (H (s, t)).2 = (H (s', t')).2 := congrArg Prod.snd h
    rcases lt_or_ge t (1 / 2) with hlt | hge
    · have hlt' : t' < 1 / 2 := (hside s' t' ht').1 (h2 ▸ (hside s t ht).2 hlt)
      rw [hH₁ (by linarith) s, hH₁ (by linarith) s'] at h
      simp only [P₁, Prod.mk.injEq] at h
      obtain ⟨e, hk⟩ := G₁.eq_imp s s' (2 * t) ⟨by linarith [ht.1], by linarith⟩
        (2 * t') ⟨by linarith [ht'.1], by linarith⟩ (Prod.ext h.1 (by linarith [h.2]))
      exact ⟨by linarith, hk⟩
    · have hge' : 1 / 2 ≤ t' := not_lt.1 fun hn =>
        absurd ((hside s t ht).1 (h2 ▸ (hside s' t' ht').2 hn)) (not_lt.2 hge)
      rw [hH₂ (by linarith) s, hH₂ (by linarith) s'] at h
      simp only [P₂, Prod.mk.injEq] at h
      obtain ⟨e, hk⟩ := G₂.eq_imp s s' (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
        (2 * t' - 1) ⟨by linarith, by linarith [ht'.2]⟩ (Prod.ext h.1 (by linarith [h.2]))
      exact ⟨by linarith, hk⟩
  · rcases lt_or_ge t (1 / 2) with h | h
    · rw [(hnear₁ (by linarith)).fderiv_eq]
      have hR : HasFDerivAt (fun p : ℝ × ℝ => (p.1, 2 * p.2))
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, t) :=
        hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul 2)
      have hd := (G₁.differentiableAt_toFun (s, 2 * t)).hasFDerivAt.comp (s, t) hR
      have hd' : HasFDerivAt P₁ _ (s, t) :=
        hd.fst.prodMk (hd.snd.mul_const (2 : ℝ)⁻¹)
      rw [hd'.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      obtain ⟨a, b⟩ := Prod.ext_iff.1 hv
      have hz : fderiv ℝ G₁.toFun (s, 2 * t) (v.1, 2 * v.2) = 0 :=
        Prod.ext (by simpa using a) (by simpa using b)
      have h0 := G₁.immersion s (2 * t) ⟨by linarith [ht.1], by linarith⟩
        (hz.trans (_root_.map_zero _).symm)
      simpa [Prod.ext_iff] using h0
    · rw [(hnear₂ (by linarith)).fderiv_eq]
      have hR : HasFDerivAt (fun p : ℝ × ℝ => (p.1, 2 * p.2 - 1))
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
            ((2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, t) :=
        hasFDerivAt_fst.prodMk ((hasFDerivAt_snd.const_mul 2).sub_const 1)
      have hd := (G₂.differentiableAt_toFun (s, 2 * t - 1)).hasFDerivAt.comp (s, t) hR
      have hd' : HasFDerivAt P₂ _ (s, t) :=
        hd.fst.prodMk ((hd.snd.const_add (1 : ℝ)).mul_const (2 : ℝ)⁻¹)
      rw [hd'.fderiv]
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      obtain ⟨a, b⟩ := Prod.ext_iff.1 hv
      have hz : fderiv ℝ G₂.toFun (s, 2 * t - 1) (v.1, 2 * v.2) = 0 :=
        Prod.ext (by simpa using a) (by simpa using b)
      have h0 := G₂.immersion s (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩
        (hz.trans (_root_.map_zero _).symm)
      simpa [Prod.ext_iff] using h0
  · rw [Filter.EventuallyEq.deriv_eq ((eventually_lt_nhds (show (0 : ℝ) < 1 / 2 + η / 2 by
      linarith)).mono fun t ht => congrArg Prod.snd (hH₁ ht s))]
    have hd : HasDerivAt (fun t => (G₁.toFun (s, t)).2)
        (deriv (fun t => (G₁.toFun (s, t)).2) 0) (2 * id (0 : ℝ)) := by
      simpa using ((G₁.smooth.comp (contDiff_const.prodMk contDiff_id)).snd.differentiable
        (by simp) (0 : ℝ)).hasDerivAt
    have := (hd.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_mul 2)).div_const 2
    have e : deriv (fun t => (P₁ (s, t)).2) 0 = _ := this.deriv
    rw [e]
    linarith [G₁.transverse_zero s]
  · rw [Filter.EventuallyEq.deriv_eq ((eventually_gt_nhds (show 1 / 2 - η / 2 < (1 : ℝ) by
      linarith)).mono fun t ht => congrArg Prod.snd (hH₂ ht s))]
    have hd : HasDerivAt (fun t => (G₂.toFun (s, t)).2)
        (deriv (fun t => (G₂.toFun (s, t)).2) 1) (2 * id (1 : ℝ) - 1) := by
      rw [show 2 * id (1 : ℝ) - 1 = 1 by norm_num]
      exact ((G₂.smooth.comp (contDiff_const.prodMk contDiff_id)).snd.differentiable
        (by simp) (1 : ℝ)).hasDerivAt
    have := ((hd.comp (1 : ℝ) (h := fun x => 2 * id x - 1) (((hasDerivAt_id (1 : ℝ)).const_mul 2).sub_const 1)).const_add
      (1 : ℝ)).div_const 2
    have e : deriv (fun t => (P₂ (s, t)).2) 1 = _ := this.deriv
    rw [e]
    linarith [G₂.transverse_one s]

end Concordance

namespace Knot

lemma IsConcordant.trans {K K' K'' : Knot} (h : K.IsConcordant K') (h' : K'.IsConcordant K'') :
    K.IsConcordant K'' :=
  h.elim fun F => h'.elim fun F' => F.nonempty_trans F'

lemma equivalence_isConcordant : Equivalence IsConcordant :=
  ⟨isConcordant_refl, IsConcordant.symm, IsConcordant.trans⟩

end Knot

end Canon

end
