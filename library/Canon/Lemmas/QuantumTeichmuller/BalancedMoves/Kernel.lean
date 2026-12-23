import Canon.Lemmas.RefinedNotions.AngledVolume.VolumeBound
import Canon.Lemmas.QuantumTeichmuller.BalancedMoves.Transfer

/-!
# Two functions with the partition values of one triangulation

Let the partition values of one triangulation be the Laplace transforms of a function `J₀`, one of
which is unbounded at the ends of its interval, and also those of a function `J`.  Then `J₀` gives
the partition values of every triangulation whose partition values are Laplace transforms of `J`.

## Main results

* `QuantumTeichmuller.IsLaplaceKernel.eqOn_laplaceAt`
* `QuantumTeichmuller.OrderedTriangulation.IsServed.exists_hasLaplaceValues`
-/

noncomputable section

open Complex Function MeasureTheory RefinedNotions.AngledVolume Set Topology
open QuantisationTheory.FiveTwo
open scoped Real

namespace QuantumTeichmuller

variable {J₀ J : ℝ → ℝ → ℂ}

/-- Two Laplace transforms that agree on a segment, up to a phase, agree where both converge, and
the first one converges only where the second one does. -/
theorem IsLaplaceKernel.eqOn_laplaceAt (hJ₀ : IsLaplaceKernel J₀) {Q c d u v z₁ z₂ : ℝ}
    {r : ℝ → ℝ} (hQ : 0 < Q) (hJ : Continuous (J (Q ^ 2)⁻¹)) (hr : ∀ z, AnalyticAt ℝ r z)
    (hu : Integrable fun x : ℝ => J (Q ^ 2)⁻¹ x * Real.exp (-(x * (d + c * u)) / √(Q ^ 2)⁻¹))
    (hv : Integrable fun x : ℝ => J (Q ^ 2)⁻¹ x * Real.exp (-(x * (d + c * v)) / √(Q ^ 2)⁻¹))
    (hz : z₁ < z₂) (hsub : Icc z₁ z₂ ⊆ Icc u v ∩ Ioo (-π) π)
    (h : EqOn (fun z => laplaceAt J Q (d + c * z))
      (fun z => exp ((Q ^ 2 * r z : ℝ) * I) * laplaceAt J₀ Q z) (Icc z₁ z₂)) :
    EqOn (fun z => laplaceAt J Q (d + c * z))
      (fun z => exp ((Q ^ 2 * r z : ℝ) * I) * laplaceAt J₀ Q z) (Icc u v ∩ Ioo (-π) π) ∧
    (Q = 2 → Icc u v ⊆ Ioo (-π) π) := by
  have h1 := hsub (left_mem_Icc.2 hz.le)
  have h2 := hsub (right_mem_Icc.2 hz.le)
  have e : (fun z => laplaceAt J Q (d + c * z)) =
      fun z : ℝ => laplace (J (Q ^ 2)⁻¹) √(Q ^ 2)⁻¹ (d + c * z) := by simp [laplaceAt]
  have hF := analyticOnNhd_laplace hJ hu hv
  have hFc := continuousOn_laplace hJ hu hv
  rw [← e] at hF hFc
  have hG : AnalyticOnNhd ℝ (fun z => exp ((Q ^ 2 * r z : ℝ) * I) * laplaceAt J₀ Q z)
      (Ioo (-π) π) := fun z hz => by
    have hr' : AnalyticAt ℝ (fun z => Q ^ 2 * r z) z := analyticAt_const.mul (hr z)
    exact ((analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp
      (((ofRealCLM.analyticAt _).comp hr').mul analyticAt_const)).mul (hJ₀.analyticOnNhd hQ z hz)
  have hcl : Icc u v ∩ Icc (-π) π ⊆ closure (Ioo u v ∩ Ioo (-π) π) := by
    rw [Ioo_inter_Ioo, closure_Ioo ((sup_le h1.1.1 h1.2.1.le).trans_lt
      (hz.trans_le (le_inf h2.1.2 h2.2.2.le))).ne, Icc_inter_Icc]
  have hE : EqOn (fun z => laplaceAt J Q (d + c * z))
      (fun z => exp ((Q ^ 2 * r z : ℝ) * I) * laplaceAt J₀ Q z) (Icc u v ∩ Ioo (-π) π) := by
    refine EqOn.of_subset_closure (s := Ioo u v ∩ Ioo (-π) π) ?_ (hFc.mono inter_subset_left)
      (hG.continuousOn.mono inter_subset_right) (inter_subset_inter_left _ Ioo_subset_Icc_self)
      ((inter_subset_inter_right _ Ioo_subset_Icc_self).trans hcl)
    obtain ⟨m, hm⟩ := nonempty_Ioo.2 hz
    refine (hF.mono inter_subset_left).eqOn_of_preconnected_of_eventuallyEq (z₀ := m)
      (hG.mono inter_subset_right) ?_ ⟨⟨h1.1.1.trans_lt hm.1, hm.2.trans_le h2.1.2⟩,
        (hsub (Ioo_subset_Icc_self hm)).2⟩ (h.eventuallyEq_of_mem (Icc_mem_nhds hm.1 hm.2))
    rw [Ioo_inter_Ioo]
    exact isPreconnected_Ioo
  refine ⟨hE, ?_⟩
  rintro rfl
  by_contra hn
  obtain ⟨e, he, he'⟩ : ∃ e ∈ Icc u v, |e| = π := by
    obtain ⟨y, hy, hy'⟩ := not_subset.1 hn
    exact isPreconnected_Icc.intermediate_value h1.1 hy continuous_abs.continuousOn
      ⟨(abs_lt.2 h1.2).le, not_lt.1 fun h => hy' (abs_lt.1 h)⟩
  have : (𝓝[Ioo u v ∩ Ioo (-π) π] e).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (hcl ⟨he, abs_le.1 he'.le⟩)
  refine not_tendsto_nhds_of_tendsto_atTop ((hJ₀.tendsto e he').mono_left
    (nhdsWithin_mono _ inter_subset_right)) _ (((hFc e he).mono_left (nhdsWithin_mono _
      (inter_subset_left.trans Ioo_subset_Icc_self))).norm.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  have := hE ⟨Ioo_subset_Icc_self ht.1, ht.2⟩
  simp only at this
  rw [this, norm_mul, norm_exp_ofReal_mul_I, one_mul]

namespace OrderedTriangulation

variable {X₀ X : OrderedTriangulation} {l₀ m : (X₀.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ}
  {P₀ : (X₀.Tet × Fin 3 → ℝ) → ℝ} {q : MvPolynomial (X₀.Tet × Fin 3) ℝ}
  {l : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ} {p : MvPolynomial (X.Tet × Fin 3) ℝ}

/-- The phases of the two forms of the partition values. -/
theorem exp_I_mul_div_eq (Q E : ℝ) :
    exp (I * E / ((Q ^ 2)⁻¹ : ℝ)) = exp ((Q ^ 2 * E : ℝ) * I) := by
  rw [ofReal_inv, div_inv_eq_mul, ofReal_mul]
  ring_nf

/-- **The function is determined by one triangulation**, up to an affine change of the argument of
its Laplace transforms and up to phases. -/
theorem IsServed.exists_laplaceAt_eq (h₀ : X₀.IsServed J₀ l₀ P₀) (hJ₀ : IsLaplaceKernel J₀)
    (hX₀ : X₀.IsRigid)
    {β β' : X₀.Shape} (hβ : β.IsFullyBalanced) (hβ' : β'.IsFullyBalanced)
    (hz : l₀ β.angle < l₀ β'.angle) (hJ : ∀ ħ > 0, Continuous (J ħ)) (hq : q.totalDegree ≤ 2)
    (h : HasLaplaceValues X₀ J m q) :
    ∃ (c d : ℝ) (r : ℝ → ℝ), c ≠ 0 ∧ HasPolynomialDegree 2 (fun x : Unit → ℝ => r (x ())) ∧
      ∀ z, (∀ b : ℝ, 0 < b → Integrable fun x : ℝ =>
        J ((b + b⁻¹) ^ 2)⁻¹ x * Real.exp (-(x * (d + c * z)) / √((b + b⁻¹) ^ 2)⁻¹)) →
      |z| < π ∧ ∀ b : ℝ, 0 < b → laplaceAt J (b + b⁻¹) (d + c * z) =
        exp (((b + b⁻¹) ^ 2 * r z : ℝ) * I) * laplaceAt J₀ (b + b⁻¹) z := by
  obtain ⟨w, hw, hw'⟩ := exists_direction_eq hβ hβ'
  set z₁ := l₀ β.angle with hz₁
  set z₂ := l₀ β'.angle with hz₂
  have hz0 : z₂ - z₁ ≠ 0 := (sub_pos.2 hz).ne'
  let g : ℝ → X₀.Tet → Fin 3 → ℝ := fun z => β.angle + ((z - z₁) / (z₂ - z₁)) • direction X₀ w
  let c : ℝ := m (direction X₀ w) / (z₂ - z₁)
  let d : ℝ := m β.angle - c * z₁
  let r : ℝ → ℝ := fun z => P₀ (uncurry (g z)) - MvPolynomial.eval (uncurry (g z)) q
  have hl : ∀ z, l₀ (g z) = z := fun z => by
    simp only [g, map_add, map_smul, hw', map_sub, ← hz₁, ← hz₂, smul_eq_mul]
    field_simp
    ring
  have hm : ∀ z, m (g z) = d + c * z := fun z => by
    simp only [g, map_add, map_smul, smul_eq_mul, c, d]
    ring
  have hr : HasPolynomialDegree 2 fun x : Unit → ℝ => r (x ()) := by
    refine (h₀.degree.sub ⟨q, hq, fun _ => rfl⟩).comp (g := fun x => uncurry (g (x ()))) fun i => ?_
    have e : (fun x : Unit → ℝ => uncurry (g (x ())) i) = fun x =>
        β.angle i.1 i.2 - z₁ / (z₂ - z₁) * direction X₀ w i.1 i.2 +
          direction X₀ w i.1 i.2 / (z₂ - z₁) * x () := funext fun x => by
      simp only [g, uncurry_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    exact (hasPolynomialDegree_const 1 _).add ((hasPolynomialDegree_apply ()).const_mul _)
  have hra : ∀ z, AnalyticAt ℝ r z := fun z => by
    obtain ⟨p, -, hp⟩ := hr
    refine (AnalyticAt.aeval_mvPolynomial (f := fun z _ => z) (fun _ => analyticAt_id) p).congr
      (.of_forall fun z => hp fun _ => z)
  have hg : ∀ z ∈ Icc z₁ z₂, ∃ γ : X₀.Shape, γ.angle = g z ∧ γ.IsFullyBalanced := fun z hz' => by
    have ht0 : 0 ≤ (z - z₁) / (z₂ - z₁) := div_nonneg (sub_nonneg.2 hz'.1) (sub_pos.2 hz).le
    have ht1 : (z - z₁) / (z₂ - z₁) ≤ 1 := (div_le_one (sub_pos.2 hz)).2 (by linarith [hz'.2])
    have ht := convex_lineStrip β (direction X₀ w) (x := 0) (y := 1)
      (fun t j => by simpa using β.angle_pos t j)
      (fun t j => by simpa [hw'] using β'.angle_pos t j) (sub_nonneg.2 ht1) ht0 (by ring)
    rw [smul_zero, zero_add, real_smul, mul_one] at ht
    exact ⟨lineShape β w _ ht, rfl, isFullyBalanced_lineShape hβ hw ht⟩
  have hrel : ∀ b : ℝ, 0 < b → ∀ z ∈ Icc z₁ z₂, Integrable (fun x : ℝ =>
      J ((b + b⁻¹) ^ 2)⁻¹ x * Real.exp (-(x * (d + c * z)) / √((b + b⁻¹) ^ 2)⁻¹)) ∧
        laplaceAt J (b + b⁻¹) (d + c * z) =
          exp (((b + b⁻¹) ^ 2 * r z : ℝ) * I) * laplaceAt J₀ (b + b⁻¹) z := fun b hb z hz' => by
    obtain ⟨γ, hγ, hγb⟩ := hg z hz'
    have h2 := h b _ hb rfl γ hγb
    have h3 := h₀.hasPartitionValue hX₀ hγb (b := b) (Q := b + b⁻¹) (by positivity)
      (by push_cast; rfl)
    rw [hγ, hm] at h2
    rw [hγ, hl] at h3
    have h4 := tendsto_nhds_unique h2.2.2.2.2.1 h3.2.2.2.1
    rw [exp_I_mul_div_eq] at h4
    refine ⟨h2.1, mul_left_cancel₀ (exp_ne_zero _) (h4.trans ?_)⟩
    rw [← mul_assoc, ← exp_add, ← add_mul, ← ofReal_add, ← mul_add]
    congr 5
    simp only [r, uncurry_def]
    ring
  have key : ∀ z, (∀ b : ℝ, 0 < b → Integrable fun x : ℝ =>
      J ((b + b⁻¹) ^ 2)⁻¹ x * Real.exp (-(x * (d + c * z)) / √((b + b⁻¹) ^ 2)⁻¹)) →
      |z| < π ∧ ∀ b : ℝ, 0 < b → laplaceAt J (b + b⁻¹) (d + c * z) =
        exp (((b + b⁻¹) ^ 2 * r z : ℝ) * I) * laplaceAt J₀ (b + b⁻¹) z := fun z hz' => by
    have A := fun (b : ℝ) (hb : 0 < b) => hJ₀.eqOn_laplaceAt (u := min z₁ z) (v := max z₂ z)
      (by positivity : 0 < b + b⁻¹) (hJ _ (by positivity)) hra
      (by rcases min_choice z₁ z with h | h <;> rw [h]
          exacts [(hrel b hb z₁ (left_mem_Icc.2 hz.le)).1, hz' b hb])
      (by rcases max_choice z₂ z with h | h <;> rw [h]
          exacts [(hrel b hb z₂ (right_mem_Icc.2 hz.le)).1, hz' b hb]) hz
      (fun y hy => ⟨⟨(min_le_left _ _).trans hy.1, hy.2.trans (le_max_left _ _)⟩, by
        obtain ⟨γ, hγ, hγb⟩ := hg y hy
        have := (h₀.value _ hγb.isReachableBalanced).1
        rwa [hγ, hl, abs_lt] at this⟩)
      fun y hy => (hrel b hb y hy).2
    have hzm : z ∈ Icc (min z₁ z) (max z₂ z) := ⟨min_le_right _ _, le_max_right _ _⟩
    have hzπ := (A 1 one_pos).2 (by norm_num) hzm
    exact ⟨abs_lt.2 hzπ, fun b hb => (A b hb).1 ⟨hzm, hzπ⟩⟩
  refine ⟨c, d, r, fun hc => ?_, hr, key⟩
  have := (key π fun b hb => by
    have := (hrel b hb z₁ (left_mem_Icc.2 hz.le)).1
    rwa [hc, zero_mul] at this ⊢).1
  rw [abs_of_pos Real.pi_pos] at this
  exact lt_irrefl _ this

/-- **The function of one triangulation serves wherever another one does** that has the same
partition values there. -/
theorem IsServed.exists_hasLaplaceValues (h₀ : X₀.IsServed J₀ l₀ P₀) (hJ₀ : IsLaplaceKernel J₀)
    (hX₀ : X₀.IsRigid)
    {β β' : X₀.Shape} (hβ : β.IsFullyBalanced) (hβ' : β'.IsFullyBalanced)
    (hz : l₀ β.angle < l₀ β'.angle) (hJ : ∀ ħ > 0, Continuous (J ħ)) (hq : q.totalDegree ≤ 2)
    (h : HasLaplaceValues X₀ J m q) [Nonempty X.Tet] (hp : p.totalDegree ≤ 2)
    (h' : HasLaplaceValues X J l p) :
    ∃ l' p', p'.totalDegree ≤ 2 ∧ HasLaplaceValues X J₀ l' p' ∧
      ∀ α α' : X.Shape, l α.angle ≠ l α'.angle → l' α.angle ≠ l' α'.angle := by
  obtain ⟨c, d, r, hc, hr, key⟩ := h₀.exists_laplaceAt_eq hJ₀ hX₀ hβ hβ' hz hJ hq h
  obtain ⟨t₁⟩ := ‹Nonempty X.Tet›
  let l' : (X.Tet → Fin 3 → ℝ) →ₗ[ℝ] ℝ := c⁻¹ • (l - (d / π) •
    ∑ j : Fin 3, (LinearMap.proj j : (Fin 3 → ℝ) →ₗ[ℝ] ℝ) ∘ₗ LinearMap.proj t₁)
  have hl' : ∀ α : X.Shape, d + c * l' α.angle = l α.angle := fun α => by
    have := α.sum_angle t₁
    simp only [l', LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.coe_sum, Finset.sum_apply,
      LinearMap.comp_apply, LinearMap.proj_apply, this, smul_eq_mul]
    field_simp
    ring
  obtain ⟨p', hp', he⟩ := HasPolynomialDegree.add ⟨p, hp, fun _ => rfl⟩
    (hr.comp (g := fun x _ => l' (curry x)) fun _ => hasPolynomialDegree_angles l')
  refine ⟨l', p', hp', fun b ħ hb hħ α hα => ?_, fun α α' hne he => hne (by rw [← hl', ← hl', he])⟩
  subst hħ
  obtain ⟨h3, h4⟩ := key (l' α.angle) fun b hb => by
    rw [hl']
    exact (h' b _ hb rfl α hα).1
  refine ⟨hJ₀.integrable _ _ (by positivity) h3, ?_⟩
  convert (h' b _ hb rfl α hα).2 using 1
  have h5 := h4 b hb
  rw [hl', laplaceAt, laplaceAt] at h5
  rw [exp_I_mul_div_eq, exp_I_mul_div_eq, h5, ← mul_assoc, ← exp_add, ← add_mul, ← ofReal_add,
    ← mul_add]
  congr 5
  exact he fun s => α.angle s.1 s.2

end OrderedTriangulation

end QuantumTeichmuller

end
