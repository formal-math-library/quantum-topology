/-
Two parametrisations of one embedded circle run in the same direction everywhere or nowhere.
-/
import Canon.Lemmas.FloerAnalysis.BP.GraphVelocity
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Model.Essential

/-!
# The direction of a circle

Two embedded circles on a surface with the same image are changes of parameter of each other.  The
change of parameter is monotone, so the velocities of the two agree up to a positive factor at all
points, or at none.

## Main results

* `StatementNotions.CircleDirection.exists_velocity_eq`: the sign and the positive factors.
-/

noncomputable section

namespace StatementNotions.CircleDirection

open Set Filter Topology Function HeegaardFloer HeegaardFloer.CurveFamily
open scoped Manifold ContDiff ComplexConjugate

/-- A function that is not smaller to the right of a point has no negative derivative there. -/
theorem nonneg_of_hasDerivAt {f : ℝ → ℝ} {a x : ℝ} (hf : HasDerivAt f a x)
    (h : ∀ᶠ y in 𝓝[>] x, f x ≤ f y) : 0 ≤ a := by
  have h1 : Tendsto (slope f x) (𝓝[>] x) (𝓝 a) :=
    (hasDerivAt_iff_tendsto_slope.1 hf).mono_left (nhdsWithin_mono _ fun y hy => ne_of_gt hy)
  refine ge_of_tendsto h1 ?_
  filter_upwards [h, self_mem_nhdsWithin] with y hy hxy
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.2 hy) (sub_nonneg.2 (le_of_lt hxy))

/-- A function with positive derivative at a point is greater to the right of it. -/
theorem eventually_lt_of_hasDerivAt {f : ℝ → ℝ} {a x : ℝ} (hf : HasDerivAt f a x) (ha : 0 < a) :
    ∀ᶠ y in 𝓝[>] x, f x < f y := by
  have h1 : Tendsto (slope f x) (𝓝[>] x) (𝓝 a) :=
    (hasDerivAt_iff_tendsto_slope.1 hf).mono_left (nhdsWithin_mono _ fun y hy => ne_of_gt hy)
  filter_upwards [h1.eventually (lt_mem_nhds ha), self_mem_nhdsWithin] with y hy hxy
  rw [slope_def_field, div_pos_iff_of_pos_right (sub_pos.2 hxy)] at hy
  exact sub_pos.1 hy

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {c c' : Circle → S}

/-- A change of parameter that moves to the right, for `e = 1`, or to the left, for `e = -1`,
multiplies the velocity by a number of the sign `e`. -/
theorem pos_mul_of_eventually (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hc' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c' (Circle.exp θ)) {f : ℝ → ℝ}
    (hf : Continuous f) (hfc : ∀ θ, c (Circle.exp (f θ)) = c' (Circle.exp θ)) {θ₀ a e : ℝ}
    (he : e * e = 1) (hv : velocity c (Circle.exp (f θ₀)) ≠ 0)
    (ha : velocity c' (Circle.exp θ₀) = (a : ℂ) * velocity c (Circle.exp (f θ₀))) (ha0 : a ≠ 0)
    (h : ∀ᶠ θ in 𝓝[>] θ₀, 0 < e * (f θ - f θ₀)) : 0 < e * a := by
  set v := velocity c (Circle.exp (f θ₀)) with hvdef
  set χ := chartAt ℂ (c (Circle.exp (f θ₀)))
  set L : ℂ →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (conj v)) with hL
  have hLv : L v = Complex.normSq v := by
    simp [hL, Complex.normSq_apply]
  have hpos : 0 < Complex.normSq v := Complex.normSq_pos.2 hv
  have h1 : HasDerivAt (fun φ => χ (c (Circle.exp φ))) v (f θ₀) := hasDerivAt_velocity hc (f θ₀)
  have h2 : HasDerivAt (fun θ => χ (c' (Circle.exp θ))) ((a : ℂ) * v) θ₀ := by
    have := hasDerivAt_velocity hc' θ₀
    rwa [← hfc, ha] at this
  have h3 : HasDerivAt (fun x => e * L (χ (c (Circle.exp (f θ₀ + e * x)))))
      (Complex.normSq v) 0 := by
    have h4 : HasDerivAt (fun x : ℝ => f θ₀ + e * x) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul e).const_add (f θ₀)
    have h5 := (L.hasFDerivAt.comp_hasDerivAt (f θ₀ + e * 0)
      (by simpa using h1)).scomp (0 : ℝ) h4
    have h6 := h5.const_mul e
    refine h6.congr_deriv ?_
    rw [smul_eq_mul, ← mul_assoc, he, one_mul, hLv]
  have h7 : HasDerivAt (fun θ => e * L (χ (c' (Circle.exp θ))))
      (e * (a * Complex.normSq v)) θ₀ := by
    refine ((L.hasFDerivAt.comp_hasDerivAt θ₀ h2).const_mul e).congr_deriv ?_
    rw [← hLv, ← smul_eq_mul a, ← map_smul, Complex.real_smul]
  have h8 : Tendsto (fun θ => e * (f θ - f θ₀)) (𝓝[>] θ₀) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, h⟩
    have : Tendsto (fun θ => e * (f θ - f θ₀)) (𝓝 θ₀) (𝓝 (e * (f θ₀ - f θ₀))) :=
      ((hf.tendsto θ₀).sub_const _).const_mul e
    rw [sub_self, mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h9 := nonneg_of_hasDerivAt h7 ((h8.eventually (eventually_lt_of_hasDerivAt h3 hpos)).mono
    fun θ hθ => by
      rw [← mul_assoc, he, one_mul, mul_zero, add_zero, add_sub_cancel, hfc, hfc] at hθ
      exact hθ.le)
  rw [← mul_assoc] at h9
  exact lt_of_le_of_ne (nonneg_of_mul_nonneg_left h9 hpos)
    (mul_ne_zero (fun h0 => by simp [h0] at he) ha0).symm

/-- **One image, one direction**: where an embedded circle runs in the image of another, its
velocities are those of the other times a sign, the same everywhere, and positive factors. -/
theorem exists_velocity_eq (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ))
    (hc' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c' (Circle.exp θ)) (hi : Injective c)
    (hi' : Injective c') (hv : ∀ s, velocity c s ≠ 0) (hv' : ∀ s, velocity c' s ≠ 0)
    (hr : range c' ⊆ range c) :
    ∃ ε : ℤˣ, ∀ s t, c' s = c t →
      ∃ r : ℝ, 0 < r ∧ velocity c' s = (((ε : ℤ) * r : ℝ) : ℂ) * velocity c t := by
  have hcont : Continuous c := isQuotientMap_exp.continuous_iff.2 hc.continuous
  have hcont' : Continuous c' := isQuotientMap_exp.continuous_iff.2 hc'.continuous
  have hemb := (hcont.isClosedEmbedding hi).isEmbedding
  choose δ hδ using fun s => hr (mem_range_self s)
  have hδc : Continuous δ := hemb.continuous_iff.2 (by simpa [comp_def, hδ] using hcont')
  let g : C(ℝ, Circle) := ⟨fun θ => δ (Circle.exp θ), hδc.comp Circle.exp.continuous⟩
  obtain ⟨f, hf⟩ := Manifold3.SeifertBlocks.exists_lift_of_nullhomotopic
    (g.comp_id ▸ (id_nullhomotopic ℝ).comp_right g)
  have hfc : ∀ θ, c (Circle.exp (f θ)) = c' (Circle.exp θ) := fun θ => by
    rw [hf]
    exact hδ _
  have hpar : ∀ θ, ∃ a : ℝ, a ≠ 0 ∧
      velocity c' (Circle.exp θ) = (a : ℂ) * velocity c (Circle.exp (f θ)) := fun θ =>
    FloerAnalysis.BP.exists_velocity_eq_mul hc' hc hi (hfc θ).symm
      (.of_forall fun u => hr (mem_range_self u)) (hv' _) (hv _)
  choose a ha0 ha using hpar
  -- on less than one turn the change of parameter is monotone
  have key : ∀ θ₁ θ₂, θ₁ ≤ θ₂ → θ₂ < θ₁ + 2 * Real.pi → 0 < a θ₁ * a θ₂ := fun θ₁ θ₂ h₁ h₂ => by
    obtain ⟨b, hb₁, hb₂⟩ := exists_between h₂
    have hinj : InjOn f (Icc θ₁ b) := fun x hx y hy h => by
      have e : Circle.exp x = Circle.exp y := hi' (by rw [← hfc, ← hfc, h])
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e
      have hπ := Real.pi_pos
      have h1 : (m : ℝ) < 1 := by
        by_contra! h1
        nlinarith [hx.1, hx.2, hy.1, hy.2]
      have h2 : (-1 : ℝ) < m := by
        by_contra! h2
        nlinarith [hx.1, hx.2, hy.1, hy.2]
      obtain rfl : m = 0 := by
        have : m < 1 := by exact_mod_cast h1
        have : -1 < m := by exact_mod_cast h2
        omega
      simpa using hm
    have hsgn : ∀ e : ℝ, e * e = 1 → (∀ x ∈ Icc θ₁ b, ∀ y ∈ Icc θ₁ b, x < y → 0 < e * (f y - f x)) →
        ∀ θ ∈ Ico θ₁ b, 0 < e * a θ := fun e he h θ hθ =>
      pos_mul_of_eventually hc hc' f.continuous hfc he (hv _) (ha θ) (ha0 θ) (by
        filter_upwards [Ioo_mem_nhdsGT hθ.2] with x hx
        exact h θ ⟨hθ.1, hθ.2.le⟩ x ⟨hθ.1.trans hx.1.le, hx.2.le⟩ hx.1)
    have hb : θ₁ ≤ b := h₁.trans hb₁.le
    have hm : ∃ e : ℝ, e * e = 1 ∧ ∀ θ ∈ Ico θ₁ b, 0 < e * a θ := by
      rcases f.continuous.continuousOn.strictMonoOn_of_injOn_Icc' hb hinj with h | h
      · exact ⟨1, by norm_num, hsgn 1 (by norm_num) fun x hx y hy hxy => by
          simpa using h hx hy hxy⟩
      · exact ⟨-1, by norm_num, hsgn (-1) (by norm_num) fun x hx y hy hxy => by
          simpa using h hx hy hxy⟩
    obtain ⟨e, he, hpos⟩ := hm
    have := mul_pos (hpos θ₁ ⟨le_rfl, h₁.trans_lt hb₁⟩) (hpos θ₂ ⟨h₁, hb₁⟩)
    rwa [mul_mul_mul_comm, he, one_mul] at this
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, 0 < ((ε : ℤ) : ℝ) * a 0 := by
    rcases (ha0 0).lt_or_gt with h | h
    exacts [⟨-1, by simpa using h⟩, ⟨1, by simpa using h⟩]
  have hε2 : ((ε : ℤ) : ℝ) * (ε : ℤ) = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
  refine ⟨ε, fun s t hst => ?_⟩
  obtain ⟨θ, ⟨h₁, h₂⟩, rfl⟩ : ∃ θ ∈ Ico (0 : ℝ) (0 + 2 * Real.pi), Circle.exp θ = s := by
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    refine ⟨toIcoMod Real.two_pi_pos 0 θ, toIcoMod_mem_Ico _ _ _, Circle.exp_eq_exp.2
      ⟨-toIcoDiv Real.two_pi_pos 0 θ, ?_⟩⟩
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
    push_cast
    ring
  obtain rfl : Circle.exp (f θ) = t := hi ((hfc θ).trans hst)
  refine ⟨(ε : ℤ) * a θ, ?_, ?_⟩
  · have h3 : 0 < ((ε : ℤ) : ℝ) * a θ * (a 0 * a 0) := by
      linarith [mul_pos hε (key 0 θ h₁ h₂), mul_mul_mul_comm ((ε : ℤ) : ℝ) (a 0) (a 0) (a θ),
        mul_mul_mul_comm ((ε : ℤ) : ℝ) (a θ) (a 0) (a 0)]
    exact pos_of_mul_pos_left h3 (mul_self_nonneg _)
  · rw [← mul_assoc, hε2, one_mul, ha]

end StatementNotions.CircleDirection
