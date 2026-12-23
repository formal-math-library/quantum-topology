/-
The turns of families and of products of paths of plane linear maps.
-/
import Canon.Lemmas.Manifold3.ConleyZehnder

/-!
# Turns of families and products

The turns of a vector under a path of plane linear maps depend continuously on the path and on
the vector, and the turns under a product of two paths are the sum of the turns under each.

## Main results

* `Manifold3.continuousOn_turns`: the turns of a continuous family are continuous.
* `Manifold3.turns_comp`: the turns under a product of paths.
-/

open Set Complex Topology Filter Real

noncomputable section

namespace Manifold3

variable {X : Type*} [TopologicalSpace X] {Φ L : ℝ → ℂ →L[ℝ] ℂ} {T : ℝ} {v w : ℂ}

/-- The turns of the vectors `v x` under a continuous family of paths `Ψ x` are continuous. -/
theorem continuousOn_turns {S : Set X} {Ψ : X → ℝ → ℂ →L[ℝ] ℂ} {v : X → ℂ} (hT : 0 ≤ T)
    (hc : ContinuousOn (fun p : X × ℝ => Ψ p.1 p.2) (S ×ˢ Icc 0 T)) (hv : ContinuousOn v S)
    (hne : ∀ x ∈ S, ∀ t ∈ Icc 0 T, Ψ x t (v x) ≠ 0) :
    ContinuousOn (fun x => turns (Ψ x) T (v x)) S := by
  intro x₀ hx₀
  have hΨ : ∀ x ∈ S, ContinuousOn (Ψ x) (Icc 0 T) := fun x hx =>
    hc.comp (f := fun t => (x, t)) (by fun_prop) fun t ht => ⟨hx, ht⟩
  set g : X × ℝ → ℂ := fun p => Ψ p.1 p.2 (v p.1) / Ψ x₀ p.2 (v x₀) with hg
  have gc : ContinuousOn g (S ×ˢ Icc 0 T) := by
    refine ContinuousOn.div (hc.clm_apply (hv.comp continuousOn_fst fun p hp => hp.1)) ?_
      fun p hp => hne x₀ hx₀ _ hp.2
    exact ((hΨ x₀ hx₀).comp continuousOn_snd fun p hp => hp.2).clm_apply continuousOn_const
  have g1 : ∀ t ∈ Icc 0 T, g (x₀, t) = 1 := fun t ht => div_self (hne x₀ hx₀ t ht)
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT
  have hT' : T ∈ Icc 0 T := right_mem_Icc.2 hT
  -- near `x₀` the quotient stays in the right half-plane
  have hpos : ∀ᶠ x in 𝓝 x₀, ∀ t ∈ Icc 0 T, (x, t) ∈ S ×ˢ Icc 0 T → 0 < (g (x, t)).re := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    have h := (gc (x₀, t) ⟨hx₀, ht⟩).eventually (p := fun z => 0 < z.re) <| by
      rw [g1 t ht]
      exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    exact eventually_nhdsWithin_iff.1 h
  obtain ⟨φ, hφ, eφ⟩ := exists_argument hT (hΨ x₀ hx₀) (hne x₀ hx₀)
  have key : ∀ᶠ x in 𝓝[S] x₀, turns (Ψ x) T (v x) =
      turns (Ψ x₀) T (v x₀) + (arg (g (x, T)) - arg (g (x, 0))) / (2 * π) := by
    filter_upwards [nhdsWithin_le_nhds hpos, self_mem_nhdsWithin] with x hx hxS
    have hslit : ∀ t ∈ Icc 0 T, g (x, t) ∈ slitPlane := fun t ht => Or.inl (hx t ht ⟨hxS, ht⟩)
    rw [turns_eq hT (φ := fun t => φ t + arg (g (x, t))) (hφ.add ?_) fun t ht => ?_,
      turns_eq hT hφ eφ]
    · ring
    · exact fun t ht => (continuousAt_arg (hslit t ht)).comp_continuousWithinAt
        (f := fun t => g (x, t))
        ((gc.comp (f := fun t => (x, t)) (by fun_prop) fun t ht => ⟨hxS, ht⟩) t ht)
    · obtain ⟨r, hr, er⟩ := eφ t ht
      refine ⟨r * ‖g (x, t)‖, mul_pos hr (norm_pos_iff.2 (slitPlane_ne_zero (hslit t ht))), ?_⟩
      have e : Ψ x t (v x) = Ψ x₀ t (v x₀) * g (x, t) := by
        rw [hg]
        field_simp [hne x₀ hx₀ t ht]
      rw [e, er]
      nth_rw 1 [← Complex.norm_mul_exp_arg_mul_I (g (x, t))]
      push_cast
      rw [add_mul, Complex.exp_add]
      ring
  have harg : ∀ t ∈ Icc 0 T, ContinuousWithinAt (fun x => arg (g (x, t))) S x₀ := fun t ht =>
    (continuousAt_arg (by rw [g1 t ht]; exact one_mem_slitPlane)).comp_continuousWithinAt
      ((gc.comp (f := fun x => (x, t)) (by fun_prop) fun x hx => ⟨hx, ht⟩) x₀ hx₀)
  refine ContinuousWithinAt.congr_of_eventuallyEq ?_ key ?_
  · exact continuousWithinAt_const.add (((harg T hT').sub (harg 0 h0)).div_const _)
  · simp [g1 T hT', g1 0 h0]

/-- The turns until the time `t`, from a path run in unit time. -/
theorem turns_eq_turns_one {t : ℝ} (ht : 0 ≤ t) (hc : ContinuousOn Φ (Icc 0 t))
    (hne : ∀ u ∈ Icc 0 t, Φ u v ≠ 0) : turns Φ t v = turns (fun u => Φ (t * u)) 1 v := by
  obtain ⟨φ, hφ, e⟩ := exists_argument ht hc hne
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, t * u ∈ Icc 0 t := fun u hu =>
    ⟨mul_nonneg ht hu.1, mul_le_of_le_one_right ht hu.2⟩
  rw [turns_eq ht hφ e, turns_eq zero_le_one (φ := fun u => φ (t * u))
    (hφ.comp (by fun_prop) hmem) fun u hu => e _ (hmem u hu)]
  simp

/-- Positive multiples of unit vectors determine these. -/
theorem exp_eq_exp_of_mul_eq_mul {r s a b : ℝ} (hr : 0 < r) (hs : 0 < s)
    (h : (r : ℂ) * exp (a * I) = s * exp (b * I)) : exp (a * I) = exp (b * I) := by
  have hrs : r = s := by
    simpa [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr, abs_of_pos hs] using congrArg (‖·‖) h
  subst hrs
  exact mul_left_cancel₀ (mod_cast hr.ne') h

/-- The turns of a vector under a product of paths are its turns under the first one and those
of its image under the second one. -/
theorem turns_comp (hT : 0 ≤ T) (hΦ : ContinuousOn Φ (Icc 0 T)) (hL : ContinuousOn L (Icc 0 T))
    (hne : ∀ t ∈ Icc 0 T, Φ t v ≠ 0) (hinj : ∀ t ∈ Icc 0 T, Function.Injective (L t))
    (h0 : L 0 = ContinuousLinearMap.id ℝ ℂ) :
    turns (fun t => (L t).comp (Φ t)) T v = turns Φ T v + turns L T (Φ T v) := by
  obtain ⟨φ, hφ, eφ⟩ := exists_argument hT hΦ hne
  have hLne : ∀ {z : ℂ}, z ≠ 0 → ∀ t ∈ Icc 0 T, L t z ≠ 0 := fun hz t ht h =>
    hz (hinj t ht (h.trans (map_zero _).symm))
  have hsub : ∀ {t : ℝ}, t ∈ Icc 0 T → Icc 0 t ⊆ Icc 0 T := fun ht => Icc_subset_Icc_right ht.2
  have hα : ContinuousOn (fun t => turns L t (Φ t v)) (Icc 0 T) := by
    have hmem : ∀ p ∈ Icc 0 T ×ˢ Icc (0 : ℝ) 1, p.1 * p.2 ∈ Icc 0 T := fun p hp =>
      ⟨mul_nonneg hp.1.1 hp.2.1, (mul_le_of_le_one_right hp.1.1 hp.2.2).trans hp.1.2⟩
    refine (continuousOn_turns (Ψ := fun t u => L (t * u)) zero_le_one
      (hL.comp (by fun_prop) hmem) (hΦ.clm_apply continuousOn_const) fun t ht u hu =>
        hLne (hne t ht) _ (hmem (t, u) ⟨ht, hu⟩)).congr fun t ht => ?_
    exact turns_eq_turns_one ht.1 (hL.mono (hsub ht)) fun u hu => hLne (hne t ht) u (hsub ht hu)
  rw [turns_eq hT (φ := fun t => φ t + 2 * π * turns L t (Φ t v))
    (hφ.add (continuousOn_const.mul hα)) fun t ht => ?_, turns_eq hT hφ eφ]
  · have : turns L 0 (Φ 0 v) = 0 := by
      obtain ⟨ψ, hψ, eψ⟩ := exists_argument le_rfl (hL.mono (Icc_subset_Icc_right hT))
        fun t ht => hLne (hne 0 (left_mem_Icc.2 hT)) t (Icc_subset_Icc_right hT ht)
      rw [turns_eq le_rfl hψ eψ, sub_self, zero_div]
    rw [this]
    field_simp
    ring
  · obtain ⟨ψ, hψ, eψ⟩ := exists_argument ht.1 (hL.mono (hsub ht)) fun u hu =>
      hLne (hne t ht) u (hsub ht hu)
    obtain ⟨r, hr, er⟩ := eφ t ht
    obtain ⟨s, hs, es⟩ := eψ 0 (left_mem_Icc.2 ht.1)
    obtain ⟨q, hq, eq⟩ := eψ t (right_mem_Icc.2 ht.1)
    refine ⟨q, hq, ?_⟩
    have hexp : exp (φ t * I) = exp (ψ 0 * I) := exp_eq_exp_of_mul_eq_mul hr hs <| by
      rw [← er, ← es, h0, ContinuousLinearMap.id_apply]
    have e : φ t + 2 * π * ((ψ t - ψ 0) / (2 * π)) = φ t + (ψ t - ψ 0) := by
      field_simp
    rw [turns_eq ht.1 hψ eψ, e, ContinuousLinearMap.comp_apply, eq, Complex.ofReal_add, add_mul,
      Complex.exp_add, hexp, ← Complex.exp_add]
    congr 2
    push_cast
    ring

end Manifold3

end
