/-
The fibres on a torus fibred by the orbits of a free action are regular.
-/
import Canon.Lemmas.Jordan.CurveIsotopy
import Canon.Lemmas.Manifold3.SeifertFibred.Base
import Canon.Lemmas.Topology.CircleDegree

/-!
# Fibres on a fibred torus

On an embedded torus that is a union of fibres, fibred by the orbits of
`θ • (u, w) = (θ ^ p u, θ ^ α w)` with coprime `p` and `α`, every fibre is regular.  In a tube
about one of them the fibres of the torus near it wind `q` times along the core, and the family of
orbits shows that they wind once.

## Main results

* `Manifold3.SeifertIsotopy.mem_regularPart_of_fibredTorus`
-/

open Set Function Topology

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] {S : SeifertFibration M}

/-- The fibres on an embedded fibred torus are regular. -/
theorem mem_regularPart_of_fibredTorus (hM : TopManifold.boundary 3 M = ∅) {p α : ℤ}
    (hpα : IsCoprime p α) (hα : α ≠ 0) {T : Circle × Circle → M} (hT : Continuous T)
    (hTi : Injective T)
    (hrel : ∀ a b, S.fibres (T a) (T b) ↔ ∃ θ : Circle, b = (θ ^ p * a.1, θ ^ α * a.2))
    (hsat : ∀ a y, S.fibres (T a) y → y ∈ range T) (a : Circle × Circle) :
    S.fibreMk (T a) ∈ S.regularPart := by
  obtain ⟨P, q, φ, hφ, -, hφa⟩ :=
    S.exists_isTube hM (T a) (W := univ) Filter.univ_mem
  let orb : Circle × Circle → Circle → Circle × Circle := fun e θ => (θ ^ p * e.1, θ ^ α * e.2)
  have hin : ∀ e, T e ∈ range φ → ∀ θ, T (orb e θ) ∈ range φ := by
    rintro e ⟨b, hb⟩ θ
    obtain ⟨η, hη⟩ := (hφ.rel_iff b _).1 (hb ▸ (hrel e (orb e θ)).2 ⟨θ, rfl⟩)
    exact ⟨_, hη.symm⟩
  -- a fibre of the torus near the given one, and the orbits between the two
  let e : ℝ → Circle × Circle := fun t => (Circle.exp t * a.1, a.2)
  have he0 : e 0 = a := by simp [e]
  have hec : Continuous e := by fun_prop
  have hN : e ⁻¹' (T ⁻¹' range φ) ∈ 𝓝 (0 : ℝ) :=
    ((hφ.isOpenEmbedding.isOpen_range.preimage hT).preimage hec).mem_nhds
      (by rw [mem_preimage, he0]; exact ⟨_, hφa⟩)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hN
  set t : ℝ := min (δ / 2) (1 / |(α : ℝ)|) with ht_def
  have hα' : (0 : ℝ) < |(α : ℝ)| := by positivity
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have hmem : ∀ s : unitInterval, T (e (s * t)) ∈ range φ := fun s => hball (by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg s.2.1 ht.le)]
    calc (s : ℝ) * t ≤ t := mul_le_of_le_one_left ht.le s.2.2
      _ ≤ δ / 2 := min_le_left _ _
      _ < δ := half_lt_self hδ)
  let Ψ := hφ.isOpenEmbedding.isEmbedding.toHomeomorph
  let L : unitInterval × Circle → ℂ × Circle := fun x =>
    Ψ.symm ⟨T (orb (e (x.1 * t)) x.2), hin _ (hmem x.1) x.2⟩
  have hLc : Continuous L := Ψ.symm.continuous.comp
    (Continuous.subtype_mk (hT.comp (by fun_prop)) _)
  have hφL : ∀ x, φ (L x) = T (orb (e (x.1 * t)) x.2) := fun x =>
    congrArg Subtype.val (Ψ.apply_symm_apply ⟨_, hin _ (hmem x.1) x.2⟩)
  have hone : ∀ b, orb b 1 = b := fun b => by simp [orb]
  have hproj : ∀ s θ, tubeProj P q (L (s, θ)) = tubeProj P q (L (s, 1)) := fun s θ => by
    have h : S.fibres (φ (L (s, 1))) (φ (L (s, θ))) := by
      rw [hφL, hφL, hone]
      exact (hrel _ _).2 ⟨θ, rfl⟩
    obtain ⟨η, hη⟩ := (hφ.rel_iff _ _).1 h
    rw [hφ.isOpenEmbedding.injective hη, tubeProj_tubeAct]
  -- over the core the orbit runs once
  let g₀ : C(Circle, Circle) := ⟨fun θ => (L (0, θ)).2, by fun_prop⟩
  let g₁ : C(Circle, Circle) := ⟨fun θ => (L (1, θ)).2, by fun_prop⟩
  have hL00 : L (0, 1) = ((0 : ℂ), (1 : Circle)) :=
    hφ.isOpenEmbedding.injective (by rw [hφL, hone]; simp [he0, hφa])
  have hcore : ∀ θ, (L (0, θ)).1 = 0 := fun θ =>
    (tubeProj_eq_zero_iff hφ.ne_zero).1 (by
      rw [hproj, hL00]; exact (tubeProj_eq_zero_iff hφ.ne_zero).2 rfl)
  have horb : ∀ b θ θ', orb b θ = orb b θ' → θ = θ' := fun b θ θ' h => by
    simp only [orb, Prod.mk.injEq, mul_left_inj] at h
    refine div_eq_one.1 (eq_one_of_zpow_eq_one hpα ?_ ?_)
    · rw [div_zpow, h.1, div_self']
    · rw [div_zpow, h.2, div_self']
  have hbij : Bijective g₀ := by
    refine ⟨fun θ θ' h => horb (e 0) θ θ' (hTi ?_), fun w => ?_⟩
    · have h' : L (0, θ) = L (0, θ') := Prod.ext (by rw [hcore, hcore]) h
      simpa [hφL] using congrArg φ h'
    · obtain ⟨η, hη⟩ := exists_zpow_eq (Int.natCast_ne_zero.mpr hφ.ne_zero) w
      have hr : S.fibres (T a) (φ ((0 : ℂ), w)) := by
        rw [← hφa]
        exact (hφ.rel_iff _ _).2 ⟨η, congrArg φ (Prod.ext (by simp [tubeAct])
          (by simpa [tubeAct] using hη.symm))⟩
      obtain ⟨b, hb⟩ := hsat _ _ hr
      obtain ⟨θ, rfl⟩ := (hrel a b).1 (hb ▸ hr)
      refine ⟨θ, congrArg Prod.snd (hφ.isOpenEmbedding.injective (a₂ := ((0 : ℂ), w)) ?_)⟩
      rw [hφL, ← hb]
      simp [orb, he0]
  let G₀ : Circle ≃ₜ Circle :=
    (show Continuous (Equiv.ofBijective _ hbij) from g₀.continuous).homeoOfEquivCompactToT2
  have hdeg : Circle.degree g₁ = 1 ∨ Circle.degree g₁ = -1 := by
    rw [← Circle.degree_eq_of_homotopic (f := g₀) (g := g₁)
      ⟨⟨⟨fun x => (L x).2, by fun_prop⟩, fun θ => rfl, fun θ => rfl⟩⟩]
    exact Circle.degree_homeomorph G₀
  -- beside it the orbit runs `q` times
  have hne : ∀ θ, (L (1, θ)).1 ≠ 0 := by
    intro θ h0
    have h : S.fibres (T a) (T (orb (e t) θ)) := by
      have hv := hφL (1, θ)
      simp only [Set.Icc.coe_one, one_mul] at hv
      rw [← hv, ← hφa]
      obtain ⟨η, hη⟩ := exists_zpow_eq (Int.natCast_ne_zero.mpr hφ.ne_zero) (L (1, θ)).2
      exact (hφ.rel_iff _ _).2 ⟨η, congrArg φ (Prod.ext (by simp [tubeAct, h0])
        (by simpa [tubeAct] using hη.symm))⟩
    obtain ⟨η, hη⟩ := (hrel _ _).1 h
    simp only [orb, e, Prod.mk.injEq, mul_left_inj] at hη
    have hx : (η / θ) ^ p = Circle.exp t := by
      rw [div_zpow, div_eq_iff_eq_mul]
      exact mul_right_cancel (hη.1.symm.trans (by rw [← mul_assoc, mul_comm (θ ^ p)]))
    have hy : Circle.exp (α * t) = 1 := by
      rw [Circle.exp_intCast_mul, ← hx, ← zpow_mul, mul_comm, zpow_mul, div_zpow, hη.2, div_self',
        one_zpow]
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 hy
    have h1 : |(α : ℝ) * t| ≤ 1 := by
      rw [abs_mul, abs_of_pos ht, ← le_div_iff₀' hα']
      exact min_le_right _ _
    rw [hn, abs_mul, abs_of_pos Real.two_pi_pos] at h1
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [hα, ht.ne'] at hn
    · have : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      nlinarith [Real.pi_gt_three]
  let u : C(Circle, Circle) := ⟨fun θ => Jordan.dir (L (1, θ)).1,
    Jordan.continuousOn_dir.comp_continuous (by fun_prop) hne⟩
  have hconst : ∀ θ, u θ ^ (q : ℤ) * g₁ θ ^ (-P) = Jordan.dir (tubeProj P q (L (1, 1))) :=
    fun θ => by
    rw [← hproj 1 θ]
    have hc : tubeProj P q (L (1, θ)) ≠ 0 := fun h =>
      hne θ ((tubeProj_eq_zero_iff hφ.ne_zero).1 h)
    refine Circle.ext ?_
    rw [Jordan.coe_dir hc, Circle.coe_mul, zpow_natCast, Circle.coe_pow, norm_tubeProj]
    simp only [u, g₁, ContinuousMap.coe_mk, Jordan.coe_dir (hne θ), tubeProj]
    push_cast
    rw [div_pow, div_mul_eq_mul_div]
  have hq : q = 1 := by
    have h0 : (q : ℤ) * Circle.degree u + -P * Circle.degree g₁ = 0 := by
      rw [← Circle.degree_zpow_mul_zpow,
        ← Circle.degree_const (Jordan.dir (tubeProj P q (L (1, 1))))]
      exact congrArg Circle.degree (ContinuousMap.ext hconst)
    have hdvd : (q : ℤ) ∣ P := by
      rcases hdeg with h | h <;> rw [h] at h0
      · exact ⟨Circle.degree u, by linarith⟩
      · exact ⟨-Circle.degree u, by linarith⟩
    have := hφ.isCoprime.isUnit_of_dvd' hdvd dvd_rfl
    simpa [Int.isUnit_iff_natAbs_eq] using this
  rw [hq] at hφ
  exact hφa ▸ hφ.mem_regularPart (0, 1)

end Manifold3.SeifertIsotopy

end
