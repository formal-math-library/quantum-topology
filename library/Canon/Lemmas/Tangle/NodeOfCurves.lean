/-
A turning point of a tangle diagram read off from a curve in the image of the tangle.
-/
import Canon.Lemmas.Tangle.MorseWordWindow

/-!
# A turning point of a diagram from a curve in the image of the tangle

The turning points of the diagram of a tangle are defined through the parametrisation of the
tangle. Here one is read off from the image alone.

* `TangleB.exists_isTurn_of_parabola`: if near a point the tangle is the image of a smooth
  curve `g` whose height is `z₀ + m τ ^ 2` and whose abscissa has a nonzero derivative at
  `τ = 0`, then the diagram has a turning point under `g 0`: a minimum of the height for
  `0 < m`, a maximum for `m < 0`.

The companion for crossings is `TangleB.exists_isCross_of_curves`.
-/

open Set Filter
open scoped Topology ContDiff

namespace TangleB

variable {a c : ℕ}

/-- **A turning point from a parabola.**  Let the tangle `T` be, near the point `g 0`, the
image of a smooth curve `g` whose height is `z₀ + m τ ^ 2`, with `m ≠ 0`, and whose abscissa
has a nonzero derivative at `τ = 0`; let `g 0` be the only point of the tangle over its point
of the plane.  Then this point of the plane is a turning point of the diagram of `T`: a
minimum of the height when `0 < m` and a maximum when `m < 0`. -/
theorem exists_isTurn_of_parabola {T : TangleB a c} {g : ℝ → ℝ × ℝ × ℝ} {z₀ m : ℝ}
    (hg : ContDiff ℝ ∞ g) (hz : ∀ τ, (g τ).2.2 = z₀ + m * τ ^ 2) (hm : m ≠ 0)
    (hx : (deriv g 0).1 ≠ 0) (h0 : 0 < z₀) (h1 : z₀ < T.height)
    (hT : ∀ᶠ p in 𝓝 (g 0), (p ∈ T.carrier ↔ p ∈ range g))
    (hq : ∀ p ∈ T.carrier, proj p = proj (g 0) → p = g 0) :
    ∃ s, T.IsTurn (proj (g 0)) (decide (m < 0)) s := by
  have hz0 : (g 0).2.2 = z₀ := by simp [hz]
  obtain ⟨κ, t, ht, e⟩ := T.mem_carrier_iff_comp.1 (hT.self_of_nhds.2 ⟨0, rfl⟩)
  -- the point is not an end point of an arc
  have hγc : ∀ᶠ s in 𝓝 t, T.comp κ s ∈ T.carrier := by
    rcases κ with i | j
    · have ht' : t ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩
        · rintro rfl
          have h2 : (T.arc i 0).2.2 = z₀ := by
            have : T.arc i 0 = g 0 := e
            rw [this, hz0]
          rcases (T.arc_zero_mem i).2.2.2 with h | h
          · rw [h2] at h
            exact h0.ne' h
          · rw [h2] at h
            exact h1.ne h
        · rintro rfl
          have h2 : (T.arc i 1).2.2 = z₀ := by
            have : T.arc i 1 = g 0 := e
            rw [this, hz0]
          rcases (T.arc_one_mem i).2.2.2 with h | h
          · rw [h2] at h
            exact h0.ne' h
          · rw [h2] at h
            exact h1.ne h
      filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with s hs
      exact Or.inl (mem_iUnion.2 ⟨i, s, Ioo_subset_Icc_self hs, rfl⟩)
    · exact Eventually.of_forall fun s => Or.inr (mem_iUnion.2 ⟨j, s, rfl⟩)
  have hdom : t ∈ familyDomain (a := a) (c := c) κ := by
    rcases κ with i | j
    · exact ht
    · exact mem_univ t
  -- the abscissa of the model curve as a local coordinate
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ → ℝ, X = fun τ => (g τ).1 := ⟨_, rfl⟩
  have hXc : ContDiff ℝ ∞ X := hXdef ▸ hg.fst
  have hgd : HasDerivAt g (deriv g 0) 0 := ((hg.differentiable (by simp)) 0).hasDerivAt
  have hXd : HasDerivAt X (deriv g 0).1 0 :=
    hXdef ▸ (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt 0 hgd
  obtain ⟨f', hf'⟩ : ∃ f' : ℝ ≃L[ℝ] ℝ,
      f' = ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hx) := ⟨_, rfl⟩
  have hXf : HasFDerivAt X (f' : ℝ →L[ℝ] ℝ) 0 := by
    rw [hf']
    exact ((hXc.contDiffAt.hasStrictDerivAt' hXd (by simp)).hasStrictFDerivAt_equiv hx).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ → ℝ, ψ = hXc.contDiffAt.localInverse hXf hn := ⟨_, rfl⟩
  have hψc : ContDiffAt ℝ ∞ ψ (X 0) := hψ ▸ hXc.contDiffAt.to_localInverse hXf hn
  have hleft : ∀ᶠ τ in 𝓝 (0 : ℝ), ψ (X τ) = τ :=
    hψ ▸ (hXc.contDiffAt.hasStrictFDerivAt' hXf hn).eventually_left_inverse
  obtain ⟨ε, hε, hεs⟩ := Metric.eventually_nhds_iff.1 hleft
  -- the tangle near the point is the model curve with another parameter
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ → ℝ × ℝ × ℝ, γ = T.comp κ := ⟨_, rfl⟩
  rw [← hγdef] at e hγc
  have hγs : ContDiff ℝ ∞ γ := hγdef ▸ T.comp_contDiff κ
  have hγg : ∀ᶠ s in 𝓝 t, γ s ∈ range g := by
    have h2 : ∀ᶠ s in 𝓝 t, (γ s ∈ T.carrier ↔ γ s ∈ range g) :=
      hγs.continuous.continuousAt.eventually (by rw [e]; exact hT)
    filter_upwards [h2, hγc] with s hs hc using hs.1 hc
  have hsmall : ∀ᶠ s in 𝓝 t, |(γ s).2.2 - z₀| < |m| * ε ^ 2 := by
    have hc : ContinuousAt (fun s => (γ s).2.2) t := hγs.snd.snd.continuous.continuousAt
    have h2 : (γ t).2.2 = z₀ := by rw [e, hz0]
    have hpos : 0 < |m| * ε ^ 2 := by positivity
    have h3 := hc.eventually (Metric.ball_mem_nhds _ hpos)
    filter_upwards [h3] with s hs
    rwa [Real.dist_eq, h2] at hs
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℝ → ℝ, φ = fun s => ψ ((γ s).1) := ⟨_, rfl⟩
  have hγφ : ∀ᶠ s in 𝓝 t, γ s = g (φ s) := by
    filter_upwards [hγg, hsmall] with s hs hsm
    obtain ⟨τ, hτ⟩ := hs
    have hτε : dist τ 0 < ε := by
      rw [← hτ, hz] at hsm
      have h2 : z₀ + m * τ ^ 2 - z₀ = m * τ ^ 2 := by ring
      rw [h2, abs_mul, abs_of_nonneg (sq_nonneg τ)] at hsm
      have h3 : τ ^ 2 < ε ^ 2 := lt_of_mul_lt_mul_left hsm (abs_nonneg m)
      rw [Real.dist_eq, sub_zero]
      exact abs_lt_of_sq_lt_sq h3 hε.le
    have h4 : φ s = τ := by
      rw [hφdef]
      show ψ ((γ s).1) = τ
      rw [← hτ]
      have := hεs hτε
      rwa [hXdef] at this
    rw [h4, hτ]
  have hφc : ContDiffAt ℝ ∞ φ t := by
    have h3 : (γ t).1 = X 0 := by rw [e, hXdef]
    have h4 : ContDiffAt ℝ ∞ ψ ((γ t).1) := by rw [h3]; exact hψc
    rw [hφdef]
    exact h4.comp t hγs.fst.contDiffAt
  have hφ0 : φ t = 0 := by
    rw [hφdef]
    show ψ ((γ t).1) = 0
    rw [e]
    have := hεs (show dist (0 : ℝ) 0 < ε by simpa using hε)
    rwa [hXdef] at this
  have hφd : HasDerivAt φ (deriv φ t) t := (hφc.differentiableAt (by simp)).hasDerivAt
  have hγd : deriv γ t = deriv φ t • deriv g 0 := by
    have h2 : HasDerivAt g (deriv g 0) (φ t) := by rw [hφ0]; exact hgd
    have h3 : HasDerivAt (fun s => g (φ s)) (deriv φ t • deriv g 0) t := h2.scomp t hφd
    exact (Filter.EventuallyEq.deriv_eq hγφ).trans h3.deriv
  have hφ' : deriv φ t ≠ 0 := by
    intro h
    apply T.comp_deriv_ne_zero κ ht
    rw [← hγdef, hγd, h, zero_smul]
  -- the height along the tangle
  have hd1 : ∀ u : ℝ, HasDerivAt (fun u : ℝ => z₀ + m * u ^ 2) (2 * m * u) u := by
    intro u
    have h2 := ((hasDerivAt_pow 2 u).const_mul m).const_add z₀
    exact h2.congr_deriv (by push_cast; ring)
  have hd1' : deriv (fun u : ℝ => z₀ + m * u ^ 2) = fun u => 2 * m * u :=
    funext fun u => (hd1 u).deriv
  have hgz : (deriv g 0).2.2 = 0 := by
    have h5 : HasDerivAt (fun τ => (g τ).2.2) (deriv g 0).2.2 0 :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
        |>.comp_hasDerivAt 0 hgd
    have h6 : (fun τ => (g τ).2.2) = fun u : ℝ => z₀ + m * u ^ 2 := funext hz
    rw [h6] at h5
    simpa using h5.unique (hd1 0)
  have hheight : (fun s => (γ s).2.2) =ᶠ[𝓝 t] fun s => (fun u : ℝ => z₀ + m * u ^ 2) (φ s) := by
    filter_upwards [hγφ] with s hs
    rw [hs, hz]
  have hP : ContDiff ℝ ∞ (fun u : ℝ => z₀ + m * u ^ 2) := by fun_prop
  have hsecond : iteratedDeriv 2 (fun s => (γ s).2.2) t = 2 * m * deriv φ t ^ 2 := by
    have hle : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)
    rw [hheight.iteratedDeriv_eq 2, iteratedDeriv_two_comp hP (hφc.of_le hle), hφ0]
    have hd2 : iteratedDeriv 2 (fun u : ℝ => z₀ + m * u ^ 2) 0 = 2 * m := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hd1']
      simp
    rw [hd2, hd1']
    ring
  rw [hγdef] at hsecond hγd
  refine ⟨decide (0 < (deriv (T.comp κ) t).1), κ, t, hdom, ?_, ?_, ?_, ?_, by simp, ?_⟩
  · rw [← hγdef, e]
  · rw [hγd]
    simp [hgz]
  · rw [hsecond]
    have hsq : 0 < deriv φ t ^ 2 := by positivity
    by_cases hneg : m < 0
    · simp only [hneg, decide_true, if_true]
      nlinarith
    · have hpos : 0 < m := lt_of_le_of_ne (not_lt.1 hneg) (Ne.symm hm)
      simp only [hneg, decide_false]
      simp only [Bool.false_eq_true, if_false]
      positivity
  · rw [hγd]
    simpa using ⟨hφ', hx⟩
  · intro j hj hp
    rw [← hγdef, e]
    exact hq j.1 (by rw [carrier_eq_image_jets]; exact ⟨j, hj, rfl⟩) hp

end TangleB
