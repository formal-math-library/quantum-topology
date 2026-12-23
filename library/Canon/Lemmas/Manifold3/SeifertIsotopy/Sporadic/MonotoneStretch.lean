/-
A stretch over an embedded path is made monotone, and the knot becomes thinner.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.LayeredStretch

/-!
# Monotone stretches

A stretch of a knot whose foot runs through an embedded path of a regular level can be given any
height in the band, whatever extrema it had. If it had a minimum below a maximum and becomes
monotone, the knot becomes thinner.

## Main results

* `Manifold3.SeifertIsotopy.Thin.pairWidth_lt_of_no_extremum`
* `Manifold3.SeifertIsotopy.Thin.exists_isotopic_embedded_height`
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

/-- **A height without extrema on a changed stretch lowers the width**, if the stretch had a
minimum below a maximum. -/
theorem pairWidth_lt_of_no_extremum {g g' : ℝ → ℝ} (hfin : HasFiniteExtrema g)
    (hgp : Periodic g 1) (hg'p : Periodic g' 1) {u₀ : ℝ} {K : Set ℝ} (hKc : IsCompact K)
    (hK : K ⊆ Ico u₀ (u₀ + 1)) (heq : ∀ u ∈ Ico u₀ (u₀ + 1), u ∉ K → g' u = g u)
    {a b : ℝ} (ha : a ∈ K) (hb : b ∈ K) (hae : IsLocalMin g a) (hbe : IsLocalMax g b)
    (hab : g a ≤ g b) (hno : ∀ u ∈ K, ¬IsLocalExtr g' u) :
    HasFiniteExtrema g' ∧ pairWidth g' < pairWidth g :=
  pairWidth_lt_of_eq_off hfin hgp hg'p hKc hK heq ha hb hae hbe hab (m := a) (n := b)
    (fun u hu he => absurd (Or.inl he) (hno u hu)) (fun u hu he => absurd (Or.inr he) (hno u hu))
    fun he => absurd (Or.inl he) (hno a ha)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {h : M → ℝ} {Θ : ℝ → M → M} {t δ : ℝ}

/-- The height is regular in the open band of a flow which raises it at unit speed. -/
theorem IsBandFlow.mfderiv_ne_zero (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hΘs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (hΘ : IsBandFlow h Θ t δ) {y : M} (hy : |h y - t| < δ) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y ≠ 0 := by
  intro h0
  set g : ℝ → M := fun s => Θ s y
  have hg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) g 0 :=
    (hΘs.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
  have hm := ((hh.mdifferentiableAt (x := g 0) (by simp)).hasMFDerivAt).comp (0 : ℝ) hg.hasMFDerivAt
  have hz : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (g 0) = 0 := by
    have key : ∀ x, x = y → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x = 0 := fun x hx => hx ▸ h0
    exact key _ (hΘ.map_zero y)
  rw [hz, ContinuousLinearMap.zero_comp] at hm
  have hf : HasFDerivAt (h ∘ g) (0 : ℝ →L[ℝ] ℝ) 0 := hasMFDerivAt_iff_hasFDerivAt.1 hm
  have hev : h ∘ g =ᶠ[𝓝 (0 : ℝ)] fun s => h y + s := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (sub_pos.2 hy)] with s hs
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs
    refine hΘ.height s y hy.le (abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [(abs_lt.1 hs).1, (abs_lt.1 hs).2, le_abs_self (h y - t), neg_abs_le (h y - t)]
  have hd : HasDerivAt (h ∘ g) 1 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add (h y)).congr_of_eventuallyEq hev
  have hd0 : HasDerivAt (h ∘ g) 0 0 := by simpa using hf.hasDerivAt
  exact zero_ne_one (hd0.unique hd)

/-- Functions equal outside an interval and differentiable have one derivative at its ends. -/
theorem deriv_eq_of_eq_off {f g : ℝ → ℝ} {O : Set ℝ} (hO : IsOpen O) {a b u : ℝ} (hu : u ∈ O)
    (hu' : u ∉ Ioo a b) (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u)
    (he : ∀ v ∈ O, v ∉ Ioo a b → f v = g v) : deriv f u = deriv g u := by
  have key : ∀ s : Set ℝ, UniqueDiffWithinAt ℝ s u → (∀ v ∈ s, v ∉ Ioo a b) →
      deriv f u = deriv g u := fun s hs hsI => by
    refine UniqueDiffWithinAt.eq_deriv s hs hf.hasDerivAt.hasDerivWithinAt
      (hg.hasDerivAt.hasDerivWithinAt.congr_of_eventuallyEq ?_ (he u hu hu'))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hO.mem_nhds hu)] with v hv hvO
    exact he v hvO (hsI v hv)
  by_cases hua : u ≤ a
  · exact key (Iic u) (uniqueDiffWithinAt_Iic u) fun v hv hI => (hI.1.trans_le (le_trans hv hua)).false
  · have hub : b ≤ u := not_lt.1 fun h => hu' ⟨not_le.1 hua, h⟩
    exact key (Ici u) (uniqueDiffWithinAt_Ici u) fun v hv hI => (hI.2.trans_le (le_trans hub hv)).false

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {γ : ℝ → M} {u₀ : ℝ} {O : Set ℝ}

/-- **A stretch over an embedded path takes any height.** The foot runs forwards through an
injective curve `C`, no two points of the stretch share height and place on it, and `C` avoids
the feet of the rest of the knot at the heights between the old height and the new. -/
theorem exists_isotopic_embedded_height (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hΘs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => Θ p.1 p.2)
    (hΘ : IsBandFlow h Θ t δ) (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ) (hper : Periodic γ 1)
    (hγi : ∀ s r, γ s = γ r → ∃ k : ℤ, r = s + k) (hγ' : ∀ s, curveVelocity γ s ≠ 0)
    {a b : ℝ} (hO : IsOpen O) (hOconv : OrdConnected O) (hOw : O ⊆ Ioo u₀ (u₀ + 1))
    (hI : Icc a b ⊆ O)
    {φ ψ ρ μ : ℝ → ℝ} {C : ℝ → M} (hC : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ C)
    (hCt : ∀ u, h (C u) = t) (hC' : ∀ u, curveVelocity C u ≠ 0)
    (hφ : ContDiffOn ℝ ∞ φ O) (hψ : ContDiffOn ℝ ∞ ψ O)
    (hφδ : ∀ u ∈ O, |φ u| ≤ δ) (hψδ : ∀ u ∈ O, |ψ u| ≤ δ)
    (hρ : ContDiffOn ℝ ∞ ρ O) (hμ : ContDiffOn ℝ ∞ μ O)
    (hCi : ∀ u ∈ O, ∀ v ∈ O, ∀ r ∈ uIcc (ρ u) (μ u), ∀ q ∈ uIcc (ρ v) (μ v), C r = C q → r = q)
    (hbase : ∀ u ∈ O, γ u = Θ (φ u) (C (ρ u)))
    (hρ' : ∀ u ∈ O, 0 ≤ deriv ρ u) (hμ' : ∀ u ∈ Ioo a b, 0 < deriv μ u)
    (hsep : ∀ u ∈ O, ∀ v ∈ O, φ u = φ v → ρ u = ρ v → u = v)
    (himm : ∀ u ∈ O, deriv ρ u = 0 → deriv φ u ≠ 0)
    (heq : ∀ u ∈ O, u ∉ Ioo a b → ψ u = φ u ∧ μ u = ρ u)
    (hoff : ∀ u ∈ Icc a b, ∀ r ∈ Ico u₀ (u₀ + 1), r ∉ O → h (γ r) - t ∈ uIcc (φ u) (ψ u) →
      ∀ q ∈ uIcc (ρ u) (μ u), Θ (t - h (γ r)) (γ r) ≠ C q) :
    ∃ f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Homeomorph.IsotopicThrough ⊤ f.toHomeomorph 1 ∧
      (∀ u ∈ O, f (γ u) = Θ (ψ u) (C (μ u))) ∧
      ∀ u ∈ Ico u₀ (u₀ + 1), u ∉ O → f (γ u) = γ u := by
  set σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  set Φ : ℝ → ℝ → ℝ := fun s u => φ u + σ s * (ψ u - φ u)
  set Λ : ℝ → ℝ → ℝ := fun s u => ρ u + σ s * (μ u - ρ u)
  have hseg : ∀ (s : ℝ) (x y : ℝ), x + σ s * (y - x) ∈ uIcc x y := fun s x y => by
    rw [← segment_eq_uIcc, segment_eq_image']
    exact ⟨σ s, hσ s, rfl⟩
  have hΦδ : ∀ s, ∀ u ∈ O, |Φ s u| ≤ δ := fun s u hu =>
    abs_le.2 (uIcc_subset_Icc (abs_le.1 (hφδ u hu)) (abs_le.1 (hψδ u hu)) (hseg s _ _))
  have hout : ∀ s, ∀ u ∈ O, u ∉ Ioo a b → Φ s u = φ u ∧ Λ s u = ρ u := fun s u hu hu' => by
    simp [Φ, Λ, heq u hu hu']
  have hdiff : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f O → ∀ u ∈ O, DifferentiableAt ℝ f u :=
    fun hf u hu => (hf.contDiffAt (hO.mem_nhds hu)).differentiableAt (by simp)
  have hdΛ : ∀ s, ∀ u ∈ O,
      HasDerivAt (Λ s) ((1 - σ s) * deriv ρ u + σ s * deriv μ u) u := fun s u hu =>
    ((hdiff hρ u hu).hasDerivAt.add (((hdiff hμ u hu).hasDerivAt.sub
      (hdiff hρ u hu).hasDerivAt).const_mul (σ s))).congr_deriv (by ring)
  have hdΦ : ∀ s, ∀ u ∈ O,
      HasDerivAt (Φ s) ((1 - σ s) * deriv φ u + σ s * deriv ψ u) u := fun s u hu =>
    ((hdiff hφ u hu).hasDerivAt.add (((hdiff hψ u hu).hasDerivAt.sub
      (hdiff hφ u hu).hasDerivAt).const_mul (σ s))).congr_deriv (by ring)
  have hΛ' : ∀ s, ∀ u ∈ O, 0 ≤ deriv (Λ s) u := fun s u hu => by
    rw [(hdΛ s u hu).deriv]
    by_cases hI : u ∈ Ioo a b
    · nlinarith [hρ' u hu, hμ' u hI, (hσ s).1, (hσ s).2]
    · rw [deriv_eq_of_eq_off hO hu hI (hdiff hμ u hu) (hdiff hρ u hu) fun v hv hv' =>
        (heq v hv hv').2]
      linarith [hρ' u hu]
  have hpos : ∀ s, σ s ≠ 0 → ∀ u ∈ Ioo a b, 0 < deriv (Λ s) u := fun s hs u hI' => by
    have hu : u ∈ O := hI (Ioo_subset_Icc_self hI')
    rw [(hdΛ s u hu).deriv]
    nlinarith [hρ' u hu, hμ' u hI', (hσ s).1.lt_of_ne (Ne.symm hs), (hσ s).2]
  have hinj : ∀ s, ∀ u ∈ O, ∀ v ∈ O, u < v → Φ s u = Φ s v → Λ s u = Λ s v → False := by
    intro s u hu v hv huv hΦe hΛe
    by_cases hs : σ s = 0
    · simp only [Φ, Λ, hs, zero_mul, add_zero] at hΦe hΛe
      exact huv.ne (hsep u hu v hv hΦe hΛe)
    have hmono : MonotoneOn (Λ s) O := monotoneOn_of_deriv_nonneg hOconv.convex
      (fun w hw => (hdΛ s w hw).continuousAt.continuousWithinAt)
      (fun w hw => (hdΛ s w (interior_subset hw)).differentiableAt.differentiableWithinAt)
      fun w hw => hΛ' s w (interior_subset hw)
    rcases lt_or_ge (max u a) (min v b) with hlt | hge
    · have hsub : Icc (max u a) (min v b) ⊆ O :=
        (Icc_subset_Icc (le_max_right _ _) (min_le_right _ _)).trans hI
      have hst := strictMonoOn_of_deriv_pos (convex_Icc (max u a) (min v b))
        (fun w hw => (hdΛ s w (hsub hw)).continuousAt.continuousWithinAt) fun w hw => by
          rw [interior_Icc] at hw
          exact hpos s hs w ⟨(le_max_right _ _).trans_lt hw.1, hw.2.trans_le (min_le_right _ _)⟩
      exact (hΛe ▸ ((hmono hu (hsub (left_mem_Icc.2 hlt.le)) (le_max_left _ _)).trans_lt
        ((hst (left_mem_Icc.2 hlt.le) (right_mem_Icc.2 hlt.le) hlt).trans_le
          (hmono (hsub (right_mem_Icc.2 hlt.le)) hv (min_le_left _ _))))).false
    · have key : v ≤ a ∨ b ≤ u ∨ b ≤ a := by
        by_contra hcon
        simp only [not_or, not_le] at hcon
        exact (max_lt (lt_min huv hcon.2.1) (lt_min hcon.1 hcon.2.2)).not_ge hge
      have hu' : u ∉ Ioo a b := fun h => by
        rcases key with k | k | k <;> linarith [h.1, h.2]
      have hv' : v ∉ Ioo a b := fun h => by
        rcases key with k | k | k <;> linarith [h.1, h.2]
      rw [(hout s u hu hu').1, (hout s v hv hv').1] at hΦe
      rw [(hout s u hu hu').2, (hout s v hv hv').2] at hΛe
      exact huv.ne (hsep u hu v hv hΦe hΛe)
  have hσ0 : σ 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
  have hσ1 : σ 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have hσs : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hsnd : ∀ {f : ℝ → ℝ}, ContDiffOn ℝ ∞ f O →
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.2) (univ ×ˢ O) := fun hf =>
    hf.comp contDiff_snd.contDiffOn fun p hp => hp.2
  have hxinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ O, ∀ v ∈ O, Φ s u = Φ s v →
      C (Λ s u) = C (Λ s v) → u = v := by
    intro s _ u hu v hv h1 h2
    have h3 := hCi u hu v hv _ (hseg s _ _) _ (hseg s _ _) h2
    rcases lt_trichotomy u v with hlt | rfl | hgt
    exacts [(hinj s u hu v hv hlt h1 h3).elim, rfl,
      (hinj s v hv u hu hgt h1.symm h3.symm).elim]
  have hximm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc a b,
      deriv (Φ s) u ≠ 0 ∨ curveVelocity (fun r => C (Λ s r)) u ≠ 0 := by
    intro s _ u hu
    have huO := hI hu
    by_cases h0 : deriv (Λ s) u = 0
    · refine Or.inl ?_
      rw [(hdΦ s u huO).deriv]
      have hd := h0
      rw [(hdΛ s u huO).deriv] at hd
      by_cases hs : σ s = 0
      · simp only [hs, sub_zero, one_mul, zero_mul, add_zero] at hd ⊢
        exact himm u huO hd
      · have hu' : u ∉ Ioo a b := fun h => (hpos s hs u h).ne' h0
        rw [deriv_eq_of_eq_off hO huO hu' (hdiff hψ u huO) (hdiff hφ u huO)
          fun v hv hv' => (heq v hv hv').1]
        rw [deriv_eq_of_eq_off hO huO hu' (hdiff hμ u huO) (hdiff hρ u huO)
          fun v hv hv' => (heq v hv hv').2] at hd
        rw [show (1 - σ s) * deriv φ u + σ s * deriv φ u = deriv φ u by ring]
        exact himm u huO (by linarith)
    · refine Or.inr ?_
      rw [curveVelocity_comp (hC.mdifferentiableAt (by simp)) (hdΛ s u huO),
        ← (hdΛ s u huO).deriv, show deriv (Λ s) u = deriv (Λ s) u • (1 : ℝ) by simp]
      exact ne_of_eq_of_ne (map_smul _ _ _) (smul_ne_zero h0 (hC' _))
  obtain ⟨f, hf, hfO, hfout⟩ := exists_isotopic_layered hh hΘs hΘ hγ hper hγi hγ' hO
    (isCompact_Icc (a := a) (b := b)) hI hOw (φ := Φ) (x := fun s u => C (Λ s u))
    ((hsnd hφ).add (hσs.contDiffOn.mul ((hsnd hψ).sub (hsnd hφ))))
    (hC.comp_contMDiffOn ((hsnd hρ).add (hσs.contDiffOn.mul ((hsnd hμ).sub (hsnd hρ)))).contMDiffOn)
    (fun s _ => hΦδ s) (fun _ _ _ => hCt _)
    (fun s u hu hu' => by
      rw [hbase u hu, (hout s u hu fun h => hu' (Ioo_subset_Icc_self h)).1,
        (hout s u hu fun h => hu' (Ioo_subset_Icc_self h)).2])
    (fun u hu => by simp [Φ, Λ, hσ0, hbase u hu]) hxinj
    (fun s _ u hu r hr hrO he => hoff u hu r hr hrO
      (by rw [he, add_sub_cancel_left]; exact hseg s _ _) _ (hseg s _ _)) hximm
  refine ⟨f, hf, fun u hu => ?_, hfout⟩
  rw [hfO u hu]
  simp [Φ, Λ, hσ1]

end Manifold3.SeifertIsotopy.Thin
