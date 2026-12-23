/-
The loop of a one-form on the wrong quadrant.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.CornerPrimitive

/-!
# The loop of a one-form

For a one-form mild at the corner the loop is a closed function: constant along the widths at the
centres, where it tends to zero, and along the segments to the centres.  So it vanishes on the
wrong quadrant, and zero joins the ends of the band.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.loopIntegral_eq_zero_of_one`
* `QuantisationTheory.BVBFV.SeamRegularisation.isLoopCorrection_zero`
-/

open Set Filter Function Manifold MeasureTheory Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.SeamRegularisation

/-- Along a line a closed function has derivative zero. -/
theorem hasDerivAt_zero_of_extDeriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {θ : F → F [⋀^Fin 0]→L[ℝ] ℝ} {γ : ℝ → F} {γ' : F} {τ : ℝ}
    (hθ : DifferentiableAt ℝ θ (γ τ)) (hd : _root_.extDeriv θ (γ τ) = 0)
    (hγ : HasDerivAt γ γ' τ) : HasDerivAt (fun s => θ (γ s) 0) 0 τ := by
  have h1 : fderiv ℝ (fun x => θ x 0) (γ τ) γ' = 0 := by
    have h2 := congrArg (fun A : F [⋀^Fin 1]→L[ℝ] ℝ => A fun _ => γ') hd
    rw [_root_.extDeriv_apply hθ] at h2
    simpa [Subsingleton.elim (Fin.removeNth (α := fun _ => F) (0 : Fin 1) fun _ => γ') 0] using h2
  have h := ((ContinuousAlternatingMap.apply ℝ F ℝ (0 : Fin 0 → F)).hasFDerivAt.comp (γ τ)
    hθ.hasFDerivAt).differentiableAt.hasFDerivAt.comp_hasDerivAt τ hγ
  exact h1 ▸ h

variable {k N : ℕ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin k)) S]
  [IsManifold (𝓡 k) ∞ S] [T2Space S] {δ : ℝ}
  {Φ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (0 + 1)]→L[ℝ] ℝ}
  {ι : S → EuclideanSpace ℝ (Fin N)} {r : EuclideanSpace ℝ (Fin N) → S}
  {U₀ : Set (EuclideanSpace ℝ (Fin N))}
  {A : Set (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))}

/-- At the centres the loop of a one-form vanishes. -/
theorem centredLoop_eq_zero_of_one (hΦ : IsClosedOffCorner δ Φ) (hU₀ : IsOpen U₀)
    (hr : ContMDiffOn (𝓡 N) (𝓡 k) ∞ r U₀) (hAU : A ⊆ U₀ ×ˢ U₀) (hA : MeasurableSet A)
    (hmild : IsMildCorner r A δ Φ) {y : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N)}
    (hy : y ∈ interior A) {w : ℝ} (hw : w ∈ Ioo 0 (δ / 10)) : centredLoop r Φ (y, w) 0 = 0 := by
  obtain ⟨C, hC, hloop⟩ := exists_norm_centredLoop_le hΦ hU₀ hr
  obtain ⟨hs, hd⟩ := centredLoop_properties hΦ hU₀ hr
  have hopen : IsOpen ((U₀ ×ˢ U₀) ×ˢ Ioo 0 (δ / 10)) := (hU₀.prod hU₀).prod isOpen_Ioo
  have hconst : ∀ x ∈ U₀ ×ˢ U₀, ∀ v ∈ Ioo 0 (δ / 10),
      centredLoop r Φ (x, v) 0 = centredLoop r Φ (x, w) 0 := by
    intro x hx v hv
    have hd' : ∀ s ∈ Ioo 0 (δ / 10), HasDerivAt (fun s => centredLoop r Φ (x, s) 0) 0 s :=
      fun s hs' => hasDerivAt_zero_of_extDeriv (γ := fun s => (x, s))
        ((hs.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds ⟨hx, hs'⟩))
        (hd _ ⟨hx, hs'⟩) ((hasDerivAt_const s x).prodMk (hasDerivAt_id s))
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs' => (hd' s hs').differentiableAt.differentiableWithinAt)
      (fun s hs' => (hd' s hs').deriv) hv hw
  have hae : (fun x => centredLoop r Φ (x, w) 0) =ᵐ[(volume.prod volume).restrict (interior A)]
      fun _ => (0 : ℝ) := by
    refine Eventually.filter_mono (ae_mono (Measure.restrict_mono interior_subset le_rfl)) ?_
    filter_upwards [hmild.tendsto_zero, self_mem_ae_restrict hA] with x hx hxA
    refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _))
    rw [zero_add]
    obtain ⟨v, hv, hvw⟩ := ((hx (ε / (C + 1)) (by positivity)).and
      (Ioo_mem_nhdsGT (show (0 : ℝ) < δ / 10 from hw.1.trans hw.2))).exists
    rw [← hconst x (hAU hxA) v hvw, ← Real.norm_eq_abs]
    refine ((ContinuousAlternatingMap.le_opNorm _ _).trans ?_)
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    refine (hloop x (hAU hxA) v hvw _ (by positivity) hv).trans ?_
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  exact Measure.eqOn_open_of_ae_eq hae isOpen_interior
    ((ContinuousAlternatingMap.apply ℝ _ ℝ (0 : Fin 0 → _)).continuous.comp_continuousOn
      (hs.continuousOn.comp (continuousOn_id.prodMk continuousOn_const) fun x hx =>
        ⟨hAU (interior_subset hx), hw⟩)) continuousOn_const hy

/-- **The loop of a one-form vanishes** on the wrong quadrant at small widths. -/
theorem loopIntegral_eq_zero_of_one (hΦ : IsClosedOffCorner δ Φ) (hU₀ : IsOpen U₀)
    (hr : ContMDiffOn (𝓡 N) (𝓡 k) ∞ r U₀) (hrι : ∀ s, r (ι s) = s) (hAU : A ⊆ U₀ ×ˢ U₀)
    (hA : MeasurableSet A) (hιA : range (Prod.map ι ι) ⊆ interior A)
    (hmild : IsMildCorner r A δ Φ) {z : (S × S) × (ℝ × ℝ × ℝ)} (hz : z.2 ∈ heightDomain δ)
    (hw : z.2.2.2 < δ / 10) (ha : 4 * z.2.2.2 < z.2.1) (hb : z.2.2.1 < -(4 * z.2.2.2)) :
    loopIntegral Φ z = 0 := by
  obtain ⟨hs₁, hd₁⟩ := routeSecondFirst_properties hΦ
  obtain ⟨hs₂, hd₂⟩ := routeFirstSecond_properties hΦ
  set W := {z : (S × S) × (ℝ × ℝ × ℝ) |
    z.2 ∈ heightDomain δ ∧ z.2.2.2 < |z.2.1| ∧ z.2.2.2 < |z.2.2.1|}
  have hW : IsOpen W := by
    show IsOpen ({z : (S × S) × (ℝ × ℝ × ℝ) | z.2 ∈ heightDomain δ} ∩
      ({z | z.2.2.2 < |z.2.1|} ∩ {z | z.2.2.2 < |z.2.2.1|}))
    exact ((isOpen_heightDomain δ).preimage continuous_snd).inter
      ((isOpen_lt (by fun_prop) (by fun_prop)).inter (isOpen_lt (by fun_prop) (by fun_prop)))
  have h₁ := hs₁.mono (V := W) fun z hz => ⟨hz.1, hz.2.1⟩
  have h₂ := hs₂.mono (V := W) fun z hz => ⟨hz.1, hz.2.2⟩
  have hls : IsSmoothFormOn (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) W (loopIntegral Φ) := by
    rw [loopIntegral]
    exact h₁.sub h₂
  set σ : ℝ → (S × S) × (ℝ × ℝ × ℝ) := fun τ => (z.1, contraction (z.2, τ)) with hσ
  have hσs : ∀ τ, ContMDiffAt 𝓘(ℝ) (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) ∞ σ τ := fun τ =>
    contMDiffAt_const.prodMk
      ((contDiff_contraction.comp (contDiff_const.prodMk contDiff_id)).contMDiff τ)
  have hσW : MapsTo σ univ W := fun τ _ => contraction_mem hz hw ha hb τ
  set g : ℝ → ℝ [⋀^Fin 0]→L[ℝ] ℝ :=
    Manifold.pullback 𝓘(ℝ) (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) σ (loopIntegral Φ)
  have hgs : ContDiffOn ℝ ∞ g univ := contDiffOn_of_isSmoothFormOn
    (hls.pullback isOpen_univ (fun τ _ => hσs τ) hσW)
  have hgd : ∀ τ, _root_.extDeriv g τ = 0 := fun τ => by
    refine (congrFun (Manifold.extDeriv_self g) τ).symm.trans ?_
    refine (hls.extDeriv_pullback isOpen_univ (fun τ _ => hσs τ) hσW (mem_univ τ)).trans ?_
    refine ContinuousAlternatingMap.ext fun v => ?_
    have hm := hσW (mem_univ τ)
    rw [Manifold.pullback_apply, show Manifold.extDeriv _ (loopIntegral Φ) (σ τ) = 0 by
      rw [loopIntegral, h₁.extDeriv_sub h₂ hm, hd₁ _ hm.1 hm.2.1, hd₂ _ hm.1 hm.2.2, sub_self]]
    rfl
  have hdiff : ∀ τ, HasDerivAt (fun s => g s 0) 0 τ := fun τ =>
    hasDerivAt_zero_of_extDeriv ((contDiffOn_univ.1 hgs).differentiable (by simp) τ) (hgd τ)
      (hasDerivAt_id τ)
  have hconst : g 1 0 = g 0 0 := is_const_of_deriv_eq_zero (fun τ => (hdiff τ).differentiableAt)
    (fun τ => (hdiff τ).deriv) 1 0
  have hcentre : loopIntegral Φ (σ 0) 0 = 0 := by
    have h := centredLoop_eq_zero_of_one hΦ hU₀ hr hAU hA hmild
      (y := (ι z.1.1, ι z.1.2)) (hιA ⟨z.1, rfl⟩) ⟨hz.2.2.1, hw⟩
    rw [show σ 0 = centreLift r ((ι z.1.1, ι z.1.2), z.2.2.2) from
      Prod.ext (Prod.ext (hrι _).symm (hrι _).symm)
        (by simp [hσ, contraction, centreLift, centreHeights])]
    refine Eq.trans ?_ h
    refine ((Manifold.pullback_apply _ _ _ _).trans ?_).symm
    exact congrArg _ (funext fun i => i.elim0)
  have e1 : σ 1 = z := Prod.ext rfl (by simp [hσ, contraction])
  have hv : ∀ τ, g τ 0 = loopIntegral Φ (σ τ) 0 := fun τ =>
    (Manifold.pullback_apply _ _ _ _).trans (congrArg _ (funext fun i => i.elim0))
  rw [hv, hv, hcentre, e1] at hconst
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [show v = 0 from funext fun i => i.elim0, hconst]
  rfl

/-- **For a one-form zero joins the ends of the band.** -/
theorem isLoopCorrection_zero (hΦ : IsClosedOffCorner δ Φ) (hU₀ : IsOpen U₀)
    (hr : ContMDiffOn (𝓡 N) (𝓡 k) ∞ r U₀) (hrι : ∀ s, r (ι s) = s) (hAU : A ⊆ U₀ ×ˢ U₀)
    (hA : MeasurableSet A) (hιA : range (Prod.map ι ι) ⊆ interior A)
    (hmild : IsMildCorner r A δ Φ) {δ' : ℝ} (hδ' : δ' ≤ δ * (4 / 5)) :
    IsLoopCorrection δ' Φ 0 := by
  refine ⟨isSmoothFormOn_zero, fun z hz => ?_, fun z hz _ _ => (?_ : _ = _).symm,
    fun z hz _ _ => rfl⟩
  · have h := congrFun (Manifold.extDeriv_smul
      (I := ((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) 0
      (0 : (x : (S × S) × (ℝ × ℝ × ℝ)) →
        TangentSpace (((𝓡 k).prod (𝓡 k)).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) x [⋀^Fin 0]→L[ℝ] ℝ)) z
    simpa using h
  · obtain ⟨⟨h1, h2, h3, h4⟩, ha, hb⟩ := hz
    exact loopIntegral_eq_zero_of_one hΦ hU₀ hr hrι hAU hA hιA hmild
      ⟨by linarith, by linarith, h3, by linarith⟩ (by linarith) ha hb

end QuantisationTheory.BVBFV.SeamRegularisation
