/-
Gradings along rescaled transport for a potential.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.FibreManifold
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.Continuation
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Ends
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.LinkGradings
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.TransportPath
import Canon.Lemmas.SymplecticKhovanov.Potential.Extension

/-!
# Gradings along rescaled transport for a potential

A compact submanifold of a fibre of the slice that is exact for a potential is Lagrangian for its
form, and has a grading if it is a product of spheres.  Rescaled transport moves it through such
submanifolds, and the grading continues along it.

## Main results

* `KahlerPotential.isCompactExactLagrangian_of_isPotentialPath`
* `KahlerPotential.exists_isGrading_of_isPotentialPath`
* `KahlerPotential.exists_transportedGrading`
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function Set SeidelSmith SeidelSmith.Transport
open FurtherProofs.SeidelSmith SymplecticKhovanov
open scoped ContDiff

noncomputable section

namespace KahlerPotential

variable {n : ℕ} {α : ℝ} {φ : ℕ → ℂ → ℝ} {γ : ℝ → Fin (2 * n) → ℂ} {μ : Fin (2 * n) → ℂ}
  {L : Set (Slice n)} {a : Slice n → ℝ} {c σ : ℝ} {U : Slice n → ℝ → Slice n}

section Lagrangian

variable (hφ : IsSlicePotential n α φ) (hn : 1 ≤ n) (hμ : Injective μ)
  (hL : IsPotentialPath (2 * n) (fun _ => fibre n μ) (fun _ => slicePotential n φ) L fun _ => id)
include hφ hn hμ hL

omit hn hμ in
/-- The form of the potential vanishes on submanifolds that are exact for it. -/
theorem kahlerForm_eq_zero_of_isPotentialPath {y v w : Slice n} (hy : y ∈ L) (hv : v ∈ tangent L y)
    (hw : w ∈ tangent L y) : kahlerForm (slicePotential n φ) y v w = 0 := by
  obtain ⟨k, hk, he⟩ := hL.exact
  have h1 := fderiv_fderiv_symm_of_exact hL.isSubmanifold contDiff_id
    hφ.isKahlerPotential.contDiff (hk.comp (contDiff_prodMk_right 0))
    (he 0 (left_mem_Icc.2 zero_le_one)) hy hv hw
  rw [kahlerForm_eq (contDiff_infty.1 hφ.isKahlerPotential.contDiff 2), sub_eq_zero]
  simpa using h1.symm

/-- **Compact submanifolds that are exact for the potential are Lagrangian.** -/
theorem isCompactExactLagrangian_of_isPotentialPath :
    KahlerPotential.IsCompactExactLagrangian (slicePotential n φ) (fibre n μ) L where
  isSymplecticSubmanifold := by
    have hY := isRegularFibre_fibre hn hμ
    refine ⟨inferInstance, hφ.isKahlerPotential.contDiff,
      hY.isSymplecticSubmanifold.exists_isSubmanifold, fun y hy v hv h0 => ?_⟩
    by_contra hne
    refine (hφ.isKahlerPotential.pos y v hne).ne' (h0 _ ?_)
    obtain ⟨-, h1⟩ := mem_tangent_fibre_iff hn hμ hy
    rw [h1] at hv ⊢
    rw [map_smul, hv, smul_zero]
  subset := hL.mapsTo 0 (left_mem_Icc.2 zero_le_one)
  isCompact := hL.isCompact
  exists_isSubmanifold := ⟨2 * n, hL.isSubmanifold, fun y hy =>
    (isRegularFibre_fibre hn hμ).finrank_tangent (finrank_slice_eq_add n)
      (hL.mapsTo 0 (left_mem_Icc.2 zero_le_one) hy)⟩
  kahlerForm_eq_zero y hy v hv w hw := kahlerForm_eq_zero_of_isPotentialPath hφ hL hy hv hw
  exists_primitive := by
    obtain ⟨k, hk, he⟩ := hL.exact
    refine ⟨k 0, hk.comp (contDiff_prodMk_right 0), fun y hy v hv => ?_⟩
    have h1 := he 0 (left_mem_Icc.2 zero_le_one) y hy v hv
    rw [fderiv_id] at h1
    exact h1.symm

/-- **Products of spheres have gradings.** -/
theorem exists_isGrading_of_isPotentialPath (hS : IsSpherePower n L) :
    ∃ a, IsGrading (fibreVolume n) L a := by
  obtain ⟨hsc, hlp⟩ := simplyConnected_of_isSpherePower hS
  have hLY : L ⊆ fibre n μ := hL.mapsTo 0 (left_mem_Icc.2 zero_le_one)
  have hT : ∀ y, tangent L y ≤ tangent (fibre n μ) y := fun y =>
    Submodule.span_mono (tangentConeAt_mono hLY)
  have hΦ := hφ.isKahlerPotential
  refine FurtherTheory.SymplecticKhovanov.exists_isGrading hL.isSubmanifold
    ((isVolumeFormOn_fibre hn hμ).1.mono fun p hp => ⟨hLY hp.1, fun i => hT _ (hp.2 i)⟩)
    fun y hy v hv hvT => ?_
  have hy' : y ∈ level (fibreEquation n) μ := by
    rw [level_fibreEquation hn]
    exact hLY hy
  refine (isVolumeFamily_fibreEquation hn).ne_zero_of_symm hμ hy' (fun i => ?_)
    (fun v _ hv => hφ.levi_pos y hv) hv fun i j => ?_
  · rw [← (isTameFamily_fibreEquation hn).mem_tangent_iff hμ hy', level_fibreEquation hn]
    exact hT y (hvT i)
  · have h1 := kahlerForm_eq_zero_of_isPotentialPath hφ hL hy (hvT j) (hvT i)
    rwa [kahlerForm_eq (contDiff_infty.1 hΦ.contDiff 2), sub_eq_zero] at h1

end Lagrangian

/-- **Gradings continue** along paths of submanifolds of the fibres that are exact for a
potential. -/
theorem exists_isGradedPotentialPath (hφ : IsSlicePotential n α φ) (hn : 1 ≤ n)
    (hγ : Continuous γ) (hi : ∀ s ∈ Icc (0 : ℝ) 1, Injective (γ s)) {f : ℝ → Slice n → Slice n}
    (hf : IsPotentialPath (2 * n) (fun r => fibre n (γ r)) (fun _ => slicePotential n φ) L f)
    (ha : IsGrading (fibreVolume n) L a) :
    ∃ θ, IsGradedPotentialPath (fibreVolume n) (fun r => fibre n (γ r))
      (fun _ => slicePotential n φ) L f θ ∧ ∀ y ∈ L, θ y 0 = a y := by
  obtain ⟨Ψ, hΨ, hf'⟩ := IsPotentialPath.exists_isPotentialFamily
    (contDiff_fibreEquation n).continuous hγ (Φ := fun _ => slicePotential n φ)
    (hφ.isKahlerPotential.contDiff.comp contDiff_snd) (fun _ _ => hφ.levi_pos)
    (by simpa only [level_fibreEquation hn] using hf)
  obtain ⟨θ, hθ, h0⟩ := hf'.exists_isGradedPotentialPath (isTameFamily_fibreEquation hn)
    (isVolumeFamily_fibreEquation hn) hi hΨ ha
  exact ⟨θ, { hf with
    continuousOn := hθ.continuousOn
    hasSquaredPhase := hθ.hasSquaredPhase }, h0⟩

/-- **Gradings along rescaled transport.** -/
theorem exists_transportedGrading (hφ : IsSlicePotential n α φ) (hn : 1 ≤ n)
    (hγ : ContDiff ℝ ∞ γ) (hi : ∀ s ∈ Icc (0 : ℝ) 1, Injective (γ s))
    (hU : IsRescaledTransport (slicePotential n φ) (fun s => fibre n (γ s)) c σ U)
    (hc : ∀ y ∈ L, slicePotential n φ y ≤ c)
    (hL : IsPotentialPath (2 * n) (fun _ => fibre n (γ 0)) (fun _ => slicePotential n φ) L
      fun _ => id) (ha : IsGrading (fibreVolume n) L a) :
    ∃ (Θ : Slice n → ℝ → ℝ) (a' : Slice n → ℝ),
      ContinuousOn (uncurry Θ) (L ×ˢ Icc 0 (1 + σ)) ∧ (∀ y ∈ L, Θ y 0 = a y) ∧
      (∀ y ∈ L, ∀ s ∈ Icc 0 (1 + σ), HasSquaredPhase (fibreVolume n (U y s))
        (tangent ((fun x => U x s) '' L) (U y s)) (Circle.exp (2 * Real.pi * Θ y s))) ∧
      (∀ y ∈ L, a' (U y (1 + σ)) = Θ y (1 + σ)) ∧
      IsGrading (fibreVolume n) ((fun x => U x (1 + σ)) '' L) a' ∧
      IsPotentialPath (2 * n) (fun _ => fibre n (γ 1)) (fun _ => slicePotential n φ)
        ((fun x => U x (1 + σ)) '' L) fun _ => id := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hσ := hU.rescaling_pos
  obtain ⟨f, g, hf, hg, hfg⟩ : ∃ f g,
      IsPotentialPath (2 * n) (fun r => fibre n (γ r)) (fun _ => slicePotential n φ) L f ∧
      IsPotentialPath (2 * n) (fun _ => fibre n (γ 1)) (fun _ => slicePotential n φ) (f 1 '' L) g ∧
      ∀ y ∈ L, ∀ r ∈ Icc (0 : ℝ) 1, f r y = U y r ∧ g r (f 1 y) = U y (1 + σ * r) := by
    simp only [← level_fibreEquation hn] at hU hL ⊢
    exact hU.exists_isPotentialPath (isTameFamily_fibreEquation hn) hγ hi hφ.isCompact_sublevel hL
      hc
  have hf1 : ∀ y ∈ L, invFunOn (f 1) L (f 1 y) = y := (hf.injOn 1 h1).leftInvOn_invFunOn
  obtain ⟨θ, hθ, hθ0⟩ := exists_isGradedPotentialPath hφ hn hγ.continuous hi hf ha
  obtain ⟨ξ, hξ, hξ0⟩ := exists_isGradedPotentialPath hφ hn continuous_const
    (fun _ _ => hi 1 h1) hg (hθ.isGrading (a' := fun z => θ (invFunOn (f 1) L z) 1) fun y hy => by
      rw [hf1 y hy])
  have hm : ∀ s ∈ Icc 1 (1 + σ), (s - 1) / σ ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨div_nonneg (by linarith [hs.1]) hσ.le, (div_le_one hσ).2 (by linarith [hs.2])⟩
  have hg2 : ∀ s ∈ Icc 1 (1 + σ), ∀ y ∈ L, g ((s - 1) / σ) (f 1 y) = U y s := fun s hs y hy => by
    rw [(hfg y hy _ (hm s hs)).2, mul_div_cancel₀ _ hσ.ne', add_sub_cancel]
  have hg1 : ∀ y ∈ L, g 1 (f 1 y) = U y (1 + σ) := fun y hy => by
    rw [(hfg y hy 1 h1).2, mul_one]
  -- the two parts of the grading
  let Θ : Slice n → ℝ → ℝ := fun y s => if s ≤ 1 then θ y s else ξ (f 1 y) ((s - 1) / σ)
  have hΘ1 : ∀ y, ∀ s ≤ 1, Θ y s = θ y s := fun y s hs => if_pos hs
  have hΘ2 : ∀ y ∈ L, ∀ s, 1 ≤ s → Θ y s = ξ (f 1 y) ((s - 1) / σ) := fun y hy s hs => by
    rcases hs.eq_or_lt with rfl | h
    · rw [hΘ1 y 1 le_rfl, sub_self, zero_div, hξ0 _ (mem_image_of_mem _ hy), hf1 y hy]
    · exact if_neg h.not_ge
  have himg : g 1 '' (f 1 '' L) = (fun x => U x (1 + σ)) '' L := by
    rw [image_image]
    exact image_congr hg1
  have ha' : ∀ z ∈ f 1 '' L, ξ (invFunOn (g 1) (f 1 '' L) (g 1 z)) 1 = ξ z 1 := fun z hz => by
    rw [(hg.injOn 1 h1).leftInvOn_invFunOn hz]
  refine ⟨Θ, fun z => ξ (invFunOn (g 1) (f 1 '' L) z) 1, ?_, fun y hy => ?_, fun y hy s hs => ?_,
    fun y hy => ?_, himg ▸ hξ.isGrading ha', himg ▸ hg.member h1⟩
  · rw [← Icc_union_Icc_eq_Icc zero_le_one (by linarith : (1 : ℝ) ≤ 1 + σ), prod_union]
    have hLc := hL.isCompact.isClosed
    refine (hθ.continuousOn.congr fun p hp => hΘ1 _ _ hp.2.2).union_of_isClosed ?_
      (hLc.prod isClosed_Icc) (hLc.prod isClosed_Icc)
    have hf1c : Continuous (f 1) := (hf.contDiff.comp (contDiff_prodMk_right 1)).continuous
    exact (hξ.continuousOn.comp (f := fun p : Slice n × ℝ => (f 1 p.1, (p.2 - 1) / σ))
      (by fun_prop) fun p hp => ⟨mem_image_of_mem _ hp.1, hm _ hp.2⟩).congr fun p hp =>
        hΘ2 _ hp.1 _ hp.2.1
  · rw [hΘ1 y 0 zero_le_one, hθ0 y hy]
  · rcases le_total s 1 with h | h
    · have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, h⟩
      have h2 := hθ.hasSquaredPhase y hy s hs'
      rwa [image_congr fun x hx => (hfg x hx s hs').1, (hfg y hy s hs').1, ← hΘ1 y s h] at h2
    · have hs' : s ∈ Icc 1 (1 + σ) := ⟨h, hs.2⟩
      have h2 := hξ.hasSquaredPhase _ (mem_image_of_mem _ hy) _ (hm s hs')
      rwa [image_image, image_congr (hg2 s hs'), hg2 s hs' y hy, ← hΘ2 y hy s h] at h2
  · rw [hΘ2 y hy _ (by linarith), add_sub_cancel_left, div_self hσ.ne', ← hg1 y hy]
    exact ha' _ (mem_image_of_mem _ hy)

end KahlerPotential
