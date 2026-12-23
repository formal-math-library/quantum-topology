/-
Critical maps of the sphere selected by a left difference quotient of the perturbed width.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.Descent
import Canon.Lemmas.Riemannian.Surgery.Width.LimitFunctionals

/-!
# A critical map from a left difference quotient

A critical map is given in the two charts by the map and its derivative, as a strong limit of
maps of the sphere, without first variation along maps of the sphere.  If all short left
difference quotients of the perturbed width along a moving parameter exceed `r`, the class has a
critical map whose energy is the width, of finite derivative `P` in the parameter, and whose time
derivative exceeds `r + κ P`.

## Main definitions

* `Riemannian.Width.IsCriticalMap`, `Riemannian.Width.limitEnergy`.

## Main results

* `Riemannian.Width.exists_critical_of_slope`.
-/

open Filter MeasureTheory Set
open scoped Topology ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The perturbed energy at a map with given derivative. -/
def limitEnergy (G : E → E →L[ℝ] E →L[ℝ] ℝ) (ε : ℝ) (f : ℂ → E) (P : ℂ → ℂ →L[ℝ] E) : ℝ :=
  ∫ z, perturbedDensity (roundDensity z) ε (pairForm (G (f z)) (derivPair (P z)) (derivPair (P z)))

/-- A critical map of the perturbed energy into `K`, given in the two charts. -/
structure IsCriticalMap (G : E → E →L[ℝ] E →L[ℝ] ℝ) (K : Set E) (ε : ℝ) (f g : ℂ → E)
    (P Q : ℂ → ℂ →L[ℝ] E) : Prop where
  /-- It is a strong limit of maps of the sphere, in both charts. -/
  exists_approx : ∃ u v : ℕ → ℂ → E,
    (∀ k, ContDiff ℝ ∞ (u k) ∧ ContDiff ℝ ∞ (v k) ∧ (∀ z, u k z ∈ K) ∧ (∀ z, v k z ∈ K) ∧
      ∀ z ≠ 0, u k z = v k z⁻¹) ∧ IsStrongLimit ε u f P ∧ IsStrongLimit ε v g Q
  /-- It maps into `K`. -/
  mem : ∀ z, f z ∈ K ∧ g z ∈ K
  /-- The halves fit together. -/
  eq_inv : ∀ z ≠ 0, f z = g z⁻¹
  /-- It has no first variation. -/
  critical : ∀ ξ, IsSphereMap ξ → ∫ z, variation G (fderiv ℝ G) (roundDensity z) ε (f z)
    (derivPair (P z)) (ξ z) (derivPair (fderiv ℝ ξ z)) = 0
  /-- It has no first variation in the chart at infinity. -/
  critical_inv : ∀ ξ, IsSphereMap ξ → ∫ z, variation G (fderiv ℝ G) (roundDensity z) ε (g z)
    (derivPair (Q z)) (ξ z) (derivPair (fderiv ℝ ξ z)) = 0

/-- **A critical map from a left difference quotient.** -/
theorem exists_critical_of_slope [FiniteDimensional ℝ E] {G : ℝ → E → E →L[ℝ] E →L[ℝ] ℝ}
    {G' : E → E →L[ℝ] E →L[ℝ] ℝ} {I : Set ℝ} {K U : Set E} {π : E → E}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hπ : ContDiffOn ℝ ∞ π U)
    (hπK : MapsTo π U K) (hπid : ∀ x ∈ K, π x = x) (hs : ∀ s x v w, G s x v w = G s x w v)
    (hpos : ∀ s x v, v ≠ 0 → 0 < G s x v v) (hG : ∀ s, Continuous (G s))
    (hjoint : ContinuousOn (fun p : ℝ × E => G p.1 p.2) (I ×ˢ univ)) (hG' : Continuous G') {t : ℝ}
    (hGt : ContDiff ℝ ∞ (G t))
    (hcontr : ∀ x ∈ U, ∀ v, G t (π x) (fderiv ℝ π x v) (fderiv ℝ π x v) ≤ G t x v v)
    (htI : t ∈ I) (hI : ∀ᶠ s in 𝓝[<] t, s ∈ I) {𝒮 : Set (ℝ → ℂ → E)}
    (h𝒮 : ∀ u ∈ 𝒮, IsSweepOut K u) (hne : 𝒮.Nonempty) {δ : ℝ} (hδ : 0 < δ)
    (hclosed : ∀ u ∈ 𝒮, ∀ u', IsSweepOut K u' → (∀ s z, dist (u s z) (u' s z) ≤ δ) → u' ∈ 𝒮)
    {ε κ r η C : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hκ : 0 < κ) (hη : 0 < η) (hC : 0 ≤ C)
    (hb : ∀ x ∈ K, ∀ v, |G' x v v| ≤ C * G t x v v)
    (htaylor : ∀ᶠ h in 𝓝[>] 0, ∀ x ∈ K, ∀ v,
      G t x v v ≤ G (t - h) x v v + h * G' x v v + C * h ^ 2 * G t x v v)
    (hslope : ∀ᶠ h in 𝓝[>] 0, perturbedWidth (G (t - h)) (1 + ε + κ * h) 𝒮 + r * h ≤
      perturbedWidth (G t) (1 + ε) 𝒮) :
    ∃ (f g : ℂ → E) (P Q : ℂ → ℂ →L[ℝ] E), IsCriticalMap (G t) K ε f g P Q ∧
      limitEnergy (G t) ε f P = perturbedWidth (G t) (1 + ε) 𝒮 ∧
      Integrable (entropyDensity (G t) ε f P) ∧ 0 ≤ limitEntropy (G t) ε f P ∧
      r ≤ limitTimeDeriv (G t) G' ε f P - κ * limitEntropy (G t) ε f P + 2 * η ∧
      limitTimeDeriv (G t) G' ε f P ≤
        C * ((1 + ε) * perturbedWidth (G t) (1 + ε) 𝒮 + ε / 2 * ∫ z, roundDensity z) := by
  have hp : ∀ s x v, 0 ≤ G s x v v := fun s x v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · exact (hpos s x v hv).le
  obtain ⟨Λ, hsel⟩ := exists_selected_sweepOut h𝒮 hne hs hp hG hG' (a := 1 + ε) (by linarith)
    (by linarith) hκ hη hC hb htaylor hslope
  obtain ⟨h, w, hh, hw, hE, hcrit⟩ := exists_almost_critical_slices hK hU hKU hπ hπK hπid hGt
    (hs t) (hpos t) hcontr hε.le hε1 h𝒮 hδ hclosed hη
    (Q := fun h u => r - 2 * η ≤
      perturbedTimeDeriv (G t) G' (1 + ε) u - κ * perturbedEntropy (G (t - h)) (1 + ε) u) hsel
  obtain ⟨Λ₀, hΛ₀⟩ : ∃ Λ₀, ∀ k, perturbedEnergy (G t) (1 + ε) (w k) ≤ Λ₀ := by
    obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto _ hE).bddAbove
    exact ⟨B, fun k => hB ⟨k, rfl⟩⟩
  obtain ⟨φ, hφ, v, f, g, P, Q, hv, hfg, hinv, hSP, hSQ, hc1, hc2, hlim⟩ :=
    exists_critical_limit hK hGt (hs t) (hpos t) hε hε1 (fun k => (hw k).1) (fun k => (hw k).2.1)
      hΛ₀ hcrit
  obtain ⟨c, L, hB⟩ := exists_isBoundedForm isOpen_univ hK (subset_univ K)
    (hGt.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn (fun x _ => hs t x) fun x _ => hpos t x
  have hγ : limitEnergy (G t) ε f P = perturbedWidth (G t) (1 + ε) 𝒮 :=
    tendsto_nhds_unique hlim (hE.comp hφ.tendsto_atTop)
  have hD := hSP.tendsto_perturbedTimeDeriv hB hK.isClosed hε.le hε1 (hG t) hG' hC hb
    (fun k => (hw (φ k)).1.1.of_le (by simp)) (fun k => (hw (φ k)).2.1)
  have hupper : limitTimeDeriv (G t) G' ε f P ≤
      C * ((1 + ε) * perturbedWidth (G t) (1 + ε) 𝒮 + ε / 2 * ∫ z, roundDensity z) := by
    refine le_of_tendsto_of_tendsto' hD
      ((((hE.comp hφ.tendsto_atTop).const_mul (1 + ε)).add_const _).const_mul C) fun k => ?_
    have := ((hw (φ k)).1.perturbedTimeDeriv_le (hs t) (hp t) (hG t) hG'
      (show (1 : ℝ) ≤ 1 + ε by linarith) hC fun z => hb _ ((hw (φ k)).2.1 z)).2
    rw [add_sub_cancel_left] at this
    exact this
  have key : ∀ ζ > 0, Integrable (entropyDensity (G t) ε f P) ∧ limitEntropy (G t) ε f P ≤
      (limitTimeDeriv (G t) G' ε f P + ζ - r + 2 * η) / κ := by
    intro ζ hζ
    have ht : Tendsto (fun k => t - h (φ k)) atTop (𝓝[<] t) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · simpa using tendsto_const_nhds.sub
          ((tendsto_nhdsWithin_iff.1 hh).1.comp hφ.tendsto_atTop)
      · filter_upwards [hφ.tendsto_atTop.eventually (tendsto_nhdsWithin_iff.1 hh).2] with k hk
        exact sub_lt_self t (show (0 : ℝ) < h (φ k) from hk)
    obtain ⟨m, hm⟩ := eventually_atTop.1
      ((hD.eventually (eventually_le_nhds (lt_add_of_pos_right _ hζ))).and (ht.eventually hI))
    have hS := hSP.comp (φ := fun k => k + m) fun a b hab => Nat.add_lt_add_right hab m
    refine hS.limitEntropy_le hε.le (Gk := fun k => G (t - h (φ (k + m)))) (fun k => hG _)
      (fun k => hp _) (fun k => hs _) (hp t) (fun z => ?_) (fun k => (hw _).1) fun k => ?_
    · have hpt : Tendsto (fun k => ((t - h (φ (k + m))), w (φ (k + m)) z)) atTop
          (𝓝[I ×ˢ univ] (t, f z)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun k => ⟨(hm _ (Nat.le_add_left m k)).2, mem_univ _⟩)
        exact ((ht.mono_right nhdsWithin_le_nhds).comp (tendsto_add_atTop_nat m)).prodMk_nhds
          ((hSP.tendstoUniformly.tendsto_at z).comp (tendsto_add_atTop_nat m))
      exact (hjoint (t, f z) ⟨htI, mem_univ _⟩).tendsto.comp hpt
    · rw [le_div_iff₀ hκ]
      have h1 := (hw (φ (k + m))).2.2
      have h2 := (hm (k + m) (Nat.le_add_left m k)).1
      simp only [Function.comp_apply] at h2 ⊢
      linarith
  have hnn : 0 ≤ limitEntropy (G t) ε f P := integral_nonneg fun z =>
    mul_nonneg (roundDensity_pos z).le (perturbDeriv_nonneg (div_nonneg (div_nonneg
      (add_nonneg (hp t _ _) (hp t _ _)) two_pos.le) (roundDensity_pos z).le))
  refine ⟨f, g, P, Q, ⟨⟨fun k => w (φ k), v, fun k => ⟨(hw (φ k)).1.1, (hv k).1, (hw (φ k)).2.1,
    (hv k).2.1, (hv k).2.2⟩, hSP, hSQ⟩, hfg, hinv, hc1, hc2⟩, hγ, (key 1 one_pos).1, hnn,
    ?_, hupper⟩
  refine le_of_forall_pos_le_add fun ζ hζ => ?_
  have := (key ζ hζ).2
  rw [le_div_iff₀ hκ] at this
  linarith

end Riemannian.Width
