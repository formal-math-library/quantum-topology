import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Matching.Isotopy
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.LinkPath
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Basic
import Canon.Lemmas.SymplecticKhovanov.Potential.Fibres

/-!
# Potentials on a slice and on the next larger one

A potential on a slice restricts to the smaller slice, up to a constant.  So paths of submanifolds
of the smaller slice that are exact for the potentials are such in the larger one.  On the double
loci through which the Lagrangians of matchings are carried, the critical points of the potential
are bounded.

## Main results

* `SymplecticKhovanov.IsSlicePotential.isKahlerPotential`
* `SymplecticKhovanov.IsSlicePotential.exists_norm_le_lociPath`
* `SymplecticKhovanov.exists_isPotentialPath_extendByZero`
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function Set SeidelSmith SeidelSmith.Transport
  FurtherProofs.SeidelSmith
open scoped ContDiff

namespace SymplecticKhovanov

variable {n : ℕ} {α : ℝ}

section Potential

variable {φ : ℕ → ℂ → ℝ}

/-- A potential of a slice is one of the smaller slice. -/
theorem IsSlicePotential.of_succ (h : IsSlicePotential (n + 1) α φ) : IsSlicePotential n α φ where
  lt_exponent := (by exact_mod_cast n.lt_succ_self : (n : ℝ) < (n + 1 : ℕ)).trans h.lt_exponent
  contDiff i hi := h.contDiff i (hi.trans n.lt_succ_self)
  hasCompactSupport i hi := h.hasCompactSupport i (hi.trans n.lt_succ_self)
  laplacian_pos i hi := h.laplacian_pos i (hi.trans n.lt_succ_self)

/-- A potential of the slice is a Kähler potential. -/
theorem IsSlicePotential.isKahlerPotential (h : IsSlicePotential n α φ) :
    KahlerPotential.IsKahlerPotential (slicePotential n φ) where
  contDiff := h.contDiff_slicePotential
  pos y v hv := by
    rw [KahlerPotential.kahlerForm_self_smul_I (contDiff_infty.1 h.contDiff_slicePotential 2)]
    exact h.levi_pos y hv

/-- **The critical points of the potential on the loci of a matching are bounded.** -/
theorem IsSlicePotential.exists_norm_le_lociPath (h : IsSlicePotential (n + 1) α φ)
    {δ : Fin (n + 1) → ℝ → ℂ} (hδ : IsCrossinglessMatching δ) :
    ∃ R : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ lociPath δ s,
      (∀ w ∈ tangent (lociPath δ s) y, fderiv ℝ (slicePotential (n + 1) φ) y w = 0) → ‖y‖ ≤ R := by
  have hp : ∀ s, lociPath δ s = doubleLocus n (lociParameter δ s).1 (lociParameter δ s).2 :=
    fun s => rfl
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨0, fun s _ y hy _ => ?_⟩
    have h1 : (lociParameter δ s).1 = 0 := by simpa using sum_lociParameter δ s
    rw [hp, h1, ← image_extendByZero_fibre (by simp)] at hy
    obtain ⟨z, -, rfl⟩ := hy
    rw [Subsingleton.elim z 0]
    exact (norm_eq_zero.2 (map_zero (extension 0))).le
  · obtain ⟨ε, hε⟩ := exists_isMatchingFamily hδ
    have hβ : ContDiff ℝ ∞ (lociParameter δ) :=
      hε.contDiff_lociParameter.comp (contDiff_prodMk_right 0)
    obtain ⟨R, hR⟩ := h.exists_norm_le_locusEquation
      ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image hβ.continuous)
    refine ⟨R, fun s hs y hy hc => ?_⟩
    have hl : level (locusEquation n) (lociParameter δ s) = lociPath δ s := Set.ext fun y => by
      have h1 := mem_doubleLocus_iff_locusEquation (lociParameter δ s) y
      rw [locusMean, sum_lociParameter, zero_div] at h1
      simp only [sub_zero] at h1
      exact h1.symm
    rw [← hl] at hy hc
    exact hR _ (mem_image_of_mem _ hs) y hy fun v hv =>
      hc v (((isTameFamily_locusEquation hn).mem_tangent_iff (injective_lociParameter hδ s)
        hy v).2 hv)

end Potential

/-- **Paths of exact submanifolds of the smaller slice are such in the larger one.** -/
theorem exists_isPotentialPath_extendByZero {φ : ℝ → ℕ → ℂ → ℝ} {d : ℕ} {F : ℝ → Set (Slice n)}
    {L : Set (Slice n)} {f : ℝ → Slice n → Slice n}
    (h : ∀ r ∈ Icc (0 : ℝ) 1, Differentiable ℝ (slicePotential (n + 1) (φ r)))
    (hf : IsPotentialPath d F (fun r => slicePotential n (φ r)) L f) :
    ∃ g, IsPotentialPath d (fun r => extendByZero n '' F r)
        (fun r => slicePotential (n + 1) (φ r)) (extendByZero n '' L) g ∧
      ∀ r, ∀ y ∈ L, g r (extendByZero n y) = extendByZero n (f r y) := by
  let ι := (LinearMap.toContinuousLinearMap (extension n)).restrictScalars ℝ
  have hι : ∀ y, HasFDerivAt (extendByZero n) ι y := fun y => ι.hasFDerivAt
  have hinj : Injective (extendByZero n) := LeftInverse.injective truncation_extendByZero
  have hfd := differentiable_of_uncurry hf.contDiff
  have hD : ∀ r y, fderiv ℝ (fun y => extendByZero n (f r y)) y = ι.comp (fderiv ℝ (f r) y) :=
    fun r y => ((hι (f r y)).comp y (hfd r y).hasFDerivAt).fderiv
  have hΞ : ContDiff ℝ ∞ (uncurry fun r y => extendByZero n (f r y)) :=
    (contDiff_extendByZero n).comp hf.contDiff
  obtain ⟨k, hk, he⟩ := hf.exact
  obtain ⟨g, hg, hg'⟩ := exists_isPotentialPath (F := fun r => extendByZero n '' F r)
    (Φ := fun r => slicePotential (n + 1) (φ r)) hf.isCompact hf.isSubmanifold hΞ
    (fun r hr y hy => mem_image_of_mem _ (hf.mapsTo r hr hy))
    (fun r hr y hy z hz hyz => hf.injOn r hr hy hz (hinj hyz))
    (fun r hr y hy v hv h0 => by
      rw [hD] at h0
      exact hf.injective_fderiv r hr y hy v hv (hinj (h0.trans (map_zero ι).symm))) hk
    fun r hr y hy v hv => by
      have h1 := (h r hr (extendByZero n (f r y))).hasFDerivAt.comp (f r y) (hι (f r y))
      rw [show slicePotential (n + 1) (φ r) ∘ extendByZero n = _ from
        funext (slicePotential_extendByZero (φ r))] at h1
      have h2 := h1.fderiv
      rw [fderiv_add_const] at h2
      rw [← he r hr y hy v hv, hD, potentialForm, potentialForm, h2]
      exact congrArg (fun w => -fderiv ℝ _ _ w) ((extension n).map_smul Complex.I _).symm
  rw [image_congr fun y hy => congrArg _ (hf.zero y hy)] at hg
  exact ⟨g, hg, fun r y hy => (congrArg _ (congrArg _ (hf.zero y hy).symm)).trans (hg' r y hy)⟩

/-- Without arcs the Lagrangian is the point. -/
theorem isPotentialPath_univ (Φ : ℝ → Slice 0 → ℝ) :
    IsPotentialPath (2 * 0) (fun _ => univ) Φ univ fun _ => id := by
  have h := isExactPath_univ (fun _ => univ) fun _ => rfl
  exact ⟨h.isCompact, h.isSubmanifold, h.contDiff, h.zero, h.mapsTo, h.injOn, h.injective_fderiv,
    fun _ _ => 0, contDiff_const, fun r _ y _ v _ => by
      rw [Subsingleton.elim v 0]
      simp [potentialForm]⟩

end SymplecticKhovanov
