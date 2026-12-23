/-
Covariantly constant sections in the preferred frames of two Lagrangian subgroups.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.SectionImage

/-!
# Covariantly constant sections in two preferred frames

A covariantly constant section of the vacua tensored with a power of the ghost vacua is written in
the preferred frame of a Lagrangian subgroup.  In the frame of another subgroup it is the same
section times the power of the change of the frames.  So the space of the sections depends on no
subgroup.

## Main results

* `FarTopology.ConformalBlocks.exp_smul_mem_flatSections_iff`: the change of the frame.
-/

open Set BordismB AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S : MarkedSurface} {l : S.points → Weight N K}
  {L L' : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)}
  {Λ : ∀ m, PointedCurve S m → ℂ} {Φ : FormFamily hN l}

/-- A section which is covariantly constant for `L` becomes covariantly constant for `L'` when it is
multiplied by the power of a factor whose logarithm varies by the difference of the projective
connections. -/
theorem exp_smul_mem_flatSections (hL : S.surface.IsCupLagrangian L)
    (hL' : S.surface.IsCupLagrangian L')
    (hext : ∀ {m m' : ℕ} {j : Fin m ↪ Fin m'} {c : PointedCurve S m} {c' : PointedCurve S m'},
      IsExtension j c c' → Λ m c = Λ m' c')
    (hder : ∀ {m : ℕ} {c : ℝ → PointedCurve S m}, PointedCurve.IsSmoothPath c →
      ∀ {t V} {ℓ σ σ' : PointIndex S m → LaurentSeries ℂ}, PointedCurve.IsMotion c t V ℓ →
        IsNormalisedConnectionAt (c t) σ L → IsNormalisedConnectionAt (c t) σ' L' →
          HasDerivAt (fun τ => Λ m (c τ)) (1 / 6 * ∑ i, ((σ' i - σ i) * ℓ i).coeff (-1)) t)
    (hΦ : Φ ∈ flatSections hN l L) :
    (fun m c => Complex.exp (centralCharge N K / 2 * Λ m c) • Φ m c) ∈ flatSections hN l L' := by
  refine ⟨fun m c => Submodule.smul_mem _ _ (hΦ.1 m c), fun m m' j c c' h u u' h1 h2 h3 => ?_,
    fun m c hc => (isHorizontal_iff hc hL').2 fun t V ℓ σ' hV hσ' u => ?_⟩
  · show Complex.exp _ * Φ m' c' _ = Complex.exp _ * Φ m c _
    rw [hext h, hΦ.2.1 m m' j c c' h u u' h1 h2 h3]
  · choose σ hσ using fun i => exists_isProjectiveConnectionSeries (c t).complexStructure hL
      ((c t).insertion.2 i).1 ((c t).insertion.2 i).2.1 ((c t).insertion.2 i).2.2
    refine ((((hder hc hV hσ hσ').const_mul (centralCharge N K / 2)).cexp).mul
      (hasDerivAt_of_mem_flatSections hL hΦ hc hV hσ u)).congr_deriv ?_
    show _ = Complex.exp (centralCharge N K / 2 * Λ m (c t)) *
      Φ m (c t) (connectionOperator hN l ℓ σ' u)
    rw [apply_connectionOperator, apply_connectionOperator]
    simp only [sub_mul, HahnSeries.coeff_sub, Finset.sum_sub_distrib]
    ring

/-- **The covariantly constant sections do not depend on the Lagrangian subgroup**: in the frame of
`L'` a section is `exp ((c / 2) Λ)` times what it is in the frame of `L`, where `Λ` is the exponent
of the change of the frames. -/
theorem exp_smul_mem_flatSections_iff (hL : S.surface.IsCupLagrangian L)
    (hL' : S.surface.IsCupLagrangian L')
    (hΛ : ∀ m (c : PointedCurve S m),
      letI := c.complexStructure.chartedSpace
      IsFrameExponent S.surface L L' (Λ m c)) :
    (fun m c => Complex.exp (centralCharge N K / 2 * Λ m c) • Φ m c) ∈ flatSections hN l L' ↔
      Φ ∈ flatSections hN l L := by
  have hext : ∀ {m m' : ℕ} {j : Fin m ↪ Fin m'} {c : PointedCurve S m} {c' : PointedCurve S m'},
      IsExtension j c c' → Λ m c = Λ m' c' := fun {m m' j c c'} h =>
    (h.isFrameExponent (hΛ m c)).unique (hΛ m' c')
  have hder : ∀ {m : ℕ} {c : ℝ → PointedCurve S m}, PointedCurve.IsSmoothPath c →
      ∀ {t V} {ℓ σ σ' : PointIndex S m → LaurentSeries ℂ}, PointedCurve.IsMotion c t V ℓ →
        IsNormalisedConnectionAt (c t) σ L → IsNormalisedConnectionAt (c t) σ' L' →
          HasDerivAt (fun τ => Λ m (c τ)) (1 / 6 * ∑ i, ((σ' i - σ i) * ℓ i).coeff (-1)) t :=
    fun {_ _} hc {t _ _ _ _} hV hσ hσ' => hasDerivAt_of_isFrameExponent hc hV hL hL'
      (fun _ => hΛ _ _) (fun n a γ => exists_isSmoothFormFamilyAt_unit_periods hc t hL n a γ) hσ hσ'
  refine ⟨fun h => ?_, exp_smul_mem_flatSections hL hL' hext hder⟩
  have h1 := exp_smul_mem_flatSections (Λ := fun m c => -Λ m c) hL' hL
    (fun h => congrArg Neg.neg (hext h)) (fun hc _ _ _ _ _ hV hσ hσ' =>
      (hder hc hV hσ' hσ).neg.congr_deriv (by
        simp only [sub_mul, HahnSeries.coeff_sub, Finset.sum_sub_distrib]
        ring)) h
  refine (congrArg (· ∈ flatSections hN l L) (funext fun m => funext fun c => ?_)).mp h1
  rw [smul_smul, ← Complex.exp_add, mul_neg, neg_add_cancel, Complex.exp_zero, one_smul]

end FarTopology.ConformalBlocks

end
