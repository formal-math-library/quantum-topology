/-
Data for Floer cohomology exist on the fibres with a potential.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.FibreManifold
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.Continuation
import Canon.Lemmas.FurtherProofs.SeidelSmith.Potential.Flattening
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.LinkGradings
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.FloerDegrees
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.RegularPath
import Canon.Lemmas.SymplecticKhovanov.Potential.CompactIsotopy
import Canon.Lemmas.SymplecticKhovanov.Potential.Extension

/-!
# Data for Floer cohomology exist, for a potential

On a fibre of the slice over distinct eigenvalues, with the form of a potential, two compact graded
exact Lagrangian submanifolds become transverse after a Hamiltonian isotopy, along which the grading
continues.  So they have data for Floer cohomology.

## Main results

* `KahlerPotential.nonempty_floerData`.
-/

open EmbeddedKahler Function Module Set SeidelSmith SeidelSmith.Transport SymplecticKhovanov
open FurtherTheory.SymplecticKhovanov FurtherProofs.SeidelSmith
open scoped ContDiff

namespace KahlerPotential

/-- The dimension of a Lagrangian submanifold. -/
theorem IsCompactExactLagrangian.isSubmanifold {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {Φ : E → ℝ} {Y L : Set E}
    (h : KahlerPotential.IsCompactExactLagrangian Φ Y L) {d : ℕ}
    (hd : ∀ y ∈ Y, finrank ℝ (tangent Y y) = 2 * d) : HigherBord.IsSubmanifold d L := by
  obtain ⟨e, he, hY⟩ := h.exists_isSubmanifold
  intro y hy
  obtain rfl : d = e := by
    have h1 := hd y (h.subset hy)
    rw [hY y hy] at h1
    omega
  exact he y hy

variable {n : ℕ} {α : ℝ} {φ : ℕ → ℂ → ℝ} {μ : Fin (2 * n) → ℂ}

/-- **Data for Floer cohomology exist** for compact graded exact Lagrangian submanifolds of the
fibres with the form of a potential. -/
theorem nonempty_floerData (hn : 1 ≤ n) (hφ : IsSlicePotential n α φ) (hμ : Injective μ)
    {L₀ L₁ : Set (Slice n)} {θ₀ θ₁ : Slice n → ℝ}
    (h₀ : KahlerPotential.IsCompactExactLagrangian (slicePotential n φ) (fibre n μ) L₀)
    (hθ₀ : IsGrading (fibreVolume n) L₀ θ₀)
    (h₁ : KahlerPotential.IsCompactExactLagrangian (slicePotential n φ) (fibre n μ) L₁)
    (hθ₁ : IsGrading (fibreVolume n) L₁ θ₁) :
    Nonempty (KahlerPotential.FloerData (slicePotential n φ) (fibre n μ) (fibreVolume n) L₀ θ₀ L₁
      θ₁) := by
  obtain ⟨M, i1, i2, -, i3, ι, hι, hr⟩ := exists_isKahlerEmbedding_fibre hn hμ
  obtain ⟨g, g', hg⟩ := exists_isFlatModel_fibre hφ hn hμ
  have hΦ := hφ.isKahlerPotential
  have hY := isRegularFibre_fibre hn hμ
  have hd := finrank_slice_eq_add n
  have hd' : ∀ y ∈ fibre n μ, finrank ℝ (tangent (fibre n μ) y) = 2 * (2 * n) := fun y hy =>
    hY.finrank_tangent hd hy
  -- the isotopy
  have hK₀ := IsModel.isCompactExactLagrangian hg isKahlerPotential_flat.contDiff h₀
  have hK₁ := IsModel.isCompactExactLagrangian hg isKahlerPotential_flat.contDiff h₁
  obtain ⟨H, F, hF, -, -, -, ht, -⟩ := hY.exists_transverse_isotopy hd (hK₀.isSubmanifold hd')
    (hK₁.isSubmanifold hd') hK₀.isCompact hK₁.isCompact hK₀.subset
  have hΘ := hg.isHamiltonianFlow hΦ.contDiff hF
  obtain ⟨f, hf, hfΘ⟩ := hΘ.1.exists_isPotentialPath h₁.isCompact h₁.subset (h₁.isSubmanifold hd')
    h₁.isExactFor
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hfL : ∀ r ∈ Icc (0 : ℝ) 1, f r '' L₁ = (fun y => g (F r (g' y))) '' L₁ := fun r hr =>
    image_congr fun y hy => hfΘ y hy r hr
  -- the grading
  obtain ⟨Ψ, hΨ, hfΨ⟩ : ∃ Ψ, IsPotentialFamily (fibreEquation n) (fun _ => μ) (Icc 0 1) 1 Ψ ∧
      IsPotentialPath (2 * n) (fun _ => level (fibreEquation n) μ) Ψ L₁ f :=
    IsPotentialPath.exists_isPotentialFamily (contDiff_fibreEquation n).continuous continuous_const
      (Φ := fun _ => slicePotential n φ) (hΦ.contDiff.comp contDiff_snd) (fun _ _ => hφ.levi_pos)
      (by rwa [level_fibreEquation hn])
  obtain ⟨θ, hθ, hθ0⟩ := hfΨ.exists_isGradedPotentialPath (isTameFamily_fibreEquation hn)
    (isVolumeFamily_fibreEquation hn) (fun _ _ => hμ) hΨ hθ₁
  -- the almost complex structures
  have hm := hf.member h1
  obtain ⟨J, hJ⟩ := exists_isRegularPath hι hΦ.contDiff (fun y _ v _ hv => hφ.levi_pos y hv)
    (h₀.isSubmanifold hd') hm.isSubmanifold (hr ▸ h₀.subset)
    (hr ▸ (hf.mapsTo 1 h1).image_subset) h₀.isCompact hm.isCompact h₀.isExactFor
    (hf.isExactFor h1) fun y hy => by
      rw [hfL 1 h1] at hy ⊢
      have hmaps : MapsTo g' ((fun y => g (F 1 (g' y))) '' L₁) (F 1 '' (g' '' L₁)) := by
        rintro _ ⟨w, hw, rfl⟩
        exact ⟨g' w, mem_image_of_mem g' hw, (hg.left_inverse _).symm⟩
      refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
      have hgd := hg.contDiff_inverse.differentiable (by simp) y
      have h2 : fderiv ℝ g' y v ∈ (⊥ : Submodule ℝ (Slice n)) :=
        ht (g' y) ⟨mem_image_of_mem g' hy.1, hmaps hy.2⟩ ▸
          ⟨fderiv_mem_tangent hgd (mapsTo_image g' L₀) hv.1, fderiv_mem_tangent hgd hmaps hv.2⟩
      rw [← IsModel.fderiv_fderiv_inverse hg y v, (Submodule.mem_bot ℝ).1 h2, map_zero]
  exact ⟨{
    M := M
    ι := ι
    range_eq := hr
    isKahlerPotential := hΦ
    isVolumeFormOn := isVolumeFormOn_fibre hn hμ
    isCompactExactLagrangian_fst := h₀
    isCompactExactLagrangian_snd := h₁
    isGrading_fst := hθ₀
    isGrading_snd := hθ₁
    hamiltonian := fun _ y => H (g' y)
    flow := fun r y => g (F r (g' y))
    isHamiltonianFlow := hΘ
    grading := θ
    continuousOn_grading := hθ.continuousOn
    grading_zero := hθ0
    hasSquaredPhase := fun y hy r hr => by
      have h2 := hθ.hasSquaredPhase y hy r hr
      rwa [hfL r hr, hfΘ y hy r hr] at h2
    J := J
    isRegularPath := hfL 1 h1 ▸ hJ }⟩

end KahlerPotential
