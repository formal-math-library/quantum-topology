/-
The monodromies of the fibres of the slice for the potentials of Seidel and Smith.
-/
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.Monodromy
import Canon.Lemmas.SymplecticKhovanov.Potential.Extension
import Canon.Lemmas.SymplecticKhovanov.Potential.MoserMap

/-!
# Monodromies of the fibres of the slice

Loops of configurations have monodromies for the potentials of the slice.  One diffeomorphism of the
fibre turns all of them, for all loops, into flat monodromies.

## Main results

* `SymplecticKhovanov.IsSlicePotential.exists_isMonodromy`
* `SymplecticKhovanov.IsSlicePotential.exists_isFlatModel_monodromy`
-/

open Braid Function KahlerPotential SeidelSmith SeidelSmith.Transport Set
open scoped ContDiff

namespace SymplecticKhovanov.IsSlicePotential

variable {n : ℕ} {α : ℝ} {φ : ℕ → ℂ → ℝ} {μ : Fin (2 * n) → ℂ} (hφ : IsSlicePotential n α φ)
  (hn : 1 ≤ n)
include hφ hn

/-- **Monodromies for the potentials of the slice exist.** -/
theorem exists_isMonodromy {γ : ℝ → Fin (2 * n) → ℂ} (hγ : IsCentredLoop μ γ) :
    ∃ f, KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (γ s)) f := by
  have ht := isTameFamily_fibreEquation hn
  have hγO : ∀ s ∈ Icc (0 : ℝ) 1, Injective (γ s) := fun s hs => (hγ.2.2.2 s hs).1
  obtain ⟨g, g', hg, hg0⟩ := hφ.exists_isMoserFamily hn ht hγ.1 isClosed_Icc hγO
  have hc := hφ.isCompact_sublevel
  obtain ⟨C, hC⟩ := hφ.exists_sq_fderiv_le
  obtain ⟨R, hR⟩ := hφ.exists_norm_le_fibreEquation hn
    (isCompact_Icc.image hγ.1.continuous (s := Icc (0 : ℝ) 1))
  have hU := exists_isRescaledTransport_ge ht hφ.isKahlerPotential hc hC hγ.1 hγO
    ⟨R, fun s hs => hR _ (mem_image_of_mem γ hs)⟩
  have hF : fibre n (γ 1) = fibre n (γ 0) := fibre_eq_of_range_eq
    (hγO 0 (left_mem_Icc.2 zero_le_one)) (hγO 1 (right_mem_Icc.2 zero_le_one))
    (hγ.2.2.1.trans (congrArg range hγ.2.1.symm))
  simp only [← slicePotential_summandPath_one α φ, ← level_fibreEquation hn] at hc hC hU hF ⊢
  exact KahlerPotential.exists_isMonodromy
    (Ψ := fun r => slicePotential n fun i => summandPath (α / (i + 1)) (φ i) r) ht hγO hg hg0 hγ.1
    hc hC hF hU

/-- **One diffeomorphism of the fibre turns all monodromies into flat ones.** -/
theorem exists_isFlatModel_monodromy (hμ : Injective μ) :
    ∃ g g', IsFlatModel (slicePotential n φ) (fibre n μ) g g' ∧ ∀ γ f, IsCentredLoop μ γ →
      KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (γ s)) f →
        SymplecticKhovanov.IsMonodromy (fun s => fibre n (γ s)) fun y => g' (f (g y)) := by
  have ht := isTameFamily_fibreEquation hn
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  obtain ⟨k, k', hk, hk0⟩ := hφ.exists_isMoserFamily hn ht (b := fun _ : ℝ => μ) contDiff_const
    isClosed_Icc fun _ _ => hμ
  have h1 := hk.isFlatModel ht (p := (1, 0)) ⟨trivial, h0⟩ hμ
  rw [level_fibreEquation hn, slicePotential_summandPath_one] at h1
  refine ⟨k (1, 0), k' (1, 0), h1, fun γ f hγ hf => ?_⟩
  obtain rfl := hγ.2.1
  have hγO : ∀ s ∈ Icc (0 : ℝ) 1, Injective (γ s) := fun s hs => (hγ.2.2.2 s hs).1
  obtain ⟨g, g', hg, hg0⟩ := hφ.exists_isMoserFamily hn ht hγ.1 isClosed_Icc hγO
  have hc := hφ.isCompact_sublevel
  obtain ⟨C, hC⟩ := hφ.exists_sq_fderiv_le
  simp only [← slicePotential_summandPath_one α φ, ← level_fibreEquation hn] at hc hC hf ⊢
  exact IsMonodromy.flat (Ψ := fun r => slicePotential n fun i => summandPath (α / (i + 1)) (φ i) r)
    ht hγO hg hg0 hγ.1 hc hC (isMoserFamily_first ht (fun _ _ => hμ) hk h0 rfl) (hk0 0) hf

end SymplecticKhovanov.IsSlicePotential
