/-
Monodromies for the potentials of the slices up to isotopy.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Proofs.Monodromy
import Canon.Lemmas.SymplecticKhovanov.Potential.CompactIsotopy
import Canon.Lemmas.SymplecticKhovanov.Potential.ImageLinks
import Canon.Lemmas.SymplecticKhovanov.Potential.Monodromy

/-!
# Monodromies for the potentials of the slices

One diffeomorphism of a fibre turns all monodromies for a potential into flat ones.  So they depend
only on the homotopy class of the loop and are multiplicative, up to isotopy.

## Main results

* `KahlerPotential.areHamiltonianIsotopicMaps_of_homotopic`
* `KahlerPotential.areHamiltonianIsotopicMaps_comp`
* `KahlerPotential.InvariantData.areHamiltonianIsotopic_image`
-/

open Braid Function SeidelSmith Set SymplecticKhovanov

namespace KahlerPotential

variable {n : ℕ} {α : ℝ} {φ : ℕ → ℂ → ℝ} {μ : Fin (2 * n) → ℂ} {γ γ' γ'' : ℝ → Fin (2 * n) → ℂ}
  {a : UnorderedConfigurationSpace (Fin (2 * n)) ℂ} {p p' p'' : Path a a}
  {f f' f'' : Slice n → Slice n} {β : BraidGroup n}

/-- **Monodromies of homotopic loops are isotopic.** -/
theorem areHamiltonianIsotopicMaps_of_homotopic (hn : 1 ≤ n) (hφ : IsSlicePotential n α φ)
    (hγ : IsCentredLoop μ γ) (hγ' : IsCentredLoop μ γ') (hp : HasTrace γ p) (hp' : HasTrace γ' p')
    (hf : KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (γ s)) f)
    (hf' : KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (γ' s)) f')
    (H : p.Homotopic p') : AreHamiltonianIsotopicMaps (slicePotential n φ) (fibre n μ) f f' := by
  have h0 := (hγ.2.2.2 0 (left_mem_Icc.2 zero_le_one)).1
  rw [hγ.2.1] at h0
  obtain ⟨g, g', hg, hm⟩ := hφ.exists_isFlatModel_monodromy hn h0
  exact (hg.areHamiltonianIsotopicMaps_fibre_iff hφ hn h0).2
    (SeidelSmith.areHamiltonianIsotopicMaps_of_homotopic hn hγ hγ' hp hp' (hm γ f hγ hf)
      (hm γ' f' hγ' hf') H)

/-- **Monodromies of products are composites**, up to isotopy. -/
theorem areHamiltonianIsotopicMaps_comp (hn : 1 ≤ n) (hφ : IsSlicePotential n α φ)
    (hγ : IsCentredLoop μ γ) (hγ' : IsCentredLoop μ γ') (hγ'' : IsCentredLoop μ γ'')
    (hp : HasTrace γ p) (hp' : HasTrace γ' p') (hp'' : HasTrace γ'' p'')
    (hf : KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (γ s)) f)
    (hf' : KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (γ' s)) f')
    (hf'' : KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (γ'' s)) f'')
    (H : p''.Homotopic (p.trans p')) :
    AreHamiltonianIsotopicMaps (slicePotential n φ) (fibre n μ) (f' ∘ f) f'' := by
  have h0 := (hγ.2.2.2 0 (left_mem_Icc.2 zero_le_one)).1
  rw [hγ.2.1] at h0
  obtain ⟨g, g', hg, hm⟩ := hφ.exists_isFlatModel_monodromy hn h0
  refine (hg.areHamiltonianIsotopicMaps_fibre_iff hφ hn h0).2 ?_
  have h := SeidelSmith.areHamiltonianIsotopicMaps_comp hn hγ hγ' hγ'' hp hp' hp''
    (hm γ f hγ hf) (hm γ' f' hγ' hf') (hm γ'' f'' hγ'' hf'') H
  simpa only [Function.comp_def, hg.right_inverse] using h

/-- **The second Lagrangian of data** is isotopic to the image of the first under the monodromy. -/
theorem InvariantData.areHamiltonianIsotopic_image (hn : 1 ≤ n) (hφ : IsSlicePotential n α φ)
    (D : KahlerPotential.InvariantData φ n β)
    (hf : KahlerPotential.IsMonodromy (slicePotential n φ) (fun s => fibre n (D.loop s)) f) :
    AreHamiltonianIsotopic (slicePotential n φ) (fibre n fun k => (D.points k : ℂ))
      ((fun x => D.transport x (1 + D.rescaling)) '' D.lagrangian) (f '' D.lagrangian) := by
  have hL := isCompactExactLagrangian_of_isNested hn hφ D.isNestedMatchingLagrangian
  have hγ := D.isBraidLoop.1
  have h0 : fibre n (D.loop 0) = fibre n fun k => (D.points k : ℂ) := by rw [hγ.2.1]
  obtain ⟨R, hR⟩ := hL.isCompact.bddAbove_image
    hφ.contDiff_slicePotential.continuous.continuousOn
  obtain ⟨c, σ, U, H, Θ, hc, hU, hΘ, h⟩ := hf.2.2 R
  have hR' : ∀ y ∈ D.lagrangian, slicePotential n φ y ≤ R := fun y hy => hR (mem_image_of_mem _ hy)
  have h1 := areHamiltonianIsotopic_of_isRescaledTransport hn hφ hγ hL D.isRescaledTransport
    D.le_level hU fun y hy => (hR' y hy).trans hc
  refine h1.trans ⟨h1.subset, H, Θ, h0 ▸ hΘ, ?_⟩
  rw [image_image]
  exact image_congr fun y hy => h y ⟨hL.subset.trans_eq h0.symm hy, hR' y hy⟩

end KahlerPotential
