/-
Isotopies of any support and isotopies of compact support on the fibres with a potential.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Alexander
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Fibres
import Canon.Lemmas.SymplecticKhovanov.Potential.FlatModel
import Canon.Lemmas.SymplecticKhovanov.Potential.MoserMap

/-!
# Isotopic symplectomorphisms of the fibres with a potential

Seidel and Smith define Hamiltonian isotopies by functions of compact support and compare maps given
by parallel transport on compact subsets.  On the fibres of the slice, with the form of an
asymptotically homogeneous potential, two exact symplectomorphisms that are isotopic in this way on
every compact subset are isotopic on the whole fibre, by the flow of a function with any support.

## Main results

* `KahlerPotential.areHamiltonianIsotopicMaps_iff_forall_isCompact`
* `KahlerPotential.IsFlatModel.areHamiltonianIsotopicMaps_fibre_iff`
-/

open Function Set SeidelSmith SeidelSmith.Transport SymplecticKhovanov
open scoped ContDiff

namespace KahlerPotential

variable {n : ℕ} {α : ℝ} {φ : ℕ → ℂ → ℝ} {μ : Fin (2 * n) → ℂ}

/-- The fibres with the form of a potential of the slice have flat models. -/
theorem exists_isFlatModel_fibre (h : IsSlicePotential n α φ) (hn : 1 ≤ n) (hμ : Injective μ) :
    ∃ g g', IsFlatModel (slicePotential n φ) (fibre n μ) g g' := by
  have hG := isTameFamily_fibreEquation hn
  obtain ⟨g, g', hg, -⟩ := h.exists_isMoserFamily hn (P := ℝ) (S := univ) (b := fun _ => μ) hG
    contDiff_const isClosed_univ fun _ _ => hμ
  have h1 := hg.isFlatModel hG (p := (1, 0)) ⟨trivial, trivial⟩ hμ
  rw [slicePotential_summandPath_one, level_fibreEquation hn] at h1
  exact ⟨_, _, h1⟩

/-- **Isotopic maps of a fibre** for the form of a potential are the conjugates of isotopic maps for
the flat form. -/
theorem IsFlatModel.areHamiltonianIsotopicMaps_fibre_iff {g g' f f' : Slice n → Slice n}
    (hg : IsFlatModel (slicePotential n φ) (fibre n μ) g g') (h : IsSlicePotential n α φ)
    (hn : 1 ≤ n) (hμ : Injective μ) :
    KahlerPotential.AreHamiltonianIsotopicMaps (slicePotential n φ) (fibre n μ) f f' ↔
      EmbeddedKahler.AreHamiltonianIsotopicMaps (fibre n μ) (fun y => g' (f (g y)))
        fun y => g' (f' (g y)) := by
  have key := (isTameFamily_fibreEquation hn).areHamiltonianIsotopicMaps_iff (b := μ) hμ
    (f := fun y => g' (f (g y))) (f' := fun y => g' (f' (g y)))
  rw [level_fibreEquation hn] at key
  rw [hg.areHamiltonianIsotopicMaps_iff h.contDiff_slicePotential, key]

/-- **Isotopies of any support.**  On a fibre of the slice over distinct eigenvalues, with the form
of an asymptotically homogeneous potential, the exact symplectomorphisms `f` and `f'` are isotopic,
by the flow of a function with any support, exactly if for every compact subset `K` of the fibre the
flow of a function of compact support takes `f` to `f'` on `K`. -/
theorem areHamiltonianIsotopicMaps_iff_forall_isCompact (h : IsSlicePotential n α φ) (hn : 1 ≤ n)
    (hμ : Injective μ) {f f' : Slice n → Slice n}
    (hf : KahlerPotential.IsExactSymplectomorphism (slicePotential n φ) (fibre n μ) f)
    (hf' : KahlerPotential.IsExactSymplectomorphism (slicePotential n φ) (fibre n μ) f') :
    KahlerPotential.AreHamiltonianIsotopicMaps (slicePotential n φ) (fibre n μ) f f' ↔
      ∀ K ⊆ fibre n μ, IsCompact K → ∃ (H : ℝ → Slice n → ℝ) (Θ : ℝ → Slice n → Slice n),
        KahlerPotential.IsHamiltonianFlow (slicePotential n φ) (fibre n μ) H Θ ∧
          ∀ y ∈ K, Θ 1 (f y) = f' y := by
  obtain ⟨g, g', hg⟩ := exists_isFlatModel_fibre h hn hμ
  have hΦ := h.contDiff_slicePotential
  rw [hg.areHamiltonianIsotopicMaps_fibre_iff h hn hμ]
  constructor
  · intro hK K hKY hKc
    obtain ⟨H, Θ, hΘ, h1⟩ := hK.2.2 (g' '' K) (image_subset_iff.2 fun y hy =>
      hg.mapsTo_inverse (hKY hy)) (hKc.image hg.contDiff_inverse.continuous)
    refine ⟨_, _, hg.isHamiltonianFlow hΦ hΘ, fun y hy => ?_⟩
    simpa only [hg.right_inverse] using congrArg g (h1 _ (mem_image_of_mem g' hy))
  · intro hK
    refine ⟨(hg.isExactSymplectomorphism_iff hΦ).1 hf, (hg.isExactSymplectomorphism_iff hΦ).1 hf',
      fun K hKY hKc => ?_⟩
    obtain ⟨H, Θ, hΘ, h1⟩ := hK (g '' K) (image_subset_iff.2 fun y hy => hg.mapsTo (hKY hy))
      (hKc.image hg.contDiff.continuous)
    refine ⟨_, _, hg.isHamiltonianFlow_flat hΘ, fun y hy => ?_⟩
    rw [hg.right_inverse, h1 _ (mem_image_of_mem g hy)]

end KahlerPotential
