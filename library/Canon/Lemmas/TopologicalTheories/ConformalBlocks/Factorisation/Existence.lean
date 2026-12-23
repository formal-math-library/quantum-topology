/-
Sewing elements exist for every label.
-/
import Canon.TopologicalTheories.ConformalBlocks.Sewing
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.ConformalWeight
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.Energy
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Factorisation.WeightForm

/-!
# Existence of sewing elements

For every label `μ` the modules of `μ` and `μ†` have sewing elements, with the energy `Δ μ + d`
in degree `d`, `Δ μ` being the conformal weight.

## Main results

* `FarTopology.ConformalBlocks.sugawaraOperator_zero_slHighestVector`.
* `FarTopology.ConformalBlocks.exists_sewingFamily`.
-/

noncomputable section

open scoped TensorProduct
open CFT CFT.Propagation LieAlgebra LieAlgebra.SpecialLinear

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

/-- **The lowest energy of the module of a weight is its conformal weight.** -/
theorem sugawaraOperator_zero_slHighestVector {N : ℕ} (hN : 2 ≤ N) {K : ℕ} (w : Weight N K) :
    sugawaraOperator hN w 0 (slHighestVector hN w) =
      (conformalWeight w : ℂ) • slHighestVector hN w := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  obtain ⟨a, rfl⟩ := (labelEquiv n K).surjective w
  refine (sugawara_zero_highestVector (Module.finBasis ℂ (sl (Fin (n + 2)) ℂ)) (fun _ _ => rfl)
    traceForm_nondegenerate (isIntegrableModule_slRep hN a) (isSmoothModule_slRep hN _)
    (diagonalCoordinates fun i : Fin (n + 1) => (a.1 i : ℂ))
    (fun i => diagonalCoordinates_sub _ i) (sum_diagonalCoordinates _)).trans ?_
  congr 1
  rw [← sum_min_form_casimir, conformalWeight]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sum,
    Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_intCast, Complex.ofReal_ofNat]
  rw [div_eq_inv_mul]
  refine congrArg₂ (· * ·) rfl
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
  simp only [labelEquiv_apply_coe, Int.cast_natCast]

/-- **Sewing elements exist** for the modules of every label and its dual. -/
theorem exists_isSewingElements {N : ℕ} (hN : 2 ≤ N) {K : ℕ} (a : LevelLabel hN K) :
    ∃ γ, IsSewingElements hN a.weight (ModularFunctor.LabelSet.dual a).weight γ := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  obtain ⟨b, hb⟩ := (labelEquiv n K).surjective a.weight
  have hd : (ModularFunctor.LabelSet.dual a).weight = labelEquiv n K b.rev :=
    Subtype.ext <| (congrArg dualWeight (congrArg Subtype.val hb)).symm.trans
      (labelEquiv_rev_coe b).symm
  rw [hd, ← hb]
  obtain ⟨γ, z, Δ, hneg, hsew, hz, hz0, -, -, henergy, hv, -⟩ := exists_sewingElements_sugawara
    (Module.finBasis ℂ (sl (Fin (n + 2)) ℂ)) (fun _ _ => rfl) traceForm_nondegenerate
    (isIntegrableModule_slRep hN b) (isIntegrableModule_slRep hN b.rev) rfl
    (isSmoothModule_slRep hN _) (isSmoothModule_slRep hN _)
  refine ⟨γ, hneg, fun h0 => hz0 (topInclusion_injective _ _ (by rw [← hz, h0, map_zero])),
    fun d => ?_, fun m d x => hsew m d x⟩
  have hw := sugawaraOperator_zero_slHighestVector hN (labelEquiv n K b)
  have hΔ : Δ = (conformalWeight (labelEquiv n K b) : ℂ) := by
    by_contra hne
    refine (isIntegrableModule_slRep hN b).ne_zero
      ((smul_eq_zero.1 (?_ : (Δ - _) • slHighestVector hN (labelEquiv n K b) = 0)).resolve_left
        (sub_ne_zero.2 hne))
    rw [sub_smul, sub_eq_zero]
    exact hv.symm.trans hw
  rw [← hΔ]
  exact henergy d

/-- A family of sewing elements, one sequence for each label. -/
theorem exists_sewingFamily {N : ℕ} (hN : 2 ≤ N) (K : ℕ) :
    ∃ γ : SewingFamily hN K,
      ∀ a, IsSewingElements hN a.weight (ModularFunctor.LabelSet.dual a).weight (γ a) :=
  ⟨fun a => (exists_isSewingElements hN a).choose,
    fun a => (exists_isSewingElements hN a).choose_spec⟩

end FarTopology.ConformalBlocks
