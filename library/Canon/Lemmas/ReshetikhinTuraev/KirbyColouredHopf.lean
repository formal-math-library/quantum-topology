/-
The Hopf link coloured by the Kirby colour of a pre-modular category.
-/
import Canon.Lemmas.Braid.ClosedBraid.HopfClosure
import Canon.Lemmas.Dichromatic.CrossingValues
import Canon.Lemmas.QuantumInvariant.HopfValue
import Canon.Lemmas.ReshetikhinTuraev.FramedClosure
import Canon.Lemmas.TensorCat.Conformed

/-!
# The value of the Hopf link

The double sum `TensorCat.hopfValue` over the simple objects of a pre-modular category is an
invariant of a framed link: of the Hopf link with framings `0`, both components coloured by the sum
of the simple objects with their dimensions as weights.

## Main results

* `TensorCat.IsPremodular.hopfValue_eq_kirbySum`: the value of the Hopf link.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits ReshetikhinTuraev braidClosureValue
open scoped Manifold

namespace TensorCat

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  [Fintype (SimpleClass C)] [HasBiproduct fun a : SimpleClass C => a.out]

/-- **`hopfValue` is the value of the Hopf link.**  For every braid whose closure is the Hopf link
with framings `0`, it is the invariant with both components coloured by `∑_s dim(s) s`. -/
theorem IsPremodular.hopfValue_eq_kirbySum (h : IsPremodular k θ)
    (hS : ∀ X : C, Simple X → Function.Bijective (algebraMap k (End X)))
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2}
    (hL : L.IsotopicB Kirby.complexHopf) {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {e : Fin 2 → Component w} (hw : Braid.IsFramedClosure w ⟨L, fun _ => 0⟩ e) :
    hopfValue k θ = kirbySum k θ (fun a : SimpleClass C => a.out) w := by
  have hF := h.1
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have h0 : Braid.IsFramedClosure ([(0, true), (0, true)] : List (Fin (2 - 1) × Bool))
      ⟨L, fun _ => 0⟩ fun c => Component.mk _ c := by
    obtain ⟨f, L₀, h1, h2, h3, h4⟩ := Braid.isFramedClosure_sq Braid.existsUnique_sameCycle_sq
    exact ⟨f, L₀, h1, hL.trans (FurtherProofs.Orbifold.isotopicB_hopfClosure.symm.trans h2), h3,
      h4⟩
  rw [h.hopfValue_eq_sum, kirbySum, ← (Equiv.arrowCongr hw.equiv (Equiv.refl _)).sum_comp,
    ← (finTwoArrowEquiv (SimpleClass C)).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have hc : Equiv.arrowCongr hw.equiv (Equiv.refl _) ((finTwoArrowEquiv _).symm (a, b)) =
      ![a, b] ∘ hw.equiv.symm := rfl
  rw [hc, colouredTrace_of_isFramedClosure _ h.2 (fun a => hS _ inferInstance) h0 hw (.refl L)]
  have h1 : ∀ c : Fin 2, h0.equiv.symm (Component.mk _ c) = c := fun c =>
    h0.equiv.symm_apply_eq.2 rfl
  rw [← hw.equiv.prod_comp, Fin.prod_univ_two, Dichromatic.colouredTrace_hopfWord]
  simp only [Function.comp_apply, Equiv.symm_apply_apply, h1, sub_self, zpow_zero,
    Finset.prod_const_one, one_smul]
  rfl

end TensorCat
