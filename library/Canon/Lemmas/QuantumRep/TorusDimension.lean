/-
The dimension of the operator space of the torus at a primitive twelfth root of unity.
-/
import Canon.Lemmas.QuantumRep.TorusTwelfthRoot
import Canon.Lemmas.QuantumRep.TorusRank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The dimension of the operator space of the torus at a twelfth root of unity

The operator space of a closed surface at a root of unity is the algebra of endomorphisms of
the space of the Witten–Reshetikhin–Turaev theory, so its dimension is the square of the
dimension of that space.  At a primitive twelfth root of unity, `A² + A⁻² = 1`, the space of the
torus is a plane: the classes of the empty link and of the bands over the curves of slopes
`(0, 1)`, `(1, 0)` and `(1, 1)` form a basis of the operator space of the torus, which has
dimension `4`.  The case `A⁴ = -1`, of dimension `1`, is
`QuantumRep.OperatorSpace.finrank_torus_of_pow_four`.

## Main results

* `QuantumRep.radical_sup_span_puncturedSlopeClass`: modulo the radical, the skein algebra of
  the torus is spanned by the unit and three slope classes.
* `QuantumRep.span_operatorSpace_torus`: four classes span at `A² + A⁻² = 1`.
* `QuantumRep.finrank_operatorSpace_torus`: dimension `4` at `A² + A⁻² = 1`.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

section TwelfthRoot

variable (A : ℂˣ)

/-- When `A² + A⁻² = 1`, every element of the skein algebra of the torus without marked points
is, modulo the radical, a combination of the unit and of the classes of the slopes `(0, 1)`,
`(1, 0)` and `(1, 1)`. -/
theorem radical_sup_span_puncturedSlopeClass (hA : (A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 1) :
    radical (Skein.thickenedOrientation
        (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle))))) A ⊔
      Submodule.span ℂ (range ![1, puncturedSlopeClass A 0 1, puncturedSlopeClass A 1 0,
        puncturedSlopeClass A 1 1]) = ⊤ := by
  set J := radical (Skein.thickenedOrientation
      (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle))))) A ⊔
    Submodule.span ℂ (range ![1, puncturedSlopeClass A 0 1, puncturedSlopeClass A 1 0,
      puncturedSlopeClass A 1 1]) with hJ
  have hrad : radical (Skein.thickenedOrientation
      (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle))))) A ≤ J :=
    le_sup_left
  have hfam : ∀ i : Fin 4, ![1, puncturedSlopeClass A 0 1, puncturedSlopeClass A 1 0,
      puncturedSlopeClass A 1 1] i ∈ J := fun i =>
    (le_sup_right : Submodule.span ℂ _ ≤ J) (Submodule.subset_span (mem_range_self i))
  -- the class of every coprime slope
  have hslope : ∀ p q : ℤ, IsCoprime p q → puncturedSlopeClass A p q ∈ J := by
    intro p q hpq
    have hred : ∀ r s : ℤ, IsCoprime r s → r % 2 = p % 2 → s % 2 = q % 2 →
        puncturedSlopeClass A r s ∈ J → puncturedSlopeClass A p q ∈ J := by
      intro r s hrs hr hs hmem
      rcases puncturedSlopeClass_sub_or_add_mem_radical A hA hrs hpq hr.symm hs.symm with h | h
      · have e : puncturedSlopeClass A p q =
            (puncturedSlopeClass A p q - puncturedSlopeClass A r s) +
              puncturedSlopeClass A r s := by abel
        rw [e]
        exact J.add_mem (hrad h) hmem
      · have e : puncturedSlopeClass A p q =
            (puncturedSlopeClass A p q + puncturedSlopeClass A r s) -
              puncturedSlopeClass A r s := by abel
        rw [e]
        exact J.sub_mem (hrad h) hmem
    have hpar : ¬(p % 2 = 0 ∧ q % 2 = 0) := by
      rintro ⟨h1, h2⟩
      obtain ⟨u, v, huv⟩ := hpq
      obtain ⟨p', rfl⟩ : ∃ p', p = 2 * p' := ⟨p / 2, by omega⟩
      obtain ⟨q', rfl⟩ : ∃ q', q = 2 * q' := ⟨q / 2, by omega⟩
      have h3 : 2 * (u * p' + v * q') = 1 := by linear_combination huv
      omega
    rcases Int.emod_two_eq_zero_or_one p with h1 | h1 <;>
      rcases Int.emod_two_eq_zero_or_one q with h2 | h2
    · exact absurd ⟨h1, h2⟩ hpar
    · exact hred 0 1 isCoprime_one_right (by omega) (by omega) (hfam 1)
    · exact hred 1 0 isCoprime_one_left (by omega) (by omega) (hfam 2)
    · exact hred 1 1 isCoprime_one_left (by omega) (by omega) (hfam 3)
  refine eq_top_of_pow_puncturedSlopeClass_mem A J (hfam 0) fun p q hpq g => ?_
  -- powers: the square is the unit modulo the radical
  induction g using Nat.twoStepInduction with
  | zero =>
    rw [pow_zero]
    exact hfam 0
  | one =>
    rw [pow_one]
    exact hslope p q hpq
  | more g ih _ =>
    have e : puncturedSlopeClass A p q ^ (g + 2) = puncturedSlopeClass A p q ^ g +
        puncturedSlopeClass A p q ^ g *
          (puncturedSlopeClass A p q * puncturedSlopeClass A p q - 1) := by
      rw [mul_sub, mul_one, pow_add, pow_two]
      abel
    rw [e]
    exact J.add_mem ih (hrad (mul_mem_radical_left _
      (puncturedSlopeClass_mul_self_sub_one_mem_radical A hA hpq)))

variable (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
  (d : Circle × Circle → ℕ)

/-- **Four classes span the operator space of the torus at a primitive twelfth root of unity.**
Let `A² + A⁻² = 1`.  The classes of the empty link and of the bands of heights `[-1, 1]` over the
curves of slopes `(0, 1)`, `(1, 0)` and `(1, 1)` span the operator space of the torus without
marked points. -/
theorem span_operatorSpace_torus (hA : (A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 1)
    {K₁ K₂ K₃ : Skein.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (punctured (∅ : Set (Circle × Circle)) × ℝ)}
    (hK₁ : shadow K₁ = Skein.torusCurve 0 1 ×ˢ Icc (-1 : ℝ) 1)
    (hK₂ : shadow K₂ = Skein.torusCurve 1 0 ×ˢ Icc (-1 : ℝ) 1)
    (hK₃ : shadow K₃ = Skein.torusCurve 1 1 ×ˢ Icc (-1 : ℝ) 1) :
    Submodule.span ℂ (range ![OperatorSpace.mk Surface.torusOrientation ∅ A c d ∅,
      OperatorSpace.mk Surface.torusOrientation ∅ A c d K₁,
      OperatorSpace.mk Surface.torusOrientation ∅ A c d K₂,
      OperatorSpace.mk Surface.torusOrientation ∅ A c d K₃]) = ⊤ := by
  have hfam : ![OperatorSpace.mk Surface.torusOrientation ∅ A c d ∅,
      OperatorSpace.mk Surface.torusOrientation ∅ A c d K₁,
      OperatorSpace.mk Surface.torusOrientation ∅ A c d K₂,
      OperatorSpace.mk Surface.torusOrientation ∅ A c d K₃] =
      (relations (Skein.thickenedOrientation
        (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle)))))
        A c d).mkQ ∘ ![1, puncturedSlopeClass A 0 1, puncturedSlopeClass A 1 0,
          puncturedSlopeClass A 1 1] := by
    funext i
    fin_cases i
    · change _ = Submodule.Quotient.mk (1 : Skein.SkeinAlgebra
        (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle)))) ℂ A)
      rw [Skein.SkeinAlgebra.one_def]
      rfl
    · change _ = Submodule.Quotient.mk (puncturedSlopeClass A 0 1)
      rw [← mk_eq_puncturedSlopeClass A hK₁]
      rfl
    · change _ = Submodule.Quotient.mk (puncturedSlopeClass A 1 0)
      rw [← mk_eq_puncturedSlopeClass A hK₂]
      rfl
    · change _ = Submodule.Quotient.mk (puncturedSlopeClass A 1 1)
      rw [← mk_eq_puncturedSlopeClass A hK₃]
      rfl
  have key : Submodule.span ℂ (range ((relations (Skein.thickenedOrientation
      (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle)))))
      A c d).mkQ ∘ ![1, puncturedSlopeClass A 0 1, puncturedSlopeClass A 1 0,
        puncturedSlopeClass A 1 1])) = ⊤ := by
    rw [range_comp, ← Submodule.map_span, ← bot_sup_eq (a := Submodule.map _ _),
      ← Submodule.mkQ_map_self (relations (Skein.thickenedOrientation
        (Surface.torusOrientation.restrictOpens (punctured (∅ : Set (Circle × Circle))))) A c d),
      ← Submodule.map_sup, relations_eq_radical, radical_sup_span_puncturedSlopeClass A hA,
      Submodule.map_top, Submodule.range_mkQ]
  rw [hfam]
  exact key

/-- **The operator space of the torus at a primitive twelfth root of unity has dimension four.**
Let `A² + A⁻² = 1`.  The classes of the empty link and of the bands over the curves of slopes
`(0, 1)`, `(1, 0)` and `(1, 1)` form a basis of the operator space of the torus without marked
points: it has the dimension of the algebra of endomorphisms of a plane. -/
theorem finrank_operatorSpace_torus (hA : (A : ℂ) ^ 2 + ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 1) :
    Module.finrank ℂ (OperatorSpace Surface.torusOrientation (∅ : Set (Circle × Circle)) A c d) =
      4 := by
  obtain ⟨K₁, hK₁⟩ := exists_framedLink_shadow_eq_torusCurve_prod_Icc
    (isCoprime_one_right : IsCoprime (0 : ℤ) 1) (show (-1 : ℝ) < 1 by norm_num)
  obtain ⟨K₂, hK₂⟩ := exists_framedLink_shadow_eq_torusCurve_prod_Icc
    (isCoprime_one_left : IsCoprime (1 : ℤ) 0) (show (-1 : ℝ) < 1 by norm_num)
  obtain ⟨K₃, hK₃⟩ := exists_framedLink_shadow_eq_torusCurve_prod_Icc
    (isCoprime_one_left : IsCoprime (1 : ℤ) 1) (show (-1 : ℝ) < 1 by norm_num)
  have hli := linearIndependent_operatorSpace_torus c d
    (pow_six_eq_neg_one_of_sq_add_sq A hA) hK₁ hK₂ hK₃
  have hsp := span_operatorSpace_torus A c d hA hK₁ hK₂ hK₃
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp.ge), Fintype.card_fin]

end TwelfthRoot

end QuantumRep
