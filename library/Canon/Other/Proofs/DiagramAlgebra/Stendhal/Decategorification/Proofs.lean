import Canon.Other.Proofs.DiagramAlgebra.Stendhal.EulerForm
import Canon.Other.Proofs.QuantumGroup.TensorShapovalovForm
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.StandardVectorLift
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.StandardVectorMap

/-!
# The Grothendieck group of a tensor product algebra: proof
-/

noncomputable section

namespace Canon

open QuantumGroup GradedProjective TensorProductAlgebra HighestWeightTensor
open scoped RatFunc TensorProduct

universe u v

attribute [local instance] KLR.laurentAlgebra

/-- There is exactly one map from `K₀(T^lam)` to the tensor product that sends the classes of
triples to standard vectors; it is an isomorphism onto the integral form that turns the Euler form
into the twisted Shapovalov form.

Route: the proof of Theorem 4.38: Lemma 4.36 is `eval₂_gdim`, its red case by the corner of the
last red strand (Proposition 4.19), its black case by the exact sequence of the last strand in
place of adjunction with `E i` (Theorem 4.31); the non-degeneracy of the form is
`eq_zero_of_forall_standardVector`; Lemma 4.37 is `exists_smul_mem_span_classOfList` with
`eq_top_of_appendRed_appendBlack`, proved by indecomposables with a tail of one colour in place of
the one red strand case of Lauda–Vazirani and Proposition 4.16, with `splitsModulo_appendRed` for
Proposition 4.19; these classes map to the divided standard vectors, which span the integral form
(`span_dividedStandardVector`, `range_eq_integralForm_of_map`); departure:
injectivity is not a count of indecomposables by crystals (Proposition 3.21 and Lauda–Vazirani),
but comes from the inverse over `ℚ(q)`, `exists_standardVectorLift`, which exists as classes
satisfy the Serre relations and those across a red strand (`sum_classOfList_red_eq_zero`). -/
theorem exists_tensorProductDecategorification_proved {I : Type u} {D : CartanDatum I} {k : Type v}
    [Field k] (P : KLRParameters D k) {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) :
    ∃ η : TensorProductAlgebra.K0 P lam →ₗ[LaurentPolynomial ℤ] HighestWeightTensor D lam,
      (∀ (ν : I →₀ ℕ) (w : Stendhal.Triple ν ℓ),
        η (TensorProductAlgebra.K0.of P lam (TensorProductAlgebra.projective P lam w)) =
          HighestWeightTensor.standardVector D lam w.val) ∧
      (∀ η' : TensorProductAlgebra.K0 P lam →ₗ[LaurentPolynomial ℤ] HighestWeightTensor D lam,
        (∀ (ν : I →₀ ℕ) (w : Stendhal.Triple ν ℓ),
          η' (TensorProductAlgebra.K0.of P lam (TensorProductAlgebra.projective P lam w)) =
            HighestWeightTensor.standardVector D lam w.val) → η' = η) ∧
      Function.Injective η ∧
      LinearMap.range η = HighestWeightTensor.integralForm D lam ∧
      ∀ x y : TensorProductAlgebra.K0 P lam,
        HighestWeightTensor.twistedShapovalovForm D lam (η x) (η y) =
          LaurentPolynomial.eval₂ (Int.castRingHom (RatFunc ℚ)) qVar
            (TensorProductAlgebra.eulerForm P lam x y) := by
  simp only [twistedShapovalovForm_eq]
  have hex : ∀ {ℓ : ℕ} (lam : Fin ℓ → I → ℕ),
      ∃ η : TensorProductAlgebra.K0 P lam →ₗ[LaurentPolynomial ℤ] HighestWeightTensor D lam,
        Function.Injective η ∧ ∀ l, η (classOfList P lam l) = standardVector D lam l :=
    fun lam => by
      obtain ⟨ζ, hζ⟩ := exists_standardVectorLift P lam
      exact exists_injective_map_of_lift P lam ζ hζ
  obtain ⟨η, hinj, hη⟩ := hex lam
  have hlist : ∀ η' : TensorProductAlgebra.K0 P lam →ₗ[LaurentPolynomial ℤ]
      HighestWeightTensor D lam,
      (∀ (ν : I →₀ ℕ) (w : Stendhal.Triple ν ℓ),
        η' (TensorProductAlgebra.K0.of P lam (TensorProductAlgebra.projective P lam w)) =
          standardVector D lam w.val) → ∀ l, η' (classOfList P lam l) = standardVector D lam l := by
    intro η' h l
    by_cases hl : Stendhal.redCount l = ℓ
    · obtain ⟨ν, w, rfl⟩ := Stendhal.exists_triple_val.2 hl
      rw [classOfList_val, h]
    · rw [classOfList_of_redCount_ne P lam hl, map_zero,
        standardVector_eq_zero lam (by rwa [← Stendhal.redCount_eq_redStrands])]
  refine ⟨η, fun ν w => by rw [← classOfList_val, hη],
    fun η' h => map_unique P lam hη (hlist η' h), hinj,
    range_eq_integralForm_of_map P (fun lam => (hex lam).imp fun _ h => h.2) hη,
    fun x y => (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)).injective ?_⟩
  exact (eulerSeries_eq_of_map P lam hη x y).symm

end Canon

end
