import Canon.Lemmas.StatementNotions.WebsterWilliamson.GradedUnique
import Canon.Lemmas.StatementNotions.WebsterWilliamson.PureSheaves
import Canon.Lemmas.StatementNotions.WebsterWilliamson.RationalOrthogonality
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.StratumMaps

/-!
# The local chromatographic complex

The graded pieces of a weight filtration form the local chromatographic complex. Two weight
filtrations with pieces that are constant on the strata give the same complex.

## Main results

* `WebsterWilliamson.IsGradedComplex.nonempty_iso_of_isConstantPure`
-/

open CategoryTheory Limits

noncomputable section

namespace WebsterWilliamson

open Charts

section

variable {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- Maps vanish if those between shifted objects do. -/
theorem hom_eq_zero_of_shift {K L : C} {a b l : ℤ} (h : ∀ g : K⟦a⟧ ⟶ (L⟦b⟧)⟦a + l - b⟧, g = 0)
    (f : K ⟶ L⟦l⟧) : f = 0 := by
  let e := (shiftFunctorAdd' C l a (a + l) (by lia)).symm ≪≫
    shiftFunctorAdd' C b (a + l - b) (a + l) (by lia)
  refine (shiftFunctor C a).map_injective ((cancel_mono (e.hom.app L)).1 ?_)
  rw [Functor.map_zero, zero_comp]
  exact h _

end

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {K L : RationalComplex (braidStack w k) F E}

theorem Charts.IsPerverse.eq_zero_of_shift {a b l : ℤ} (hK : IsPerverse (K⟦a⟧))
    (hL : IsPerverse (L⟦b⟧)) (h : a + l < b) (f : K ⟶ L⟦l⟧) : f = 0 :=
  hom_eq_zero_of_shift (fun g ↦ hK.eq_zero hL (a := a + l - b) (by lia) g) f

variable {B : RationalComplex (braidStack w k) F E}
  {M M' : CochainComplex (RationalComplex (braidStack w k) F E) ℤ}

/-- The graded pieces are shifted perverse. -/
theorem isPerverse_pieces {d p : ℤ} (h : IsPerverse ((M.X p)⟦d - p⟧)) :
    IsPerverse ((pieces M p)⟦d⟧) :=
  IsPerverse.prop_of_iso ((shiftFunctorAdd' _ (-p) d (d - p) (by lia)).app _) h

/-- Two weight filtrations, whose pieces are constant on the strata and perverse up to the same
shift, have isomorphic complexes of pieces. -/
theorem IsGradedComplex.nonempty_iso_of_isConstantPure {d : ℤ} (hM : IsGradedComplex B M)
    (hM' : IsGradedComplex B M')
    (h : ∀ p, IsPerverse ((M.X p)⟦d - p⟧) ∧ IsConstantPure (-p) ((M.X p)⟦-p⟧))
    (h' : ∀ p, IsPerverse ((M'.X p)⟦d - p⟧) ∧ IsConstantPure (-p) ((M'.X p)⟦-p⟧)) :
    Nonempty (M ≅ M') := by
  have orth {M M' : CochainComplex (RationalComplex (braidStack w k) F E) ℤ}
      (h : ∀ p, IsPerverse ((M.X p)⟦d - p⟧) ∧ IsConstantPure (-p) ((M.X p)⟦-p⟧))
      (h' : ∀ p, IsPerverse ((M'.X p)⟦d - p⟧) ∧ IsConstantPure (-p) ((M'.X p)⟦-p⟧)) (l : ℤ)
      (hl : l = 0 ∨ l = -1) : Steps.IsOrthogonal l (pieces M) (pieces M') := by
    intro p q hq f
    obtain rfl | rfl := hl
    · refine (cancel_mono ((shiftFunctorZero _ ℤ).hom.app _)).1 (Eq.trans ?_ zero_comp.symm)
      refine (shiftFunctor _ d).map_injective (Eq.trans ?_ (Functor.map_zero _ _ _).symm)
      exact (isPerverse_pieces (h p).1).eq_zero_of_hasStratumWeights (isPerverse_pieces (h' q).1)
        ((h p).2.isDualPure.1.shift d) ((h' q).2.hasConstantWeightGE.shift d) (by lia) _
    · exact (isPerverse_pieces (h p).1).eq_zero_of_shift (isPerverse_pieces (h' q).1) (by lia) f
  exact hM.nonempty_iso hM' (fun l hl ↦ ⟨orth h h' l hl, orth h' h l hl⟩)
    (orth h h _ (.inr rfl)) (orth h' h' _ (.inr rfl))

end WebsterWilliamson
