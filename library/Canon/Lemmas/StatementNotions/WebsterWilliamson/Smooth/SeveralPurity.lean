import Canon.Lemmas.StatementNotions.WebsterWilliamson.ConstantStrata

/-!
# Purity for several functions

Let each function of a finite sequence be a smooth coordinate of the common zeros of the functions
before it in a closed substack. Take the derived sections of a constant sheaf on the closed substack
with support in the zeros of one function after the other. They are the constant sheaf on the common
zeros, with a Tate twist and a shift for every function.

## Main results

* `WebsterWilliamson.nonempty_foldr_closedPart_locallyConstantSheaf_iso`
-/

open CategoryTheory DerivedCategory StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {O : Type}
  [CommRing O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O] [Module.Projective ℤ_[ℓ] O]
  [HasFrobeniusForm ℤ_[ℓ] O]

/-- **Purity** for several functions. -/
theorem nonempty_foldr_closedPart_locallyConstantSheaf_iso {q : Oˣ} (hq : (q : O) = Nat.card k)
    {r : ℕ} {c : Fin r → SemiInvariant S} {Z : Set (SemiInvariant S)}
    (hc : ∀ (p : Chart S F) (i : Fin r), IsSmoothCoordinate F
      (Ideal.Quotient.mk (p.locusIdeal (Z ∪ c '' Set.Iio i)) ((c i).value p.point))) (u : Oˣ)
    (d : ℤ) :
    Nonempty ((List.ofFn c).reverse.foldr (fun c ↦ (closedPart F O c.openPart true).obj)
        (((Plus.singleFunctor _ 0).obj
          (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u) Z))⟦d⟧) ≅
      ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O)
        (scalarAut _ (q ^ r * u)) (Z ∪ Set.range c)))⟦d - 2 * r⟧) := by
  induction r with
  | zero =>
    simp only [List.ofFn_zero, Set.range_eq_empty, Set.union_empty, Nat.cast_zero, mul_zero,
      sub_zero, pow_zero, one_mul]
    exact ⟨Iso.refl _⟩
  | succ r ih =>
    obtain ⟨e⟩ := ih (c := c ∘ Fin.castSucc) fun p i ↦ by
      rw [Set.image_comp, Fin.image_castSucc_Iio]
      exact hc p i.castSucc
    have h : Set.range (c ∘ Fin.castSucc) = c '' Set.Iio (Fin.last r) := by
      rw [Set.range_comp]
      exact congrArg _ (Set.ext fun i ↦ Fin.exists_castSucc_eq.trans Fin.lt_last_iff_ne_last.symm)
    have h' : Z ∪ Set.range c = insert (c (Fin.last r)) (Z ∪ Set.range (c ∘ Fin.castSucc)) := by
      rw [h, ← Set.union_insert, ← Set.image_insert_eq, Set.Iio_insert, ← Fin.top_eq_last,
        Set.Iic_top, Set.image_univ]
    obtain ⟨e'⟩ := nonempty_closedPart_insert_iso F ℓ (c := c (Fin.last r)) (u := q ^ r * u)
      (v := q ^ (r + 1) * u) (by rw [pow_succ', mul_assoc, Units.val_mul, hq])
      (Z := Z ∪ Set.range (c ∘ Fin.castSucc)) fun p ↦ h ▸ hc p (Fin.last r)
    rw [List.ofFn_succ', List.concat_eq_append, List.reverse_concat, List.foldr_cons, h']
    exact ⟨(closedPart F O (c (Fin.last r)).openPart true).mapIso e ≪≫
      rightDerivedShiftIso _ _ _ ≪≫ (shiftFunctor _ _).mapIso e' ≪≫
        (shiftFunctorAdd' _ (-2) _ _ (by push_cast; ring)).symm.app _⟩

end WebsterWilliamson
