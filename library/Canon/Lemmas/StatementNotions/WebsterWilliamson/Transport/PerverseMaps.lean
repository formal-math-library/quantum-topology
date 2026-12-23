import Canon.Lemmas.StatementNotions.WebsterWilliamson.RationalOrthogonality
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Reduction.BraidPerverse
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.BraidSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Perverse

/-!
# Maps between perverse complexes on the lisse-étale site

## Main results

* `WebsterWilliamson.eq_zero_of_isPerverse`: there are no maps of negative degree.
* `WebsterWilliamson.isPerverse_stratumSheaf`: constant sheaves on the closures of strata.
* `WebsterWilliamson.isPerverse_shift_braidSheaf`: the sheaves of closed braids.
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson

namespace WebsterWilliamson

/-- A full functor keeps the property that there are no maps between two objects. -/
theorem eq_zero_of_full {C D : Type*} [Category* C] [Category* D] [HasZeroMorphisms C]
    [HasZeroMorphisms D] (Ψ : C ⥤ D) [Ψ.Full] {X Y : C} {X' Y' : D} (e : Ψ.obj X ≅ X')
    (e' : Ψ.obj Y ≅ Y') (h : ∀ g : X ⟶ Y, g = 0) (f : X' ⟶ Y') : f = 0 := by
  have h' : e.hom ≫ f ≫ e'.inv = 0 := by
    rw [← Ψ.map_preimage (e.hom ≫ f ≫ e'.inv), h (Ψ.preimage _), ← h (Ψ.preimage 0),
      Ψ.map_preimage]
  simpa [← cancel_epi e.hom, ← cancel_mono e'.inv] using h'

open Charts

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- There are no maps of negative degree between perverse complexes. -/
theorem eq_zero_of_isPerverse {K L : Weil.RationalComplex (braidStack w k) F E}
    (hK : Weil.IsPerverse K) (hL : Weil.IsPerverse L) {a : ℤ} (ha : a < 0) (f : K ⟶ L⟦a⟧) :
    f = 0 := by
  obtain ⟨Ψ, _, _, _, -, h⟩ := exists_rationalComplex_equivalence (braidStack w k) F E
  have key {M : Weil.RationalComplex (braidStack w k) F E} (hM : Weil.IsPerverse M) :
      IsPerverse (Ψ.objPreimage M) := (isPerverse_obj_iff h _).1
    (Weil.IsPerverse.prop_of_iso (Ψ.objObjPreimageIso M).symm hM)
  exact eq_zero_of_full Ψ (Ψ.objObjPreimageIso K)
    ((Ψ.commShiftIso a).app _ ≪≫ (shiftFunctor _ a).mapIso (Ψ.objObjPreimageIso L))
      (fun g ↦ (key hK).eq_zero (key hL) ha g) f

/-- The constant sheaf on the closure of a stratum of dimension `d` is perverse after the shift
by `d`. -/
theorem isPerverse_stratumSheaf {S : Finset (Fin w.length)} (u : (IntegerRing E)ˣ) {d : ℕ}
    (hd : stratumDim k S = d) :
    Weil.IsPerverse ((Weil.stratumSheaf k F S u)⟦(d : ℤ)⟧) := by
  obtain ⟨e⟩ := nonempty_shift_closureComplex_iso (k := k) (F := F)
    (scalarAut (adicQuotients ℓ (IntegerRing E)) u) S d
  have (m : ℕᵒᵖ) : Finite ((adicQuotients ℓ (IntegerRing E)).obj m) :=
    QuotientStack.finite_quotient_span_pow ℓ (IntegerRing E) m.unop
  exact Weil.hasLattice_stratumSheaf _ (ObjectProperty.prop_of_iso _ e.symm
    ⟨Weil.isConstructibleAlongStrata_closureComplex _ S d,
      Weil.isPerverseAlongStrata_closureComplex u hd⟩)

variable (w F) in
/-- The sheaf of a closed braid is perverse up to a shift. -/
theorem isPerverse_shift_braidSheaf (r : SquareRoot E k) :
    Weil.IsPerverse ((Weil.braidSheaf w F r)⟦(w.length * (n + 1) + n : ℤ)⟧) := by
  obtain ⟨Ψ, _, _, _, -, h⟩ := exists_rationalComplex_equivalence (braidStack w k) F E
  obtain ⟨e⟩ := nonempty_braidSheaf_iso w F r h.some
  exact Weil.IsPerverse.prop_of_iso ((Ψ.commShiftIso _).app _ ≪≫ (shiftFunctor _ _).mapIso e)
    ((isPerverse_obj_iff h _).2 (isPerverse_braidSheaf w F r))

end WebsterWilliamson
