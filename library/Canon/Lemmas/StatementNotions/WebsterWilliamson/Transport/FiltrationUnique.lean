import Canon.Lemmas.StatementNotions.WebsterWilliamson.MixedComplexes
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Page
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.PureSheaves

/-!
# Uniqueness of weight filtrations on the lisse-étale site

The sheaf of a closed braid has only one weight filtration, and so have the constant sheaves on the
closures of strata and the zero complex. A pure complex has a weight filtration with only one graded
piece, so the sheaf of a closed braid with one crossing is not pure.

## Main results

* `WebsterWilliamson.Weil.nonempty_iso_of_isFiltration`: the sheaves of closed braids.
* `WebsterWilliamson.Weil.isZero_graded_of_isFiltration`: the constant sheaves on the closures of
  strata.
* `WebsterWilliamson.not_isPure_one_crossing`
-/

open CategoryTheory Limits Triangulated WebsterWilliamson.SpectralObject
open StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

namespace Weil

/-- The sheaf of a closed braid has only one weight filtration. -/
theorem nonempty_iso_of_isFiltration {r : SquareRoot E k}
    {W W' : SpectralObject (RationalComplex (braidStack w k) F E) EInt}
    (h : IsFiltration IsPerverse IsPure (braidSheaf w F r) W)
    (h' : IsFiltration IsPerverse IsPure (braidSheaf w F r) W') : Nonempty (W ≅ W') :=
  of_rationalComplex_equivalence (braidStack w k) F E fun Ψ _ _ _ _ i ↦
    IsFiltration.nonempty_iso Ψ (isPerverse_obj_iff i) (fun v ↦ isPure_obj_iff i v)
      (nonempty_braidSheaf_iso w F r i.some) WebsterWilliamson.nonempty_iso_of_isFiltration
        (WebsterWilliamson.exists_spectralObject_braidSheaf w F r) h h'

/-- The weight filtration of a pure complex that is constant on the strata has only one graded
piece. -/
theorem isZero_graded_of_isConstantPure
    {Ψ : Charts.RationalComplex (braidStack w k) F E ⥤ RationalComplex (braidStack w k) F E}
    [Ψ.CommShift ℤ] [Ψ.IsTriangulated] [Ψ.IsEquivalence]
    (i : Nonempty (Charts.ofLattice _ F E ⋙ Ψ ≅ toSystemComplex _ F E ⋙ ofLattice _ F E))
    {K₀ : Charts.RationalComplex (braidStack w k) F E} {K : RationalComplex (braidStack w k) F E}
    (e : Nonempty (Ψ.obj K₀ ≅ K)) {W : SpectralObject (RationalComplex (braidStack w k) F E) EInt}
    (h : IsFiltration IsPerverse IsPure K W) {v d : ℤ} (h₀ : Charts.IsPerverse (K₀⟦d⟧))
    (h₀' : Charts.IsConstantPure v K₀) :
    Nonempty (W.graded v ≅ K) ∧ ∀ j ≠ v, IsZero (W.graded j) :=
  IsFiltration.isZero_graded Ψ (isPerverse_obj_iff i) (fun v ↦ isPure_obj_iff i v) e
    WebsterWilliamson.nonempty_iso_of_isFiltration
      (fun _ hX j ↦ ⟨isPerverse_of_isZero hX, isConstantPure_of_isZero hX j⟩)
        (fun _ _ h ↦ h.isDualPure) h₀ h₀' h

/-- The weight filtration of the constant sheaf on the closure of a stratum has only one graded
piece. -/
theorem isZero_graded_of_isFiltration {S : Finset (Fin w.length)} (r : SquareRoot E k) {v : ℤ}
    {W : SpectralObject (RationalComplex (braidStack w k) F E) EInt}
    (h : IsFiltration IsPerverse IsPure (stratumSheaf k F S (r.1 ^ v)) W) :
    Nonempty (W.graded v ≅ stratumSheaf k F S (r.1 ^ v)) ∧ ∀ j ≠ v, IsZero (W.graded j) :=
  of_rationalComplex_equivalence (braidStack w k) F E fun _ _ _ _ _ i ↦
    have h₀ := isPerverse_isConstantPure_stratumSheaf (F := F) (S := S)
      (isWeilNumber_algebraMap_zpow _ r.2 v)
    isZero_graded_of_isConstantPure i (nonempty_stratumSheaf_iso i.some) h h₀.1 h₀.2

/-- The weight filtration of a zero complex has no graded pieces. -/
theorem isZero_graded_of_isZero {K : RationalComplex (braidStack w k) F E} (hK : IsZero K)
    {W : SpectralObject (RationalComplex (braidStack w k) F E) EInt}
    (h : IsFiltration IsPerverse IsPure K W) (j : ℤ) : IsZero (W.graded j) :=
  of_rationalComplex_equivalence (braidStack w k) F E fun Ψ _ _ _ _ i ↦
    have h₀ : IsZero (Ψ.objPreimage K) := (IsZero.iff_id_eq_zero _).2
      (Ψ.map_injective ((hK.of_iso (Ψ.objObjPreimageIso K)).eq_of_src _ _))
    hK.of_iso (isZero_graded_of_isConstantPure i ⟨Ψ.objObjPreimageIso K⟩ h (d := 0)
      (isPerverse_of_isZero ((shiftFunctor _ (0 : ℤ)).map_isZero h₀))
        (isConstantPure_of_isZero h₀ j)).1.some

end Weil

/-- The sheaf of a closed braid with one crossing is not pure. -/
theorem not_isPure_one_crossing (i : Fin (n - 1)) (s : Bool) (r : SquareRoot E k) (v : ℤ) :
    ¬ Weil.IsPure v (Weil.braidSheaf [(i, s)] F r) := fun h ↦ by
  obtain ⟨Ψ, _, _, _, -, j⟩ := exists_rationalComplex_equivalence (braidStack [(i, s)] k) F E
  obtain ⟨e⟩ := nonempty_braidSheaf_iso [(i, s)] F r j.some
  obtain ⟨W, hW, ⟨e₁⟩, -⟩ := IsFiltration.exists_single
    (fun X hX j ↦ ⟨isPerverse_of_isZero hX, isDualPure_of_isZero hX j⟩)
      (isPerverse_braidSheaf _ F r)
        ((isPure_obj_iff j v _).1 ((Weil.IsPure v).prop_of_iso e.symm h))
  obtain ⟨W₀, h₀, -⟩ := exists_spectralObject_braidSheaf [(i, s)] F r
  obtain ⟨e₂⟩ := nonempty_iso_of_isFiltration hW h₀
  obtain ⟨e₃⟩ := nonempty_graded_iso e₂ v
  exact not_isConstantPure_braidSheaf i s r v
    ((Charts.IsConstantPure v).prop_of_iso (e₃.symm ≪≫ e₁) (h₀.2.2.2 v))

end WebsterWilliamson
