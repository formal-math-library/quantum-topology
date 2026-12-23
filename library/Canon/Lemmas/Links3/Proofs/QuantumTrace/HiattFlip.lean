import Canon.Lemmas.QuantumTrace.Flip.FlipFormulaHom

/-!
# The flip formula and Hiatt's coordinate change

`Skein.ChekhovFock.IsHiattFlip` says when an isomorphism between two square root fraction algebras
is Hiatt's coordinate change for a diagonal exchange.  The proofs about quantum traces use three
maps on the side of Laurent polynomials: `flipValue`, the value on a monomial, its linear extension
`flipFormula`, and the restriction `flipFormulaHom` to balanced Laurent polynomials.

## Main results

* `isHiattFlip_iff_flipValue`: an isomorphism is Hiatt's coordinate change exactly when its values
  on balanced monomials are those of `flipValue`.
* `isHiattFlip_iff_flipFormula`: the same with `flipFormula` and balanced Laurent polynomials.
* `isHiattFlip_iff_flipFormulaHom`: the same with the homomorphism `flipFormulaHom`.
* `existsUnique_coe_eq_flipFormulaHom`: exactly one isomorphism of the square root fraction algebras
  extends `flipFormulaHom`, and it is Hiatt's coordinate change.
-/

namespace Published3.Links.HiattFlip

open Skein Skein.ChekhovFock Skein.QuantumTorus

section

variable {F E : Type*} [Fintype F] [DecidableEq F] [DecidableEq E] {R : Type*} [CommRing R]
  [IsDomain R] (ω : Rˣ) (side side' : F → Fin 3 → E) (f₁ : F) (k₁ : Fin 3) (f₂ : F)
  (k₂ : Fin 3) (θ : balancedFraction ω side' ≃ₐ[R] balancedFraction ω side)

/-- **Values on monomials agree**: an isomorphism of the square root fraction algebras is Hiatt's
coordinate change for a diagonal exchange exactly when its value on each balanced monomial is the
`flipValue` of the exponent. -/
theorem isHiattFlip_iff_flipValue : IsHiattFlip ω side side' f₁ k₁ f₂ k₂ θ ↔
    f₁ ≠ f₂ ∧ side f₁ k₁ = side f₂ k₂ ∧ side' = Surface.flipSide side f₁ k₁ f₂ k₂ ∧
      ∀ k (hk : k ∈ Surface.balancedExponents side'),
        (θ ⟨toFractionField ω (Surface.edgeForm side') (monomial ω side' k),
          toFractionField_mem_balancedFraction ω side' (monomial_mem_balanced ω side' hk)⟩ :
            QuantumTorus.FractionField R ω (Surface.edgeForm side)) =
          flipValue ω side f₁ k₁ f₂ k₂ k := by
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine forall₂_congr fun k hk => ⟨fun h => h _ rfl, fun h x hx => ?_⟩
  rw [← flipValue, ← h]
  exact congrArg (fun y => (θ y : QuantumTorus.FractionField R ω (Surface.edgeForm side)))
    (show x = ⟨_, toFractionField_mem_balancedFraction ω side' (monomial_mem_balanced ω side' hk)⟩
      from Subtype.ext hx)

/-- **Values on Laurent polynomials agree**: an isomorphism of the square root fraction algebras is
Hiatt's coordinate change for a diagonal exchange exactly when it is `flipFormula` on the balanced
Laurent polynomials. -/
theorem isHiattFlip_iff_flipFormula : IsHiattFlip ω side side' f₁ k₁ f₂ k₂ θ ↔
    f₁ ≠ f₂ ∧ side f₁ k₁ = side f₂ k₂ ∧ side' = Surface.flipSide side f₁ k₁ f₂ k₂ ∧
      ∀ P (hP : P ∈ balanced ω side'),
        (θ ⟨toFractionField ω (Surface.edgeForm side') P,
          toFractionField_mem_balancedFraction ω side' hP⟩ :
            QuantumTorus.FractionField R ω (Surface.edgeForm side)) =
          flipFormula ω side side' f₁ k₁ f₂ k₂ P := by
  constructor
  · exact fun h => ⟨h.1, h.2.1, h.2.2.1, fun P hP => h.coe_apply_eq_flipFormula hP _ rfl⟩
  · rw [isHiattFlip_iff_flipValue]
    exact fun h => ⟨h.1, h.2.1, h.2.2.1, fun k hk => by
      rw [h.2.2.2 _ (monomial_mem_balanced ω side' hk), flipFormula_monomial]⟩

end

variable {F E : Type*} [Fintype F] [DecidableEq F] [DecidableEq E] [Finite E] {R : Type*}
  [CommRing R] [IsDomain R] (ω : Rˣ) {side side' : F → Fin 3 → E} {f₁ f₂ : F} {k₁ k₂ : Fin 3}
  (hf : f₁ ≠ f₂) (h₁₂ : side f₁ k₁ = side f₂ k₂)
  (hi : ∀ f k, side f k = side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂))
  (hside : side' = Surface.flipSide side f₁ k₁ f₂ k₂)

/-- **The homomorphism agrees**: for the exchange of a diagonal that is a side at two places only,
an isomorphism of the square root fraction algebras is Hiatt's coordinate change exactly when it
extends `flipFormulaHom`. -/
theorem isHiattFlip_iff_flipFormulaHom
    (θ : balancedFraction ω side' ≃ₐ[R] balancedFraction ω side) :
    IsHiattFlip ω side side' f₁ k₁ f₂ k₂ θ ↔ ∀ P : balanced (R := R) ω side',
      (θ ⟨toFractionField ω (Surface.edgeForm side') P.1,
        toFractionField_mem_balancedFraction ω side' P.2⟩ :
          QuantumTorus.FractionField R ω (Surface.edgeForm side)) =
        flipFormulaHom ω hf h₁₂ hi hside P := by
  rw [isHiattFlip_iff_flipFormula]
  exact ⟨fun h P => h.2.2.2 P P.2, fun h => ⟨hf, h₁₂, hside, fun P hP => h ⟨P, hP⟩⟩⟩

/-- Hiatt's coordinate change for the exchange of a diagonal that is a side at two places only is
the one isomorphism of the square root fraction algebras that extends `flipFormulaHom`. -/
theorem existsUnique_coe_eq_flipFormulaHom :
    ∃! θ : balancedFraction ω side' ≃ₐ[R] balancedFraction ω side,
      ∀ P : balanced (R := R) ω side',
        (θ ⟨toFractionField ω (Surface.edgeForm side') P.1,
          toFractionField_mem_balancedFraction ω side' P.2⟩ :
            QuantumTorus.FractionField R ω (Surface.edgeForm side)) =
          flipFormulaHom ω hf h₁₂ hi hside P := by
  simp only [← isHiattFlip_iff_flipFormulaHom]
  obtain ⟨θ, hθ⟩ := exists_isHiattFlip (R := R) ω hf h₁₂ hi hside
  refine ⟨θ, hθ, fun η hη => AlgEquiv.ext fun x => ?_⟩
  have h : η.toAlgHom = θ.toAlgHom := algHom_ext_balancedFraction ω side' fun k hk x hx =>
    Subtype.ext ((hη.2.2.2 k hk x hx).trans (hθ.2.2.2 k hk x hx).symm)
  exact DFunLike.congr_fun h x

end Published3.Links.HiattFlip
