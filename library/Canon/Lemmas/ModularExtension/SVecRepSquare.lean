import Canon.Lemmas.ModularExtension.SVecToricSquare

/-!
# A diagonal condensation over a base whose Müger centre is larger than `sVec`

The product `B = sVec ⊠ Rep(ℤ/2)` of super vector spaces and the representations of `ℤ/2`,
the graded vector spaces on `(ℤ/2)^2` with braiding `(-1)^(a a')`, has a transparent fermion,
the line `(1, 0)`, but all its objects are transparent.  The square `T ⊠ T` of the toric code
is a modular extension of it, and the condensation of the diagonal fermion in the product of
`T ⊠ T` with the toric code gives `T ⊠ T` back, as over a base with Müger centre `sVec`:

* `TensorCat.VecG.isDiagonalCondensation_sVecRep_toric`: the square of the toric code, as an
  extension of `sVec ⊠ Rep(ℤ/2)`, is the diagonal condensation of itself and the toric code
  along the line `(1, 0)`.

So the condensation alone does not see that the Müger centre of the base is larger than
`sVec`.
-/

open CategoryTheory MonoidalCategory Limits groupCohomology

namespace TensorCat

namespace VecG

/-- **The diagonal condensation over `sVec ⊠ Rep(ℤ/2)`**, in the model: let
`B = sVec ⊠ Rep(ℤ/2)` be embedded in the square `T ⊠ T` of the toric code by
`(a, b) ↦ (a, a, b, 0)`.  Then `T ⊠ T`, with this embedding, is the diagonal condensation of
itself and the toric code along the transparent fermion `(1, 0)` of `B`: the Deligne product
is the category of `(ℤ/2)^6`-graded vector spaces, the condensed algebra is
`𝟙 ⊕ δ_((1,1,0,0),(1,1))`, and its local modules are free on the image of
`p ↦ (p, (p₁ + p₂, 0))`. -/
theorem isDiagonalCondensation_sVecRep_toric :
    IsDiagonalCondensation (pushforward (sVecRepToToricSq ℂ).toCocycleHom)
      (ofSVec (sVecToToric ℂ)) (pushforward (sVecRepToToricSq ℂ).toCocycleHom)
      (single ℂ (mulAbelianCocycles₃.toCocycle (sVecRepCocycle ℂ))
        (Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2))) := by
  refine isDiagonalCondensation_of_section_of_fermion (sVecRepToToricSq ℂ) (sVecToToric ℂ)
    (sVecRepToToricSq ℂ) toricSqToricSection (Multiplicative.ofAdd (1, 0)) (by decide)
    ?_ (fun _ _ _ => rfl) (fun _ _ _ => rfl) (by decide) (by decide)
    (fun p q h => congrArg Prod.fst h) (fun g => g.2.toAdd.2 = 0) ?_ (fun _ => rfl) ?_ ?_
  · rw [sVecRepCocycle_braid]
    change zsign ℂ (1 * 1) = -1
    rw [mul_one, zsign_one]
  · intro g
    have h : ∀ y : ZMod 2, y + 1 = 0 ↔ ¬ y = 0 := by decide
    exact h g.2.toAdd.2
  · intro g hg hp
    have hp' := (prod_toricSq_toric_pairing_diag g).symm.trans hp
    rw [zsign_eq_one_iff ℂ two_ne_zero] at hp'
    refine ⟨g.1, Prod.ext rfl ?_⟩
    have h : ∀ a b c d : ZMod 2, d = 0 → a + b + (c + d) = 0 → (a + b, (0 : ZMod 2)) = (c, d) := by
      decide
    exact congrArg Multiplicative.ofAdd (h _ _ _ _ hg hp')
  · intro h
    refine (prod_toricSq_toric_pairing_diag _).trans ?_
    have h0 : ∀ a b : ZMod 2, a + b + (a + b + 0) = 0 := by decide
    exact (congrArg (zsign ℂ) (h0 _ _)).trans (zsign_zero ℂ)

end VecG

end TensorCat
