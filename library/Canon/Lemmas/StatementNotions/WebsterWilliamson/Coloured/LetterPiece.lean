import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.LetterTerms
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.RingPieceMaps

/-!
# Degrees in the ring of the web of a letter

The isomorphism from the bimodule of a crossing, with further variables, to the ring of the web of a
letter preserves the degree.

## Main results

* `WebsterWilliamson.IsLetterWeb.Agree.mem_ringPiece`.
-/

open MvPolynomial Soergel Soergel.Singular Braid Braid.BraidGroup

noncomputable section

namespace WebsterWilliamson

section Roots

variable {N : ℕ} {W : Web N} {R : Type} [CommRing R]

theorem isHomogeneousPoly_rootPoly (S : Finset (Fin N)) :
    IsHomogeneousPoly (weightedHomogeneousSubmodule R fun _ : Fin N ↦ (2 : ℤ)) (2 * S.card)
      (rootPoly R S) := by
  classical
  have : SetLike.GradedMonoid (weightedHomogeneousSubmodule R fun _ : Fin N ↦ (2 : ℤ)) :=
    WeightedHomogeneousSubmodule.gradedMonoid
  induction S using Finset.induction_on with
  | empty =>
    have h := IsHomogeneousPoly.X_pow
      (𝒜 := weightedHomogeneousSubmodule R fun _ : Fin N ↦ (2 : ℤ)) 0
    simpa [rootPoly] using h
  | insert x S hx ih =>
    rw [rootPoly, Finset.prod_insert hx, Finset.card_insert_of_notMem hx]
    convert (IsHomogeneousPoly.X_sub_C (isWeightedHomogeneous_X R _ x)).mul ih using 1
    · push_cast
      ring
    · rfl

/-- The coefficients of a monic polynomial whose roots are variables. -/
theorem isHomogeneousPoly_of_sendsRoots {x : W.Edge} {S : Finset (Fin N)}
    {F : Polynomial (W.ring R)} (h : SendsRoots (W.edgeClass R x) S F) :
    IsHomogeneousPoly (W.ringPiece R) (2 * S.card) F := by
  obtain ⟨P, hP, rfl⟩ := h
  refine fun t ↦ ?_
  rw [Polynomial.coeff_map]
  refine Web.edgeClass_mem_ringPiece ?_
  have h : (P.coeff t).1 = (rootPoly R S).coeff t := by
    rw [← hP, Polynomial.coeff_map]
    rfl
  exact h ▸ isHomogeneousPoly_rootPoly S t

instance : SetLike.GradedMonoid (W.ringPiece R) where
  one_mem := ⟨1, isWeightedHomogeneous_one R _, map_one (Ideal.Quotient.mkₐ R _)⟩
  mul_mem _ _ _ _ := Web.mul_mem_ringPiece

end Roots

namespace IsLetterWeb.Agree

variable {k : Type} [CommRing k] {n N i : ℕ} {μ : Fin n → ℕ} {j : Fin (n - 1)} {K : Fin 3 → Set ℕ}
  {hN : ∑ a, μ a = N} {hN' : ∑ a, (μ ∘ adjSwap n j) a = N} {hν : ∑ a, levelColours μ j i a = N}
  {Ψ : LetterRing k μ j i →ₐ[k] (openWeb (N := N) K).ring k}

theorem coeff_mem {m : ℕ} {g : Fin m → SquareGen (μ (lo n j)) (μ (hi n j)) i} {x : Fin 4}
    {S : Finset (Fin N)} (h : SendsRoots ((openWeb K).edgeClass k x) S
      ((LetterRing.squarePoly k μ j i g).map Ψ.toRingHom)) (r : Fin m) :
    Ψ (LetterRing.square k μ j i (Ideal.Quotient.mk _ (X (g r)))) ∈
      (openWeb (N := N) K).ringPiece k (2 * S.card - 2 * r) := by
  have := isHomogeneousPoly_of_sendsRoots h r
  rwa [Polynomial.coeff_map, LetterRing.squarePoly, Polynomial.coeff_map, coeff_squarePoly] at this

theorem mem_ringPiece (hK : IsLetterWeb μ j i K)
    (h : Agree (B := (openWeb (N := N) K).ring k) K hN hN' hν (.id k _) Ψ) {q : ℤ}
    {z : LetterRing k μ j i} (hz : z ∈ LetterRing.piece k μ j i q) :
    Ψ z ∈ (openWeb (N := N) K).ringPiece k q := by
  have hlh := lo_ne_hi n j
  have hpq (x) := hK.slot_eq_or (hN := hN) (hν := hν) x
  have hpq' (x) := hK.slot_eq_or' (hN' := hN') (hν := hν) x
  have h₁ (y : SquareGen (μ (lo n j)) (μ (hi n j)) i) :
      Ψ (LetterRing.square k μ j i (Ideal.Quotient.mk _ (X y))) ∈
        (openWeb (N := N) K).ringPiece k (squareWeight _ _ i y) := by
    match y with
    | .common r =>
      refine mem_of_eq (coeff_mem h.left.common r) ?_
      rw [card_cableBlock, levelColours_lo, squareWeight]
      ring
    | .leftFirst r =>
      refine mem_of_eq (coeff_mem h.left.first r) ?_
      rw [card_first hlh hpq, card_cableBlock, card_cableBlock, levelColours_lo, squareWeight]
      ring
    | .leftSecond r =>
      refine mem_of_eq (coeff_mem h.left.second r) ?_
      rw [card_cableBlock, squareWeight]
      ring
    | .rightFirst r =>
      refine mem_of_eq (coeff_mem h.right.first r) ?_
      rw [card_first hlh hpq', card_cableBlock, card_cableBlock, levelColours_lo, colour_swap_lo,
        squareWeight]
      ring
    | .rightSecond r =>
      refine mem_of_eq (coeff_mem h.right.second r) ?_
      rw [card_cableBlock, colour_swap_hi, squareWeight]
      ring
  have h₂ (y : OtherVar μ j) : Ψ (LetterRing.other k μ j i (X y)) ∈
      (openWeb (N := N) K).ringPiece k (colourWeight μ y.1) := by
    have := isHomogeneousPoly_of_sendsRoots (h.left.other y.1.1 y.2.1 y.2.2) y.1.2
    rw [Polynomial.coeff_map, LetterRing.otherPoly, coeff_monicOf_fin, dif_pos y.2,
      card_cableBlock] at this
    exact mem_of_eq this (by rw [colourWeight]; ring)
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨q', _, ⟨x, hx, rfl⟩, g, hg, rfl⟩ := hz
    have e₁ : (Ψ.comp (LetterRing.square k μ j i)).comp (Ideal.Quotient.mkₐ k _) =
      aeval fun y ↦ Ψ (LetterRing.square k μ j i (Ideal.Quotient.mk _ (X y))) :=
        algHom_ext fun y ↦ by simp
    have e₂ : Ψ.comp (LetterRing.other k μ j i) =
      aeval fun y ↦ Ψ (LetterRing.other k μ j i (X y)) := algHom_ext fun y ↦ by simp
    have h₁ := aeval_mem h₁ hx
    have h₂ := aeval_mem h₂ hg
    rw [← e₁] at h₁
    rw [← e₂] at h₂
    exact map_mul Ψ _ _ ▸ mem_of_eq (SetLike.GradedMul.mul_mem h₁ h₂) (add_sub_cancel q' q)
  | zero => simp
  | add x y _ _ hx hy => exact map_add Ψ x y ▸ add_mem hx hy
  | smul c x _ hx => exact map_smul Ψ c x ▸ Submodule.smul_mem _ c hx

end IsLetterWeb.Agree

end WebsterWilliamson
