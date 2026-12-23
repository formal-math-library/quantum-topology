import Canon.Lemmas.MainEquivalence.Parabolic.PoleOrder

/-!
# Larger bounds for poles

Modifications with poles of bounded order have poles of at most any larger order.

## Main results

* `MainEquivalence.HasPolesLE.mono`: the statement.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry AlgebraicGeometry.SchemeTorsor HopfAlgebra
  LanglandsSpectral ClassicalLanglands LanglandsStatement

namespace MainEquivalence

/-- Poles of bounded order have larger bounds. -/
theorem HasPolesLE.mono {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {I : Type u} [Fintype I] {R : Type u} [CommRing R] [Algebra k R]
    {L : Type u} [CommRing L] [HopfAlgebra k L] {A : Type u} [CommRing A] [Algebra k A]
    {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)} {f : R →ₐ[k] A} {n : ℕ}
    {d : Fin n → Fin n → L} {Q : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
    {N : SchemeTorsor ((Spec (.of L)).asOver (Spec (.of k)))
      (X ⊗ (Spec (.of A)).asOver (Spec (.of k)))}
    {off : MapOver (graphsComplementι (paramTuple x f)) (Q.pullback (offToBase x f)) N}
    {a b : I → ℤ} (h : HasPolesLE a d off) (hab : a ≤ b) : HasPolesLE b d off := by
  obtain ⟨v, ψ, hψ, h⟩ := h
  refine ⟨v, ψ, hψ, fun m l hm => (h m (fun i => l i + (b i - a i).toNat) fun i => ?_).trans
    (Submodule.smul_mono_left ?_)⟩
  · have := hm i
    have := Int.toNat_of_nonneg (sub_nonneg.2 (hab i))
    push_cast
    lia
  · exact Finset.prod_le_prod' fun i _ => Ideal.pow_le_pow_right (Nat.le_add_right _ _)

end MainEquivalence
