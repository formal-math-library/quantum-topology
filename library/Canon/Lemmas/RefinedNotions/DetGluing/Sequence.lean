/-
The isomorphisms of determinant lines that the cohomology of a glued surface gives.
-/
import Canon.StatementNotions.OpenModuli.DetLine
import Canon.StatementNotions.OpenModuli.GluingSequence
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Determinant lines and the Mayer–Vietoris sequence

Two pieces `S` and `T` cover a surface `Z`, and `A` is their common part, a union of collars of open
boundaries.  As `H¹(A)` is zero, their Mayer–Vietoris sequence is
`0 → H⁰(Z) → H⁰(T) ⊕ H⁰(S) → H⁰(A) → H¹(Z) → H¹(T) ⊕ H¹(S) → 0`.  It makes the determinant line of
`Z` the tensor product of those of `T` and `S`.  For disjoint pieces this is simpler, as the
cohomology of `Z` is the direct sum of that of the pieces.

The order of the factors in the lines is a convention, which decides the signs.

## Main definitions

* `RefinedNotions.DetGluing.MayerVietorisBases`: bases that are adapted to this sequence.
* `RefinedNotions.DetGluing.IsMayerVietoris`: the isomorphism of determinant lines that the sequence
  gives.
* `RefinedNotions.DetGluing.IsDirectSum`: the isomorphism of determinant lines for disjoint pieces.
* `RefinedNotions.DetGluing.lineSign`: the exponent of a sign by which lines are rescaled.
-/

open AlgebraicTopology Module Set StatementNotions.OpenModuli
open scoped TensorProduct

universe u v

noncomputable section

namespace RefinedNotions.DetGluing

variable {S T Z : Type u} [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace Z] {A : Set S}
  {B : Set T} {C : Set Z}

/-- The cohomology groups of a space with integer coefficients. -/
abbrev Cohomology (S : Type u) [TopologicalSpace S] (n : ℕ) : Type u :=
  relativeCohomology ℤ S ℤ ∅ n

/-- The pullback of cohomology classes. -/
abbrev pullback (n : ℕ) (f : C(S, T)) : Cohomology T n →ₗ[ℤ] Cohomology S n :=
  relativeCohomology.map ℤ ℤ n f (mapsTo_empty f ∅)

/-- Bases that are adapted to the Mayer–Vietoris sequence
`0 → H⁰(Z) → H⁰(T) ⊕ H⁰(S) → H⁰(A) → H¹(Z) → H¹(T) ⊕ H¹(S) → 0` of the pieces `f : S → Z` and
`g : T → Z` with the common part `A`, which `k` includes in `T`: the maps of the sequence take the
members of one basis that they do not annihilate to members of the next one.  The map to `H¹(Z)` is
the connecting map `H⁰(A) → H¹(S, A)`, followed by the extension of classes by zero.  The next group
`H¹(A)` is zero for collars of open boundaries.

See more: costello-tcft-calabi-yau p.19 -/
structure MayerVietorisBases (f : C(S, Z)) (g : C(T, Z)) (k : C(A, T)) (m l r e : ℕ) where
  /-- The basis of `H⁰(Z)`. -/
  whole₀ : Basis (Fin m) ℤ (Cohomology Z 0)
  /-- The basis of `H⁰(T) ⊕ H⁰(S)`. -/
  pieces₀ : Basis (Fin (m + l)) ℤ (Cohomology T 0 × Cohomology S 0)
  /-- The basis of `H⁰(A)`. -/
  common : Basis (Fin (r + l)) ℤ (Cohomology A 0)
  /-- The basis of `H¹(Z)`. -/
  whole₁ : Basis (Fin (r + e)) ℤ (Cohomology Z 1)
  /-- The basis of `H¹(T) ⊕ H¹(S)`. -/
  pieces₁ : Basis (Fin e) ℤ (Cohomology T 1 × Cohomology S 1)
  restrict₀ i : (pullback 0 g (whole₀ i), pullback 0 f (whole₀ i)) = pieces₀ (i.castAdd l)
  difference (i : Fin l) : pullback 0 ((ContinuousMap.id S).restrict A) (pieces₀ (i.natAdd m)).2 -
    pullback 0 k (pieces₀ (i.natAdd m)).1 = common (i.natAdd r)
  connecting (i : Fin r) : IsExtension f g
    (relativeCohomology.connecting ℤ ℤ A ∅ 0 (common (i.castAdd l))) (whole₁ (i.castAdd e))
  restrict₁ (i : Fin e) :
    (pullback 1 g (whole₁ (i.natAdd r)), pullback 1 f (whole₁ (i.natAdd r))) = pieces₁ i

/-- The bases `t` of `V` and `s` of `W` give the same generator of `det (V ⊕ W)` as the basis `x`:
the determinant of the change of bases is `1`. -/
def IsSplit {V W : Type u} [AddCommGroup V] [AddCommGroup W] {m n k : ℕ} (t : Basis (Fin m) ℤ V)
    (s : Basis (Fin n) ℤ W) (x : Basis (Fin k) ℤ (V × W)) : Prop :=
  ∃ h : m + n = k, ((t.prod s).reindex (finSumFinEquiv.trans (finCongr h))).det x = 1

variable {K : Type v} [CommRing K] {d : ℤ}

/-- The isomorphism `φ` of determinant lines is the one that the Mayer–Vietoris sequence gives: at
adapted bases the coordinate of `φ (t ⊗ₜ s)` is the product of those of `t` and `s`, up to the sign
of two exchanges of factors: `det (H⁰(S) ⊕ H⁰(A))` changes places with
`det H⁰(T) ⊗ (det H¹(T))⁻¹`, and the part of `det H⁰(A)` that goes to `H¹(Z)` with `det H⁰(Z)`.  The
outgoing boundaries `C` of `Z` are those of `T`, and `A` consists of those of `S`.

See more: costello-tcft-calabi-yau p.19 -/
def IsMayerVietoris (f : C(S, Z)) (g : C(T, Z))
    (φ : surfaceLine K d B ⊗[K] surfaceLine K d A ≃ₗ[K] surfaceLine K d C) : Prop :=
  ∀ {k : C(A, T)} {m l r e : ℕ} (x : MayerVietorisBases f g k m l r e) {m₀ m₁ n₀ n₁ p : ℕ}
    (t₀ : Basis (Fin m₀) ℤ (Cohomology T 0)) (t₁ : Basis (Fin m₁) ℤ (Cohomology T 1))
    (s₀ : Basis (Fin n₀) ℤ (Cohomology S 0)) (s₁ : Basis (Fin n₁) ℤ (Cohomology S 1))
    (b : Basis (Fin p) ℤ (Cohomology B 0)) (c : Basis (Fin p) ℤ (Cohomology C 0))
    (h : MapsTo g B C), (∀ z, g (k z) = f z) → IsSplit t₀ s₀ x.pieces₀ → IsSplit t₁ s₁ x.pieces₁ →
      (∀ i, pullback 0 (restrictPair g h) (c i) = b i) → ∀ t s,
        (φ (t ⊗ₜ s)).1 _ _ ((x.whole₀.prod c).reindex finSumFinEquiv) x.whole₁ =
          (d * ((n₀ + (r + l)) * (m₀ + m₁) + r * m : ℕ)).negOnePow •
            (t.1 _ _ ((t₀.prod b).reindex finSumFinEquiv) t₁ *
              s.1 _ _ ((s₀.prod x.common).reindex finSumFinEquiv) s₁)

/-- The isomorphism `φ` of determinant lines is the one for disjoint pieces `S` and `T`.  At the
bases of the cohomology of `Z` and of its outgoing boundaries `C` that consist of bases for the
pieces, the coordinate of `φ (t ⊗ₜ s)` is the product of those of `t` and `s`, up to the sign of the
exchange of `det (H⁰(S) ⊕ H⁰(A))` and `det H⁰(T) ⊗ (det H¹(T))⁻¹`.

See more: costello-tcft-calabi-yau p.20 -/
def IsDirectSum (f : C(S, Z)) (g : C(T, Z))
    (φ : surfaceLine K d B ⊗[K] surfaceLine K d A ≃ₗ[K] surfaceLine K d C) : Prop :=
  ∀ {m₀ m₁ n₀ n₁ p q : ℕ}
    (t₀ : Basis (Fin m₀) ℤ (Cohomology T 0)) (t₁ : Basis (Fin m₁) ℤ (Cohomology T 1))
    (s₀ : Basis (Fin n₀) ℤ (Cohomology S 0)) (s₁ : Basis (Fin n₁) ℤ (Cohomology S 1))
    (z₀ : Basis (Fin (m₀ + n₀)) ℤ (Cohomology Z 0)) (z₁ : Basis (Fin (m₁ + n₁)) ℤ (Cohomology Z 1))
    (b : Basis (Fin p) ℤ (Cohomology B 0)) (a : Basis (Fin q) ℤ (Cohomology A 0))
    (c : Basis (Fin (p + q)) ℤ (Cohomology C 0)) (h : MapsTo g B C) (h' : MapsTo f A C),
    (∀ i, (pullback 0 g (z₀ i), pullback 0 f (z₀ i)) = (t₀.prod s₀).reindex finSumFinEquiv i) →
    (∀ i, (pullback 1 g (z₁ i), pullback 1 f (z₁ i)) = (t₁.prod s₁).reindex finSumFinEquiv i) →
    (∀ i, (pullback 0 (restrictPair g h) (c i), pullback 0 (restrictPair f h') (c i)) =
      (b.prod a).reindex finSumFinEquiv i) → ∀ t s,
        (φ (t ⊗ₜ s)).1 _ _ ((z₀.prod c).reindex finSumFinEquiv) z₁ =
          (d * ((n₀ + q) * (m₀ + m₁) : ℕ)).negOnePow •
            (t.1 _ _ ((t₀.prod b).reindex finSumFinEquiv) t₁ *
              s.1 _ _ ((s₀.prod a).reindex finSumFinEquiv) s₁)

/-- The exponent `rank H⁰(S, A) * rank H¹(S)` of a sign for each surface `S` with the outgoing
boundaries `A`. -/
def lineSign (A : Set S) : ℤ :=
  finrank ℤ (relativeCohomology ℤ S ℤ A 0) * finrank ℤ (Cohomology S 1)

end RefinedNotions.DetGluing

end
