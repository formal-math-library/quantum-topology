/-
The long exact sequence of a cofibre sequence of pointed spaces.
-/
import Canon.Lemmas.RelativeCohomology.CofibreSequence
import Canon.Lemmas.RelativeCohomology.Pointed

/-!
# The exact sequence of a cofibre sequence of pointed spaces

Let `i : A → X` be an embedding with cofibred range and `c : X → Q` a collapse of this range,
and let `a₀`, `x₀` and `q₀` be points of `A`, `X` and `Q` with `i a₀ = x₀` and `c x₀ = q₀`.  This
file restates the long exact sequence of the cofibre sequence for the cohomology relative to
these points, with the pull-backs along pointed maps:

`H^n(Q, q₀) → H^n(X, x₀) → H^n(A, a₀) → H^(n+1)(Q, q₀) → H^(n+1)(X, x₀)`.

## Main definitions

* `AlgebraicTopology.relativeCohomology.pointedConnecting`: the connecting homomorphism
  `H^n(A, a₀) → H^(n+1)(Q, q₀)`.
-/

universe u v w

open Topology

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] (G : Type v) [AddCommGroup G] [Module R G]
  {A X Q : Type u} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Q]
  (i : C(A, X)) (c : C(X, Q)) (hi : IsEmbedding i) (hS : Cofibred (Set.range i))
  (hc : IsCollapse (Set.range i) c) {a₀ : A} {x₀ : X} {q₀ : Q}

/-- The connecting homomorphism `H^n(A, a₀) → H^(n+1)(Q, q₀)` of a cofibre sequence
`A → X → Q` of pointed spaces. -/
noncomputable def relativeCohomology.pointedConnecting (h₀ : c (i a₀) = q₀) (n : ℕ) :
    relativeCohomology R A G {a₀} n →ₗ[R] relativeCohomology R Q G {q₀} (n + 1) :=
  h₀ ▸ relativeCohomology.cofibreConnecting R G i c hi hS hc a₀ n

include hi hS hc in
/-- **Exactness at `H^n(X, x₀)`** of the sequence of a cofibre sequence of pointed spaces. -/
theorem relativeCohomology.exact_pointedMap_pointedMap (hi₀ : i a₀ = x₀) (hc₀ : c x₀ = q₀)
    (n : ℕ) :
    Function.Exact (relativeCohomology.pointedMap R G n c hc₀)
      (relativeCohomology.pointedMap R G n i hi₀) := by
  subst hi₀
  subst hc₀
  exact relativeCohomology.exact_map_collapse_map_embedding R G i c hi hS hc a₀ n _ _

/-- **Exactness at `H^n(A, a₀)`** of the sequence of a cofibre sequence of pointed spaces. -/
theorem relativeCohomology.exact_pointedMap_pointedConnecting (hi₀ : i a₀ = x₀)
    (h₀ : c (i a₀) = q₀) (n : ℕ) :
    Function.Exact (relativeCohomology.pointedMap R G n i hi₀)
      (relativeCohomology.pointedConnecting R G i c hi hS hc h₀ n) := by
  subst hi₀
  subst h₀
  exact relativeCohomology.exact_map_embedding_cofibreConnecting R G i c hi hS hc a₀ n _

/-- **Exactness at `H^(n+1)(Q, q₀)`** of the sequence of a cofibre sequence of pointed
spaces. -/
theorem relativeCohomology.exact_pointedConnecting_pointedMap (hi₀ : i a₀ = x₀)
    (hc₀ : c x₀ = q₀) (h₀ : c (i a₀) = q₀) (n : ℕ) :
    Function.Exact (relativeCohomology.pointedConnecting R G i c hi hS hc h₀ n)
      (relativeCohomology.pointedMap R G (n + 1) c hc₀) := by
  subst hi₀
  subst h₀
  exact relativeCohomology.exact_cofibreConnecting_map_collapse R G i c hi hS hc a₀ n _

include hS hc in
/-- In degree `0` the pull-back along the collapse of a cofibre sequence of pointed spaces is
injective. -/
theorem relativeCohomology.injective_pointedMap_collapse_zero (hi₀ : i a₀ = x₀)
    (hc₀ : c x₀ = q₀) : Function.Injective (relativeCohomology.pointedMap R G 0 c hc₀) := by
  subst hi₀
  subst hc₀
  exact relativeCohomology.injective_map_collapse_zero R G i c hS hc a₀ _

/-- **Naturality of the connecting homomorphism** of a cofibre sequence of pointed spaces, for
three pointed maps that commute with the embeddings and the collapses of two sequences. -/
theorem relativeCohomology.pointedConnecting_pointedMap {A' X' Q' : Type u}
    [TopologicalSpace A'] [TopologicalSpace X'] [TopologicalSpace Q'] (i' : C(A', X'))
    (c' : C(X', Q')) (hi' : IsEmbedding i') (hS' : Cofibred (Set.range i'))
    (hc' : IsCollapse (Set.range i') c') (fA : C(A, A')) (fX : C(X, X')) (fQ : C(Q, Q'))
    (hfi : ∀ a, fX (i a) = i' (fA a)) (hfc : ∀ x, fQ (c x) = c' (fX x)) {a₀' : A'} {q₀' : Q'}
    (h₀ : c (i a₀) = q₀) (h₀' : c' (i' a₀') = q₀') (hA : fA a₀ = a₀') (hQ : fQ q₀ = q₀') (n : ℕ)
    (e : relativeCohomology R A' G {a₀'} n) :
    relativeCohomology.pointedConnecting R G i c hi hS hc h₀ n
        (relativeCohomology.pointedMap R G n fA hA e) =
      relativeCohomology.pointedMap R G (n + 1) fQ hQ
        (relativeCohomology.pointedConnecting R G i' c' hi' hS' hc' h₀' n e) := by
  subst h₀
  subst h₀'
  exact relativeCohomology.cofibreConnecting_map R G i c hi hS hc i' c' hi' hS' hc' fA fX fQ
    hfi hfc n _ _ e

end AlgebraicTopology
