import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.LetterRing

/-!
# Crossings in webs

At the middle vertex of a letter, the strands of the two edges correspond to the five alphabets of
the bimodule of the crossing. So the bimodule has a homomorphism to the ring of the web.

## Main definitions

* `WebsterWilliamson.Web.IsCrossing`: homomorphisms that send the monic polynomials of the alphabets
  to those of the strands.
-/

open Polynomial Soergel Soergel.Singular Braid Braid.BraidGroup

noncomputable section

namespace WebsterWilliamson

variable {k : Type} [CommRing k] {N a b i : ℕ} {B : Type*} [CommRing B] [Algebra k B]

/-- The indices in an interval. -/
def indexRange (N c d : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun x ↦ c ≤ (x : ℕ) ∧ (x : ℕ) < d

/-- A homomorphism out of the bimodule of a crossing sends the monic polynomials of the five
alphabets to those of the strands at a vertex of a web, where the strands of the crossing start at
the index `o`. -/
structure Web.IsCrossing (W : Web N) (v : W.Vertex) (o : ℕ) (φ : W.ring k →ₐ[k] B)
    (θ : SquareRing k a b i →ₐ[k] B) : Prop where
  common : SendsRoots (φ.comp (W.edgeClass k (W.left v))) (indexRange N o (o + i))
    ((squarePoly k a b i .common).map θ.toRingHom)
  leftFirst : SendsRoots (φ.comp (W.edgeClass k (W.left v))) (indexRange N (o + i) (o + a))
    ((squarePoly k a b i .leftFirst).map θ.toRingHom)
  leftSecond : SendsRoots (φ.comp (W.edgeClass k (W.left v))) (indexRange N (o + a) (o + a + b))
    ((squarePoly k a b i .leftSecond).map θ.toRingHom)
  rightFirst : SendsRoots (φ.comp (W.edgeClass k (W.right v))) (indexRange N (o + i) (o + b))
    ((squarePoly k a b i .rightFirst).map θ.toRingHom)
  rightSecond : SendsRoots (φ.comp (W.edgeClass k (W.right v))) (indexRange N (o + b) (o + a + b))
    ((squarePoly k a b i .rightSecond).map θ.toRingHom)

namespace Web.IsCrossing

variable {W W₁ : Web N} {o : ℕ} {θ : SquareRing k a b i →ₐ[k] B}

theorem of_ringMap [IsDomain k] [Fintype W₁.Edge] (f : W.Hom W₁) {v : W₁.Vertex}
    {φ : W.ring k →ₐ[k] B} (h : W₁.IsCrossing v o (φ.comp (f.ringMap k)) θ) :
    W.IsCrossing (f.vertex v) o φ θ := by
  have key {x : W₁.Edge} {y : W.Edge} (hy : y = f.edge x) {S : Finset (Fin N)} {F : B[X]}
      (h : SendsRoots ((φ.comp (f.ringMap k)).comp (W₁.edgeClass k x)) S F) :
      SendsRoots (φ.comp (W.edgeClass k y)) S F := by
    subst hy
    refine .of_inclusion (f.edge_eq x) ?_
    convert h using 1
    exact AlgHom.ext fun p ↦ congrArg φ (f.ringMap_edgeClass x p _).symm
  exact ⟨key (f.left_vertex v) h.common, key (f.left_vertex v) h.leftFirst,
    key (f.left_vertex v) h.leftSecond, key (f.right_vertex v) h.rightFirst,
    key (f.right_vertex v) h.rightSecond⟩

end Web.IsCrossing

variable {n : ℕ} {μ : Fin n → ℕ} {j : Fin (n - 1)} {K : Fin 3 → Set ℕ} {hN : ∑ a, μ a = N}
  {hN' : ∑ a, (μ ∘ adjSwap n j) a = N} {hν : ∑ a, levelColours μ j i a = N}
  {φ : (openWeb (N := N) K).ring k →ₐ[k] B} {ψ : LetterRing k μ j i →ₐ[k] B}

/-- The bimodule of the crossing in the ring of the web of a letter. -/
theorem IsLetterWeb.Agree.isCrossing (h : IsLetterWeb.Agree K hN hN' hν φ ψ) :
    (openWeb (N := N) K).IsCrossing (1 : Fin 3) (∑ r ∈ Finset.Iio (lo n j), μ r) φ
      (ψ.comp (LetterRing.square k μ j i)) := by
  set o := ∑ r ∈ Finset.Iio (lo n j), μ r
  have h₁ : ∑ r ∈ Finset.Iio (lo n j), levelColours μ j i r = o :=
    sum_Iio_lo j fun r ↦ levelColours_of_ne μ j i
  have h₂ : ∑ r ∈ Finset.Iio (lo n j), (μ ∘ adjSwap n j) r = o :=
    sum_Iio_lo j fun r hr hr' ↦ congrArg μ (adjSwap_apply_of_ne j hr hr')
  have key {x : Fin 4} {S S' : Finset (Fin N)} {m : ℕ}
      {g : Fin m → SquareGen (μ (lo n j)) (μ (hi n j)) i}
      (h : SendsRoots (φ.comp ((openWeb K).edgeClass k x)) S
        ((LetterRing.squarePoly k μ j i g).map ψ.toRingHom)) (hS : ∀ x, x ∈ S ↔ x ∈ S') :
      SendsRoots (φ.comp ((openWeb K).edgeClass k x)) S' ((squarePoly k _ _ i g).map
        (ψ.comp (LetterRing.square k μ j i)).toRingHom) := by
    rw [← Finset.ext hS]
    convert h using 1
    exact (Polynomial.map_map ..).symm
  constructor
  · refine key h.left.common fun x ↦ ?_
    rw [indexRange, Finset.mem_filter_univ, Finset.mem_filter_univ, cableBlock_eq_iff, h₁,
      levelColours_lo]
  · refine key h.left.first fun x ↦ ?_
    rw [indexRange, Finset.mem_filter_univ, Finset.mem_filter_univ, cableBlock_eq_iff,
      cableBlock_eq_iff, sum_Iio_hi, h₁, levelColours_lo, levelColours_hi]
    omega
  · refine key h.left.second fun x ↦ ?_
    rw [indexRange, Finset.mem_filter_univ, Finset.mem_filter_univ, cableBlock_eq_iff, sum_Iio_hi]
  · refine key h.right.first fun x ↦ ?_
    rw [indexRange, Finset.mem_filter_univ, Finset.mem_filter_univ, cableBlock_eq_iff,
      cableBlock_eq_iff, sum_Iio_hi, h₁, h₂, levelColours_lo, levelColours_hi, colour_swap_lo]
    omega
  · refine key h.right.second fun x ↦ ?_
    rw [indexRange, Finset.mem_filter_univ, Finset.mem_filter_univ, cableBlock_eq_iff, sum_Iio_hi,
      h₂, colour_swap_lo, colour_swap_hi]
    omega

end WebsterWilliamson
