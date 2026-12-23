/-
The radical of a skein module in terms of surgery brackets.
-/
import Canon.Lemmas.QuantumRep.Radical

/-!
# The radical and the surgery brackets

`QuantumRep.radical o A` is the span of the combinations `∑ aᵢ [Lᵢ]` of classes of framed links
all of whose surgery brackets vanish: for every smooth injective orientation-preserving map `j`
into `ℝ³`, every surgery link `K` and every framed link `L'` in the complement, the combination
`∑ aᵢ ⟨j(Lᵢ) ∪ L' ∪ ω(K)⟩` is zero.  This file shows that the condition holds for every way of
writing an element of the radical as a combination of classes of framed links, so that the span
adds nothing.

## Main results

* `QuantumRep.sum_smul_surgeryBracket_eq_zero`: every surgery pairing vanishes on the radical.
* `QuantumRep.sum_smul_mk_mem_radical_iff`: a combination of classes of framed links lies in
  the radical exactly when all its surgery brackets vanish.
-/

open Set Function
open scoped Manifold ContDiff

namespace QuantumRep

open OperatorSpace (surgeryBracket)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {A : ℂˣ}

/-- **Every surgery pairing vanishes on the radical.**  If a combination `∑ aᵢ [Lᵢ]` of classes
of framed links lies in the radical, in whatever way it arises there, then for every smooth
injective orientation-preserving map `j` into `ℝ³`, every surgery link `K` and every framed link
`L'` in the complement, the combination `∑ aᵢ ⟨j(Lᵢ) ∪ L' ∪ ω(K)⟩` of surgery brackets is
zero. -/
theorem sum_smul_surgeryBracket_eq_zero {n : ℕ} {a : Fin n → ℂ}
    {L : Fin n → Skein.FramedLink I M}
    (hx : ∑ i, a i • Skein.SkeinModule.mk o ℂ A (L i) ∈ radical o A)
    {j : M → EuclideanSpace ℝ (Fin 3)} {m : ℕ} {K : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {L' : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    {N : Fin n → (Fin m → ℕ) → Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hj : ContMDiff I (𝓡 3) ∞ j) (hinj : Injective j)
    (ho : o.Preserves (Manifold.Orientation.euclidean 3) j)
    (hjK : Disjoint (range j) (Skein.bandSet K))
    (hjL' : Disjoint (range j) (L' : Set (EuclideanSpace ℝ (Fin 3))))
    (hKL' : Disjoint (Skein.bandSet K) (L' : Set (EuclideanSpace ℝ (Fin 3))))
    (hN : ∀ i k, (N i k : Set (EuclideanSpace ℝ (Fin 3))) =
      j '' (L i : Set M) ∪ L' ∪ Skein.cable (𝓡 3) K k) :
    ∑ i, a i • surgeryBracket A (N i) = 0 :=
  sum_smul_sum_smul_mk_cable_eq_zero hj hinj ho
    (fun L'' hdisj => mem_radical_iff.mp hx j L'' hj hinj ho hdisj) hjK hjL' hKL' hN _ _

/-- **The radical in terms of surgery brackets.**  A combination `∑ aᵢ [Lᵢ]` of classes of
framed links lies in the radical exactly when it satisfies the condition of the definition: all
its surgery brackets vanish. -/
theorem sum_smul_mk_mem_radical_iff {n : ℕ} (a : Fin n → ℂ) (L : Fin n → Skein.FramedLink I M) :
    ∑ i, a i • Skein.SkeinModule.mk o ℂ A (L i) ∈ radical o A ↔
      ∀ (j : M → EuclideanSpace ℝ (Fin 3)) (m : ℕ)
        (K : Fin m → ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
        (L' : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
        (N : Fin n → (Fin m → ℕ) → Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
        ContMDiff I (𝓡 3) ∞ j → Injective j →
        o.Preserves (Manifold.Orientation.euclidean 3) j →
        Skein.IsBandFamily (𝓡 3) K →
        Disjoint (range j) (Skein.bandSet K) →
        Disjoint (range j) (L' : Set (EuclideanSpace ℝ (Fin 3))) →
        Disjoint (Skein.bandSet K) (L' : Set (EuclideanSpace ℝ (Fin 3))) →
        (∀ i k, (N i k : Set (EuclideanSpace ℝ (Fin 3))) =
          j '' (L i : Set M) ∪ L' ∪ Skein.cable (𝓡 3) K k) →
        ∑ i, a i • surgeryBracket A (N i) = 0 :=
  ⟨fun hx _ _ _ _ _ hj hinj ho _ hjK hjL' hKL' hN =>
      sum_smul_surgeryBracket_eq_zero hx hj hinj ho hjK hjL' hKL' hN,
    fun h => Submodule.subset_span ⟨n, a, L, rfl, h⟩⟩

end QuantumRep
