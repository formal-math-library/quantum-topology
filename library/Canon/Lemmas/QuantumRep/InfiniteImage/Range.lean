/-
A diffeomorphism no power of which acts trivially on skeins modulo the radical has infinite
order in the quantum representation.
-/
import Canon.Lemmas.QuantumRep.InfiniteImage.Criterion
import Canon.Lemmas.QuantumRep.Homomorphism
import Canon.Lemmas.QuantumRep.Radical

/-!
# From skeins modulo the radical to the quantum representation

On a surface `S` without boundary and without marked points the operator space is the skein
module of the thickened surface modulo the radical, and the quantum representation of the class
of a diffeomorphism `f` sends the class of a framed link to the class of its image under
`f × id`.  Hence, if no positive power of `f` fixes all the classes of framed links modulo the
radical, the quantum representation of the class of `f` has infinite order, and the image of
the mapping class group is infinite.

## Main results

* `QuantumRep.rep_mk_pow_ne_one_of_actsWithInfiniteOrder`: no positive power of the class of
  `f` is sent to the identity.
* `QuantumRep.infinite_range_rep_of_actsWithInfiniteOrder`: the image of the quantum
  representation is infinite.
-/

open scoped Manifold ContDiff

namespace QuantumRep

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S]

/-- If no positive power of the diffeomorphism `f` acts trivially on the skeins of the thickened
surface modulo the radical, then no positive power of its mapping class is sent to the identity
by the quantum representation. -/
theorem rep_mk_pow_ne_one_of_actsWithInfiniteOrder {o : Manifold.Orientation (𝓡 2) S} {A : ℂˣ}
    {f : Surface.diffeoGroup o (∅ : Set S)} (hf : ActsWithInfiniteOrder o A f) {m : ℕ}
    (hm : 0 < m) :
    rep o (∅ : Set S) A 0 0 ((QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) ^ m) ≠ 1 := by
  obtain ⟨K, K', hK, hne⟩ := hf m hm
  intro h1
  have hval : (rep o (∅ : Set S) A 0 0 ((QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) ^ m))
      (OperatorSpace.mk o ∅ A 0 0 K) = OperatorSpace.mk o ∅ A 0 0 K' :=
    rep_mk_of_shadow (preservesColours_empty 0 _) (f ^ m) (QuotientGroup.mk_pow _ f m) hK
  rw [h1] at hval
  have hmem := (Submodule.Quotient.eq _).1 hval
  rw [relations_eq_radical] at hmem
  exact hne hmem

/-- **Criterion for an infinite image.**  If no positive power of a diffeomorphism `f` of the
surface `S` acts trivially on the skeins of the thickened surface modulo the radical at the
parameter `A`, then the image of the mapping class group of `S` under the quantum
representation at `A` is infinite: the powers of the image of the class of `f` are pairwise
different. -/
theorem infinite_range_rep_of_actsWithInfiniteOrder {o : Manifold.Orientation (𝓡 2) S}
    {A : ℂˣ} {f : Surface.diffeoGroup o (∅ : Set S)} (hf : ActsWithInfiniteOrder o A f) :
    (Set.range fun φ : Surface.Mod o (∅ : Set S) => rep o (∅ : Set S) A 0 0 φ).Infinite := by
  set ρ := repHom o (∅ : Set S) A 0 0 (preservesColours_empty 0) with hρ
  have hpow : ∀ m : ℕ, 0 < m → ρ (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) ^ m ≠ 1 := by
    intro m hm h1
    rw [← map_pow] at h1
    exact rep_mk_pow_ne_one_of_actsWithInfiniteOrder hf hm h1
  have hord : ¬IsOfFinOrder (ρ (QuotientGroup.mk f : Surface.Mod o (∅ : Set S))) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    rintro ⟨m, hm, h1⟩
    exact hpow m hm h1
  have hinj : Function.Injective fun m : ℕ =>
      ρ (QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) ^ m :=
    injective_pow_iff_not_isOfFinOrder.2 hord
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨m, rfl⟩
  exact ⟨(QuotientGroup.mk f : Surface.Mod o (∅ : Set S)) ^ m, (map_pow ρ _ m)⟩

end QuantumRep
