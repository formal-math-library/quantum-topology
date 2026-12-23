import Canon.Other.Proofs.FiniteType.LieWeightSystem.Simple
import Canon.Other.Proofs.Lemmas.FiniteType.LieSuperalgebra.EnvelopingParity

/-!
# The universal weight system of a Lie superalgebra

A metrised Lie superalgebra sends a chord diagram on the circle to an element of its universal
enveloping superalgebra: the product along the circle with the Casimir tensor at every chord.
Composed with linear functionals these give the weight systems coming from direct sums of simple Lie
superalgebras.

## Main definitions

* `Canon.FiniteType.universalLieWeightSystem`: the universal weight system.
* `Canon.FiniteType.simpleLieWeightSystems`: the span of the weight systems coming from direct
  sums of simple Lie superalgebras.
-/

namespace Canon.FiniteType

open Module

universe u v

variable {K : Type u} {L : Type v} [Field K] [AddCommGroup L] [Module K L] [FiniteDimensional K L]
  {α : Type*} [DecidableEq α] {m : ℕ}

/-- The product in the enveloping superalgebra along a word, with the Casimir tensor of the form at
each pair of equal letters and one Koszul sign for each crossing. -/
noncomputable def LieSuperalgebra.envelopingWordValue (g : LieSuperalgebra K L)
    (B : LinearMap.BilinForm K L) (w : Fin m → α) : g.EnvelopingAlgebra :=
  ∑ i : Fin m → _, (crossingSign K w (g.toSuperGrading.homogeneousParity ∘ i) *
    ∏ q ∈ chordEnds w,
      (LinearMap.BilinForm.toMatrix g.toSuperGrading.homogeneousBasis B)⁻¹ (i q.1) (i q.2)) •
    (List.ofFn fun k => g.toEnvelopingAlgebra (g.toSuperGrading.homogeneousBasis (i k))).prod

namespace LieSuperalgebra

variable (g : LieSuperalgebra K L) [NeZero (2 : K)] {B : LinearMap.BilinForm K L}

omit [FiniteDimensional K L] in
theorem prod_regularRepresentation_apply : ∀ {n : ℕ} (x : Fin n → L) (v : g.EnvelopingAlgebra),
    (List.ofFn fun k => g.regularRepresentation.toLinearMap (x k)).prod v =
      (List.ofFn fun k => g.toEnvelopingAlgebra (x k)).prod * v
  | 0, _, v => by simp
  | n + 1, x, v => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Module.End.mul_apply,
      prod_regularRepresentation_apply (fun k => x k.succ) v, regularRepresentation_apply,
      mul_assoc]

omit [DecidableEq α] in
theorem regularRepresentation_chordProduct [DecidableEq α] (B : LinearMap.BilinForm K L)
    (w : Fin m → α) (v : g.EnvelopingAlgebra) :
    g.regularRepresentation.chordProduct B w v = g.envelopingWordValue B w * v := by
  simp [Representation.chordProduct, envelopingWordValue, Finset.sum_mul,
    prod_regularRepresentation_apply]

theorem dual_envelopingWordValue (φ : Module.Dual K g.EnvelopingAlgebra) (w : Fin m → α) :
    φ (g.envelopingWordValue B w) = contract g.toSuperGrading B w
      (g.regularRepresentation.coefficientForm (φ ∘ₗ LinearMap.applyₗ 1) m) := by
  rw [contract_coefficientForm_eq]
  simp [regularRepresentation_chordProduct]

omit [NeZero (2 : K)] in
theorem envelopingWordValue_eq {l : List α} {w : Fin m → α} (h : l = List.ofFn w) :
    g.envelopingWordValue B l.get = g.envelopingWordValue B w := by
  obtain rfl : l.length = m := by simp [h]
  rw [List.ofFn_injective ((List.ofFn_get l).trans h)]

omit [NeZero (2 : K)] in
theorem envelopingWordValue_map {β : Type*} [DecidableEq β] {f : α → β}
    (hf : Function.Injective f) (l : List α) :
    g.envelopingWordValue B (l.map f).get = g.envelopingWordValue B l.get := by
  rw [g.envelopingWordValue_eq (w := f ∘ l.get) (by rw [← List.map_ofFn, List.ofFn_get])]
  simp only [envelopingWordValue, crossingSign, chordEnds_comp hf, chordCrossings_comp hf]

theorem envelopingWordValue_isRotated (hB : g.IsMetric B) {l l' : List α} (h : l ~r l')
    (hl : ∀ a ∈ l, l.count a = 2) :
    g.envelopingWordValue B l.get = g.envelopingWordValue B l'.get := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  rw [map_sub, sub_eq_zero, dual_envelopingWordValue, dual_envelopingWordValue]
  exact contract_coefficientForm_isRotated hB (NeZero.ne 2) _ _ h hl

end LieSuperalgebra

variable {g : LieSuperalgebra K L} {B : LinearMap.BilinForm K L} [NeZero (2 : K)]

/-- The universal weight system of a metrised Lie superalgebra on chord diagrams with `n` chords on
the circle: the circle is read along its orientation from any point, the Casimir tensor of the form
is inserted at each chord with one Koszul sign for every crossing, and the factors are multiplied in
the universal enveloping superalgebra, where the result lies in the super centre.


-/
noncomputable def universalLieWeightSystem (hB : g.IsMetric B) (n : ℕ) :
    ChordDiagram Skeleton.circle n → g.EnvelopingAlgebra :=
  Quotient.lift (fun w => g.envelopingWordValue B (w.word (.inl 0)).get) fun w w' h => by
    obtain ⟨e, he⟩ := h
    rw [← g.envelopingWordValue_map e.injective]
    refine g.envelopingWordValue_isRotated hB (he (.inl 0)) fun a ha => ?_
    simpa [Fintype.sum_sum_type] using (w.relabel e).count_eq_two a

/-- The weight systems that come from semisimple Lie algebras and Lie superalgebras, with their
linear combinations: for every finite direct sum of simple finite-dimensional Lie superalgebras and
every invariant non-degenerate form on it, the universal weight system composed with each linear
functional.


-/
noncomputable def simpleLieWeightSystems (K : Type u) [Field K] [CharZero K] (n : ℕ) :
    Submodule K (ChordDiagram Skeleton.circle n → K) :=
  Submodule.span K {W | ∃ (d : ℕ) (g : LieSuperalgebra K (Fin d → K))
    (B : LinearMap.BilinForm K (Fin d → K)) (hB : g.IsMetric B),
      g.IsDirectSumOfSimple ∧
        ∃ φ : Module.Dual K g.EnvelopingAlgebra, W = fun D => φ (universalLieWeightSystem hB n D)}

end Canon.FiniteType
