/-
The operator space at the parameters with `A ^ 4 = -1`: every non-empty link is zero.
-/
import Canon.Lemmas.QuantumRep.Radical
import Canon.Lemmas.QuantumRep.Induced
import Canon.Lemmas.Skein.Bracket.Free

/-!
# The operator space when `A ^ 4 = -1`

When `A ^ 4 = -1` the value `-A ^ 2 - A⁻¹ ^ 2` of a trivial circle is zero.  Every state of a
diagram of a non-empty link has a circle, so the Kauffman bracket of every non-empty framed link
of `ℝ³` vanishes.  Hence the class of every non-empty framed link of an oriented manifold lies in
`QuantumRep.radical`, and the operator space of a coloured surface is spanned by the class of the
empty link.  These are the parameters of the level `r = 2` (the primitive eighth roots of unity),
where the vector space of a closed surface is one-dimensional and the only operators are the
scalars.

## Main results

* `Skein.FramedLink.bracket_eq_zero_of_delta_eq_zero`: the Kauffman bracket of a non-empty framed
  link of `ℝ³` vanishes when `-A ^ 2 - A⁻¹ ^ 2 = 0`.
* `QuantumRep.mk_mem_radical_of_pow_four`: when `A ^ 4 = -1`, the class of a non-empty framed
  link lies in the radical.
* `QuantumRep.OperatorSpace.mk_eq_zero_of_pow_four`: its class in the operator space is zero.
* `QuantumRep.OperatorSpace.span_mk_empty_of_pow_four`: the operator space is spanned by the
  class of the empty link.
* `QuantumRep.OperatorSpace.finrank_torus_of_pow_four`: the operator space of the torus has
  dimension one.
-/

open Set Function
open scoped Manifold ContDiff

namespace Skein.FramedLink

open Diagram LinkPoly Skein.KauffmanSphere

variable {R : Type*} [CommRing R]

/-- When the value `-A ^ 2 - A⁻¹ ^ 2` of a trivial circle is zero, the Kauffman bracket of every
non-empty framed link of `ℝ³` is zero: every state of a code of the link has a circle. -/
theorem bracket_eq_zero_of_delta_eq_zero (A : Rˣ)
    (hA : -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 = 0) {L : FramedLink 𝓘(ℝ, E3) E3} (hL : L ≠ ∅) :
    bracket A L = (0 : R) := by
  have hp : 0 < L.coreCode.numCrossings ∨ 0 < L.coreCode.loops := by
    have := L.isCode_coreCode.pos hL
    omega
  rw [bracket, ← delta_mul_normBracket A L.coreCode hp, hA, zero_mul, mul_zero]

end Skein.FramedLink

namespace Skein.SkeinModule

variable {R : Type*} [CommRing R]

/-- When `-A ^ 2 - A⁻¹ ^ 2 = 0`, the class of every non-empty framed link of `ℝ³` is zero in the
Kauffman bracket skein module. -/
theorem mk_eq_zero_of_delta_eq_zero (A : Rˣ) (hA : -(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2 = 0)
    {L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))} (hL : L ≠ ∅) :
    mk (Manifold.Orientation.euclidean 3) R A L = 0 := by
  rw [mk_eq_bracket_smul A L, FramedLink.bracket_eq_zero_of_delta_eq_zero A hA hL, zero_smul]

end Skein.SkeinModule

namespace QuantumRep

/-- When `A ^ 4 = -1`, the value `-A ^ 2 - A⁻¹ ^ 2` of a trivial circle is zero. -/
theorem delta_eq_zero_of_pow_four {A : ℂˣ} (hA : (A : ℂ) ^ 4 = -1) :
    -(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = 0 := by
  have hA0 : (A : ℂ) ≠ 0 := A.ne_zero
  rw [Units.val_inv_eq_inv_val]
  field_simp
  linear_combination -hA

section Radical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : Manifold.Orientation I M} {A : ℂˣ}

/-- **Every non-empty link is in the radical when `A ^ 4 = -1`.**  In every embedding into `ℝ³`,
with any framed link added outside, it becomes a non-empty framed link of `ℝ³`, whose class is
zero. -/
theorem mk_mem_radical_of_pow_four (hA : (A : ℂ) ^ 4 = -1) {L : Skein.FramedLink I M}
    (hL : L ≠ ∅) : Skein.SkeinModule.mk o ℂ A L ∈ radical o A := by
  rw [mem_radical_iff]
  intro j L' hj hinj ho hdisj
  rw [Skein.SkeinModule.unionRight_mk hj hinj ho hdisj]
  refine Skein.SkeinModule.mk_eq_zero_of_delta_eq_zero A (delta_eq_zero_of_pow_four hA) ?_
  intro h
  have hcoe := Skein.FramedLink.coe_map_union hj hinj ho L hdisj
  rw [h, Skein.FramedLink.coe_empty] at hcoe
  have hLe : (L : Set M) = ∅ := by
    have h1 : j '' (L : Set M) = ∅ := by
      rw [← subset_empty_iff, hcoe]
      exact subset_union_left
    exact image_eq_empty.1 h1
  exact hL ((Skein.FramedLink.eq_empty_iff L).2 hLe)

end Radical

namespace OperatorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  (o : Manifold.Orientation I S) (P : Set S) {A : ℂˣ}
  (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ)

/-- **At `A ^ 4 = -1` every non-empty link is the zero operator**: its class in the operator
space of any coloured marked surface vanishes. -/
theorem mk_eq_zero_of_pow_four (hA : (A : ℂ) ^ 4 = -1)
    {L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)} (hL : L ≠ ∅) :
    mk o P A c d L = 0 :=
  (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_sup_left (mk_mem_radical_of_pow_four hA hL))

/-- At `A ^ 4 = -1` the operator space is spanned by the class of the empty link, the identity
operator. -/
theorem span_mk_empty_of_pow_four (hA : (A : ℂ) ^ 4 = -1) :
    Submodule.span ℂ {mk o P A c d ∅} = ⊤ := by
  rw [eq_top_iff, ← span_range_operatorSpace_mk o P A c d]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨L, rfl⟩
  by_cases hL : L = ∅
  · rw [hL]
    exact Submodule.subset_span rfl
  · rw [mk_eq_zero_of_pow_four o P c d hA hL]
    exact Submodule.zero_mem _

/-- At `A ^ 4 = -1` every element of the operator space is a multiple of the class of the empty
link. -/
theorem exists_eq_smul_mk_empty_of_pow_four (hA : (A : ℂ) ^ 4 = -1) (x : OperatorSpace o P A c d) :
    ∃ a : ℂ, x = a • mk o P A c d ∅ := by
  have hx : x ∈ Submodule.span ℂ {mk o P A c d ∅} := by
    rw [span_mk_empty_of_pow_four o P c d hA]
    exact Submodule.mem_top
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hx
  exact ⟨a, ha.symm⟩

/-- At `A ^ 4 = -1` a linear endomorphism of the operator space that fixes the class of the empty
link is the identity. -/
theorem eq_id_of_apply_mk_empty_of_pow_four (hA : (A : ℂ) ^ 4 = -1)
    (T : OperatorSpace o P A c d →ₗ[ℂ] OperatorSpace o P A c d)
    (hT : T (mk o P A c d ∅) = mk o P A c d ∅) : T = LinearMap.id := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨a, rfl⟩ := exists_eq_smul_mk_empty_of_pow_four o P c d hA x
  rw [map_smul, hT, LinearMap.id_apply]

/-- **The operator space of the torus at `A ^ 4 = -1` is one-dimensional**: it is spanned by the
class of the empty link, which is not zero. -/
theorem finrank_torus_of_pow_four (hA : (A : ℂ) ^ 4 = -1)
    (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
    (d : Circle × Circle → ℕ) :
    Module.finrank ℂ
      (OperatorSpace Surface.torusOrientation (∅ : Set (Circle × Circle)) A c d) = 1 := by
  have h0 : mk Surface.torusOrientation (∅ : Set (Circle × Circle)) A c d ∅ ≠ 0 :=
    mk_empty_ne_zero_torus (Or.inl hA) c d
  exact finrank_eq_one _ h0 fun w =>
    (exists_eq_smul_mk_empty_of_pow_four Surface.torusOrientation ∅ c d hA w).imp fun _ h => h.symm

end OperatorSpace

end QuantumRep
