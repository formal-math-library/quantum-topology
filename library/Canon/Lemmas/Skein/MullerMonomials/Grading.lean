import Canon.Lemmas.Skein.EndStateCount
import Canon.Lemmas.Skein.MullerAlgebra
import Canon.Lemmas.Skein.StateGrading
import Canon.Skein.MullerAlgebra

/-!
# The skein module of a marked surface is graded by the numbers of ends

The skein relation and the trivial loop relation do not touch the ends, and a tangle with a
trivial arc is a relation by itself.  So, for a family `C` of unions of components of the set of
marked points, the skein module of a marked surface is graded by the numbers of ends over the
sets `C i`, and stacking adds these numbers.

## Main definitions and statements

* `Skein.StatedTangle.endDegree C T`: the numbers of ends of a tangle over a family of sets;
  `Skein.StatedTangle.endDegree_stack`: it is additive for stacks.
* `Skein.MullerSkein.endPart`, `Skein.MullerSkein.endPart_mk`: the projection of the skein module
  to its part of a given degree.
* `Skein.MullerSkein.IsHomogeneous`: an element of one degree; products and powers of such
  elements have the sums of the degrees.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

section Degree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {L : Type*} {ι : Type*}

/-- The numbers of ends of a tangle over the sets of a family. -/
def StatedTangle.endDegree (C : ι → Set S) (T : StatedTangle I X L) : ι → ℕ :=
  fun i => T.endCount (C i)

variable [T2Space S]

/-- Two tangles with the same labelled ends have the same numbers of ends. -/
theorem StatedTangle.endCount_congr_ends {T T' : StatedTangle I X L} (h : T.1.2 = T'.1.2)
    (C : Set S) : T.endCount C = T'.endCount C := by
  obtain ⟨n, m, c, a, σ, hpar, hB, he⟩ := T.2
  obtain ⟨n', m', c', a', σ', hpar', hB', he'⟩ := T'.2
  rw [T.endCount_eq hpar hB, T'.endCount_eq hpar' hB']
  have hE : bandSystemSet c a ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) =
      bandSystemSet c' a' ∩ (I.prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := by
    rw [← hpar.setOf_exists_mem_bandEnds σ, ← hpar'.setOf_exists_mem_bandEnds σ', ← he, ← he', h]
  obtain ⟨g, hg⟩ := hpar.exists_endEquiv hpar' hE
  unfold paramEndCount
  refine Fintype.sum_equiv g _ _ fun e => ?_
  have h1 : (a e.1 (endParam e.2, 0)).1 = (a' (g e).1 (endParam (g e).2, 0)).1 :=
    hpar'.fst_eq_of_mem_endSegment (hg e ▸ endMid_mem a e)
  rw [h1]

/-- Stacking adds the numbers of ends. -/
theorem StatedTangle.endDegree_stack (C : ι → Set S) (T₁ T₂ : StatedTangle I X L) :
    (T₁.stack T₂).endDegree C = T₁.endDegree C + T₂.endDegree C :=
  funext fun i => StatedTangle.endCount_stack T₁ T₂ (C i)

/-- The numbers of ends of an isotopy class of tangles, over a family of sets each of which
contains, with every point of the end locus, the connected component of that point. -/
def StatedTangle.Class.endDegree (C : ι → Set S)
    (hC : ∀ i, ∀ x ∈ X, x ∈ C i → connectedComponentIn X x ⊆ C i) :
    StatedTangle.Class I X L → ι → ℕ :=
  Quot.lift (StatedTangle.endDegree C) fun _ _ h => funext fun i => h.endCount_eq (hC i)

end Degree

namespace MullerSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  (o : Manifold.Orientation I S) (P : Set S) (R : Type*) [CommRing R] (q : Rˣ)
  {ι : Type*} (C : ι → Set S)
  (hC : ∀ i, ∀ x ∈ P, x ∈ C i → connectedComponentIn P x ⊆ C i)

/-- The relations of the skein module of a marked surface are homogeneous for the numbers of
ends. -/
theorem mullerRelators_homogeneous :
    ∀ ρ ∈ mullerRelators o P R q, ∃ d', ρ ∈ Submodule.span R
      ((fun x => Finsupp.single x (1 : R)) ''
        {x | StatedTangle.Class.endDegree C hC x = d'}) := by
  have hmem : ∀ (T T' : MarkedTangle I P),
      StatedTangle.endDegree C T' = StatedTangle.endDegree C T →
      Finsupp.single (Quot.mk _ T' : StatedTangle.Class I P Unit) (1 : R) ∈
        Submodule.span R ((fun x => Finsupp.single x (1 : R)) ''
          {x | StatedTangle.Class.endDegree C hC x = StatedTangle.endDegree C T}) :=
    fun T T' h => Submodule.subset_span ⟨Quot.mk _ T', h, rfl⟩
  rintro ρ ((⟨Tp, T0, Ti, h, rfl⟩ | ⟨T, T', h, rfl⟩) | ⟨T, T', -, rfl⟩)
  · obtain ⟨-, -, -, -, -, -, -, -, hA, hB⟩ := h
    exact ⟨StatedTangle.endDegree C Tp, Submodule.sub_mem _ (Submodule.sub_mem _
      (hmem Tp Tp rfl)
      (Submodule.smul_mem _ _ (hmem Tp T0 (funext fun i =>
        (StatedTangle.endCount_congr_ends hA (C i)).symm))))
      (Submodule.smul_mem _ _ (hmem Tp Ti (funext fun i =>
        (StatedTangle.endCount_congr_ends hB (C i)).symm)))⟩
  · obtain ⟨-, -, -, -, he⟩ := h
    exact ⟨StatedTangle.endDegree C T, Submodule.add_mem _
      (hmem T T' (funext fun i => StatedTangle.endCount_congr_ends he (C i)))
      (Submodule.smul_mem _ _ (hmem T T rfl))⟩
  · exact ⟨StatedTangle.endDegree C T', hmem T' T' rfl⟩

/-- **The projection of the skein module of a marked surface to its part of a given degree**,
for the grading by the numbers of ends over the sets `C i`. -/
def endPart (d : ι → ℕ) : MullerSkein o P R q →ₗ[R] MullerSkein o P R q :=
  RelatorFunctional.homogeneousPart (mullerRelators o P R q)
    (StatedTangle.Class.endDegree C hC) (mullerRelators_homogeneous o P R q C hC) d

open Classical in
/-- The projection to the part of degree `d` on the class of a tangle. -/
theorem endPart_mk (d : ι → ℕ) (T : MarkedTangle I P) :
    endPart o P R q C hC d (mk o P R q T) =
      if StatedTangle.endDegree C T = d then mk o P R q T else 0 :=
  RelatorFunctional.homogeneousPart_mk_single (mullerRelators o P R q)
    (StatedTangle.Class.endDegree C hC) (mullerRelators_homogeneous o P R q C hC) d
    (Quot.mk _ T)

variable {o P R q}

/-- The element `x` is a combination of classes of tangles with the numbers of ends `d`. -/
def IsHomogeneous (C : ι → Set S) (d : ι → ℕ) (x : MullerSkein o P R q) : Prop :=
  x ∈ Submodule.span R (mk o P R q '' {T | StatedTangle.endDegree C T = d})

open Classical in
include hC in
/-- The projection to a degree fixes the elements of that degree and kills those of every other
degree. -/
theorem IsHomogeneous.endPart_eq {d : ι → ℕ} {x : MullerSkein o P R q}
    (hx : IsHomogeneous C d x) (d' : ι → ℕ) :
    endPart o P R q C hC d' x = if d = d' then x else 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨T, hT, rfl⟩ := hy
    rw [endPart_mk, show StatedTangle.endDegree C T = d from hT]
  | zero => simp
  | add u w _ _ hu hw => rw [map_add, hu, hw]; split_ifs <;> simp
  | smul c u _ hu => rw [map_smul, hu]; split_ifs <;> simp

omit [T2Space S] in
/-- The class of a tangle is homogeneous of the degree of the tangle. -/
theorem isHomogeneous_mk (T : MarkedTangle I P) :
    IsHomogeneous C (StatedTangle.endDegree C T) (mk o P R q T) :=
  Submodule.subset_span ⟨T, rfl, rfl⟩

/-- The product of two homogeneous elements has the sum of the degrees. -/
theorem IsHomogeneous.mul {d e : ι → ℕ} {x y : MullerSkein o P R q}
    (hx : IsHomogeneous C d x) (hy : IsHomogeneous C e y) : IsHomogeneous C (d + e) (x * y) := by
  induction hx using Submodule.span_induction with
  | mem a ha =>
    induction hy using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨T, hT, rfl⟩ := ha
      obtain ⟨U, hU, rfl⟩ := hb
      rw [mk_mul_mk]
      refine Submodule.subset_span ⟨T.stack U, ?_, rfl⟩
      rw [Set.mem_ofPred_eq, StatedTangle.endDegree_stack,
        show StatedTangle.endDegree C T = d from hT, show StatedTangle.endDegree C U = e from hU]
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add u w _ _ hu hw => rw [mul_add]; exact Submodule.add_mem _ hu hw
    | smul c u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add u w _ _ hu hw => rw [add_mul]; exact Submodule.add_mem _ hu hw
  | smul c u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu

/-- The unit has no ends. -/
theorem isHomogeneous_one : IsHomogeneous C 0 (1 : MullerSkein o P R q) := by
  refine Submodule.subset_span ⟨StatedTangle.empty I P Unit, funext fun i => ?_,
      (one_def o P R q).symm⟩
  obtain ⟨n, m, c, a, σ, hpar, hB, -⟩ := (StatedTangle.empty I P Unit).2
  rw [StatedTangle.endDegree, StatedTangle.endCount_eq _ hpar hB]
  have hm : m = 0 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exact h
    · have : a ⟨0, h⟩ (0, 0) ∈ bandSystemSet c a :=
        Or.inr (mem_iUnion.2 ⟨⟨0, h⟩,
          mem_image_of_mem _ ⟨⟨le_rfl, zero_le_one⟩, by norm_num, by norm_num⟩⟩)
      rw [← hB] at this
      exact absurd this (notMem_empty _)
  subst hm
  simp [paramEndCount]

omit [T2Space S] in
/-- A multiple of a homogeneous element is homogeneous of the same degree. -/
theorem IsHomogeneous.smul {d : ι → ℕ} {x : MullerSkein o P R q} (hx : IsHomogeneous C d x)
    (c : R) : IsHomogeneous C d (c • x) :=
  Submodule.smul_mem _ c hx

/-- A power of a homogeneous element has the multiple of the degree. -/
theorem IsHomogeneous.pow {d : ι → ℕ} {x : MullerSkein o P R q} (hx : IsHomogeneous C d x) :
    ∀ n : ℕ, IsHomogeneous C (n • d) (x ^ n)
  | 0 => by rw [zero_smul, pow_zero]; exact isHomogeneous_one C
  | n + 1 => by rw [succ_nsmul, pow_succ]; exact (hx.pow n).mul C hx

end MullerSkein

end Skein
