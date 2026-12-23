import Canon.Algebra.PDG.Basic
import Canon.Lemmas.NilHecke.PDerivation
import Canon.Lemmas.NilHecke.StrandRep
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# The p-DG structure on `NH_n` for every `n`

The degrees `2` of dots and `-2` of crossings grade `NilHecke.StrandAlgebra k n`
(`NilHecke.isInternal_strandGrading`). For a domain of characteristic `p` there is exactly one
derivation with `x ↦ x²` on dots and `δ ↦ -xδ - δy` on crossings, and it makes `NH_n`
a p-DG algebra (`NilHecke.existsUnique_strandDerivation`).
-/

noncomputable section

namespace NilHecke

section Grading

variable (k : Type*) [CommRing k] (n : ℕ)

/-- Degrees add under multiplication. -/
theorem gradedMonoid_strandGrading : SetLike.GradedMonoid (strandGrading k n) where
  one_mem := Submodule.subset_span ⟨[], by simp⟩
  mul_mem d e a b ha hb := by
    refine (Submodule.span_mul_span k _ _).trans_le (Submodule.span_mono ?_)
      (Submodule.mul_mem_mul ha hb)
    rintro _ ⟨_, ⟨l, hl, rfl⟩, _, ⟨l', hl', rfl⟩, rfl⟩
    exact ⟨l ++ l', by simp [← hl, ← hl'], by simp⟩

/-- The map that records the degree of an element. -/
def strandDegreeHom : StrandAlgebra k n →ₐ[k] AddMonoidAlgebra (StrandAlgebra k n) ℤ :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (Sum.elim
      (fun i => AddMonoidAlgebra.single 2 (dot k i))
      fun j => AddMonoidAlgebra.single (-2) (crossing k j)), by
    intro a b h
    have hr := RingQuot.mkAlgHom_rel k h
    induction h
    case crossing_sq j =>
      simp [dot, crossing] at hr ⊢
      simp [hr]
    all_goals simp [AddMonoidAlgebra.single_mul_single, dot, crossing] at hr ⊢
    all_goals
      first
      | (rw [hr]; done)
      | simp [hr, AddMonoidAlgebra.one_def, AddMonoidAlgebra.single_add]⟩

variable {k n}

/-- An element of the piece of degree `d` is recorded in degree `d`. -/
theorem strandDegreeHom_of_mem {d : ℤ} {a : StrandAlgebra k n} (h : a ∈ strandGrading k n d) :
    strandDegreeHom k n a = AddMonoidAlgebra.single d a := by
  refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb => by simp [ha, hb])
    (fun r a _ ha => by simp [ha, AddMonoidAlgebra.smul_single]) h
  rintro _ ⟨l, rfl, rfl⟩
  clear h
  induction l with
  | nil => simp [AddMonoidAlgebra.one_def]
  | cons g l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons, map_mul, ih]
    cases g <;> simp [strandDegreeHom, dot, crossing, AddMonoidAlgebra.single_mul_single]

variable (k n)

/-- The algebra is the direct sum of its pieces. -/
theorem isInternal_strandGrading : DirectSum.IsInternal (strandGrading k n) := by
  classical
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · rw [iSupIndep_def]
    intro d
    rw [Submodule.disjoint_def]
    intro a ha hb
    have h1 := congrArg (fun f : AddMonoidAlgebra (StrandAlgebra k n) ℤ => f.coeff d)
      (strandDegreeHom_of_mem ha)
    have h2 : (strandDegreeHom k n a).coeff d = 0 := by
      clear h1 ha
      rw [iSup_subtype'] at hb
      induction hb using Submodule.iSup_induction' with
      | mem i x hx => simp [strandDegreeHom_of_mem hx, i.2]
      | zero => simp
      | add x y _ _ hx hy => simp [hx, hy]
    simpa [h2] using h1.symm
  · refine Submodule.eq_top_iff'.mpr fun a => ?_
    induction (adjoin_range_dot_union_range_crossing k n ▸ Algebra.mem_top :
        a ∈ Algebra.adjoin k (Set.range (dot k) ∪ Set.range (crossing k)))
      using Algebra.adjoin_induction with
    | mem g hg =>
      rcases hg with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact Submodule.mem_iSup_of_mem 2 (Submodule.subset_span ⟨[.inl i], by simp⟩)
      · exact Submodule.mem_iSup_of_mem (-2) (Submodule.subset_span ⟨[.inr j], by simp⟩)
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r
        (Submodule.mem_iSup_of_mem 0 (gradedMonoid_strandGrading k n).one_mem)
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | mul a b h h' ha hb =>
      clear h h'
      induction ha using Submodule.iSup_induction' with
      | mem i x hx =>
        induction hb using Submodule.iSup_induction' with
        | mem j y hy =>
          exact Submodule.mem_iSup_of_mem (i + j)
            ((gradedMonoid_strandGrading k n).mul_mem hx hy)
        | zero => simp
        | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
      | zero => simp
      | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz

variable {k n}

/-- A derivation with the generator values `x²` and `-xδ - δy` has degree `2`. -/
theorem strandDerivation_mem_strandGrading {D : StrandAlgebra k n →ₗ[k] StrandAlgebra k n}
    (hD : PDG.IsLeibniz D) (hx : ∀ i, D (dot k i) = dot k i ^ 2)
    (hu : ∀ j, D (crossing k j) =
      -(dot k (leftStrand j) * crossing k j) - crossing k j * dot k (rightStrand j))
    (d : ℤ) {a : StrandAlgebra k n} (ha : a ∈ strandGrading k n d) :
    D a ∈ strandGrading k n (d + 2) := by
  refine Submodule.span_induction ?_ (by simp)
    (fun a b _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun r a _ ha => by rw [map_smul]; exact Submodule.smul_mem _ r ha) ha
  rintro _ ⟨l, rfl, rfl⟩
  clear ha
  induction l with
  | nil =>
    have h1 : D 1 = 0 := by simpa using hD 1 1
    simp [h1]
  | cons g l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons, hD]
    refine add_mem ?_ ?_
    · rw [add_right_comm]
      refine (gradedMonoid_strandGrading k n).mul_mem ?_
        (Submodule.subset_span ⟨l, rfl, rfl⟩)
      rcases g with i | j
      · exact Submodule.subset_span ⟨[.inl i, .inl i], by simp [hx, pow_two]⟩
      · simp only [Sum.elim_inr, hu]
        exact sub_mem (neg_mem (Submodule.subset_span ⟨[.inl (leftStrand j), .inr j], by simp⟩))
          (Submodule.subset_span ⟨[.inr j, .inl (rightStrand j)], by simp⟩)
    · rw [add_assoc]
      exact (gradedMonoid_strandGrading k n).mul_mem
        (Submodule.subset_span ⟨[g], by simp⟩) ih

end Grading

/-- In characteristic `p` there is exactly one derivation of `NH_n` with `x ↦ x²` and
`δ ↦ -xδ - δy`, and it makes `NH_n` a p-DG algebra. -/
theorem existsUnique_strandDerivation (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k] [IsDomain k]
    [CharP k p] (n : ℕ) :
    ∃ D : StrandAlgebra k n →ₗ[k] StrandAlgebra k n,
      (∀ i, D (dot k i) = dot k i ^ 2) ∧
      (∀ j, D (crossing k j) =
        -(dot k (leftStrand j) * crossing k j) - crossing k j * dot k (rightStrand j)) ∧
      PDG.IsPDGAlgebra p 2 (strandGrading k n) D ∧
      ∀ D' : StrandAlgebra k n →ₗ[k] StrandAlgebra k n,
        PDG.IsLeibniz D' → (∀ i, D' (dot k i) = dot k i ^ 2) →
        (∀ j, D' (crossing k j) =
          -(dot k (leftStrand j) * crossing k j) - crossing k j * dot k (rightStrand j)) →
        D' = D := by
  suffices H : ∃ D : StrandAlgebra k n →ₗ[k] StrandAlgebra k n, PDG.IsLeibniz D ∧
      (∀ i, D (dot k i) = dot k i ^ 2) ∧
      (∀ j, D (crossing k j) =
        -(dot k (leftStrand j) * crossing k j) - crossing k j * dot k (rightStrand j)) ∧
      D ^ p = 0 by
    obtain ⟨D, hD, hx, hu, hp⟩ := H
    refine ⟨D, hx, hu, ⟨gradedMonoid_strandGrading k n, isInternal_strandGrading k n, hD,
      fun d a ha => strandDerivation_mem_strandGrading hD hx hu d ha, hp⟩,
      fun D' hD' hx' hu' => ?_⟩
    refine linearMap_leibniz_ext (adjoin_range_dot_union_range_crossing k n) hD' hD ?_
    rintro _ (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · rw [hx', hx]
    · rw [hu', hu]
  rcases n with - | m
  · exact ⟨0, fun a b => by simp, fun i => i.elim0, fun j => j.elim0,
      zero_pow (Fact.out : p.Prime).ne_zero⟩
  · obtain ⟨E, ⟨hE, hEx, hEu⟩, -⟩ := NilHeckeAlgebra.existsUnique_dotSquareDerivation k m
    have hp := NilHeckeAlgebra.dotSquareDerivation_pow_char hE hEx hEu p
    let c := (strandEquiv k m).symm.toLinearEquiv.conjAlgEquiv k
    have hc (a : StrandAlgebra k (m + 1)) :
        c E a = (strandEquiv k m).symm (E (strandEquiv k m a)) := rfl
    refine ⟨c E, fun a b => ?_, fun i => ?_, fun j => ?_, by rw [← map_pow, hp, map_zero]⟩
    · simp [hc, hE]
    · rw [hc, strandEquiv_dot, hEx, ← strandEquiv_dot k m i, map_pow, AlgEquiv.symm_apply_apply]
    · rw [hc, strandEquiv_crossing k m j, hEu, ← strandEquiv_dot k m, ← strandEquiv_dot k m,
        ← strandEquiv_crossing k m j]
      simp only [map_sub, map_neg, map_mul, AlgEquiv.symm_apply_apply]
      rfl

end NilHecke
