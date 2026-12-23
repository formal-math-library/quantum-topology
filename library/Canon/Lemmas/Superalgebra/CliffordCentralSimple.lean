/-
Clifford algebras of nondegenerate quadratic forms are central simple superalgebras.
-/
import Canon.Algebra.Superalgebra.CentralSimple
import Canon.KTheory.CliffordTwisting
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.QuadraticForm.Radical

/-!
# Clifford algebras are central simple superalgebras

Let `Q` be a quadratic form on a finite-dimensional vector space over a field in which `2 ≠ 0`,
with nondegenerate polar form. The supercommutator with a vector `v` is the contraction by the
linear form that the polar form gives for `v`, so every contraction is a supercommutator. Every
nonzero space that contractions preserve contains a nonzero scalar, and only scalars are killed by
all contractions.

## Main results

* `BrauerWall.isCentralSimple_evenOdd`: the Clifford algebra of `Q`, graded by parity, is a central
  simple superalgebra.
* `KTheory.LinearAtlas.isCentralSimple_cliffordTwisting`: so are the fibres of a Clifford twisting.
-/

universe u

open CliffordAlgebra

namespace BrauerWall

variable {k V : Type u} [Field k] [AddCommGroup V] [Module k V] {Q : QuadraticForm k V}

/-- **The supercommutator with a vector is the contraction by its polar form.** -/
theorem contractLeft_polarBilin (v : V) (x : CliffordAlgebra Q) :
    contractLeft (Q.polarBilin v) x = ι Q v * x - involute x * ι Q v := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [contractLeft_algebraMap, AlgHom.commutes, Algebra.commutes, sub_self]
  | add x y hx hy => rw [map_add, hx, hy, map_add, mul_add, add_mul]; abel
  | ι_mul x w hx =>
    rw [contractLeft_ι_mul, hx, map_mul, involute_ι, QuadraticMap.polarBilin_apply_apply,
      Algebra.smul_def, ← ι_mul_ι_add_swap]
    noncomm_ring

section Basis

variable {I : Type*} (b : Module.Basis I k V)

/-- For a finite set `s` of basis vectors there is a space `M` that contains the scalars, is stable
under multiplication by these vectors and is killed by the other coordinates, and whose elements
killed by all coordinates are scalars: the span of the products of vectors in `s`. -/
theorem exists_submodule (s : Finset I) :
    ∃ M : Submodule k (CliffordAlgebra Q), (∀ r, algebraMap k _ r ∈ M) ∧
      (∀ i ∈ s, ∀ x ∈ M, ι Q (b i) * x ∈ M) ∧
      (∀ i ∉ s, ∀ x ∈ M, contractLeft (b.coord i) x = 0) ∧
      ∀ x ∈ M, (∀ i ∈ s, contractLeft (b.coord i) x = 0) → x ∈ Set.range (algebraMap k _) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨LinearMap.range (Algebra.linearMap k _), fun r => ⟨r, rfl⟩, fun i hi => ?_, ?_, ?_⟩
    · simp at hi
    · rintro i - _ ⟨r, rfl⟩
      exact contractLeft_algebraMap _ _ r
    · rintro _ ⟨r, rfl⟩ -
      exact ⟨r, rfl⟩
  | insert i s hi ih =>
    obtain ⟨M, h₁, h₂, h₃, h₄⟩ := ih
    have hM : ∀ {x}, x ∈ M ⊔ M.map (LinearMap.mulLeft k (ι Q (b i))) ↔
        ∃ a ∈ M, ∃ c ∈ M, a + ι Q (b i) * c = x := by
      intro x
      simp [Submodule.mem_sup]
    refine ⟨M ⊔ M.map (LinearMap.mulLeft k (ι Q (b i))), fun r => Submodule.mem_sup_left (h₁ r),
      fun j hj x hx => ?_, fun j hj x hx => ?_, fun x hx h => ?_⟩
    · obtain ⟨a, ha, c, hc, rfl⟩ := hM.1 hx
      rcases Finset.mem_insert.1 hj with rfl | hj
      · refine hM.2 ⟨Q (b j) • c, M.smul_mem _ hc, a, ha, ?_⟩
        rw [mul_add, ← mul_assoc, ι_sq_scalar, Algebra.smul_def, add_comm]
      · refine hM.2 ⟨ι Q (b j) * a + QuadraticMap.polar Q (b j) (b i) • c,
          M.add_mem (h₂ j hj a ha) (M.smul_mem _ hc), -(ι Q (b j) * c),
          M.neg_mem (h₂ j hj c hc), ?_⟩
        rw [Algebra.smul_def, ← ι_mul_ι_add_swap]
        noncomm_ring
    · obtain ⟨a, ha, c, hc, rfl⟩ := hM.1 hx
      rw [Finset.mem_insert, not_or] at hj
      rw [map_add, contractLeft_ι_mul, h₃ j hj.2 a ha, h₃ j hj.2 c hc, b.coord_apply,
        b.repr_self_apply, if_neg (Ne.symm hj.1), zero_smul, mul_zero, sub_zero, add_zero]
    · obtain ⟨a, ha, c, hc, rfl⟩ := hM.1 hx
      have hc0 : c = 0 := by
        have := h i (Finset.mem_insert_self i s)
        rwa [map_add, contractLeft_ι_mul, h₃ i hi a ha, h₃ i hi c hc, b.coord_apply,
          b.repr_self_apply, if_pos rfl, one_smul, mul_zero, sub_zero, zero_add] at this
      rw [hc0, mul_zero, add_zero] at h ⊢
      exact h₄ a ha fun j hj => h j (Finset.mem_insert_of_mem hj)

/-- A nonzero space that contractions preserve contains a nonzero element that given coordinates
kill. -/
theorem exists_contractLeft_coord_eq_zero {J : Submodule k (CliffordAlgebra Q)} (hJ : J ≠ ⊥)
    (h : ∀ d, ∀ x ∈ J, contractLeft d x ∈ J) (s : Finset I) :
    ∃ x ∈ J, x ≠ 0 ∧ ∀ i ∈ s, contractLeft (b.coord i) x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx, h0⟩ := J.ne_bot_iff.1 hJ
    exact ⟨x, hx, h0, by simp⟩
  | insert i s hi ih =>
    obtain ⟨x, hx, h0, hs⟩ := ih
    by_cases hc : contractLeft (b.coord i) x = 0
    · exact ⟨x, hx, h0, fun j hj => (Finset.mem_insert.1 hj).elim (fun e => e ▸ hc) (hs j)⟩
    · refine ⟨_, h _ x hx, hc, fun j hj => ?_⟩
      rcases Finset.mem_insert.1 hj with rfl | hj
      · exact contractLeft_contractLeft _ x
      · rw [contractLeft_comm, hs j hj, map_zero, neg_zero]

end Basis

variable [Module.Finite k V]

/-- **Only scalars are killed by all contractions.** -/
theorem mem_range_of_contractLeft_eq_zero {x : CliffordAlgebra Q}
    (h : ∀ d, contractLeft d x = 0) : x ∈ Set.range (algebraMap k (CliffordAlgebra Q)) := by
  let b := Module.finBasis k V
  obtain ⟨M, h₁, h₂, -, h₄⟩ := exists_submodule (Q := Q) b Finset.univ
  refine h₄ x ?_ fun i _ => h _
  clear h
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => exact h₁ r
  | add x y hx hy => exact M.add_mem hx hy
  | ι_mul x v hx =>
    rw [← b.sum_repr v, map_sum, Finset.sum_mul]
    refine M.sum_mem fun i _ => ?_
    rw [map_smul, smul_mul_assoc]
    exact M.smul_mem _ (h₂ i (Finset.mem_univ i) x hx)

/-- **A nonzero space that contractions preserve contains `1`.** -/
theorem one_mem_of_contractLeft_mem {J : Submodule k (CliffordAlgebra Q)} (hJ : J ≠ ⊥)
    (h : ∀ d, ∀ x ∈ J, contractLeft d x ∈ J) : 1 ∈ J := by
  let b := Module.finBasis k V
  obtain ⟨x, hx, h0, hs⟩ := exists_contractLeft_coord_eq_zero b hJ h Finset.univ
  obtain ⟨r, rfl⟩ := mem_range_of_contractLeft_eq_zero (x := x) fun d => by
    rw [← b.sum_dual_apply_smul_coord d, map_sum, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by
      rw [map_smul, LinearMap.smul_apply, hs i (Finset.mem_univ i), smul_zero]
  have hr : r ≠ 0 := fun e => h0 (by rw [e, map_zero])
  have := J.smul_mem r⁻¹ hx
  rwa [Algebra.smul_def, ← map_mul, inv_mul_cancel₀ hr, map_one] at this

/-- **The Clifford algebra of a nondegenerate form is a central simple superalgebra.** -/
theorem isCentralSimple_evenOdd (h2 : (2 : k) ≠ 0) (Q : QuadraticForm k V)
    (hQ : (QuadraticMap.polarBilin Q).Nondegenerate) :
    IsCentralSimple (CliffordAlgebra.evenOdd Q) := by
  let _ : Invertible (2 : k) := invertibleOfNonzero h2
  have hd : Function.Surjective Q.polarBilin := by
    have hi : Function.Injective Q.polarBilin :=
      LinearMap.ker_eq_bot.1 (LinearMap.separatingLeft_iff_ker_eq_bot.1 hQ.1)
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      Subspace.dual_finrank_eq.symm).1 hi
  refine ⟨inferInstance, ?_, fun I _ hI => ?_, fun i z hz hc => ?_⟩
  · have : Module.Finite k (ExteriorAlgebra k V) :=
      Module.Finite.of_basis (Module.finBasis k V).ExteriorAlgebra
    exact Module.Finite.equiv (equivExterior Q).symm
  · refine or_iff_not_imp_left.2 fun h0 => I.eq_top_iff_one.2 ?_
    refine one_mem_of_contractLeft_mem (J := I.restrictScalars k)
      (fun h => h0 ((Submodule.restrictScalars_eq_bot_iff _ _ _).1 h)) fun d x hx => ?_
    obtain ⟨v, rfl⟩ := hd d
    rw [contractLeft_polarBilin]
    refine I.sub_mem (I.mul_mem_left _ hx) (I.mul_mem_right _ ?_)
    obtain ⟨a, ha, c, hc, rfl⟩ := Submodule.mem_sup.1
      ((evenOdd_isCompl Q).sup_eq_top ▸ Submodule.mem_top (x := x))
    have h₀ := hI 0 hx
    have h₁ := hI 1 hx
    rw [DirectSum.decompose_add, DirectSum.decompose_of_mem _ ha, DirectSum.decompose_of_mem _ hc,
      DirectSum.add_apply] at h₀ h₁
    rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (by decide), add_zero] at h₀
    rw [DirectSum.of_eq_same, DirectSum.of_eq_of_ne _ _ _ (by decide), zero_add] at h₁
    rw [map_add, involute_eq_of_mem_even ha, involute_eq_of_mem_odd hc]
    exact I.add_mem h₀ (I.neg_mem h₁)
  · refine mem_range_of_contractLeft_eq_zero fun d => ?_
    obtain ⟨v, rfl⟩ := hd d
    have h := hc 1 _ (ι_mem_evenOdd_one Q v)
    rw [contractLeft_polarBilin]
    obtain rfl | rfl := (by decide : ∀ i : ZMod 2, i = 0 ∨ i = 1) i
    · rw [involute_eq_of_mem_even hz, h]
      simp
    · rw [involute_eq_of_mem_odd hz, neg_mul, h]
      simp [ZMod.val_one]

end BrauerWall

namespace KTheory.LinearAtlas

variable {S : Type} [TopologicalSpace S] {P N : S → Type} [∀ s, AddCommGroup (P s)]
  [∀ s, Module ℝ (P s)] [∀ s, AddCommGroup (N s)] [∀ s, Module ℝ (N s)] {A : LinearAtlas P}
  {B : LinearAtlas N}

/-- The complexification of a nondegenerate real form is nondegenerate. -/
theorem nondegenerate_baseChange {M : Type} [AddCommGroup M] [Module ℝ M] [Module.Finite ℝ M]
    {b : LinearMap.BilinForm ℝ M} (hb : b.Nondegenerate) : (b.baseChange ℂ).Nondegenerate := by
  let c := Module.finBasis ℝ M
  refine (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero (c.baseChange ℂ)).2 ?_
  have e : LinearMap.BilinForm.toMatrix (c.baseChange ℂ) (b.baseChange ℂ) =
      (algebraMap ℝ ℂ).mapMatrix (LinearMap.BilinForm.toMatrix c b) := by
    ext i j
    simp [Algebra.smul_def]
  rw [e, ← RingHom.map_det]
  exact (map_ne_zero _).2 ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero c).1 hb)

/-- The form on a fibre is positive definite. -/
theorem posDef_fiberForm (A : LinearAtlas P) (s : S) : (A.fiberForm s).PosDef := fun x hx => by
  have h : (A.frame (A.chartAt s) s (A.mem_dom_chartAt s)).symm x ≠ 0 := by simpa using hx
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  rw [fiberForm, QuadraticMap.comp_apply, sumSquares_apply]
  exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

/-- **The fibres of a Clifford twisting are central simple superalgebras.** -/
theorem isCentralSimple_cliffordTwisting (hA : A.IsOrthogonal) (hB : B.IsOrthogonal) (s : S) :
    BrauerWall.IsCentralSimple ((LinearAtlas.cliffordTwisting hA hB).fiber s).grading := by
  have : Module.Finite ℝ (P s) :=
    Module.Finite.equiv (A.frame (A.chartAt s) s (A.mem_dom_chartAt s))
  have : Module.Finite ℝ (N s) :=
    Module.Finite.equiv (B.frame (B.chartAt s) s (B.mem_dom_chartAt s))
  have : Invertible (2 : ℂ) := invertibleOfNonzero two_ne_zero
  refine BrauerWall.isCentralSimple_evenOdd two_ne_zero _ ?_
  rw [QuadraticForm.polarBilin_baseChange]
  refine nondegenerate_baseChange (QuadraticMap.nondegenerate_polar_iff.2
    (QuadraticMap.nondegenerate_iff_radical_eq_bot.2 ((Submodule.eq_bot_iff _).2 fun x hx => ?_)))
  have h := (QuadraticMap.mem_radical_iff'.1 hx).2 (x.1, -x.2)
  have e : x + (x.1, -x.2) = ((2 : ℝ) • x.1, 0) := Prod.ext (two_smul ℝ x.1).symm (add_neg_cancel _)
  rw [e] at h
  simp only [virtualForm, QuadraticMap.prod_apply, QuadraticMap.map_smul, neg_apply,
    QuadraticMap.map_zero, QuadraticMap.map_neg, smul_eq_mul] at h
  have h₁ := (posDef_fiberForm A s).nonneg x.1
  have h₂ := (posDef_fiberForm B s).nonneg x.2
  exact Prod.ext ((posDef_fiberForm A s).anisotropic _ (by linarith))
    ((posDef_fiberForm B s).anisotropic _ (by linarith))

end KTheory.LinearAtlas
