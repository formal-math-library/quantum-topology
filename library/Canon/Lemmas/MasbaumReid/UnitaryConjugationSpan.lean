/-
The linear span of the conjugations by unitary matrices.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-!
# The span of the conjugations by unitary matrices

The operators `X ↦ U X U*`, with `U` in a dense set of unitary matrices, span all the operators
which vanish on the scalars and take values of trace zero.  So in finitely many conjugations
every matrix unit of trace zero is reached from every nonzero matrix of trace zero.

## Main results

* `MasbaumReid.smulRight_mem_span_conj`: the elementary operators are in the span.
* `MasbaumReid.exists_sum_conj_eq`: the same with finitely many elements of a dense set.
-/

noncomputable section

open Matrix Finset ComplexConjugate

namespace MasbaumReid

variable {n : ℕ}

/-- Square complex matrices. -/
abbrev CMat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- Conjugation by a unitary matrix. -/
def conjMap (U : Matrix.unitaryGroup (Fin n) ℂ) : CMat n →ₗ[ℂ] CMat n :=
  LinearMap.mulLeftRight ℂ ((U : (CMat n)), star (U : (CMat n)))

/-- The span of the conjugations. -/
def conjSpan (n : ℕ) : Submodule ℂ (CMat n →ₗ[ℂ] CMat n) :=
  Submodule.span ℂ (Set.range (conjMap (n := n)))

/-- The value of a conjugation. -/
theorem conjMap_apply (U : Matrix.unitaryGroup (Fin n) ℂ) (X : CMat n) :
    conjMap U X = (U : (CMat n)) * X * star (U : (CMat n)) := rfl

/-- The span is closed under composition. -/
theorem comp_mem_conjSpan {f g : CMat n →ₗ[ℂ] CMat n} (hf : f ∈ conjSpan n)
    (hg : g ∈ conjSpan n) :
    f ∘ₗ g ∈ conjSpan n := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨U, rfl⟩ := hf
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨V, rfl⟩ := hg
      refine Submodule.subset_span ⟨U * V, LinearMap.ext fun X => ?_⟩
      simp [conjMap_apply, mul_assoc, star_mul]
    | zero => simp
    | add g h _ _ h1 h2 => rw [LinearMap.comp_add]; exact add_mem h1 h2
    | smul c g _ h1 => rw [LinearMap.comp_smul]; exact Submodule.smul_mem _ _ h1
  | zero => simp
  | add f h _ _ h1 h2 => rw [LinearMap.add_comp]; exact add_mem h1 h2
  | smul c f _ h1 => rw [LinearMap.smul_comp]; exact Submodule.smul_mem _ _ h1

/-- A diagonal unitary matrix moving one phase. -/
def phase (k : Fin n) (z : ℂ) (hz : z * conj z = 1) : Matrix.unitaryGroup (Fin n) ℂ :=
  ⟨diagonal (Function.update 1 k z), by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose,
      diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    by_cases h : a = k
    · subst h; simp [hz]
    · simp [h]⟩

/-- The entries of a conjugate by a phase. -/
theorem conjMap_phase_apply (k : Fin n) (z : ℂ) (hz : z * conj z = 1) (X : CMat n) (a b : Fin n) :
    conjMap (phase k z hz) X a b =
      (if a = k then z else 1) * X a b * (if b = k then conj z else 1) := by
  rw [conjMap_apply, show ((phase k z hz : Matrix.unitaryGroup (Fin n) ℂ) : (CMat n)) =
    diagonal (Function.update 1 k z) from rfl, star_eq_conjTranspose, diagonal_conjTranspose,
    mul_diagonal, diagonal_mul]
  by_cases ha : a = k <;> by_cases hb : b = k <;> simp [ha, hb]

/-- Taking one entry off the diagonal. -/
theorem single_entry_mem {k l : Fin n} (hkl : k ≠ l) :
    (Matrix.entryLinearMap ℂ ℂ k l).smulRight (Matrix.single k l (1 : ℂ)) ∈ conjSpan n := by
  have hI : Complex.I * conj Complex.I = 1 := by simp
  have hI' : -Complex.I * conj (-Complex.I) = 1 := by simp
  have h1 : (1 : ℂ) * conj (1 : ℂ) = 1 := by simp
  have h1' : (-1 : ℂ) * conj (-1 : ℂ) = 1 := by simp
  let P : Fin n → ℂ → (CMat n →ₗ[ℂ] CMat n) := fun a w => (4⁻¹ : ℂ) •
    (conjMap (phase a 1 h1) -
    w • conjMap (phase a Complex.I hI) - conjMap (phase a (-1) h1') +
    w • conjMap (phase a (-Complex.I) hI'))
  have hP : ∀ a w, P a w ∈ conjSpan n := fun a w =>
    Submodule.smul_mem _ _ (add_mem (sub_mem (sub_mem (Submodule.subset_span ⟨_, rfl⟩)
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)))
      (Submodule.subset_span ⟨_, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)))
  have key : (Matrix.entryLinearMap ℂ ℂ k l).smulRight (Matrix.single k l (1 : ℂ)) =
      P k Complex.I ∘ₗ P l (-Complex.I) := by
    refine LinearMap.ext fun X => Matrix.ext fun a b => ?_
    simp only [P, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
      LinearMap.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      conjMap_phase_apply, LinearMap.smulRight_apply, Matrix.entryLinearMap_apply,
      Matrix.single_apply, smul_eq_mul]
    by_cases hak : a = k <;> by_cases hbk : b = k <;> by_cases hal : a = l <;>
      by_cases hbl : b = l <;>
      simp_all [eq_comm] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
  rw [key]
  exact comp_mem_conjSpan (hP _ _) (hP _ _)

/-- Moving an entry off the diagonal to another place off the diagonal. -/
theorem entry_smulRight_mem {k l i j : Fin n} (hkl : k ≠ l) (hij : i ≠ j) :
    (Matrix.entryLinearMap ℂ ℂ k l).smulRight (Matrix.single i j (1 : ℂ)) ∈ conjSpan n := by
  classical
  obtain ⟨σ, hσi, hσj⟩ : ∃ σ : Equiv.Perm (Fin n), σ i = k ∧ σ j = l := by
    have hne : Equiv.swap i k j ≠ k := by
      rw [Equiv.swap_apply_def]
      split_ifs <;> simp_all [eq_comm]
    exact ⟨Equiv.swap (Equiv.swap i k j) l * Equiv.swap i k,
      by simp [Equiv.swap_apply_of_ne_of_ne hne.symm hkl], by simp⟩
  have hσ : σ.permMatrix ℂ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
      ← Matrix.permMatrix_mul]
    simp
  have h : conjMap ⟨_, hσ⟩ ∘ₗ (Matrix.entryLinearMap ℂ ℂ k l).smulRight (Matrix.single k l (1 : ℂ))
      = (Matrix.entryLinearMap ℂ ℂ k l).smulRight (Matrix.single i j (1 : ℂ)) := by
    refine LinearMap.ext fun X => Matrix.ext fun a b => ?_
    simp only [LinearMap.comp_apply, conjMap_apply, star_eq_conjTranspose,
      Matrix.conjTranspose_permMatrix, LinearMap.smulRight_apply, Matrix.entryLinearMap_apply]
    rw [Equiv.Perm.permMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
      PEquiv.mul_toMatrix_toPEquiv]
    simp [Matrix.single_apply, ← hσi, ← hσj, Equiv.Perm.inv_def, σ.injective.eq_iff]
  rw [← h]
  exact comp_mem_conjSpan (Submodule.subset_span ⟨_, rfl⟩) (single_entry_mem hkl)

/-- The rotation by the angle with cosine three fifths in a plane of two coordinates. -/
def rotation (i j : Fin n) : (CMat n) := Matrix.of fun a b =>
  if a = i then (if b = i then 3 / 5 else if b = j then -(4 / 5) else 0)
  else if a = j then (if b = i then 4 / 5 else if b = j then 3 / 5 else 0)
  else if a = b then 1 else 0

/-- It is unitary. -/
theorem rotation_mem {i j : Fin n} (hij : i ≠ j) :
    rotation i j ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  classical
  rw [Matrix.mem_unitaryGroup_iff]
  ext a b
  rw [Matrix.mul_apply, ← sum_subset (subset_univ ({i, j, a} : Finset (Fin n))) ?_]
  · by_cases hai : a = i <;> by_cases haj : a = j <;> by_cases hbi : b = i <;>
      by_cases hbj : b = j <;> by_cases hab : a = b <;>
      simp_all [rotation, Matrix.one_apply, sum_insert, eq_comm, map_ofNat] <;> norm_num
  · intro c _ hc
    simp only [mem_insert, mem_singleton, not_or] at hc
    simp [rotation, hc.1, hc.2.1, Ne.symm hc.2.2]

/-- Taking the diagonal part. -/
theorem diag_mem :
    (LinearMap.id : CMat n →ₗ[ℂ] CMat n) -
      ∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2),
      (Matrix.entryLinearMap ℂ ℂ p.1 p.2).smulRight (Matrix.single p.1 p.2 (1 : ℂ)) ∈
        conjSpan n := by
  refine sub_mem (Submodule.subset_span ⟨1, LinearMap.ext fun X => ?_⟩)
    (sum_mem fun p hp => single_entry_mem (mem_filter.1 hp).2)
  simp [conjMap_apply]

/-- The value of the diagonal part. -/
theorem diag_apply (X : CMat n) :
    ((LinearMap.id : CMat n →ₗ[ℂ] CMat n) -
      ∑ p ∈ univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2),
      (Matrix.entryLinearMap ℂ ℂ p.1 p.2).smulRight (Matrix.single p.1 p.2 (1 : ℂ))) X =
        diagonal fun a => X a a := by
  classical
  ext a b
  simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.coe_sum, Finset.sum_apply,
    Matrix.sub_apply, Matrix.sum_apply, LinearMap.smulRight_apply, Matrix.entryLinearMap_apply,
    Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : a = b
  · subst h
    rw [sum_eq_zero, sub_zero, diagonal_apply_eq]
    intro p hp
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact (mem_filter.1 hp).2 (h1.trans h2.symm)
  · rw [sum_eq_single (a, b), if_pos ⟨rfl, rfl⟩, sub_self, diagonal_apply_ne _ h]
    · intro p _ hp
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact hp (Prod.ext h1 h2)
    · intro hm
      simp [h] at hm

/-- From an entry off the diagonal to a difference of diagonal units. -/
theorem entry_smulRight_sub_mem {k l : Fin n} (hkl : k ≠ l) (i j : Fin n) :
    (Matrix.entryLinearMap ℂ ℂ k l).smulRight
      (Matrix.single i i (1 : ℂ) - Matrix.single j j 1) ∈ conjSpan n := by
  classical
  rcases eq_or_ne i j with rfl | hij
  · convert (conjSpan n).zero_mem
    ext X; simp
  set D : CMat n →ₗ[ℂ] CMat n := (Matrix.entryLinearMap ℂ ℂ k l).smulRight
    (Matrix.single i i (1 : ℂ) - Matrix.single j j 1) with hD
  have h : (-(25 / 12) : ℂ) • ((((LinearMap.id : CMat n →ₗ[ℂ] CMat n) -
      ∑ p ∈ univ.filter
      (fun p : Fin n × Fin n => p.1 ≠ p.2), (Matrix.entryLinearMap ℂ ℂ p.1 p.2).smulRight
        (Matrix.single p.1 p.2 (1 : ℂ))) ∘ₗ conjMap ⟨_, rotation_mem hij⟩) ∘ₗ
        (Matrix.entryLinearMap ℂ ℂ k l).smulRight (Matrix.single i j (1 : ℂ))) = D := by
    refine LinearMap.ext fun X => ?_
    simp only [D, LinearMap.smul_apply, LinearMap.comp_apply, diag_apply, conjMap_apply,
      LinearMap.smulRight_apply, Matrix.entryLinearMap_apply]
    ext a b
    by_cases hab : a = b
    · subst hab
      rw [Matrix.smul_apply, diagonal_apply_eq, mul_smul_comm, smul_mul_assoc,
        Matrix.smul_apply, Matrix.mul_apply, sum_eq_single j ?_ (by simp)]
      · rw [Matrix.mul_single_apply_same]
        by_cases hai : a = i <;> by_cases haj : a = j <;>
          simp_all [rotation, Matrix.single_apply, eq_comm] <;> ring
      · intro c _ hc
        rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hc, zero_mul]
    · rw [Matrix.smul_apply, diagonal_apply_ne _ hab]
      simp [Matrix.single_apply]
      grind
  rw [← h]
  exact Submodule.smul_mem _ _ (comp_mem_conjSpan (comp_mem_conjSpan diag_mem
    (Submodule.subset_span ⟨_, rfl⟩)) (entry_smulRight_mem hkl hij))

/-- From a difference of diagonal entries to a unit off the diagonal. -/
theorem sub_entry_smulRight_mem {i j : Fin n} (hij : i ≠ j) (k l : Fin n) :
    (Matrix.entryLinearMap ℂ ℂ k k - Matrix.entryLinearMap ℂ ℂ l l).smulRight
      (Matrix.single i j (1 : ℂ)) ∈ conjSpan n := by
  classical
  rcases eq_or_ne k l with rfl | hkl
  · convert (conjSpan n).zero_mem
    ext X; simp
  set D : CMat n →ₗ[ℂ] CMat n :=
    (Matrix.entryLinearMap ℂ ℂ k k - Matrix.entryLinearMap ℂ ℂ l l).smulRight
    (Matrix.single i j (1 : ℂ)) with hD
  have h : (25 / 12 : ℂ) • (((Matrix.entryLinearMap ℂ ℂ k l).smulRight (Matrix.single i j (1 : ℂ))
      ∘ₗ conjMap ⟨_, rotation_mem hkl⟩) ∘ₗ ((LinearMap.id : CMat n →ₗ[ℂ] CMat n) -
      ∑ p ∈ univ.filter
      (fun p : Fin n × Fin n => p.1 ≠ p.2), (Matrix.entryLinearMap ℂ ℂ p.1 p.2).smulRight
        (Matrix.single p.1 p.2 (1 : ℂ)))) = D := by
    refine LinearMap.ext fun X => ?_
    rw [hD, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, diag_apply]
    simp only [conjMap_apply, LinearMap.smulRight_apply, Matrix.entryLinearMap_apply,
      LinearMap.sub_apply, smul_smul]
    congr 1
    rw [Matrix.mul_apply, ← sum_subset (subset_univ ({k, l} : Finset (Fin n))) ?_]
    · simp [sum_pair hkl, rotation, hkl.symm, map_ofNat, Matrix.mul_diagonal]
      ring
    · intro c _ hc
      simp only [mem_insert, mem_singleton, not_or] at hc
      simp [rotation, Matrix.mul_diagonal, hc.1, hc.2]
  rw [← h]
  exact Submodule.smul_mem _ _ (comp_mem_conjSpan (comp_mem_conjSpan
    (entry_smulRight_mem hkl hij) (Submodule.subset_span ⟨_, rfl⟩)) diag_mem)

/-- The part of trace zero. -/
def tracelessPart (n : ℕ) : CMat n →ₗ[ℂ] CMat n :=
  LinearMap.id - (n : ℂ)⁻¹ • (Matrix.traceLinearMap (Fin n) ℂ ℂ).smulRight 1

/-- **The elementary operators are in the span.** -/
theorem smulRight_mem_span_conj (hn : 2 ≤ n) (k l i j : Fin n) :
    (Matrix.entryLinearMap ℂ ℂ k l ∘ₗ tracelessPart n).smulRight
      (tracelessPart n (Matrix.single i j 1)) ∈ conjSpan n := by
  classical
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  -- the traceless parts are combinations of units off the diagonal and differences
  set F : Set ((CMat n) →ₗ[ℂ] ℂ) := {φ | ∀ i j : Fin n, i ≠ j →
    φ.smulRight (Matrix.single i j (1 : ℂ)) ∈ conjSpan n} with hF
  have hφ : Matrix.entryLinearMap ℂ ℂ k l ∘ₗ tracelessPart n ∈ F := by
    intro a b hab
    rcases eq_or_ne k l with rfl | hkl
    · have : Matrix.entryLinearMap ℂ ℂ k k ∘ₗ tracelessPart n = (n : ℂ)⁻¹ •
          ∑ c, (Matrix.entryLinearMap ℂ ℂ k k - Matrix.entryLinearMap ℂ ℂ c c) := by
        refine LinearMap.ext fun X => ?_
        simp [tracelessPart, Matrix.trace, sum_sub_distrib]
        field_simp
      have e : ((n : ℂ)⁻¹ • ∑ c, (Matrix.entryLinearMap ℂ ℂ k k -
          Matrix.entryLinearMap ℂ ℂ c c)).smulRight (Matrix.single a b (1 : ℂ)) = (n : ℂ)⁻¹ •
          ∑ c, (Matrix.entryLinearMap ℂ ℂ k k - Matrix.entryLinearMap ℂ ℂ c c).smulRight
            (Matrix.single a b (1 : ℂ)) := LinearMap.ext fun X => by
        simp only [LinearMap.smulRight_apply, LinearMap.smul_apply, LinearMap.coe_sum,
          Finset.sum_apply, smul_eq_mul, mul_smul, sum_smul]
      rw [this, e]
      exact Submodule.smul_mem _ _ (sum_mem fun c _ => sub_entry_smulRight_mem hab k c)
    · have : Matrix.entryLinearMap ℂ ℂ k l ∘ₗ tracelessPart n = Matrix.entryLinearMap ℂ ℂ k l := by
        refine LinearMap.ext fun X => ?_
        simp [tracelessPart, hkl]
      rw [this]
      exact entry_smulRight_mem hkl hab
  set φ := Matrix.entryLinearMap ℂ ℂ k l ∘ₗ tracelessPart n
  rcases eq_or_ne i j with rfl | hij
  · have hY : tracelessPart n (Matrix.single i i 1) =
        (n : ℂ)⁻¹ • ∑ c, (Matrix.single i i (1 : ℂ) - Matrix.single c c 1) := by
      rw [sum_sub_distrib]
      simp [tracelessPart, smul_sub, ← Matrix.diagonal_one, ← Matrix.sum_single_eq_diagonal,
        Matrix.smul_single, hn0, ← Nat.cast_smul_eq_nsmul ℂ]
    rw [hY, show φ.smulRight ((n : ℂ)⁻¹ • ∑ c, (Matrix.single i i (1 : ℂ) -
        Matrix.single c c 1)) = (n : ℂ)⁻¹ • ∑ c, φ.smulRight (Matrix.single i i (1 : ℂ) -
          Matrix.single c c 1) from LinearMap.ext fun X => by
          simp only [LinearMap.smulRight_apply, LinearMap.smul_apply, LinearMap.coe_sum,
            Finset.sum_apply]
          rw [smul_comm, smul_sum]]
    refine Submodule.smul_mem _ _ (sum_mem fun c _ => ?_)
    rcases eq_or_ne i c with rfl | hic
    · convert (conjSpan n).zero_mem
      ext X; simp
    have : φ.smulRight (Matrix.single i i (1 : ℂ) - Matrix.single c c 1) =
        (Matrix.entryLinearMap ℂ ℂ i c).smulRight
          (Matrix.single i i (1 : ℂ) - Matrix.single c c 1) ∘ₗ
            φ.smulRight (Matrix.single i c (1 : ℂ)) := by
      ext X; simp [Matrix.single_apply]
    rw [this]
    exact comp_mem_conjSpan (entry_smulRight_sub_mem hic i c) (hφ i c hic)
  · rw [show tracelessPart n (Matrix.single i j 1) = Matrix.single i j (1 : ℂ) by
      simp [tracelessPart, hij]]
    exact hφ i j hij

/-- **Finitely many elements of a dense set suffice.** -/
theorem exists_sum_conj_eq (hn : 2 ≤ n) {S : Set (Matrix.unitaryGroup (Fin n) ℂ)} (hS : Dense S)
    (k l i j : Fin n) :
    ∃ c : Matrix.unitaryGroup (Fin n) ℂ →₀ ℂ, (↑c.support ⊆ S) ∧ ∀ X : CMat n,
      ∑ U ∈ c.support, c U • ((U : (CMat n)) * X * star (U : (CMat n))) =
        tracelessPart n X k l • tracelessPart n (Matrix.single i j 1) := by
  set W := Submodule.span ℂ (conjMap '' S) with hW
  -- evaluation on the matrix units makes the operators a normed space
  let Φ : (CMat n →ₗ[ℂ] CMat n) →ₗ[ℂ] (Fin n × Fin n → Fin n → Fin n → ℂ) :=
    LinearMap.pi fun p => LinearMap.pi fun a => LinearMap.pi fun b =>
      Matrix.entryLinearMap ℂ ℂ a b ∘ₗ LinearMap.applyₗ (Matrix.single p.1 p.2 (1 : ℂ))
  have hΦ : Function.Injective Φ := fun f g hfg => by
    refine Matrix.ext_linearMap ℂ fun a b => LinearMap.ext_ring (Matrix.ext fun x y => ?_)
    simpa [Φ] using congrFun (congrFun (congrFun hfg (a, b)) x) y
  have hcont : Continuous fun U : Matrix.unitaryGroup (Fin n) ℂ => Φ (conjMap U) := by
    refine continuous_pi fun p => continuous_pi fun a => continuous_pi fun b => ?_
    simp only [Φ, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
      conjMap_apply, Matrix.entryLinearMap_apply]
    exact ((continuous_subtype_val.matrix_mul continuous_const).matrix_mul
      (continuous_star.comp continuous_subtype_val)).matrix_elem a b
  have hall : conjSpan n ≤ W := by
    refine Submodule.span_le.2 ?_
    rintro f ⟨U, rfl⟩
    have hcl := (W.map Φ).closed_of_finiteDimensional
    have hmem : Φ (conjMap U) ∈ (W.map Φ : Submodule ℂ _) := by
      refine hcl.closure_subset_iff.2 ?_ ((hcont.range_subset_closure_image_dense hS) ⟨U, rfl⟩)
      rintro _ ⟨V, hV, rfl⟩
      exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨V, hV, rfl⟩)
    obtain ⟨g, hg, hgeq⟩ := hmem
    rwa [← hΦ hgeq]
  obtain ⟨c, hc, hceq⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1
    (hall (smulRight_mem_span_conj hn k l i j))
  refine ⟨c, hc, fun X => ?_⟩
  have := congrArg (fun f : CMat n →ₗ[ℂ] CMat n => f X) hceq
  simpa [Finsupp.linearCombination_apply, Finsupp.sum, conjMap_apply] using this

end MasbaumReid
