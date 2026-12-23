/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.ConfigurationSection
import Canon.Lemmas.OblomkovRozansky.FramedSpaces
import Canon.Lemmas.OblomkovRozansky.Markov.RankMap
import Canon.Lemmas.OblomkovRozansky.RestrictedCochains
import Canon.OblomkovRozansky.Generators

/-!
# The locus of the last strands

Where `u = g₁⁻¹ g₂` and `g₂⁻¹ X g₂` have a first column that vanishes below the diagonal, a point
of `𝒳_2` of rank `n + 1` has a point of rank `n`, its blocks without the first row and column in
the frame of the second copy, and the potential is that of this point.  A factorization of rank
`n` is so pulled back to this locus.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.lastStrandsLocus n`: the locus.
* `OblomkovRozansky.Markov.blockMap n`: the map to rank `n`.

## Main results

* `OblomkovRozansky.Markov.potential_blockMap`: the potentials agree.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace
open LinearAlgebraicGroup (regularFunctions)

namespace OblomkovRozansky.Markov

variable {n : ℕ}

/-- The first column vanishes below the diagonal. -/
def FirstColumn (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) : Prop :=
  ∀ i : Fin n, M i.succ 0 = 0

theorem FirstColumn.mul {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hA : FirstColumn A)
    (hB : FirstColumn B) : FirstColumn (A * B) := fun i => by
  simp [mul_apply, Fin.sum_univ_succ, hA i, hB _]

theorem firstColumn_borel (b : borelSubgroup (n + 1)) :
    FirstColumn (b : GL (Fin (n + 1)) ℂ).val ∧ FirstColumn ((b : GL (Fin (n + 1)) ℂ)⁻¹).val :=
  ⟨fun i => b.2 (Fin.succ_pos i), fun i => by
    rw [← Subgroup.coe_inv]
    exact (b⁻¹).2 (Fin.succ_pos i)⟩

theorem firstColumn_conj {g : GL (Fin (n + 1)) ℂ} (hg : FirstColumn g.val)
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hM : FirstColumn M) :
    FirstColumn (g.val * M * (g⁻¹).val) :=
  (hg.mul hM).mul (inv_succ_zero hg)

/-- The matrix `g₂⁻¹ X g₂`. -/
def secondX {N : ℕ} (z : ConfigPoint N 2) : Matrix (Fin N) (Fin N) ℂ :=
  ((z.g 1)⁻¹).val * z.X * (z.g 1).val

theorem secondX_smul {N : ℕ} (s : EquivGroup (GL (Fin N) ℂ) N 2) (z : ConfigPoint N 2) :
    secondX (s • z) = ((s.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) •
      ((s.2.1 1 : GL (Fin N) ℂ).val * secondX z * ((s.2.1 1 : GL (Fin N) ℂ)⁻¹).val) := by
  simp [secondX, smul_X, smul_g, Matrix.mul_assoc, _root_.mul_inv_rev]

/-- The entries of `g₂⁻¹ X g₂` are regular functions. -/
theorem secondX_mem {N : ℕ} (i j : Fin N) :
    (fun z : ConfigPoint N 2 => secondX z i j) ∈ configRing N 2 :=
  matrixMul_mem (matrixMul_mem (gInv_mem_configRing 1) X_mem_configRing) (g_mem_configRing 1) i j

/-- The group element `g₂⁻¹ g₁`. -/
def backTransition {N : ℕ} (z : ConfigPoint N 2) : GL (Fin N) ℂ :=
  (z.g 1)⁻¹ * z.g 0

theorem backTransition_smul {N : ℕ} (s : EquivGroup (GL (Fin N) ℂ) N 2) (z : ConfigPoint N 2) :
    backTransition (s • z) = (s.2.1 1 : GL (Fin N) ℂ) * backTransition z *
      (s.2.1 0 : GL (Fin N) ℂ)⁻¹ := by
  simp [backTransition, smul_g, mul_assoc]

/-- The entries of `g₂⁻¹ g₁` are regular functions. -/
theorem backTransition_mem {N : ℕ} (i j : Fin N) :
    (fun z : ConfigPoint N 2 => (backTransition z).val i j) ∈ configRing N 2 := by
  simpa [backTransition] using matrixMul_mem (gInv_mem_configRing 1) (g_mem_configRing 0) i j

variable (n) in
/-- The points at which `g₂⁻¹ g₁` and `g₂⁻¹ X g₂` have a first column vanishing below the
diagonal. -/
def lastStrandsLocus : SubMulAction (EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2)
    (configurationSpace (n + 1) 2).Point where
  carrier := {z | FirstColumn (backTransition z).val ∧ FirstColumn (secondX z)}
  smul_mem' s z hz := by
    refine ⟨?_, ?_⟩
    · refine (congrArg (fun g : GL (Fin (n + 1)) ℂ => FirstColumn g.val)
        (backTransition_smul s z)).mpr ?_
      simp only [Units.val_mul]
      exact ((firstColumn_borel _).1.mul hz.1).mul (firstColumn_borel _).2
    · refine (congrArg FirstColumn (secondX_smul s z)).mpr fun i => ?_
      rw [Matrix.smul_apply, firstColumn_conj (firstColumn_borel _).1 hz.2 i, smul_zero]

theorem mem_lastStrandsLocus {z : (configurationSpace (n + 1) 2).Point} :
    z ∈ lastStrandsLocus n ↔ FirstColumn (backTransition z).val ∧ FirstColumn (secondX z) :=
  Iff.rfl

instance : Fact ((configurationSpace (n + 1) 2).IsClosedLocus (lastStrandsLocus n)) :=
  ⟨fun _ h => ⟨fun i => h _ (backTransition_mem i.succ 0) fun _ hy => hy.1 i,
    fun i => h _ (secondX_mem i.succ 0) fun _ hy => hy.2 i⟩⟩

variable (n) in
/-- The configurations of rank `n + 1` on the locus. -/
abbrev lastStrandsSpace :
    BorelSpace (GL (Fin (n + 1)) ℂ) (regularFunctions (Fin (n + 1)) ℂ) (n + 1) 2 :=
  (configurationSpace (n + 1) 2).restrictSpace (lastStrandsLocus n)

/-- The point of rank `n` of a point of the locus, in the frame of the second copy. -/
def blockPoint (z : (lastStrandsSpace n).Point) : ConfigPoint n 2 where
  X := (secondX z.1).submatrix Fin.succ Fin.succ
  g := ![blockUnit (backTransition z.1) z.2.1, 1]
  Y k := (ConfigPoint.Y z.1 k).submatrix Fin.succ Fin.succ
  Y_strict k _ _ h := ConfigPoint.Y_strict z.1 k _ _ (Fin.succ_le_succ_iff.2 h)

theorem restrict_mem {a : ConfigPoint (n + 1) 2 → ℂ} (ha : a ∈ configRing (n + 1) 2) :
    (fun z : (lastStrandsSpace n).Point => a z.1) ∈ (lastStrandsSpace n).ring :=
  ⟨a, ha, rfl⟩

theorem comp_blockPoint_mem {a : ConfigPoint n 2 → ℂ} (ha : a ∈ configRing n 2) :
    (fun z => a (blockPoint z)) ∈ (lastStrandsSpace n).ring := by
  have hw' : ∀ i j, (fun z => ((backTransition z)⁻¹).val i j) ∈ configRing (n + 1) 2 :=
    fun i j => by
      simpa [backTransition, _root_.mul_inv_rev] using
        matrixMul_mem (gInv_mem_configRing 0) (g_mem_configRing 1) i j
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ((⟨q, rfl⟩ | ⟨⟨k, i, j⟩, rfl⟩) | ⟨k, rfl⟩) | ⟨q, rfl⟩
    · exact restrict_mem (secondX_mem q.1.succ q.2.succ)
    · fin_cases k
      · exact restrict_mem (backTransition_mem i.succ j.succ)
      · exact Subalgebra.algebraMap_mem _ ((1 : Matrix (Fin n) (Fin n) ℂ) i j)
    · fin_cases k
      · have h := matrixDet_mem
          (fun i j : Fin n => restrict_mem (hw' i.succ j.succ))
        convert h using 1
        funext z
        show ((blockUnit (backTransition z.1) z.2.1).val.det)⁻¹ =
          ((blockUnit (backTransition z.1) z.2.1)⁻¹).val.det
        rw [Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
      · exact Subalgebra.algebraMap_mem (lastStrandsSpace n).ring
          ((1 : Matrix (Fin n) (Fin n) ℂ).det)⁻¹
    · exact restrict_mem (Y_mem_configRing q.1 q.2.1.succ q.2.2.succ)
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

variable (n) in
/-- The block of the second copy of the Borel subgroup. -/
def blockGroupPart : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2 →* GL (Fin n) ℂ where
  toFun h := (borelDropFirst (h.2.1 1) : GL (Fin n) ℂ)
  map_one' := by simp
  map_mul' g h := by simp

theorem comp_blockGroupPart_mem {a : GL (Fin n) ℂ → ℂ} (ha : a ∈ regularFunctions (Fin n) ℂ) :
    (fun h => a (blockGroupPart n h)) ∈
      equivGroupRing (regularFunctions (Fin (n + 1)) ℂ) (n + 1) 2 := by
  induction ha using Algebra.adjoin_induction with
  | mem u hu =>
    rcases hu with ⟨p, rfl⟩ | rfl
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨(1, p.1.succ, p.2.succ), rfl⟩)))
    · convert Subalgebra.prod_mem
        (equivGroupRing (regularFunctions (Fin (n + 1)) ℂ) (n + 1) 2) (t := Finset.univ)
        fun (i : Fin n) _ => (Algebra.subset_adjoin (Or.inl (Or.inr ⟨(1, i.succ), rfl⟩)) :
          (fun h : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2 =>
            ((h.2.1 1 : GL (Fin (n + 1)) ℂ).val i.succ i.succ)⁻¹) ∈ _) using 1
      funext h
      show ((borelDropFirst (h.2.1 1) : GL (Fin n) ℂ).val.det)⁻¹ = _
      simp [det_of_isUpperTriangular (borelDropFirst (h.2.1 1)).2, borelDropFirst_apply]
  | algebraMap c => exact Subalgebra.algebraMap_mem _ c
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

theorem submatrix_succ_conj {g : GL (Fin (n + 1)) ℂ} (hg : FirstColumn g.val)
    {M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hM : FirstColumn M) :
    (g.val * M * (g⁻¹).val).submatrix Fin.succ Fin.succ =
      (blockUnit g hg).val * M.submatrix Fin.succ Fin.succ * ((blockUnit g hg)⁻¹).val := by
  rw [submatrix_succ_mul (hg.mul hM), submatrix_succ_mul hg]
  rfl

theorem blockPoint_smul (h : EquivGroup (GL (Fin (n + 1)) ℂ) (n + 1) 2)
    (z : (lastStrandsSpace n).Point) :
    blockPoint (h • z) =
      ((blockGroupPart n h, fun k => borelDropFirst (h.2.1 k), h.2.2) :
        EquivGroup (GL (Fin n) ℂ) n 2) • blockPoint z := by
  have hb : ∀ k, FirstColumn (h.2.1 k : GL (Fin (n + 1)) ℂ).val := fun k =>
    (firstColumn_borel _).1
  refine ConfigPoint.ext ?_ (funext fun k => ?_) (funext fun k => ?_)
  · rw [smul_X]
    refine (congrArg (fun M => Matrix.submatrix M Fin.succ Fin.succ) (secondX_smul h z.1)).trans ?_
    rw [Matrix.submatrix_smul, Pi.smul_apply, Pi.smul_apply, submatrix_succ_conj (hb 1) z.2.2]
    rfl
  · rw [smul_g]
    refine Units.ext ?_
    fin_cases k
    · refine (congrArg (fun g : GL (Fin (n + 1)) ℂ => g.val.submatrix Fin.succ Fin.succ)
        (backTransition_smul h z.1)).trans ?_
      rw [Units.val_mul, Units.val_mul, submatrix_succ_mul ((hb 1).mul z.2.1),
        submatrix_succ_mul (hb 1)]
      rfl
    · simp [blockPoint, blockGroupPart]
  · rw [smul_Y]
    refine (congrArg (fun M => Matrix.submatrix M Fin.succ Fin.succ) (smul_Y h z.1 k)).trans ?_
    rw [Matrix.submatrix_smul, Pi.smul_apply, Pi.smul_apply,
      submatrix_succ_conj (hb k) fun i => ConfigPoint.Y_strict z.1 k i.succ 0 (Fin.zero_le _)]
    rfl

variable (n) in
/-- The map of the locus to rank `n`. -/
def blockMap : CopyMap (lastStrandsSpace n) (configurationSpace n 2).inflate where
  toFun := blockPoint
  copies := id
  groupPart := blockGroupPart n
  groupPart_regular _ := comp_blockGroupPart_mem
  regular _ := comp_blockPoint_mem
  map_smul := blockPoint_smul

/-- With a first column vanishing below the diagonal the trace of a product with such a matrix
that vanishes at the corner is that of the blocks. -/
theorem trace_mul_eq_trace_submatrix {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hA : FirstColumn A) (hB : FirstColumn B) (h0 : B 0 0 = 0) :
    (A * B).trace = (A.submatrix Fin.succ Fin.succ * B.submatrix Fin.succ Fin.succ).trace := by
  simp [Matrix.trace, Matrix.diag, mul_apply, Fin.sum_univ_succ, hA _, hB _, h0]

/-- **The potentials agree.** -/
theorem potential_blockMap (z : (lastStrandsSpace n).Point) :
    potential n ((blockMap n).toFun z) = potential (n + 1) z.1 := by
  obtain ⟨z, hw, hX⟩ := z
  set c := backTransition z with hc
  have hY : ∀ k, FirstColumn (ConfigPoint.Y z k) ∧ ConfigPoint.Y z k 0 0 = 0 := fun k =>
    ⟨fun i => ConfigPoint.Y_strict z k i.succ 0 (Fin.zero_le _),
      ConfigPoint.Y_strict z k 0 0 le_rfl⟩
  set Y0 := ConfigPoint.Y z 0
  set Y1 := ConfigPoint.Y z 1
  have h00 : (c.val * Y0 * (c⁻¹).val) 0 0 = 0 := by
    simp [-Matrix.coe_units_inv, mul_apply, Fin.sum_univ_succ, inv_succ_zero hw,
      show ∀ i, Y0 i 0 = 0 from Fin.cases (hY 0).2 (hY 0).1]
  have e : potential (n + 1) z = (secondX z * (c.val * Y0 * (c⁻¹).val - Y1)).trace := by
    rw [potential, ← Matrix.trace_units_conj' (ConfigPoint.g z 1)]
    congr 1
    simp [-Matrix.coe_units_inv, secondX, hc, backTransition, Y0, Y1,
      Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc,
      _root_.mul_inv_rev]
  rw [show potential (n + 1) (⟨z, hw, hX⟩ : (lastStrandsSpace n).Point).1 = _ from e,
    trace_mul_eq_trace_submatrix hX
      (fun i => by
        rw [Matrix.sub_apply, firstColumn_conj hw (hY 0).1 i,
          show Y1 i.succ 0 = 0 from (hY 1).1 i, sub_zero])
      (by simp [-Matrix.coe_units_inv, h00, show Y1 0 0 = 0 from (hY 1).2])]
  show potential n (blockPoint ⟨z, hw, hX⟩) = _
  rw [Matrix.submatrix_sub, Pi.sub_apply, Pi.sub_apply, submatrix_succ_conj hw (hY 0).1]
  simp [potential, blockPoint, c, Y1]

end OblomkovRozansky.Markov
