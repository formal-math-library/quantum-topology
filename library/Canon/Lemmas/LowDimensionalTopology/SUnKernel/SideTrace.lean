/-
Traces on one side of twisted pairs determine traces of all representations of that side.
-/
import Canon.Lemmas.LowDimensionalTopology.SUnKernel.TwistedRep
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Traces on one side

The representations of one side that occur in twisted pairs contain, up to scalars, a non-empty
open set of unitary tuples, so an identity of traces between them holds for all special linear
representations of that side up to roots of unity, and for those in `SL(2, ℂ)` exactly.

## Main results

* `LowDimensionalTopology.SUnKernel.pow_trace_eq`: the identity in `SL(n, ℂ)`.
* `LowDimensionalTopology.SUnKernel.sTr_eq_of_pair_trace`: the identity in `SL(2, ℂ)`.
* `LowDimensionalTopology.SUnKernel.not_pair_trace_inv`: no generator is inverted for `n ≥ 3`.
-/

open Matrix Port.SurfaceWord
open scoped MatrixGroups

noncomputable section

namespace LowDimensionalTopology.SUnKernel

variable {q pA pB : ℕ} {ζ : ℂ}

/-- The traces at `y` and `x` of the first side of every twisted pair are proportional. -/
def PairTraceProp (q pB : ℕ) (ζ : ℂ) (x y : FreeGroup (Fin (pA + 1) × Fin 2)) : Prop :=
  ∃ c : ℂ, ∀ (σA : FreeGroup (Fin (pA + 1) × Fin 2) →* specialUnitaryGroup (Fin (q + 1 + 1)) ℂ)
    (σB : FreeGroup (Fin (pB + 1) × Fin 2) →* specialUnitaryGroup (Fin (q + 1 + 1)) ℂ),
    IsTwistedPair ζ σA σB →
      Matrix.trace (σA y : Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ) =
        c * Matrix.trace (σA x : Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ)

/-- Some first side of a twisted pair has non-zero trace at a given generator. -/
theorem exists_pair_trace_ne_zero (hζ : ζ ^ (q + 1 + 1) = 1) (r : Fin (pA + 1) × Fin 2) :
    ∃ (σA : FreeGroup (Fin (pA + 1) × Fin 2) →* specialUnitaryGroup (Fin (q + 1 + 1)) ℂ)
      (σB : FreeGroup (Fin (pB + 1) × Fin 2) →* specialUnitaryGroup (Fin (q + 1 + 1)) ℂ),
      IsTwistedPair ζ σA σB ∧
        Matrix.trace (σA (.of r) : Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ) ≠ 0 := by
  obtain ⟨V, hV, ⟨z₀, hz₀, hz₀u⟩, hext⟩ := exists_isOpen_extends pA pB hζ
  set f := Matrix.trace (genTuple (Fin (pA + 1) × Fin 2) (Fin (q + 1 + 1)) ℂ r)
  have hf : f ≠ 0 := fun h => by
    have h1 := congrArg (MvPolynomial.eval₂Hom (RingHom.id ℂ)
      (entries fun _ => (1 : Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ))) h
    rw [map_zero, AddMonoidHom.map_trace, map_genTuple, trace_one, Fintype.card_fin,
      Nat.cast_eq_zero] at h1
    omega
  obtain ⟨z, hz, hzu, hzf⟩ := exists_unitary_eval_ne_zero hf hV hz₀ hz₀u
  obtain ⟨σA, c, hc, hσ⟩ := exists_special_smul hzu
  obtain ⟨σB, hpair⟩ := hext σA z c hz hzu hc hσ
  refine ⟨σA, σB, hpair, ?_⟩
  rw [hσ, trace_smul, smul_eq_mul]
  refine mul_ne_zero (fun h => by simpa [h] using hc r) ?_
  rw [show MvPolynomial.eval (entries z) f = Matrix.trace (z r) from
    (AddMonoidHom.map_trace (MvPolynomial.eval₂Hom (RingHom.id ℂ) (entries z)) _).trans
      (congrArg Matrix.trace (map_genTuple _ z r))] at hzf
  exact hzf

/-- **The identity in `SL(n, ℂ)`.** Proportional traces on the first side of twisted pairs give
equal `n`-th powers of traces for every special linear representation of that side. -/
theorem pow_trace_eq (hζ : ζ ^ (q + 1 + 1) = 1) {x y : FreeGroup (Fin (pA + 1) × Fin 2)}
    (h : PairTraceProp q pB ζ x y)
    (τ : FreeGroup (Fin (pA + 1) × Fin 2) →* Matrix.SpecialLinearGroup (Fin (q + 1 + 1)) ℂ) :
    Matrix.trace (τ y : Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ) ^ (q + 1 + 1) =
      Matrix.trace (τ x : Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ) ^ (q + 1 + 1) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨V, hV, ⟨z₀, hz₀, hz₀u⟩, hext⟩ := exists_isOpen_extends pA pB hζ
  set W := fun w => adjWord (genTuple (Fin (pA + 1) × Fin 2) (Fin (q + 1 + 1)) ℂ) w
  set f := Matrix.trace (W y) ^ (q + 1 + 1) * (W x).det -
    MvPolynomial.C (c ^ (q + 1 + 1)) * (Matrix.trace (W x) ^ (q + 1 + 1) * (W y).det)
  have hev : ∀ z : Fin (pA + 1) × Fin 2 → Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ,
      MvPolynomial.eval (entries z) f =
        Matrix.trace (adjWord z y) ^ (q + 1 + 1) * (adjWord z x).det -
        c ^ (q + 1 + 1) * (Matrix.trace (adjWord z x) ^ (q + 1 + 1) * (adjWord z y).det) :=
      fun z => by
    have hW : ∀ w, (W w).map (MvPolynomial.eval (entries z)) = adjWord z w := fun w => by
      rw [map_adjWord]
      exact congrArg (fun Z => adjWord Z w) (funext fun r => map_genTuple _ z r)
    have ht : ∀ w, MvPolynomial.eval (entries z) (Matrix.trace (W w)) =
        Matrix.trace (adjWord z w) := fun w =>
      (AddMonoidHom.map_trace (MvPolynomial.eval (entries z)) _).trans
        (congrArg Matrix.trace (hW w))
    have hd : ∀ w, MvPolynomial.eval (entries z) (W w).det = (adjWord z w).det := fun w => by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hW]
    simp [f, ht, hd]
  have hf : f = 0 := by
    by_contra hf
    obtain ⟨z, hz, hzu, hzf⟩ := exists_unitary_eval_ne_zero hf hV hz₀ hz₀u
    obtain ⟨σA, d, hd, hσ⟩ := exists_special_smul hzu
    obtain ⟨σB, hpair⟩ := hext σA z d hz hzu hd hσ
    obtain ⟨a, -, ea⟩ := exists_coe_eq_smul hd hσ x
    obtain ⟨b, -, eb⟩ := exists_coe_eq_smul hd hσ y
    refine hzf ?_
    rw [hev, ea, eb, trace_smul, trace_smul, det_smul, det_smul,
      (mem_specialUnitaryGroup_iff.1 (σA x).2).2, (mem_specialUnitaryGroup_iff.1 (σA y).2).2,
      hc σA σB hpair, Fintype.card_fin, smul_eq_mul, smul_eq_mul]
    ring
  have hone : ∀ w, adjWord (fun _ : Fin (pA + 1) × Fin 2 =>
      (1 : Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ)) w = 1 := fun w => by
    refine List.prod_eq_one fun Z hZ => ?_
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hZ
    cases r.2 <;> simp
  have hcn : c ^ (q + 1 + 1) = 1 := by
    have h1 := hev fun _ => 1
    rw [hf, map_zero, hone, hone, trace_one, det_one, Fintype.card_fin, mul_one] at h1
    have hn0 : (((q + 1 + 1 : ℕ) : ℂ) ^ (q + 1 + 1)) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _))
    exact mul_right_cancel₀ hn0 (by linear_combination h1)
  set u : Fin (pA + 1) × Fin 2 → GL (Fin (q + 1 + 1)) ℂ :=
    fun r => Matrix.SpecialLinearGroup.toGL (τ (.of r))
  obtain ⟨a, ha, ea⟩ := exists_adjWord_eq_smul_units u x
  obtain ⟨b, hb, eb⟩ := exists_adjWord_eq_smul_units u y
  have hu : ∀ w, (FreeGroup.lift u w : GL (Fin (q + 1 + 1)) ℂ).1 =
      (τ w : Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ) := fun w =>
    congrArg Units.val (DFunLike.congr_fun (f := FreeGroup.lift u)
      (g := Matrix.SpecialLinearGroup.toGL.comp τ) (FreeGroup.ext_hom _ _ fun r => by simp [u]) w)
  have h2 := hev fun r => (u r : Matrix (Fin (q + 1 + 1)) (Fin (q + 1 + 1)) ℂ)
  rw [hf, map_zero, ea, eb, hu, hu, trace_smul, trace_smul, det_smul, det_smul,
    (τ x).2, (τ y).2, Fintype.card_fin, hcn, smul_eq_mul, smul_eq_mul] at h2
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero (q + 1 + 1) ha) (pow_ne_zero (q + 1 + 1) hb)) ?_
  linear_combination -h2

/-- The block embedding of `SL(2)`. -/
def blockSL (q : ℕ) : SL(2, ℂ) →* Matrix.SpecialLinearGroup (Fin (q + 1 + 1)) ℂ where
  toFun A := ⟨blockHom q A.1, by rw [det_blockHom]; exact A.2⟩
  map_one' := Subtype.ext (map_one (blockHom q))
  map_mul' A B := Subtype.ext (map_mul (blockHom q) A.1 B.1)

/-- The trace of a block. -/
theorem trace_blockHom {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    Matrix.trace (blockHom q A) = Matrix.trace A + q := by
  simp only [blockHom, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.trace, diag_apply, submatrix_apply]
  rw [(blockIndex q).symm.sum_comp (fun i => fromBlocks A 0 0 1 i i)]
  simp [Fintype.sum_sum_type, Fin.sum_univ_two]

/-- A triangular element of `SL(2)`. -/
def upperSL {R : Type*} [CommRing R] (u : R) : SL(2, R) :=
  ⟨!![1, u; 0, 1], by simp [det_fin_two]⟩

/-- A triangular element of `SL(2)`. -/
def lowerSL {R : Type*} [CommRing R] (u : R) : SL(2, R) :=
  ⟨!![1, 0; u, 1], by simp [det_fin_two]⟩

/-- Maps of rings keep triangular elements triangular. -/
theorem map_lowerSL {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (u : R) :
    Matrix.SpecialLinearGroup.map f (lowerSL u) = lowerSL (f u) := by
  ext i j
  change f ((lowerSL u).1 i j) = (lowerSL (f u)).1 i j
  fin_cases i <;> fin_cases j <;> simp [lowerSL]

/-- Maps of rings keep triangular elements triangular. -/
theorem map_upperSL {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (u : R) :
    Matrix.SpecialLinearGroup.map f (upperSL u) = upperSL (f u) := by
  ext i j
  change f ((upperSL u).1 i j) = (upperSL (f u)).1 i j
  fin_cases i <;> fin_cases j <;> simp [upperSL]

/-- Every element of `SL(2, ℂ)` is a product of four triangular ones. -/
theorem exists_eq_triangular (M : SL(2, ℂ)) :
    ∃ u : Fin 4 → ℂ, M = lowerSL (u 0) * upperSL (u 1) * lowerSL (u 2) * upperSL (u 3) := by
  have hdet : M.1 0 0 * M.1 1 1 - M.1 0 1 * M.1 1 0 = 1 := by
    rw [← det_fin_two]; exact M.2
  by_cases hc : M.1 1 0 = 0
  · have ha : M.1 0 0 ≠ 0 := fun h => by simp [h, hc] at hdet
    rw [hc, mul_zero, sub_zero] at hdet
    refine ⟨![-1, (M.1 0 0 - 1) / M.1 0 0, M.1 0 0,
      (M.1 0 1 + M.1 1 1 - 1) / M.1 0 0], Subtype.ext ?_⟩
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lowerSL, upperSL, hc, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
      first | linear_combination hdet | linear_combination -hdet | ring
  · refine ⟨![0, (M.1 0 0 - 1) / M.1 1 0, M.1 1 0, (M.1 1 1 - 1) / M.1 1 0], Subtype.ext ?_⟩
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lowerSL, upperSL, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
      first | linear_combination hdet | linear_combination -hdet | ring

/-- **The identity in `SL(2, ℂ)`.** -/
theorem sTr_eq_of_pair_trace (hζ : ζ ^ (q + 1 + 1) = 1) {x y : FreeGroup (Fin (pA + 1) × Fin 2)}
    (h : PairTraceProp q pB ζ x y) (σ : FreeGroup (Fin (pA + 1) × Fin 2) →* SL(2, ℂ)) :
    Matrix.trace (σ y : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.trace (σ x : Matrix (Fin 2) (Fin 2) ℂ) := by
  set n := q + 1 + 1
  choose u hu using fun r => exists_eq_triangular (σ (.of r))
  let σX : FreeGroup (Fin (pA + 1) × Fin 2) →* SL(2, Polynomial ℂ) := FreeGroup.lift fun r =>
    lowerSL (Polynomial.C (u r 0) * Polynomial.X) * upperSL (Polynomial.C (u r 1) * Polynomial.X) *
      lowerSL (Polynomial.C (u r 2) * Polynomial.X) * upperSL (Polynomial.C (u r 3) * Polynomial.X)
  let f : FreeGroup (Fin (pA + 1) × Fin 2) → Polynomial ℂ :=
    fun w => Matrix.trace (σX w : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) + (q : Polynomial ℂ)
  let σs : ℂ → FreeGroup (Fin (pA + 1) × Fin 2) →* SL(2, ℂ) := fun s =>
    (Matrix.SpecialLinearGroup.map (Polynomial.evalRingHom s)).comp σX
  have hev : ∀ (s : ℂ) w, (f w).eval s =
      Matrix.trace ((blockSL q).comp (σs s) w : Matrix (Fin n) (Fin n) ℂ) := fun s w => by
    show _ = Matrix.trace (blockHom q (σs s w : Matrix (Fin 2) (Fin 2) ℂ))
    rw [trace_blockHom, Polynomial.eval_add, Polynomial.eval_natCast]
    congr 1
    exact AddMonoidHom.map_trace (Polynomial.evalRingHom s) _
  have hpow : f y ^ n = f x ^ n := by
    refine Polynomial.funext fun s => ?_
    rw [Polynomial.eval_pow, Polynomial.eval_pow, hev, hev]
    exact pow_trace_eq hζ h _
  have hσ0 : σs 0 = 1 := FreeGroup.ext_hom _ _ fun r => Subtype.ext <| by
    simp only [σs, σX, MonoidHom.comp_apply, FreeGroup.lift_apply_of, map_mul, map_lowerSL,
      map_upperSL, Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lowerSL, upperSL, Matrix.mul_apply, Fin.sum_univ_two]
  have hσ1 : σs 1 = σ := FreeGroup.ext_hom _ _ fun r => Subtype.ext <| by
    conv_rhs => rw [hu r]
    simp only [σs, σX, MonoidHom.comp_apply, FreeGroup.lift_apply_of, map_mul, map_lowerSL,
      map_upperSL, Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [lowerSL, upperSL, Matrix.mul_apply, Fin.sum_univ_two]
  have h0 : ∀ w, (f w).eval 0 = n := fun w => by
    rw [hev, hσ0]
    simp [n]
  have hprim := (Complex.isPrimitiveRoot_exp n (by omega)).map_of_injective
    (f := (Polynomial.C : ℂ →+* Polynomial ℂ)) Polynomial.C_injective
  have hprod := hprim.pow_sub_pow_eq_prod_sub_mul (f y) (f x) (by omega : 0 < n)
  rw [sub_eq_zero.2 hpow, eq_comm, Finset.prod_eq_zero_iff] at hprod
  obtain ⟨μ, hμ, hμ'⟩ := hprod
  rw [sub_eq_zero] at hμ'
  have h1 := congrArg (Polynomial.eval 0) hμ'
  rw [Polynomial.eval_mul, h0, h0] at h1
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hμ0 : μ.eval 0 = 1 := mul_right_cancel₀ hn0 (by rw [one_mul]; exact h1.symm)
  have hμC : μ = 1 := by
    rw [Polynomial.mem_nthRootsFinset (by omega)] at hμ
    have hd : μ.natDegree = 0 := by
      have := congrArg Polynomial.natDegree hμ
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_one] at this
      exact (mul_eq_zero.1 this).resolve_left (by omega)
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd] at hμ0 ⊢
    rw [Polynomial.eval_C] at hμ0
    rw [hμ0, map_one]
  have h2 := congrArg (Polynomial.eval 1) hμ'
  rw [hμC, one_mul, hev, hev, hσ1] at h2
  simp only [MonoidHom.comp_apply] at h2
  change Matrix.trace (blockHom q _) = Matrix.trace (blockHom q _) at h2
  rw [trace_blockHom, trace_blockHom] at h2
  exact add_right_cancel h2

/-- For `n ≥ 3` the traces of a generator and of a conjugate of its inverse are not
proportional. -/
theorem not_pair_trace_inv (hζ : ζ ^ (q + 1 + 1) = 1) (hq : 1 ≤ q)
    (r : Fin (pA + 1) × Fin 2) (v : FreeGroup (Fin (pA + 1) × Fin 2)) :
    ¬ PairTraceProp q pB ζ (.of r) (v * (FreeGroup.of r)⁻¹ * v⁻¹) := by
  intro h
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hq
  set d : Fin (q + 1 + 1 + 1) → ℝ := Fin.cons 2 (Fin.cons 2 (Fin.cons (1 / 4) fun _ => 1))
  have hd : ∀ i, d i ≠ 0 := by
    simp only [Fin.forall_fin_succ (n := q + 1 + 1), Fin.forall_fin_succ (n := q + 1),
      Fin.forall_fin_succ (n := q), d, Fin.cons_zero, Fin.cons_succ]
    norm_num
  have hdet : (diagonal fun i => (d i : ℂ)).det = 1 := by
    rw [det_diagonal]
    simp [d, Fin.prod_univ_succ]
    norm_num
  let D : Matrix.SpecialLinearGroup (Fin (q + 1 + 1 + 1)) ℂ := ⟨_, hdet⟩
  let τ : FreeGroup (Fin (pA + 1) × Fin 2) →*
      Matrix.SpecialLinearGroup (Fin (q + 1 + 1 + 1)) ℂ :=
    FreeGroup.lift fun s => if s = r then D else 1
  have h1 := pow_trace_eq hζ h τ
  have hτ : τ (.of r) = D := by simp [τ]
  have htr : Matrix.trace (τ (v * (FreeGroup.of r)⁻¹ * v⁻¹) :
      Matrix (Fin (q + 1 + 1 + 1)) (Fin (q + 1 + 1 + 1)) ℂ) =
      Matrix.trace ((D⁻¹ : Matrix.SpecialLinearGroup (Fin (q + 1 + 1 + 1)) ℂ) :
        Matrix (Fin (q + 1 + 1 + 1)) (Fin (q + 1 + 1 + 1)) ℂ) := by
    rw [map_mul, map_mul, map_inv, map_inv, hτ, Matrix.SpecialLinearGroup.coe_mul,
      trace_mul_comm, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel_left]
  have hDinv : ((D⁻¹ : Matrix.SpecialLinearGroup (Fin (q + 1 + 1 + 1)) ℂ) :
      Matrix (Fin (q + 1 + 1 + 1)) (Fin (q + 1 + 1 + 1)) ℂ) =
      diagonal fun i => (((d i)⁻¹ : ℝ) : ℂ) := by
    rw [Matrix.SpecialLinearGroup.coe_inv]
    refine (Matrix.inv_eq_right_inv (A := (D : Matrix _ _ ℂ)) ?_).symm.trans ?_ |>.symm
    · show diagonal _ * diagonal _ = 1
      rw [diagonal_mul_diagonal, ← diagonal_one]
      congr 1
      funext i
      push_cast
      exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (hd i))
    · rw [Matrix.inv_def, show (D : Matrix (Fin (q + 1 + 1 + 1)) _ ℂ).det = 1 from D.2]
      simp
  rw [htr, hτ, hDinv, trace_diagonal,
      show (D : Matrix (Fin (q + 1 + 1 + 1)) _ ℂ) = diagonal fun i => (d i : ℂ)
      from rfl,
    trace_diagonal, ← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_pow,
    ← Complex.ofReal_pow, Complex.ofReal_inj] at h1
  simp only [d, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, inv_one] at h1
  have := (pow_left_inj₀ (by positivity) (by positivity) (by omega)).1 h1
  norm_num at this
  linarith

end LowDimensionalTopology.SUnKernel
