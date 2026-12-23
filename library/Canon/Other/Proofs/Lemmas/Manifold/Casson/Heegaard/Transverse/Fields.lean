import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Transverse.Relator
import Canon.Other.Proofs.Lemmas.Manifold.Casson.TwistIsotopy
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Equivariant vector fields in the kernel of the differential of the relator

The imaginary parts of the members of a tuple and of their products, each put in one member, are
equivariant fields; at an irreducible tuple they span all tangent vectors. Their projections to the
kernel of the differential of the relator, cleared of denominators, are polynomial in the entries
of the matrices and span that kernel.

## Main definitions

* `Canon.CassonHeegaard.Transverse.kernelField`
* `Canon.CassonHeegaard.Transverse.irreducibility`

## Main results

* `Canon.CassonHeegaard.Transverse.exists_kernelField_eq`
* `Canon.CassonHeegaard.Transverse.kernelField_conjugate`
-/

noncomputable section

open Matrix Complex
open scoped ContDiff

namespace Canon.CassonHeegaard.Transverse

open CharacterVariety (ofCoords toCoords toCoords_ofCoords suTwo_eq_re_add suTwo_apply
  self_mul_star_suTwo star_mul_self_suTwo)
open TwistIsotopy (contDiff_mul_apply contDiff_star_apply)

variable {g : ℕ}

/-- The entries of tuples of matrices on the generators of the surface. -/
abbrev Entries (g : ℕ) : Type := Fin g × Fin 2 → Fin 2 → Fin 2 → ℂ

/-- The coordinates of a smooth family of matrices are smooth. -/
theorem contDiff_toCoords {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {M : V → Matrix (Fin 2) (Fin 2) ℂ} (hM : ∀ r c, ContDiff ℝ ∞ fun z => M z r c) (l : Fin 3) :
    ContDiff ℝ ∞ fun z => toCoords (M z) l := by
  fin_cases l <;> simp only [toCoords, LinearMap.coe_mk, AddHom.coe_mk]
  · exact imCLM.contDiff.comp (hM 0 0)
  · exact reCLM.contDiff.comp (hM 0 1)
  · exact imCLM.contDiff.comp (hM 0 1)

/-- A word extends to a smooth map of entries. -/
theorem exists_wordExtension {ι : Type*} [Fintype ι] (w : FreeGroup ι) :
    ∃ W : (ι → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ, ContDiff ℝ ∞ W ∧
      ∀ x : SUTwoTuple ι, of (W (entries x)) = (FreeGroup.lift x w : Matrix (Fin 2) (Fin 2) ℂ) := by
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨fun _ r c => (1 : Matrix (Fin 2) (Fin 2) ℂ) r c, contDiff_const,
      fun x => by simp; rfl⟩
  | of i => exact ⟨fun e => e i, contDiff_apply _ _ i, fun x => by simp; rfl⟩
  | inv_of i _ =>
    refine ⟨fun e r c => star (of (e i)) r c, contDiff_pi.2 fun r => contDiff_pi.2 fun c =>
      contDiff_star_apply (fun r c => ?_) r c, fun x => by rw [map_inv]; simp; rfl⟩
    exact contDiff_pi.1 (contDiff_pi.1 (contDiff_apply ℝ (Fin 2 → Fin 2 → ℂ) i) r) c
  | mul a b ha hb =>
    obtain ⟨A, hA, hAx⟩ := ha
    obtain ⟨B, hB, hBx⟩ := hb
    refine ⟨fun e r c => (of (A e) * of (B e)) r c, contDiff_pi.2 fun r => contDiff_pi.2 fun c =>
      contDiff_mul_apply (fun r c => contDiff_pi.1 (contDiff_pi.1 hA r) c)
        (fun r c => contDiff_pi.1 (contDiff_pi.1 hB r) c) r c, fun x => ?_⟩
    rw [map_mul, coe_mul, ← hAx, ← hBx]
    rfl

/-- The relator as a smooth map of entries. -/
def relatorExtension (g : ℕ) : Entries g → Fin 2 → Fin 2 → ℂ :=
  (exists_wordExtension (SurfaceWord.orientableWord g)).choose

theorem contDiff_relatorExtension : ContDiff ℝ ∞ (relatorExtension g) :=
  (exists_wordExtension (SurfaceWord.orientableWord g)).choose_spec.1

theorem relatorExtension_entries (x : SUTwoTuple (Fin g × Fin 2)) :
    of (relatorExtension g (entries x)) = (relatorValue x : Matrix (Fin 2) (Fin 2) ℂ) :=
  (exists_wordExtension (SurfaceWord.orientableWord g)).choose_spec.2 x

/-- The entries of a member moved along a unit, in that member alone. -/
def unitTangent (e : Entries g) (c : (Fin g × Fin 2) × Fin 3) : Entries g :=
  Pi.single c.1 fun r s => (of (e c.1) * suTwoUnit c.2) r s

/-- The differential of the relator, extended to entries. -/
def relatorMatrix (e : Entries g) : Matrix (Fin 3) ((Fin g × Fin 2) × Fin 3) ℝ :=
  Matrix.of fun k c => toCoords (star (of (relatorExtension g e)) *
    of (fderiv ℝ (relatorExtension g) e (unitTangent e c))) k

theorem contDiff_relatorMatrix (k : Fin 3) (c : (Fin g × Fin 2) × Fin 3) :
    ContDiff ℝ ∞ fun e : Entries g => relatorMatrix e k c := by
  simp only [relatorMatrix, Matrix.of_apply]
  refine contDiff_toCoords (fun r s => contDiff_mul_apply (contDiff_star_apply fun r s =>
    contDiff_pi.1 (contDiff_pi.1 contDiff_relatorExtension r) s) (fun r s => ?_) r s) k
  refine contDiff_pi.1 (contDiff_pi.1 ((contDiff_relatorExtension.fderiv_right le_rfl).clm_apply
    (contDiff_pi.2 fun j => contDiff_pi.2 fun r => contDiff_pi.2 fun s => ?_)) r) s
  by_cases h : j = c.1
  · subst h
    simp only [unitTangent, Pi.single_eq_same]
    exact contDiff_mul_apply (A := fun e : Entries g => of (e c.1))
      (B := fun _ => suTwoUnit c.2) (fun r s => contDiff_pi.1
        (contDiff_pi.1 (contDiff_apply ℝ (Fin 2 → Fin 2 → ℂ) c.1) r) s)
      (fun _ _ => contDiff_const) r s
  · simp only [unitTangent, Pi.single_eq_of_ne h]
    exact contDiff_const

theorem relatorMatrix_entries (x : SUTwoTuple (Fin g × Fin 2)) :
    relatorMatrix (entries x) = relatorDifferential x := by
  ext k ⟨j, l⟩
  have hx : HasDerivAt (fun t => entries (Function.update x j (x j * oneParameter l t)))
      (unitTangent (entries x) (j, l)) 0 := by
    refine hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 fun r => hasDerivAt_pi.2 fun s => ?_
    by_cases h : i = j
    · subst h
      simp only [unitTangent, Pi.single_eq_same, entries, Function.update_self]
      have := ((hasTangent_const (x i)).mul (hasTangent_oneParameter l)) r s
      simp [oneParameter_zero] at this ⊢
      exact this
    · simp only [unitTangent, Pi.single_eq_of_ne h, entries, Function.update_of_ne h]
      exact hasDerivAt_const _ _
  have h0 : entries (Function.update x j (x j * oneParameter l 0)) = entries x := by
    simp [oneParameter_zero]
  have hd := ((contDiff_relatorExtension.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt_of_eq
    0 hx h0.symm
  have hT : HasTangent (fun t => relatorValue (Function.update x j (x j * oneParameter l t)))
      (of (fderiv ℝ (relatorExtension g) (entries x) (unitTangent (entries x) (j, l)))) :=
    fun r s => by
      simpa [Function.comp_def, ← relatorExtension_entries] using
        hasDerivAt_pi.1 (hasDerivAt_pi.1 hd r) s
  simp only [relatorDifferential, differentialMatrix, relatorMatrix, Matrix.of_apply]
  rw [velocity_eq (c := fun t => fun _ : Unit => relatorValue (Function.update x j
    (x j * oneParameter l t))) (fun _ => hT), h0.symm, relatorExtension_entries]

/-! ### Projection to the kernel -/

/-- The projection to the kernel of a matrix times the determinant of its Gram matrix. -/
def clearedProjection {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] (R : Matrix m n ℝ)
    (c : n → ℝ) : n → ℝ :=
  (R * Rᵀ).det • c - Rᵀ *ᵥ ((R * Rᵀ).adjugate *ᵥ (R *ᵥ c))

theorem mulVec_clearedProjection {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (R : Matrix m n ℝ) (c : n → ℝ) : R *ᵥ clearedProjection R c = 0 := by
  rw [clearedProjection, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec (M := R),
    Matrix.mulVec_mulVec (M := R * Rᵀ), Matrix.mul_adjugate, Matrix.smul_mulVec,
    Matrix.one_mulVec, sub_self]

theorem clearedProjection_of_mulVec_eq_zero {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    {R : Matrix m n ℝ} {c : n → ℝ} (h : R *ᵥ c = 0) :
    clearedProjection R c = (R * Rᵀ).det • c := by
  simp [clearedProjection, h]

theorem clearedProjection_smul {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (R : Matrix m n ℝ) (a : ℝ) (c : n → ℝ) :
    clearedProjection R (a • c) = a • clearedProjection R c := by
  simp only [clearedProjection, Matrix.mulVec_smul, smul_sub, smul_comm a]

/-- Orthogonal changes of both sides carry the cleared projection along. -/
theorem clearedProjection_orthogonal {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    [DecidableEq n] (A : Matrix m m ℝ) (hA : A * Aᵀ = 1) (B : Matrix n n ℝ) (hB : B * Bᵀ = 1)
    (R : Matrix m n ℝ) (c : n → ℝ) :
    clearedProjection (A * R * Bᵀ) (B *ᵥ c) = B *ᵥ clearedProjection R c := by
  have hB' : Bᵀ * B = 1 := mul_eq_one_comm.1 hB
  have hA' : Aᵀ * A = 1 := mul_eq_one_comm.1 hA
  have hd : A.det * A.det = 1 := by
    simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det hA
  have hadj : A.adjugate = A.det • Aᵀ := by
    rw [← Matrix.one_mul A.adjugate, ← hA', Matrix.mul_assoc, Matrix.mul_adjugate,
      Matrix.mul_smul, Matrix.mul_one]
  have hG : A * R * Bᵀ * (A * R * Bᵀ)ᵀ = A * (R * Rᵀ) * Aᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Bᵀ B, hB', Matrix.one_mul]
  have hadjG : (A * (R * Rᵀ) * Aᵀ).adjugate = A * (R * Rᵀ).adjugate * Aᵀ := by
    rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, ← Matrix.adjugate_transpose, hadj]
    simp only [Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, hd, one_smul, Matrix.mul_assoc]
  have hdet : (A * (R * Rᵀ) * Aᵀ).det = (R * Rᵀ).det := by
    rw [Matrix.det_mul, Matrix.det_mul A, Matrix.det_transpose, mul_right_comm, hd, one_mul]
  rw [clearedProjection, clearedProjection, hG, hdet, hadjG, Matrix.mulVec_sub, Matrix.mulVec_smul]
  congr 1
  rw [Matrix.mulVec_mulVec c (A * R * Bᵀ) B, Matrix.mul_assoc (A * R) Bᵀ B, hB', Matrix.mul_one]
  simp only [Matrix.mulVec_mulVec, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc Aᵀ A, hA', Matrix.one_mul]

/-! ### The fields -/

/-- The indices of the fields: a member to move and one or two members whose product moves it. -/
abbrev FieldIndex (g : ℕ) : Type := (Fin g × Fin 2) × (Fin g × Fin 2) × Option (Fin g × Fin 2)

/-- The product of matrices that moves the member. -/
def fieldMatrix (q : FieldIndex g) (e : Entries g) : Matrix (Fin 2) (Fin 2) ℂ :=
  q.2.2.elim (of (e q.2.1)) fun b => of (e q.2.1) * of (e b)

/-- An equivariant field: imaginary coordinates of a product of members, in one member. -/
def memberField (q : FieldIndex g) (e : Entries g) : (Fin g × Fin 2) × Fin 3 → ℝ :=
  fun c => if c.1 = q.1 then toCoords (fieldMatrix q e) c.2 else 0

/-- A combination of the fields, projected to the kernel of the differential of the relator. -/
def kernelField (p : FieldIndex g → ℝ) (e : Entries g) : (Fin g × Fin 2) × Fin 3 → ℝ :=
  clearedProjection (relatorMatrix e) (∑ q, p q • memberField q e)

theorem kernelField_smul (a : ℝ) (p : FieldIndex g → ℝ) (e : Entries g) :
    kernelField (a • p) e = a • kernelField p e := by
  simp only [kernelField, ← clearedProjection_smul, Pi.smul_apply, smul_eq_mul, Finset.smul_sum,
    smul_smul]

theorem relatorMatrix_mulVec_kernelField (p : FieldIndex g → ℝ) (e : Entries g) :
    relatorMatrix e *ᵥ kernelField p e = 0 :=
  mulVec_clearedProjection _ _

theorem contDiff_kernelField (c : (Fin g × Fin 2) × Fin 3) :
    ContDiff ℝ ∞ fun z : (FieldIndex g → ℝ) × Entries g => kernelField z.1 z.2 c := by
  have hR : ∀ k d, ContDiff ℝ ∞ fun z : (FieldIndex g → ℝ) × Entries g => relatorMatrix z.2 k d :=
    fun k d => (contDiff_relatorMatrix k d).comp contDiff_snd
  have hmem : ∀ (j : Fin g × Fin 2) r s,
      ContDiff ℝ ∞ fun z : (FieldIndex g → ℝ) × Entries g => of (z.2 j) r s := fun j r s =>
    contDiff_pi.1 (contDiff_pi.1 ((contDiff_apply ℝ (Fin 2 → Fin 2 → ℂ) j).comp contDiff_snd) r) s
  have hf : ∀ d, ContDiff ℝ ∞ fun z : (FieldIndex g → ℝ) × Entries g =>
      (∑ q, z.1 q • memberField q z.2) d := fun d => by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, memberField]
    refine ContDiff.sum fun q _ => ((contDiff_apply ℝ ℝ q).comp contDiff_fst).mul ?_
    split_ifs
    · refine contDiff_toCoords (fun r s => ?_) _
      rcases q with ⟨j, a, _ | b⟩
      · exact hmem a r s
      · exact contDiff_mul_apply (hmem a) (hmem b) r s
    · exact contDiff_const
  have hG : ∀ k m, ContDiff ℝ ∞ fun z : (FieldIndex g → ℝ) × Entries g =>
      (relatorMatrix z.2 * (relatorMatrix z.2)ᵀ) k m := fun k m => by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiff.sum fun d _ => (hR k d).mul (hR m d)
  have hdet : ∀ {F : (FieldIndex g → ℝ) × Entries g → Matrix (Fin 3) (Fin 3) ℝ},
      (∀ k m, ContDiff ℝ ∞ fun z => F z k m) → ContDiff ℝ ∞ fun z => (F z).det := fun {F} hF => by
    simp only [Matrix.det_apply']
    exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun i _ => hF (σ i) i)
  simp only [kernelField, clearedProjection, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.adjugate_apply]
  refine ((hdet hG).mul (hf c)).sub (ContDiff.sum fun k _ => (hR k c).mul
    (ContDiff.sum fun m _ => (hdet fun i j => ?_).mul
      (ContDiff.sum fun d _ => (hR m d).mul (hf d))))
  simp only [Matrix.updateRow_apply]
  split_ifs
  · exact contDiff_const
  · exact hG i j

/-- Coordinates of a conjugated member of `SU(2)`. -/
theorem toCoords_conjugate (k A : SUTwoGroup) :
    toCoords ((k * A * k⁻¹ : SUTwoGroup) : Matrix (Fin 2) (Fin 2) ℂ) =
      adCoords k (toCoords (A : Matrix (Fin 2) (Fin 2) ℂ)) := by
  simp only [adCoords, LinearMap.coe_mk, AddHom.coe_mk, coe_mul, coe_inv]
  conv_lhs => rw [suTwo_eq_re_add A]
  simp only [mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, self_mul_star_suTwo,
    map_add, map_smul]
  simp [show toCoords (1 : Matrix (Fin 2) (Fin 2) ℂ) = 0 by ext i; fin_cases i <;> simp [toCoords]]

theorem memberField_conjugate (k : SUTwoGroup) (q : FieldIndex g) (x : SUTwoTuple (Fin g × Fin 2)) :
    memberField q (entries (conjugate k x)) = adBlock k *ᵥ memberField q (entries x) := by
  funext ⟨j, l⟩
  rw [adBlock_mulVec]
  by_cases h : j = q.1
  · have e : ∀ (y : SUTwoTuple (Fin g × Fin 2)) a, of (entries y a) =
        (y a : Matrix (Fin 2) (Fin 2) ℂ) := fun y a => rfl
    rcases q with ⟨j', a, _ | b⟩ <;> simp only [memberField, fieldMatrix, Option.elim, e,
      conjugate, ← coe_mul] <;> rw [if_pos h]
    · rw [toCoords_conjugate]
      simp [h]
    · rw [show k * x a * k⁻¹ * (k * x b * k⁻¹) = k * (x a * x b) * k⁻¹ by group, toCoords_conjugate]
      simp [h]
  · simp only [memberField, if_neg h]
    change (0 : ℝ) = adCoords k 0 l
    simp

theorem kernelField_conjugate (k : SUTwoGroup) (p : FieldIndex g → ℝ)
    (x : SUTwoTuple (Fin g × Fin 2)) :
    kernelField p (entries (conjugate k x)) = adBlock k *ᵥ kernelField p (entries x) := by
  have hR : relatorMatrix (entries (conjugate k x)) =
      adMatrix k * relatorMatrix (entries x) * (adBlock k)ᵀ := by
    rw [relatorMatrix_entries, relatorMatrix_entries, ← relatorDifferential_conjugate,
      adBlock_transpose, Matrix.mul_assoc, adBlock_mul, mul_inv_cancel, adBlock_one, Matrix.mul_one]
  rw [kernelField, kernelField, hR]
  simp only [memberField_conjugate, ← Matrix.mulVec_smul, ← Matrix.mulVec_sum]
  refine clearedProjection_orthogonal _ ?_ _ ?_ _ _
  · rw [adMatrix_transpose, ← adMatrix_mul, mul_inv_cancel, adMatrix_one]
  · rw [adBlock_transpose, adBlock_mul, mul_inv_cancel, adBlock_one]

/-- Coordinates of a product in `SU(2)`. -/
theorem toCoords_mul (A B : SUTwoGroup) :
    toCoords ((A : Matrix (Fin 2) (Fin 2) ℂ) * (B : Matrix (Fin 2) (Fin 2) ℂ)) =
      ((A : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re • toCoords (B : Matrix (Fin 2) (Fin 2) ℂ) +
      ((B : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re • toCoords (A : Matrix (Fin 2) (Fin 2) ℂ) +
      crossProduct (toCoords (A : Matrix (Fin 2) (Fin 2) ℂ))
        (toCoords (B : Matrix (Fin 2) (Fin 2) ℂ)) := by
  obtain ⟨hB, hB'⟩ := suTwo_apply B
  ext l
  fin_cases l <;> simp [toCoords, Matrix.mul_apply, Fin.sum_univ_two, cross_apply, hB, hB'] <;> ring

/-- At an irreducible tuple every tangent vector is a combination of the fields. -/
theorem exists_sum_memberField_eq {x : SUTwoTuple (Fin g × Fin 2)} (hx : IsIrreducibleTuple x)
    (v : (Fin g × Fin 2) × Fin 3 → ℝ) :
    ∃ p : FieldIndex g → ℝ, ∑ q, p q • memberField q (entries x) = v := by
  suffices h : v ∈ Submodule.span ℝ (Set.range fun q => memberField q (entries x)) from
    (Submodule.mem_span_range_iff_exists_fun ℝ).1 h
  obtain ⟨a, b, hab⟩ := (isIrreducibleTuple_iff x).1 hx
  set A := toCoords (x a : Matrix (Fin 2) (Fin 2) ℂ) with hA
  set B := toCoords (x b : Matrix (Fin 2) (Fin 2) ℂ) with hB
  set C := toCoords ((x a : Matrix (Fin 2) (Fin 2) ℂ) * (x b : Matrix (Fin 2) (Fin 2) ℂ)) with hC
  let M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i k => ![A, B, C] k i
  have hM : IsUnit M.det := by
    refine isUnit_iff_ne_zero.2 fun h => hab ((commute_iff_crossProduct_eq_zero _ _).2 ?_)
    rw [← hA, ← hB]
    have e : ∑ i, crossProduct A B i ^ 2 = M.det := by
      simp only [M, hC, toCoords_mul, ← hA, ← hB, Matrix.det_fin_three, Matrix.of_apply]
      simp [cross_apply, Fin.sum_univ_three, Matrix.vecHead, Matrix.vecTail]
      ring
    funext i
    exact pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg
      fun i _ => sq_nonneg _).1 (e.trans h) i (Finset.mem_univ i))
  have hmem : ∀ (j : Fin g × Fin 2) (c : Option (Fin g × Fin 2)) (s : Fin g × Fin 2),
      (fun d : (Fin g × Fin 2) × Fin 3 => if d.1 = j then
        toCoords (fieldMatrix (j, s, c) (entries x)) d.2 else 0) ∈
        Submodule.span ℝ (Set.range fun q => memberField q (entries x)) := fun j c s =>
    Submodule.subset_span ⟨(j, s, c), rfl⟩
  have hv : v = ∑ j, ∑ k, (M⁻¹ *ᵥ fun l => v (j, l)) k •
      fun d : (Fin g × Fin 2) × Fin 3 => if d.1 = j then ![A, B, C] k d.2 else 0 := by
    funext ⟨i, l⟩
    have h1 : (M *ᵥ (M⁻¹ *ᵥ fun l => v (i, l))) l = v (i, l) := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hM, Matrix.one_mulVec]
    rw [← h1]
    simp [Finset.sum_apply, Matrix.mulVec, dotProduct, M, mul_comm]
  rw [hv]
  refine Submodule.sum_mem _ fun j _ => Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
  fin_cases k
  · exact hmem j none a
  · exact hmem j none b
  · exact hmem j (some b) a

/-- At an irreducible tuple the fields span the kernel of the differential of the relator. -/
theorem exists_kernelField_eq {x : SUTwoTuple (Fin g × Fin 2)} (hx : IsIrreducibleTuple x)
    {v : (Fin g × Fin 2) × Fin 3 → ℝ} (hv : relatorDifferential x *ᵥ v = 0) :
    ∃ p, kernelField p (entries x) = v := by
  obtain ⟨p, hp⟩ := exists_sum_memberField_eq hx v
  have hd : (relatorDifferential x * (relatorDifferential x)ᵀ).det ≠ 0 :=
    (isUnit_det_relatorDifferential_gram hx).ne_zero
  refine ⟨((relatorDifferential x * (relatorDifferential x)ᵀ).det)⁻¹ • p, ?_⟩
  rw [kernelField_smul, kernelField, hp, relatorMatrix_entries,
    clearedProjection_of_mulVec_eq_zero hv, smul_smul, inv_mul_cancel₀ hd, one_smul]

/-! ### Distance from the reducible tuples -/

/-- The sum of the squares of the entries of all commutators of two members. -/
def irreducibility (e : Entries g) : ℝ :=
  ∑ a, ∑ b, ∑ r, ∑ s, normSq ((of (e a) * of (e b) - of (e b) * of (e a)) r s)

theorem contDiff_irreducibility : ContDiff ℝ ∞ (irreducibility (g := g)) := by
  have hmem : ∀ (j : Fin g × Fin 2) r s, ContDiff ℝ ∞ fun e : Entries g => of (e j) r s :=
    fun j r s => contDiff_pi.1 (contDiff_pi.1 (contDiff_apply ℝ (Fin 2 → Fin 2 → ℂ) j) r) s
  refine ContDiff.sum fun a _ => ContDiff.sum fun b _ => ContDiff.sum fun r _ =>
    ContDiff.sum fun s _ => ?_
  have h : ContDiff ℝ ∞ fun e : Entries g => (of (e a) * of (e b) - of (e b) * of (e a)) r s := by
    simp only [Matrix.sub_apply]
    exact (contDiff_mul_apply (hmem a) (hmem b) r s).sub
      (contDiff_mul_apply (hmem b) (hmem a) r s)
  simp only [normSq_apply]
  exact ((reCLM.contDiff.comp h).mul (reCLM.contDiff.comp h)).add
    ((imCLM.contDiff.comp h).mul (imCLM.contDiff.comp h))

theorem irreducibility_nonneg (e : Entries g) : 0 ≤ irreducibility e :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => normSq_nonneg _

/-- The measure is positive exactly at the irreducible tuples. -/
theorem irreducibility_pos_iff (x : SUTwoTuple (Fin g × Fin 2)) :
    0 < irreducibility (entries x) ↔ IsIrreducibleTuple x := by
  rw [isIrreducibleTuple_iff, ← not_iff_not, not_lt]
  simp only [not_exists, not_not]
  constructor
  · intro h a b
    have h0 := le_antisymm h (irreducibility_nonneg _)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => normSq_nonneg _).1 h0 a
      (Finset.mem_univ _)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => normSq_nonneg _).1 h1 b (Finset.mem_univ _)
    refine Subtype.ext (Matrix.ext fun r s => sub_eq_zero.1 (normSq_eq_zero.1 ?_))
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      normSq_nonneg _).1 h2 r (Finset.mem_univ _)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => normSq_nonneg _).1 h3 s (Finset.mem_univ _)
  · intro h
    refine le_of_eq (Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
      Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun s _ => ?_)
    have := congrArg (fun A : SUTwoGroup => (A : Matrix (Fin 2) (Fin 2) ℂ) r s) (h a b).eq
    simp only [coe_mul] at this
    rw [normSq_eq_zero, Matrix.sub_apply, sub_eq_zero]
    exact this

/-- The measure is invariant under conjugation. -/
theorem irreducibility_conjugate (k : SUTwoGroup) (x : SUTwoTuple (Fin g × Fin 2)) :
    irreducibility (entries (conjugate k x)) = irreducibility (entries x) := by
  have hF : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      ∑ r, ∑ s, normSq (X r s) = (Matrix.trace (X * star X)).re := fun X => by
    simp [Matrix.trace, Matrix.mul_apply, star_apply, normSq_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hF, hF]
  have e : ∀ (y : SUTwoTuple (Fin g × Fin 2)) a, of (entries y a) =
      (y a : Matrix (Fin 2) (Fin 2) ℂ) := fun y a => rfl
  simp only [e, conjugate]
  set U := (x a : Matrix (Fin 2) (Fin 2) ℂ) * (x b : Matrix (Fin 2) (Fin 2) ℂ) -
    (x b : Matrix (Fin 2) (Fin 2) ℂ) * (x a : Matrix (Fin 2) (Fin 2) ℂ) with hU
  have hk : ((k * x a * k⁻¹ : SUTwoGroup) : Matrix (Fin 2) (Fin 2) ℂ) *
      ((k * x b * k⁻¹ : SUTwoGroup) : Matrix (Fin 2) (Fin 2) ℂ) -
      ((k * x b * k⁻¹ : SUTwoGroup) : Matrix (Fin 2) (Fin 2) ℂ) *
      ((k * x a * k⁻¹ : SUTwoGroup) : Matrix (Fin 2) (Fin 2) ℂ) =
      (k : Matrix (Fin 2) (Fin 2) ℂ) * U * star (k : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [← coe_mul, ← coe_mul,
      show k * x a * k⁻¹ * (k * x b * k⁻¹) = k * (x a * x b) * k⁻¹ by group,
      show k * x b * k⁻¹ * (k * x a * k⁻¹) = k * (x b * x a) * k⁻¹ by group]
    simp only [hU, coe_mul, coe_inv, Matrix.mul_sub, Matrix.sub_mul]
  rw [hk, star_mul, star_mul, star_star]
  have hkk : (k : Matrix (Fin 2) (Fin 2) ℂ) * U * star (k : Matrix (Fin 2) (Fin 2) ℂ) *
      ((k : Matrix (Fin 2) (Fin 2) ℂ) * (star U * star (k : Matrix (Fin 2) (Fin 2) ℂ))) =
      (k : Matrix (Fin 2) (Fin 2) ℂ) * (U * star U) * star (k : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [mul_assoc]
    rw [← mul_assoc (star (k : Matrix (Fin 2) (Fin 2) ℂ)) (k : Matrix (Fin 2) (Fin 2) ℂ),
      star_mul_self_suTwo, one_mul]
  rw [hkk, Matrix.trace_mul_comm, ← mul_assoc, star_mul_self_suTwo, one_mul]

/-- The entries of a tuple have norm at most one. -/
theorem norm_entries_le_one (x : SUTwoTuple (Fin g × Fin 2)) : ‖entries x‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => (pi_norm_le_iff_of_nonneg zero_le_one).2
    fun r => (pi_norm_le_iff_of_nonneg zero_le_one).2 fun s =>
      entry_norm_bound_of_unitary (mem_specialUnitaryGroup_iff.1 (x j).2).1 r s

end Canon.CassonHeegaard.Transverse

end
