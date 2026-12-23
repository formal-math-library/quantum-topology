/-
Decomposition of finite-dimensional unitary corepresentations and orthogonality.
-/
import Canon.Lemmas.QuantumGroup.Haar.Existence
import Canon.Lemmas.QuantumGroup.Haar.Unitary
import Canon.Lemmas.QuantumGroup.FreeOrthogonal.Semisimple

/-!
# Irreducible unitary comultiplicative matrices

With an invariant state `h` and a generating matrix `u` with invertible `u` and `ū`, every
irreducible unitary comultiplicative matrix is a compression of a good one, so has an invertible
conjugate, every unitary one is a sum of irreducible ones, and the coefficients of pairwise
disjoint irreducible ones are orthogonal for `h`, with an invertible Gram matrix.

## Main definitions

* `QuantumHaar.IsIrred v`, `QuantumHaar.goodSpan Δ`, `QuantumHaar.irredSpan Δ`.

## Main results

* `QuantumHaar.IsIrred.isGood`: irreducible unitary matrices are good.
* `QuantumHaar.mem_irredSpan`: the coefficients of every unitary matrix are irreducible ones.
* `QuantumHaar.IsIrred.exists_dual_mul`, `QuantumHaar.IsIrred.exists_dual`: elements and functionals
  dual to the entries.
-/

noncomputable section

open Matrix FreeOrth CStarAlgebra CStarMinTensor
open scoped Kronecker ComplexOrder

universe u

namespace QuantumHaar

variable {A : Type u} [CStarAlgebra A]

/-- A nonempty matrix whose self-intertwiners are the scalars. -/
structure IsIrred {ι : Type*} [Fintype ι] [DecidableEq ι] (v : Matrix ι ι A) : Prop where
  nonempty : Nonempty ι
  eq_smul_one : ∀ T ∈ intertwiners v v, ∃ a : ℂ, T = a • 1

variable (Δ : A →⋆ₐ[ℂ] CStarMinTensor A A)

/-- The span of the entries of the good matrices. -/
def goodSpan : Submodule ℂ A :=
  Submodule.span ℂ {a | ∃ (m : ℕ) (v : Matrix (Fin m) (Fin m) A), IsGood Δ v ∧ ∃ i j, v i j = a}

/-- The span of the entries of the irreducible unitary comultiplicative matrices. -/
def irredSpan : Submodule ℂ A :=
  Submodule.span ℂ {a | ∃ (m : ℕ) (v : Matrix (Fin m) (Fin m) A), IsComulMat Δ v ∧
    v ∈ unitary (Matrix (Fin m) (Fin m) A) ∧ IsIrred v ∧ ∃ i j, v i j = a}

variable {Δ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {v : Matrix ι ι A} {w : Matrix κ κ A}

/-- Reindexing a unitary matrix gives a unitary matrix. -/
theorem submatrix_equiv_mem_unitary (hv : v ∈ unitary (Matrix ι ι A)) (e : κ ≃ ι) :
    v.submatrix e e ∈ unitary (Matrix κ κ A) := by
  refine Unitary.mem_iff.2 ⟨?_, ?_⟩ <;> rw [star_eq_conjTranspose, conjTranspose_submatrix,
    submatrix_mul_equiv, ← star_eq_conjTranspose]
  · rw [hv.1, submatrix_one_equiv]
  · rw [hv.2, submatrix_one_equiv]

/-- Reindexing an invertible matrix gives an invertible matrix. -/
theorem isUnit_submatrix (hv : IsUnit v) (e : κ ≃ ι) : IsUnit (v.submatrix e e) := by
  obtain ⟨x, rfl⟩ := hv
  refine isUnit_iff_exists.2 ⟨(↑x⁻¹ : Matrix ι ι A).submatrix e e, ?_, ?_⟩
  · rw [submatrix_mul_equiv, x.mul_inv, submatrix_one_equiv]
  · rw [submatrix_mul_equiv, x.inv_mul, submatrix_one_equiv]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Reindexing a comultiplicative matrix gives a comultiplicative matrix. -/
theorem IsComulMat.submatrix_equiv (hv : IsComulMat Δ v) (e : κ ≃ ι) :
    IsComulMat Δ (v.submatrix e e) := by
  simpa using hv.reindex e.symm

/-- The entries of a good matrix lie in the span. -/
theorem IsGood.mem_goodSpan (hv : IsGood Δ v) (i j : ι) : v i j ∈ goodSpan Δ := by
  set e := (Fintype.equivFin ι).symm
  refine Submodule.subset_span ⟨_, v.submatrix e e, ⟨hv.comul.submatrix_equiv e,
    submatrix_equiv_mem_unitary hv.mem_unitary e, ?_⟩, e.symm i, e.symm j, by simp⟩
  simpa [Matrix.submatrix_map] using isUnit_submatrix hv.isUnit_map_star e

omit [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Multiplying by scalar matrices keeps the entries in a given subspace. -/
theorem scalarMat_mul_mul_mem {M : Submodule ℂ A} {x : Matrix ι ι A} (hx : ∀ i j, x i j ∈ M)
    (S : Matrix κ ι ℂ) (T : Matrix ι κ ℂ) (a b : κ) :
    (scalarMat A S * x * scalarMat A T) a b ∈ M := by
  simp only [Matrix.mul_apply, scalarMat_apply, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, mul_smul_comm, mul_one]
  exact sum_mem fun i _ => M.smul_mem _ (sum_mem fun j _ => M.smul_mem _ (hx _ _))

variable {h : StrongDual ℂ A}

omit [DecidableEq ι] [DecidableEq κ] in
/-- The products of the entries of two comultiplicative matrices are averaged by an invariant
state. -/
theorem sum_smul_star_mul (hh : IsState h.toLinearMap) (hl : ∀ a, leftConv Δ h a = h a • 1)
    (hw : IsComulMat Δ w) (hv : IsComulMat Δ v) (c : κ) (d : ι) (i : κ) (j : ι) :
    ∑ e, ∑ f, h (star (w c e) * v d f) • (star (w e i) * v f j) =
      h (star (w c i) * v d j) • (1 : A) := by
  rw [← hl, leftConv, ContinuousLinearMap.comp_apply, comulCLM_apply, map_mul,
    StarHomClass.map_star Δ, hw c i, hv d j]
  simp only [star_sum, star_tmul, Finset.sum_mul, Finset.mul_sum, tmul_mul_tmul, map_sum,
    leftSlice_tmul hh]
  exact Finset.sum_comm

omit [DecidableEq ι] in
/-- The averages of two comultiplicative matrices intertwine. -/
theorem average_mem (hh : IsState h.toLinearMap) (hl : ∀ a, leftConv Δ h a = h a • 1)
    (hw : IsComulMat Δ w) (hwu : w ∈ unitary (Matrix κ κ A)) (hv : IsComulMat Δ v) (c : κ) (d : ι) :
    average h.toLinearMap w v c d ∈ intertwiners v w :=
  average_mem_intertwiners hwu c d (sum_smul_star_mul hh hl hw hv c d)

/-- An invertible comultiplicative matrix with invertible conjugate has its entries in the good
span. -/
theorem mem_goodSpan_of_isUnit (hh : IsState h.toLinearMap)
    (hl : ∀ a, leftConv Δ h a = h a • 1) (hv : IsComulMat Δ v) (hu : IsUnit v)
    (hbar : IsUnit (v.map star)) (i j : ι) : v i j ∈ goodSpan Δ := by
  obtain ⟨R, S, hRS, hSR, hc, hm⟩ := exists_unitarise hh hl hv hu
  have hsc : ∀ X Y : Matrix ι ι ℂ, X * Y = 1 → IsUnit (scalarMat A (X.map star)) := by
    intro X Y hXY
    refine isUnit_iff_exists.2 ⟨scalarMat A (Y.map star), ?_, ?_⟩ <;>
      rw [← scalarMat_mul, ← map_star_mul]
    · rw [hXY, Matrix.map_one _ (star_zero _) (star_one _), scalarMat_one]
    · rw [mul_eq_one_comm.mp hXY, Matrix.map_one _ (star_zero _) (star_one _), scalarMat_one]
  have hg : IsGood Δ (scalarMat A S * v * scalarMat A R) := by
    refine ⟨hc, hm, ?_⟩
    rw [map_star_mul_scalarMat, map_star_scalarMat_mul]
    exact ((hsc S R hSR).mul hbar).mul (hsc R S hRS)
  have hvv : v = scalarMat A R * (scalarMat A S * v * scalarMat A R) * scalarMat A S := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← scalarMat_mul, hRS, scalarMat_one,
      Matrix.one_mul, Matrix.mul_assoc, ← scalarMat_mul, hRS, scalarMat_one, Matrix.mul_one]
  rw [hvv]
  exact scalarMat_mul_mul_mem hg.mem_goodSpan R S i j

/-- The span of the coefficients of good matrices is closed under the involution. -/
theorem star_mem_goodSpan (hh : IsState h.toLinearMap) (hl : ∀ a, leftConv Δ h a = h a • 1)
    {a : A} (ha : a ∈ goodSpan Δ) : star a ∈ goodSpan Δ := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, v, hv, i, j, rfl⟩ := hx
    exact mem_goodSpan_of_isUnit hh hl hv.comul.map_star hv.isUnit_map_star
      (by simpa [Matrix.map_map, Function.comp_def] using
        (Unitary.isUnit_coe (U := ⟨v, hv.mem_unitary⟩))) i j
  | zero => simp
  | add c d _ _ hc hd => rw [star_add]; exact add_mem hc hd
  | smul r c _ hc => rw [star_smul]; exact Submodule.smul_mem _ _ hc

/-- The unit is a coefficient of a good matrix. -/
theorem one_mem_goodSpan : (1 : A) ∈ goodSpan Δ := by
  simpa using (isGood_one (Δ := Δ)).mem_goodSpan (0 : Fin 1) 0

/-- The span of the coefficients of good matrices is closed under products. -/
theorem mul_mem_goodSpan {a b : A} (ha : a ∈ goodSpan Δ) (hb : b ∈ goodSpan Δ) :
    a * b ∈ goodSpan Δ := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨m, v, hv, i, j, rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨l, w, hw, k, r, rfl⟩ := hy
      exact (hv.kronecker hw).mem_goodSpan (i, k) (j, r)
    | zero => simp
    | add c d _ _ hc hd => rw [mul_add]; exact add_mem hc hd
    | smul r c _ hc => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hc
  | zero => simp
  | add c d _ _ hc hd => rw [add_mul]; exact add_mem hc hd
  | smul r c _ hc => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hc

/-- The good span is dense for a generating invertible matrix with invertible conjugate. -/
theorem dense_goodSpan (hh : IsState h.toLinearMap) (hl : ∀ a, leftConv Δ h a = h a • 1)
    (hv : IsComulMat Δ v) (hu : IsUnit v) (hbar : IsUnit (v.map star))
    (hd : Dense (StarAlgebra.adjoin ℂ (Set.range fun p : ι × ι => v p.1 p.2) : Set A)) :
    Dense (goodSpan Δ : Set A) := by
  refine hd.mono fun a ha => ?_
  refine StarAlgebra.adjoin_induction (R := ℂ) (p := fun x _ => x ∈ goodSpan Δ)
    (by rintro _ ⟨p, rfl⟩; exact mem_goodSpan_of_isUnit hh hl hv hu hbar _ _)
    (fun r => by rw [Algebra.algebraMap_eq_smul_one]
                 exact Submodule.smul_mem _ r one_mem_goodSpan)
    (fun x y _ _ hx hy => add_mem hx hy) (fun x y _ _ hx hy => mul_mem_goodSpan hx hy)
    (fun x _ hx => star_mem_goodSpan hh hl hx) ha

variable (hh : IsState h.toLinearMap) (hl : ∀ a, leftConv Δ h a = h a • 1)

include hh hl

/-- Irreducible unitary comultiplicative matrices are good. -/
theorem IsIrred.isGood (hi : IsIrred w) (hd : Dense (goodSpan Δ : Set A)) (hw : IsComulMat Δ w)
    (hwu : w ∈ unitary (Matrix κ κ A)) : IsGood Δ w := by
  obtain ⟨j⟩ := hi.nonempty
  obtain ⟨m, v, hv, T, hT, hT0⟩ : ∃ (m : ℕ) (v : Matrix (Fin m) (Fin m) A),
      IsGood Δ v ∧ ∃ T ∈ intertwiners w v, T ≠ 0 := by
    by_contra hne
    have hz : ∀ y ∈ goodSpan Δ, ∀ d, h (star y * w d j) = 0 := by
      intro y hy d
      induction hy using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨m, v, hv, c, i, rfl⟩ := hx
        have hav : average h.toLinearMap v w c d = 0 := not_not.1 fun h0 =>
          hne ⟨m, v, hv, _, average_mem hh hl hv.comul hv.mem_unitary hw c d, h0⟩
        exact congr_fun (congr_fun hav i) j
      | zero => simp
      | add p q _ _ hp hq => rw [star_add, add_mul, map_add, hp, hq, add_zero]
      | smul r p _ hp => rw [star_smul, smul_mul_assoc, map_smul, hp, smul_zero]
    have hall : ∀ d, h (star (w d j) * w d j) = 0 := fun d =>
      Dense.induction hd (P := fun y => h (star y * w d j) = 0) (fun y hy => hz y hy d)
        (isClosed_eq (by fun_prop) continuous_const) (w d j)
    have hsum : ∑ d, star (w d j) * w d j = 1 := by
      simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hwu.1 j) j
    have h1 := congrArg h hsum
    rw [map_sum, Finset.sum_eq_zero fun d _ => hall d, hh.map_one] at h1
    exact zero_ne_one h1
  obtain ⟨a, ha⟩ := hi.eq_smul_one _
    (mul_mem_intertwiners (conjTranspose_mem_intertwiners hwu hv.mem_unitary hT) hT)
  have ha0 : a ≠ 0 := fun h0 => hT0 (conjTranspose_mul_self_eq_zero.1 (by rw [ha, h0, zero_smul]))
  have hinj : (Tᴴ * T).PosDef := PosDef.conjTranspose_mul_self T fun x y hxy => by
    have := congr_arg (Tᴴ *ᵥ ·) hxy
    simp only [mulVec_mulVec, ha, smul_mulVec, one_mulVec] at this
    exact smul_right_injective _ ha0 this
  obtain ⟨R, hR, hRR⟩ := exists_isometry_intertwiner hwu hv.mem_unitary hT hinj
  have hP : T * R * (T * R)ᴴ ∈ intertwiners v v :=
    mul_mem_intertwiners hR (conjTranspose_mem_intertwiners hwu hv.mem_unitary hR)
  have hwV : compress (T * R) v = w := by
    rw [compress, Matrix.mul_assoc, ← hR, ← Matrix.mul_assoc, ← scalarMat_mul, hRR, scalarMat_one,
      Matrix.one_mul]
  rw [← hwV]
  exact hv.compress hRR hP

/-- The Gram matrix of an irreducible matrix is invertible, so every entry has a dual element for
the pairing `(y, x) ↦ h (y * x)`. -/
theorem IsIrred.exists_dual_mul (hi : IsIrred w) (hg : IsGood Δ w) (b i : κ) :
    ∃ y : A,
      (∀ b' j, h (y * w b' j) = if b' = b ∧ j = i then 1 else 0) ∧
      ∀ (m : ℕ) (x : Matrix (Fin m) (Fin m) A), IsComulMat Δ x →
        (∀ T ∈ intertwiners x w, T = 0) → ∀ p q, h (y * x p q) = 0 := by
  choose C hC using fun a b' =>
    hi.eq_smul_one _ (average_mem hh hl hg.comul hg.mem_unitary hg.comul a b')
  have hent : ∀ a b' k j, h (star (w a k) * w b' j) = if k = j then C a b' else 0 := by
    intro a b' k j
    have := congr_fun (congr_fun (hC a b') k) j
    simp only [average, of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero] at this
    exact this
  set C' : Matrix κ κ ℂ := Matrix.of C
  have hquad : ∀ ξ : κ → ℂ, ∀ k, star ξ ⬝ᵥ (C' *ᵥ ξ) =
      h (star (∑ a, ξ a • w a k) * ∑ a, ξ a • w a k) := by
    intro ξ k
    simp only [C', dotProduct, mulVec, of_apply, Pi.star_apply, star_sum, star_smul,
      Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul, smul_eq_mul,
      hent, if_true]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hker : ∀ ξ : κ → ℂ, C' *ᵥ ξ = 0 → ξ = 0 := by
    intro ξ hξ
    have h0 : ∀ k, h (star (∑ a, ξ a • w a k) * ∑ a, ξ a • w a k) = 0 := fun k => by
      rw [← hquad, hξ, dotProduct_zero]
    obtain ⟨x, hx⟩ := hg.isUnit_map_star.star.exists_left_inv
    funext c
    have hc : ξ c • (1 : A) = ∑ k, x c k * ∑ a, ξ a • w a k := by
      simp only [Finset.mul_sum, mul_smul_comm]
      rw [Finset.sum_comm]
      have : ∀ a, ∑ k, x c k * w a k = (1 : Matrix κ κ A) c a := fun a => by
        rw [← hx, Matrix.mul_apply]
        simp [Matrix.star_apply]
      simp only [← Finset.smul_sum, this, Matrix.one_apply, smul_ite, smul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
    have := congrArg h hc
    rw [map_smul, hh.map_one, smul_eq_mul, mul_one, map_sum] at this
    rw [this]
    exact Finset.sum_eq_zero fun k _ => hh.mul_eq_zero (h0 k) _
  obtain ⟨D, hD⟩ : ∃ D : Matrix κ κ ℂ, D * C' = 1 := by
    have hu : IsUnit C' := Matrix.mulVec_injective_iff_isUnit.1 fun x y hxy =>
      sub_eq_zero.1 (hker _ (by rw [mulVec_sub, hxy, sub_self]))
    exact hu.exists_left_inv
  refine ⟨∑ a, D b a • star (w a i), ?_, ?_⟩
  · intro b' j
    simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, hent, smul_eq_mul, mul_ite,
      mul_zero]
    by_cases hij : i = j
    · have := congr_fun (congr_fun hD b) b'
      simp only [Matrix.mul_apply, C', of_apply, Matrix.one_apply] at this
      simp only [if_pos hij, this, and_iff_left hij.symm, eq_comm (a := b) (b := b')]
    · simp [hij, Ne.symm hij]
  · intro m x hx hzero p q
    have hav : ∀ a, h (star (w a i) * x p q) = 0 := fun a =>
      congr_fun (congr_fun (hzero _ (average_mem hh hl hg.comul hg.mem_unitary hx a p)) i) q
    simp [Finset.sum_mul, hav]

/-- The dual functionals of the entries of an irreducible matrix. -/
theorem IsIrred.exists_dual (hi : IsIrred w) (hg : IsGood Δ w) (b i : κ) :
    ∃ ℓ : A →ₗ[ℂ] ℂ,
      (∀ b' j, ℓ (w b' j) = if b' = b ∧ j = i then 1 else 0) ∧
      ∀ (m : ℕ) (x : Matrix (Fin m) (Fin m) A), IsComulMat Δ x →
        (∀ T ∈ intertwiners x w, T = 0) → ∀ p q, ℓ (x p q) = 0 :=
  let ⟨y, hy⟩ := hi.exists_dual_mul hh hl hg b i
  ⟨h.toLinearMap.comp (LinearMap.mulLeft ℂ y), hy⟩

omit hh hl in
/-- The entries of every unitary comultiplicative matrix are irreducible coefficients. -/
theorem mem_irredSpan (hv : IsComulMat Δ v) (hvu : v ∈ unitary (Matrix ι ι A)) (i j : ι) :
    v i j ∈ irredSpan Δ := by
  suffices hN : ∀ (N m : ℕ) (v : Matrix (Fin m) (Fin m) A), m ≤ N → IsComulMat Δ v →
      v ∈ unitary (Matrix (Fin m) (Fin m) A) → ∀ i j, v i j ∈ irredSpan Δ by
    set e := (Fintype.equivFin ι).symm
    simpa using hN _ _ (v.submatrix e e) le_rfl (hv.submatrix_equiv e)
      (submatrix_equiv_mem_unitary hvu e) (e.symm i) (e.symm j)
  intro N
  induction N with
  | zero => exact fun m v hm _ _ i => absurd i.2 (by omega)
  | succ N ih =>
    intro m v hm hv hvu i j
    by_cases hi : IsIrred v
    · exact Submodule.subset_span ⟨m, v, hv, hvu, hi, i, j, rfl⟩
    obtain ⟨X, hXi, hXh, hXne⟩ : ∃ X ∈ intertwiners v v, X.IsHermitian ∧ ∀ a : ℂ, X ≠ a • 1 := by
      by_contra hne
      simp only [not_exists, not_and, not_forall, not_not] at hne
      refine hi ⟨⟨i⟩, fun T hT => ?_⟩
      have hT' := conjTranspose_mem_intertwiners hvu hvu hT
      obtain ⟨a, ha⟩ := hne (T + Tᴴ) (add_mem hT hT')
        (by rw [Matrix.IsHermitian, conjTranspose_add, conjTranspose_conjTranspose, add_comm])
      obtain ⟨c, hc⟩ := hne (Complex.I • (T - Tᴴ)) (Submodule.smul_mem _ _ (sub_mem hT hT'))
        (by rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_sub,
              conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I, neg_smul, ← smul_neg,
              neg_sub])
      refine ⟨(a - Complex.I * c) / 2, ?_⟩
      ext p q
      have h1 := congr_fun (congr_fun ha p) q
      have h2 := congr_fun (congr_fun hc p) q
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
      linear_combination (1 / 2 : ℂ) * h1 - (Complex.I / 2) * h2 +
        (1 / 2 : ℂ) * (T p q - Tᴴ p q) * Complex.I_sq
    set U : Matrix (Fin m) (Fin m) ℂ := (hXh.eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)
    set ev := hXh.eigenvalues
    set P : ℝ → Matrix (Fin m) (Fin m) ℂ := fun c => Unitary.conjStarAlgAut ℂ _
      hXh.eigenvectorUnitary (diagonal fun k => if ev k = c then (1 : ℂ) else 0) with hPdef
    have hPint : ∀ c, P c ∈ intertwiners v v := fun c => adjoin_le_intertwiners hXi
      (conjDiagonal_mem_adjoin hXh fun x => if x = c then (1 : ℂ) else 0)
    set V : ∀ c : ℝ, Matrix (Fin m) {k // ev k = c} ℂ := fun c => U.submatrix id Subtype.val
    have hVP : ∀ c, V c * (V c)ᴴ = P c := by
      intro c
      ext p q
      simp only [V, hPdef, Unitary.conjStarAlgAut_apply, Matrix.mul_apply, conjTranspose_apply,
        submatrix_apply, id, diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, mul_one, Matrix.star_apply, ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype _
        (fun k => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ k)))
        fun k => U p k * star (U q k)).symm
    have hVV : ∀ c, (V c)ᴴ * V c = 1 := by
      intro c
      ext p q
      have := congr_fun (congr_fun (Unitary.coe_star_mul_self hXh.eigenvectorUnitary) p.1) q.1
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] at this
      simp only [V, Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id, Matrix.one_apply]
      rw [this]
      simp only [Subtype.ext_iff]
    have hnc : ∀ c, ∃ k, ev k ≠ c := by
      intro c
      by_contra hall
      simp only [not_exists, not_not] at hall
      refine hXne c ?_
      rw [hXh.spectral_theorem]
      have : (RCLike.ofReal ∘ hXh.eigenvalues : Fin m → ℂ) = fun _ => (c : ℂ) :=
        funext fun k => congrArg RCLike.ofReal (hall k)
      rw [this, show (diagonal fun _ : Fin m => (c : ℂ)) = (c : ℂ) • 1 by
        rw [smul_one_eq_diagonal], map_smul, map_one]
    have hsum : ∑ c ∈ Finset.univ.image ev, P c = 1 := by
      simp only [hPdef, ← map_sum]
      convert map_one (Unitary.conjStarAlgAut ℂ (Matrix (Fin m) (Fin m) ℂ) hXh.eigenvectorUnitary)
        using 2
      ext p q
      rcases eq_or_ne p q with rfl | hpq
      · simp [Matrix.sum_apply]
      · simp [Matrix.sum_apply, diagonal_apply_ne _ hpq, Matrix.one_apply_ne hpq]
    have hpart : ∀ c p q, (scalarMat A (P c) * v) p q ∈ irredSpan Δ := by
      intro c p q
      set z := compress (V c) v
      have hz : IsComulMat Δ z := hv.scalarMat_mul_mul _ _ (by rw [hVP]; exact hPint c)
        (by rw [← Matrix.mul_assoc, hVV, Matrix.one_mul])
      have hzu := (compress_mem hvu (hVV c) (by rw [hVP]; exact hPint c)).1
      set e := (Fintype.equivFin {k // ev k = c}).symm
      have hcard : Fintype.card {k // ev k = c} ≤ N := by
        obtain ⟨k, hk⟩ := hnc c
        have := Fintype.card_subtype_lt (p := fun k => ev k = c) hk
        rw [Fintype.card_fin] at this
        omega
      have hzmem : ∀ a b, z a b ∈ irredSpan Δ := fun a b => by
        simpa using ih _ (z.submatrix e e) hcard (hz.submatrix_equiv e)
          (submatrix_equiv_mem_unitary hzu e) (e.symm a) (e.symm b)
      have hkey : scalarMat A (P c) * v = scalarMat A (V c) * z * scalarMat A (V c)ᴴ := by
        have hPP : P c * P c = P c := by
          rw [← hVP, Matrix.mul_assoc, ← Matrix.mul_assoc _ (V c), hVV, Matrix.one_mul]
        calc scalarMat A (P c) * v = scalarMat A (P c) * (scalarMat A (P c) * v) := by
              rw [← Matrix.mul_assoc, ← scalarMat_mul, hPP]
          _ = scalarMat A (P c) * (v * scalarMat A (P c)) := by rw [hPint c]
          _ = _ := by simp only [z, compress, ← hVP, scalarMat_mul, Matrix.mul_assoc]
      rw [hkey]
      exact scalarMat_mul_mul_mem hzmem _ _ p q
    rw [show v = ∑ c ∈ Finset.univ.image ev, scalarMat A (P c) * v by
      have hs : scalarMat A (∑ c ∈ Finset.univ.image ev, P c) =
          ∑ c ∈ Finset.univ.image ev, scalarMat A (P c) := by
        ext p q; simp [scalarMat_apply, Matrix.sum_apply]
      rw [← Matrix.sum_mul, ← hs, hsum, scalarMat_one, Matrix.one_mul], Matrix.sum_apply]
    exact sum_mem fun c _ => hpart c i j

end QuantumHaar
