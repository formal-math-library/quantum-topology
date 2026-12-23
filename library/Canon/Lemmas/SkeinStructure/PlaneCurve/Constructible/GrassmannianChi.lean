/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.ChiProduct
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.ComplexRational
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Matrices
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Rational
import Canon.Lemmas.Grassmannian.ZariskiClosedPairTopology
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The Euler characteristic of a Grassmannian by rank one updates

A projector of trace `c + 1` on `n + 1` coordinates either kills the last coordinate vector `e`,
and is then a projector on `n` coordinates, or it is a projector of trace `c` killing `e` plus
the orthogonal projector on a line `w` with last coordinate `1`.  With families of vectors killed
by the projector the two pieces are again such families, so the recursion is that of the binomial
coefficients.

## Main results

* `SkeinStructure.Constructible.chi_kernelFamily`: the count for projectors with families of
  vectors in the kernel.
* `SkeinStructure.Constructible.chi_grassmannianSet`: the compactly supported Euler characteristic
  of a Grassmannian is a binomial coefficient.
-/

open Set Matrix Module.Grassmannian
open scoped ComplexOrder

noncomputable section

namespace SkeinStructure.Constructible

variable {n c : ℕ}

/-- The orthogonal projector on the line of a vector. -/
def rankOne (w : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (star w ⬝ᵥ w)⁻¹ • vecMulVec w (star w)

/-- The squared norm of a vector is its own conjugate. -/
theorem star_star_dotProduct_self (w : Fin n → ℂ) : star (star w ⬝ᵥ w) = star w ⬝ᵥ w := by
  rw [← Matrix.star_dotProduct]

/-- The projection to a line is self-adjoint. -/
theorem conjTranspose_rankOne (w : Fin n → ℂ) : (rankOne w)ᴴ = rankOne w := by
  rw [rankOne, conjTranspose_smul, conjTranspose_vecMulVec, star_star, star_inv₀,
    star_star_dotProduct_self]

/-- The value of the projection to a line at a vector. -/
theorem rankOne_mulVec (w v : Fin n → ℂ) :
    rankOne w *ᵥ v = ((star w ⬝ᵥ w)⁻¹ * (star w ⬝ᵥ v)) • w := by
  rw [rankOne, smul_mulVec, vecMulVec_mulVec, ← smul_smul]
  simp

/-- The projection to a line is idempotent. -/
theorem rankOne_mul_self {w : Fin n → ℂ} (hw : w ≠ 0) : rankOne w * rankOne w = rankOne w := by
  have h : star w ⬝ᵥ w ≠ 0 := fun h => hw (dotProduct_star_self_eq_zero.1 h)
  rw [rankOne, smul_mul, mul_smul_comm, smul_smul, vecMulVec_mul_vecMulVec, vecMulVec_smul,
    smul_smul]
  congr 1
  field_simp

/-- The projection to a line has trace one. -/
theorem trace_rankOne {w : Fin n → ℂ} (hw : w ≠ 0) : (rankOne w).trace = 1 := by
  have h : star w ⬝ᵥ w ≠ 0 := fun h => hw (dotProduct_star_self_eq_zero.1 h)
  rw [rankOne, trace_smul, trace_vecMulVec, dotProduct_comm w, smul_eq_mul, inv_mul_cancel₀ h]

/-- The projection depends only on the line. -/
theorem rankOne_smul {a : ℂ} (ha : a ≠ 0) (w : Fin n → ℂ) : rankOne (a • w) = rankOne w := by
  have : star a ≠ 0 := star_ne_zero.2 ha
  ext i j
  simp only [rankOne, Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, Pi.star_apply,
    smul_eq_mul, dotProduct, star_mul']
  rw [show ∑ x, star a * star (w x) * (a * w x) = star a * a * ∑ x, star (w x) * w x by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring]
  rw [mul_inv, mul_inv]
  field_simp

/-- A matrix times a rank one matrix, by its action on the vector. -/
theorem mul_rankOne (q : Matrix (Fin n) (Fin n) ℂ) (w : Fin n → ℂ) :
    q * rankOne w = (star w ⬝ᵥ w)⁻¹ • vecMulVec (q *ᵥ w) (star w) := by
  rw [rankOne, mul_smul_comm, mul_vecMulVec]

/-- Taking a line out of a projector. -/
theorem sub_rankOne_mem_projectorSet {q : Matrix (Fin n) (Fin n) ℂ} {w : Fin n → ℂ}
    (hq : q ∈ projectorSet n (c + 1)) (hqw : q *ᵥ w = w) (hw : w ≠ 0) :
    q - rankOne w ∈ projectorSet n c ∧ (q - rankOne w) *ᵥ w = 0 := by
  obtain ⟨h, h', ht⟩ := hq
  have h1 : q * rankOne w = rankOne w := by rw [mul_rankOne, hqw]; rfl
  have h2 : rankOne w * q = rankOne w := by
    have := congrArg Matrix.conjTranspose h1
    rwa [conjTranspose_mul, conjTranspose_rankOne, h'] at this
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, h, h1, h2, rankOne_mul_self hw]
    abel
  · rw [conjTranspose_sub, h', conjTranspose_rankOne]
  · rw [trace_sub, ht, trace_rankOne hw]
    push_cast
    ring
  · rw [sub_mulVec, hqw, rankOne_mulVec, inv_mul_cancel₀, one_smul, sub_self]
    exact fun h0 => hw (dotProduct_star_self_eq_zero.1 h0)

/-- Adding a line to a projector. -/
theorem add_rankOne_mem_projectorSet {q : Matrix (Fin n) (Fin n) ℂ} {w : Fin n → ℂ}
    (hq : q ∈ projectorSet n c) (hqw : q *ᵥ w = 0) (hw : w ≠ 0) :
    q + rankOne w ∈ projectorSet n (c + 1) ∧ (q + rankOne w) *ᵥ w = w := by
  obtain ⟨h, h', ht⟩ := hq
  have h1 : q * rankOne w = 0 := by rw [mul_rankOne, hqw]; simp
  have h2 : rankOne w * q = 0 := by
    have := congrArg Matrix.conjTranspose h1
    rwa [conjTranspose_mul, conjTranspose_rankOne, h', conjTranspose_zero] at this
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h, h1, h2, rankOne_mul_self hw]
    abel
  · rw [conjTranspose_add, h', conjTranspose_rankOne]
  · rw [trace_add, ht, trace_rankOne hw]
    push_cast
    ring
  · rw [add_mulVec, hqw, rankOne_mulVec, inv_mul_cancel₀, one_smul, zero_add]
    exact fun h0 => hw (dotProduct_star_self_eq_zero.1 h0)

/-- The coordinates of a matrix on `n` coordinates with `k` vectors. -/
abbrev familyIndex (n k : ℕ) : Type :=
  (Fin n ⊕ Fin k) × Fin n × Bool

variable {k : ℕ}

/-- The matrix of a family. -/
def familyMatrix (x : familyIndex n k → ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  fun a b => toMatrix x (Sum.inl a) b

/-- The vectors of a family. -/
def familyVec (x : familyIndex n k → ℝ) (i : Fin k) : Fin n → ℂ :=
  fun b => toMatrix x (Sum.inr i) b

/-- The coordinates of a matrix and `k` vectors. -/
def ofPair (q : Matrix (Fin n) (Fin n) ℂ) (v : Fin k → Fin n → ℂ) : familyIndex n k → ℝ :=
  fun t =>
    let z := Sum.elim (fun a => q a) v t.1 t.2.1
    if t.2.2 then z.im else z.re

/-- The matrix of the point of a matrix and a family. -/
@[simp]
theorem familyMatrix_ofPair (q : Matrix (Fin n) (Fin n) ℂ) (v : Fin k → Fin n → ℂ) :
    familyMatrix (ofPair q v) = q :=
  Matrix.ext fun _ _ => Complex.ext rfl rfl

/-- The vectors of the point of a matrix and a family. -/
@[simp]
theorem familyVec_ofPair (q : Matrix (Fin n) (Fin n) ℂ) (v : Fin k → Fin n → ℂ) (i : Fin k) :
    familyVec (ofPair q v) i = v i :=
  funext fun _ => Complex.ext rfl rfl

/-- A family is determined by its matrix and its vectors. -/
theorem family_ext {x y : familyIndex n k → ℝ} (hq : familyMatrix x = familyMatrix y)
    (hv : ∀ i, familyVec x i = familyVec y i) : x = y := by
  funext ⟨s, b, f⟩
  obtain h : toMatrix x s b = toMatrix y s b := by
    rcases s with a | i
    exacts [congrFun (congrFun hq a) b, congrFun (hv i) b]
  cases f
  exacts [congrArg Complex.re h, congrArg Complex.im h]

/-- A complex entry is rational in the real coordinates. -/
theorem isRationalOn_entry {ι κ : Type} (X : Set (ι × κ × Bool → ℝ)) (a : ι) (b : κ) :
    IsRationalOn (fun x => toMatrix x a b) X :=
  IsRationalOn.coord X (a, b, false) (a, b, true)

/-- The entries of the matrix of a family are rational. -/
theorem isRationalOn_familyMatrix (X : Set (familyIndex n k → ℝ)) (a b : Fin n) :
    IsRationalOn (fun x => familyMatrix x a b) X :=
  isRationalOn_entry X (Sum.inl a) b

/-- The entries of the vectors of a family are rational. -/
theorem isRationalOn_familyVec (X : Set (familyIndex n k → ℝ)) (i : Fin k) (b : Fin n) :
    IsRationalOn (fun x => familyVec x i b) X :=
  isRationalOn_entry X (Sum.inr i) b

/-- A map is regular when its matrix entries are rational. -/
theorem isRegularOn_of_isRationalOn {σ ι κ : Type} [Finite ι] [Finite κ]
    {f : (σ → ℝ) → ι × κ × Bool → ℝ} {X : Set (σ → ℝ)}
    (h : ∀ a b, IsRationalOn (fun x => toMatrix (f x) a b) X) : IsRegularOn f X := by
  obtain ⟨P, Q, hQ, hP⟩ := exists_denominator (f := fun x p => toMatrix (f x) p.1 p.2)
    fun p : ι × κ => h p.1 p.2
  refine isRegularOn_of_rational (fun t => P ((t.1, t.2.1), t.2.2)) Q hQ fun x hx t => ?_
  rw [← hP x hx]
  obtain ⟨a, b, f⟩ := t
  cases f <;> rfl

/-- The zero set of finitely many polynomial complex functions is algebraic. -/
theorem isAlgebraic_setOf_isRationalOn {σ ι : Type} [Fintype ι] {φ : ι → (σ → ℝ) → ℂ}
    (h : ∀ i, IsRationalOn (φ i) univ) : IsAlgebraic {x | ∀ i, φ i x = 0} := by
  choose B hB hzero using fun i => (h i).exists_isAlgebraic_zeros
  have hB' := IsAlgebraic.iInter_finset Finset.univ (A := B) fun i _ => hB i
  convert hB' using 1
  ext x
  simp only [mem_ofPred_eq, Finset.mem_univ, iInter_true, mem_iInter]
  refine forall_congr' fun i => ?_
  have := Set.ext_iff.1 (hzero i) x
  simpa using this

variable (n c k) in
/-- Projectors of trace `c` with `k` vectors in their kernels. -/
def kernelFamily : Set (familyIndex n k → ℝ) :=
  {x | familyMatrix x ∈ projectorSet n c ∧ ∀ i, familyMatrix x *ᵥ familyVec x i = 0}

variable (n c k) in
/-- The kernel families form an algebraic set. -/
theorem isAlgebraic_kernelFamily : IsAlgebraic (kernelFamily n c k) := by
  have hm : ∀ a b, IsRationalOn (fun x : familyIndex n k → ℝ => familyMatrix x a b) univ :=
    fun a b => isRationalOn_familyMatrix _ a b
  have h := isAlgebraic_setOf_isRationalOn (φ := Sum.elim
    (fun t : Fin n × Fin n => fun x => (familyMatrix x * familyMatrix x - familyMatrix x) t.1 t.2)
    (Sum.elim (fun t : Fin n × Fin n => fun x => ((familyMatrix x)ᴴ - familyMatrix x) t.1 t.2)
      (Sum.elim (fun (_ : Unit) (x : familyIndex n k → ℝ) => (familyMatrix x).trace - (c : ℂ))
        fun t : Fin k × Fin n => fun x => (familyMatrix x *ᵥ familyVec x t.1) t.2)))
    (fun t => by
      rcases t with t | t | t | t <;> simp only [Sum.elim_inl, Sum.elim_inr, Matrix.sub_apply,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.trace, Matrix.diag_apply,
        Matrix.mulVec, dotProduct, ← starRingEnd_apply]
      · exact (IsRationalOn.sum _ fun i _ => (hm _ i).mul (hm i _)).sub (hm _ _)
      · exact (hm _ _).conj.sub (hm _ _)
      · exact (IsRationalOn.sum _ fun i _ => hm i i).sub (IsRationalOn.const _ _)
      · exact IsRationalOn.sum _ fun i _ => (hm _ i).mul (isRationalOn_familyVec _ _ i))
  convert h using 1
  ext x
  simp [kernelFamily, sub_eq_zero, Sum.forall, ← Matrix.ext_iff, funext_iff, and_assoc]

/-- The last column of the matrix of a family. -/
def lastCol (x : familyIndex (n + 1) k → ℝ) : Fin (n + 1) → ℂ :=
  fun a => familyMatrix x a (Fin.last n)

/-- A matrix on `n` coordinates, with zeros in a new last row and column. -/
def pad (q : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun a b => Fin.lastCases 0 (fun a' => Fin.lastCases 0 (fun b' => q a' b') b) a

/-- The old entries of a padded matrix. -/
@[simp] theorem pad_castSucc (q : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n) :
    pad q a.castSucc b.castSucc = q a b := by
  simp [pad]

/-- The last row of a padded matrix is zero. -/
@[simp] theorem pad_last_left (q : Matrix (Fin n) (Fin n) ℂ) (b : Fin (n + 1)) :
    pad q (Fin.last n) b = 0 := by
  simp [pad]

/-- The last column of a padded matrix is zero. -/
@[simp] theorem pad_last_right (q : Matrix (Fin n) (Fin n) ℂ) (a : Fin (n + 1)) :
    pad q a (Fin.last n) = 0 := by
  induction a using Fin.lastCases <;> simp [pad]

/-- Padding is undone by forgetting the last row and column. -/
theorem submatrix_pad (q : Matrix (Fin n) (Fin n) ℂ) :
    (pad q).submatrix Fin.castSucc Fin.castSucc = q := by
  ext a b
  simp

/-- The action of a matrix padded by a zero row and column. -/
theorem pad_mulVec (q : Matrix (Fin n) (Fin n) ℂ) (v : Fin (n + 1) → ℂ) :
    pad q *ᵥ v = Fin.snoc (q *ᵥ fun a => v a.castSucc) 0 := by
  ext a
  induction a using Fin.lastCases <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]

/-- Padding takes projectors to projectors. -/
theorem pad_mem_projectorSet {q : Matrix (Fin n) (Fin n) ℂ} :
    pad q ∈ projectorSet (n + 1) c ↔ q ∈ projectorSet n c := by
  have h1 : pad q * pad q = pad (q * q) := by
    ext a b
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;>
      simp [Matrix.mul_apply, Fin.sum_univ_castSucc]
  have h2 : (pad q)ᴴ = pad qᴴ := by
    ext a b
    induction a using Fin.lastCases <;> induction b using Fin.lastCases <;> simp
  have h3 : (pad q).trace = q.trace := by
    simp [Matrix.trace, Fin.sum_univ_castSucc]
  have hinj : ∀ {r : Matrix (Fin n) (Fin n) ℂ}, pad r = pad q ↔ r = q := fun {r} =>
    ⟨fun h => by rw [← submatrix_pad r, h, submatrix_pad], fun h => h ▸ rfl⟩
  simp only [projectorSet, mem_ofPred_eq, h1, h2, h3, hinj]

/-- A self-adjoint matrix with vanishing last column is padded. -/
theorem eq_pad {q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (h : qᴴ = q)
    (hcol : ∀ a, q a (Fin.last n) = 0) : q = pad (q.submatrix Fin.castSucc Fin.castSucc) := by
  ext a b
  induction b using Fin.lastCases with
  | last => simp [hcol]
  | cast b =>
    induction a using Fin.lastCases with
    | last =>
      rw [pad_last_left, ← h, Matrix.conjTranspose_apply, hcol, star_zero]
    | cast a => simp

/-- The part with vanishing last column is constructible. -/
theorem isConstructible_lastCol (n c k : ℕ) :
    IsConstructible {x ∈ kernelFamily (n + 1) c k | lastCol x = 0} := by
  have h := (isAlgebraic_kernelFamily (n + 1) c k).inter
    (isAlgebraic_setOf_isRationalOn (φ := fun a x => lastCol (n := n) (k := k) x a)
      fun a => isRationalOn_familyMatrix _ _ _)
  convert h.isConstructible using 1
  ext x
  simp [funext_iff]

/-- The families whose matrix kills the last coordinate vector are those on one coordinate less
with `k` further coordinates. -/
theorem chi_lastCol_eq_zero (n c k : ℕ) :
    chi {x ∈ kernelFamily (n + 1) c k | lastCol x = 0} =
      chi (coordProd (kernelFamily n c k) (univ : Set (Fin k × Unit × Bool → ℝ))) := by
  let f : (familyIndex (n + 1) k → ℝ) → familyIndex n k ⊕ (Fin k × Unit × Bool) → ℝ := fun x =>
    Sum.elim (ofPair ((familyMatrix x).submatrix Fin.castSucc Fin.castSucc)
      fun i a => familyVec x i a.castSucc) fun t => x (Sum.inr t.1, Fin.last n, t.2.2)
  let g : (familyIndex n k ⊕ (Fin k × Unit × Bool) → ℝ) → familyIndex (n + 1) k → ℝ := fun z =>
    ofPair (pad (familyMatrix (z ∘ Sum.inl))) fun i =>
      Fin.snoc (familyVec (z ∘ Sum.inl) i) (toMatrix (z ∘ Sum.inr) i ())
  refine chi_eq_of_bijOn (isConstructible_lastCol n c k)
    (IsConstructible.coordProd (isAlgebraic_kernelFamily n c k).isConstructible
      isConstructible_univ) f g ?_ ?_ ⟨?_, ?_⟩ ?_ ?_
  · classical
    refine isRegularOn_of_polynomial (fun t => MvPolynomial.X (Sum.elim
      (fun u => (Sum.map Fin.castSucc id u.1, u.2.1.castSucc, u.2.2))
      (fun u => (Sum.inr u.1, Fin.last n, u.2.2)) t)) fun x _ t => ?_
    rcases t with ⟨(a | i), b, e⟩ | ⟨i, u, e⟩ <;> cases e <;>
      simp [f, ofPair, familyMatrix, familyVec, toMatrix]
  · refine isRegularOn_of_isRationalOn fun s b => ?_
    have hl : ∀ (s : Fin n ⊕ Fin k) (b : Fin n), IsRationalOn
        (fun z : familyIndex n k ⊕ (Fin k × Unit × Bool) → ℝ => toMatrix (z ∘ Sum.inl) s b)
        (coordProd (kernelFamily n c k) univ) := fun s b =>
      IsRationalOn.coord _ (Sum.inl (s, b, false)) (Sum.inl (s, b, true))
    rcases s with a | i
    · show IsRationalOn (fun z => familyMatrix (g z) a b) _
      simp only [g, familyMatrix_ofPair]
      induction a using Fin.lastCases with
      | last => simpa using IsRationalOn.const 0 _
      | cast a =>
        induction b using Fin.lastCases with
        | last => simpa using IsRationalOn.const 0 _
        | cast b =>
          simp only [pad_castSucc]
          exact hl (Sum.inl a) b
    · show IsRationalOn (fun z => familyVec (g z) i b) _
      simp only [g, familyVec_ofPair]
      induction b using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        exact IsRationalOn.coord _ (Sum.inr (i, (), false)) (Sum.inr (i, (), true))
      | cast b =>
        simp only [Fin.snoc_castSucc]
        exact hl (Sum.inr i) b
  · rintro x ⟨⟨hx, -⟩, hcol⟩
    refine family_ext ?_ fun i => ?_
    · simpa [g, f, Function.comp_def] using (eq_pad hx.2.1 (congrFun hcol)).symm
    · funext b
      induction b using Fin.lastCases <;>
        simp [g, f, Function.comp_def, familyVec, toMatrix, ofPair]
  · intro z _
    funext t
    rcases t with ⟨(a | i), b, e⟩ | ⟨i, u, e⟩ <;> cases e <;>
      simp [f, g, ofPair, familyMatrix, familyVec, toMatrix, Function.comp_def]
  · rintro x ⟨⟨hx, hv⟩, hcol⟩
    have he := eq_pad hx.2.1 (congrFun hcol)
    refine ⟨?_, mem_univ _⟩
    show ofPair _ _ ∈ kernelFamily n c k
    refine ⟨?_, fun i => ?_⟩
    · rw [familyMatrix_ofPair, ← pad_mem_projectorSet, ← he]
      exact hx
    · rw [familyMatrix_ofPair, familyVec_ofPair]
      have := hv i
      rw [he, pad_mulVec] at this
      exact funext fun a => by simpa using congrFun this a.castSucc
  · rintro z ⟨⟨hq, hv⟩, -⟩
    refine ⟨⟨?_, fun i => ?_⟩, funext fun a => ?_⟩
    · simp only [g, familyMatrix_ofPair]
      exact pad_mem_projectorSet.2 hq
    · simp only [g, familyMatrix_ofPair, familyVec_ofPair, pad_mulVec, Fin.snoc_castSucc, hv i]
      ext a
      induction a using Fin.lastCases <;> simp
    · simp [g, lastCol]

/-- The facts about a family whose matrix does not kill the last coordinate vector. -/
theorem lastCol_spec {x : familyIndex (n + 1) k → ℝ} (hx : x ∈ kernelFamily (n + 1) c k)
    (hcol : lastCol x ≠ 0) :
    familyMatrix x *ᵥ lastCol x = lastCol x ∧ lastCol x (Fin.last n) ≠ 0 ∧
      star (lastCol x) ⬝ᵥ lastCol x = lastCol x (Fin.last n) ∧
      ∀ i, star (lastCol x) ⬝ᵥ familyVec x i = 0 := by
  obtain ⟨⟨h, h', -⟩, hv⟩ := hx
  have hrow : ∀ b, star (lastCol x b) = familyMatrix x (Fin.last n) b := fun b =>
    congrFun (congrFun h' (Fin.last n)) b
  have hd : star (lastCol x) ⬝ᵥ lastCol x = lastCol x (Fin.last n) := by
    conv_rhs => rw [lastCol, ← h, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun b _ => by rw [Pi.star_apply, hrow]; rfl
  refine ⟨funext fun a => ?_, fun h0 => hcol (dotProduct_star_self_eq_zero.1 (hd.trans h0)), hd,
    fun i => ?_⟩
  · exact congrFun (congrFun h a) (Fin.last n)
  · rw [← show (familyMatrix x *ᵥ familyVec x i) (Fin.last n) = 0 by rw [hv i]; rfl]
    exact Finset.sum_congr rfl fun b _ => by rw [Pi.star_apply, hrow]

/-- The entries of the projector on a rational line are rational. -/
theorem isRationalOn_rankOne {σ : Type} {X : Set (σ → ℝ)} {m : ℕ} {w : (σ → ℝ) → Fin m → ℂ}
    (hw : ∀ a, IsRationalOn (fun x => w x a) X) (h0 : ∀ x ∈ X, w x ≠ 0) (a b : Fin m) :
    IsRationalOn (fun x => rankOne (w x) a b) X := by
  have hd : IsRationalOn (fun x => star (w x) ⬝ᵥ w x) X := by
    simp only [dotProduct, Pi.star_apply, ← starRingEnd_apply]
    exact IsRationalOn.sum _ fun i _ => (hw i).conj.mul (hw i)
  simp only [rankOne, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, ← starRingEnd_apply]
  exact (hd.inv fun x hx h => h0 x hx (dotProduct_star_self_eq_zero.1 h)).mul
    ((hw a).mul (hw b).conj)

/-- The families whose matrix does not kill the last coordinate vector have one vector more and
trace one less on one coordinate less. -/
theorem chi_lastCol_ne_zero (n c k : ℕ) :
    chi (kernelFamily (n + 1) (c + 1) k \ {x ∈ kernelFamily (n + 1) (c + 1) k | lastCol x = 0}) =
      chi (kernelFamily n c (k + 1)) := by
  set X := kernelFamily (n + 1) (c + 1) k \
    {x ∈ kernelFamily (n + 1) (c + 1) k | lastCol x = 0}
  have hX : ∀ x ∈ X, x ∈ kernelFamily (n + 1) (c + 1) k ∧ lastCol x ≠ 0 := fun x hx =>
    ⟨hx.1, fun h => hx.2 ⟨hx.1, h⟩⟩
  let f : (familyIndex (n + 1) k → ℝ) → familyIndex n (k + 1) → ℝ := fun x =>
    ofPair ((familyMatrix x - rankOne (lastCol x)).submatrix Fin.castSucc Fin.castSucc)
      (Fin.cons (fun a => (lastCol x (Fin.last n))⁻¹ * lastCol x a.castSucc)
        fun i a => familyVec x i a.castSucc)
  let w : (familyIndex n (k + 1) → ℝ) → Fin (n + 1) → ℂ := fun y =>
    Fin.snoc (familyVec y 0) 1
  let g : (familyIndex n (k + 1) → ℝ) → familyIndex (n + 1) k → ℝ := fun y =>
    ofPair (pad (familyMatrix y) + rankOne (w y))
      fun i => Fin.snoc (familyVec y i.succ) (-(star (familyVec y 0) ⬝ᵥ familyVec y i.succ))
  have hw : ∀ y, w y ≠ 0 := fun y h => by simpa [w] using congrFun h (Fin.last n)
  have hwdot : ∀ (y : familyIndex n (k + 1) → ℝ) (v : Fin (n + 1) → ℂ),
      star (w y) ⬝ᵥ v = star (familyVec y 0) ⬝ᵥ (fun a => v a.castSucc) + v (Fin.last n) :=
    fun y v => by simp [w, dotProduct, Fin.sum_univ_castSucc]
  have hwe : ∀ (y : familyIndex n (k + 1) → ℝ) a, (pad (familyMatrix y) + rankOne (w y)) a
      (Fin.last n) = (star (w y) ⬝ᵥ w y)⁻¹ * w y a := fun y a => by
    simp [rankOne, vecMulVec_apply, w]
  have hpad : ∀ y ∈ kernelFamily n c (k + 1), pad (familyMatrix y) *ᵥ w y = 0 := by
    intro y hy
    rw [pad_mulVec]
    simp only [w, Fin.snoc_castSucc]
    rw [hy.2 0]
    ext a
    induction a using Fin.lastCases <;> simp
  -- the matrix less the line of its last column kills the last coordinate vector
  have hsub : ∀ x ∈ X, familyMatrix x - rankOne (lastCol x) ∈ projectorSet (n + 1) c ∧
      (familyMatrix x - rankOne (lastCol x)) *ᵥ lastCol x = 0 ∧
      familyMatrix x - rankOne (lastCol x) =
        pad ((familyMatrix x - rankOne (lastCol x)).submatrix Fin.castSucc Fin.castSucc) := by
    intro x hx
    obtain ⟨hk, hne⟩ := hX x hx
    obtain ⟨hqb, hd, hdd, -⟩ := lastCol_spec hk hne
    obtain ⟨hp, hp0⟩ := sub_rankOne_mem_projectorSet hk.1 hqb hne
    refine ⟨hp, hp0, eq_pad hp.2.1 fun a => ?_⟩
    have hreal : star (lastCol x (Fin.last n)) = lastCol x (Fin.last n) := by
      rw [← hdd, star_star_dotProduct_self]
    simp only [Matrix.sub_apply, rankOne, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
      smul_eq_mul, hdd, hreal]
    rw [mul_comm (lastCol x a), ← mul_assoc, inv_mul_cancel₀ hd, one_mul]
    exact sub_self _
  refine chi_eq_of_bijOn
    ((isAlgebraic_kernelFamily (n + 1) (c + 1) k).isConstructible.diff
      (isConstructible_lastCol n (c + 1) k))
    (isAlgebraic_kernelFamily n c (k + 1)).isConstructible f g ?_ ?_ ⟨?_, ?_⟩ ?_ ?_
  · refine isRegularOn_of_isRationalOn fun s b => ?_
    have hcol : ∀ a, IsRationalOn (fun x => lastCol (n := n) (k := k) x a) X := fun a =>
      isRationalOn_familyMatrix _ _ _
    rcases s with a | i
    · show IsRationalOn (fun x => familyMatrix (f x) a b) X
      simp only [f, familyMatrix_ofPair, Matrix.submatrix_apply, Matrix.sub_apply]
      exact (isRationalOn_familyMatrix _ _ _).sub
        (isRationalOn_rankOne hcol (fun x hx => (hX x hx).2) _ _)
    · show IsRationalOn (fun x => familyVec (f x) i b) X
      simp only [f, familyVec_ofPair]
      induction i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        exact ((hcol _).inv fun x hx => (lastCol_spec (hX x hx).1 (hX x hx).2).2.1).mul (hcol _)
      | succ i =>
        simp only [Fin.cons_succ]
        exact isRationalOn_familyVec _ _ _
  · refine isRegularOn_of_isRationalOn fun s b => ?_
    have hwr : ∀ a, IsRationalOn (fun y => w y a) (kernelFamily n c (k + 1)) := fun a => by
      induction a using Fin.lastCases with
      | last => simpa [w] using IsRationalOn.const 1 _
      | cast a => simpa [w] using isRationalOn_familyVec _ 0 a
    rcases s with a | i
    · show IsRationalOn (fun y => familyMatrix (g y) a b) _
      simp only [g, familyMatrix_ofPair, Matrix.add_apply]
      refine IsRationalOn.add ?_ (isRationalOn_rankOne hwr (fun y _ => hw y) a b)
      induction a using Fin.lastCases with
      | last => simpa using IsRationalOn.const 0 _
      | cast a =>
        induction b using Fin.lastCases with
        | last => simpa using IsRationalOn.const 0 _
        | cast b => simpa using isRationalOn_familyMatrix _ a b
    · show IsRationalOn (fun y => familyVec (g y) i b) _
      simp only [g, familyVec_ofPair]
      induction b using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, dotProduct, Pi.star_apply, ← starRingEnd_apply]
        exact ((IsRationalOn.const (-1) _).mul (IsRationalOn.sum Finset.univ fun a _ =>
          (isRationalOn_familyVec _ 0 a).conj.mul (isRationalOn_familyVec _ i.succ a))).congr
            fun y _ => by simp
      | cast b => simpa using isRationalOn_familyVec _ i.succ b
  · intro x hx
    obtain ⟨hk, hne⟩ := hX x hx
    obtain ⟨hqb, hd, hdd, hvb⟩ := lastCol_spec hk hne
    have hwf : w (f x) = (lastCol x (Fin.last n))⁻¹ • lastCol x := by
      ext a
      induction a using Fin.lastCases <;> simp [w, f, hd]
    refine family_ext ?_ fun i => ?_
    · simp only [g, familyMatrix_ofPair, hwf, rankOne_smul (inv_ne_zero hd)]
      simp only [f, familyMatrix_ofPair]
      rw [← (hsub x hx).2.2, sub_add_cancel]
    · have h0 : star (w (f x)) ⬝ᵥ familyVec x i = 0 := by
        rw [hwf, star_smul, smul_dotProduct, hvb i, smul_zero]
      rw [hwdot] at h0
      ext a
      induction a using Fin.lastCases with
      | last =>
        simp only [g, familyVec_ofPair, Fin.snoc_last]
        rw [eq_neg_of_add_eq_zero_right h0]
        simp [f]
      | cast a => simp [g, f]
  · intro y hy
    have hr : star (w y) ⬝ᵥ w y ≠ 0 := fun h => hw y (dotProduct_star_self_eq_zero.1 h)
    have hcol : lastCol (g y) = (star (w y) ⬝ᵥ w y)⁻¹ • w y := by
      ext a
      simp only [lastCol, g, familyMatrix_ofPair, Pi.smul_apply, smul_eq_mul]
      exact hwe y a
    refine family_ext ?_ fun i => ?_
    · simp only [f, familyMatrix_ofPair, hcol, rankOne_smul (inv_ne_zero hr)]
      simp only [g, familyMatrix_ofPair, add_sub_cancel_right, submatrix_pad]
    · ext a
      induction i using Fin.cases with
      | zero => simp [f, hcol, w, hr]
      | succ i => simp [f, g]
  · intro x hx
    obtain ⟨hk, hne⟩ := hX x hx
    obtain ⟨hqb, hd, hdd, hvb⟩ := lastCol_spec hk hne
    obtain ⟨hp, hp0, he⟩ := hsub x hx
    refine ⟨?_, fun i => ?_⟩
    · rw [show familyMatrix (f x) = (familyMatrix x - rankOne (lastCol x)).submatrix
        Fin.castSucc Fin.castSucc from familyMatrix_ofPair _ _, ← pad_mem_projectorSet, ← he]
      exact hp
    · have key : ∀ v, (familyMatrix x - rankOne (lastCol x)) *ᵥ v = 0 →
          (familyMatrix x - rankOne (lastCol x)).submatrix Fin.castSucc Fin.castSucc *ᵥ
            (fun a => v a.castSucc) = 0 := fun v hv => by
        rw [he, pad_mulVec] at hv
        exact funext fun a => by simpa using congrFun hv a.castSucc
      simp only [f, familyMatrix_ofPair, familyVec_ofPair]
      induction i using Fin.cases with
      | zero =>
        simpa using key ((lastCol x (Fin.last n))⁻¹ • lastCol x)
          (by rw [mulVec_smul, hp0, smul_zero])
      | succ i =>
        simpa using key (familyVec x i) (by
          rw [sub_mulVec, hk.2 i, rankOne_mulVec, hvb i, mul_zero, zero_smul, sub_zero])
  · intro y hy
    have hr : star (w y) ⬝ᵥ w y ≠ 0 := fun h => hw y (dotProduct_star_self_eq_zero.1 h)
    obtain ⟨hp, -⟩ := add_rankOne_mem_projectorSet (pad_mem_projectorSet.2 hy.1) (hpad y hy) (hw y)
    refine ⟨⟨by simpa [g] using hp, fun i => ?_⟩, fun h => ?_⟩
    · simp only [g, familyMatrix_ofPair, familyVec_ofPair, add_mulVec, pad_mulVec, rankOne_mulVec,
        hwdot, Fin.snoc_castSucc, Fin.snoc_last, add_neg_cancel, mul_zero, zero_smul, add_zero,
        hy.2 i.succ]
      ext a
      induction a using Fin.lastCases <;> simp
    · have h0 := congrFun h.2 (Fin.last n)
      simp only [lastCol, g, familyMatrix_ofPair, hwe, Pi.zero_apply, mul_eq_zero, inv_eq_zero,
        hr, false_or] at h0
      simp [w] at h0

/-- **Euler characteristics of projectors with vectors in their kernels.** -/
theorem chi_kernelFamily (n c k : ℕ) : chi (kernelFamily n c k) = (n.choose c : ℤ) := by
  induction n generalizing c k with
  | zero =>
    rcases c with _ | c
    · rw [show kernelFamily 0 0 k = univ from eq_univ_of_forall fun x =>
        ⟨⟨Subsingleton.elim _ _, Subsingleton.elim _ _, by simp [Matrix.trace]⟩,
          fun _ => Subsingleton.elim _ _⟩, chi_univ]
      simp
    · rw [eq_empty_of_forall_notMem (s := kernelFamily 0 (c + 1) k) fun x hx => ?_, chi_empty]
      · simp
      · exact Nat.cast_add_one_ne_zero c (by simpa [Matrix.trace] using hx.1.2.2.symm)
  | succ n ih =>
    set K := kernelFamily (n + 1) c k with hK
    set A := {x ∈ K | lastCol x = 0} with hA
    have hKc := (isAlgebraic_kernelFamily (n + 1) c k).isConstructible
    have hAc := isConstructible_lastCol n c k
    have hsplit : chi K = chi A + chi (K \ A) := by
      have h := chi_union_add_inter hAc (hKc.diff hAc)
      rwa [union_sdiff_cancel (sep_subset _ _), inter_sdiff_self, chi_empty,
        add_zero] at h
    have hfirst : chi A = (n.choose c : ℤ) := by
      rw [hA, hK, chi_lastCol_eq_zero, chi_coordProd
        (isAlgebraic_kernelFamily n c k).isConstructible isConstructible_univ, ih, chi_univ]
      simp [mul_comm k 2, pow_mul (-1 : ℤ) 2]
    rcases c with _ | c
    · have hKA : K ⊆ A := fun x hx => by
        rw [hA]
        refine ⟨hx, ?_⟩
        obtain ⟨⟨h, h', ht⟩, -⟩ := hx
        have h0 : ((familyMatrix x)ᴴ * familyMatrix x).trace = 0 := by
          rw [h', h]
          simpa using ht
        ext a
        simp [lastCol, Matrix.trace_conjTranspose_mul_self_eq_zero_iff.1 h0]
      rw [hsplit, hfirst, sdiff_eq_empty.2 hKA, chi_empty]
      simp
    · rw [hsplit, hfirst, hA, hK, chi_lastCol_ne_zero, ih, Nat.choose_succ_succ]
      push_cast
      ring

/-- **The compactly supported Euler characteristic of a Grassmannian.** -/
theorem chi_grassmannianSet (n c : ℕ) : chi (grassmannianSet n c) = (n.choose c : ℤ) := by
  rw [← chi_kernelFamily n c 0]
  refine chi_eq_of_bijOn (isAlgebraic_grassmannianSet n c).isConstructible
    (isAlgebraic_kernelFamily n c 0).isConstructible
    (fun x t => Sum.elim (fun a => x (a, t.2)) finZeroElim t.1)
    (fun y t => y (Sum.inl t.1, t.2))
    (isRegularOn_of_polynomial
      (fun t => MvPolynomial.X (Sum.elim (fun a => (a, t.2)) finZeroElim t.1)) ?_)
    (isRegularOn_of_polynomial (fun t => MvPolynomial.X (Sum.inl t.1, t.2)) ?_)
    ⟨fun x _ => rfl, ?_⟩ (fun x hx => ⟨hx, fun i => i.elim0⟩) (fun y hy => hy.1)
  · rintro x - ⟨s, t⟩
    rcases s with a | i
    exacts [by simp, i.elim0]
  · intro y _ t
    simp
  · rintro y - 
    funext ⟨s, t⟩
    rcases s with a | i
    exacts [rfl, i.elim0]

end SkeinStructure.Constructible
