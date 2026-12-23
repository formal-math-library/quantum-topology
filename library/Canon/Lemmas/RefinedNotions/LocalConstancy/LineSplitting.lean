/-
Smooth splittings of the leading coefficients of an elliptic complex on the line.
-/
import Canon.Lemmas.FieldTheory.BV.EllipticRetraction.ChartComplex
import Canon.Lemmas.FloerAnalysis.CR.MatrixSmooth
import Canon.Lemmas.RefinedNotions.LocalConstancy.LineForm

/-!
# Splittings of the symbols on the line

An exact sequence of matrices `S` with `S S = 0` on the range of an orthogonal projector `P` is
split by `Sᵀ (S Sᵀ + Sᵀ S + 1 - P)⁻¹`, which depends smoothly on `S` and `P`.  So the leading
coefficients of an elliptic complex on the line have a smooth contraction.

## Main results

* `BVTheory.mul_splitting_add`: the splitting of an exact sequence.
* `BVTheory.IsEllipticComplex.exists_line_splitting`: the leading coefficients on the line.
-/

open scoped Manifold ContDiff Nat Matrix
open Set

noncomputable section

namespace BVTheory

section Matrix

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- The Laplacian of a sequence of matrices on the range of `P`, and `1` on the complement. -/
def splittingLaplacian (P S : Matrix N N ℝ) : Matrix N N ℝ := S * Sᵀ + Sᵀ * S + (1 - P)

/-- The splitting of an exact sequence of matrices on the range of `P`. -/
def splitting (P S : Matrix N N ℝ) : Matrix N N ℝ := Sᵀ * (splittingLaplacian P S)⁻¹

variable {P S : Matrix N N ℝ}

/-- The Laplacian of an exact sequence is invertible. -/
theorem isUnit_det_splittingLaplacian (hPP : P * P = P) (hPt : Pᵀ = P)
    (hex : ∀ v, P *ᵥ v = v → S *ᵥ v = 0 → ∃ w, S *ᵥ w = v) :
    IsUnit (splittingLaplacian P S).det := by
  refine isUnit_iff_ne_zero.2 fun hdet => ?_
  obtain ⟨v, hv, h0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have hsq : ∀ B : Matrix N N ℝ, v ⬝ᵥ ((Bᵀ * B) *ᵥ v) = (B *ᵥ v) ⬝ᵥ (B *ᵥ v) := fun B => by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  have h1P : (1 - P)ᵀ * (1 - P) = 1 - P := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, hPt, sub_mul, mul_sub, mul_sub, hPP]
    simp
  have hsum : (Sᵀ *ᵥ v) ⬝ᵥ (Sᵀ *ᵥ v) + (S *ᵥ v) ⬝ᵥ (S *ᵥ v) +
      ((1 - P) *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v) = 0 := by
    rw [← hsq, ← hsq, ← hsq, h1P, Matrix.transpose_transpose, ← dotProduct_add, ← dotProduct_add,
      ← Matrix.add_mulVec, ← Matrix.add_mulVec]
    exact (congrArg (v ⬝ᵥ ·) h0).trans (dotProduct_zero v)
  have hnn : ∀ w : N → ℝ, 0 ≤ w ⬝ᵥ w := fun w => Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hn1 := hnn (Sᵀ *ᵥ v)
  have hn2 := hnn (S *ᵥ v)
  have hn3 := hnn ((1 - P) *ᵥ v)
  have h1 : Sᵀ *ᵥ v = 0 := dotProduct_self_eq_zero.1 (by linarith)
  have h2 : S *ᵥ v = 0 := dotProduct_self_eq_zero.1 (by linarith)
  have h3 : (1 - P) *ᵥ v = 0 := dotProduct_self_eq_zero.1 (by linarith)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at h3
  obtain ⟨w, rfl⟩ := hex v h3.symm h2
  refine hv (dotProduct_self_eq_zero.1 ?_)
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h1, zero_dotProduct]

/-- A matrix that commutes with an invertible one commutes with its inverse. -/
theorem mul_nonsing_inv_comm {A L : Matrix N N ℝ} (hL : IsUnit L.det) (h : A * L = L * A) :
    A * L⁻¹ = L⁻¹ * A := by
  calc A * L⁻¹ = L⁻¹ * (L * A) * L⁻¹ := by
        rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hL, Matrix.one_mul]
    _ = L⁻¹ * A := by
        rw [← h, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hL, Matrix.mul_one]

/-- **The splitting of an exact sequence of matrices** on the range of a projector. -/
theorem mul_splitting_add (hPP : P * P = P) (hPt : Pᵀ = P) (hPS : P * S = S) (hSP : S * P = S)
    (hSS : S * S = 0) (hex : ∀ v, P *ᵥ v = v → S *ᵥ v = 0 → ∃ w, S *ᵥ w = v) :
    S * splitting P S + splitting P S * S = P := by
  have hL := isUnit_det_splittingLaplacian hPP hPt hex
  have h1S : (1 - P) * S = 0 := by rw [sub_mul, hPS, one_mul, sub_self]
  have h1St : (1 - P) * Sᵀ = 0 := by
    have hPSt : P * Sᵀ = Sᵀ := by rw [← hPt, ← Matrix.transpose_mul, hSP]
    rw [sub_mul, one_mul, hPSt, sub_self]
  have hS1 : S * (1 - P) = 0 := by rw [mul_sub, hSP, mul_one, sub_self]
  have h11 : (1 - P) * (1 - P) = 1 - P := by rw [sub_mul, mul_sub, mul_sub, hPP]; simp
  have hSL : S * splittingLaplacian P S = splittingLaplacian P S * S := by
    simp only [splittingLaplacian, mul_add, add_mul, hS1, h1S, ← Matrix.mul_assoc, hSS, zero_mul]
    simp only [Matrix.mul_assoc, hSS, mul_zero, zero_add, add_zero]
  have h1L : (1 - P) * splittingLaplacian P S = 1 - P := by
    simp only [splittingLaplacian, mul_add, ← Matrix.mul_assoc, h1S, h1St, zero_mul, h11, zero_add]
  have e : S * splitting P S + splitting P S * S =
      (splittingLaplacian P S - (1 - P)) * (splittingLaplacian P S)⁻¹ := by
    rw [splitting, Matrix.mul_assoc Sᵀ, ← mul_nonsing_inv_comm hL hSL, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← add_mul, splittingLaplacian, add_sub_cancel_right]
  rw [e, sub_mul, Matrix.mul_nonsing_inv _ hL]
  nth_rewrite 1 [← h1L]
  rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hL, Matrix.mul_one, sub_sub_cancel]

/-- The splitting of a sequence that takes one projection to another goes back. -/
theorem mul_splitting_comm (hPP : P * P = P) (hPt : Pᵀ = P)
    (hex : ∀ v, P *ᵥ v = v → S *ᵥ v = 0 → ∃ w, S *ᵥ w = v) {D : ℤ → Matrix N N ℝ}
    (hDt : ∀ p, (D p)ᵀ = D p) (hPD : ∀ p, P * D p = D p * P) (hSD : ∀ p, D (p + 1) * S = S * D p)
    (p : ℤ) : D p * splitting P S = splitting P S * D (p + 1) := by
  have hL := isUnit_det_splittingLaplacian hPP hPt hex
  have hDS : ∀ q, D q * Sᵀ = Sᵀ * D (q + 1) := fun q => by
    rw [← hDt q, ← hDt (q + 1), ← Matrix.transpose_mul, ← Matrix.transpose_mul, hSD]
  have hDL : ∀ q, D (q + 1) * splittingLaplacian P S = splittingLaplacian P S * D (q + 1) := by
    intro q
    have h1 : D (q + 1) * S * Sᵀ = S * Sᵀ * D (q + 1) := by
      rw [hSD, Matrix.mul_assoc, hDS, ← Matrix.mul_assoc]
    have h2 : D (q + 1) * Sᵀ * S = Sᵀ * S * D (q + 1) := by
      rw [hDS, Matrix.mul_assoc, hSD, ← Matrix.mul_assoc]
    simp only [splittingLaplacian, mul_add, add_mul, mul_sub, sub_mul, ← Matrix.mul_assoc, h1, h2,
      hPD, mul_one, one_mul]
  rw [splitting, ← Matrix.mul_assoc, hDS, Matrix.mul_assoc, mul_nonsing_inv_comm hL (hDL p),
    ← Matrix.mul_assoc]

/-- The splitting of a smooth family is smooth. -/
theorem contDiff_splitting {P S : ℝ → Matrix N N ℝ} (hP : ∀ a b, ContDiff ℝ ∞ fun t => P t a b)
    (hS : ∀ a b, ContDiff ℝ ∞ fun t => S t a b)
    (hL : ∀ t, IsUnit (splittingLaplacian (P t) (S t)).det) (a b : N) :
    ContDiff ℝ ∞ fun t => splitting (P t) (S t) a b := by
  have hmul : ∀ {B C : ℝ → Matrix N N ℝ}, (∀ a b, ContDiff ℝ ∞ fun t => B t a b) →
      (∀ a b, ContDiff ℝ ∞ fun t => C t a b) → ∀ a b, ContDiff ℝ ∞ fun t => (B t * C t) a b :=
    fun hB hC a b => ContDiff.sum fun c _ => (hB a c).mul (hC c b)
  have hlap : ∀ a b, ContDiff ℝ ∞ fun t => splittingLaplacian (P t) (S t) a b := fun a b =>
    ((hmul hS (fun a b => hS b a) a b).add (hmul (fun a b => hS b a) hS a b)).add
      (contDiff_const.sub (hP a b))
  exact hmul (fun a b => hS b a)
    (FloerAnalysis.CR.contDiff_matrix_inv hlap fun t => (hL t).ne_zero) a b

end Matrix

/-- The derivatives at `t` of a smooth map times a power of the distance to `t`, up to the order
of the power. -/
theorem iteratedDeriv_sub_pow_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (t : ℝ)
    {m k : ℕ} (hk : k ≤ m) {g : ℝ → V} (hg : ContDiff ℝ ∞ g) :
    iteratedDeriv k (fun s => (s - t) ^ m • g s) t = if k = m then (m ! : ℝ) • g t else 0 := by
  induction m generalizing k g with
  | zero =>
    obtain rfl := Nat.le_zero.1 hk
    simp
  | succ m ih =>
    rcases k with _ | k
    · simp
    · have hg' : ContDiff ℝ ∞ (deriv g) := hg.deriv'
      have e : deriv (fun s => (s - t) ^ (m + 1) • g s) =
          fun s => (s - t) ^ m • (((m + 1 : ℕ) : ℝ) • g s + (s - t) • deriv g s) := by
        funext s
        have h := (((hasDerivAt_id s).sub_const t).pow (m + 1)).smul
          ((hg.differentiable (by simp)) s).hasDerivAt
        refine h.deriv.trans ?_
        simp only [Pi.pow_apply, id_eq, Nat.add_sub_cancel, mul_one]
        module
      rw [iteratedDeriv_succ', e, ih (g := fun s => ((m + 1 : ℕ) : ℝ) • g s + (s - t) • deriv g s)
        (Nat.le_of_succ_le_succ hk)
        ((contDiff_const.smul hg).add ((contDiff_id.sub contDiff_const).smul hg'))]
      simp only [Nat.succ_inj]
      split_ifs
      · simp [Nat.factorial_succ, smul_smul, mul_comm]
      · rfl

/-- **The leading coefficients of an elliptic complex on the line have a smooth contraction.** -/
theorem IsEllipticComplex.exists_line_splitting {E : FieldBundle 1 (EuclideanSpace ℝ (Fin 1))}
    {Q : FieldOp E} (hQ : IsEllipticComplex Q) :
    ∃ (r : ℤ → ℕ) (A : ℤ → ℕ → ℝ → Matrix (Fin E.size) (Fin E.size) ℝ)
      (τ : ℝ → Matrix (Fin E.size) (Fin E.size) ℝ),
      (∀ p k a b, ContDiff ℝ ∞ fun t => A p k t a b) ∧ (∀ a b, ContDiff ℝ ∞ fun t => τ t a b) ∧
      (∀ p u, ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞ u → ∀ t : ℝ,
        Q.onDegree p u (EuclideanSpace.single 0 t) = ∑ k ∈ Finset.range (r p + 1),
          A p k t *ᵥ iteratedDeriv k (fun s => u (EuclideanSpace.single 0 s)) t) ∧
      (∀ t a b, E.degree b ≠ E.degree a + 1 → τ t a b = 0) ∧
      ∀ t, (∑ p ∈ Finset.univ.image E.degree, A p (r p) t) * τ t +
        τ t * (∑ p ∈ Finset.univ.image E.degree, A p (r p) t) =
          E.proj (EuclideanSpace.single 0 t) := by
  obtain ⟨r, A, hA, hform, hexact⟩ := hQ.exists_line_form
  have hι : ContDiff ℝ ∞ fun t : ℝ => EuclideanSpace.single (0 : Fin 1) t :=
    contDiff_euclidean.2 fun i => by
      simp only [Fin.fin_one_eq_zero i, PiLp.single_apply, if_true]
      exact contDiff_id
  have hyι : ∀ y : EuclideanSpace ℝ (Fin 1), EuclideanSpace.single 0 (y 0) = y := fun y => by
    ext i
    simp [Fin.fin_one_eq_zero i]
  have hy : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 1) => y 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hsm : ∀ (m : ℕ) (t : ℝ) {g : ℝ → Fin E.size → ℝ}, ContDiff ℝ ∞ g →
      ContMDiff (𝓡 1) 𝓘(ℝ, Fin E.size → ℝ) ∞
        fun y : EuclideanSpace ℝ (Fin 1) => (y 0 - t) ^ m • g (y 0) := fun m t g hg =>
    (((hy.sub contDiff_const).pow m).smul (hg.comp hy)).contMDiff
  have hlead : ∀ (p : ℤ) (t : ℝ) {g : ℝ → Fin E.size → ℝ}, ContDiff ℝ ∞ g →
      Q.onDegree p (fun y => (y 0 - t) ^ r p • g (y 0)) (EuclideanSpace.single 0 t) =
        ((r p) ! : ℝ) • A p (r p) t *ᵥ g t := fun p t g hg => by
    rw [hform p _ (hsm _ t hg) t, Finset.sum_eq_single (r p)]
    · simp [iteratedDeriv_sub_pow_smul t le_rfl hg, Matrix.mulVec_smul]
    · intro k hk hne
      simp [iteratedDeriv_sub_pow_smul t (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hg, hne]
    · exact fun h => absurd (Finset.self_mem_range_succ _) h
  have hcanc : ∀ (m : ℕ) {v w : Fin E.size → ℝ}, (m ! : ℝ) • v = (m ! : ℝ) • w → v = w :=
    fun m _ _ h => smul_right_injective _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)) h
  have hP : ∀ a b, ContDiff ℝ ∞ fun s : ℝ => E.proj (EuclideanSpace.single 0 s) a b := fun a b =>
    (contMDiff_iff_contDiff.1 (E.contMDiff_proj a b)).comp hι
  have hvec : ∀ {B : ℝ → Matrix (Fin E.size) (Fin E.size) ℝ},
      (∀ a b, ContDiff ℝ ∞ fun t => B t a b) → ∀ v, ContDiff ℝ ∞ fun t => B t *ᵥ v :=
    fun hB v => contDiff_pi.2 fun a => by
      simp only [Matrix.mulVec, dotProduct]
      exact ContDiff.sum fun b _ => (hB a b).mul contDiff_const
  -- values in the fibre of the next degree
  have hPA : ∀ p t v, E.proj (EuclideanSpace.single 0 t) *ᵥ (A p (r p) t *ᵥ v) =
      A p (r p) t *ᵥ v := fun p t v => hcanc (r p) <| by
    rw [← Matrix.mulVec_smul, ← hlead p t contDiff_const,
      hQ.proj_onDegree p (hsm _ t contDiff_const)]
  have hDA : ∀ p t v, degreeMatrix E (p + 1) *ᵥ (A p (r p) t *ᵥ v) = A p (r p) t *ᵥ v :=
    fun p t v => hcanc (r p) <| by
    rw [← Matrix.mulVec_smul, ← hlead p t contDiff_const,
      hQ.degreeMatrix_onDegree p (hsm _ t contDiff_const)]
  -- only the projection to the fibre of its degree counts
  have hAP : ∀ p t v, A p (r p) t *ᵥ (E.proj (EuclideanSpace.single 0 t) *ᵥ
      (degreeMatrix E p *ᵥ v)) = A p (r p) t *ᵥ v := fun p t v => hcanc (r p) <| by
    have hg : ContDiff ℝ ∞ fun s : ℝ =>
        E.proj (EuclideanSpace.single 0 s) *ᵥ (degreeMatrix E p *ᵥ v) :=
      hvec hP _
    rw [← hlead p t hg, ← hlead p t contDiff_const,
      ← hQ.onDegree_proj p (hsm _ t (contDiff_const (c := v)))]
    refine congrFun (congrArg _ (funext fun y => ?_)) _
    simp only [FieldBundle.projectField, Matrix.mulVec_smul, hyι]
  have hAA : ∀ p t v, A (p + 1) (r (p + 1)) t *ᵥ (A p (r p) t *ᵥ v) = 0 := fun p t v => by
    set m := r (p + 1) + r p with hm
    let g : ℝ → Fin E.size → ℝ := fun s => ∑ k ∈ Finset.range (r p + 1),
      ((m.descFactorial k : ℝ) * (s - t) ^ (r p - k)) • A p k s *ᵥ v
    have hg : ContDiff ℝ ∞ g := ContDiff.sum fun k _ =>
      (contDiff_const.mul ((contDiff_id.sub contDiff_const).pow _)).smul (hvec (hA p k) v)
    have hu := hsm m t (contDiff_const (c := v))
    have e : Q.onDegree p (fun y => (y 0 - t) ^ m • v) =
        fun y => (y 0 - t) ^ r (p + 1) • g (y 0) := funext fun y => by
      rw [← hyι y, hform p _ hu, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' : k ≤ r p := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      have e1 : (fun s => ((EuclideanSpace.single (0 : Fin 1) s : EuclideanSpace ℝ (Fin 1)) 0 -
          t) ^ m • v) = fun s => (s - t) ^ m • v := by simp
      rw [e1, iteratedDeriv_comp_sub_const k (fun y : ℝ => y ^ m • v) t]
      show A p k _ *ᵥ iteratedDeriv k (fun y : ℝ => y ^ m • v) (y 0 - t) = _
      rw [iteratedDeriv_smul_const (contDiff_id.pow _).contDiffAt, iteratedDeriv_pow, hyι,
        Matrix.mulVec_smul, smul_smul, show m - k = r (p + 1) + (r p - k) by omega, pow_add,
        mul_left_comm]
    have h0 := congrFun (hQ.onDegree_onDegree p hu) (EuclideanSpace.single 0 t)
    have hgt : g t = (m.descFactorial (r p) : ℝ) • A p (r p) t *ᵥ v := by
      refine (Finset.sum_eq_single (r p) (fun k hk hne => ?_)
        fun h => absurd (Finset.self_mem_range_succ _) h).trans (by simp)
      rw [sub_self, zero_pow (by have := Finset.mem_range.1 hk; omega), mul_zero, zero_smul]
    rw [e, hlead (p + 1) t hg, hgt, Matrix.mulVec_smul, smul_smul] at h0
    refine (smul_eq_zero.1 h0).resolve_left (mul_ne_zero (Nat.cast_ne_zero.2
      (Nat.factorial_ne_zero _)) (Nat.cast_ne_zero.2 fun h => ?_))
    exact absurd (Nat.descFactorial_eq_zero_iff_lt.1 h) (by omega)
  -- the total leading coefficient
  let P : ℝ → Matrix (Fin E.size) (Fin E.size) ℝ := fun t => E.proj (EuclideanSpace.single 0 t)
  let S : ℝ → Matrix (Fin E.size) (Fin E.size) ℝ := fun t => Matrix.of fun a b =>
    A (E.degree b) (r (E.degree b)) t a b
  have hdeg : ∀ (p : ℤ) (v : Fin E.size → ℝ),
      (∀ a, E.degree a ≠ p → v a = 0) ↔ degreeMatrix E p *ᵥ v = v := fun p v =>
    ⟨fun h => funext fun a => by
      rw [degreeMatrix_mulVec]
      split_ifs with ha
      exacts [rfl, (h a ha).symm], fun h a ha => by
      rw [← h, degreeMatrix_mulVec, if_neg ha]⟩
  have hS : ∀ t p v, degreeMatrix E p *ᵥ v = v → S t *ᵥ v = A p (r p) t *ᵥ v := fun t p v hv => by
    funext a
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hb : E.degree b = p
    · simp [S, hb]
    · rw [(hdeg p v).2 hv b hb, mul_zero, mul_zero]
  have hD1 : ∀ b, degreeMatrix E (E.degree b) *ᵥ Pi.single b 1 = Pi.single b 1 := fun b =>
    (hdeg _ _).1 fun a ha => by rw [Pi.single_eq_of_ne]; rintro rfl; exact ha rfl
  have hPD : ∀ t p, P t * degreeMatrix E p = degreeMatrix E p * P t := fun t p =>
    proj_mul_degreeMatrix E _ p
  have hPP : ∀ t, P t * P t = P t := fun t => E.proj_mul_proj _
  have hPt : ∀ t, (P t)ᵀ = P t := fun t => E.proj_transpose _
  have hPS : ∀ t, P t * S t = S t := fun t => Matrix.ext_of_mulVec_single fun b => by
    rw [← Matrix.mulVec_mulVec, hS t _ _ (hD1 b), hPA]
  have hSP : ∀ t, S t * P t = S t := fun t => Matrix.ext_of_mulVec_single fun b => by
    have h : degreeMatrix E (E.degree b) *ᵥ (P t *ᵥ Pi.single b 1) = P t *ᵥ Pi.single b 1 := by
      rw [Matrix.mulVec_mulVec, ← hPD, ← Matrix.mulVec_mulVec, hD1]
    rw [← Matrix.mulVec_mulVec, hS t _ _ h, hS t _ _ (hD1 b), ← hAP _ _ (Pi.single b 1), hD1]
  have hSS : ∀ t, S t * S t = 0 := fun t => Matrix.ext_of_mulVec_single fun b => by
    rw [← Matrix.mulVec_mulVec, hS t _ _ (hD1 b), hS t _ _ (hDA _ _ _), hAA, Matrix.zero_mulVec]
  have hDD : ∀ p q v, degreeMatrix E p *ᵥ (degreeMatrix E q *ᵥ v) =
      if p = q then degreeMatrix E q *ᵥ v else 0 := fun p q v => funext fun a => by
    by_cases h : p = q
    · subst h
      simp only [degreeMatrix_mulVec, if_true]
      split_ifs <;> rfl
    · simp only [degreeMatrix_mulVec, if_neg h, Pi.zero_apply]
      split_ifs with h1 h2
      exacts [absurd (h1.symm.trans h2) h, rfl, rfl]
  have hSD : ∀ t p, degreeMatrix E (p + 1) * S t = S t * degreeMatrix E p := fun t p =>
    Matrix.ext_of_mulVec_single fun b => by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hS t _ _ (hD1 b)]
    by_cases h : p = E.degree b
    · rw [h, hD1, hS t _ _ (hD1 b), hDA]
    · rw [← hDA, hDD, if_neg fun h' => h (add_right_cancel h'), ← hD1 b, hDD, if_neg h,
        Matrix.mulVec_zero]
  have hex : ∀ t v, P t *ᵥ v = v → S t *ᵥ v = 0 → ∃ w, S t *ᵥ w = v := fun t v hv h0 => by
    have hDv : ∀ p, degreeMatrix E p *ᵥ (degreeMatrix E p *ᵥ v) = degreeMatrix E p *ᵥ v :=
      fun p => by rw [hDD, if_pos rfl]
    have hPDv : ∀ p, P t *ᵥ (degreeMatrix E p *ᵥ v) = degreeMatrix E p *ᵥ v := fun p => by
      rw [Matrix.mulVec_mulVec, hPD, ← Matrix.mulVec_mulVec, hv]
    choose w hw using fun p => hexact t p (degreeMatrix E p *ᵥ v) (hPDv p) ((hdeg p _).2 (hDv p))
      (by rw [← hS t p _ (hDv p), Matrix.mulVec_mulVec, ← hSD, ← Matrix.mulVec_mulVec, h0,
        Matrix.mulVec_zero])
    have hw' : ∀ p, S t *ᵥ (degreeMatrix E (p - 1) *ᵥ w p) = degreeMatrix E p *ᵥ v := fun p => by
      have h1 : degreeMatrix E (p - 1) *ᵥ (degreeMatrix E (p - 1) *ᵥ w p) =
        degreeMatrix E (p - 1) *ᵥ w p := by rw [hDD, if_pos rfl]
      rw [hS t _ _ h1, ← hAP, h1, hAP, hw]
    refine ⟨∑ p ∈ Finset.univ.image E.degree, degreeMatrix E (p - 1) *ᵥ w p, ?_⟩
    rw [Matrix.mulVec_sum, Finset.sum_congr rfl fun p _ => hw' p]
    funext a
    simp [degreeMatrix_mulVec]
  have hcomm := fun t => mul_splitting_comm (D := degreeMatrix E) (hPP t) (hPt t) (hex t)
    (fun _ => Matrix.diagonal_transpose _) (hPD t) (hSD t)
  have hsum : ∀ t, ∑ p ∈ Finset.univ.image E.degree, A p (r p) t * degreeMatrix E p = S t :=
    fun t => Matrix.ext fun a b => by
    rw [Matrix.sum_apply, Finset.sum_eq_single (E.degree b)]
    · simp [degreeMatrix, S]
    · exact fun p _ hp => by simp [degreeMatrix, Ne.symm hp]
    · exact fun h => absurd (Finset.mem_image_of_mem _ (Finset.mem_univ b)) h
  refine ⟨r, fun p k t => A p k t * degreeMatrix E p, fun t => splitting (P t) (S t),
    fun p k a b => ?_, contDiff_splitting hP (fun a b => hA _ _ a b) fun t =>
      isUnit_det_splittingLaplacian (hPP t) (hPt t) (hex t), fun p u hu t => ?_,
    fun t a b hab => ?_, fun t => ?_⟩
  · simp only [degreeMatrix, Matrix.mul_diagonal]
    exact (hA p k a b).mul contDiff_const
  · have e : Q.onDegree p u = Q.onDegree p fun y => degreeMatrix E p *ᵥ u y := by
      rw [onDegree_eq, onDegree_eq]
      simp only [hDD, if_true]
    rw [e, hform p _ (contMDiff_degreeMatrix_mulVec p hu)]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hd := (LinearMap.toContinuousLinearMap (Matrix.mulVecLin
      (degreeMatrix E p))).iteratedFDeriv_comp_left (x := t)
      ((contMDiff_iff_contDiff.1 hu).comp hι).contDiffAt (i := k) (by exact_mod_cast le_top)
    rw [← Matrix.mulVec_mulVec]
    exact congrArg (A p k t *ᵥ ·) (congrArg (fun L => L fun _ => (1 : ℝ)) hd)
  · have h := congrFun (congrFun (hcomm t (E.degree a)) a) b
    simpa [degreeMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal, hab] using h
  · rw [hsum]
    exact mul_splitting_add (hPP t) (hPt t) (hPS t) (hSP t) (hSS t) (hex t)

end BVTheory
