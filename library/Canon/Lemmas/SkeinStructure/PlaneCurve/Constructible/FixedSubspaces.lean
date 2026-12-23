/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.ComplexMaps
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Coordinates
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.LinearSection
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Torus
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Weighted
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Fixed points among tuples of subspaces

A torus of rank one moves the coordinates of `ℂⁿ` by weights and so moves tuples of subspaces.
On the tuples for which given rows of the projectors are a frame, the normalised frames are
coordinates on which the torus acts by weights.  So a constructible invariant set of tuples has
the Euler characteristic of its part fixed by the torus, where the projectors are block
diagonal.

## Main results

* `SkeinStructure.Constructible.chi_eq_chi_fixed_tuples`.
-/

open Set Matrix Module.Grassmannian
open scoped ComplexOrder

noncomputable section

namespace SkeinStructure.Constructible

variable {n m : ℕ}

/-- The frame of a projector in the chart `f`: its rows at `f`, made the identity in the columns
at `f`. -/
def chartMatrix (p : Matrix (Fin n) (Fin n) ℂ) (f : Fin m → Fin n) : Matrix (Fin m) (Fin n) ℂ :=
  (p.submatrix f f)⁻¹ * p.submatrix f id

/-- A frame moved by the torus, made the identity in the columns at `f` again. -/
def scaleChart (w : Fin n → ℤ) (t : ℂ) (f : Fin m → Fin n) (A : Matrix (Fin m) (Fin n) ℂ) :
    Matrix (Fin m) (Fin n) ℂ :=
  fun i j => t ^ (w (f i) - w j) * A i j

/-- Hermitian idempotents with the same kernel are equal. -/
theorem eq_of_forall_mulVec_eq_zero_iff {p q : Matrix (Fin n) (Fin n) ℂ} (hp : p * p = p)
    (hp' : pᴴ = p) (hq : q * q = q) (hq' : qᴴ = q) (h : ∀ v, p *ᵥ v = 0 ↔ q *ᵥ v = 0) :
    p = q := by
  have key : ∀ {p q : Matrix (Fin n) (Fin n) ℂ}, q * q = q →
      (∀ v, q *ᵥ v = 0 → p *ᵥ v = 0) → p = p * q := by
    intro p q hq h
    refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
    simp only [Matrix.toLin'_apply]
    have := h (y - q *ᵥ y) (by rw [mulVec_sub, mulVec_mulVec, hq, sub_self])
    rwa [mulVec_sub, sub_eq_zero, mulVec_mulVec] at this
  calc p = pᴴ := hp'.symm
    _ = (p * q)ᴴ := by rw [← key hq fun v => (h v).2]
    _ = q * p := by rw [conjTranspose_mul, hp', hq']
    _ = q := (key hp fun v => (h v).1).symm

section chart

variable {A : Matrix (Fin m) (Fin n) ℂ} {f : Fin m → Fin n}

/-- The Gram matrix in a chart is invertible. -/
theorem det_mul_conjTranspose_of_chart (hA : A.submatrix id f = 1) : (A * Aᴴ).det ≠ 0 := by
  intro h0
  obtain ⟨y, hy, hAy⟩ := exists_mulVec_eq_zero_iff.2 h0
  rw [self_mul_conjTranspose_mulVec_eq_zero] at hAy
  refine hy (funext fun i => ?_)
  have h : (Aᴴ *ᵥ y) (f i) = 0 := congrFun hAy (f i)
  rw [show (Aᴴ *ᵥ y) (f i) = ((A.submatrix id f)ᴴ *ᵥ y) i from rfl, hA, conjTranspose_one,
    one_mulVec] at h
  exact h

/-- The projector of a chart matrix is a projector of its rank. -/
theorem projector_mem_projectorSet (hA : A.submatrix id f = 1) :
    projector A ∈ projectorSet n m :=
  ⟨projector_mul_self (det_mul_conjTranspose_of_chart hA), conjTranspose_projector A,
    trace_projector (det_mul_conjTranspose_of_chart hA)⟩

/-- The projector of a chart matrix in the columns of the chart. -/
theorem projector_submatrix_chart (hA : A.submatrix id f = 1) :
    (projector A).submatrix f id = (A * Aᴴ)⁻¹ * A ∧
      (projector A).submatrix f f = (A * Aᴴ)⁻¹ := by
  have h1 : Aᴴ.submatrix f id = 1 := by
    rw [← conjTranspose_submatrix, hA, conjTranspose_one]
  have h2 : (projector A).submatrix f id = (A * Aᴴ)⁻¹ * A := by
    rw [projector, Matrix.mul_assoc, submatrix_mul _ _ f id id Function.bijective_id, h1,
      submatrix_id_id, Matrix.one_mul]
  refine ⟨h2, ?_⟩
  rw [show (projector A).submatrix f f = ((projector A).submatrix f id).submatrix id f from rfl,
    h2, submatrix_mul _ _ id id f Function.bijective_id, submatrix_id_id, hA, Matrix.mul_one]

/-- The minor of the projector in the chart is nonzero. -/
theorem det_projector_submatrix (hA : A.submatrix id f = 1) :
    ((projector A).submatrix f f).det ≠ 0 := by
  rw [(projector_submatrix_chart hA).2, det_nonsing_inv, Ring.inverse_eq_inv']
  exact inv_ne_zero (det_mul_conjTranspose_of_chart hA)

/-- The chart matrix is recovered from its projector. -/
theorem chartMatrix_projector (hA : A.submatrix id f = 1) :
    chartMatrix (projector A) f = A := by
  obtain ⟨h1, h2⟩ := projector_submatrix_chart hA
  have hu := isUnit_iff_ne_zero.2 (det_mul_conjTranspose_of_chart hA)
  rw [chartMatrix, h1, h2, nonsing_inv_nonsing_inv _ hu, ← Matrix.mul_assoc,
    mul_nonsing_inv _ hu, Matrix.one_mul]

/-- Scaling keeps a matrix in its chart. -/
theorem scaleChart_submatrix (w : Fin n → ℤ) (t : ℂ) (hA : A.submatrix id f = 1) :
    (scaleChart w t f A).submatrix id f = 1 := by
  ext i j
  have h : A i (f j) = (1 : Matrix (Fin m) (Fin m) ℂ) i j := congrFun (congrFun hA i) j
  rcases eq_or_ne i j with rfl | hij <;> simp [scaleChart, *]

/-- Scaling a chart matrix scales its kernel. -/
theorem scaleChart_mulVec (w : Fin n → ℤ) {t : ℂ} (ht : t ≠ 0) (v : Fin n → ℂ) :
    scaleChart w t f A *ᵥ (fun j => t ^ w j * v j) = fun i => t ^ w (f i) * (A *ᵥ v) i := by
  funext i
  simp only [mulVec, dotProduct, scaleChart, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [zpow_sub₀ ht]
  field_simp [zpow_ne_zero (w j) ht]

/-- The kernel of the projector of a scaled chart matrix. -/
theorem projector_scaleChart_mulVec_eq_zero_iff (w : Fin n → ℤ) {t : ℂ} (ht : t ≠ 0)
    (hA : A.submatrix id f = 1) (v : Fin n → ℂ) :
    projector (scaleChart w t f A) *ᵥ (fun j => t ^ w j * v j) = 0 ↔ projector A *ᵥ v = 0 := by
  rw [projector_mulVec_eq_zero_iff (det_mul_conjTranspose_of_chart (scaleChart_submatrix w t hA)),
    projector_mulVec_eq_zero_iff (det_mul_conjTranspose_of_chart hA), scaleChart_mulVec w ht,
    funext_iff, funext_iff]
  simp [zpow_ne_zero _ ht]

/-- A product of matrices that are zero off equal weights is one. -/
theorem mul_eq_zero_of_weight {α ι κ υ : Type*} [Fintype κ] {r : ι → α} {s : κ → α} {c : υ → α}
    {P : Matrix ι κ ℂ} {Q : Matrix κ υ ℂ} (hP : ∀ i j, r i ≠ s j → P i j = 0)
    (hQ : ∀ i j, s i ≠ c j → Q i j = 0) : ∀ i j, r i ≠ c j → (P * Q) i j = 0 := by
  intro i j hij
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : r i = s k
  · show P i k * Q k j = 0
    rw [hQ k j (h ▸ hij), mul_zero]
  · show P i k * Q k j = 0
    rw [hP i k h, zero_mul]

/-- The inverse of a matrix that is zero off equal weights is one. -/
theorem inv_eq_zero_of_weight {r : Fin m → ℤ} {P : Matrix (Fin m) (Fin m) ℂ} (hdet : P.det ≠ 0)
    (hP : ∀ i j, r i ≠ r j → P i j = 0) : ∀ i j, r i ≠ r j → P⁻¹ i j = 0 := by
  intro i j hij
  set D : Matrix (Fin m) (Fin m) ℂ := diagonal fun i => (r i : ℂ)
  have hu := isUnit_iff_ne_zero.2 hdet
  have hD : D * P = P * D := by
    ext a b
    rw [diagonal_mul, mul_diagonal]
    by_cases h : r a = r b
    · rw [h, mul_comm]
    · rw [hP a b h, mul_zero, zero_mul]
  have h : P⁻¹ * D = D * P⁻¹ :=
    calc P⁻¹ * D = P⁻¹ * (D * P) * P⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = D * P⁻¹ := by
          rw [hD, ← Matrix.mul_assoc P⁻¹, nonsing_inv_mul _ hu, Matrix.one_mul]
  have hij' := congrFun (congrFun h i) j
  rw [diagonal_mul, mul_diagonal] at hij'
  have h0 : ((r i : ℂ) - r j) * P⁻¹ i j = 0 := by linear_combination -hij'
  exact (mul_eq_zero.1 h0).resolve_left (sub_ne_zero.2 (by exact_mod_cast hij))

/-- A projector is block diagonal exactly when its frame is. -/
theorem forall_projector_eq_zero_iff (w : Fin n → ℤ) (hA : A.submatrix id f = 1) :
    (∀ a b, w a ≠ w b → projector A a b = 0) ↔ ∀ i j, w (f i) ≠ w j → A i j = 0 := by
  refine ⟨fun h i j hij => ?_, fun h => ?_⟩
  · rw [← chartMatrix_projector hA, chartMatrix]
    exact mul_eq_zero_of_weight (r := w ∘ f) (s := w ∘ f) (c := w)
      (inv_eq_zero_of_weight (det_projector_submatrix hA) fun a b hab => h (f a) (f b) hab)
      (fun a b hab => h (f a) b hab) i j hij
  · have hH : ∀ i j, w i ≠ w (f j) → Aᴴ i j = 0 := fun i j hij => by
      rw [conjTranspose_apply, h j i hij.symm, star_zero]
    have hX := inv_eq_zero_of_weight (r := w ∘ f) (det_mul_conjTranspose_of_chart hA)
      (mul_eq_zero_of_weight h hH)
    exact mul_eq_zero_of_weight (mul_eq_zero_of_weight hH hX) h

end chart

section projector

variable {p : Matrix (Fin n) (Fin n) ℂ}

/-- Every projector lies in a chart. -/
theorem exists_chart (hp : p ∈ projectorSet n m) :
    ∃ f : Fin m → Fin n, (p.submatrix f f).det ≠ 0 := by
  obtain ⟨W, hW⟩ :=
    exists_isProjector_of_trace_eq (Pi.basisFun ℂ (Fin n)) hp.1 hp.2.1 hp.2.2
  obtain ⟨f, -, hf⟩ := hW.exists_rows
  exact ⟨f, hf⟩

/-- The chart matrix of a projector lies in the chart. -/
theorem chartMatrix_submatrix {f : Fin m → Fin n} (hf : (p.submatrix f f).det ≠ 0) :
    (chartMatrix p f).submatrix id f = 1 := by
  rw [chartMatrix, submatrix_mul _ _ id id f Function.bijective_id, submatrix_id_id,
    submatrix_submatrix]
  exact nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hf)

/-- A projector is recovered from its chart matrix. -/
theorem projector_chartMatrix (hp : p ∈ projectorSet n m) {f : Fin m → Fin n}
    (hf : (p.submatrix f f).det ≠ 0) : projector (chartMatrix p f) = p := by
  set A := chartMatrix p f with hAdef
  have hA : A.submatrix id f = 1 := chartMatrix_submatrix hf
  obtain ⟨hq, hq', hqt⟩ := projector_mem_projectorSet hA
  set q := projector A
  have hRp : p.submatrix f id * p = p.submatrix f id := by
    conv_rhs => rw [← hp.1, submatrix_mul _ _ f id id Function.bijective_id, submatrix_id_id]
  have hAp : A * p = A := by rw [hAdef, chartMatrix, Matrix.mul_assoc, hRp]
  have hqp : q * p = q := by
    show Aᴴ * (A * Aᴴ)⁻¹ * A * p = Aᴴ * (A * Aᴴ)⁻¹ * A
    rw [Matrix.mul_assoc, hAp]
  have hpq : p * q = q := by
    rw [← hq', ← hp.2.1, ← conjTranspose_mul, hqp]
  have h0 : ((p - q)ᴴ * (p - q)).trace = 0 := by
    rw [conjTranspose_sub, hp.2.1, hq', Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hp.1,
      hqp, hpq, hq, sub_self, sub_zero, trace_sub, hp.2.2, hqt, sub_self]
  exact (sub_eq_zero.1 (trace_conjTranspose_mul_self_eq_zero_iff.1 h0)).symm

/-- A chart of a projector is a chart of its translate, in which the frame is scaled. -/
theorem chart_of_kernel (w : Fin n → ℤ) {t : ℂ} (ht : t ≠ 0) {p' : Matrix (Fin n) (Fin n) ℂ}
    (hp : p ∈ projectorSet n m) (hp' : p' ∈ projectorSet n m)
    (hker : ∀ v : Fin n → ℂ, p' *ᵥ (fun j => t ^ w j * v j) = 0 ↔ p *ᵥ v = 0)
    {f : Fin m → Fin n} (hf : (p.submatrix f f).det ≠ 0) :
    (p'.submatrix f f).det ≠ 0 ∧ p' = projector (scaleChart w t f (chartMatrix p f)) := by
  have hA := chartMatrix_submatrix hf
  have hB := scaleChart_submatrix w t hA
  obtain ⟨hq, hq', -⟩ := projector_mem_projectorSet hB
  have he : p' = projector (scaleChart w t f (chartMatrix p f)) := by
    refine eq_of_forall_mulVec_eq_zero_iff hp'.1 hp'.2.1 hq hq' fun u => ?_
    have hu : u = fun j => t ^ w j * ((t ^ w j)⁻¹ * u j) :=
      funext fun j => (mul_inv_cancel_left₀ (zpow_ne_zero _ ht) _).symm
    rw [hu, hker, projector_scaleChart_mulVec_eq_zero_iff w ht hA, projector_chartMatrix hp hf]
  exact ⟨he ▸ det_projector_submatrix hB, he⟩

end projector

/-- A map given by rational complex coordinates is regular. -/
theorem isRegularOn_realCoord_comp {σ ι τ : Type} [Finite ι] {g : (σ → ℝ) → ι → ℂ}
    {X : Set (σ → ℝ)} (s : τ → ι × Bool) (hg : ∀ i, IsRationalOn (fun x => g x i) X) :
    IsRegularOn (fun x t => realCoord (g x) (s t)) X :=
  (isRegularOn_coordMap s univ).comp (isRegularOn_realCoord hg) (mapsTo_univ _ _)

/-- Finitely many constructible conditions define a constructible set. -/
theorem isConstructible_setOf_forall {σ ι : Type} [Fintype ι] {P : ι → (σ → ℝ) → Prop}
    (h : ∀ i, IsConstructible {x | P i x}) : IsConstructible {x | ∀ i, P i x} := by
  simpa only [ofPred_forall] using IsConstructible.iInter_fintype h

variable {κ : Type}

/-- Tuples of subspaces of `ℂⁿ` in the coordinates of the projectors that kill them. -/
def tupleSet (n : ℕ) (d : κ → ℕ) : Set (κ × Fin n × Fin n × Bool → ℝ) :=
  {x | ∀ k, toMatrix (fun t => x (k, t)) ∈ projectorSet n (d k)}

/-- The entries of a tuple of matrices are rational. -/
theorem isRationalOn_tupleEntry (Y : Set (κ × Fin n × Fin n × Bool → ℝ)) (k : κ) (a b : Fin n) :
    IsRationalOn (fun x => toMatrix (fun s => x (k, s)) a b) Y :=
  IsRationalOn.coord Y (k, a, b, false) (k, a, b, true)

variable [Fintype κ]

/-- The fixed tuples: those with block diagonal projectors. -/
theorem isConstructible_setOf_blockDiagonal (w : Fin n → ℤ) :
    IsConstructible {x : κ × Fin n × Fin n × Bool → ℝ |
      ∀ k a b, w a ≠ w b → toMatrix (fun s => x (k, s)) a b = 0} := by
  refine isConstructible_setOf_forall fun k => isConstructible_setOf_forall fun a =>
    isConstructible_setOf_forall fun b => ?_
  by_cases h : w a = w b
  · simpa [h] using isConstructible_univ
  · simpa [h] using
      (isRationalOn_tupleEntry univ k a b).isConstructible_zeros isConstructible_univ

variable {d : κ → ℕ} {X : Set (κ × Fin n × Fin n × Bool → ℝ)}

/-- The fixed part of an invariant set in one chart. -/
theorem chi_eq_chi_fixed_chart (w : Fin n → ℤ) (hX : IsConstructible X)
    (hsub : X ⊆ tupleSet n d)
    (hinv : ∀ t : ℂ, t ≠ 0 → ∀ x ∈ X, ∀ y ∈ tupleSet n d,
      (∀ k (v : Fin n → ℂ), toMatrix (fun s => y (k, s)) *ᵥ (fun i => t ^ w i * v i) = 0 ↔
        toMatrix (fun s => x (k, s)) *ᵥ v = 0) → y ∈ X)
    (f : ∀ k, Fin (d k) → Fin n)
    (hf : ∀ x ∈ X, ∀ k, ((toMatrix fun s => x (k, s)).submatrix (f k) (f k)).det ≠ 0) :
    chi X = chi (X ∩ {x | ∀ k a b, w a ≠ w b → toMatrix (fun s => x (k, s)) a b = 0}) := by
  classical
  let A : ((Σ k, Fin (d k) × Fin n) × Bool → ℝ) → ∀ k, Matrix (Fin (d k)) (Fin n) ℂ :=
    fun a k i j => complexCoord a ⟨k, i, j⟩
  set C : Set ((Σ k, Fin (d k) × Fin n) × Bool → ℝ) :=
    {a | ∀ k, (A a k).submatrix id (f k) = 1}
  let F : (κ × Fin n × Fin n × Bool → ℝ) → (Σ k, Fin (d k) × Fin n) × Bool → ℝ := fun x =>
    realCoord fun t => chartMatrix (toMatrix fun s => x (t.1, s)) (f t.1) t.2.1 t.2.2
  let G : ((Σ k, Fin (d k) × Fin n) × Bool → ℝ) → κ × Fin n × Fin n × Bool → ℝ := fun a q =>
    matrixCoord (projector (A a q.1)) q.2
  have hG : ∀ a k, toMatrix (fun s => G a (k, s)) = projector (A a k) := fun a k => rfl
  have hAF : ∀ x k, A (F x) k = chartMatrix (toMatrix fun s => x (k, s)) (f k) := fun x k => rfl
  have hArat : ∀ k i j, IsRationalOn (fun a => A a k i j) C := fun k i j =>
    IsRationalOn.coord C (⟨k, i, j⟩, false) (⟨k, i, j⟩, true)
  have hGreg : IsRegularOn G C := by
    refine isRegularOn_realCoord_comp (g := fun a u => projector (A a u.1) u.2.1 u.2.2)
      (fun q : κ × Fin n × Fin n × Bool => ((q.1, q.2.1, q.2.2.1), q.2.2.2)) fun u => ?_
    simp only [projector, Matrix.mul_apply, Finset.sum_mul, conjTranspose_apply,
      ← starRingEnd_apply]
    refine IsRationalOn.sum _ fun j _ => IsRationalOn.sum _ fun i _ => IsRationalOn.mul
      ((hArat _ _ _).conj.mul (IsRationalOn.nonsingInv (fun r c => ?_) (fun a ha => ?_) i j))
      (hArat _ _ _)
    · simp only [Matrix.mul_apply, conjTranspose_apply, ← starRingEnd_apply]
      exact IsRationalOn.sum _ fun l _ => (hArat _ _ _).mul (hArat _ _ _).conj
    · exact det_mul_conjTranspose_of_chart (ha u.1)
  have hFreg : IsRegularOn F X := by
    have hrat : ∀ k i j, IsRationalOn
        (fun x => chartMatrix (toMatrix fun s => x (k, s)) (f k) i j) X := fun k i j => by
      simp only [chartMatrix, Matrix.mul_apply, submatrix_apply, id]
      exact IsRationalOn.sum _ fun l _ => (IsRationalOn.nonsingInv
        (fun r c => isRationalOn_tupleEntry X k (f k r) (f k c)) (fun x hx => hf x hx k) i l).mul
        (isRationalOn_tupleEntry X k (f k l) j)
    exact isRegularOn_realCoord_comp (fun t => t) fun t => hrat t.1 t.2.1 t.2.2
  have hC : IsConstructible C := by
    refine isConstructible_setOf_forall fun k => ?_
    simp only [← Matrix.ext_iff]
    refine isConstructible_setOf_forall fun i => isConstructible_setOf_forall fun j => ?_
    have h := ((IsRationalOn.coord (univ : Set ((Σ k, Fin (d k) × Fin n) × Bool → ℝ))
      (⟨k, i, f k j⟩, false) (⟨k, i, f k j⟩, true)).sub
      (IsRationalOn.const ((1 : Matrix (Fin (d k)) (Fin (d k)) ℂ) i j) univ)).isConstructible_zeros
        isConstructible_univ
    simpa [A, sub_eq_zero, complexCoord, submatrix] using h
  have hFC : ∀ x ∈ X, F x ∈ C ∧ G (F x) = x := fun x hx => by
    refine ⟨fun k => (hAF x k).symm ▸ chartMatrix_submatrix (hf x hx k), funext fun q => ?_⟩
    show matrixCoord (projector (A (F x) q.1)) q.2 = x q
    rw [hAF, projector_chartMatrix (hsub hx q.1) (hf x hx q.1), matrixCoord_toMatrix]
  have hGF : ∀ a ∈ C, F (G a) = a := fun a ha => by
    refine (congrArg realCoord (funext fun t => ?_)).trans (realCoord_complexCoord a)
    rw [hG, chartMatrix_projector (ha t.1)]
  have hchi : ∀ Q ⊆ X, IsConstructible Q → chi Q = chi (C ∩ G ⁻¹' Q) := fun Q hQX hQ => by
    refine chi_eq_of_bijOn hQ (hGreg.isConstructible_preimage hC hQ) F G
      (hFreg.mono hQX) (hGreg.mono inter_subset_left)
      ⟨fun x hx => (hFC x (hQX hx)).2, fun a ha => hGF a ha.1⟩ (fun x hx => ⟨(hFC x (hQX hx)).1,
        by rw [mem_preimage, (hFC x (hQX hx)).2]; exact hx⟩) fun a ha => ha.2
  let W : (Σ k, Fin (d k) × Fin n) → ℤ := fun t => w (f t.1 t.2.1) - w t.2.2
  have hinv' : ∀ t : ℂ, t ≠ 0 → ∀ a ∈ C ∩ G ⁻¹' X, torusAct W t a ∈ C ∩ G ⁻¹' X := by
    intro t ht a ha
    have he : ∀ k, A (torusAct W t a) k = scaleChart w t (f k) (A a k) := fun k => by
      ext i j
      simp [A, torusAct, scaleChart, W]
    have hC' : torusAct W t a ∈ C := fun k => by
      rw [he]
      exact scaleChart_submatrix w t (ha.1 k)
    refine ⟨hC', hinv t ht (G a) ha.2 _ (fun k => ?_) fun k v => ?_⟩
    · rw [hG]
      exact projector_mem_projectorSet (hC' k)
    · rw [hG, hG, he]
      exact projector_scaleChart_mulVec_eq_zero_iff w ht (ha.1 k) v
  rw [hchi X subset_rfl hX,
    hchi _ inter_subset_left (hX.inter (isConstructible_setOf_blockDiagonal w)),
    chi_eq_chi_fixed (hGreg.isConstructible_preimage hC hX) hinv']
  congr 1
  ext a
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, hG]
  refine ⟨fun ⟨⟨ha, hax⟩, h⟩ => ⟨ha, hax, fun k => (forall_projector_eq_zero_iff w (ha k)).2
    fun i j hij => h ⟨k, i, j⟩ (sub_ne_zero.2 hij)⟩,
    fun ⟨ha, hax, h⟩ => ⟨⟨ha, hax⟩, fun t ht =>
      (forall_projector_eq_zero_iff w (ha t.1)).1 (h t.1) t.2.1 t.2.2 (sub_ne_zero.1 ht)⟩⟩

open scoped Classical in
/-- The charts of a tuple of projectors. -/
def charts (d : κ → ℕ) (x : κ × Fin n × Fin n × Bool → ℝ) (k : κ) :
    Finset (Fin (d k) → Fin n) :=
  Finset.univ.filter fun f => ((toMatrix fun s => x (k, s)).submatrix f f).det ≠ 0

/-- **Fixed points among tuples of subspaces.**  A constructible invariant set of tuples has the
Euler characteristic of its tuples with block diagonal projectors. -/
theorem chi_eq_chi_fixed_tuples (w : Fin n → ℤ) {d : κ → ℕ}
    {X : Set (κ × Fin n × Fin n × Bool → ℝ)} (hX : IsConstructible X) (hsub : X ⊆ tupleSet n d)
    (hinv : ∀ t : ℂ, t ≠ 0 → ∀ x ∈ X, ∀ y ∈ tupleSet n d,
      (∀ k (v : Fin n → ℂ), toMatrix (fun s => y (k, s)) *ᵥ (fun i => t ^ w i * v i) = 0 ↔
        toMatrix (fun s => x (k, s)) *ᵥ v = 0) → y ∈ X) :
    chi X = chi (X ∩ {x | ∀ k a b, w a ≠ w b → toMatrix (fun s => x (k, s)) a b = 0}) := by
  classical
  set Fx := {x : κ × Fin n × Fin n × Bool → ℝ |
    ∀ k a b, w a ≠ w b → toMatrix (fun s => x (k, s)) a b = 0}
  have hFx : IsConstructible Fx := isConstructible_setOf_blockDiagonal w
  let P : (∀ k, Finset (Fin (d k) → Fin n)) → Set (κ × Fin n × Fin n × Bool → ℝ) := fun S =>
    X ∩ {x | ∀ k g, g ∈ charts d x k ↔ g ∈ S k}
  have hP : ∀ S, IsConstructible (P S) := fun S => hX.inter (isConstructible_setOf_forall
    fun k => isConstructible_setOf_forall fun g => by
      have h := (IsRationalOn.det
        (M := fun x : κ × Fin n × Fin n × Bool → ℝ =>
          (toMatrix fun s => x (k, s)).submatrix g g) fun i j =>
        isRationalOn_tupleEntry univ k (g i) (g j)).isConstructible_zeros isConstructible_univ
      rw [univ_inter] at h
      by_cases hg : g ∈ S k
      · simpa [charts, hg, compl_ofPred] using h.compl
      · simpa [charts, hg] using h)
  have hU : ∀ Y ⊆ X, Y = ⋃ S ∈ (Finset.univ : Finset (∀ k, Finset (Fin (d k) → Fin n))),
      Y ∩ P S := fun Y hY => by
    ext x
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion]
    exact ⟨fun hx => ⟨charts d x, hx, hY hx, fun k g => Iff.rfl⟩, fun ⟨S, hx⟩ => hx.1⟩
  have hd : ∀ Y : Set (κ × Fin n × Fin n × Bool → ℝ),
      ((Finset.univ : Finset (∀ k, Finset (Fin (d k) → Fin n))) : Set _).PairwiseDisjoint
        fun S => Y ∩ P S := fun Y S _ S' _ hne => Set.disjoint_left.2 fun x hx hx' =>
      hne (funext fun k => Finset.ext fun g => (hx.2.2 k g).symm.trans (hx'.2.2 k g))
  conv_lhs => rw [hU X subset_rfl]
  conv_rhs => rw [hU (X ∩ Fx) inter_subset_left]
  rw [chi_iUnion_finset _ (fun S _ => hX.inter (hP S)) (hd X),
    chi_iUnion_finset _ (fun S _ => (hX.inter hFx).inter (hP S)) (hd _)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [show X ∩ P S = P S from inter_eq_right.2 inter_subset_left,
    show X ∩ Fx ∩ P S = P S ∩ Fx by
      rw [inter_right_comm, inter_eq_right.2 (inter_subset_left : P S ⊆ X)]]
  rcases (P S).eq_empty_or_nonempty with hempty | ⟨x₀, hx₀⟩
  · rw [hempty, empty_inter]
  have hne : ∀ k, (S k).Nonempty := fun k => by
    obtain ⟨g, hg⟩ := exists_chart (hsub hx₀.1 k)
    exact ⟨g, (hx₀.2 k g).1 (Finset.mem_filter.2 ⟨Finset.mem_univ g, hg⟩)⟩
  refine chi_eq_chi_fixed_chart w (hP S) (inter_subset_left.trans hsub) ?_
    (fun k => (hne k).choose) fun x hx k =>
      (Finset.mem_filter.1 ((hx.2 k _).2 (hne k).choose_spec)).2
  intro t ht x hx y hy hker
  refine ⟨hinv t ht x hx.1 y hy hker, fun k g => Iff.trans ?_ (hx.2 k g)⟩
  simp only [charts, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun hg => (chart_of_kernel w (inv_ne_zero ht) (hy k) (hsub hx.1 k) (fun v => ?_) hg).1,
    fun hg => (chart_of_kernel w ht (hsub hx.1 k) (hy k) (hker k) hg).1⟩
  rw [← hker k]
  simp [mul_inv_cancel_left₀ (zpow_ne_zero _ ht)]

end SkeinStructure.Constructible
