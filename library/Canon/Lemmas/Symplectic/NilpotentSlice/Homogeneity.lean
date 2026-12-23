import Canon.Lemmas.Symplectic.NilpotentSlice.Regular
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Topology.Instances.Matrix

/-!
# The contracting action on the slice and vectors tangent to the fibres

The scaling of the `i`th block of the first column by `r ^ (i + 1)` is conjugate to multiplication
by `r`. At a nilpotent point of the slice its Euler field is a commutator, so it extends to a
continuous field on the slice that is tangent to all fibres of the adjoint quotient. This is what
keeps the critical points of a homogeneous exhausting function on the fibres away from infinity.
-/

open Matrix Finset Polynomial

namespace Symplectic.NilpotentSlice

section Solve

variable {R ι : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [Fintype ι]
  [DecidableEq ι] {m : ℕ}

/-- Transversality with a solution that is continuous in the matrix and in the right hand side,
and vanishes for right hand sides in the slice direction. -/
theorem exists_continuous_solution :
    ∃ U : Matrix (Fin m × ι) (Fin m × ι) R → Matrix (Fin m × ι) (Fin m × ι) R →
        Matrix (Fin m × ι) (Fin m × ι) R,
      Continuous (Function.uncurry U) ∧
      (∀ y z, (∀ p (j : Fin m) b, (j : ℕ) ≠ 0 → z p (j, b) = 0) → U y z = 0) ∧
      ∀ y, (∀ (i j : Fin m) a b, (j : ℕ) ≠ 0 →
          y (i, a) (j, b) = if (i : ℕ) + 1 = j ∧ a = b then 1 else 0) →
        ∀ z p (j : Fin m) b, (j : ℕ) ≠ 0 → (z - (U y z * y - y * U y z)) p (j, b) = 0 := by
  suffices ∀ n : ℕ, ∃ U : Matrix (Fin m × ι) (Fin m × ι) R → Matrix (Fin m × ι) (Fin m × ι) R →
      Matrix (Fin m × ι) (Fin m × ι) R,
      Continuous (Function.uncurry U) ∧
      (∀ y z, (∀ p (j : Fin m) b, (j : ℕ) ≠ 0 → z p (j, b) = 0) → U y z = 0) ∧
      ∀ y, (∀ (i j : Fin m) a b, (j : ℕ) ≠ 0 →
          y (i, a) (j, b) = if (i : ℕ) + 1 = j ∧ a = b then 1 else 0) →
        ∀ z, (∀ p (j : Fin m) b, n < j → z p (j, b) = 0) →
          ∀ p (j : Fin m) b, (j : ℕ) ≠ 0 → (z - (U y z * y - y * U y z)) p (j, b) = 0 by
    obtain ⟨U, h1, h2, h3⟩ := this m
    exact ⟨U, h1, h2, fun y hy z => h3 y hy z fun _ j _ h => absurd j.isLt (by omega)⟩
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ _ => 0, continuous_const, fun _ _ _ => rfl, fun y _ z hz p j b hj => ?_⟩
    simpa using hz p j b (by omega)
  | succ n ih =>
    obtain ⟨U, hc, h0, hU⟩ := ih
    let v : Matrix (Fin m × ι) (Fin m × ι) R → Matrix (Fin m × ι) (Fin m × ι) R :=
      fun z => Matrix.of fun p q =>
        if h : (q.1 : ℕ) + 1 < m then z p (⟨q.1 + 1, h⟩, q.2) else 0
    have hvc : Continuous v := by
      refine continuous_matrix fun p q => ?_
      simp only [v, of_apply]
      by_cases h : (q.1 : ℕ) + 1 < m
      · simp only [dif_pos h]
        exact continuous_id.matrix_elem p _
      · simp only [dif_neg h]
        exact continuous_const
    refine ⟨fun y z => v z + U y (y * v z), ?_, ?_, ?_⟩
    · exact (hvc.comp continuous_snd).add
        (hc.comp (continuous_fst.prodMk (continuous_fst.matrix_mul (hvc.comp continuous_snd))))
    · intro y z hz
      have : v z = 0 := by
        ext p q
        simp only [v, of_apply, Matrix.zero_apply]
        split
        · exact hz _ _ _ (by simp)
        · rfl
      simp [this, h0 y 0 (by simp)]
    · intro y hy z hz p j b hj
      have hv : ∀ p (j : Fin m) b, n < j → v z p (j, b) = 0 := by
        intro p j b hj
        simp only [v, of_apply]
        split
        · exact hz _ _ _ (by simp only; omega)
        · rfl
      have h1 := hU y hy (y * v z) (fun p j b hj => by
        rw [mul_apply]
        exact Finset.sum_eq_zero fun q _ => by rw [hv q j b hj, mul_zero]) p j b hj
      have h2 : (v z * y) p (j, b) = z p (j, b) := by
        rw [mul_apply_of_companion hy (v z) p j b hj]
        simp only [v, of_apply]
        rw [dif_pos (by omega)]
        congr 2
        ext
        simp only
        omega
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_apply, Matrix.add_apply] at h1 ⊢
      linear_combination h1 - h2

end Solve

/-- A nilpotent matrix over a field is a commutator with itself: `y = [u, y]` for some `u`. -/
theorem exists_commutator_eq_self {K κ : Type*} [Field K] [Fintype κ] [DecidableEq κ]
    (y : Matrix κ κ K) (hy : IsNilpotent y) : ∃ u, u * y - y * u = y := by
  let L : Matrix κ κ K →ₗ[K] Matrix κ κ K := LinearMap.mulRight K y - LinearMap.mulLeft K y
  suffices y ∈ LinearMap.range L by
    obtain ⟨u, hu⟩ := this
    exact ⟨u, hu⟩
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (LinearMap.range L) y).1
    fun φ hφ' => ?_
  have hφ : ∀ w, w ∈ LinearMap.range L → φ w = 0 := fun w hw =>
    (Submodule.mem_dualAnnihilator φ).1 hφ' w hw
  let c : Matrix κ κ K := Matrix.of fun i j => φ (Matrix.single j i 1)
  have hφc : ∀ z, φ z = (c * z).trace := by
    intro z
    conv_lhs => rw [Matrix.matrix_eq_sum_single z]
    simp only [map_sum, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [show Matrix.single i j (z i j) = z i j • Matrix.single i j (1 : K) by simp, map_smul,
      smul_eq_mul, mul_comm]
    rfl
  have hcomm : y * c = c * y := by
    refine Matrix.ext fun i j => sub_eq_zero.1 ?_
    have h := hφ (L (Matrix.single j i 1)) (LinearMap.mem_range_self _ _)
    rw [hφc] at h
    simp only [L, LinearMap.sub_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, mul_sub,
      trace_sub, ← mul_assoc] at h
    rw [trace_mul_cycle] at h
    simpa [trace_mul_single] using h
  rw [hφc]
  exact (isNilpotent_trace_of_isNilpotent
    ((show Commute y c from hcomm).symm.isNilpotent_mul_left hy)).eq_zero

section Euler

variable {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- The Euler field of the contracting action at a nilpotent point of the slice is a commutator
with that point. -/
theorem exists_commutator_eq_euler (y : Matrix (Fin m × ι) (Fin m × ι) 𝕜)
    (hy : ∀ (i j : Fin m) a b, (j : ℕ) ≠ 0 →
      y (i, a) (j, b) = if (i : ℕ) + 1 = j ∧ a = b then 1 else 0)
    (hnil : IsNilpotent y) :
    ∃ u, u * y - y * u = Matrix.of fun p q : Fin m × ι =>
      if (q.1 : ℕ) = 0 then ((p.1 : ℕ) + 1 : 𝕜) * y p q else 0 := by
  obtain ⟨u, hu⟩ := exists_commutator_eq_self y hnil
  refine ⟨u + diagonal fun p : Fin m × ι => ((p.1 : ℕ) : 𝕜), ?_⟩
  rw [add_mul, mul_add, add_sub_add_comm, hu]
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.add_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal, of_apply]
  split
  next h => rw [h, Nat.cast_zero, mul_zero, sub_zero]; ring
  next h =>
    rw [hy i j a b h]
    split
    next h' => rw [← h'.1]; push_cast; ring
    next h' => simp

/-- **A field tangent to the fibres.** Near a nilpotent point of the slice there is a continuous
field of slice directions that are commutators, hence tangent to the fibres of the adjoint
quotient, equal to the Euler field at that point. -/
theorem exists_continuous_tangent_field (y₀ : Matrix (Fin m × ι) (Fin m × ι) 𝕜)
    (hy₀ : ∀ (i j : Fin m) a b, (j : ℕ) ≠ 0 →
      y₀ (i, a) (j, b) = if (i : ℕ) + 1 = j ∧ a = b then 1 else 0)
    (hnil : IsNilpotent y₀) :
    ∃ V : Matrix (Fin m × ι) (Fin m × ι) 𝕜 → Matrix (Fin m × ι) (Fin m × ι) 𝕜,
      Continuous V ∧
      (V y₀ = Matrix.of fun p q : Fin m × ι =>
        if (q.1 : ℕ) = 0 then ((p.1 : ℕ) + 1 : 𝕜) * y₀ p q else 0) ∧
      ∀ y, (∀ (i j : Fin m) a b, (j : ℕ) ≠ 0 →
          y (i, a) (j, b) = if (i : ℕ) + 1 = j ∧ a = b then 1 else 0) →
        (∀ p (j : Fin m) b, (j : ℕ) ≠ 0 → V y p (j, b) = 0) ∧
          ∃ u, V y = u * y - y * u := by
  obtain ⟨u, hu⟩ := exists_commutator_eq_euler y₀ hy₀ hnil
  obtain ⟨U, hUc, hU0, hU⟩ := exists_continuous_solution (R := 𝕜) (ι := ι) (m := m)
  let z : Matrix (Fin m × ι) (Fin m × ι) 𝕜 → Matrix (Fin m × ι) (Fin m × ι) 𝕜 :=
    fun y => u * y - y * u
  have hzc : Continuous z :=
    (continuous_const.matrix_mul continuous_id).sub (continuous_id.matrix_mul continuous_const)
  have hw : Continuous fun y => U y (z y) := hUc.comp (continuous_id.prodMk hzc)
  refine ⟨fun y => z y - (U y (z y) * y - y * U y (z y)), hzc.sub
    ((hw.matrix_mul continuous_id).sub (continuous_id.matrix_mul hw)), ?_, fun y hy => ?_⟩
  · have hz0 : z y₀ = _ := hu
    simp only
    rw [hU0 y₀ (z y₀) fun p j b hj => by simp [hz0, hj]]
    simp [hz0]
  · refine ⟨hU y hy (z y), u - U y (z y), ?_⟩
    simp only [z, sub_mul, mul_sub]
    abel

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- A commutator is tangent to the fibres of the adjoint quotient: it moves no coefficient of
the characteristic polynomial to first order. -/
theorem hasDerivAt_coeff_charpoly_commutator [Nonempty κ] (y u : Matrix κ κ 𝕜) (i : ℕ) :
    HasDerivAt (fun s : 𝕜 => (y + s • (u * y - y * u)).charpoly.coeff i) 0 0 := by
  have hinf : Infinite 𝕜 := inferInstance
  let μ : κ → 𝕜 := fun k => (Infinite.natEmbedding 𝕜) (Fintype.equivFin κ k)
  have hμ : Function.Injective μ := (Infinite.natEmbedding 𝕜).injective.comp
    (Fin.val_injective.comp (Fintype.equivFin κ).injective)
  have h := hasDerivAt_coeff_charpoly (y := y) hμ 0
    (by rw [degree_zero]; exact WithBot.bot_lt_coe _) (u * y - y * u) (fun k => ?_) i
  · simpa using h
  · set M := scalar κ (μ k) - y with hM
    have hyM : y = scalar κ (μ k) - M := (sub_sub_cancel _ _).symm
    have hc : scalar κ (μ k) * u = u * scalar κ (μ k) :=
      (scalar_commute (μ k) (fun _ => Commute.all _ _) u).eq
    have hr : u * y - y * u = M * u - u * M := by
      rw [hyM, mul_sub, sub_mul, hc]
      abel
    rw [hr, mul_sub, trace_sub, ← mul_assoc, adjugate_mul, ← mul_assoc, trace_mul_cycle M.adjugate,
      mul_adjugate, sub_self, neg_zero, eval_zero]

/-- The scaling of the first block column by the weights is conjugate to multiplication by `r`,
so it scales the eigenvalues by `r`. -/
theorem eval_charpoly_weightedScale (y : Matrix (Fin m × ι) (Fin m × ι) 𝕜)
    (hy : ∀ (i j : Fin m) a b, (j : ℕ) ≠ 0 →
      y (i, a) (j, b) = if (i : ℕ) + 1 = j ∧ a = b then 1 else 0)
    {r : 𝕜} (hr : r ≠ 0) (μ : 𝕜) :
    (Matrix.of fun p q : Fin m × ι =>
        if (q.1 : ℕ) = 0 then r ^ ((p.1 : ℕ) + 1) * y p q else y p q).charpoly.eval (r * μ) =
      r ^ Fintype.card (Fin m × ι) * y.charpoly.eval μ := by
  set D : Matrix (Fin m × ι) (Fin m × ι) 𝕜 := diagonal fun p => r ^ (p.1 : ℕ) with hD
  set E : Matrix (Fin m × ι) (Fin m × ι) 𝕜 := diagonal fun p => (r ^ (p.1 : ℕ))⁻¹ with hE
  have hDE : D * E = 1 := by simp [hD, hE, diagonal_mul_diagonal, hr]
  have hsim : scalar (Fin m × ι) (r * μ) - (Matrix.of fun p q : Fin m × ι =>
      if (q.1 : ℕ) = 0 then r ^ ((p.1 : ℕ) + 1) * y p q else y p q) =
      D * (r • (scalar (Fin m × ι) μ - y)) * E := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [hD, hE, mul_diagonal, diagonal_mul, Matrix.smul_apply, Matrix.sub_apply, of_apply,
      scalar_apply, smul_eq_mul]
    by_cases hj : (j : ℕ) = 0
    · by_cases hij : (i, a) = (j, b)
      · have : (i : ℕ) = 0 := by
          obtain rfl : i = j := congrArg Prod.fst hij
          exact hj
        simp [hij, this, hj]
        ring
      · simp [diagonal_apply_ne _ hij, hj]
        ring
    · rw [if_neg hj, hy i j a b hj]
      by_cases hij : (i, a) = (j, b)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hij
        simp
        field_simp
      · rw [diagonal_apply_ne _ hij, diagonal_apply_ne _ hij]
        split
        next h =>
          rw [← h.1, pow_succ]
          field_simp
        next h => simp
  rw [eval_charpoly, eval_charpoly, hsim, det_mul, det_mul, mul_right_comm, ← det_mul, hDE,
    det_one, one_mul, det_smul]

end Euler

end Symplectic.NilpotentSlice
