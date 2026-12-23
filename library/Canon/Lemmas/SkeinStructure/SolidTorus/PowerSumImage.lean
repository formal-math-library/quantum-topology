/-
The power sums of symmetric functions go to the elements `P_k` of the solid torus.
-/
import Canon.Homfly.SolidTorusSkein
import Canon.Lemmas.Homfly.TorusPlethysm.IdempotentExists
import Canon.Lemmas.Homfly.TorusPlethysm.Basis
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.SkeinStructure.Interface.IdempotentClosure
import Canon.Lemmas.SkeinStructure.Interface.PowerSum
import Canon.Lemmas.SkeinStructure.SolidTorus.CrossingWordSeries
import Canon.Lemmas.SkeinStructure.SolidTorus.RowValue
import Canon.Lemmas.SkeinStructure.SolidTorus.Triangular
import Canon.Lemmas.SymmetricFunction.SmallDiagrams
import Canon.SymmetricFunction.PowerSum
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# The image of the power sums

A map from the symmetric functions to the skein of the solid torus which takes the Schur functions
to the closed idempotents takes `h_n` to the closed symmetriser, so that the series
`A(u) = 1 + z ∑ A_i u^i` of the closed cycles, `z = s - s⁻¹`, is the quotient of the series of
complete functions at `s u` by that at `u / s`.  Its logarithmic derivative then has the coefficient
`(s^k - s^(-k)) p_k`, and by the skein relations also `z` times the sum of Aiston's closed curves of
`k` turns: the power sum `p_k` goes to `P_k`.

## Main results

* `SkeinStructure.map_complete_eq_apply_rowIdempotent`: the image of `h_n`.
* `SkeinStructure.rescale_mapCompleteSeries`: the quotient of the series of complete functions.
* `SkeinStructure.sub_smul_map_powerSum`: the coefficient of the logarithmic derivative.
* `SkeinStructure.map_powerSum`: the image of `p_k` is `P_k`.
-/

noncomputable section

namespace SkeinStructure

open Homfly Finset MvPolynomial SymmetricFunction

section Series

variable {K C : Type*} [Field K] [CharZero K] [CommRing C] [Algebra K C]
  (ι : MvPolynomial ℕ K →ₐ[K] C) (s : Kˣ) (A N : ℕ → C)

/-- The series of the images of the complete functions. -/
def mapCompleteSeries : PowerSeries C :=
  PowerSeries.mk fun n => ι (complete K (n : ℤ))

/-- The series `1 + c ∑ B_i u^i`. -/
def onePlusSeries (c : K) (B : ℕ → C) : PowerSeries C :=
  PowerSeries.mk fun n => if n = 0 then 1 else c • B n

/-- The derivation `u d/du` on the coefficients. -/
theorem coeff_euler (f : PowerSeries C) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative C f) =
      (n : C) * PowerSeries.coeff n f := by
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, mul_comm]
    push_cast
    ring

omit [CharZero K] in
/-- The images of the complete functions and power sums satisfy Newton's identity. -/
theorem euler_mapCompleteSeries :
    PowerSeries.X * PowerSeries.derivative C (mapCompleteSeries ι) =
      PowerSeries.mk (fun n => ι (SymmetricFunction.powerSum K n)) * mapCompleteSeries ι := by
  ext n
  rw [coeff_euler, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [mapCompleteSeries, PowerSeries.coeff_mk]
  cases n with
  | zero => simp [SymmetricFunction.powerSum]
  | succ k =>
    rw [sum_range_succ', show SymmetricFunction.powerSum K 0 = 0 by rw [SymmetricFunction.powerSum],
      map_zero, zero_mul,
      add_zero, sum_range_succ]
    have h0 : complete K ((0 : ℕ) : ℤ) = 1 := by simp [complete]
    have hsucc : complete K ((k + 1 : ℕ) : ℤ) = complete K ((k : ℤ) + 1) := by push_cast; rfl
    rw [Nat.sub_self, h0, map_one, mul_one, hsucc,
      show SymmetricFunction.powerSum K (k + 1) = ((k + 1 : ℕ) : MvPolynomial ℕ K) *
        complete K ((k : ℤ) + 1) - ∑ i : Fin k, SymmetricFunction.powerSum K ((i : ℕ) + 1) *
          complete K ((k : ℤ) - (i : ℕ)) by rw [SymmetricFunction.powerSum]]
    rw [map_sub, map_mul, map_natCast, map_sum, Fin.sum_univ_eq_sum_range
      (fun i => ι (SymmetricFunction.powerSum K (i + 1) * complete K ((k : ℤ) - (i : ℕ)))) k]
    have h : ∀ i ∈ range k, ι (SymmetricFunction.powerSum K (i + 1)) *
        ι (complete K ((k + 1 - (i + 1) : ℕ) : ℤ)) =
        ι (SymmetricFunction.powerSum K (i + 1) * complete K ((k : ℤ) - (i : ℕ))) :=
      fun i hi => by
        rw [mem_range] at hi
        rw [map_mul, show ((k + 1 - (i + 1) : ℕ) : ℤ) = (k : ℤ) - (i : ℕ) by omega]
    rw [sum_congr rfl h, add_sub_cancel]

variable (hrec : ∀ m, (∑ k ∈ range (m + 1), ((s * s : Kˣ) : K) ^ k) •
    ι (complete K ((m + 1 : ℕ) : ℤ)) =
      ∑ i ∈ range (m + 1), ι (complete K ((m - i : ℕ) : ℤ)) * ((s : K) ^ i • A (i + 1)))

include hrec in
omit [CharZero K] in
/-- The series of complete functions at `s u` is the series of closed cycles times that at
`u / s`. -/
theorem rescale_mapCompleteSeries :
    PowerSeries.rescale (algebraMap K C s) (mapCompleteSeries ι) =
      onePlusSeries ((s : K) - ↑s⁻¹) A *
        PowerSeries.rescale (algebraMap K C ↑s⁻¹) (mapCompleteSeries ι) := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [PowerSeries.coeff_rescale, mapCompleteSeries, onePlusSeries, PowerSeries.coeff_mk,
    ← map_pow, ← Algebra.smul_def]
  cases n with
  | zero => simp
  | succ m =>
    rw [sum_range_succ', if_pos rfl, one_mul, Nat.sub_zero]
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_add_right, smul_mul_smul_comm]
    have e : ∀ i ∈ range (m + 1), (((s : K) - ↑s⁻¹) * (↑s⁻¹ : K) ^ (m - i)) •
        (A (i + 1) * ι (complete K ((m - i : ℕ) : ℤ))) =
          ((↑s⁻¹ : K) ^ (m + 1) * (((s * s : Kˣ) : K) - 1)) •
            (ι (complete K ((m - i : ℕ) : ℤ)) * ((s : K) ^ i • A (i + 1))) := fun i hi => by
      rw [mem_range] at hi
      rw [mul_smul_comm, smul_smul, mul_comm (ι _) (A _)]
      congr 1
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 hi)
      have hs0 := s.ne_zero
      simp only [Units.val_mul, Units.val_inv_eq_inv_val, Nat.add_sub_cancel_left, inv_pow]
      field_simp
      ring
    rw [sum_congr rfl e, ← smul_sum, ← hrec m, smul_smul, ← add_smul, mul_assoc, mul_geom_sum]
    congr 1
    rw [Units.val_mul, Units.val_inv_eq_inv_val, inv_pow, mul_pow]
    have hs0 := pow_ne_zero (m + 1) s.ne_zero
    field_simp
    ring

variable (hN : ∀ k, 0 < k → N k =
  A k - ((s : K) - ↑s⁻¹) • ∑ j ∈ Ico 1 k, A j * N (k - j))

include hN in
omit [CharZero K] in
/-- The series of the closed cycles and of their mirror images are inverse to one another. -/
theorem onePlusSeries_mul_eq_one :
    onePlusSeries ((s : K) - ↑s⁻¹) A * onePlusSeries (-((s : K) - ↑s⁻¹)) N = 1 := by
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_one]
  simp only [onePlusSeries, PowerSeries.coeff_mk]
  cases n with
  | zero => simp
  | succ m =>
    rw [sum_range_succ', sum_range_succ]
    simp only [Nat.sub_self, Nat.sub_zero, Nat.succ_ne_zero, if_false, if_true, one_mul, mul_one]
    rw [hN (m + 1) m.succ_pos, sum_Ico_eq_sum_range]
    simp only [smul_sub, smul_sum]
    rw [show m + 1 - 1 = m from rfl]
    have e : ∀ i ∈ range m, (((s : K) - ↑s⁻¹) • A (i + 1)) *
        (if m + 1 - (i + 1) = 0 then 1 else (-((s : K) - ↑s⁻¹)) • N (m + 1 - (i + 1))) =
        -(((s : K) - ↑s⁻¹) • ((s : K) - ↑s⁻¹) • (A (1 + i) * N (m + 1 - (1 + i)))) := fun i hi => by
      rw [mem_range] at hi
      rw [if_neg (by omega), add_comm 1 i, smul_mul_smul_comm, mul_neg, neg_smul, smul_smul]
    rw [sum_congr rfl e, sum_neg_distrib]
    simp only [neg_smul, sum_neg_distrib]
    abel

include hrec hN in
omit [CharZero K] in
/-- **The power sums as coefficients of the logarithmic derivative.** -/
theorem sub_smul_map_powerSum (k : ℕ) (hk : 0 < k) :
    ((s : K) ^ k - (↑s⁻¹ : K) ^ k) • ι (SymmetricFunction.powerSum K k) =
      ((s : K) - ↑s⁻¹) • ((k : K) • A k -
        ((s : K) - ↑s⁻¹) • ∑ j ∈ Ico 1 k, (j : K) • (A j * N (k - j))) := by
  set z : K := (s : K) - ↑s⁻¹
  set a := algebraMap K C s
  set b := algebraMap K C ↑s⁻¹
  set H := mapCompleteSeries ι
  set P := PowerSeries.mk fun n => ι (SymmetricFunction.powerSum K n)
  set E : PowerSeries C → PowerSeries C := fun f => PowerSeries.X * PowerSeries.derivative C f
  have hErescale : ∀ (c : C) f, E (PowerSeries.rescale c f) = PowerSeries.rescale c (E f) :=
    fun c f => by
      ext n
      simp only [E, coeff_euler, PowerSeries.coeff_rescale]
      ring
  have hH : E H = P * H := euler_mapCompleteSeries ι
  have hA : PowerSeries.rescale a H = onePlusSeries z A * PowerSeries.rescale b H :=
    rescale_mapCompleteSeries ι s A hrec
  have hD : PowerSeries.rescale a P * PowerSeries.rescale a H =
      E (onePlusSeries z A) * PowerSeries.rescale b H +
        onePlusSeries z A * (PowerSeries.rescale b P * PowerSeries.rescale b H) := by
    rw [← map_mul, ← map_mul, ← hH, ← hErescale, ← hErescale, hA]
    simp only [E, Derivation.leibniz, smul_eq_mul]
    ring
  have hu : IsUnit (PowerSeries.rescale b H) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_rescale]
    simp [H, mapCompleteSeries, complete]
  have hkey : PowerSeries.rescale a P - PowerSeries.rescale b P =
      E (onePlusSeries z A) * onePlusSeries (-z) N := by
    rw [hA, ← mul_assoc, ← mul_assoc, ← add_mul] at hD
    have h := hu.mul_right_cancel hD
    linear_combination onePlusSeries (-z) N * h -
      (PowerSeries.rescale a P - PowerSeries.rescale b P) * onePlusSeries_mul_eq_one s A N hN
  have h := congrArg (PowerSeries.coeff k) hkey
  rw [map_sub, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h
  simp only [E, coeff_euler, P, PowerSeries.coeff_mk, onePlusSeries, a, b, ← map_pow,
    ← Algebra.smul_def] at h
  rw [← sub_smul] at h
  rw [h]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [sum_range_succ', Nat.cast_zero, zero_mul, zero_mul, add_zero, sum_range_succ,
    sum_Ico_eq_sum_range]
  simp only [Nat.sub_self, Nat.succ_ne_zero, if_false, if_true, mul_one, Nat.add_sub_cancel,
    smul_sub, smul_sum, Nat.succ_eq_add_one]
  rw [sub_eq_add_neg, add_comm, ← sum_neg_distrib]
  refine congrArg₂ (· + ·) ?_ (sum_congr rfl fun i hi => ?_)
  · rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul K, smul_comm]
  · rw [mem_range] at hi
    rw [if_neg (by omega), show 1 + i = i + 1 by omega,
      show m + 1 - (i + 1) = m - i by omega, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul K,
      smul_mul_smul_comm, smul_mul_assoc]
    simp only [smul_smul, mul_neg]
    ring_nf
    rw [neg_smul]

end Series

section Trace

open HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram

variable {K : Type} [Field K] [CharZero K] {x s : Kˣ} {z : K}
  (hz : z = (s : K) - ((s⁻¹ : Kˣ) : K)) {C : Type*} [AddCommGroup C] [Module K C]

/-- A closed normalised element of Aiston and Morton is the value at a matrix unit. -/
theorem eq_apply_matUnit_of_smul_eq (hs : Transcendental ℤ (s : K)) (ht : Admissible (s * s))
    (τ : ∀ n, SkeinAlgebra K ((x⁻¹ : Kˣ) : K) z n →ₗ[K] C)
    (htr : ∀ (n : ℕ) (α β : Braid.BraidGroup n),
      τ n (SkeinAlgebra.ofBraid _ _ (α * β)) = τ n (SkeinAlgebra.ofBraid _ _ (β * α)))
    {ν : YoungDiagram} {n : ℕ} (h : ν.cells.card = n) {α : K} (hα : α ≠ 0)
    (hsq : braidSkeinClass ((x⁻¹ : Kˣ) : K) z n (aistonMortonAt x s ν h) *
        braidSkeinClass ((x⁻¹ : Kˣ) : K) z n (aistonMortonAt x s ν h) =
      α • braidSkeinClass ((x⁻¹ : Kˣ) : K) z n (aistonMortonAt x s ν h))
    {Q : C} (hQ : α • Q = τ n (braidSkeinClass ((x⁻¹ : Kˣ) : K) z n (aistonMortonAt x s ν h)))
    {U : Std n} (hU : U.shape = ν) :
    Q = τ n (heckeToSkein x s hz n (matUnit ht U U)) := by
  obtain ⟨P, q, hP, hq, hφq⟩ := exists_normalised_heckeElt (C := C) s hz hs ht ν h hsq
  let φ := (τ n).comp (heckeToSkein x s hz n).toLinearMap
  have hφ : ∀ a b, φ (a * b) = φ (b * a) := fun a b => by
    simp only [φ, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, map_mul]
    exact apply_mul_comm τ htr _ _ _
  show _ = φ (matUnit ht U U)
  rw [TorusPlethysm.map_matUnit_self_congr ht φ hφ (hU.trans hP.symm), ← hφq φ hφ]
  simp only [φ, LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, hq, map_smul, ← hQ,
    smul_smul, inv_mul_cancel₀ hα, one_smul]

end Trace

section Annulus

variable {K : Type} [Field K] [CharZero K] {v s : Kˣ}
  (τ : ∀ n, SkeinAlgebra K ((1⁻¹ : Kˣ) : K) ((s : K) - ↑s⁻¹) n →ₗ[K]
    FramedAnnulus.AnnulusAlgebra v s)
  (hτ : ∀ (n : ℕ) (w : List (Fin (n - 1) × Bool)),
    τ n (SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.mk n (FreeGroup.mk w))) =
      FramedAnnulus.closure _ _ _ w)
  (htr : ∀ (n : ℕ) (α β : Braid.BraidGroup n),
    τ n (SkeinAlgebra.ofBraid _ _ (α * β)) = τ n (SkeinAlgebra.ofBraid _ _ (β * α)))
  (hblock : ∀ (p m : ℕ) (hp : p ≤ m) (β : Braid.BraidGroup p),
    τ (m + 1) (SkeinAlgebra.ofBraid _ _ (SkeinAlgebra.castBraid (hp.trans (Nat.le_succ m)) β *
      SkeinAlgebra.cycleBraid m p)) =
        τ p (SkeinAlgebra.ofBraid _ _ β) *
          FramedAnnulus.windingClosure v s ((m - p : ℕ) + 1 : ℕ))
  (ι : MvPolynomial ℕ K →ₐ[K] FramedAnnulus.AnnulusAlgebra v s)
  (hι : ∀ μ, FramedAnnulus.IsIdempotentClosure v s μ (ι (schur K μ)))
  (hs : Transcendental ℤ (s : K))

open HeckeAlgebraB HeckeAlgebraB.ContentRep YoungDiagram

include hτ htr hι hs in
/-- The complete functions go to the closed symmetrisers. -/
theorem map_complete_eq_apply_rowIdempotent (ht : Admissible (s * s)) (n : ℕ) :
    ι (complete K (n : ℤ)) =
      τ n (heckeToSkein (1 : Kˣ) s rfl n (rowIdempotent ht n)) := by
  cases n with
  | zero =>
    rw [(rowIdempotent_one ht).1, map_one (heckeToSkein (1 : Kˣ) s rfl 0),
      apply_one_zero_strands v s τ hτ]
    simp [complete]
  | succ m =>
    have key : ∀ (ν : YoungDiagram) (n : ℕ), ν.cells.card = n → ∀ U : Std n, U.shape = ν →
        ι (schur K ν) = τ n (heckeToSkein (1 : Kˣ) s rfl n (matUnit ht U U)) := by
      rintro ν n rfl U hU
      obtain ⟨α, hα, hsq, hQ⟩ :=
        exists_smul_eq_apply_of_isIdempotentClosure _ (hτ _) (hι ν)
      rw [aistonMortonElement, mkAlgHom_eq_skeinClass, ← aistonMortonAt_self] at hsq hQ
      exact eq_apply_matUnit_of_smul_eq (x := (1 : Kˣ)) rfl hs ht τ htr rfl hα hsq hQ hU
    have hc : complete K ((m + 1 : ℕ) : ℤ) = X m := by
      rw [complete, if_neg (by omega), if_neg (by omega)]
      congr 1
    rw [hc, ← SmallDiagrams.schur_row_eq_X K (μ := (Std.row (m + 1)).shape)
      (SmallDiagrams.colLen_eq fun i => ?_) (by rw [Std.rowLen_shape_row, if_pos rfl]),
      key _ _ (Std.row (m + 1)).card_shape _ rfl, rowIdempotent]
    rw [YoungDiagram.mem_iff_lt_rowLen, Std.rowLen_shape_row]
    split_ifs with hi <;> omega

include hτ htr hblock hι hs in
/-- The recursion of the complete functions through the closed cycles. -/
theorem geom_smul_map_complete (m : ℕ) :
    (∑ k ∈ range (m + 1), ((s * s : Kˣ) : K) ^ k) • ι (complete K ((m + 1 : ℕ) : ℤ)) =
      ∑ i ∈ range (m + 1), ι (complete K ((m - i : ℕ) : ℤ)) *
        ((s : K) ^ i • FramedAnnulus.windingClosure v s ((i + 1 : ℕ) : ℤ)) := by
  obtain ⟨ht, -⟩ := admissible_and_injective_eval₂ hs
  simp only [map_complete_eq_apply_rowIdempotent τ hτ htr ι hι hs ht]
  rw [geom_smul_apply_rowIdempotent (μC := FramedSkeinAlgebra.mul Skein.annulusOrientation _ _ _)
    (e := 1) (a := fun j => FramedAnnulus.windingClosure v s ((j + 1 : ℕ) : ℤ)) s rfl
    (fun p => one_mul p) τ (apply_one_zero_strands v s τ hτ) htr hblock ht m]
  refine sum_congr rfl fun i _ => ?_
  rw [show ((1 : Kˣ)⁻¹ * s : Kˣ) = s by simp]
  rfl

include hτ htr hblock hι hs in
/-- **The power sums go to the elements `P_k`.** -/
theorem map_powerSum (k : ℕ) (hk : 0 < k) :
    ι (SymmetricFunction.powerSum K k) = FramedAnnulus.powerSum v s k := by
  classical
  let _ : CommRing (FramedAnnulus.AnnulusAlgebra v s) :=
    { (inferInstance : Ring (FramedAnnulus.AnnulusAlgebra v s)) with
      mul_comm := FramedSkeinAlgebra.mul_comm_annulus _ _ _ }
  have h := sub_smul_map_powerSum ι s (fun j => FramedAnnulus.windingClosure v s (j : ℤ))
    (fun j => FramedAnnulus.closure _ _ _ (FramedAnnulus.crossingWord j 0))
    (geom_smul_map_complete τ hτ htr hblock ι hι hs)
    (fun j hj => closure_crossingWord_zero v s hj) k hk
  rw [Nat.cast_smul_eq_nsmul, ← sum_closure_crossingWord] at h
  have hq : ((s : K) - ↑s⁻¹) * QuantumGroup.qInt s (k : ℤ) =
      (s : K) ^ k - (↑s⁻¹ : K) ^ k := by
    rw [QuantumGroup.sub_inv_mul_qInt]
    simp
  have hne : (s : K) ^ k - (↑s⁻¹ : K) ^ k ≠ 0 := fun e => hs.pow (show 0 < k + k by omega) (by
    have hs0 := s.ne_zero
    rw [Units.val_inv_eq_inv_val, inv_pow, sub_eq_zero] at e
    rw [pow_add]
    nth_rw 2 [e]
    rw [mul_inv_cancel₀ (pow_ne_zero k hs0)]
    exact isAlgebraic_one)
  rw [← hq] at h hne
  rw [mul_smul] at h
  rw [powerSum_eq_smul_sum, ← smul_right_injective _ (left_ne_zero_of_mul hne) h,
    inv_smul_smul₀ (right_ne_zero_of_mul hne)]

end Annulus

end SkeinStructure

end
