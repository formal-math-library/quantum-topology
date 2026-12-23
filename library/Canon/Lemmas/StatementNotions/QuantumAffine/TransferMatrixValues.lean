/-
Values of the quasi-R-matrix and of traces for the tests of transfer matrices.
-/
import Canon.Lemmas.GarsideBaxter.Transfer.Trace
import Canon.Lemmas.GarsideBaxter.Transfer.EigenSeries
import Canon.Lemmas.GarsideBaxter.Baxter.Restrict
import Canon.Lemmas.QuantumAffine.Borel.Nonvanishing
import Canon.Lemmas.QuantumAffine.WeightStrings
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.QuantumGroup.QuantumAffineTransferMatrix

/-!
# Values of the quasi-R-matrix

The components of a quasi-R-matrix along a simple root are those of a `q`-exponential, as in the
factorisation of the universal R-matrix.

## Main statements

* `StatementNotions.TransferMatrix.quasiRMatrix_apply_single_pow`.
* `StatementNotions.TransferMatrix.trace_eq_sum_blockTrace`.
* `StatementNotions.TransferMatrix.coeff_one_ratioUnit`.
-/

open QuantumGroup QuantumGroup.QuantumAffine
open scoped TensorProduct ModuleCat

namespace StatementNotions.TransferMatrix

/-- The linear term of `G(α z) / G(β z)`. -/
theorem coeff_one_ratioUnit (α β : ℂ) (G : PowerSeries ℂ) (hG : PowerSeries.constantCoeff G = 1) :
    PowerSeries.coeff 1 (GarsideBaxter.Transfer.ratioUnit 1 α β G hG : PowerSeries ℂ) =
      (α - β) * PowerSeries.coeff 1 G := by
  set R := GarsideBaxter.Transfer.ratioUnit 1 α β G hG with hR
  have h : (R : PowerSeries ℂ) * PowerSeries.rescale β G = PowerSeries.rescale α G := by
    have := congrArg Units.val (div_mul_cancel
      (Units.map (PowerSeries.C : ℂ →+* PowerSeries ℂ).toMonoidHom 1 *
        GarsideBaxter.Transfer.oneUnit (PowerSeries.rescale α G)
          ((GarsideBaxter.Transfer.constantCoeff_rescale α G).trans hG))
      (GarsideBaxter.Transfer.oneUnit (PowerSeries.rescale β G)
          ((GarsideBaxter.Transfer.constantCoeff_rescale β G).trans hG)))
    rw [Units.val_mul, Units.val_mul, map_one, Units.val_one, one_mul] at this
    rw [hR, GarsideBaxter.Transfer.ratioUnit, map_one]
    simpa [GarsideBaxter.Transfer.oneUnit] using this
  have h0 := congrArg PowerSeries.constantCoeff h
  rw [map_mul, GarsideBaxter.Transfer.constantCoeff_rescale,
    GarsideBaxter.Transfer.constantCoeff_rescale, hG, mul_one] at h0
  have h1 := congrArg (PowerSeries.coeff 1) h
  rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ] at h1
  simp [PowerSeries.coeff_rescale, hG, h0] at h1
  linear_combination h1

/-- A trace is the sum of the traces of the diagonal blocks. -/
theorem trace_eq_sum_blockTrace {ι V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    {p : ι → Submodule ℂ V} (hind : iSupIndep p) (htop : ⨆ i, p i = ⊤) (s : Finset ι)
    (hs : ∀ i ∉ s, p i = ⊥) (f : Module.End ℂ V) :
    LinearMap.trace ℂ V f = ∑ i ∈ s, GarsideBaxter.Transfer.blockTrace p i f := by
  classical
  have hid : (LinearMap.id : Module.End ℂ V) =
      ∑ i ∈ s, (p i).subtype ∘ₗ componentProjection p i := by
    refine GarsideBaxter.Transfer.ext_of_iSup_eq_top htop fun i v hv => ?_
    by_cases hi : i ∈ s
    · rw [LinearMap.sum_apply, Finset.sum_eq_single i (fun j _ hj => ?_) (fun hn => absurd hi hn)]
      · simp [GarsideBaxter.Transfer.componentProjection_apply_of_mem hind htop hv]
      · simp [GarsideBaxter.Transfer.componentProjection_apply_of_ne hind htop (Ne.symm hj) hv]
    · rw [hs i hi, Submodule.mem_bot] at hv
      simp [hv]
  calc LinearMap.trace ℂ V f
      = ∑ i ∈ s, LinearMap.trace ℂ V ((f ∘ₗ (p i).subtype) ∘ₗ componentProjection p i) := by
        conv_lhs => rw [← LinearMap.comp_id f, hid, ← Module.End.mul_eq_comp, Finset.mul_sum]
        rw [map_sum]
        rfl
    _ = _ := Finset.sum_congr rfl fun i _ => LinearMap.trace_comp_comm' _ _

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I) (q : ℂˣ)

omit [Fintype I] [DecidableEq I] in
/-- `[e, f^{k+1}]` in the quantum loop algebra. -/
theorem commutator_pow (i : I) (k : ℕ) :
    let v := qPow C q i
    let E := toLoop C q (x C q 1 i 0)
    let F := toLoop C q (x C q (-1) i 0)
    E * F ^ (k + 1) - F ^ (k + 1) * E = ((v : ℂ) - (v⁻¹ : ℂˣ))⁻¹ •
      ((((v ^ (-(k : ℤ)) : ℂˣ) : ℂ) * qInt v ((k : ℤ) + 1)) •
          (F ^ k * toLoop C q (QuantumAffine.k C q 1 i)) -
        (((v ^ (k : ℤ) : ℂˣ) : ℂ) * qInt v ((k : ℤ) + 1)) •
          (F ^ k * toLoop C q (QuantumAffine.k C q (-1) i))) := by
  intro v E F
  induction k with
  | zero =>
    have h := congrArg (toLoop C q) (x_zero_commutator (C := C) (q := q) i)
    simp only [map_sub, map_mul, map_smul] at h
    simpa using h
  | succ n ih =>
    set K := toLoop C q (QuantumAffine.k C q 1 i)
    set K' := toLoop C q (QuantumAffine.k C q (-1) i)
    have hKF : K * F = ((v ^ (-2 : ℤ) : ℂˣ) : ℂ) • (F * K) := by
      have := congrArg (toLoop C q) (k_mul_x (C := C) (q := q) (-1) i i 0)
      simpa [C.cartan_diag, map_smul, map_mul] using this
    have hKK : K' * K = 1 := by
      rw [← map_mul, show QuantumAffine.k C q (-1) i * QuantumAffine.k C q 1 i = 1 by
        simpa using k_mul_k_neg (C := C) (q := q) (-1) i, map_one]
    have hKK' : K * K' = 1 := by
      rw [← map_mul, show QuantumAffine.k C q 1 i * QuantumAffine.k C q (-1) i = 1 by
        simpa using k_mul_k_neg (C := C) (q := q) 1 i, map_one]
    have hK'F : K' * F = ((v ^ (2 : ℤ) : ℂˣ) : ℂ) • (F * K') := by
      have h1 := congrArg (fun z => K' * z * K') hKF
      simp only [← mul_assoc, hKK, one_mul, mul_smul_comm, smul_mul_assoc] at h1
      rw [mul_assoc (K' * F) K K', hKK', mul_one] at h1
      rw [h1, smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
        one_smul]
    have h1 := congrArg (toLoop C q) (x_zero_commutator (C := C) (q := q) i)
    simp only [map_sub, map_mul, map_smul] at h1
    set w := ((v : ℂ) - (v⁻¹ : ℂˣ))⁻¹
    have step : E * F ^ (n + 1 + 1) - F ^ (n + 1 + 1) * E =
        (E * F ^ (n + 1) - F ^ (n + 1) * E) * F + F ^ (n + 1) * (E * F - F * E) := by
      rw [pow_succ F (n + 1)]
      noncomm_ring
    have hFK : ∀ Z : QuantumLoop C q, F ^ n * Z * F = F ^ n * (Z * F) := fun Z => mul_assoc _ _ _
    have ha : (1 : ℂ) + ((v ^ (-(n : ℤ)) : ℂˣ) : ℂ) * qInt v ((n : ℤ) + 1) * ((v ^ (-2 : ℤ) : ℂˣ) : ℂ) =
        ((v ^ (-((n + 1 : ℕ) : ℤ)) : ℂˣ) : ℂ) * qInt v (((n + 1 : ℕ) : ℤ) + 1) := by
      rw [qInt_natCast_succ' v (n + 1)]
      have := v.ne_zero
      push_cast
      simp only [zpow_neg, zpow_add₀ this,
        zpow_natCast, zpow_one, zpow_two]
      field_simp
      ring
    have hb : (1 : ℂ) + ((v ^ (n : ℤ) : ℂˣ) : ℂ) * qInt v ((n : ℤ) + 1) * ((v ^ (2 : ℤ) : ℂˣ) : ℂ) =
        ((v ^ ((n + 1 : ℕ) : ℤ) : ℂˣ) : ℂ) * qInt v (((n + 1 : ℕ) : ℤ) + 1) := by
      rw [qInt_natCast_succ v (n + 1)]
      have := v.ne_zero
      push_cast
      simp only [zpow_neg, zpow_add₀ this,
        zpow_natCast, zpow_one, zpow_two]
      field_simp
      ring
    rw [step, ih, h1, smul_mul_assoc, sub_mul, smul_mul_assoc, smul_mul_assoc, hFK, hFK, hKF, hK'F,
      mul_smul_comm, mul_smul_comm, ← mul_assoc, ← mul_assoc, ← pow_succ, mul_smul_comm,
      mul_sub, ← ha, ← hb]
    module

/-- **The string of a simple root.** The components of a quasi-R-matrix along `α_i` are those of
the `q`-exponential `∑_k (-1)^k q_i^{-k(k-1)/2} (q_i - q_i⁻¹)^k / [k]! e_i^k ⊗ f_i^k`. -/
theorem quasiRMatrix_apply_single_pow (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    {Θ : (Option I → ℕ) → borel C q ⊗[ℂ] QuantumLoop C q} (hΘ : IsQuasiRMatrix C q Θ)
    (i : I) (k : ℕ) :
    Θ (Pi.single (some i) k) =
      ((-((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ))) ^ k /
          ((qPow C q i : ℂ) ^ k.choose 2 * ∏ r ∈ Finset.range k, qInt (qPow C q i) ((r : ℤ) + 1))) •
        ((Borel.e C q i ^ k) ⊗ₜ[ℂ] (toLoop C q (x C q (-1) i 0) ^ k)) := by
  obtain ⟨e₀, f₀, hp, h0, hmem, hrel⟩ := hΘ
  set v := qPow C q i
  set F := toLoop C q (x C q (-1) i 0)
  induction k with
  | zero => simp [h0, Algebra.TensorProduct.one_def]
  | succ n ih =>
    obtain ⟨c, hc⟩ : ∃ c : ℂ, c • ((Borel.e C q i ^ (n + 1)) ⊗ₜ[ℂ] (F ^ (n + 1))) =
        Θ (Pi.single (some i) (n + 1)) := by
      refine Submodule.mem_span_singleton.1 ((Submodule.span_le.2 ?_) (hmem _))
      rintro _ ⟨l, l', hl, hl', rfl⟩
      have key : ∀ l : List (Option I),
          (∀ p, l.count p = (Pi.single (some i) (n + 1) : Option I → ℕ) p) →
            l = List.replicate (n + 1) (some i) := by
        intro l hl
        have hmem : ∀ p ∈ l, p = some i := fun p hp => by
          by_contra hne
          have := List.count_pos_iff.2 hp
          rw [hl, Pi.single_eq_of_ne hne] at this
          omega
        have hlen := hl (some i)
        rw [Pi.single_eq_same, List.count_eq_length.2 fun p hp => (hmem p hp).symm] at hlen
        exact List.eq_replicate_iff.2 ⟨hlen, hmem⟩
      rw [key l hl, key l' hl']
      simp [List.map_replicate, List.prod_replicate, nodeE, nodeF, F,
        Submodule.mem_span_singleton_self]
    have e := (hrel (Pi.single (some i) (n + 1)) (some i)).1
    have hsub : (Pi.single (some i) (n + 1) - Pi.single (some i) 1 : Option I → ℕ) =
        Pi.single (some i) n := funext fun p => by
      rcases eq_or_ne p (some i) with rfl | hne
      · simp
      · simp [hne]
    rw [IntertwinesCoproduct, if_neg (by simp), hsub, ih, ← hc] at e
    set c' := ((-((v : ℂ) - (v⁻¹ : ℂˣ))) ^ n /
      ((v : ℂ) ^ n.choose 2 * ∏ r ∈ Finset.range n, qInt v ((r : ℤ) + 1)))
    simp only [nodeE, nodeK, smul_mul_assoc, mul_smul_comm] at e
    erw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
      ← pow_succ, ← pow_succ'] at e
    have hE : Borel.e C q i ^ (n + 1) ≠ 0 := fun h => toLoop_x_pos_pow_ne_zero hC hq i 0 (n + 1)
      (by simpa [Borel.e] using congrArg Subtype.val h)
    obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hE
    have e' := congrArg ((TensorProduct.lid ℂ (QuantumLoop C q)).toLinearMap ∘ₗ
      LinearMap.rTensor (QuantumLoop C q) φ) e
    simp only [LinearMap.comp_apply, map_add, map_smul, LinearMap.rTensor_tmul,
      LinearEquiv.coe_coe, TensorProduct.lid_tmul, hφ, one_smul] at e'
    simp only [Borel.e, Borel.k] at e'
    set E := toLoop C q (x C q 1 i 0)
    set K := toLoop C q (QuantumAffine.k C q 1 i)
    set K' := toLoop C q (QuantumAffine.k C q (-1) i)
    have hcomm : E * F ^ (n + 1) - F ^ (n + 1) * E = _ := commutator_pow C q i n
    have hKF : ∀ j : ℕ, K * F ^ j = ((v ^ (-2 * (j : ℤ)) : ℂˣ) : ℂ) • (F ^ j * K) := by
      intro j
      induction j with
      | zero => simp
      | succ j ihj =>
        have h2 : K * F = ((v ^ (-2 : ℤ) : ℂˣ) : ℂ) • (F * K) := by
          have := congrArg (toLoop C q) (k_mul_x (C := C) (q := q) (-1) i i 0)
          simpa [C.cartan_diag, map_smul, map_mul] using this
        rw [pow_succ, ← mul_assoc, ihj, smul_mul_assoc, mul_assoc, h2, mul_smul_comm, smul_smul,
          ← Units.val_mul, ← zpow_add, mul_assoc]
        congr 3
        push_cast
        ring
    have hvn : ¬ IsOfFinOrder v := fun h => hq (h.of_pow (C.d_pos i).ne')
    have hw : (v : ℂ) - ((v⁻¹ : ℂˣ) : ℂ) ≠ 0 := by
      rw [Units.val_inv_eq_inv_val]
      exact _root_.QuantumAffine.sub_inv_ne_zero_of_not_isOfFinOrder hvn
    set β := ((v ^ (n : ℤ) : ℂˣ) : ℂ) * qInt v ((n : ℤ) + 1)
    have hα : ((v ^ (-(n : ℤ)) : ℂˣ) : ℂ) * qInt v ((n : ℤ) + 1) =
        ((v ^ (-2 * (n : ℤ)) : ℂˣ) : ℂ) * β := by
      rw [← mul_assoc, ← Units.val_mul, ← zpow_add]
      congr 3
      ring
    have hy : (c * β * ((v : ℂ) - (v⁻¹ : ℂˣ))⁻¹ + c') •
        (F ^ n * K' - ((v ^ (-2 * (n : ℤ)) : ℂˣ) : ℂ) • (F ^ n * K)) = 0 := by
      rw [hα] at hcomm
      have e'' : c • (F ^ (n + 1) * E) + c' • (F ^ n * K') -
          (c • (E * F ^ (n + 1)) + c' • (K * F ^ n)) = 0 := sub_eq_zero.2 e'
      rw [hKF n] at e''
      linear_combination (norm := module) e'' + c • hcomm
    have hne : F ^ n * K' - ((v ^ (-2 * (n : ℤ)) : ℂˣ) : ℂ) • (F ^ n * K) ≠ 0 := by
      intro h
      have hqn : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1 := fun m hm h =>
        hq (isOfFinOrder_iff_pow_eq_one.2 ⟨m, Nat.pos_of_ne_zero hm, h⟩)
      obtain ⟨M, u, hu, he, hk⟩ := exists_typeOne_highest (q := q) hC hqn
        (x := fun _ => ((n : ℤ) + 1)) fun _ => by positivity
      have h2 : M.loopEnd (F ^ n * K' - ((v ^ (-2 * (n : ℤ)) : ℂˣ) : ℂ) • (F ^ n * K)) u = 0 := by
        rw [h, map_zero, LinearMap.zero_apply]
      simp only [F, K, K', ← map_pow, ← map_mul, ← map_smul, ← map_sub,
        GarsideBaxter.Baxter.loopEnd_toLoop_apply, sub_smul, smul_assoc, mul_smul] at h2
      have hk' : QuantumAffine.k C q (-1) i • u = ((v ^ (-((n : ℤ) + 1)) : ℂˣ) : ℂ) • u := by
        have e := congrArg (QuantumAffine.k C q (-1) i • ·) (hk i)
        simp only [← mul_smul (QuantumAffine.k C q (-1) i), show QuantumAffine.k C q (-1) i *
          QuantumAffine.k C q 1 i = 1 by simpa using k_mul_k_neg (C := C) (q := q) (-1) i,
          one_smul, smul_comm (QuantumAffine.k C q (-1) i) ((_ : ℂˣ) : ℂ)] at e
        conv_rhs => rw [e]
        rw [smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
          one_smul]
      rw [hk', hk i, smul_comm (_ ^ n) ((_ : ℂˣ) : ℂ), smul_comm (_ ^ n) ((_ : ℂˣ) : ℂ),
        smul_smul, ← sub_smul] at h2
      refine x_neg_pow_smul_ne_zero hu he hk i hvn n (by simp) ((smul_eq_zero.1 h2).resolve_left ?_)
      refine sub_ne_zero.2 ?_
      intro h3
      rw [← Units.val_mul, ← zpow_add] at h3
      have := injective_zpow_iff_not_isOfFinOrder.2 hvn (Units.ext h3)
      omega
    have h3 := (smul_eq_zero.1 hy).resolve_right hne
    have hqi : ∀ r : ℕ, qInt v ((r : ℤ) + 1) ≠ 0 := fun r h => by
      have := sub_inv_mul_qInt v ((r : ℤ) + 1)
      rw [h, mul_zero, eq_comm, sub_eq_zero] at this
      have := injective_zpow_iff_not_isOfFinOrder.2 hvn (Units.ext this)
      omega
    rw [← hc]
    congr 1
    have hP : ∏ r ∈ Finset.range n, qInt v ((r : ℤ) + 1) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun r _ => hqi r
    rw [Finset.prod_range_succ, Nat.choose_succ_succ', Nat.choose_one_right, pow_succ]
    simp only [β, c', zpow_natCast, Units.val_pow_eq_pow_val] at h3
    have hv0 := v.ne_zero
    have := hqi n
    field_simp at h3 ⊢
    linear_combination h3

end StatementNotions.TransferMatrix
