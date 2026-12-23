/-
Lemmas on the quantum Casimir operator.
-/
import Canon.Published3.QuantumGroup.Casimir
import Canon.Lemmas.Links3.QuantumGroup.RaisingWords
import Canon.Lemmas.QuantumGroup.AntipodeCopInverse
import Canon.Lemmas.QuantumGroup.CanonicalDer

/-!
# Lemmas on the quantum Casimir operator

* `casimirTerm_zero`, `casimirTerm_single`: `Ω_0 = 1` and `Ω_i = (v_i - v_i⁻¹) F_i K_i E_i`.
* `quantumCasimir_K_smul`: the operator commutes with the torus.
* `K_smul_quantumCasimir_E_smul`, `quantumCasimir_F_smul`: `K_i Ω E_i = K_i⁻¹ E_i Ω` and
  `Ω F_i = F_i K_i Ω K_i`.
* `quantumCasimir_of_E_smul_eq_zero`: it fixes the vectors killed by all the `E_i`.
* `isPositivelyBounded_of_span`: highest weight modules are positively bounded.
-/

namespace Published3.QuantumGroup

open Published.QuantumGroup _root_.QuantumGroup

/-- A sum over all degrees of a function that vanishes where `α_i` does not occur may be taken over
the degrees `ν + α_i`. -/
theorem finsum_add_single {I : Type*} {M : Type*} [AddCommMonoid M] (i : I) {D : (I →₀ ℕ) → M}
    (h : ∀ ν, ν i = 0 → D ν = 0) :
    ∑ᶠ ν : I →₀ ℕ, D (ν + Finsupp.single i 1) = ∑ᶠ ν, D ν := by
  have hinj : Function.Injective fun ν : I →₀ ℕ => ν + Finsupp.single i 1 :=
    add_left_injective _
  rw [← finsum_mem_range hinj, ← finsum_mem_univ D]
  refine finsum_mem_inter_support_eq' D _ _ fun ν hν => ⟨fun _ => trivial, fun _ => ?_⟩
  have h1 : ν i ≠ 0 := fun h0 => hν (h ν h0)
  exact ⟨ν - Finsupp.single i 1,
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr h1))⟩

/-- If `A ν = B ν` wherever `α_i` does not occur in `ν`, the sum over all `ν` of the numbers
`A (ν + α_i) - B (ν + α_i) + B ν` is the sum of the `A ν`. -/
theorem finsum_add_single_sub {I : Type*} {M : Type*} [AddCommGroup M] (i : I)
    {A B : (I →₀ ℕ) → M} (hA : (Function.support A).Finite) (hB : (Function.support B).Finite)
    (h : ∀ ν, ν i = 0 → A ν - B ν = 0) :
    ∑ᶠ ν : I →₀ ℕ, ((A (ν + Finsupp.single i 1) - B (ν + Finsupp.single i 1)) + B ν) =
      ∑ᶠ ν, A ν := by
  have hinj : Function.Injective fun ν : I →₀ ℕ => ν + Finsupp.single i 1 :=
    add_left_injective _
  have hfin : (Function.support fun ν : I →₀ ℕ =>
      A (ν + Finsupp.single i 1) - B (ν + Finsupp.single i 1)).Finite := by
    refine ((hA.union hB).preimage hinj.injOn).subset fun ν hν => ?_
    by_contra h1
    rw [Set.mem_preimage, Set.mem_union, not_or, Function.notMem_support,
      Function.notMem_support] at h1
    exact hν (show A (ν + Finsupp.single i 1) - B (ν + Finsupp.single i 1) = 0 by
      rw [h1.1, h1.2, sub_zero])
  rw [finsum_add_distrib hfin hB, finsum_add_single i (D := fun ν => A ν - B ν) h,
    finsum_sub_distrib hA hB, sub_add_cancel]

section Sandwich

variable {I : Type*} {C : CartanDatum I} {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ)

/-- The linear map `x ⊗ y ↦ S(x⁻) u y⁺` from `f ⊗ f` to the quantum group, for an element `u`. -/
noncomputable def sandwich (u : Uq (RatFunc ℚ) lusztigParameter R) :
    TensorProduct (RatFunc ℚ) (LusztigAlgebraB C) (LusztigAlgebraB C) →ₗ[RatFunc ℚ]
      Uq (RatFunc ℚ) lusztigParameter R :=
  TensorProduct.lift
    ((LinearMap.mul (RatFunc ℚ) (Uq (RatFunc ℚ) lusztigParameter R)).compl₁₂
      (LinearMap.mulRight (RatFunc ℚ) u ∘ₗ Uq.antipodeCop (RatFunc ℚ) lusztigParameter R ∘ₗ
        (minusHom (Or.inr rfl) R).toLinearMap)
      (plusHom (Or.inr rfl) R).toLinearMap)

theorem sandwich_tmul (u : Uq (RatFunc ℚ) lusztigParameter R) (x y : LusztigAlgebraB C) :
    sandwich R u (x ⊗ₜ[RatFunc ℚ] y) =
      Uq.antipodeCop (RatFunc ℚ) lusztigParameter R (minusHom (Or.inr rfl) R x) * u *
        plusHom (Or.inr rfl) R y :=
  rfl

/-- The coefficient `(-1)^|ν| v_ν`. -/
noncomputable def casimirCoeff (C : CartanDatum I) (ν : I →₀ ℕ) : RatFunc ℚ :=
  (-1) ^ (ν.sum fun _ n => n) *
    ((lusztigParameter ^ (ν.sum fun i n => n * C.d i) : (RatFunc ℚ)ˣ) : RatFunc ℚ)

theorem casimirTerm_eq (ν : I →₀ ℕ) :
    casimirTerm R ν = casimirCoeff C ν • sandwich R 1 (LusztigAlgebraB.canonicalElement C ν) := by
  rw [casimirTerm, casimirCoeff]
  congr 1
  have h : sandwich R 1 = TensorProduct.lift
      ((LinearMap.mul (RatFunc ℚ) (Uq (RatFunc ℚ) lusztigParameter R)).compl₁₂
        (Uq.antipodeCop (RatFunc ℚ) lusztigParameter R ∘ₗ
          (minusHom (Or.inr rfl) R).toLinearMap)
        (plusHom (Or.inr rfl) R).toLinearMap) := by
    refine TensorProduct.ext' fun x y => ?_
    rw [sandwich_tmul, mul_one]
    rfl
  rw [h]

/-- The antipode reverses products. -/
theorem antipodeCop_mul (x y : Uq (RatFunc ℚ) lusztigParameter R) :
    Uq.antipodeCop (RatFunc ℚ) lusztigParameter R (x * y) =
      Uq.antipodeCop (RatFunc ℚ) lusztigParameter R y *
        Uq.antipodeCop (RatFunc ℚ) lusztigParameter R x :=
  (Uq.uniqueAntipodeCop (RatFunc ℚ) lusztigParameter R).default.2.1 x y

theorem antipodeCop_one : Uq.antipodeCop (RatFunc ℚ) lusztigParameter R 1 = 1 :=
  (Uq.uniqueAntipodeCop (RatFunc ℚ) lusztigParameter R).default.2.2.1

theorem antipodeCop_E (i : I) :
    Uq.antipodeCop (RatFunc ℚ) lusztigParameter R (Uq.E (RatFunc ℚ) lusztigParameter R i) =
      -(Uq.K (RatFunc ℚ) lusztigParameter R (-R.root i) *
        Uq.E (RatFunc ℚ) lusztigParameter R i) :=
  (Uq.uniqueAntipodeCop (RatFunc ℚ) lusztigParameter R).default.2.2.2.1 i

theorem antipodeCop_F (i : I) :
    Uq.antipodeCop (RatFunc ℚ) lusztigParameter R (Uq.F (RatFunc ℚ) lusztigParameter R i) =
      -(Uq.F (RatFunc ℚ) lusztigParameter R i *
        Uq.K (RatFunc ℚ) lusztigParameter R (R.root i)) :=
  (Uq.uniqueAntipodeCop (RatFunc ℚ) lusztigParameter R).default.2.2.2.2.1 i

theorem antipodeCop_K (μ : Λ) :
    Uq.antipodeCop (RatFunc ℚ) lusztigParameter R (Uq.K (RatFunc ℚ) lusztigParameter R μ) =
      Uq.K (RatFunc ℚ) lusztigParameter R (-μ) :=
  (Uq.uniqueAntipodeCop (RatFunc ℚ) lusztigParameter R).default.2.2.2.2.2.1 μ

theorem sandwich_map_id_mulRight (u : Uq (RatFunc ℚ) lusztigParameter R) (i : I)
    (t : TensorProduct (RatFunc ℚ) (LusztigAlgebraB C) (LusztigAlgebraB C)) :
    sandwich R u (TensorProduct.map LinearMap.id
      (LinearMap.mulRight (RatFunc ℚ) (LusztigAlgebraB.theta C i)) t) =
      sandwich R u t * Uq.E (RatFunc ℚ) lusztigParameter R i := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [TensorProduct.map_tmul, sandwich_tmul, sandwich_tmul, LinearMap.id_apply,
      LinearMap.mulRight_apply, map_mul, plusHom_theta, mul_assoc _ (plusHom _ R y)]
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, add_mul]

theorem sandwich_map_id_mulLeft (u : Uq (RatFunc ℚ) lusztigParameter R) (i : I)
    (t : TensorProduct (RatFunc ℚ) (LusztigAlgebraB C) (LusztigAlgebraB C)) :
    sandwich R u (TensorProduct.map LinearMap.id
      (LinearMap.mulLeft (RatFunc ℚ) (LusztigAlgebraB.theta C i)) t) =
      sandwich R (u * Uq.E (RatFunc ℚ) lusztigParameter R i) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [TensorProduct.map_tmul, sandwich_tmul, sandwich_tmul, LinearMap.id_apply,
      LinearMap.mulLeft_apply, map_mul, plusHom_theta]
    noncomm_ring
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add]

theorem sandwich_map_mulRight_id (u : Uq (RatFunc ℚ) lusztigParameter R) (i : I)
    (t : TensorProduct (RatFunc ℚ) (LusztigAlgebraB C) (LusztigAlgebraB C)) :
    sandwich R u (TensorProduct.map
      (LinearMap.mulRight (RatFunc ℚ) (LusztigAlgebraB.theta C i)) LinearMap.id t) =
      -(Uq.F (RatFunc ℚ) lusztigParameter R i * Uq.K (RatFunc ℚ) lusztigParameter R (R.root i) *
        sandwich R u t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [TensorProduct.map_tmul, sandwich_tmul, sandwich_tmul, LinearMap.id_apply,
      LinearMap.mulRight_apply, map_mul, minusHom_theta, antipodeCop_mul, antipodeCop_F]
    noncomm_ring
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, mul_add, neg_add]

theorem sandwich_map_mulLeft_id (u : Uq (RatFunc ℚ) lusztigParameter R) (i : I)
    (t : TensorProduct (RatFunc ℚ) (LusztigAlgebraB C) (LusztigAlgebraB C)) :
    sandwich R u (TensorProduct.map
      (LinearMap.mulLeft (RatFunc ℚ) (LusztigAlgebraB.theta C i)) LinearMap.id t) =
      -sandwich R (Uq.F (RatFunc ℚ) lusztigParameter R i *
        Uq.K (RatFunc ℚ) lusztigParameter R (R.root i) * u) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [TensorProduct.map_tmul, sandwich_tmul, sandwich_tmul, LinearMap.id_apply,
      LinearMap.mulLeft_apply, map_mul, minusHom_theta, antipodeCop_mul, antipodeCop_F]
    noncomm_ring
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, neg_add]

/-- The images under `x ⊗ y ↦ S(x⁻) y⁺` and `E_i` from the left. -/
theorem sandwich_K_mul_E_sub (i : I)
    (t : TensorProduct (RatFunc ℚ) (LusztigAlgebraB C) (LusztigAlgebraB C)) :
    sandwich R (Uq.K (RatFunc ℚ) lusztigParameter R (-R.root i) *
        Uq.E (RatFunc ℚ) lusztigParameter R i) t -
      Uq.K (RatFunc ℚ) lusztigParameter R (-R.root i) *
        Uq.E (RatFunc ℚ) lusztigParameter R i * sandwich R 1 t =
    (((lusztigParameter ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
        ((lusztigParameter ^ C.d i)⁻¹ : (RatFunc ℚ)ˣ))⁻¹ •
      (Uq.K (RatFunc ℚ) lusztigParameter R (R.root i) *
          sandwich R 1 (TensorProduct.map (LusztigAlgebraB.derRight C i) LinearMap.id t) -
        sandwich R (Uq.K (RatFunc ℚ) lusztigParameter R (-R.root i))
          (TensorProduct.map (LusztigAlgebraB.der C i) LinearMap.id t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    have h := congrArg (Uq.antipodeCop (RatFunc ℚ) lusztigParameter R) (minusHom_mul_E_sub R i x)
    rw [map_sub, antipodeCop_mul, antipodeCop_mul, antipodeCop_E, map_smul, map_sub,
      antipodeCop_mul, antipodeCop_mul, antipodeCop_K, antipodeCop_K, neg_neg] at h
    have h1 := congrArg (· * plusHom (Or.inr rfl) R y) h
    simp only [sandwich_tmul, TensorProduct.map_tmul, LinearMap.id_apply, mul_one]
    rw [smul_mul_assoc] at h1
    refine Eq.trans ?_ (h1.trans ?_)
    · noncomm_ring
    · congr 1
      noncomm_ring
  | add s t hs ht =>
    simp only [map_add, mul_add]
    rw [add_sub_add_comm, hs, ht, ← smul_add]
    congr 1
    abel

/-- The images under `x ⊗ y ↦ S(x⁻) y⁺` and `F_i` from the right. -/
theorem sandwich_mul_F_sub (i : I)
    (t : TensorProduct (RatFunc ℚ) (LusztigAlgebraB C) (LusztigAlgebraB C)) :
    sandwich R 1 t * Uq.F (RatFunc ℚ) lusztigParameter R i -
      sandwich R (Uq.F (RatFunc ℚ) lusztigParameter R i) t =
    (((lusztigParameter ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
        ((lusztigParameter ^ C.d i)⁻¹ : (RatFunc ℚ)ˣ))⁻¹ •
      (sandwich R 1 (TensorProduct.map LinearMap.id (LusztigAlgebraB.derRight C i) t) *
          Uq.K (RatFunc ℚ) lusztigParameter R (R.root i) -
        sandwich R (Uq.K (RatFunc ℚ) lusztigParameter R (-R.root i))
          (TensorProduct.map LinearMap.id (LusztigAlgebraB.der C i) t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    have h1 := congrArg (Uq.antipodeCop (RatFunc ℚ) lusztigParameter R
      (minusHom (Or.inr rfl) R x) * ·) (plusHom_mul_F_sub R i y)
    simp only [sandwich_tmul, TensorProduct.map_tmul, LinearMap.id_apply, mul_one]
    rw [mul_smul_comm] at h1
    refine Eq.trans ?_ (h1.trans ?_)
    · noncomm_ring
    · congr 1
      noncomm_ring
  | add s t hs ht =>
    simp only [map_add, add_mul]
    rw [add_sub_add_comm, hs, ht, ← smul_add]
    congr 1
    abel

/-- The coefficients satisfy `c_(ν+i) = -v_i c_ν`. -/
theorem casimirCoeff_add_single (ν : I →₀ ℕ) (i : I) :
    casimirCoeff C (ν + Finsupp.single i 1) =
      -((lusztigParameter ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) * casimirCoeff C ν := by
  classical
  rw [casimirCoeff, casimirCoeff, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_single_index rfl, Finsupp.sum_single_index (zero_mul _), one_mul, pow_succ,
    pow_add, Units.val_mul]
  ring

/-- The relation between the coefficients and the factors `(1 - q_i²) / (v_i - v_i⁻¹)`. -/
theorem casimirCoeff_add_single_mul (ν : I →₀ ℕ) (i : I) :
    casimirCoeff C (ν + Finsupp.single i 1) *
        ((((lusztigParameter ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
          ((lusztigParameter ^ C.d i)⁻¹ : (RatFunc ℚ)ˣ))⁻¹ *
            (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)) = -casimirCoeff C ν := by
  have hX : ((RatFunc.X : RatFunc ℚ) ^ C.d i) ≠ 0 := pow_ne_zero _ RatFunc.X_ne_zero
  have h1 : ((lusztigParameter ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      ((RatFunc.X : RatFunc ℚ) ^ C.d i)⁻¹ := by
    rw [inv_pow, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mk0]
  have h2 : (((lusztigParameter ^ C.d i)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ) =
      (RatFunc.X : RatFunc ℚ) ^ C.d i := by
    rw [inv_pow, inv_inv, Units.val_pow_eq_pow_val, Units.val_mk0]
  have h3 : (1 : RatFunc ℚ) - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2 ≠ 0 :=
    LusztigFree.one_sub_sq_ne_zero C i
  rw [casimirCoeff_add_single, h1, h2]
  generalize (RatFunc.X : RatFunc ℚ) ^ C.d i = x at *
  have h4 : x⁻¹ - x ≠ 0 := by
    intro h
    refine h3 ?_
    have h5 := congrArg (x * ·) h
    simp only [mul_sub, mul_inv_cancel₀ hX, mul_zero] at h5
    rw [pow_two]
    exact h5
  have h6 : x⁻¹ * ((x⁻¹ - x)⁻¹ * (1 - x ^ 2)) = 1 := by
    have h7 : 1 - x ^ 2 = x * (x⁻¹ - x) := by
      rw [mul_sub, mul_inv_cancel₀ hX, pow_two]
    rw [h7]
    field_simp
  linear_combination (-casimirCoeff C ν) * h6

/-- The terms of the quantum Casimir operator and `E_i`: with `P_ν` the sum of the
`S(x) K_i⁻¹ E_i y` in the place of the `S(x) y`,
`K_i Ω_ν E_i = K_i⁻¹ E_i Ω_(ν+i) - P_(ν+i) + P_ν`. -/
theorem K_mul_casimirTerm_mul_E (i : I) (ν : I →₀ ℕ) :
    Uq.K (RatFunc ℚ) lusztigParameter R (R.root i) * casimirTerm R ν *
        Uq.E (RatFunc ℚ) lusztigParameter R i =
      Uq.K (RatFunc ℚ) lusztigParameter R (-R.root i) * Uq.E (RatFunc ℚ) lusztigParameter R i *
          casimirTerm R (ν + Finsupp.single i 1) -
        casimirCoeff C (ν + Finsupp.single i 1) •
          sandwich R (Uq.K (RatFunc ℚ) lusztigParameter R (-R.root i) *
            Uq.E (RatFunc ℚ) lusztigParameter R i)
              (LusztigAlgebraB.canonicalElement C (ν + Finsupp.single i 1)) +
        casimirCoeff C ν •
          sandwich R (Uq.K (RatFunc ℚ) lusztigParameter R (-R.root i) *
            Uq.E (RatFunc ℚ) lusztigParameter R i) (LusztigAlgebraB.canonicalElement C ν) := by
  have h := sandwich_K_mul_E_sub R i (LusztigAlgebraB.canonicalElement C (ν + Finsupp.single i 1))
  rw [LusztigAlgebraB.map_derRight_id_canonicalElement, LusztigAlgebraB.map_der_id_canonicalElement,
    map_smul, map_smul, sandwich_map_id_mulRight, sandwich_map_id_mulLeft, mul_smul_comm,
    ← smul_sub, smul_smul] at h
  have h1 := congrArg (casimirCoeff C (ν + Finsupp.single i 1) • ·) h
  simp only [smul_smul, casimirCoeff_add_single_mul] at h1
  rw [casimirTerm_eq, casimirTerm_eq]
  rw [smul_sub, smul_sub, neg_smul, neg_smul] at h1
  simp only [mul_smul_comm, smul_mul_assoc]
  rw [mul_assoc (Uq.K _ _ _ _) (sandwich R 1 _)]
  rw [sub_eq_iff_eq_add] at h1
  rw [h1]
  abel

/-- The first term for a degree in which `α_i` does not occur: `K_i⁻¹ E_i Ω_ν = P_ν`. -/
theorem K_mul_E_mul_casimirTerm_of_eq_zero (i : I) {ν : I →₀ ℕ} (hν : ν i = 0) :
    Uq.K (RatFunc ℚ) lusztigParameter R (-R.root i) * Uq.E (RatFunc ℚ) lusztigParameter R i *
        casimirTerm R ν =
      casimirCoeff C ν •
        sandwich R (Uq.K (RatFunc ℚ) lusztigParameter R (-R.root i) *
          Uq.E (RatFunc ℚ) lusztigParameter R i) (LusztigAlgebraB.canonicalElement C ν) := by
  have h := sandwich_K_mul_E_sub R i (LusztigAlgebraB.canonicalElement C ν)
  rw [LusztigAlgebraB.map_derRight_id_canonicalElement_of_eq_zero C i hν,
    LusztigAlgebraB.map_der_id_canonicalElement_of_eq_zero C i hν, map_zero, map_zero, mul_zero,
    sub_zero, smul_zero, sub_eq_zero] at h
  rw [casimirTerm_eq, mul_smul_comm, h]

/-- The terms of the quantum Casimir operator and `F_i`: with `Q_ν` the sum of the `S(x) F_i y` in
the place of the `S(x) y`, `Ω_(ν+i) F_i - Q_(ν+i) = F_i K_i Ω_ν K_i - Q_ν`. -/
theorem casimirTerm_mul_F (i : I) (ν : I →₀ ℕ) :
    casimirTerm R (ν + Finsupp.single i 1) * Uq.F (RatFunc ℚ) lusztigParameter R i -
        casimirCoeff C (ν + Finsupp.single i 1) •
          sandwich R (Uq.F (RatFunc ℚ) lusztigParameter R i)
            (LusztigAlgebraB.canonicalElement C (ν + Finsupp.single i 1)) =
      Uq.F (RatFunc ℚ) lusztigParameter R i * Uq.K (RatFunc ℚ) lusztigParameter R (R.root i) *
          casimirTerm R ν * Uq.K (RatFunc ℚ) lusztigParameter R (R.root i) -
        casimirCoeff C ν •
          sandwich R (Uq.F (RatFunc ℚ) lusztigParameter R i)
            (LusztigAlgebraB.canonicalElement C ν) := by
  have h := sandwich_mul_F_sub R i (LusztigAlgebraB.canonicalElement C (ν + Finsupp.single i 1))
  have hK : Uq.F (RatFunc ℚ) lusztigParameter R i *
      Uq.K (RatFunc ℚ) lusztigParameter R (R.root i) *
        Uq.K (RatFunc ℚ) lusztigParameter R (-R.root i) =
      Uq.F (RatFunc ℚ) lusztigParameter R i := by
    rw [mul_assoc, Uq.K_mul_K, add_neg_cancel, Uq.K_zero, mul_one]
  rw [LusztigAlgebraB.map_id_derRight_canonicalElement, LusztigAlgebraB.map_id_der_canonicalElement,
    map_smul, map_smul, sandwich_map_mulRight_id, sandwich_map_mulLeft_id, hK, smul_mul_assoc,
    ← smul_sub, smul_smul] at h
  have h1 := congrArg (casimirCoeff C (ν + Finsupp.single i 1) • ·) h
  simp only [smul_smul, casimirCoeff_add_single_mul] at h1
  rw [casimirTerm_eq, casimirTerm_eq]
  simp only [mul_smul_comm, smul_mul_assoc]
  rw [← smul_sub, h1, neg_smul, ← smul_neg, ← smul_sub]
  congr 1
  rw [neg_mul]
  abel

/-- The first term for a degree in which `α_i` does not occur: `Ω_ν F_i = Q_ν`. -/
theorem casimirTerm_mul_F_of_eq_zero (i : I) {ν : I →₀ ℕ} (hν : ν i = 0) :
    casimirTerm R ν * Uq.F (RatFunc ℚ) lusztigParameter R i =
      casimirCoeff C ν •
        sandwich R (Uq.F (RatFunc ℚ) lusztigParameter R i)
          (LusztigAlgebraB.canonicalElement C ν) := by
  have h := sandwich_mul_F_sub R i (LusztigAlgebraB.canonicalElement C ν)
  rw [LusztigAlgebraB.map_id_derRight_canonicalElement_of_eq_zero C i hν,
    LusztigAlgebraB.map_id_der_canonicalElement_of_eq_zero C i hν, map_zero, map_zero, zero_mul,
    sub_zero, smul_zero, sub_eq_zero] at h
  rw [casimirTerm_eq, smul_mul_assoc, h]

/-- The terms of the quantum Casimir operator commute with the torus. -/
theorem K_mul_casimirTerm (μ : Λ) (ν : I →₀ ℕ) :
    Uq.K (RatFunc ℚ) lusztigParameter R μ * casimirTerm R ν =
      casimirTerm R ν * Uq.K (RatFunc ℚ) lusztigParameter R μ := by
  obtain ⟨t, ht⟩ := LusztigAlgebraB.canonicalElement_mem_range C ν
  rw [casimirTerm_eq, ← ht, mul_smul_comm, smul_mul_assoc]
  congr 1
  clear ht
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    have hx := congrArg (Uq.antipodeCop (RatFunc ℚ) lusztigParameter R)
      (K_mul_minusHom (Or.inr rfl) R (-μ) x.2)
    have h0 : degreePairing R (-μ) ν = -degreePairing R μ ν := by
      simp [degreePairing, Finsupp.sum, map_neg]
    rw [map_smul, antipodeCop_mul, antipodeCop_mul, antipodeCop_K, neg_neg, h0, neg_neg] at hx
    have hy := K_mul_plusHom (Or.inr rfl) R μ y.2
    rw [TensorProduct.map_tmul, Submodule.subtype_apply, Submodule.subtype_apply, sandwich_tmul,
      mul_one, mul_assoc _ (plusHom _ R _), ← mul_assoc (Uq.K _ _ _ _)]
    have hy' : plusHom (Or.inr rfl) R (y : LusztigAlgebraB C) *
        Uq.K (RatFunc ℚ) lusztigParameter R μ =
        ((lusztigParameter ^ (-degreePairing R μ ν) : (RatFunc ℚ)ˣ) : RatFunc ℚ) •
          (Uq.K (RatFunc ℚ) lusztigParameter R μ * plusHom (Or.inr rfl) R (y : LusztigAlgebraB C)) := by
      rw [hy, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
        one_smul]
    rw [hy', mul_smul_comm, ← mul_assoc, hx, smul_mul_assoc, smul_smul, ← Units.val_mul,
      ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
  | add s t hs ht => rw [map_add, map_add, mul_add, hs, ht, add_mul]

/-- The term of degree zero is `1`. -/
theorem casimirTerm_zero : casimirTerm R 0 = 1 := by
  rw [casimirTerm_eq, LusztigAlgebraB.canonicalElement_zero, sandwich_tmul,
    map_one (minusHom _ R), map_one (plusHom _ R), antipodeCop_one, mul_one, mul_one, casimirCoeff, Finsupp.sum_zero_index, Finsupp.sum_zero_index,
    pow_zero, pow_zero, Units.val_one, one_mul, one_smul]

/-- The term of degree `α_i` is `(v_i - v_i⁻¹) F_i K_i E_i`. -/
theorem casimirTerm_single (i : I) :
    casimirTerm R (Finsupp.single i 1) =
      (((lusztigParameter ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
          ((lusztigParameter ^ C.d i)⁻¹ : (RatFunc ℚ)ˣ)) •
        (Uq.F (RatFunc ℚ) lusztigParameter R i * Uq.K (RatFunc ℚ) lusztigParameter R (R.root i) *
          Uq.E (RatFunc ℚ) lusztigParameter R i) := by
  have h := casimirCoeff_add_single_mul (C := C) 0 i
  have h0 : casimirCoeff C 0 = 1 := by
    rw [casimirCoeff, Finsupp.sum_zero_index, Finsupp.sum_zero_index, pow_zero, pow_zero,
      Units.val_one, one_mul]
  rw [zero_add, h0] at h
  rw [casimirTerm_eq, LusztigAlgebraB.canonicalElement_single, map_smul, smul_smul, sandwich_tmul,
    minusHom_theta, plusHom_theta, antipodeCop_F, mul_one, neg_mul, smul_neg, ← neg_smul]
  congr 1
  generalize ((lusztigParameter ^ C.d i : (RatFunc ℚ)ˣ) : RatFunc ℚ) -
    ((lusztigParameter ^ C.d i)⁻¹ : (RatFunc ℚ)ˣ) = c at *
  have hc : c ≠ 0 := by
    rintro rfl
    rw [inv_zero, zero_mul, mul_zero] at h
    exact absurd h (by norm_num)
  have h1 := congrArg (c * ·) h
  field_simp at h1
  linear_combination -h1

end Sandwich

section Operator

variable {I : Type*} {C : CartanDatum I} {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ)
variable {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
  [Module (Uq (RatFunc ℚ) lusztigParameter R) M]
  [IsScalarTower (RatFunc ℚ) (Uq (RatFunc ℚ) lusztigParameter R) M]
variable (hM : IsPositivelyBounded lusztigParameter R M)

/-- The quantum Casimir operator is the sum of its terms. -/
theorem quantumCasimir_apply (m : M) :
    quantumCasimir R hM m = ∑ᶠ ν : I →₀ ℕ, casimirTerm R ν • m :=
  rfl

include hM in
/-- On a positively bounded module only finitely many degrees of the sums `∑ S(x) u y` act on a
vector by a non-zero value. -/
theorem finite_support_sandwich_smul (u : Uq (RatFunc ℚ) lusztigParameter R) (m : M) :
    (Function.support fun ν : I →₀ ℕ =>
      (casimirCoeff C ν • sandwich R u (LusztigAlgebraB.canonicalElement C ν)) • m).Finite := by
  refine (hM m).subset fun ν hν => ?_
  by_contra h
  refine hν ?_
  have h1 : ∀ w : List I, LusztigFree.weight w = ν →
      (w.map (Uq.E (RatFunc ℚ) lusztigParameter R)).prod • m = 0 := fun w hw => by
    by_contra h2
    exact h ⟨w, hw, h2⟩
  obtain ⟨t, ht⟩ := LusztigAlgebraB.canonicalElement_mem_range C ν
  show (casimirCoeff C ν • sandwich R u (LusztigAlgebraB.canonicalElement C ν)) • m = 0
  rw [← ht, smul_assoc]
  refine smul_eq_zero_of_right _ ?_
  clear ht
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, zero_smul]
  | tmul a b =>
    rw [TensorProduct.map_tmul, sandwich_tmul, mul_smul]
    exact (congrArg _ (plusHom_smul_eq_zero R h1 b.2)).trans (smul_zero _)
  | add s t hs ht => rw [map_add, map_add, add_smul, hs, ht, add_zero]

/-- The quantum Casimir operator commutes with the torus. -/
theorem quantumCasimir_K_smul (μ : Λ) (m : M) :
    quantumCasimir R hM (Uq.K (RatFunc ℚ) lusztigParameter R μ • m) =
      Uq.K (RatFunc ℚ) lusztigParameter R μ • quantumCasimir R hM m := by
  rw [quantumCasimir_apply, quantumCasimir_apply,
    smul_finsum' _ (finite_support_casimirTerm_smul R hM m)]
  refine finsum_congr fun ν => ?_
  rw [← mul_smul, ← mul_smul, K_mul_casimirTerm]

/-- The quantum Casimir operator fixes the vectors killed by all the `E_i`. -/
theorem quantumCasimir_of_E_smul_eq_zero {m : M}
    (hm : ∀ i, Uq.E (RatFunc ℚ) lusztigParameter R i • m = 0) : quantumCasimir R hM m = m := by
  rw [quantumCasimir_apply, finsum_eq_single _ 0, casimirTerm_zero, one_smul]
  intro ν hν
  refine casimirTerm_smul_eq_zero R fun w hw => ?_
  rcases List.eq_nil_or_concat w with rfl | ⟨w, i, rfl⟩
  · exact absurd hw.symm (by simpa [LusztigFree.weight_nil] using hν)
  · rw [List.concat_eq_append, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, mul_smul, hm, smul_zero]

/-- `K_i Ω E_i = K_i⁻¹ E_i Ω` for the quantum Casimir operator `Ω`. -/
theorem K_smul_quantumCasimir_E_smul (i : I) (m : M) :
    Uq.K (RatFunc ℚ) lusztigParameter R (R.root i) •
        quantumCasimir R hM (Uq.E (RatFunc ℚ) lusztigParameter R i • m) =
      (Uq.K (RatFunc ℚ) lusztigParameter R (-R.root i) * Uq.E (RatFunc ℚ) lusztigParameter R i) •
        quantumCasimir R hM m := by
  set u := Uq.K (RatFunc ℚ) lusztigParameter R (-R.root i) *
    Uq.E (RatFunc ℚ) lusztigParameter R i with hu
  set P : (I →₀ ℕ) → M := fun ν =>
    (casimirCoeff C ν • sandwich R u (LusztigAlgebraB.canonicalElement C ν)) • m with hP
  set B : (I →₀ ℕ) → M := fun ν => u • casimirTerm R ν • m with hB
  have hPfin : (Function.support P).Finite := finite_support_sandwich_smul R hM u m
  have hBfin : (Function.support B).Finite :=
    (finite_support_casimirTerm_smul R hM m).subset fun ν hν h => hν (by
      show u • casimirTerm R ν • m = 0
      rw [show casimirTerm R ν • m = 0 from h, smul_zero])
  have hD0 : ∀ ν, ν i = 0 → B ν - P ν = 0 := fun ν hν => by
    rw [sub_eq_zero]
    show u • casimirTerm R ν • m = _
    rw [← mul_smul, hu, K_mul_E_mul_casimirTerm_of_eq_zero R i hν]
  have hA : ∀ ν, Uq.K (RatFunc ℚ) lusztigParameter R (R.root i) • casimirTerm R ν •
      Uq.E (RatFunc ℚ) lusztigParameter R i • m =
        (B (ν + Finsupp.single i 1) - P (ν + Finsupp.single i 1)) + P ν := fun ν => by
    rw [← mul_smul, ← mul_smul, K_mul_casimirTerm_mul_E, add_smul, sub_smul, mul_smul]
  rw [quantumCasimir_apply, quantumCasimir_apply,
    smul_finsum' _ (finite_support_casimirTerm_smul R hM _),
    smul_finsum' _ (finite_support_casimirTerm_smul R hM _), finsum_congr hA,
    finsum_add_single_sub i hBfin hPfin hD0]

/-- `Ω F_i = F_i K_i Ω K_i` for the quantum Casimir operator `Ω`. -/
theorem quantumCasimir_F_smul (i : I) (m : M) :
    quantumCasimir R hM (Uq.F (RatFunc ℚ) lusztigParameter R i • m) =
      (Uq.F (RatFunc ℚ) lusztigParameter R i * Uq.K (RatFunc ℚ) lusztigParameter R (R.root i)) •
        quantumCasimir R hM (Uq.K (RatFunc ℚ) lusztigParameter R (R.root i) • m) := by
  set u := Uq.F (RatFunc ℚ) lusztigParameter R i *
    Uq.K (RatFunc ℚ) lusztigParameter R (R.root i) with hu
  set Q : (I →₀ ℕ) → M := fun ν =>
    (casimirCoeff C ν • sandwich R (Uq.F (RatFunc ℚ) lusztigParameter R i)
      (LusztigAlgebraB.canonicalElement C ν)) • m with hQ
  set A : (I →₀ ℕ) → M := fun ν =>
    casimirTerm R ν • Uq.F (RatFunc ℚ) lusztigParameter R i • m with hA
  have hQfin : (Function.support Q).Finite := finite_support_sandwich_smul R hM _ m
  have hAfin : (Function.support A).Finite := finite_support_casimirTerm_smul R hM _
  have hD0 : ∀ ν, ν i = 0 → A ν - Q ν = 0 := fun ν hν => by
    rw [sub_eq_zero]
    show casimirTerm R ν • Uq.F (RatFunc ℚ) lusztigParameter R i • m = _
    rw [← mul_smul, casimirTerm_mul_F_of_eq_zero R i hν]
  have hB : ∀ ν, u • casimirTerm R ν • Uq.K (RatFunc ℚ) lusztigParameter R (R.root i) • m =
      (A (ν + Finsupp.single i 1) - Q (ν + Finsupp.single i 1)) + Q ν := fun ν => by
    have h := congrArg (· • m) (casimirTerm_mul_F R i ν)
    simp only [sub_smul, mul_smul] at h
    show _ = (casimirTerm R (ν + Finsupp.single i 1) • Uq.F (RatFunc ℚ) lusztigParameter R i • m -
      (casimirCoeff C (ν + Finsupp.single i 1) • sandwich R (Uq.F (RatFunc ℚ) lusztigParameter R i)
        (LusztigAlgebraB.canonicalElement C (ν + Finsupp.single i 1))) • m) + _
    rw [h, hu, mul_smul, sub_add_cancel]
  rw [quantumCasimir_apply, quantumCasimir_apply,
    smul_finsum' _ (finite_support_casimirTerm_smul R hM _), finsum_congr hB,
    finsum_add_single_sub i hAfin hQfin hD0]

end Operator

/-- A module generated by a weight vector killed by all the `E_i` is positively bounded. -/
theorem isPositivelyBounded_of_span {I : Type*} {C : CartanDatum I} {Λ : Type*} [AddCommGroup Λ]
    {R : LatticeDatum C Λ} {k : Type*} [Field k] {q : kˣ} {M : Type*} [AddCommGroup M] [Module k M]
    [Module (Uq k q R) M] [IsScalarTower k (Uq k q R) M] {wt : Λ →+ ℤ} {v : M}
    (hv : v ∈ weightSpace q R M wt) (hE : ∀ i, Uq.E k q R i • v = 0)
    (hspan : Submodule.span (Uq k q R) {v} = ⊤) : IsPositivelyBounded q R M :=
  finite_setOf_prod_E_smul_ne_zero hv hE hspan

end Published3.QuantumGroup
