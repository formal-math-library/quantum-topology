import Canon.RingTheory.AdicCompletion.Derived
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.Polynomial.Basic

noncomputable section

open CategoryTheory TensorProduct Polynomial

universe u

namespace NT.Witnesses.RingTheory.AdicCompletion.Derived

section generic

variable {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M]

theorem ι_mul_mem_succ {i : ℕ} (v : M) {z : ExteriorAlgebra R M} (hz : z ∈ ⋀[R]^i M) :
    ExteriorAlgebra.ι R v * z ∈ ⋀[R]^(i + 1) M := by
  change _ ∈ LinearMap.range (ExteriorAlgebra.ι R : M →ₗ[R] _) ^ (i + 1)
  rw [pow_succ']
  exact Submodule.mul_mem_mul (LinearMap.mem_range_self _ _) hz

theorem mem_zero_iff {z : ExteriorAlgebra R M} (hz : z ∈ ⋀[R]^0 M) :
    ∃ b : R, z = algebraMap R _ b := by
  change _ ∈ LinearMap.range (ExteriorAlgebra.ι R : M →ₗ[R] _) ^ 0 at hz
  rw [pow_zero] at hz
  obtain ⟨b, hb⟩ := Submodule.mem_one.1 hz
  exact ⟨b, hb.symm⟩

theorem mem_one_iff {z : ExteriorAlgebra R M} (hz : z ∈ ⋀[R]^1 M) :
    ∃ v : M, z = ExteriorAlgebra.ι R v := by
  change _ ∈ LinearMap.range (ExteriorAlgebra.ι R : M →ₗ[R] _) ^ 1 at hz
  rw [pow_one] at hz
  obtain ⟨v, hv⟩ := hz
  exact ⟨v, hv.symm⟩

theorem algebraMap_injective :
    Function.Injective (algebraMap R (ExteriorAlgebra R M)) :=
  (ExteriorAlgebra.algebraMap_leftInverse M).injective

theorem one_mem_koszulCycles (φ : Module.Dual R M) : (1 : ExteriorAlgebra R M) ∈ φ.koszulCycles 0 :=
  Submodule.mem_inf.2 ⟨by
    change _ ∈ LinearMap.range (ExteriorAlgebra.ι R : M →ₗ[R] _) ^ 0
    rw [pow_zero]
    exact Submodule.mem_one.2 ⟨1, map_one _⟩,
    LinearMap.mem_ker.2 (by rw [CliffordAlgebra.contractLeft_one])⟩

/-- The Koszul null-homotopy: `φ(v)` kills `H_i(Kos(φ))`. -/
theorem smul_mk_eq_zero (φ : Module.Dual R M) (i : ℕ) (v : M) (z : φ.koszulCycles i) :
    φ v • (Submodule.Quotient.mk z : φ.koszulHomology i) = 0 := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
  refine Submodule.mem_comap.2 (Submodule.mem_map.2 ⟨ExteriorAlgebra.ι R v * z.1,
    ι_mul_mem_succ v (Submodule.mem_inf.1 z.2).1, ?_⟩)
  rw [CliffordAlgebra.contractLeft_ι_mul, LinearMap.mem_ker.1 (Submodule.mem_inf.1 z.2).2,
    mul_zero, sub_zero]
  rfl

theorem linearCombination_mem_span {m : ℕ} (g : Fin m → R) (v : Fin m → R) :
    Fintype.linearCombination R g v ∈ Ideal.span (Set.range g) := by
  rw [Fintype.linearCombination_apply]
  exact Submodule.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

theorem span_smul_eq_zero {m : ℕ} (g : Fin m → R) (i : ℕ) {s : R}
    (hs : s ∈ Ideal.span (Set.range g))
    (y : Module.Dual.koszulHomology (Fintype.linearCombination R g) i) : s • y = 0 := by
  have hle : Ideal.span (Set.range g) ≤
      Module.annihilator R (Module.Dual.koszulHomology (Fintype.linearCombination R g) i) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Module.mem_annihilator]
    intro y
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have := smul_mk_eq_zero (Fintype.linearCombination R g) i (Pi.single j 1) z
    rwa [Fintype.linearCombination_apply_single, one_smul] at this
  exact Module.mem_annihilator.1 (hle hs) y

theorem tensor_cyclic {A B H : Type*} [CommRing A] [CommRing B] [Algebra A B] [AddCommGroup H]
    [Module A H] {h₀ : H} (hgen : ∀ h : H, ∃ a : A, h = a • h₀) (t : B ⊗[A] H) :
    ∃ b : B, t = b ⊗ₜ h₀ := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [TensorProduct.zero_tmul]⟩
  | tmul b h =>
    obtain ⟨a, rfl⟩ := hgen h
    exact ⟨a • b, (TensorProduct.smul_tmul a b h₀).symm⟩
  | add t u ht hu =>
    obtain ⟨b, rfl⟩ := ht
    obtain ⟨c, rfl⟩ := hu
    exact ⟨b + c, (TensorProduct.add_tmul b c h₀).symm⟩

end generic

section comparison

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] {n r : ℕ}

theorem koszulComparison_tmul (f : Fin n → A) (x : Fin r → B) (i : ℕ) (b : B)
    (z : Module.Dual.koszulCycles (Fintype.linearCombination A f) i)
    (w : Module.Dual.koszulCycles
      (Fintype.linearCombination B (_root_.RingTheory.appendSeq f x)) i)
    (hw : w.1 = _root_.RingTheory.koszulBaseChange A B n r z.1) :
    _root_.RingTheory.koszulComparison f x i (b ⊗ₜ Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (b • w) := by
  obtain ⟨w, hw'⟩ := w
  simp only at hw
  subst hw
  rw [_root_.RingTheory.koszulComparison, LinearMap.liftBaseChange_tmul,
    Submodule.Quotient.mk_smul]
  rfl

theorem span_smul_top_le_ker (f : Fin n → A) (x : Fin r → B) (i : ℕ) :
    Ideal.span (Set.range (_root_.RingTheory.appendSeq f x)) • ⊤ ≤
      LinearMap.ker (_root_.RingTheory.koszulComparison f x i) := by
  rw [Submodule.smul_le]
  intro s hs t _
  rw [LinearMap.mem_ker, map_smul]
  exact span_smul_eq_zero _ i hs _

end comparison

section model

local notation "φB" => Fintype.linearCombination (ZMod 4)[X]
  (_root_.RingTheory.appendSeq ![(2 : ZMod 4)] ![(X : (ZMod 4)[X])])
local notation "e₀" => (Pi.single 0 1 : Fin (1 + 1) → (ZMod 4)[X])
local notation "e₁" => (Pi.single 1 1 : Fin (1 + 1) → (ZMod 4)[X])
local notation "ιB" => ExteriorAlgebra.ι (ZMod 4)[X]

theorem φB_apply (v : Fin (1 + 1) → (ZMod 4)[X]) : φB v = v 0 * 2 + v 1 * X := by
  rw [Fintype.linearCombination_apply, Fin.sum_univ_two]
  simp only [_root_.RingTheory.appendSeq, smul_eq_mul]
  rw [show (0 : Fin (1 + 1)) = Fin.castAdd 1 0 from rfl,
    show (1 : Fin (1 + 1)) = Fin.natAdd 1 0 from rfl, Fin.append_left, Fin.append_right]
  simp only [Matrix.cons_val_fin_one, algebraMap_eq]
  rfl

theorem vec_eq (v : Fin (1 + 1) → (ZMod 4)[X]) : v = v 0 • e₀ + v 1 • e₁ := by
  funext j; fin_cases j <;> simp

theorem poly_two {d : (ZMod 4)[X]} (h : d * 2 = 0) : ∃ d' : (ZMod 4)[X], d = d' * 2 := by
  have hm : d ∈ Ideal.map C (Ideal.span {(2 : ZMod 4)}) := by
    rw [Ideal.mem_map_C_iff]
    intro k
    have hk := congrArg (fun p => Polynomial.coeff p k) h
    simp only [coeff_zero] at hk
    rw [show (2 : (ZMod 4)[X]) = C 2 from rfl, coeff_mul_C] at hk
    rw [Ideal.mem_span_singleton']
    generalize d.coeff k = c at hk
    revert c; decide
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton'] at hm
  obtain ⟨d', hd'⟩ := hm
  exact ⟨d', by rw [← hd']; rfl⟩

theorem poly_cycle {v₀ v₁ : (ZMod 4)[X]} (h : v₀ * 2 + v₁ * X = 0) :
    v₁ = -divX v₀ * 2 ∧ v₀.coeff 0 * 2 = 0 := by
  constructor
  · ext k
    have := congrArg (fun p => Polynomial.coeff p (k + 1)) h
    simp only [coeff_add, coeff_mul_X, coeff_zero] at this
    rw [show (2 : (ZMod 4)[X]) = C 2 from rfl, coeff_mul_C] at this ⊢
    rw [coeff_neg, coeff_divX]
    linear_combination this
  · have := congrArg (fun p => Polynomial.coeff p 0) h
    simp only [coeff_add, coeff_mul_X_zero, coeff_zero, add_zero] at this
    rwa [show (2 : (ZMod 4)[X]) = C 2 from rfl, coeff_mul_C] at this

local notation "P" => ιB e₀ * ιB e₁
local notation "LB" => LinearMap.range (ExteriorAlgebra.ι (ZMod 4)[X] :
  (Fin (1 + 1) → (ZMod 4)[X]) →ₗ[(ZMod 4)[X]]
    ExteriorAlgebra (ZMod 4)[X] (Fin (1 + 1) → (ZMod 4)[X]))

theorem ι₁_mul_ι₀ : ιB e₁ * ιB e₀ = -P :=
  eq_neg_of_add_eq_zero_right (ExteriorAlgebra.ι_add_mul_swap (R := (ZMod 4)[X]) e₀ e₁)

theorem ι_mul_ι_mem (a b : Fin (1 + 1) → (ZMod 4)[X]) :
    ιB a * ιB b ∈ Submodule.span (ZMod 4)[X] {P} := by
  rw [vec_eq a, vec_eq b]
  simp only [map_add, map_smul, add_mul, mul_add, smul_mul_smul_comm]
  rw [ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero, ι₁_mul_ι₀, smul_zero, smul_zero,
    zero_add, add_zero]
  exact add_mem (Submodule.smul_mem _ _ (neg_mem (Submodule.mem_span_singleton_self _)))
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

theorem wedge_two {y : ExteriorAlgebra (ZMod 4)[X] (Fin (1 + 1) → (ZMod 4)[X])}
    (hy : y ∈ ⋀[(ZMod 4)[X]]^2 (Fin (1 + 1) → (ZMod 4)[X])) : ∃ d : (ZMod 4)[X], y = d • P := by
  have hle : LB ^ 2 ≤ Submodule.span (ZMod 4)[X] {P} := by
    rw [pow_two, Submodule.mul_le]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    exact ι_mul_ι_mem a b
  obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.1 (hle hy)
  exact ⟨d, hd.symm⟩

theorem P_mem : P ∈ ⋀[(ZMod 4)[X]]^2 (Fin (1 + 1) → (ZMod 4)[X]) :=
  ι_mul_mem_succ _ (by
    change _ ∈ LB ^ 1
    rw [pow_one]
    exact LinearMap.mem_range_self _ _)

theorem P_mul_ι (c : Fin (1 + 1) → (ZMod 4)[X]) : P * ιB c = 0 := by
  rw [vec_eq c, map_add, map_smul, map_smul, mul_add, mul_smul_comm, mul_smul_comm, mul_assoc,
    mul_assoc, ι₁_mul_ι₀, ExteriorAlgebra.ι_sq_zero, mul_neg, ← mul_assoc,
    ExteriorAlgebra.ι_sq_zero]
  simp

theorem wedge_three (k : ℕ) {y : ExteriorAlgebra (ZMod 4)[X] (Fin (1 + 1) → (ZMod 4)[X])}
    (hy : y ∈ ⋀[(ZMod 4)[X]]^(k + 3) (Fin (1 + 1) → (ZMod 4)[X])) : y = 0 := by
  have h3 : LB ^ 2 * LB ≤ ⊥ := by
    rw [Submodule.mul_le]
    rintro m hm _ ⟨c, rfl⟩
    obtain ⟨d, rfl⟩ := wedge_two hm
    rw [smul_mul_assoc, P_mul_ι, smul_zero]
    exact zero_mem _
  have hle : LB ^ (k + 3) ≤ ⊥ := by
    rw [show k + 3 = 2 + 1 + k by omega, pow_add, pow_succ, Submodule.mul_le]
    intro m hm n _
    rw [(Submodule.mem_bot _).1 (h3 hm), zero_mul]
    exact zero_mem _
  exact (Submodule.mem_bot _).1 (hle hy)

theorem contract_P (d : (ZMod 4)[X]) : CliffordAlgebra.contractLeft (Q := 0) φB (d • P) =
    ιB (-(d * X) • e₀ + (d * 2) • e₁) := by
  rw [map_smul, CliffordAlgebra.contractLeft_ι_mul, CliffordAlgebra.contractLeft_ι, φB_apply,
    φB_apply, ← Algebra.commutes, ← Algebra.smul_def]
  simp only [Pi.single_eq_same, ne_eq, zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne,
    one_ne_zero, zero_mul, one_mul, add_zero, zero_add, map_add, map_smul]
  module

local notation "φA" => Fintype.linearCombination (ZMod 4) ![(2 : ZMod 4)]
local notation "ιA" => ExteriorAlgebra.ι (ZMod 4)

theorem vecA_eq (v : Fin 1 → ZMod 4) : v = v 0 • (Pi.single 0 1 : Fin 1 → ZMod 4) := by
  funext j; fin_cases j; simp

theorem wedgeA_two (k : ℕ) {y : ExteriorAlgebra (ZMod 4) (Fin 1 → ZMod 4)}
    (hy : y ∈ ⋀[ZMod 4]^(k + 2) (Fin 1 → ZMod 4)) : y = 0 := by
  have h2 : LinearMap.range (ιA : (Fin 1 → ZMod 4) →ₗ[ZMod 4] _) ^ 2 ≤ ⊥ := by
    rw [pow_two, Submodule.mul_le]
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rw [vecA_eq a, vecA_eq b, map_smul, map_smul, smul_mul_smul_comm, ExteriorAlgebra.ι_sq_zero,
      smul_zero]
    exact zero_mem _
  have hle : LinearMap.range (ιA : (Fin 1 → ZMod 4) →ₗ[ZMod 4] _) ^ (k + 2) ≤ ⊥ := by
    rw [show k + 2 = 2 + k by omega, pow_add, Submodule.mul_le]
    intro m hm n _
    rw [(Submodule.mem_bot _).1 (h2 hm), zero_mul]
    exact zero_mem _
  exact (Submodule.mem_bot _).1 (hle hy)

theorem φA_apply (v : Fin 1 → ZMod 4) : φA v = v 0 * 2 := by
  simp [Fintype.linearCombination_apply]

theorem ι_mem_cycles {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    {φ : Module.Dual R M} {v : M} (hv : φ v = 0) :
    ExteriorAlgebra.ι R v ∈ Module.Dual.koszulCycles φ 1 :=
  Submodule.mem_inf.2 ⟨by
    change _ ∈ LinearMap.range (ExteriorAlgebra.ι R : M →ₗ[R] _) ^ 1
    rw [pow_one]
    exact LinearMap.mem_range_self _ _,
    LinearMap.mem_ker.2 (by rw [CliffordAlgebra.contractLeft_ι, hv, map_zero])⟩

local notation "I₂" => Ideal.span (Set.range
  (_root_.RingTheory.appendSeq ![(2 : ZMod 4)] ![(X : (ZMod 4)[X])]))
local notation "cmp" => _root_.RingTheory.koszulComparison (A := ZMod 4) (B := (ZMod 4)[X])
  ![(2 : ZMod 4)] ![(X : (ZMod 4)[X])]

theorem two_mem : (2 : (ZMod 4)[X]) ∈ I₂ := by
  have := linearCombination_mem_span (_root_.RingTheory.appendSeq ![(2 : ZMod 4)]
    ![(X : (ZMod 4)[X])]) e₀
  rw [φB_apply] at this
  simpa using this

theorem X_mem : (X : (ZMod 4)[X]) ∈ I₂ := by
  have := linearCombination_mem_span (_root_.RingTheory.appendSeq ![(2 : ZMod 4)]
    ![(X : (ZMod 4)[X])]) e₁
  rw [φB_apply] at this
  simpa using this

theorem tmul_mem {H : Type} [AddCommGroup H] [Module (ZMod 4) H] {b : (ZMod 4)[X]} (hb : b ∈ I₂)
    (h : H) : b ⊗ₜ[ZMod 4] h ∈ I₂ • (⊤ : Submodule (ZMod 4)[X] ((ZMod 4)[X] ⊗[ZMod 4] H)) := by
  rw [show b ⊗ₜ[ZMod 4] h = b • ((1 : (ZMod 4)[X]) ⊗ₜ h) by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
  exact Submodule.smul_mem_smul hb Submodule.mem_top

theorem koszulInclusion_single (c : ZMod 4) :
    _root_.RingTheory.koszulInclusion (ZMod 4) (ZMod 4)[X] 1 1 (Pi.single 0 c) = C c • e₀ := by
  funext j
  fin_cases j
  · show Fin.append (fun j => algebraMap (ZMod 4) (ZMod 4)[X] ((Pi.single 0 c : Fin 1 → ZMod 4) j))
      (0 : Fin 1 → (ZMod 4)[X]) (Fin.castAdd 1 0) = _
    rw [Fin.append_left]
    simp
  · show Fin.append (fun j => algebraMap (ZMod 4) (ZMod 4)[X] ((Pi.single 0 c : Fin 1 → ZMod 4) j))
      (0 : Fin 1 → (ZMod 4)[X]) (Fin.natAdd 1 0) = _
    rw [Fin.append_right]
    simp

theorem baseChange_ι (c : ZMod 4) :
    _root_.RingTheory.koszulBaseChange (ZMod 4) (ZMod 4)[X] 1 1 (ιA (Pi.single 0 c)) =
      ιB (C c • e₀) := by
  rw [show _root_.RingTheory.koszulBaseChange (ZMod 4) (ZMod 4)[X] 1 1 (ιA (Pi.single 0 c)) =
    ιB (_root_.RingTheory.koszulInclusion (ZMod 4) (ZMod 4)[X] 1 1 (Pi.single 0 c)) from
    ExteriorAlgebra.lift_ι_apply (ZMod 4) _ _ _, koszulInclusion_single]

theorem baseChange_zero : Function.Surjective (cmp 0) ∧ LinearMap.ker (cmp 0) = I₂ • ⊤ := by
  let z₁ : Module.Dual.koszulCycles φA 0 := ⟨1, one_mem_koszulCycles _⟩
  let w₁ : Module.Dual.koszulCycles φB 0 := ⟨1, one_mem_koszulCycles _⟩
  have hcmp : ∀ b, cmp 0 (b ⊗ₜ Submodule.Quotient.mk z₁) = Submodule.Quotient.mk (b • w₁) :=
    fun b => koszulComparison_tmul _ _ 0 b z₁ w₁ (map_one _).symm
  refine ⟨fun y => ?_, le_antisymm (fun t ht => ?_) (span_smul_top_le_ker _ _ 0)⟩
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨b, hb⟩ := mem_zero_iff (Submodule.mem_inf.1 z.2).1
    refine ⟨b ⊗ₜ Submodule.Quotient.mk z₁, ?_⟩
    rw [hcmp]
    congr 1
    refine Subtype.ext ?_
    show b • (1 : ExteriorAlgebra (ZMod 4)[X] (Fin (1 + 1) → (ZMod 4)[X])) = z.1
    rw [hb, Algebra.algebraMap_eq_smul_one]
  · have hgen : ∀ h : Module.Dual.koszulHomology φA 0,
        ∃ a : ZMod 4, h = a • Submodule.Quotient.mk z₁ := by
      intro h
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ h
      obtain ⟨a, ha⟩ := mem_zero_iff (Submodule.mem_inf.1 z.2).1
      refine ⟨a, ?_⟩
      rw [← Submodule.Quotient.mk_smul]
      congr 1
      refine Subtype.ext ?_
      show z.1 = a • (1 : ExteriorAlgebra (ZMod 4) (Fin 1 → ZMod 4))
      rw [ha, Algebra.algebraMap_eq_smul_one]
    obtain ⟨b, rfl⟩ := tensor_cyclic hgen t
    have ht' := (hcmp b).symm.trans ht
    rw [Submodule.Quotient.mk_eq_zero] at ht'
    have ht3 : ((b • w₁ : Module.Dual.koszulCycles φB 0) :
        ExteriorAlgebra (ZMod 4)[X] (Fin (1 + 1) → (ZMod 4)[X])) ∈
        (⋀[(ZMod 4)[X]]^(0 + 1) (Fin (1 + 1) → (ZMod 4)[X])).map
          (CliffordAlgebra.contractLeft (Q := 0) φB) := ht'
    obtain ⟨y, hy, hyb⟩ := ht3
    rw [zero_add] at hy
    have hy1 : ∃ v, y = ιB v := mem_one_iff hy
    obtain ⟨v, hv⟩ := hy1
    rw [hv, CliffordAlgebra.contractLeft_ι] at hyb
    have hb : φB v = b :=
      algebraMap_injective (hyb.trans (Algebra.algebraMap_eq_smul_one b).symm)
    exact tmul_mem (hb ▸ linearCombination_mem_span _ v) _
set_option maxHeartbeats 1000000 in
theorem baseChange_one : Function.Surjective (cmp 1) ∧ LinearMap.ker (cmp 1) = I₂ • ⊤ := by
  have cycA : ∀ c : ZMod 4, c * 2 = 0 → ιA (Pi.single 0 c) ∈ Module.Dual.koszulCycles φA 1 :=
    fun c hc => ι_mem_cycles (by rw [φA_apply, Pi.single_eq_same, hc])
  have cycB : ∀ c : ZMod 4, c * 2 = 0 → ιB (C c • e₀) ∈ Module.Dual.koszulCycles φB 1 :=
    fun c hc => ι_mem_cycles (by
      rw [φB_apply]
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      rw [Pi.single_eq_of_ne (by decide), mul_zero, zero_mul, add_zero,
        show (2 : (ZMod 4)[X]) = C 2 from rfl, ← C_mul, hc, C_0])
  have hcmp : ∀ (c : ZMod 4) (hc : c * 2 = 0) (b : (ZMod 4)[X]),
      cmp 1 (b ⊗ₜ Submodule.Quotient.mk ⟨_, cycA c hc⟩) =
        Submodule.Quotient.mk (b • ⟨_, cycB c hc⟩) :=
    fun c hc b => koszulComparison_tmul _ _ 1 b _ _ (baseChange_ι c).symm
  refine ⟨fun y => ?_, le_antisymm (fun t ht => ?_) (span_smul_top_le_ker _ _ 1)⟩
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨v, hv⟩ := mem_one_iff (Submodule.mem_inf.1 z.2).1
    have hφ : φB v = 0 := by
      have := LinearMap.mem_ker.1 (Submodule.mem_inf.1 z.2).2
      rw [hv, CliffordAlgebra.contractLeft_ι] at this
      exact algebraMap_injective (this.trans (map_zero _).symm)
    rw [φB_apply] at hφ
    obtain ⟨h1, h0⟩ := poly_cycle hφ
    refine ⟨1 ⊗ₜ Submodule.Quotient.mk ⟨_, cycA _ h0⟩, ?_⟩
    rw [hcmp _ h0, one_smul, Submodule.Quotient.eq]
    refine Submodule.mem_comap.2 (Submodule.mem_map.2
      ⟨divX (v 0) • P, Submodule.smul_mem _ _ P_mem, ?_⟩)
    rw [contract_P]
    show _ = ιB (C ((v 0).coeff 0) • e₀) - z.1
    rw [hv, ← map_sub]
    congr 1
    funext j
    fin_cases j
    · simp
      linear_combination -1 * divX_mul_X_add (v 0)
    · simp
      linear_combination h1
  · have hgen : ∀ h : Module.Dual.koszulHomology φA 1,
        ∃ a : ZMod 4, h = a • Submodule.Quotient.mk ⟨_, cycA 2 (by decide)⟩ := by
      intro h
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ h
      obtain ⟨u, hu⟩ := mem_one_iff (Submodule.mem_inf.1 z.2).1
      have hφ : u 0 * 2 = 0 := by
        have := LinearMap.mem_ker.1 (Submodule.mem_inf.1 z.2).2
        rw [hu, CliffordAlgebra.contractLeft_ι] at this
        rw [← φA_apply]
        exact algebraMap_injective (this.trans (map_zero _).symm)
      obtain ⟨a, ha⟩ : ∃ a : ZMod 4, u 0 = a * 2 := by
        generalize u 0 = c at hφ ⊢
        revert c
        decide
      refine ⟨a, ?_⟩
      rw [← Submodule.Quotient.mk_smul]
      congr 1
      refine Subtype.ext ?_
      show z.1 = a • ιA (Pi.single 0 2)
      rw [hu, ← map_smul]
      congr 1
      rw [vecA_eq u, ha]
      funext j
      fin_cases j
      simp
    obtain ⟨b, htb⟩ := tensor_cyclic (B := (ZMod 4)[X]) hgen t
    rw [htb] at ht ⊢
    have ht' := (hcmp 2 (by decide) b).symm.trans ht
    rw [Submodule.Quotient.mk_eq_zero] at ht'
    have ht3 : ((b • ⟨_, cycB 2 (by decide)⟩ : Module.Dual.koszulCycles φB 1) :
        ExteriorAlgebra (ZMod 4)[X] (Fin (1 + 1) → (ZMod 4)[X])) ∈
        (⋀[(ZMod 4)[X]]^(1 + 1) (Fin (1 + 1) → (ZMod 4)[X])).map
          (CliffordAlgebra.contractLeft (Q := 0) φB) := ht'
    obtain ⟨y, hy, hyb⟩ := ht3
    have hy2 : y ∈ ⋀[(ZMod 4)[X]]^2 (Fin (1 + 1) → (ZMod 4)[X]) := hy
    obtain ⟨d, hd⟩ := wedge_two hy2
    rw [hd, contract_P] at hyb
    have hv : -(d * X) • e₀ + (d * 2) • e₁ = b • C (2 : ZMod 4) • e₀ := by
      rw [← ExteriorAlgebra.ι_inj (ZMod 4)[X], hyb]
      show b • ιB (C (2 : ZMod 4) • e₀) = _
      exact (map_smul ιB b _).symm
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    simp at h0 h1
    obtain ⟨d', rfl⟩ := poly_two h1
    rw [show C (2 : ZMod 4) = 2 from rfl] at h0
    obtain ⟨b', hb'⟩ := poly_two (d := b + d' * X) (by linear_combination -1 * h0)
    have hb : b ∈ I₂ := by
      rw [show b = b' * 2 - d' * X by linear_combination hb']
      exact sub_mem (Ideal.mul_mem_left _ _ two_mem) (Ideal.mul_mem_left _ _ X_mem)
    exact tmul_mem hb _

set_option maxHeartbeats 1000000 in
theorem baseChange_ge (k : ℕ) :
    Function.Surjective (cmp (k + 2)) ∧ LinearMap.ker (cmp (k + 2)) = I₂ • ⊤ := by
  refine ⟨fun y => ⟨0, ?_⟩, le_antisymm (fun t _ => ?_) (span_smul_top_le_ker _ _ _)⟩
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hz : z = 0 := by
      refine Subtype.ext ?_
      show z.1 = 0
      obtain ⟨hz1, hz2⟩ := Submodule.mem_inf.1 z.2
      cases k with
      | zero =>
        obtain ⟨d, hd⟩ := wedge_two hz1
        have hc := LinearMap.mem_ker.1 hz2
        rw [hd, contract_P] at hc
        have hv : -(d * X) • e₀ + (d * 2) • e₁ = 0 := by
          rw [← ExteriorAlgebra.ι_inj (ZMod 4)[X], hc, map_zero]
        have h0 := congrFun hv 0
        simp at h0
        rw [hd, h0, zero_smul]
      | succ k => exact wedge_three k hz1
    rw [hz, Submodule.Quotient.mk_zero, map_zero]
  · have hgen : ∀ h : Module.Dual.koszulHomology φA (k + 2), ∃ a : ZMod 4, h = a • 0 := by
      intro h
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ h
      refine ⟨0, ?_⟩
      rw [smul_zero, show z = 0 from Subtype.ext (wedgeA_two k (Submodule.mem_inf.1 z.2).1),
        Submodule.Quotient.mk_zero]
    obtain ⟨b, hb⟩ := tensor_cyclic (B := (ZMod 4)[X]) hgen t
    rw [hb, TensorProduct.tmul_zero]
    exact zero_mem _

theorem baseChange : ∀ i, Function.Surjective (cmp i) ∧ LinearMap.ker (cmp i) = I₂ • ⊤
  | 0 => baseChange_zero
  | 1 => baseChange_one
  | k + 2 => baseChange_ge k

attribute [local instance] HasDerivedCategory.standard

theorem isDerivedComplete_two : DerivedCategory.IsDerivedComplete
    (Ideal.span (Set.range ![(2 : ZMod 4)]))
    ((DerivedCategory.singleFunctor (ModuleCat.{0} (ZMod 4)) 0).obj
      (ModuleCat.of (ZMod 4) (ZMod 4)[X])) := by
  intro g hg n φ
  have hg2 : g ^ 2 = 0 := by
    have hg' : g ∈ Ideal.span {(2 : ZMod 4)} := by simpa using hg
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hg'
    have key : ∀ a : ZMod 4, (a * 2) ^ 2 = 0 := by decide
    exact key a
  have : Subsingleton (Localization.Away g) :=
    IsLocalization.subsingleton (M := Submonoid.powers g) ⟨2, hg2⟩
  exact ((DerivedCategory.singleFunctor (ModuleCat.{0} (ZMod 4)) 0).map_isZero
    (ModuleCat.isZero_of_subsingleton _)).eq_of_src _ _

theorem isField_quotient_two : IsField (ZMod 4 ⧸ Ideal.span (Set.range ![(2 : ZMod 4)])) := by
  rw [← Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  have hI : Ideal.span (Set.range ![(2 : ZMod 4)]) = Ideal.span {2} := by simp
  have key : ∀ y : ZMod 4, (¬ ∃ a, a * 2 = y) → y * y = 1 := by decide
  rw [hI, Ideal.isMaximal_iff]
  refine ⟨?_, fun J y _ hy hyJ => ?_⟩
  · rw [Ideal.mem_span_singleton']
    decide
  · rw [Ideal.mem_span_singleton'] at hy
    rw [← key y hy]
    exact J.mul_mem_left y hyJ

/-- A genuine `I`-completely regular sequence (Bhatt–Scholze, Prisms and prismatic cohomology,
Definition 2.42): over `A = ℤ/4` with `I = (2)`, the one-term sequence `X` in `B = A[X]`.
Here the `I`-adically completed polynomial ring `A⟨X⟩` is just `A[X]`, since `I` is nilpotent.
The three conditions are checked as follows: `B` is derived `(2)`-complete, flatness follows
because the quotient of `ℤ/4` by `2` is a field, and the Koszul homology base-change map
is onto with kernel `(2, X)` in every degree (`H_0 = H_1 = 𝔽₂`, `H_{≥2} = 0` on both sides). -/
theorem z4X :
    _root_.RingTheory.IsCompletelyRegular (A := ZMod 4) (B := (ZMod 4)[X]) ![(2 : ZMod 4)]
      ![(X : (ZMod 4)[X])] where
  isDerivedComplete := isDerivedComplete_two
  flat := RingHom.Flat.of_isField isField_quotient_two _
  koszulHomology_baseChange := baseChange

end model

end NT.Witnesses.RingTheory.AdicCompletion.Derived
