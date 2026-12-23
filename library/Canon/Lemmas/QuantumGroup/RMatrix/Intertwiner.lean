/-
The rank-one quasi-R-matrix intertwines the two coproducts along a braid operator.
-/
import Canon.Lemmas.QuantumGroup.RMatrix.Graded
import Canon.Lemmas.QuantumGroup.RMatrix.RankOne
import Canon.Lemmas.QuantumGroup.PBW.Braid
import Canon.Lemmas.QuantumGroup.PBW.BraidCompat

/-!
# The rank-one quasi-R-matrix and the braid operators

For the quantized enveloping algebra `U` of the root lattice datum of a Cartan datum, let
`Ψ_i = ∑_n (q_i - q_i⁻¹)^n / (n)_{q_i⁻²}! E_i^n ⊗ F_i^n` be the rank-one quasi-R-matrix of an
index `i`, an element of the Laurent series over `U ⊗ U` in a variable that records the degree
of the first factor (`Uq.simpleFactor`).

* `Uq.gradedHom_comulBar_mul_simpleFactor_E`, `_F`: `Δ̄(x) Ψ_i = Ψ_i Δ(x)` for `x = E_i`, `F_i`.
* `Uq.gradedHom_comulBar_braid_mul_simpleFactor`: for every `u`,
  `Δ̄(T_i u) Ψ_i = Ψ_i (T_i ⊗ T_i)(Δ̄ u)`, the compatibility of Lusztig's braid operator `T_i`
  with the coproduct `Δ̄`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

open HahnSeries

section general

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- If `f x * Ψ = Ψ * g x` for the generators `x` of `U_q(𝔤)`, for two algebra maps `f`, `g`,
then it holds for all `x`. -/
theorem map_mul_eq_mul_map {B : Type*} [Ring B] [Algebra k B] (f g : Uq k q R →ₐ[k] B) (Ψ : B)
    (hE : ∀ i, f (E k q R i) * Ψ = Ψ * g (E k q R i))
    (hF : ∀ i, f (F k q R i) * Ψ = Ψ * g (F k q R i))
    (hK : ∀ μ, f (K k q R μ) * Ψ = Ψ * g (K k q R μ)) (x : Uq k q R) :
    f x * Ψ = Ψ * g x := by
  induction x using induction_on with
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes, Algebra.commutes]
  | E i => exact hE i
  | F i => exact hF i
  | K μ => exact hK μ
  | add x y hx hy => rw [map_add, map_add, add_mul, mul_add, hx, hy]
  | mul x y hx hy => rw [map_mul, map_mul, mul_assoc, hy, ← mul_assoc, hx, mul_assoc]

omit [AddCommGroup Λ] in
/-- An intertwining relation `X Ψ = Ψ X'` in an algebra is stable under scalar multiples. -/
theorem smul_mul_eq_mul_smul {B : Type*} [Ring B] [Algebra k B] {X X' Ψ : B}
    (h : X * Ψ = Ψ * X') (c : k) : c • X * Ψ = Ψ * c • X' := by
  rw [smul_mul_assoc, mul_smul_comm, h]

/-- If `X Ψ = Ψ X'` and `Y` commutes with `Ψ`, then `-(X Y) Ψ = Ψ (-(X' Y))`. -/
theorem neg_mul_mul_eq_mul_neg_mul {B : Type*} [Ring B] {X X' Y Ψ : B} (hX : X * Ψ = Ψ * X')
    (hY : Y * Ψ = Ψ * Y) : -(X * Y) * Ψ = Ψ * -(X' * Y) := by
  rw [neg_mul, mul_neg, mul_assoc, hY, ← mul_assoc, hX, mul_assoc]

/-- If `X Ψ = Ψ X'` and `Y` commutes with `Ψ`, then `-(Y X) Ψ = Ψ (-(Y X'))`. -/
theorem neg_mul_mul_eq_mul_neg_mul' {B : Type*} [Ring B] {X X' Y Ψ : B} (hY : Y * Ψ = Ψ * Y)
    (hX : X * Ψ = Ψ * X') : -(Y * X) * Ψ = Ψ * -(Y * X') := by
  rw [neg_mul, mul_neg, mul_assoc, hX, ← mul_assoc, hY, mul_assoc]

/-- A pure tensor `x ⊗ y` commutes with the terms of the `q`-exponential of `e ⊗ f` when `x`
commutes with `e` up to a scalar and `y` commutes with `f` up to the inverse scalar. -/
theorem tmul_mul_quasiTerm_comm {x y e f : Uq k q R} {c c' : k} (hc : c * c' = 1)
    (hx : x * e = c • (e * x)) (hy : y * f = c' • (f * y)) (v : kˣ) (n : ℕ) :
    (x ⊗ₜ[k] y) * quasiTerm v e f n = quasiTerm v e f n * (x ⊗ₜ[k] y) := by
  rw [quasiTerm, mul_smul_comm, smul_mul_assoc, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, mul_pow_of_mul_eq_smul hx, mul_pow_of_mul_eq_smul hy,
    TensorProduct.smul_tmul_smul, ← mul_pow, hc, one_pow, one_smul]

end general

section rankOne

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

variable (k q C) in
/-- The rank-one quasi-R-matrix of the index `i`, as a Laurent series over `U ⊗ U`: the
`q`-exponential `∑_n (q_i - q_i⁻¹)^n / (n)_{q_i⁻²}! (E_i^n ⊗ F_i^n) z^(n ℓ(α_i))`, for an
additive map `ℓ` on the root lattice. -/
noncomputable def simpleFactor (ℓ : (I →₀ ℤ) →+ ℤ) (i : I) :
    HahnSeries ℤ (Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)) :=
  quasiFactor (ℓ (Finsupp.single i 1)) (q ^ C.d i) (E k q (RootDatum.rootLattice C) i)
    (F k q (RootDatum.rootLattice C) i)

/-- A monomial `(x ⊗ y) z^a` commutes with the rank-one quasi-R-matrix of `i` when `x` commutes
with `E_i` up to a scalar and `y` commutes with `F_i` up to the inverse scalar. -/
theorem single_tmul_mul_simpleFactor_comm (ℓ : (I →₀ ℤ) →+ ℤ) (i : I) (a : ℤ)
    {x y : Uq k q (RootDatum.rootLattice C)} {c c' : k} (hc : c * c' = 1)
    (hx : x * E k q (RootDatum.rootLattice C) i = c • (E k q (RootDatum.rootLattice C) i * x))
    (hy : y * F k q (RootDatum.rootLattice C) i = c' • (F k q (RootDatum.rootLattice C) i * y)) :
    single a (x ⊗ₜ[k] y) * simpleFactor k q C ℓ i =
      simpleFactor k q C ℓ i * single a (x ⊗ₜ[k] y) :=
  single_mul_scaledSeries_comm a _ fun n => tmul_mul_quasiTerm_comm hc hx hy _ n

/-- The image of `K_μ ⊗ K_μ` commutes with the rank-one quasi-R-matrix. -/
theorem single_K_tmul_K_mul_simpleFactor_comm (ℓ : (I →₀ ℤ) →+ ℤ) (i : I) (a : ℤ)
    (μ : I →₀ ℤ) :
    single a (K k q (RootDatum.rootLattice C) μ ⊗ₜ[k] K k q (RootDatum.rootLattice C) μ) *
        simpleFactor k q C ℓ i =
      simpleFactor k q C ℓ i *
        single a (K k q (RootDatum.rootLattice C) μ ⊗ₜ[k] K k q (RootDatum.rootLattice C) μ) :=
  single_tmul_mul_simpleFactor_comm ℓ i a
    (by rw [← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one])
    (K_mul_E μ i) (K_mul_F μ i)

/-- **The rank-one quasi-R-matrix intertwines the coproducts of `E_i`**:
`Δ̄(E_i) Ψ_i = Ψ_i Δ(E_i)`. -/
theorem gradedHom_comulBar_mul_simpleFactor_E (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ℓ : (I →₀ ℤ) →+ ℤ) (i : I) (hℓ : 0 < ℓ (Finsupp.single i 1)) :
    gradedHom k q (RootDatum.rootLattice C) ℓ
        (comulBar k q (RootDatum.rootLattice C) (E k q (RootDatum.rootLattice C) i)) *
        simpleFactor k q C ℓ i =
      simpleFactor k q C ℓ i * gradedHom k q (RootDatum.rootLattice C) ℓ
        (comul k q (RootDatum.rootLattice C) (E k q (RootDatum.rootLattice C) i)) := by
  have hroot : (RootDatum.rootLattice C).root i = Finsupp.single i 1 := rfl
  have h1 : gradedHom k q (RootDatum.rootLattice C) ℓ
      (comulBar k q (RootDatum.rootLattice C) (E k q (RootDatum.rootLattice C) i)) =
      single 0 ((1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] E k q (RootDatum.rootLattice C) i) +
        single (0 + ℓ (Finsupp.single i 1)) (E k q (RootDatum.rootLattice C) i ⊗ₜ[k]
          K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) := by
    rw [comulBar_E, map_add, gradedHom_tmul ℓ (E_mem_gradedPart k q _ i),
      gradedHom_tmul ℓ (SetLike.GradedOne.one_mem (A := gradedPart k q _)), map_zero, zero_add,
      add_comm, hroot, Finsupp.single_neg]
  have h2 : gradedHom k q (RootDatum.rootLattice C) ℓ
      (comul k q (RootDatum.rootLattice C) (E k q (RootDatum.rootLattice C) i)) =
      single 0 ((1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] E k q (RootDatum.rootLattice C) i) +
        single (0 + ℓ (Finsupp.single i 1)) (E k q (RootDatum.rootLattice C) i ⊗ₜ[k]
          K k q (RootDatum.rootLattice C) (Finsupp.single i 1)) := by
    rw [comul_E, map_add, gradedHom_tmul ℓ (E_mem_gradedPart k q _ i),
      gradedHom_tmul ℓ (SetLike.GradedOne.one_mem (A := gradedPart k q _)), map_zero, zero_add,
      add_comm, hroot]
  rw [h1, h2, simpleFactor, quasiFactor]
  refine single_add_single_mul_scaledSeries hℓ 0 ?_ fun n => ?_
  · rw [quasiTerm, pow_zero, pow_zero, mul_smul_comm, smul_mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one, one_mul]
  · have h := rankOne_intertwine
      (Algebra.TensorProduct.includeLeft : Uq k q (RootDatum.rootLattice C) →ₐ[k]
        Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C))
      (Algebra.TensorProduct.includeRight : Uq k q (RootDatum.rootLattice C) →ₐ[k]
        Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C))
      (fun a b => by
        rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          mul_one, one_mul, mul_one])
      (x := E k q (RootDatum.rootLattice C) i) (f := F k q (RootDatum.rootLattice C) i)
      (K := K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
      (K' := K k q (RootDatum.rootLattice C) (Finsupp.single i (-1)))
      (p := (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k)) (p' := (((q ^ C.d i) ^ (-2 : ℤ) : kˣ) : k))
      (c := (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹)
      (by rw [← Units.val_mul, ← zpow_add]; simp)
      (by
        have h := E_mul_F_sub (k := k) (q := q) (R := RootDatum.rootLattice C) i
        rw [hroot, ← Finsupp.single_neg] at h
        rw [← h]
        abel)
      (by
        have h := K_single_mul_F (k := k) (q := q) (C := C) i i 1
        rwa [C.cartan_diag, one_mul] at h)
      (by
        have h := K_single_mul_F (k := k) (q := q) (C := C) i i (-1)
        rwa [C.cartan_diag, show -((-1 : ℤ) * 2) = 2 by norm_num] at h)
      (a := quasiCoeff k (q ^ C.d i)) (quasiCoeff_eq_succ_mul (pow_d_ne_one hq i)) n
    simp only [Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one] at h
    exact h

/-- **The rank-one quasi-R-matrix intertwines the coproducts of `F_i`**:
`Δ̄(F_i) Ψ_i = Ψ_i Δ(F_i)`. -/
theorem gradedHom_comulBar_mul_simpleFactor_F (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ℓ : (I →₀ ℤ) →+ ℤ) (i : I) (hℓ : 0 < ℓ (Finsupp.single i 1)) :
    gradedHom k q (RootDatum.rootLattice C) ℓ
        (comulBar k q (RootDatum.rootLattice C) (F k q (RootDatum.rootLattice C) i)) *
        simpleFactor k q C ℓ i =
      simpleFactor k q C ℓ i * gradedHom k q (RootDatum.rootLattice C) ℓ
        (comul k q (RootDatum.rootLattice C) (F k q (RootDatum.rootLattice C) i)) := by
  have hroot : (RootDatum.rootLattice C).root i = Finsupp.single i 1 := rfl
  have h1 : gradedHom k q (RootDatum.rootLattice C) ℓ
      (comulBar k q (RootDatum.rootLattice C) (F k q (RootDatum.rootLattice C) i)) =
      single (-ℓ (Finsupp.single i 1))
          (F k q (RootDatum.rootLattice C) i ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C))) +
        single (-ℓ (Finsupp.single i 1) + ℓ (Finsupp.single i 1))
          (K k q (RootDatum.rootLattice C) (Finsupp.single i 1) ⊗ₜ[k]
            F k q (RootDatum.rootLattice C) i) := by
    rw [comulBar_F, map_add, gradedHom_tmul ℓ (F_mem_gradedPart k q _ i),
      gradedHom_tmul ℓ (K_mem_gradedPart k q _ _), map_zero, map_neg, hroot, neg_add_cancel]
  have h2 : gradedHom k q (RootDatum.rootLattice C) ℓ
      (comul k q (RootDatum.rootLattice C) (F k q (RootDatum.rootLattice C) i)) =
      single (-ℓ (Finsupp.single i 1))
          (F k q (RootDatum.rootLattice C) i ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C))) +
        single (-ℓ (Finsupp.single i 1) + ℓ (Finsupp.single i 1))
          (K k q (RootDatum.rootLattice C) (Finsupp.single i (-1)) ⊗ₜ[k]
            F k q (RootDatum.rootLattice C) i) := by
    rw [comul_F, map_add, gradedHom_tmul ℓ (F_mem_gradedPart k q _ i),
      gradedHom_tmul ℓ (K_mem_gradedPart k q _ _), map_zero, map_neg, hroot, neg_add_cancel,
      Finsupp.single_neg]
  rw [h1, h2, simpleFactor, quasiFactor]
  refine single_add_single_mul_scaledSeries hℓ _ ?_ fun n => ?_
  · rw [quasiTerm, pow_zero, pow_zero, mul_smul_comm, smul_mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one, one_mul]
  · have h := rankOne_intertwine
      (Algebra.TensorProduct.includeRight : Uq k q (RootDatum.rootLattice C) →ₐ[k]
        Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C))
      (Algebra.TensorProduct.includeLeft : Uq k q (RootDatum.rootLattice C) →ₐ[k]
        Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C))
      (fun a b => by
        rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
          Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          mul_one, one_mul, mul_one])
      (x := F k q (RootDatum.rootLattice C) i) (f := E k q (RootDatum.rootLattice C) i)
      (K := K k q (RootDatum.rootLattice C) (Finsupp.single i (-1)))
      (K' := K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
      (p := (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k)) (p' := (((q ^ C.d i) ^ (-2 : ℤ) : kˣ) : k))
      (c := (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹)
      (by rw [← Units.val_mul, ← zpow_add]; simp)
      (by
        have h := E_mul_F_sub (k := k) (q := q) (R := RootDatum.rootLattice C) i
        rw [hroot, ← Finsupp.single_neg] at h
        have h' : F k q (RootDatum.rootLattice C) i * E k q (RootDatum.rootLattice C) i =
            E k q (RootDatum.rootLattice C) i * F k q (RootDatum.rootLattice C) i -
              (E k q (RootDatum.rootLattice C) i * F k q (RootDatum.rootLattice C) i -
                F k q (RootDatum.rootLattice C) i * E k q (RootDatum.rootLattice C) i) := by
          abel
        rw [h', h, smul_sub, smul_sub]
        abel)
      (by
        have h := K_single_mul_E (k := k) (q := q) (C := C) i i (-1)
        rwa [C.cartan_diag, show (-1 : ℤ) * 2 = -2 by norm_num] at h)
      (by
        have h := K_single_mul_E (k := k) (q := q) (C := C) i i 1
        rwa [C.cartan_diag, one_mul] at h)
      (a := quasiCoeff k (q ^ C.d i)) (quasiCoeff_eq_succ_mul (pow_d_ne_one hq i)) n
    simp only [Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one] at h
    exact h

end rankOne

section braid

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I}

/-- `Δ̄(T_i F_i) = -(K_i⁻¹ ⊗ K_i⁻¹) Δ̄(E_i)`. -/
theorem comulBar_braid_F_self (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) :
    comulBar k q (RootDatum.rootLattice C)
        (braid k q hC hq i (F k q (RootDatum.rootLattice C) i)) =
      -((K k q (RootDatum.rootLattice C) (Finsupp.single i (-1)) ⊗ₜ[k]
          K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) *
        comulBar k q (RootDatum.rootLattice C) (E k q (RootDatum.rootLattice C) i)) := by
  rw [braid_F, braidF, if_pos rfl, map_neg, map_mul, comulBar_K]

/-- `(T_i ⊗ T_i) Δ̄(F_i) = -(K_i⁻¹ ⊗ K_i⁻¹) Δ(E_i)`. -/
theorem map_braid_comulBar_F_self (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (i : I) :
    Algebra.TensorProduct.map (braid k q hC hq i : Uq k q (RootDatum.rootLattice C) →ₐ[k] _)
        (braid k q hC hq i : Uq k q (RootDatum.rootLattice C) →ₐ[k] _)
        (comulBar k q (RootDatum.rootLattice C) (F k q (RootDatum.rootLattice C) i)) =
      -((K k q (RootDatum.rootLattice C) (Finsupp.single i (-1)) ⊗ₜ[k]
          K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) *
        comul k q (RootDatum.rootLattice C) (E k q (RootDatum.rootLattice C) i)) := by
  have hroot : (RootDatum.rootLattice C).root i = Finsupp.single i 1 := rfl
  have hK : K k q (RootDatum.rootLattice C) (Finsupp.single i (-1)) *
      K k q (RootDatum.rootLattice C) (Finsupp.single i 1) = 1 := by
    rw [K_mul_K, ← Finsupp.single_add, neg_add_cancel, Finsupp.single_zero, K_zero]
  rw [comulBar_F, comul_E, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, map_one, AlgEquiv.coe_toAlgHom, braid_F, braid_K, braidF,
    if_pos rfl, hroot, C.rootLatticeReflection_single_self, mul_add,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hK, mul_one,
    TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_add]

/-- `Δ̄(T_i E_i) = -Δ̄(F_i) (K_i ⊗ K_i)`. -/
theorem comulBar_braid_E_self (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) :
    comulBar k q (RootDatum.rootLattice C)
        (braid k q hC hq i (E k q (RootDatum.rootLattice C) i)) =
      -(comulBar k q (RootDatum.rootLattice C) (F k q (RootDatum.rootLattice C) i) *
        (K k q (RootDatum.rootLattice C) (Finsupp.single i 1) ⊗ₜ[k]
          K k q (RootDatum.rootLattice C) (Finsupp.single i 1))) := by
  rw [braid_E, braidE, if_pos rfl, map_neg, map_mul, comulBar_K]

/-- `(T_i ⊗ T_i) Δ̄(E_i) = -Δ(F_i) (K_i ⊗ K_i)`. -/
theorem map_braid_comulBar_E_self (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (i : I) :
    Algebra.TensorProduct.map (braid k q hC hq i : Uq k q (RootDatum.rootLattice C) →ₐ[k] _)
        (braid k q hC hq i : Uq k q (RootDatum.rootLattice C) →ₐ[k] _)
        (comulBar k q (RootDatum.rootLattice C) (E k q (RootDatum.rootLattice C) i)) =
      -(comul k q (RootDatum.rootLattice C) (F k q (RootDatum.rootLattice C) i) *
        (K k q (RootDatum.rootLattice C) (Finsupp.single i 1) ⊗ₜ[k]
          K k q (RootDatum.rootLattice C) (Finsupp.single i 1))) := by
  have hroot : (RootDatum.rootLattice C).root i = Finsupp.single i 1 := rfl
  have hK : K k q (RootDatum.rootLattice C) (Finsupp.single i (-1)) *
      K k q (RootDatum.rootLattice C) (Finsupp.single i 1) = 1 := by
    rw [K_mul_K, ← Finsupp.single_add, neg_add_cancel, Finsupp.single_zero, K_zero]
  rw [comulBar_E, comul_F, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, map_one, AlgEquiv.coe_toAlgHom, braid_E, braid_K, braidE,
    if_pos rfl, hroot, ← Finsupp.single_neg, C.rootLatticeReflection_single_self, neg_neg,
    add_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hK,
    one_mul, TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_add]

omit [Fintype I] [DecidableEq I] in
/-- The two inclusions of `U` in `U ⊗ U` have commuting images. -/
theorem includeLeft_mul_includeRight_comm (a b : Uq k q (RootDatum.rootLattice C)) :
    (Algebra.TensorProduct.includeLeft : Uq k q (RootDatum.rootLattice C) →ₐ[k]
        Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)) a *
      (Algebra.TensorProduct.includeRight : Uq k q (RootDatum.rootLattice C) →ₐ[k]
        Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)) b =
    (Algebra.TensorProduct.includeRight : Uq k q (RootDatum.rootLattice C) →ₐ[k]
        Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)) b *
      (Algebra.TensorProduct.includeLeft : Uq k q (RootDatum.rootLattice C) →ₐ[k]
        Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C)) a := by
  rw [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
    mul_one, one_mul, mul_one]

omit [Fintype I] [DecidableEq I] in
/-- The coproduct `Δ̄` of the string elements of the `E`s:
`Δ̄(s_m) = s_m ⊗ K_i^(-m) K_j⁻¹ + P_m`, where `P_m` is the string of `1 ⊗ E_j` under
`Δ̄(E_i)`. -/
theorem comulBar_stringE {i j : I} (hij : i ≠ j) (m : ℕ) :
    comulBar k q (RootDatum.rootLattice C) (stringE k q C i j m) =
      stringE k q C i j m ⊗ₜ[k]
          (K k q (RootDatum.rootLattice C) (Finsupp.single i (-1)) ^ m *
            K k q (RootDatum.rootLattice C) (Finsupp.single j (-1))) +
        qString (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k)
          (comulBar k q (RootDatum.rootLattice C) (E k q (RootDatum.rootLattice C) i))
          ((1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] E k q (RootDatum.rootLattice C) j) m := by
  have hroot : ∀ l, (RootDatum.rootLattice C).root l = Finsupp.single l 1 := fun _ => rfl
  have hL : K k q (RootDatum.rootLattice C) (Finsupp.single j (-1)) *
      E k q (RootDatum.rootLattice C) i = (((q ^ C.d i) ^ (-C.cartan i j) : kˣ) : k) •
        (E k q (RootDatum.rootLattice C) i *
          K k q (RootDatum.rootLattice C) (Finsupp.single j (-1))) := by
    have h := K_single_mul_E (k := k) (q := q) (C := C) j i (-1)
    rwa [zpow_d_cartan_comm i j (-1), neg_one_mul] at h
  have e2 := (isString_E (k := k) (q := q) (C := C) hij).qString_add_mul
    Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight
    includeLeft_mul_includeRight_comm hL (K_comm _ _) m
  simp only [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] at e2
  have e3 : comulBar k q (RootDatum.rootLattice C) (stringE k q C i j m) =
      qString (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k)
        (comulBar k q (RootDatum.rootLattice C) (E k q (RootDatum.rootLattice C) i))
        (comulBar k q (RootDatum.rootLattice C) (E k q (RootDatum.rootLattice C) j)) m :=
    map_twAd _ _ _ _
  rw [e3, comulBar_E j, qString, twAd_add_right, hroot, ← Finsupp.single_neg, ← qString,
    ← qString, comulBar_E, hroot, ← Finsupp.single_neg]
  exact congrArg (· + _) e2

omit [Fintype I] [DecidableEq I] in
/-- The rank-one quasi-R-matrix of `i` carries the string of `1 ⊗ E_j` under `Δ̄(E_i)` to the
image `1 ⊗ s_m` of the string of `E_j` under `E_i`. -/
theorem gradedHom_qString_comulBar_E_mul_simpleFactor (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ℓ : (I →₀ ℤ) →+ ℤ) {i j : I} (hij : i ≠ j) (hℓ : 0 < ℓ (Finsupp.single i 1)) (m : ℕ) :
    gradedHom k q (RootDatum.rootLattice C) ℓ
        (qString (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k)
          (comulBar k q (RootDatum.rootLattice C) (E k q (RootDatum.rootLattice C) i))
          ((1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] E k q (RootDatum.rootLattice C) j) m) *
        simpleFactor k q C ℓ i =
      simpleFactor k q C ℓ i * gradedHom k q (RootDatum.rootLattice C) ℓ
        ((1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] stringE k q C i j m) := by
  have hroot : ∀ l, (RootDatum.rootLattice C).root l = Finsupp.single l 1 := fun _ => rfl
  have hZ : gradedHom k q (RootDatum.rootLattice C) ℓ
        ((1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] E k q (RootDatum.rootLattice C) j) *
        simpleFactor k q C ℓ i =
      simpleFactor k q C ℓ i * gradedHom k q (RootDatum.rootLattice C) ℓ
        ((1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] E k q (RootDatum.rootLattice C) j) := by
    rw [gradedHom_tmul ℓ (SetLike.GradedOne.one_mem (A := gradedPart k q _))]
    exact single_tmul_mul_simpleFactor_comm ℓ i _ (c := 1) (c' := 1) (one_mul 1)
      (by rw [one_mul, mul_one, one_smul])
      (by rw [one_smul]; exact E_mul_F_comm (Ne.symm hij))
  have h1 := qString_mul_eq_mul_qString (gradedHom_comulBar_mul_simpleFactor_E hq ℓ i hℓ) hZ
    (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k) m
  have h2 : gradedHom k q (RootDatum.rootLattice C) ℓ
      (qString (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k)
        (comulBar k q (RootDatum.rootLattice C) (E k q (RootDatum.rootLattice C) i))
        ((1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] E k q (RootDatum.rootLattice C) j) m) =
      qString (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k)
        (gradedHom k q (RootDatum.rootLattice C) ℓ
          (comulBar k q (RootDatum.rootLattice C) (E k q (RootDatum.rootLattice C) i)))
        (gradedHom k q (RootDatum.rootLattice C) ℓ
          ((1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] E k q (RootDatum.rootLattice C) j)) m :=
    map_twAd _ _ _ _
  have e2 := (isString_E (k := k) (q := q) (C := C) hij).qString_add_map
    Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight
    includeLeft_mul_includeRight_comm m
  simp only [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] at e2
  have h3 : qString (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k)
        (gradedHom k q (RootDatum.rootLattice C) ℓ
          (comul k q (RootDatum.rootLattice C) (E k q (RootDatum.rootLattice C) i)))
        (gradedHom k q (RootDatum.rootLattice C) ℓ
          ((1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] E k q (RootDatum.rootLattice C) j)) m =
      gradedHom k q (RootDatum.rootLattice C) ℓ
        ((1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] stringE k q C i j m) := by
    rw [stringE, ← e2, comul_E, hroot]
    exact (map_twAd _ _ _ _).symm
  rw [h2, h1, h3]

/-- `Δ̄(T_i E_j) Ψ_i = Ψ_i (T_i ⊗ T_i) Δ̄(E_j)` for `j ≠ i`. -/
theorem gradedHom_comulBar_braid_mul_simpleFactor_E_of_ne (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (ℓ : (I →₀ ℤ) →+ ℤ) {i j : I} (hij : i ≠ j)
    (hℓ : 0 < ℓ (Finsupp.single i 1)) :
    gradedHom k q (RootDatum.rootLattice C) ℓ (comulBar k q (RootDatum.rootLattice C)
        (braid k q hC hq i (E k q (RootDatum.rootLattice C) j))) * simpleFactor k q C ℓ i =
      simpleFactor k q C ℓ i * gradedHom k q (RootDatum.rootLattice C) ℓ
        (Algebra.TensorProduct.map (braid k q hC hq i : Uq k q (RootDatum.rootLattice C) →ₐ[k] _)
          (braid k q hC hq i : Uq k q (RootDatum.rootLattice C) →ₐ[k] _)
          (comulBar k q (RootDatum.rootLattice C) (E k q (RootDatum.rootLattice C) j))) := by
  have hroot : ∀ l, (RootDatum.rootLattice C).root l = Finsupp.single l 1 := fun _ => rfl
  have hs := isString_E (k := k) (q := q) (C := C) hij
  have hK : K k q (RootDatum.rootLattice C)
      (C.rootLatticeReflection i (Finsupp.single j (-1))) =
      K k q (RootDatum.rootLattice C) (Finsupp.single i (-1)) ^ (-C.cartan i j).toNat *
        K k q (RootDatum.rootLattice C) (Finsupp.single j (-1)) := by
    have e : C.rootLatticeReflection i (Finsupp.single j (-1)) =
        (-C.cartan i j).toNat • Finsupp.single i (-1) + Finsupp.single j (-1) := by
      rw [Finsupp.single_neg, map_neg, rootLatticeReflection_single_one (Ne.symm hij), neg_add,
        ← smul_neg, ← Finsupp.single_neg, ← Finsupp.single_neg, add_comm]
    rw [e, ← K_mul_K, K_nsmul]
  have hL : K k q (RootDatum.rootLattice C) (Finsupp.single j (-1)) *
      F k q (RootDatum.rootLattice C) i = (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) •
        (F k q (RootDatum.rootLattice C) i *
          K k q (RootDatum.rootLattice C) (Finsupp.single j (-1))) := by
    have h := K_single_mul_F (k := k) (q := q) (C := C) j i (-1)
    have e : -(-1 * C.cartan j i) = 1 * C.cartan j i := by ring
    rwa [e, zpow_d_cartan_comm i j 1, one_mul] at h
  have htop : ∀ a : ℤ,
      single a (stringE k q C i j (-C.cartan i j).toNat ⊗ₜ[k]
          (K k q (RootDatum.rootLattice C) (Finsupp.single i (-1)) ^ (-C.cartan i j).toNat *
            K k q (RootDatum.rootLattice C) (Finsupp.single j (-1)))) *
        simpleFactor k q C ℓ i =
      simpleFactor k q C ℓ i *
        single a (stringE k q C i j (-C.cartan i j).toNat ⊗ₜ[k]
          (K k q (RootDatum.rootLattice C) (Finsupp.single i (-1)) ^ (-C.cartan i j).toNat *
            K k q (RootDatum.rootLattice C) (Finsupp.single j (-1)))) := fun a =>
    single_tmul_mul_simpleFactor_comm ℓ i a
      (by rw [mul_mul_mul_comm, mul_comm _ (((q ^ C.d i) ^ C.cartan i j : kˣ) : k), hs.ρ_mul,
        ← mul_pow, mul_comm _ (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k), hs.p_mul, one_pow, one_mul])
      (hs.qString_mul_of_succ_eq_zero (stringE_succ_eq_zero hij))
      (pow_mul_mul_of_mul_eq_smul hs.K'_f hL _)
  have hl : gradedHom k q (RootDatum.rootLattice C) ℓ (comulBar k q (RootDatum.rootLattice C)
        (stringE k q C i j (-C.cartan i j).toNat)) * simpleFactor k q C ℓ i =
      simpleFactor k q C ℓ i *
        (single (ℓ (Finsupp.single j 1 + (-C.cartan i j).toNat • Finsupp.single i 1))
          (stringE k q C i j (-C.cartan i j).toNat ⊗ₜ[k]
          (K k q (RootDatum.rootLattice C) (Finsupp.single i (-1)) ^ (-C.cartan i j).toNat *
            K k q (RootDatum.rootLattice C) (Finsupp.single j (-1)))) +
        gradedHom k q (RootDatum.rootLattice C) ℓ
          ((1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k]
            stringE k q C i j (-C.cartan i j).toNat)) := by
    rw [comulBar_stringE hij, map_add, add_mul,
      gradedHom_qString_comulBar_E_mul_simpleFactor hq ℓ hij hℓ,
      gradedHom_tmul ℓ (stringE_mem_gradedPart i j _), htop, ← mul_add]
  have hr : gradedHom k q (RootDatum.rootLattice C) ℓ
        (Algebra.TensorProduct.map (braid k q hC hq i : Uq k q (RootDatum.rootLattice C) →ₐ[k] _)
          (braid k q hC hq i : Uq k q (RootDatum.rootLattice C) →ₐ[k] _)
          (comulBar k q (RootDatum.rootLattice C) (E k q (RootDatum.rootLattice C) j))) =
      (qFactorial (q ^ C.d i) (-C.cartan i j).toNat)⁻¹ •
        (single (ℓ (Finsupp.single j 1 + (-C.cartan i j).toNat • Finsupp.single i 1))
          (stringE k q C i j (-C.cartan i j).toNat ⊗ₜ[k]
          (K k q (RootDatum.rootLattice C) (Finsupp.single i (-1)) ^ (-C.cartan i j).toNat *
            K k q (RootDatum.rootLattice C) (Finsupp.single j (-1)))) +
        gradedHom k q (RootDatum.rootLattice C) ℓ
          ((1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k]
            stringE k q C i j (-C.cartan i j).toNat)) := by
    rw [comulBar_E, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      map_one, AlgEquiv.coe_toAlgHom, braid_E, braid_K, braidE, if_neg (Ne.symm hij), hroot,
      ← Finsupp.single_neg, hK, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
      ← smul_add, map_smul, map_add, gradedHom_tmul ℓ (stringE_mem_gradedPart i j _)]
  rw [braid_E, braidE, if_neg (Ne.symm hij), map_smul, map_smul, hr]
  exact smul_mul_eq_mul_smul hl _

omit [Fintype I] [DecidableEq I] in
/-- The coproduct `Δ̄` of the string elements of the `F`s:
`Δ̄(t_m) = P_m + K_i^m K_j ⊗ t_m`, where `P_m` is the string of `F_j ⊗ 1` under `Δ̄(F_i)`. -/
theorem comulBar_stringF {i j : I} (hij : i ≠ j) (m : ℕ) :
    comulBar k q (RootDatum.rootLattice C) (stringF k q C i j m) =
      qString (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k)
          (comulBar k q (RootDatum.rootLattice C) (F k q (RootDatum.rootLattice C) i))
          (F k q (RootDatum.rootLattice C) j ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C))) m +
        (K k q (RootDatum.rootLattice C) (Finsupp.single i 1) ^ m *
            K k q (RootDatum.rootLattice C) (Finsupp.single j 1)) ⊗ₜ[k]
          stringF k q C i j m := by
  have hroot : ∀ l, (RootDatum.rootLattice C).root l = Finsupp.single l 1 := fun _ => rfl
  have hL : K k q (RootDatum.rootLattice C) (Finsupp.single j 1) *
      F k q (RootDatum.rootLattice C) i = (((q ^ C.d i) ^ (-C.cartan i j) : kˣ) : k) •
        (F k q (RootDatum.rootLattice C) i *
          K k q (RootDatum.rootLattice C) (Finsupp.single j 1)) := by
    have h := K_single_mul_F (k := k) (q := q) (C := C) j i 1
    have e : -(1 * C.cartan j i) = -1 * C.cartan j i := by ring
    rwa [e, zpow_d_cartan_comm i j (-1), neg_one_mul] at h
  have e2 := (isString_F (k := k) (q := q) (C := C) hij).qString_add_mul
    Algebra.TensorProduct.includeRight Algebra.TensorProduct.includeLeft
    (fun a b => (includeLeft_mul_includeRight_comm b a).symm) hL (K_comm _ _) m
  simp only [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] at e2
  have e3 : comulBar k q (RootDatum.rootLattice C) (stringF k q C i j m) =
      qString (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k)
        (comulBar k q (RootDatum.rootLattice C) (F k q (RootDatum.rootLattice C) i))
        (comulBar k q (RootDatum.rootLattice C) (F k q (RootDatum.rootLattice C) j)) m :=
    map_twAd _ _ _ _
  rw [e3, comulBar_F j, qString, twAd_add_right, hroot, ← qString, ← qString]
  congr 1
  rw [comulBar_F, hroot, add_comm]
  exact e2

omit [Fintype I] [DecidableEq I] in
/-- The rank-one quasi-R-matrix of `i` carries the string of `F_j ⊗ 1` under `Δ̄(F_i)` to the
image `t_m ⊗ 1` of the string of `F_j` under `F_i`. -/
theorem gradedHom_qString_comulBar_F_mul_simpleFactor (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ℓ : (I →₀ ℤ) →+ ℤ) {i j : I} (hij : i ≠ j) (hℓ : 0 < ℓ (Finsupp.single i 1)) (m : ℕ) :
    gradedHom k q (RootDatum.rootLattice C) ℓ
        (qString (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k)
          (comulBar k q (RootDatum.rootLattice C) (F k q (RootDatum.rootLattice C) i))
          (F k q (RootDatum.rootLattice C) j ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C))) m) *
        simpleFactor k q C ℓ i =
      simpleFactor k q C ℓ i * gradedHom k q (RootDatum.rootLattice C) ℓ
        (stringF k q C i j m ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C))) := by
  have hroot : ∀ l, (RootDatum.rootLattice C).root l = Finsupp.single l 1 := fun _ => rfl
  have hZ : gradedHom k q (RootDatum.rootLattice C) ℓ
        (F k q (RootDatum.rootLattice C) j ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C))) *
        simpleFactor k q C ℓ i =
      simpleFactor k q C ℓ i * gradedHom k q (RootDatum.rootLattice C) ℓ
        (F k q (RootDatum.rootLattice C) j ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C))) := by
    rw [gradedHom_tmul ℓ (F_mem_gradedPart k q _ j)]
    exact single_tmul_mul_simpleFactor_comm ℓ i _ (c := 1) (c' := 1) (one_mul 1)
      (by rw [one_smul]; exact (E_mul_F_comm hij).symm)
      (by rw [one_mul, mul_one, one_smul])
  have h1 := qString_mul_eq_mul_qString (gradedHom_comulBar_mul_simpleFactor_F hq ℓ i hℓ) hZ
    (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k) m
  have h2 : gradedHom k q (RootDatum.rootLattice C) ℓ
      (qString (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k)
        (comulBar k q (RootDatum.rootLattice C) (F k q (RootDatum.rootLattice C) i))
        (F k q (RootDatum.rootLattice C) j ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C))) m) =
      qString (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k)
        (gradedHom k q (RootDatum.rootLattice C) ℓ
          (comulBar k q (RootDatum.rootLattice C) (F k q (RootDatum.rootLattice C) i)))
        (gradedHom k q (RootDatum.rootLattice C) ℓ
          (F k q (RootDatum.rootLattice C) j ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C)))) m :=
    map_twAd _ _ _ _
  have e2 := (isString_F (k := k) (q := q) (C := C) hij).qString_add_map
    Algebra.TensorProduct.includeRight Algebra.TensorProduct.includeLeft
    (fun a b => (includeLeft_mul_includeRight_comm b a).symm) m
  simp only [Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one] at e2
  have h3 : qString (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) (((q ^ C.d i) ^ (2 : ℤ) : kˣ) : k)
        (gradedHom k q (RootDatum.rootLattice C) ℓ
          (comul k q (RootDatum.rootLattice C) (F k q (RootDatum.rootLattice C) i)))
        (gradedHom k q (RootDatum.rootLattice C) ℓ
          (F k q (RootDatum.rootLattice C) j ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C)))) m =
      gradedHom k q (RootDatum.rootLattice C) ℓ
        (stringF k q C i j m ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C))) := by
    rw [stringF, ← e2, comul_F, hroot, ← Finsupp.single_neg,
      add_comm (K k q (RootDatum.rootLattice C) (Finsupp.single i (-1)) ⊗ₜ[k]
        F k q (RootDatum.rootLattice C) i)]
    exact (map_twAd _ _ _ _).symm
  rw [h2, h1, h3]

/-- `Δ̄(T_i F_j) Ψ_i = Ψ_i (T_i ⊗ T_i) Δ̄(F_j)` for `j ≠ i`. -/
theorem gradedHom_comulBar_braid_mul_simpleFactor_F_of_ne (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (ℓ : (I →₀ ℤ) →+ ℤ) {i j : I} (hij : i ≠ j)
    (hℓ : 0 < ℓ (Finsupp.single i 1)) :
    gradedHom k q (RootDatum.rootLattice C) ℓ (comulBar k q (RootDatum.rootLattice C)
        (braid k q hC hq i (F k q (RootDatum.rootLattice C) j))) * simpleFactor k q C ℓ i =
      simpleFactor k q C ℓ i * gradedHom k q (RootDatum.rootLattice C) ℓ
        (Algebra.TensorProduct.map (braid k q hC hq i : Uq k q (RootDatum.rootLattice C) →ₐ[k] _)
          (braid k q hC hq i : Uq k q (RootDatum.rootLattice C) →ₐ[k] _)
          (comulBar k q (RootDatum.rootLattice C) (F k q (RootDatum.rootLattice C) j))) := by
  have hroot : ∀ l, (RootDatum.rootLattice C).root l = Finsupp.single l 1 := fun _ => rfl
  have hs := isString_F (k := k) (q := q) (C := C) hij
  have hK : K k q (RootDatum.rootLattice C)
      (C.rootLatticeReflection i (Finsupp.single j 1)) =
      K k q (RootDatum.rootLattice C) (Finsupp.single i 1) ^ (-C.cartan i j).toNat *
        K k q (RootDatum.rootLattice C) (Finsupp.single j 1) := by
    rw [rootLatticeReflection_single_one (Ne.symm hij), add_comm, ← K_mul_K, K_nsmul]
  have hmem : K k q (RootDatum.rootLattice C) (Finsupp.single i 1) ^ (-C.cartan i j).toNat *
      K k q (RootDatum.rootLattice C) (Finsupp.single j 1) ∈
        gradedPart k q (RootDatum.rootLattice C) 0 := by
    rw [← hK]
    exact K_mem_gradedPart k q _ _
  have hL : K k q (RootDatum.rootLattice C) (Finsupp.single j 1) *
      E k q (RootDatum.rootLattice C) i = (((q ^ C.d i) ^ C.cartan i j : kˣ) : k) •
        (E k q (RootDatum.rootLattice C) i *
          K k q (RootDatum.rootLattice C) (Finsupp.single j 1)) := by
    have h := K_single_mul_E (k := k) (q := q) (C := C) j i 1
    rwa [zpow_d_cartan_comm i j 1, one_mul] at h
  have htop : ∀ a : ℤ,
      single a ((K k q (RootDatum.rootLattice C) (Finsupp.single i 1) ^ (-C.cartan i j).toNat *
            K k q (RootDatum.rootLattice C) (Finsupp.single j 1)) ⊗ₜ[k]
          stringF k q C i j (-C.cartan i j).toNat) * simpleFactor k q C ℓ i =
      simpleFactor k q C ℓ i *
        single a ((K k q (RootDatum.rootLattice C) (Finsupp.single i 1) ^ (-C.cartan i j).toNat *
            K k q (RootDatum.rootLattice C) (Finsupp.single j 1)) ⊗ₜ[k]
          stringF k q C i j (-C.cartan i j).toNat) := fun a =>
    single_tmul_mul_simpleFactor_comm ℓ i a
      (by rw [mul_mul_mul_comm, hs.ρ_mul, ← mul_pow, hs.p_mul, one_pow, one_mul])
      (pow_mul_mul_of_mul_eq_smul hs.K'_f hL _)
      (hs.qString_mul_of_succ_eq_zero (stringF_succ_eq_zero hij))
  have hl : gradedHom k q (RootDatum.rootLattice C) ℓ (comulBar k q (RootDatum.rootLattice C)
        (stringF k q C i j (-C.cartan i j).toNat)) * simpleFactor k q C ℓ i =
      simpleFactor k q C ℓ i *
        (gradedHom k q (RootDatum.rootLattice C) ℓ
          (stringF k q C i j (-C.cartan i j).toNat ⊗ₜ[k]
            (1 : Uq k q (RootDatum.rootLattice C))) +
        single (ℓ 0)
          ((K k q (RootDatum.rootLattice C) (Finsupp.single i 1) ^ (-C.cartan i j).toNat *
            K k q (RootDatum.rootLattice C) (Finsupp.single j 1)) ⊗ₜ[k]
          stringF k q C i j (-C.cartan i j).toNat)) := by
    rw [comulBar_stringF hij, map_add, add_mul,
      gradedHom_qString_comulBar_F_mul_simpleFactor hq ℓ hij hℓ,
      gradedHom_tmul ℓ hmem, htop, ← mul_add]
  have hr : gradedHom k q (RootDatum.rootLattice C) ℓ
        (Algebra.TensorProduct.map (braid k q hC hq i : Uq k q (RootDatum.rootLattice C) →ₐ[k] _)
          (braid k q hC hq i : Uq k q (RootDatum.rootLattice C) →ₐ[k] _)
          (comulBar k q (RootDatum.rootLattice C) (F k q (RootDatum.rootLattice C) j))) =
      ((-((q ^ C.d i : kˣ) : k)) ^ (-C.cartan i j).toNat *
          (qFactorial (q ^ C.d i) (-C.cartan i j).toNat)⁻¹) •
        (gradedHom k q (RootDatum.rootLattice C) ℓ
          (stringF k q C i j (-C.cartan i j).toNat ⊗ₜ[k]
            (1 : Uq k q (RootDatum.rootLattice C))) +
        single (ℓ 0)
          ((K k q (RootDatum.rootLattice C) (Finsupp.single i 1) ^ (-C.cartan i j).toNat *
            K k q (RootDatum.rootLattice C) (Finsupp.single j 1)) ⊗ₜ[k]
          stringF k q C i j (-C.cartan i j).toNat)) := by
    rw [comulBar_F, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      map_one, AlgEquiv.coe_toAlgHom, braid_F, braid_K, braidF, if_neg (Ne.symm hij), hroot,
      hK, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← smul_add, map_smul, map_add,
      gradedHom_tmul ℓ hmem]
  rw [braid_F, braidF, if_neg (Ne.symm hij), map_smul, map_smul, hr]
  exact smul_mul_eq_mul_smul hl _

/-- **The rank-one quasi-R-matrix and the braid operator.**  For every `u` in `U`,
`Δ̄(T_i u) Ψ_i = Ψ_i (T_i ⊗ T_i)(Δ̄ u)`: up to conjugation by the rank-one quasi-R-matrix, Lusztig's
braid operator `T_i` is compatible with the coproduct `Δ̄`. -/
theorem gradedHom_comulBar_braid_mul_simpleFactor (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (ℓ : (I →₀ ℤ) →+ ℤ) (i : I)
    (hℓ : 0 < ℓ (Finsupp.single i 1)) (u : Uq k q (RootDatum.rootLattice C)) :
    gradedHom k q (RootDatum.rootLattice C) ℓ (comulBar k q (RootDatum.rootLattice C)
        (braid k q hC hq i u)) * simpleFactor k q C ℓ i =
      simpleFactor k q C ℓ i * gradedHom k q (RootDatum.rootLattice C) ℓ
        (Algebra.TensorProduct.map (braid k q hC hq i : Uq k q (RootDatum.rootLattice C) →ₐ[k] _)
          (braid k q hC hq i : Uq k q (RootDatum.rootLattice C) →ₐ[k] _)
          (comulBar k q (RootDatum.rootLattice C) u)) := by
  have key := map_mul_eq_mul_map
    (((gradedHom k q (RootDatum.rootLattice C) ℓ).comp
      (comulBar k q (RootDatum.rootLattice C))).comp
        (braid k q hC hq i : Uq k q (RootDatum.rootLattice C) →ₐ[k] _))
    (((gradedHom k q (RootDatum.rootLattice C) ℓ).comp
      (Algebra.TensorProduct.map (braid k q hC hq i : Uq k q (RootDatum.rootLattice C) →ₐ[k] _)
        (braid k q hC hq i : Uq k q (RootDatum.rootLattice C) →ₐ[k] _))).comp
          (comulBar k q (RootDatum.rootLattice C)))
    (simpleFactor k q C ℓ i)
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at key
  refine key (fun j => ?_) (fun j => ?_) (fun μ => ?_) u
  · by_cases hj : j = i
    · subst hj
      rw [comulBar_braid_E_self, map_braid_comulBar_E_self, map_neg, map_neg, map_mul, map_mul,
        gradedHom_tmul ℓ (K_mem_gradedPart k q _ _)]
      exact neg_mul_mul_eq_mul_neg_mul (gradedHom_comulBar_mul_simpleFactor_F hq ℓ j hℓ)
        (single_K_tmul_K_mul_simpleFactor_comm ℓ j _ _)
    · exact gradedHom_comulBar_braid_mul_simpleFactor_E_of_ne hC hq ℓ (Ne.symm hj) hℓ
  · by_cases hj : j = i
    · subst hj
      rw [comulBar_braid_F_self, map_braid_comulBar_F_self, map_neg, map_neg, map_mul, map_mul,
        gradedHom_tmul ℓ (K_mem_gradedPart k q _ _)]
      exact neg_mul_mul_eq_mul_neg_mul' (single_K_tmul_K_mul_simpleFactor_comm ℓ j _ _)
        (gradedHom_comulBar_mul_simpleFactor_E hq ℓ j hℓ)
    · exact gradedHom_comulBar_braid_mul_simpleFactor_F_of_ne hC hq ℓ (Ne.symm hj) hℓ
  · rw [braid_K, comulBar_K, comulBar_K, Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom,
      braid_K, gradedHom_tmul ℓ (K_mem_gradedPart k q _ _)]
    exact single_K_tmul_K_mul_simpleFactor_comm ℓ i _ _

end braid

end Uq

end QuantumGroup
