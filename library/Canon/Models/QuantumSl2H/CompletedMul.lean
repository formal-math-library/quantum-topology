import Canon.Models.QuantumSl2H.CompletedTensor

noncomputable section

open TensorProduct PowerSeries CompletedTensorProduct

namespace UhSl2

local notation "𝔥" => Ideal.span {(PowerSeries.X : PowerSeries ℚ)}
local notation "ιc" => AdicCompletion.of 𝔥

namespace Completed

attribute [local instance] psAlgebra

section Completion

variable {M N : Type*} [AddCommGroup M] [Module ℚ⟦X⟧ M] [AddCommGroup N] [Module ℚ⟦X⟧ N]

theorem tensor_of_tmul_of (x : M) (y : N) :
    tensor M N (ιc M x ⊗ₜ ιc N y) = ιc _ (x ⊗ₜ y) := by
  have := AdicCompletion.isAdicComplete (M := M ⊗[ℚ⟦X⟧] N)
    (Submodule.fg_span_singleton (PowerSeries.X : PowerSeries ℚ))
  exact AdicCompletion.ofLinearEquiv_symm_of 𝔥 _

theorem completedMul_of (A : Type*) [Ring A] [Algebra ℚ⟦X⟧ A] (a b : A) :
    completedMul A (ιc A a) (ιc A b) = ιc A (a * b) := by
  simp only [completedMul, TensorProduct.curry_apply, LinearMap.comp_apply, tensor_of_tmul_of]
  rfl

/-- `x ≡ ι(m)` mod `hⁿ` in `M̂` when `x` and `m` agree at level `n`. -/
theorem sub_of_mem {x : AdicCompletion 𝔥 M} {n : ℕ} {m : M}
    (hx : x.val n = Submodule.Quotient.mk m) :
    x - ιc M m ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ (AdicCompletion 𝔥 M)) := by
  rw [AdicCompletion.pow_smul_top_eq_ker_eval (Submodule.fg_span_singleton _), LinearMap.mem_ker,
    map_sub, AdicCompletion.eval_apply, AdicCompletion.eval_of, hx, Submodule.mkQ_apply, sub_self]

theorem mul_mem_left {A : Type*} [Ring A] [Algebra ℚ⟦X⟧ A] {n : ℕ} {a : A}
    (ha : a ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ A)) (b : A) :
    a * b ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ A) := by
  obtain ⟨a', rfl⟩ := mem_pow_smul_top.1 ha
  rw [smul_mul_assoc]
  exact pow_smul_mem le_rfl _

theorem mul_mem_right {A : Type*} [Ring A] [Algebra ℚ⟦X⟧ A] {n : ℕ} (a : A) {b : A}
    (hb : b ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ A)) :
    a * b ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ A) := by
  obtain ⟨b', rfl⟩ := mem_pow_smul_top.1 hb
  rw [mul_smul_comm]
  exact pow_smul_mem le_rfl _

theorem mul_sub_mul_mem {A : Type*} [Ring A] [Algebra ℚ⟦X⟧ A] {n : ℕ} {a a' b b' : A}
    (ha : a - a' ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ A))
    (hb : b - b' ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ A)) :
    a * b - a' * b' ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ A) := by
  have e : a * b - a' * b' = (a - a') * b + a' * (b - b') := by noncomm_ring
  rw [e]
  exact add_mem (mul_mem_left ha _) (mul_mem_right _ hb)

end Completion

variable {B : Type*} [Ring B] [Algebra ℚ B]

/-- For a multiplicative approximation of a `ℚ⟦h⟧`-algebra `A`, `Â ≃ B⟦h⟧` carries
`completedMul` to the product. -/
theorem Approx.equiv_completedMul {A : Type*} [Ring A] [Algebra ℚ⟦X⟧ A] (D : Approx B A)
    (hmul : ∀ a b, D.toFun (a * b) = D.toFun a * D.toFun b) (x y : AdicCompletion 𝔥 A) :
    D.equiv (completedMul A x y) = D.equiv x * D.equiv y := by
  ext k
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ (x.val (k + 1))
  obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.val (k + 1))
  have h1 : completedMul A x y - ιc A (a * b) ∈
      (𝔥 ^ (k + 1) • ⊤ : Submodule ℚ⟦X⟧ (AdicCompletion 𝔥 A)) := by
    have e : completedMul A x y - ιc A (a * b) = (completedMul A).flip y (x - ιc A a) +
        completedMul A (ιc A a) (y - ιc A b) := by
      simp only [LinearMap.flip_apply, map_sub, completedMul_of]
      abel
    rw [e]
    exact add_mem (map_mem_pow_smul_top _ (sub_of_mem ha.symm))
      (map_mem_pow_smul_top _ (sub_of_mem hb.symm))
  have h2 : D.equiv (completedMul A x y) - D.toFun a * D.toFun b ∈
      (𝔥 ^ (k + 1) • ⊤ : Submodule ℚ⟦X⟧ B⟦X⟧) := by
    have := map_mem_pow_smul_top D.toCompletion h1
    rwa [map_sub, D.toCompletion_of, hmul] at this
  have h3 := mul_sub_mul_mem (D.equiv_sub_mem ha.symm) (D.equiv_sub_mem hb.symm)
  exact (coeff_eq_of_sub_mem h2 (Nat.lt_succ_self k)).trans
    (coeff_eq_of_sub_mem h3 (Nat.lt_succ_self k)).symm

section Lift

variable {A : Type*} [Ring A] [Algebra ℚ⟦X⟧ A] [IsAdicComplete 𝔥 A]

theorem mem_pow_zero {M : Type*} [AddCommGroup M] [Module ℚ⟦X⟧ M] (m : M) :
    m ∈ (𝔥 ^ 0 • ⊤ : Submodule ℚ⟦X⟧ M) :=
  mem_pow_smul_top.2 ⟨m, by simp⟩

theorem eq_of_sub_mem {z w : A} (h : ∀ n, z - w ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ A)) : z = w :=
  sub_eq_zero.1 (IsHausdorff.haus' (I := 𝔥) _ fun n => by rw [SModEq.zero]; exact h n)

variable (g : B →+* A)

/-- `lim_n Σ_{k<n} hᵏ g(xₖ)` in the complete algebra `A`. -/
def liftFun (x : B⟦X⟧) : A :=
  (IsPrecomplete.prec' (I := 𝔥) (fun n => part g.toAddMonoidHom n x)
    ((AdicCompletion.isAdicCauchy_iff 𝔥 A _).2 fun n => by
      rw [SModEq.sub_mem]; exact part_succ_sub g.toAddMonoidHom n x)).choose

theorem liftFun_sub_mem (x : B⟦X⟧) (n : ℕ) :
    liftFun g x - part g.toAddMonoidHom n x ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ A) := by
  have := (IsPrecomplete.prec' (I := 𝔥) (fun n => part g.toAddMonoidHom n x)
    ((AdicCompletion.isAdicCauchy_iff 𝔥 A _).2 fun n => by
      rw [SModEq.sub_mem]; exact part_succ_sub g.toAddMonoidHom n x)).choose_spec n
  rw [SModEq.sub_mem, ← neg_mem_iff, neg_sub] at this
  exact this

theorem liftFun_eq {x : B⟦X⟧} {z : A}
    (h : ∀ n, z - part g.toAddMonoidHom n x ∈ (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ A)) :
    liftFun g x = z :=
  eq_of_sub_mem fun n => by
    have e : liftFun g x - z = (liftFun g x - part g.toAddMonoidHom n x) -
        (z - part g.toAddMonoidHom n x) := by abel
    rw [e]
    exact sub_mem (liftFun_sub_mem g x n) (h n)

theorem liftFun_add (x y : B⟦X⟧) : liftFun g (x + y) = liftFun g x + liftFun g y :=
  liftFun_eq g fun n => by
    rw [part_add]
    convert add_mem (liftFun_sub_mem g x n) (liftFun_sub_mem g y n) using 1
    abel

theorem liftFun_one : liftFun g 1 = 1 :=
  liftFun_eq g fun n => by
    rcases n with _ | n
    · exact mem_pow_zero _
    · have : part g.toAddMonoidHom (n + 1) (1 : B⟦X⟧) = 1 := by
        rw [part, Finset.sum_eq_single 0]
        · simp
        · intro k _ hk; simp [coeff_one, hk]
        · simp
      rw [this, sub_self]
      exact zero_mem _

theorem part_mul_sub_mem (x y : B⟦X⟧) (n : ℕ) :
    part g.toAddMonoidHom n x * part g.toAddMonoidHom n y - part g.toAddMonoidHom n (x * y) ∈
      (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ A) := by
  have h1 : part g.toAddMonoidHom n x * part g.toAddMonoidHom n y =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        (X ^ (i + j) : ℚ⟦X⟧) • (g (coeff i x) * g (coeff j y)) := by
    rw [part, part, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_mul_smul_comm, ← pow_add]
    rfl
  have h2 : part g.toAddMonoidHom n (x * y) = ∑ k ∈ Finset.range n,
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        (X ^ (p.1 + p.2) : ℚ⟦X⟧) • (g (coeff p.1 x) * g (coeff p.2 y)) := by
    simp only [part, coeff_mul, map_sum, Finset.smul_sum, RingHom.toAddMonoidHom_eq_coe,
      AddMonoidHom.coe_coe, map_mul]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal.1 hp]
  rw [h1, h2]
  exact sum_sq_sub_sum_antidiagonal_mem (𝔥 ^ n • ⊤ : Submodule ℚ⟦X⟧ A).toAddSubgroup _ n
    fun i j h => pow_smul_mem h _

theorem liftFun_mul (x y : B⟦X⟧) : liftFun g (x * y) = liftFun g x * liftFun g y :=
  (liftFun_eq g fun n => by
    have e : liftFun g x * liftFun g y - part g.toAddMonoidHom n (x * y) =
        (liftFun g x * liftFun g y - part g.toAddMonoidHom n x * part g.toAddMonoidHom n y) +
          (part g.toAddMonoidHom n x * part g.toAddMonoidHom n y -
            part g.toAddMonoidHom n (x * y)) := by abel
    rw [e]
    exact add_mem (mul_sub_mul_mem (liftFun_sub_mem g x n) (liftFun_sub_mem g y n))
      (part_mul_sub_mem g x y n))

theorem sub_sum_X_pow_mul_C_mem (c : ℚ⟦X⟧) (n : ℕ) :
    ∃ c', c - ∑ k ∈ Finset.range n, X ^ k * C (coeff k c) = X ^ n * c' := by
  refine X_pow_dvd_iff.2 fun k hk => ?_
  simp only [map_sub, map_sum, coeff_X_pow_mul', coeff_C]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    split_ifs with h1 h2 <;> first | rfl | omega
  · simp [hk]

theorem liftFun_algebraMap (hg : ∀ q : ℚ, g (algebraMap ℚ B q) = algebraMap ℚ⟦X⟧ A (C q))
    (c : ℚ⟦X⟧) : liftFun g (algebraMap ℚ⟦X⟧ B⟦X⟧ c) = algebraMap ℚ⟦X⟧ A c :=
  liftFun_eq g fun n => by
    have e : part g.toAddMonoidHom n (algebraMap ℚ⟦X⟧ B⟦X⟧ c) =
        algebraMap ℚ⟦X⟧ A (∑ k ∈ Finset.range n, X ^ k * C (coeff k c)) := by
      simp only [part, map_sum, map_mul, Algebra.smul_def, map_pow]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← hg]
      rfl
    obtain ⟨c', hc'⟩ := sub_sum_X_pow_mul_C_mem c n
    rw [e, ← map_sub, hc', map_mul, ← Algebra.smul_def]
    exact pow_smul_mem le_rfl _

variable (hg : ∀ q : ℚ, g (algebraMap ℚ B q) = algebraMap ℚ⟦X⟧ A (C q))

/-- The `ℚ⟦h⟧`-algebra map `B⟦h⟧ → A`, `Σ hⁿ bₙ ↦ Σ hⁿ g(bₙ)`, extending `g : B → A`. -/
def liftAlg : B⟦X⟧ →ₐ[ℚ⟦X⟧] A where
  toFun := liftFun g
  map_one' := liftFun_one g
  map_mul' := liftFun_mul g
  map_zero' := by
    have := liftFun_add g 0 0
    rw [add_zero] at this
    exact left_eq_add.1 this
  map_add' := liftFun_add g
  commutes' := liftFun_algebraMap g hg

theorem liftAlg_apply (x : B⟦X⟧) : liftAlg g hg x = liftFun g x := rfl

/-- `liftAlg g` extends `g`. -/
theorem liftAlg_C (b : B) : liftAlg g hg (C b) = g b :=
  liftFun_eq g fun n => by
    rcases n with _ | n
    · exact mem_pow_zero _
    · have : part g.toAddMonoidHom (n + 1) (C b) = g b := by
        rw [part, Finset.sum_eq_single 0]
        · simp
        · intro k _ hk; simp [coeff_C, hk]
        · simp
      rw [this, sub_self]
      exact zero_mem _

/-- A `ℚ⟦h⟧`-algebra map `B⟦h⟧ → A` is determined by its values on the constants. -/
theorem liftAlg_unique (ψ : B⟦X⟧ →ₐ[ℚ⟦X⟧] A) (hψ : ∀ b, ψ (C b) = g b) : ψ = liftAlg g hg :=
  AlgHom.ext fun x => (liftFun_eq g fun n => by
    have h := (Approx.self B).sub_part_mem n x
    change x - part (Approx.self B).incl n x ∈ _ at h
    have e : part g.toAddMonoidHom n x = ψ (part (Approx.self B).incl n x) := by
      simp only [part, map_sum, map_smul]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact congrArg _ (hψ _).symm
    rw [e, ← map_sub]
    exact map_mem_pow_smul_top ψ.toLinearMap h).symm

end Lift

end Completed

end UhSl2
