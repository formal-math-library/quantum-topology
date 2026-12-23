import Canon.Other.Proofs.Lemmas.Category.BasedRing.RegularTrace
import Canon.Other.Proofs.Lemmas.Category.Modular.GaussSum
import Canon.Other.Proofs.Lemmas.Category.Modular.Vafa

/-!
# The order of a twist divides `D^(5/2)`

Vafa's cancellation, carried out in the fusion ring, shows that the order `n` of the twist of a
simple class `m` divides `z ^ 2 * [m]` in that lattice, for `z` the sum of the products of dual
basis elements. If `D / χ z` is an algebraic integer for every character `χ` then so is
`D ^ 5 / n ^ 2`, hence `n` divides `D ^ 2 * √D`.
-/

open CategoryTheory MonoidalCategory TensorProduct

namespace Canon

universe w v u

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [BraidedCategory C] [RibbonCategory C] [IsFusionCategory k C] [Finite (SimpleClass C)]

open GrothendieckRing

omit [IsAlgClosed k] [Finite (SimpleClass C)] [RibbonCategory C] in
/-- The Grothendieck ring of a braided category is commutative. -/
theorem GrothendieckRing.mul_comm_of_braided (x y : GrothendieckRing k C) : x * y = y * x := by
  have key : LinearMap.mul ℤ (GrothendieckRing k C) =
      (LinearMap.mul ℤ (GrothendieckRing k C)).flip := by
    refine LinearMap.ext_basis (GrothendieckRing.basis k C) (GrothendieckRing.basis k C)
      fun s t => ?_
    simp only [LinearMap.mul_apply_apply, LinearMap.flip_apply, basis_mul_basis]
    exact classOf_congr k (β_ s.rep t.rep)
  exact LinearMap.congr_fun (LinearMap.congr_fun key x) y

/-- Vafa's cancellation: each coordinate of `z ^ 2 * [m]` in the fusion basis annihilates the
twist of `m`, written additively. -/
theorem zsmul_ofMul_twistScalar_eq_zero (m : SimpleClass C) (s : SimpleClass C) :
    (GrothendieckRing.basis k C).repr
        ((∑ i, GrothendieckRing.basis k C i * GrothendieckRing.basis k C (dualClass k i)) ^ 2 *
          GrothendieckRing.basis k C m) s •
      Additive.ofMul (Units.mk0 (twistScalar k m.rep) (twistScalar_ne_zero m.rep)) = 0 := by
  classical
  let _ : CommRing (GrothendieckRing k C) :=
    { GrothendieckRing.instRing k C with mul_comm := GrothendieckRing.mul_comm_of_braided }
  let b := GrothendieckRing.basis k C
  have hb : IsBasedInvolution b (dualClass k) := isBasedInvolution_dualClass k
  let θ : SimpleClass C → kˣ := fun s =>
    Units.mk0 (twistScalar k s.rep) (twistScalar_ne_zero s.rep)
  let t : SimpleClass C → GrothendieckRing k C ⊗[ℤ] Additive kˣ := fun s =>
    (1 : GrothendieckRing k C) ⊗ₜ Additive.ofMul (θ s)
  let N : SimpleClass C → SimpleClass C → SimpleClass C → ℕ := fun a b c =>
    multiplicity k (a.rep ⊗ b.rep) c
  have hN : ∀ a c p, (N a c p : ℤ) = b.repr (b a * b c) p := fun a c p => by
    simp [N, b, basis_mul_basis]
  have hd : ∀ a c, ∑ r, (N a c r : GrothendieckRing k C) * b r = b a * b c := fun a c => by
    conv_rhs => rw [← b.sum_repr (b a * b c)]
    exact Finset.sum_congr rfl fun r _ => by rw [← hN, natCast_zsmul, nsmul_eq_mul]
  have hdual : ∀ j p, ∑ i, b (dualClass k i) * (N i j p : GrothendieckRing k C) =
      b (dualClass k p) * b j := fun j p => by
    conv_rhs => rw [← b.sum_repr (b (dualClass k p) * b j)]
    rw [← Equiv.sum_comp hb.involutive.toPerm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Function.Involutive.coe_toPerm, hb.involutive i, mul_comm, ← nsmul_eq_mul,
      ← natCast_zsmul, hN]
    congr 1
    rw [hb.repr_dual_mul i p j, hb.repr_dual_mul p i j, mul_comm]
  have heq : ∀ a b c r,
      (∑ p, (N a b p : GrothendieckRing k C) * N p c r) • (t a + t b + t c + t r) =
      ∑ p, ((N a b p : GrothendieckRing k C) * N p c r + N a c p * N p b r +
        N b c p * N p a r) • t p := by
    intro a b c r
    have hθ : (θ a * θ b * θ c * θ r) ^ (∑ p, N a b p * N p c r) =
        ∏ p, θ p ^ (N a b p * N p c r + N a c p * N p b r + N b c p * N p a r) :=
      Units.ext (by simpa [θ, N] using vafa_equation a b c r)
    have h := congrArg (fun x => (1 : GrothendieckRing k C) ⊗ₜ[ℤ] Additive.ofMul x) hθ
    simp only [ofMul_pow, ofMul_mul, ofMul_prod, tmul_sum, tmul_smul, tmul_add] at h
    have hs : ∀ (n : ℕ) (x : GrothendieckRing k C ⊗[ℤ] Additive kˣ),
        n • x = (n : GrothendieckRing k C) • x := fun n x =>
      (Nat.cast_smul_eq_nsmul _ n x).symm
    simpa only [t, hs, Nat.cast_sum, Nat.cast_mul, Nat.cast_add] using h
  have h := sq_sum_mul_mul_smul_eq_zero N b (fun i => b (dualClass k i)) t hd hdual heq m
  simp only [t, TensorProduct.smul_tmul', smul_eq_mul, mul_one] at h
  let ev : GrothendieckRing k C ⊗[ℤ] Additive kˣ →ₗ[ℤ] Additive kˣ :=
    TensorProduct.lift ((LinearMap.lsmul ℤ (Additive kˣ)).comp (b.coord s))
  have hev := congrArg ev h
  rw [map_zero] at hev
  simp only [θ, b, mul_comm (GrothendieckRing.basis k C (dualClass k _))] at hev
  exact hev

/-- The lattice element `z ^ 2 * [m]` is a multiple of the order of the twist of `m`. -/
theorem exists_eq_orderOf_twistScalar_nsmul (m : SimpleClass C) :
    ∃ u : GrothendieckRing k C,
      (∑ i, GrothendieckRing.basis k C i * GrothendieckRing.basis k C (dualClass k i)) ^ 2 *
          GrothendieckRing.basis k C m = orderOf (twistScalar k m.rep) • u := by
  classical
  set x := (∑ i, GrothendieckRing.basis k C i * GrothendieckRing.basis k C (dualClass k i)) ^ 2 *
    GrothendieckRing.basis k C m
  have hdvd : ∀ s,
      (orderOf (twistScalar k m.rep) : ℤ) ∣ (GrothendieckRing.basis k C).repr x s :=
    fun s => by
      have h := zsmul_ofMul_twistScalar_eq_zero (k := k) m s
      rw [← addOrderOf_dvd_iff_zsmul_eq_zero, addOrderOf_ofMul_eq_orderOf, ← orderOf_units] at h
      exact h
  choose c hc using hdvd
  refine ⟨(GrothendieckRing.basis k C).equivFun.symm c, ?_⟩
  refine (GrothendieckRing.basis k C).ext_elem fun s => ?_
  rw [← natCast_zsmul, map_zsmul, Finsupp.smul_apply, ← Module.Basis.equivFun_apply,
    ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply, smul_eq_mul,
    Module.Basis.equivFun_apply, hc]

/-- If `D / f` is an algebraic integer for every formal codegree `f` then the order of each twist
divides `D ^ 2 * √D`. -/
theorem hasOrderDvd_twistScalar_sq_mul_sqrt [CharZero k]
    (hD : ∀ χ : GrothendieckRing k C →+* k, IsIntegral ℤ (sphericalDim k C /
      ∑ s, χ (GrothendieckRing.basis k C s) * χ (GrothendieckRing.basis k C (dualClass k s))))
    {r : k} (hr : r ^ 2 = sphericalDim k C) (m : SimpleClass C) :
    HasOrderDvd (twistScalar k m.rep) (sphericalDim k C ^ 2 * r) := by
  classical
  refine ⟨isOfFinOrder_twistScalar m, ?_⟩
  let _ : CommRing (GrothendieckRing k C) :=
    { GrothendieckRing.instRing k C with mul_comm := GrothendieckRing.mul_comm_of_braided }
  have : Simple (𝟙_ C) := simple_unit k (C := C)
  obtain ⟨u, hu⟩ := exists_eq_orderOf_twistScalar_nsmul (k := k) m
  obtain ⟨u', hu'⟩ := exists_eq_orderOf_twistScalar_nsmul (k := k) (dualClass k m)
  rw [twistScalar_dualClass] at hu'
  have he : GrothendieckRing.basis k C (unitClass k C) = 1 := by
    rw [one_eq_classOf, classOf_simple]
    rfl
  have hn : orderOf (twistScalar k m.rep) ≠ 0 := (isOfFinOrder_twistScalar m).orderOf_pos.ne'
  refine IsIntegral.of_pow two_pos ?_
  rw [div_pow, mul_pow, hr, ← pow_mul, ← pow_succ]
  exact BasedRing.isIntegral_pow_five_div_sq (isBasedInvolution_dualClass k) he
    (fun χ => by simpa only [map_sum, map_mul] using hD χ) hn hu hu'

end Canon
