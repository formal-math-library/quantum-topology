/-
Cyclic representations of the quantum Borel algebra are standard.
-/
import Canon.Lemmas.QuantumHyperbolic.CyclicSixJ.Borel
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Cyclic representations

Let `N > 0` and `ζ = exp (2πi / N)`. A representation of the quantum Borel algebra of dimension `N`
is cyclic if `D` is invertible in it. Such a representation has a basis of eigenvectors of `E` that
`D` permutes cyclically up to one scalar, and is therefore isomorphic to a standard one.

## Main results

* `QuantumHyperbolic.StandardRep.exists_equiv`: cyclic representations are standard.
-/

noncomputable section

namespace QuantumHyperbolic

variable {N : ℕ} [NeZero N] {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The powers of `D` take an eigenvector of `E` to eigenvectors. -/
theorem Borel.rep_E_pow_D {ζ : ℂ} (ρ : Borel ζ →ₐ[ℂ] Module.End ℂ V) {v : V} {c : ℂ}
    (h : ρ (gen ζ .E) v = c • v) (n : ℕ) :
    ρ (gen ζ .E) ((ρ (gen ζ .D) ^ n) v) = (c * ζ ^ n) • (ρ (gen ζ .D) ^ n) v := by
  induction n with
  | zero => simp [h]
  | succ n ih =>
    have e (w : V) : ρ (gen ζ .E) (ρ (gen ζ .D) w) = ζ • ρ (gen ζ .D) (ρ (gen ζ .E) w) := by
      rw [← Module.End.mul_apply, ← map_mul, gen_E_mul_gen_D, map_smul, map_mul]
      rfl
    rw [pow_succ', Module.End.mul_apply, e, ih, map_smul, smul_smul]
    congr 1
    ring

/-- **Every cyclic representation is standard**: a representation of dimension `N` in which `D` is
invertible is isomorphic to a standard one. -/
theorem StandardRep.exists_equiv (hV : Module.finrank ℂ V = N)
    (ρ : Borel (ZMod.stdAddChar (1 : ZMod N)) →ₐ[ℂ] Module.End ℂ V)
    (hD : IsUnit (ρ (Borel.gen _ .D))) :
    ∃ (σ : StandardRep) (f : (ZMod N → ℂ) ≃ₗ[ℂ] V),
      f.toLinearMap ∈ Borel.intertwiners (σ.rep N) ρ := by
  have hN : 0 < N := NeZero.pos N
  have : Module.Finite ℂ V := Module.finite_of_finrank_pos (hV ▸ hN)
  have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℂ) (hV ▸ hN)
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (ρ (Borel.gen _ .E))
  obtain ⟨v, hv⟩ := hc.exists_hasEigenvector
  set E := ρ (Borel.gen _ .E)
  set D := ρ (Borel.gen _ .D)
  have hE (n : ℕ) : E ((D ^ n) v) = (c * ZMod.stdAddChar (n : ZMod N)) • (D ^ n) v := by
    rw [Borel.rep_E_pow_D ρ hv.apply_eq_smul, ← AddChar.map_nsmul_eq_pow, nsmul_one]
  have hne (n : ℕ) : (D ^ n) v ≠ 0 := fun h => hv.2 <|
    ((Module.End.isUnit_iff _).1 (hD.pow n)).1 (h.trans (map_zero _).symm)
  have hc0 : c ≠ 0 := fun h => hv.2 <| by
    have hu : IsUnit E := (Borel.unitE _).isUnit.map ρ
    exact ((Module.End.isUnit_iff _).1 hu).1 (by rw [hv.apply_eq_smul, h, zero_smul, map_zero])
  have hli : LinearIndependent ℂ fun i : ZMod N => (D ^ i.val) v :=
    Module.End.eigenvectors_linearIndependent' E (fun i : ZMod N => c * ZMod.stdAddChar i)
      (fun i j h => ZMod.injective_stdAddChar (mul_left_cancel₀ hc0 h)) _ fun i =>
        ⟨Module.End.mem_eigenspace_iff.2 (by rw [hE, ZMod.natCast_zmod_val]), hne _⟩
  let b := basisOfLinearIndependentOfCardEqFinrank' _ hli (by rw [ZMod.card, hV])
  have hb (i : ZMod N) : b i = (D ^ i.val) v := by simp [b]
  have hEb (i : ZMod N) : E (b i) = (c * ZMod.stdAddChar i) • b i := by
    rw [hb, hE, ZMod.natCast_zmod_val]
  obtain ⟨a, ha⟩ : ∃ a : ℂ, (D ^ N) v = a • v := by
    have hrep (i : ZMod N) : b.coord i ∘ₗ E = (c * ZMod.stdAddChar i) • b.coord i :=
      b.ext fun j => by
        obtain rfl | hj := eq_or_ne j i
        · simp [hEb]
        · simp [hEb, Finsupp.single_eq_of_ne hj.symm]
    refine ⟨b.repr ((D ^ N) v) 0, b.ext_elem fun i => ?_⟩
    have h := LinearMap.congr_fun (hrep i) ((D ^ N) v)
    have hv' : b 0 = v := by simp [hb]
    rw [LinearMap.comp_apply, hE, ZMod.natCast_self, AddChar.map_zero_eq_one, mul_one, map_smul,
      LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul, smul_eq_mul] at h
    rw [← hv', map_smul, b.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, hv']
    obtain rfl | hi := eq_or_ne i 0
    · simp
    · rw [Finsupp.single_eq_of_ne hi]
      have hχ : ZMod.stdAddChar i ≠ 1 := fun e => hi (ZMod.injective_stdAddChar (by simpa using e))
      have h' : c * (1 - ZMod.stdAddChar i) * b.repr ((D ^ N) v) i = 0 := by linear_combination h
      simpa [hc0, sub_eq_zero, hχ.symm] using h'
  have ha0 : a ≠ 0 := fun h => hne N (by rw [ha, h, zero_smul])
  obtain ⟨t, ht⟩ : ∃ t : ℂ, t ^ 2 = c := ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  obtain ⟨y, hy⟩ : ∃ y : ℂ, y ^ N = a := ⟨_, Complex.cpow_nat_inv_pow _ (NeZero.ne N)⟩
  have ht0 : t ≠ 0 := fun h => hc0 (by rw [← ht, h, zero_pow two_ne_zero])
  have hy0 : y ≠ 0 := fun h => ha0 (by rw [← hy, h, zero_pow (NeZero.ne N)])
  let b' := b.unitsSMul fun i => (Units.mk0 y hy0)⁻¹ ^ i.val
  have hb' (i : ZMod N) : b' i = (y⁻¹ ^ i.val) • b i := by
    simp [b', Module.Basis.unitsSMul_apply, Units.smul_def]
  have hpow (n : ℕ) : (D ^ n) v = y ^ n • b' (n : ZMod N) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      obtain hn | hn := lt_or_ge n N
      · rw [hb', hb, ZMod.val_natCast_of_lt hn, smul_smul, ← mul_pow, mul_inv_cancel₀ hy0, one_pow,
          one_smul]
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
        rw [pow_add, Module.End.mul_apply, ha, map_smul, ih m (by omega), smul_smul, ← hy, pow_add,
          mul_comm, Nat.cast_add, ZMod.natCast_self, add_zero]
  let f := (Pi.basisFun ℂ (ZMod N)).equiv b' (Equiv.refl _)
  have hf (i : ZMod N) : f (Pi.single i 1) = b' i := by
    simpa using (Pi.basisFun ℂ (ZMod N)).equiv_apply i b' (Equiv.refl _)
  refine ⟨⟨Units.mk0 t ht0, Units.mk0 (y / t) (div_ne_zero hy0 ht0)⟩, f,
    Borel.mem_intertwiners_iff.2
      ⟨(Pi.basisFun ℂ (ZMod N)).ext fun i => ?_, (Pi.basisFun ℂ (ZMod N)).ext fun i => ?_⟩⟩
  · simp only [LinearMap.comp_apply, Pi.basisFun_apply, StandardRep.rep_E_single, map_smul,
      LinearEquiv.coe_coe, hf]
    change _ = E (b' i)
    rw [hb', map_smul, hEb, smul_comm, Units.val_mk0, ht]
  · simp only [LinearMap.comp_apply, Pi.basisFun_apply, StandardRep.rep_D_single, map_smul,
      LinearEquiv.coe_coe, hf]
    change _ = D (b' i)
    rw [hb' i, hb, map_smul, ← Module.End.mul_apply, ← pow_succ', hpow, smul_smul, pow_succ,
      ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hy0, one_pow, one_mul, Nat.cast_succ,
      ZMod.natCast_zmod_val, Units.val_mk0, Units.val_mk0, mul_div_cancel₀ _ ht0]

end QuantumHyperbolic
