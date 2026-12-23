/-
The natural module of quantum `sl₂` as an object of `O_int`, and the rescalings of the algebra.
-/
import Canon.QuantumGroup.IntegrableRep
import Canon.Lemmas.QuantumGroup.Sl2Braiding
import Canon.Lemmas.QuantumGroup.HopfAlgebra
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Field.Rat
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.RingTheory.Bialgebra.Equiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The natural module of quantum `sl₂`

Examples for the category `O_int` of quantum `sl₂`.

## Main results

* `QuantumGroup.Sl2Braiding.isFiniteType_datum`: the datum is of finite type.
* `QuantumGroup.OIntRep.exists_naturalModule`: the two-dimensional module is an object of `O_int`.
* `QuantumGroup.Uq.rankOneScale`: the automorphism `E ↦ c E`, `F ↦ c⁻¹ F` of the bialgebra.
* `QuantumGroup.Sl2Braiding.ratTwo`: the parameter `2` over `ℚ`.
* `QuantumGroup.Sl2Braiding.exists_transcendentalUnit`: a transcendental parameter.
-/

universe u

open scoped TensorProduct

namespace QuantumGroup

/-- The datum of `sl₂` is of finite type. -/
theorem Sl2Braiding.isFiniteType_datum : Sl2Braiding.datum.IsFiniteType := fun β hβ => by
  have h : β () ≠ 0 := fun h => hβ (funext fun _ => h)
  simp [CartanDatum.rootNorm, CartanDatum.form, CartanDatum.toWeight, CartanDatum.simpleRoot,
    CartanDatum.rankOne]
  nlinarith [mul_self_pos.2 h]

/-- The parameter `2` over `ℚ`. -/
def Sl2Braiding.ratTwo : ℚˣ := Units.mk0 2 two_ne_zero

/-- The parameter `2` over `ℚ` is not a root of unity. -/
theorem Sl2Braiding.ratTwo_pow_ne_one (n : ℕ) (hn : n ≠ 0) : Sl2Braiding.ratTwo ^ n ≠ 1 :=
  fun h => by
    have h1 := congrArg (fun u : ℚˣ => (u : ℚ)) h
    simp only [ratTwo, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] at h1
    exact absurd h1 (ne_of_gt (one_lt_pow₀ (by norm_num) hn))

/-- Over the algebraic closure of `ℚ(X)` there is a transcendental unit: the image of `X`. -/
theorem Sl2Braiding.exists_transcendentalUnit :
    ∃ x : (AlgebraicClosure (RatFunc ℚ))ˣ, Transcendental ℚ (x : AlgebraicClosure (RatFunc ℚ)) := by
  let f : RatFunc ℚ →+* AlgebraicClosure (RatFunc ℚ) := algebraMap _ _
  have h : Transcendental ℚ (f RatFunc.X) := fun ha => by
    have h2 : IsAlgebraic ℚ (RatFunc.X : RatFunc ℚ) :=
      (isAlgebraic_algHom_iff f.toRatAlgHom f.injective).1 ha
    refine RatFunc.transcendental_X (K := ℚ) ?_
    convert h2
    exact Subsingleton.elim _ _
  refine ⟨Units.mk0 (f RatFunc.X) fun h0 => h ?_, h⟩
  rw [h0]
  exact isAlgebraic_zero

namespace OIntRep

open Sl2Braiding in
/-- The natural module of `U_q(sl₂)`, `q = s ^ 2`, is an object `M` of `O_int` with a basis
`v`, `w` of weights `1`, `-1`, with `F v = w`, `E w = v`, `E v = 0` and `F w = 0`. -/
theorem exists_naturalModule {k : Type u} [Field k] {s : kˣ} (hs : ∀ m : ℕ, m ≠ 0 → s ^ m ≠ 1)
    [hfin : Fact (CartanDatum.rankOne 1 Nat.one_pos).IsFiniteType]
    [hq : Fact (∀ n : ℕ, n ≠ 0 →
      (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index) ^ n ≠ 1)] :
    ∃ (M : OIntRep (CartanDatum.rankOne 1 Nat.one_pos)
        (s ^ (CartanDatum.rankOne 1 Nat.one_pos).index)) (v w : M.V),
      (∀ x : Unit → ℤ, 1 < x () → M.weightPiece x = ⊥) ∧ v ⊗ₜ[k] v ≠ 0 ∧ v ⊗ₜ[k] w ≠ 0 ∧
        (v ∈ M.weightPiece fun _ => 1) ∧ (w ∈ M.weightPiece fun _ => -1) ∧
          M.ρ (Uq.F k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) v = w ∧
          M.ρ (Uq.E k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) w = v ∧
          M.ρ (Uq.E k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) v = 0 ∧
          M.ρ (Uq.F k _ (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ()) w = 0 ∧
          ∀ z : M.V, ∃ a b : k, z = a • v + b • w := by
  let ρ : Uq k (s ^ datum.index) (RootDatum.rootLattice datum) →ₐ[k]
      Module.End k (Fin 2 → k) :=
    columnRep (Sl2Weyl.rep _ _ (datum.weight fun _ => 1) 1 (weyl_hv s hs) weyl_hwt)
  have htop : ⨆ x : Unit → ℤ, weightSpace (s ^ datum.index) (RootDatum.rootLattice datum)
      (RepModule ρ) (datum.weight x) = ⊤ := eq_top_iff.2 fun x _ => by
    obtain ⟨a, b, h⟩ := exists_eq_smul_add s hs x
    rw [h]
    exact add_mem
      (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem _ (e_zero_mem_weightSpace s hs)))
      (Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem _ (e_one_mem_weightSpace s hs)))
  let M : OIntRep datum (s ^ datum.index) :=
    OIntRep.mk (Fin 2 → k) ρ htop (inferInstanceAs (FiniteDimensional k (Fin 2 → k)))
  refine ⟨M, e s hs 0, e s hs 1, fun y hy => (Submodule.eq_bot_iff _).2 fun z hz => ?_,
    e_tmul_e_ne_zero s hs 0 0, e_tmul_e_ne_zero s hs 0 1,
    e_zero_mem_weightSpace s hs, e_one_mem_weightSpace s hs, F_smul_e_zero, E_smul_e_one,
    E_smul_e_zero, F_smul_e_one, fun z => exists_eq_smul_add s hs z⟩
  obtain ⟨a, b, h⟩ := exists_eq_smul_add s hs z
  subst h
  obtain ⟨ha, hb⟩ := (mem_weightSpace_iff _ hs y a b).1 hz
  rw [ha.resolve_right (by omega), hb.resolve_right (by omega), zero_smul, zero_smul, add_zero]
  rfl

end OIntRep

namespace Uq

variable {k : Type*} [Field k] {q : kˣ}

/-- The map `E ↦ c E`, `F ↦ c⁻¹ F`, `K ↦ K` of quantum `sl₂`. -/
noncomputable def rankOneScaleHom (c : kˣ) :
    Uq k q (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) →ₐ[k]
      Uq k q (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) :=
  Uq.lift (fun i => (c : k) • E k q _ i) (fun i => (↑c⁻¹ : k) • F k q _ i)
    (fun μ => K k q _ μ) (K_zero ..) (fun μ ν => (K_mul_K ..))
    (fun μ i => by rw [mul_smul_comm, K_mul_E, smul_mul_assoc, smul_comm])
    (fun μ i => by rw [mul_smul_comm, K_mul_F, smul_mul_assoc, smul_comm])
    (fun i => by
      rw [smul_mul_smul_comm, smul_mul_smul_comm, Units.mul_inv, Units.inv_mul, one_smul, one_smul,
        E_mul_F_sub])
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)

/-- The rescalings by mutually inverse factors are inverse to each other. -/
theorem rankOneScaleHom_comp (c : kˣ) :
    (rankOneScaleHom (q := q) c⁻¹).comp (rankOneScaleHom c) = AlgHom.id k _ :=
  hom_ext (fun i => by simp [rankOneScaleHom, lift_E, smul_smul])
    (fun i => by simp [rankOneScaleHom, lift_F, smul_smul])
    (fun μ => by simp [rankOneScaleHom, lift_K])

/-- The automorphism `E ↦ c E`, `F ↦ c⁻¹ F`, `K ↦ K` of the bialgebra `U_q(sl₂)`. -/
noncomputable def rankOneScale (c : kˣ) :
    Uq k q (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) ≃ₐc[k]
      Uq k q (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) :=
  BialgEquiv.ofAlgEquiv
    (AlgEquiv.ofAlgHom (rankOneScaleHom c) (rankOneScaleHom c⁻¹)
      (by simpa using rankOneScaleHom_comp (q := q) c⁻¹) (rankOneScaleHom_comp c))
    (hom_ext
      (fun i => by simp [rankOneScaleHom, counit_apply])
      (fun i => by simp [rankOneScaleHom, counit_apply])
      (fun μ => by simp [rankOneScaleHom, counit_apply]))
    (hom_ext
      (fun i => by
        simp [rankOneScaleHom, comul_apply, TensorProduct.smul_tmul', TensorProduct.tmul_smul])
      (fun i => by
        simp [rankOneScaleHom, comul_apply, TensorProduct.smul_tmul', TensorProduct.tmul_smul])
      (fun μ => by simp [rankOneScaleHom, comul_apply]))

/-- The rescaling multiplies `E` by `c`. -/
@[simp]
theorem rankOneScale_E (c : kˣ) (i : Unit) :
    rankOneScale c (E k q (RootDatum.rootLattice (CartanDatum.rankOne 1 Nat.one_pos)) i) =
      (c : k) • E k q _ i :=
  lift_E ..

end Uq

end QuantumGroup
