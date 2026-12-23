/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.PrequantumIntegrality.Root

/-!
# Roots of a line bundle from the powers of functionals

Let every point of the circle bundle of a line bundle `L` over the moduli space of flat connections
give the values of the `a`-th powers of the elements of a vector space under a functional, such that
the rotation by `μ` multiplies these values by `μ^(-c)`. If `a` and `c` are coprime, the functionals
form an `a`-th root of the circle bundle.

## Main results

* `Supplements.ModuliLineBundle.nonempty_root`
-/

open QuantumRep.SUn FlatConnection Function Topology

noncomputable section

namespace Supplements.ModuliLineBundle

variable {g n : ℕ} {d : ZMod n} (L : ModuliLineBundle g n d) {V : Type} [AddCommGroup V]
  [Module ℂ V] {a c : ℕ}

/-- Linear functionals whose `a`-th powers are equal differ by an `a`-th root of unity. -/
theorem exists_eq_smul_of_pow_eq {f f' : V → ℂ} (hf : IsLinearMap ℂ f) (hf' : IsLinearMap ℂ f')
    (ha : a ≠ 0) (h : ∀ s, f s ^ a = f' s ^ a) {e : V} (he : f e ≠ 0) :
    ∃ ζ : Circle, ζ ^ a = 1 ∧ ζ • f = f' := by
  have h1 : (f' e / f e) ^ a = 1 := by
    rw [div_pow, ← h, div_self (pow_ne_zero _ he)]
  refine ⟨⟨f' e / f e, mem_sphere_zero_iff_norm.2 (Complex.norm_eq_one_of_pow_eq_one h1 ha)⟩,
    Circle.ext (by exact_mod_cast h1), funext fun s => ?_⟩
  have h2 : f (s + (-(f s / f e)) • e) = 0 := by
    rw [hf.map_add, hf.map_smul, smul_eq_mul, neg_mul, div_mul_cancel₀ _ he, add_neg_cancel]
  have h3 : f' (s + (-(f s / f e)) • e) = 0 := by
    rw [← pow_eq_zero_iff ha, ← h, h2, zero_pow ha]
  rw [hf'.map_add, hf'.map_smul, smul_eq_mul] at h3
  change f' e / f e * f s = f' s
  linear_combination -h3

/-- **A root of a line bundle from the powers of functionals.** -/
theorem nonempty_root (ha : a ≠ 0) (hac : a.Coprime c) {W : V → L.Total → ℂ}
    (hW : ∀ s, Continuous (W s)) (hr : ∀ s (μ : Circle) q, W s (μ • q) * (μ : ℂ) ^ c = W s q)
    (hl : ∀ q, ∃ f : V →ₗ[ℂ] ℂ, f ≠ 0 ∧ ∀ s, f s ^ a = W s q) : Nonempty (L.Root a) := by
  let Y : Set (L.Total × (V → ℂ)) := {y | IsLinearMap ℂ y.2 ∧ ∀ s, y.2 s ^ a = W s y.1}
  have hYc : IsClosed Y := by
    have h1 : Y = {y | ∀ s t, y.2 (s + t) = y.2 s + y.2 t} ∩
        ({y | ∀ (z : ℂ) s, y.2 (z • s) = z • y.2 s} ∩ {y | ∀ s, y.2 s ^ a = W s y.1}) :=
      Set.ext fun y => ⟨fun h => ⟨h.1.map_add, h.1.map_smul, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
    rw [h1]
    simp only [Set.ofPred_forall]
    refine (isClosed_iInter fun s => isClosed_iInter fun t => isClosed_eq ?_ ?_).inter
      ((isClosed_iInter fun z => isClosed_iInter fun s => isClosed_eq ?_ ?_).inter
        (isClosed_iInter fun s => isClosed_eq ?_ ((hW s).comp continuous_fst))) <;> fun_prop
  have hY : IsCompact Y := by
    choose C hC using fun s => isCompact_univ.exists_bound_of_continuousOn (hW s).continuousOn
    refine (isCompact_univ.prod (isCompact_univ_pi fun s =>
      isCompact_closedBall (0 : ℂ) (max 1 (C s)))).of_isClosed_subset hYc fun y hy =>
        ⟨trivial, fun s _ => mem_closedBall_zero_iff.2 (le_max_iff.2 ?_)⟩
    refine or_iff_not_imp_left.2 fun h => (le_self_pow₀ (not_le.1 h).le ha).trans ?_
    rw [← norm_pow, hy.2]
    exact hC s _ trivial
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hY
  have h0 (y : Y) : ∃ e, y.1.2 e ≠ 0 := by
    obtain ⟨f, hf, hfW⟩ := hl y.1.1
    obtain ⟨e, he⟩ := DFunLike.ne_iff.1 hf
    exact ⟨e, fun h => pow_ne_zero a he
      ((hfW e).trans ((y.2.2 e).symm.trans (by rw [h, zero_pow ha])))⟩
  have hmem (μ : Circle) (y : Y) : (μ ^ a • y.1.1, (μ ^ c)⁻¹ • y.1.2) ∈ Y := by
    refine ⟨⟨fun s t => ?_, fun z s => ?_⟩, fun s => ?_⟩
    · exact (congrArg ((μ ^ c)⁻¹ • ·) (y.2.1.map_add s t)).trans (smul_add _ _ _)
    · exact (congrArg ((μ ^ c)⁻¹ • ·) (y.2.1.map_smul z s)).trans (smul_comm _ _ _)
    · have h1 : ((μ ^ a : Circle) : ℂ) ^ c = ((μ ^ c : Circle) : ℂ) ^ a := by
        rw [Circle.coe_pow, Circle.coe_pow, ← pow_mul, ← pow_mul, mul_comm]
      have h2 := Circle.coe_ne_zero (μ ^ c)
      refine mul_right_cancel₀ (pow_ne_zero a h2) (Eq.trans ?_ ((h1 ▸ hr s (μ ^ a) y.1.1).symm))
      change (((μ ^ c)⁻¹ : Circle) * y.1.2 s) ^ a * _ = _
      rw [← mul_pow, Circle.coe_inv, mul_right_comm, inv_mul_cancel₀ h2, one_mul, y.2.2]
  let act : MulAction Circle Y :=
    { smul := fun μ y => ⟨_, hmem μ y⟩
      one_smul := fun y => Subtype.ext (Prod.ext (by
        change (1 : Circle) ^ a • y.1.1 = _
        rw [one_pow, one_smul]) (by
        change ((1 : Circle) ^ c)⁻¹ • y.1.2 = _
        rw [one_pow, inv_one, one_smul]))
      mul_smul := fun μ ν y => Subtype.ext (Prod.ext (by
        change (μ * ν) ^ a • y.1.1 = μ ^ a • ν ^ a • y.1.1
        rw [mul_pow, mul_smul]) (by
        change ((μ * ν) ^ c)⁻¹ • y.1.2 = (μ ^ c)⁻¹ • (ν ^ c)⁻¹ • y.1.2
        rw [mul_pow, mul_inv, mul_smul])) }
  refine ⟨{
    Total := Y
    action := act
    continuousSMul := ⟨Continuous.subtype_mk (f := fun p : Circle × Y =>
      (p.1 ^ a • p.2.1.1, (p.1 ^ c)⁻¹ • p.2.1.2)) (by fun_prop) _⟩
    free := fun μ y h => ?_
    map := fun y => y.1.1
    continuous_map := by fun_prop
    surjective_map := fun q => ?_
    map_smul := fun μ y => (congrArg (· • y.1.1) (zpow_natCast μ a)).symm
    exists_smul_eq := fun y y' h => ?_ }⟩
  · obtain ⟨e, he⟩ := h0 y
    have h1 : μ ^ a = 1 := L.free _ _ (congrArg (fun y : Y => y.1.1) h)
    have h2 : (((μ ^ c)⁻¹ : Circle) : ℂ) * y.1.2 e = y.1.2 e := congrArg (fun y : Y => y.1.2 e) h
    have h3 : μ ^ c = 1 :=
      inv_eq_one.1 (Circle.ext (mul_right_cancel₀ he (h2.trans (one_mul _).symm)))
    rw [← pow_one μ, ← hac, pow_gcd_eq_one.2 ⟨h1, h3⟩]
  · obtain ⟨f, -, hf⟩ := hl q
    exact ⟨⟨(q, f), f.isLinear, hf⟩, rfl⟩
  · obtain ⟨e, he⟩ := h0 y
    obtain ⟨ζ, hζ, hζ'⟩ := exists_eq_smul_of_pow_eq y.2.1 y'.2.1 ha
      (fun s => by rw [y.2.2, y'.2.2, h]) he
    have h1 : (a * a.gcdA c + c * a.gcdB c : ℤ) = 1 := by
      rw [← Nat.gcd_eq_gcd_ab, hac]
      rfl
    have h2 : ((ζ ^ (-a.gcdB c)) ^ a) = 1 := by
      rw [← zpow_natCast, zpow_comm, zpow_natCast, hζ, one_zpow]
    have h3 : ((ζ ^ (-a.gcdB c)) ^ c)⁻¹ = ζ := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_neg, neg_mul, neg_neg, mul_comm, eq_sub_of_add_eq' h1,
        zpow_sub, zpow_one, zpow_mul, zpow_natCast, hζ, one_zpow, inv_one,
        mul_one]
    exact ⟨ζ ^ (-a.gcdB c), Subtype.ext (Prod.ext ((congrArg (· • y.1.1) h2).trans
      ((one_smul _ _).trans h)) ((congrArg (· • y.1.2) h3).trans hζ'))⟩

end Supplements.ModuliLineBundle
