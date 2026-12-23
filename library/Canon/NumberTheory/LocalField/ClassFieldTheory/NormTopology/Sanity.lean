import Canon.NumberTheory.LocalField.ClassFieldTheory.NormTopology
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.MetricSpace.Ultra.Basic

open scoped Pointwise Topology

universe u

namespace Field

/-- Every open set `S ∋ y` of the norm topology contains `y · x^m` for all `x`, for some
`m ≥ 1` (a norm group `Nm(L^×)` contains the `[L : K]`-th powers). -/
theorem exists_pow_mem_of_isOpen_normTopology {K : Type u} [Field K] {S : Set Kˣ}
    (hS : IsOpen[normTopology K] S) {y : Kˣ} (hy : y ∈ S) :
    ∃ m : ℕ, 0 < m ∧ ∀ x : Kˣ, y * x ^ m ∈ S := by
  have hS' : TopologicalSpace.GenerateOpen
      {s | ∃ (N : Subgroup Kˣ) (a : Kˣ), N.IsNormGroup ∧ s = a • (N : Set Kˣ)} S := hS
  clear hS
  induction hS' generalizing y with
  | basic s hs =>
    obtain ⟨N, a, ⟨L, _, _, hfin, _, rfl⟩, rfl⟩ := hs
    have := hfin
    obtain ⟨z, hz, rfl⟩ := hy
    refine ⟨Module.finrank K L, Module.finrank_pos, fun x => ⟨z * x ^ Module.finrank K L,
      mul_mem hz ⟨Units.map (algebraMap K L).toMonoidHom x,
        Units.ext (by simp only [RingHom.toMonoidHom_eq_coe, Units.coe_map, MonoidHom.coe_coe,
          Algebra.norm_algebraMap, Units.val_pow_eq_pow_val])⟩,
      by simp only [smul_eq_mul, mul_assoc]⟩⟩
  | univ => exact ⟨1, one_pos, fun _ => trivial⟩
  | inter s t _ _ ihs iht =>
    obtain ⟨m₁, hm₁, h₁⟩ := ihs (y := y) hy.1
    obtain ⟨m₂, hm₂, h₂⟩ := iht (y := y) hy.2
    refine ⟨m₁ * m₂, Nat.mul_pos hm₁ hm₂, fun x => ⟨?_, ?_⟩⟩
    · rw [pow_mul']; exact h₁ _
    · rw [pow_mul]; exact h₂ _
  | sUnion F _ ih =>
    obtain ⟨s, hsF, hys⟩ := hy
    obtain ⟨m, hm, h⟩ := ih s hsF (y := y) hys
    exact ⟨m, hm, fun x => ⟨s, hsF, h x⟩⟩

/-- Test (milne-cft 1.10): for `K = ℚ_p`, the unit group `U_K = {|x| = 1}` is open in the usual
topology of `K^×` but not open in the norm topology. -/
theorem padic_units_isOpen_and_not_isOpen_normTopology (p : ℕ) [Fact p.Prime] :
    IsOpen {x : ℚ_[p]ˣ | ‖(x : ℚ_[p])‖ = 1} ∧
      ¬ IsOpen[normTopology ℚ_[p]] {x : ℚ_[p]ˣ | ‖(x : ℚ_[p])‖ = 1} := by
  refine ⟨?_, fun h => ?_⟩
  · have e : {x : ℚ_[p]ˣ | ‖(x : ℚ_[p])‖ = 1} = Units.val ⁻¹' Metric.sphere 0 1 := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, mem_sphere_iff_norm, sub_zero]
    rw [e]
    exact (IsUltrametricDist.isOpen_sphere 0 one_ne_zero).preimage Units.continuous_val
  · obtain ⟨m, hm, hS⟩ := exists_pow_mem_of_isOpen_normTopology h (y := 1)
      (by simp only [Set.mem_ofPred_eq, Units.val_one, norm_one])
    have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    have h1 : ‖(((1 : ℚ_[p]ˣ) * Units.mk0 (p : ℚ_[p]) hp ^ m : ℚ_[p]ˣ) : ℚ_[p])‖ = 1 :=
      hS (Units.mk0 _ hp)
    rw [Units.val_mul, Units.val_one, one_mul, Units.val_pow_eq_pow_val, Units.val_mk0, norm_pow,
      Padic.norm_p] at h1
    have hlt : ((p : ℝ)⁻¹) ^ m < 1 := pow_lt_one₀ (by positivity)
      (inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)) hm.ne'
    linarith

/-- Characterisation: the norm topology is translation invariant, `x ↦ a x` is continuous. -/
theorem continuous_mul_left_normTopology {K : Type u} [Field K] (a : Kˣ) :
    Continuous[normTopology K, normTopology K] (a * ·) := by
  rw [normTopology, continuous_generateFrom_iff]
  rintro _ ⟨N, c, hN, rfl⟩
  refine TopologicalSpace.isOpen_generateFrom_of_mem ⟨N, a⁻¹ * c, hN, ?_⟩
  ext x
  simp only [Set.mem_preimage, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe,
    mul_inv_rev, inv_inv, mul_assoc]

/-- Degenerate case: over an algebraically closed field every norm group is `K^×`, so the norm
topology is indiscrete. -/
theorem normTopology_eq_top_of_isAlgClosed (K : Type u) [Field K] [IsAlgClosed K] :
    normTopology K = ⊤ := by
  unfold normTopology
  refine top_unique (TopologicalSpace.le_generateFrom_iff_subset_isOpen.2 ?_)
  rintro _ ⟨N, a, ⟨L, _, _, hfin, _, rfl⟩, rfl⟩
  have := hfin
  have htop : ∀ x : Kˣ, x ∈ Algebra.normGroup K L := fun x => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : K)
      (Module.finrank_pos (R := K) (M := L))
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact x.ne_zero (by rw [← hz, zero_pow Module.finrank_pos.ne'])
    exact ⟨Units.map (algebraMap K L).toMonoidHom (Units.mk0 z hz0),
      Units.ext (by simp only [RingHom.toMonoidHom_eq_coe, Units.coe_map, Units.val_mk0,
        MonoidHom.coe_coe, Algebra.norm_algebraMap, hz])⟩
  refine (TopologicalSpace.isOpen_top_iff _).2 (Or.inr ?_)
  ext x
  simp only [Set.mem_univ, iff_true, Set.mem_smul_set_iff_inv_smul_mem]
  exact htop _

end Field

namespace groupCohomology

/-- Computation: for `G = ℤ/2` and `χ = id`, `δχ ≠ 0` in `H²(ℤ/2, ℤ) ≅ ℤ/2`. -/
theorem zmodCharacterBoundary_id_two_ne_zero :
    zmodCharacterBoundary 2 (MonoidHom.id (Multiplicative (ZMod 2))) ≠ 0 := by
  intro h
  rw [zmodCharacterBoundary, H2π_eq_zero_iff] at h
  obtain ⟨x, hx⟩ := h
  let y : Multiplicative (ZMod 2) → ℤ := fun g => x g
  have e : ∀ g h' : Multiplicative (ZMod 2),
      y h' - y (g * h') + y g = ((((g.toAdd.val + h'.toAdd.val) / 2 : ℕ)) : ℤ) := fun g h' =>
    congrFun hx (g, h')
  have h1 := e 1 1
  have h2 := e (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
  have hg : (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 := rfl
  have v0 : ((((1 : Multiplicative (ZMod 2)).toAdd.val +
      (1 : Multiplicative (ZMod 2)).toAdd.val) / 2 : ℕ) : ℤ) = 0 := rfl
  have v1 : ((((Multiplicative.ofAdd (1 : ZMod 2)).toAdd.val +
      (Multiplicative.ofAdd (1 : ZMod 2)).toAdd.val) / 2 : ℕ) : ℤ) = 1 := rfl
  rw [mul_one, v0] at h1
  rw [hg, v1] at h2
  clear_value y
  omega

end groupCohomology

namespace Field

/-- Non-instance: for `ℂ/ℝ`, `χ(conj) = 1 ∈ ℤ/2` and `b = −1` (not a norm from
`ℂ^×`), `(χ, −1)₀ ≠ 0`: the cyclic algebra `(ℂ/ℝ, conj, −1)` is Hamilton's quaternions. -/
theorem generalizedHilbertSymbol_complex_neg_one_ne_zero
    (χ : (ℂ ≃ₐ[ℝ] ℂ) →* Multiplicative (ZMod 2))
    (hχ : χ Complex.conjAe = Multiplicative.ofAdd 1) :
    generalizedHilbertSymbol ℝ ℂ 2 χ (-1) ≠ 0 := by
  intro h
  rw [generalizedHilbertSymbol] at h
  obtain ⟨x, hx⟩ := (groupCohomology.H2π_eq_zero_iff _).1 h
  let y : (ℂ ≃ₐ[ℝ] ℂ) → ℂˣ := fun g => Additive.toMul (x g)
  have e : ∀ g h' : ℂ ≃ₐ[ℝ] ℂ, g • y h' / y (g * h') * y g =
      Units.map (algebraMap ℝ ℂ : ℝ →* ℂ) (-1) ^
        (((((χ g).toAdd.val + (χ h').toAdd.val) / 2 : ℕ)) : ℤ) := fun g h' =>
    congrArg Additive.toMul (congrFun hx (g, h'))
  have hcc : Complex.conjAe * Complex.conjAe = (1 : ℂ ≃ₐ[ℝ] ℂ) :=
    AlgEquiv.ext fun z => by
      simp only [AlgEquiv.mul_apply, Complex.conjAe_coe, RingHomCompTriple.comp_apply,
        RingHom.id_apply, AlgEquiv.one_apply]
  have hv : (1 : ZMod 2).val = 1 := rfl
  have hy1 : y 1 = 1 := by
    simpa only [one_smul, mul_one, div_self', one_mul, Units.map_neg, map_one, toAdd_one,
      ZMod.val_zero, add_zero, Nat.zero_div, CharP.cast_eq_zero, zpow_ofNat, pow_zero] using e 1 1
  have h2 := e Complex.conjAe Complex.conjAe
  rw [hcc, hy1, hχ, toAdd_ofAdd, hv, div_one] at h2
  have h3 : ((Complex.normSq (y Complex.conjAe : ℂ) : ℝ) : ℂ) = -1 := by
    rw [← Complex.mul_conj, mul_comm]
    have h4 := congrArg (fun u : ℂˣ => (u : ℂ)) h2
    simpa only [AlgEquiv.smul_units_def, Units.val_mul, Units.coe_map, MonoidHom.coe_coe,
      Complex.conjAe_coe, Units.map_neg, map_one, Nat.reduceAdd, Order.lt_two_iff, zero_le,
      Nat.div_self, Nat.cast_one, zpow_ofNat, pow_one, Units.val_neg, Units.val_one] using h4
  have h5 := congrArg Complex.re h3
  rw [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at h5
  linarith [Complex.normSq_nonneg (y Complex.conjAe : ℂ)]

/-- Characterisation: `(χ, aⁿ)₀ = 0` for every `a ∈ K^×` (the coboundary of `σ ↦ a^{s(χσ)}`). -/
theorem generalizedHilbertSymbol_pow_eq_zero (K L : Type) [Field K] [Field L] [Algebra K L]
    (n : ℕ) [NeZero n] (χ : (L ≃ₐ[K] L) →* Multiplicative (ZMod n)) (a : Kˣ) :
    generalizedHilbertSymbol K L n χ (a ^ n) = 0 := by
  rw [generalizedHilbertSymbol]
  apply (groupCohomology.H2π_eq_zero_iff _).2
  have hfix : ∀ g : L ≃ₐ[K] L, g • Units.map (algebraMap K L : K →* L) a =
      Units.map (algebraMap K L : K →* L) a := fun g =>
    Units.ext (by simp only [AlgEquiv.smul_units_def, Units.coe_map, MonoidHom.coe_coe,
      AlgEquiv.commutes])
  refine ⟨fun g => Additive.ofMul (Units.map (algebraMap K L : K →* L) a ^ ((χ g).toAdd.val : ℤ)),
    funext fun p => Additive.toMul.injective ?_⟩
  have key : ((((χ p.1).toAdd + (χ p.2).toAdd).val : ℤ)) + n *
      (((((χ p.1).toAdd.val + (χ p.2).toAdd.val) / n : ℕ)) : ℤ) =
      (χ p.1).toAdd.val + (χ p.2).toAdd.val := by
    rw [ZMod.val_add]
    exact_mod_cast Nat.mod_add_div _ _
  change p.1 • Units.map (algebraMap K L : K →* L) a ^ ((χ p.2).toAdd.val : ℤ) /
      Units.map (algebraMap K L : K →* L) a ^ ((χ (p.1 * p.2)).toAdd.val : ℤ) *
      Units.map (algebraMap K L : K →* L) a ^ ((χ p.1).toAdd.val : ℤ) =
    Units.map (algebraMap K L : K →* L) (a ^ n) ^
      (((((χ p.1).toAdd.val + (χ p.2).toAdd.val) / n : ℕ)) : ℤ)
  rw [smul_zpow', hfix, map_pow, ← zpow_natCast, ← zpow_mul, map_mul, toAdd_mul, div_eq_mul_inv,
    ← zpow_neg, ← zpow_add, ← zpow_add]
  congr 1
  linear_combination -key

end Field
