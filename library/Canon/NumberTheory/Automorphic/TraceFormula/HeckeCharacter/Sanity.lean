import Canon.NumberTheory.Automorphic.TraceFormula.HeckeCharacter
import Canon.NumberTheory.ClassFieldTheory.IdeleClass
import Canon.NumberTheory.NumberField.IdeleGroup.Sanity

noncomputable section

open IsDedekindDomain HeightOneSpectrum Module

namespace NumberField

variable (K : Type*) [Field K] [NumberField K]

namespace IdeleGroup

/-- The continuous content of `(2, …, 2; 1, 1, …)` is `2^[K:ℚ]` (normalised absolute values). -/
theorem continuousContent_twoAtInfinity :
    (continuousContent K (twoAtInfinity K) : ℝ) = 2 ^ finrank ℚ K :=
  content_twoAtInfinity K

/-- The product formula: `K^× ⊆ A^1`, the continuous content is `1` on principal idèles. -/
theorem continuousContent_principal (x : Kˣ) : continuousContent K (principal K x) = 1 :=
  content_principal K x

/-- `|x|^s` at `x = (2, …, 2; 1, 1, …)` is `(2^[K:ℚ])^s = exp(s [K:ℚ] log 2)`. -/
theorem contentPow_twoAtInfinity (s : ℂ) :
    (contentPow K s (twoAtInfinity K) : ℂ) =
      Complex.exp (s * ((finrank ℚ K * Real.log 2 : ℝ) : ℂ)) := by
  change Complex.exp (s * (Real.log (continuousContent K (twoAtInfinity K)) : ℂ)) = _
  rw [continuousContent_twoAtInfinity, Real.log_pow]

/-- `|·|^s` is trivial on `K^×` (product formula). -/
theorem contentPow_principal (s : ℂ) (x : Kˣ) : contentPow K s (principal K x) = 1 :=
  Units.ext <| by
    change Complex.exp (s * (Real.log (continuousContent K (principal K x)) : ℂ)) = 1
    rw [continuousContent_principal]
    change Complex.exp (s * ((Real.log 1 : ℝ) : ℂ)) = 1
    rw [Real.log_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero]

/-- `|·|^0` is the trivial character. -/
theorem contentPow_zero : contentPow K 0 = 1 :=
  ContinuousMonoidHom.ext fun a => Units.ext <| by
    change Complex.exp (0 * (Real.log (continuousContent K a) : ℂ)) = 1
    rw [zero_mul, Complex.exp_zero]

/-- `|·|^{it}` is `|·|^s` at `s = i t`, seen in `ℂ`. -/
theorem coe_contentCharacter (t : ℝ) (a : IdeleGroup K) :
    ((contentCharacter K t a : Circle) : ℂ) = (contentPow K (t * Complex.I) a : ℂ) := by
  change Complex.exp (((t * Real.log (continuousContent K a) : ℝ) : ℂ) * Complex.I) =
    Complex.exp (t * Complex.I * (Real.log (continuousContent K a) : ℂ))
  congr 1
  push_cast
  ring

/-- `|·|^{i·0}` is the trivial unitary character. -/
theorem contentCharacter_zero : contentCharacter K 0 = 1 :=
  ContinuousMonoidHom.ext fun a => by
    change Circle.exp (0 * Real.log (continuousContent K a)) = 1
    rw [zero_mul, Circle.exp_zero]

variable {K}

/-- `π_{it}` at `(2, …, 2; 1, 1, …)` is `π(x) · exp(i t [K:ℚ] log 2)`. -/
theorem twist_apply_twoAtInfinity (t : ℝ) (π : PontryaginDual (IdeleGroup K)) :
    (twist t π (twoAtInfinity K) : ℂ) = (π (twoAtInfinity K) : ℂ) *
      Complex.exp (((t * (finrank ℚ K * Real.log 2) : ℝ) : ℂ) * Complex.I) := by
  change ((π (twoAtInfinity K) *
    Circle.exp (t * Real.log (continuousContent K (twoAtInfinity K))) : Circle) : ℂ) = _
  rw [continuousContent_twoAtInfinity, Real.log_pow, Circle.coe_mul, Circle.coe_exp]

/-- Twisting does not change `π` on `K^×`: the twist of a Hecke character is a Hecke character. -/
theorem twist_apply_principal (t : ℝ) (π : PontryaginDual (IdeleGroup K)) (x : Kˣ) :
    twist t π (principal K x) = π (principal K x) := by
  change π (principal K x) * Circle.exp (t * Real.log (continuousContent K (principal K x))) = _
  rw [continuousContent_principal]
  change π (principal K x) * Circle.exp (t * Real.log 1) = _
  rw [Real.log_one, mul_zero, Circle.exp_zero, mul_one]

/-- The twist by `s = 0` is the identity. -/
theorem twist_zero (π : PontryaginDual (IdeleGroup K)) : twist 0 π = π :=
  ContinuousMonoidHom.ext fun a => by
    change π a * Circle.exp (0 * Real.log (continuousContent K a)) = π a
    rw [zero_mul, Circle.exp_zero, mul_one]

/-- The twists form an action of `iℝ`: `π_{i(s + t)} = (π_{it})_{is}`. -/
theorem twist_add (s t : ℝ) (π : PontryaginDual (IdeleGroup K)) :
    twist (s + t) π = twist s (twist t π) :=
  ContinuousMonoidHom.ext fun a => by
    change π a * Circle.exp ((s + t) * Real.log (continuousContent K a)) =
      π a * Circle.exp (t * Real.log (continuousContent K a)) *
        Circle.exp (s * Real.log (continuousContent K a))
    rw [add_mul, Circle.exp_add, mul_comm (Circle.exp (s * Real.log (continuousContent K a))),
      mul_assoc]

/-- `χ_s` at `(2, …, 2; 1, 1, …)` is `χ(x) · exp(s [K:ℚ] log 2)`. -/
theorem twistQuasiCharacter_apply_twoAtInfinity (s : ℂ) (χ : IdeleGroup K →ₜ* ℂˣ) :
    (twistQuasiCharacter s χ (twoAtInfinity K) : ℂ) =
      (χ (twoAtInfinity K) : ℂ) * Complex.exp (s * ((finrank ℚ K * Real.log 2 : ℝ) : ℂ)) := by
  change ((χ (twoAtInfinity K) * contentPow K s (twoAtInfinity K) : ℂˣ) : ℂ) = _
  rw [Units.val_mul, contentPow_twoAtInfinity]

/-- The twist by `s = 0` is the identity. -/
theorem twistQuasiCharacter_zero (χ : IdeleGroup K →ₜ* ℂˣ) : twistQuasiCharacter 0 χ = χ := by
  rw [twistQuasiCharacter, contentPow_zero]
  exact mul_one χ

/-- The twists form an action of `ℂ`: `χ_{s + t} = (χ_t)_s`. -/
theorem twistQuasiCharacter_add (s t : ℂ) (χ : IdeleGroup K →ₜ* ℂˣ) :
    twistQuasiCharacter (s + t) χ = twistQuasiCharacter s (twistQuasiCharacter t χ) :=
  ContinuousMonoidHom.ext fun a => Units.ext <| by
    change (χ a : ℂ) * Complex.exp ((s + t) * (Real.log (continuousContent K a) : ℂ)) =
      (χ a : ℂ) * Complex.exp (t * (Real.log (continuousContent K a) : ℂ)) *
        Complex.exp (s * (Real.log (continuousContent K a) : ℂ))
    rw [add_mul, Complex.exp_add]
    ring

end IdeleGroup

namespace FiniteIdeleGroup

/-- Level `𝔫 = 𝒪_K` (`N = 1`): `K_1 = ∏_v U_v`, the maximal compact subgroup of `A^*_fin`. -/
theorem mem_principalCongruenceSubgroup_top (k : FiniteIdeleGroup K) :
    k ∈ principalCongruenceSubgroup K ⊤ ↔
      ∀ v, k.1 v ∈ (Submonoid.ofClass (v.adicCompletionIntegers K)).units := by
  constructor
  · intro h v
    exact (h v).1
  · intro h v
    refine ⟨h v, ⟨_, Submonoid.val_mem_of_mem_units _ (h v)⟩ - 1, ?_, rfl⟩
    rw [Ideal.map_top]
    exact Submodule.mem_top

/-- Level `𝔫 = 0`: `K_0 = {1}`. -/
theorem principalCongruenceSubgroup_bot : principalCongruenceSubgroup K ⊥ = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun k hk => ?_
  refine RestrictedProduct.ext _ _ fun v => Units.ext ?_
  obtain ⟨-, y, hy, hye⟩ := hk v
  rw [Ideal.map_bot, Ideal.mem_bot] at hy
  subst hy
  have h : ((k.1 v : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1 :=
    sub_eq_zero.1 hye.symm
  exact h

variable {K}

/-- `K_𝔫 ⊆ K_𝔪` when `𝔫 ⊆ 𝔪` (`M ∣ N ⇒ K_N ⊆ K_M`). -/
theorem principalCongruenceSubgroup_mono {𝔫 𝔪 : Ideal (𝓞 K)} (h : 𝔫 ≤ 𝔪) :
    principalCongruenceSubgroup K 𝔫 ≤ principalCongruenceSubgroup K 𝔪 := by
  intro k hk v
  obtain ⟨hu, y, hy, hye⟩ := hk v
  exact ⟨hu, y, Ideal.map_mono h hy, hye⟩

/-- The `v`-adic valuation of the image of `a ∈ 𝒪_K` in `O_v` is `v.intValuation a`. -/
theorem valued_algebraMap_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 K)) (a : 𝓞 K) :
    Valued.v ((algebraMap (𝓞 K) (v.adicCompletionIntegers K) a : v.adicCompletion K)) =
      v.intValuation a := by
  change Valued.v ((algebraMap (𝓞 K) K a : K) : v.adicCompletion K) = _
  rw [valuedAdicCompletion_eq_valuation', valuation_of_algebraMap]

/-- `m_0 O_v = {y ∈ O_v : v(y) ≤ exp(-m(v))}`: the extended ideal of the finite part of a
modulus is the `m(v)`-th power of the maximal ideal of `O_v`. -/
theorem mem_map_finiteIdeal_iff_valued_le (m : Modulus K) (v : HeightOneSpectrum (𝓞 K))
    (y : v.adicCompletionIntegers K) :
    y ∈ m.finiteIdeal.map (algebraMap (𝓞 K) (v.adicCompletionIntegers K)) ↔
      Valued.v (y : v.adicCompletion K) ≤ WithZero.exp (-(m.finite v : ℤ)) := by
  classical
  have hm : m.finiteIdeal = v.asIdeal ^ m.finite v *
      (m.finite.erase v).prod fun w k => w.asIdeal ^ k :=
    (Finsupp.mul_prod_erase' m.finite v (fun w k => w.asIdeal ^ k) fun w => pow_zero _).symm
  have hJ : ¬ ((m.finite.erase v).prod fun w k => w.asIdeal ^ k) ≤ v.asIdeal := by
    intro h
    obtain ⟨w, hw, hle⟩ := (v.isPrime.prod_le).1 h
    rw [Finsupp.support_erase, Finset.mem_erase] at hw
    exact hw.1 (HeightOneSpectrum.ext
      (w.isMaximal.eq_of_le v.isPrime.ne_top (Ideal.IsPrime.le_of_pow_le hle)))
  constructor
  · intro hy
    unfold Ideal.map at hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      rw [valued_algebraMap_adicCompletionIntegers, intValuation_le_pow_iff_mem]
      rw [hm] at ha
      exact Ideal.mul_le_left (SetLike.mem_coe.1 ha)
    | zero =>
      change Valued.v (0 : v.adicCompletion K) ≤ _
      rw [map_zero]
      exact zero_le
    | add x y _ _ hx hy =>
      change Valued.v ((x : v.adicCompletion K) + y) ≤ _
      exact Valuation.map_add_le _ hx hy
    | smul c x _ hx =>
      change Valued.v ((c : v.adicCompletion K) * x) ≤ _
      rw [map_mul]
      exact (mul_le_of_le_one_left' c.2).trans hx
  · intro hy
    obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
    obtain ⟨b, hbJ, hbv⟩ := SetLike.not_le_iff_exists.1 hJ
    have hπn : π ^ m.finite v ∈ v.asIdeal ^ m.finite v := by
      rw [← intValuation_le_pow_iff_mem, map_pow, hπ, ← WithZero.exp_nsmul, smul_neg,
        nsmul_one]
    have ha : π ^ m.finite v * b ∈ m.finiteIdeal := by
      rw [hm]; exact Ideal.mul_mem_mul hπn hbJ
    set α := algebraMap (𝓞 K) (v.adicCompletionIntegers K) (π ^ m.finite v * b)
    have hα : Valued.v (α : v.adicCompletion K) = WithZero.exp (-(m.finite v : ℤ)) := by
      rw [valued_algebraMap_adicCompletionIntegers, map_mul, map_pow, hπ,
        intValuation_eq_one_iff.2 hbv, mul_one, ← WithZero.exp_nsmul, smul_neg, nsmul_one]
    have hα0 : (α : v.adicCompletion K) ≠ 0 := by
      intro h; rw [h, map_zero] at hα; exact WithZero.exp_ne_zero hα.symm
    have hz : (y : v.adicCompletion K) / α ∈ v.adicCompletionIntegers K := by
      rw [mem_adicCompletionIntegers, map_div₀, hα]
      exact div_le_one_of_le₀ hy zero_le
    have hy' : y = α * ⟨_, hz⟩ := Subtype.ext (by
      change (y : v.adicCompletion K) = α * ((y : v.adicCompletion K) / α)
      rw [mul_div_cancel₀ _ hα0])
    rw [hy']
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ha)

/-- Agreement with Canon's local congruence groups: at the level `m_0` of a modulus `m`,
`K_{m_0} = ∏_v U_v^{(m(v))}` with `U_v^{(m(v))} = Modulus.localUnitsCongrOne m v`
(`U_v^{(0)} = U_v`), i.e. `k ∈ K_{m_0}` iff `v(k_v) = 1` and `v(k_v - 1) ≤ exp(-m(v))` at every
finite `v`. With the infinite components free, this is `Modulus.ideleUnitCongrSubgroup m` for
`m` without infinite part. -/
theorem mem_principalCongruenceSubgroup_finiteIdeal_iff (m : Modulus K)
    (k : FiniteIdeleGroup K) :
    k ∈ principalCongruenceSubgroup K m.finiteIdeal ↔ ∀ v, k.1 v ∈ m.localUnitsCongrOne v := by
  refine forall_congr' fun v => ?_
  constructor
  · rintro ⟨hu, y, hy, hye⟩
    refine ⟨adicCompletionIntegers.mem_units_iff_valued_eq_one.1 hu, ?_⟩
    rw [← hye]
    exact (mem_map_finiteIdeal_iff_valued_le m v y).1 hy
  · rintro ⟨hu, h⟩
    refine ⟨adicCompletionIntegers.mem_units_iff_valued_eq_one.2 hu, ?_⟩
    have hk : ((k.1 v : (v.adicCompletion K)ˣ) : v.adicCompletion K) - 1 ∈
        v.adicCompletionIntegers K :=
      sub_mem ((mem_adicCompletionIntegers _ _ _).2 hu.le) (one_mem _)
    exact ⟨⟨_, hk⟩, (mem_map_finiteIdeal_iff_valued_le m v ⟨_, hk⟩).2 h, rfl⟩

end FiniteIdeleGroup

end NumberField

end
