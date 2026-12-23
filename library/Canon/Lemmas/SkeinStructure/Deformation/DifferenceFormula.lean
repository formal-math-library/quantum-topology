/-
The twisted sums of the Y and of their inverses as difference operators on symmetric polynomials.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Conjugation
import Canon.Lemmas.SkeinStructure.Deformation.HeckeSymmetrisation
import Canon.Lemmas.SkeinStructure.Deformation.ScaleVariable

/-!
# The difference operators of Macdonald and their twists

The automorphism `τ₊^k` fixes the `X` and the `T` and multiplies `π` by `c^(-k) X_1^k`, so it
carries the sum of the `Y` to an element that acts on a symmetric polynomial `f` as
`v^n c^(-k) ∑_i ∏_(j ≠ i) (u x_i - x_j) / (x_i - x_j) x_i^k T_(1/q, i) f` with `u = v⁻²`.  The
reflection of the variables gives the formula for the sum of the inverses.

## Main results

* `SkeinStructure.Deformation.incl_tauPlus_ySum`: the sum of the `Y`.
* `SkeinStructure.Deformation.incl_tauPlus_yInvSum`: the sum of the inverses.
-/

noncomputable section

namespace SkeinStructure.Deformation

open DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ} {q e v c : Kˣ}

/-- A word applied to an invertible element, for a product of words. -/
theorem map_scalarTauWord_mul (a b : FreeGroup (Fin 2)) (w : (ScaledAlgebra n q e v)ˣ) :
    Units.map ((scalarTauWord n q e v c (a * b)).toAlgHom : ScaledAlgebra n q e v →* ScaledAlgebra n q e v) w =
      Units.map ((scalarTauWord n q e v c a).toAlgHom : ScaledAlgebra n q e v →* ScaledAlgebra n q e v)
        (Units.map ((scalarTauWord n q e v c b).toAlgHom : ScaledAlgebra n q e v →* ScaledAlgebra n q e v)
          w) := by
  refine Units.ext ?_
  simp [map_mul]

/-- Scalars collect in front. -/
theorem scalar_mul_mul (a b : Kˣ) (g h p : (ScaledAlgebra n q e v)ˣ) :
    scalar (ScaledAlgebra n q e v) a * g * (scalar _ b * h * p) = scalar _ (a * b) * (g * h) * p := by
  rw [← mul_assoc, ← mul_assoc, mul_assoc (scalar _ a) g, ← (scalar_central b g).eq, ← mul_assoc,
    show scalar (ScaledAlgebra n q e v) (a * b) = scalar _ a * scalar _ b from map_mul _ a b]
  simp only [mul_assoc]

/-- The powers of `τ₊` fix `X_1` and multiply `π` by `c^(-k) X_1^k`. -/
theorem map_tauPlus_zpow (k : ℤ) :
    let F := ((scalarTauWord n q e v c (FreeGroup.of 0 ^ k)).toAlgHom :
      ScaledAlgebra n q e v →* ScaledAlgebra n q e v)
    Units.map F xUnit = xUnit ∧ Units.map F piUnit = scalar _ (c ^ (-k)) * xUnit ^ k * piUnit := by
  induction k using Int.induction_on with
  | zero =>
    refine ⟨Units.ext (by simp), Units.ext ?_⟩
    simp [scalar]
  | succ i ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hp : ((scalarTauWord n q e v c (FreeGroup.of 0)).toAlgHom :
        ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) = piHom c⁻¹ := rfl
    rw [zpow_add, zpow_one]
    refine ⟨?_, ?_⟩
    · rw [map_scalarTauWord_mul, hp, (piHom_apply c⁻¹).1, ih1]
    · rw [map_scalarTauWord_mul, hp, (piHom_apply c⁻¹).2.1, map_mul, map_mul, map_scalar, ih1, ih2,
        scalar_mul_mul, ← zpow_one_add, ← zpow_neg_one, ← zpow_add, ← neg_add_rev, add_comm 1,
        zpow_add, zpow_one]
  | pred i ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hp : ((scalarTauWord n q e v c (FreeGroup.of 0)⁻¹).toAlgHom :
        ScaledAlgebra n q e v →ₐ[K] ScaledAlgebra n q e v) = piInvHom c⁻¹⁻¹ := by
      rw [map_inv]
      rfl
    rw [zpow_sub, zpow_one]
    refine ⟨?_, ?_⟩
    · rw [map_scalarTauWord_mul, hp, (piInvHom_apply _).1, ih1]
    · rw [map_scalarTauWord_mul, hp, (piInvHom_apply _).2.1, map_mul, map_mul, map_inv, map_scalar,
        ih1, ih2, scalar_mul_mul, inv_inv, ← zpow_one_add c, ← zpow_neg_one xUnit, ← zpow_add,
        show -(-(i : ℤ) - 1) = 1 + -(-(i : ℤ)) by ring, show (-1 : ℤ) + -(i : ℤ) = -(i : ℤ) - 1 by
          ring, zpow_sub, zpow_one]

/-- The action of a power of `X_1`. -/
theorem polynomialRep_xUnit_zpow (k : ℤ) (f : Laurent K n) :
    scaledRep n q e v ((xUnit ^ k : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) f =
      mon (k • eps 0) * f := by
  let φ : Multiplicative (Exponent n) →* (Module.End K (Laurent K n))ˣ :=
    { toFun := fun a => monUnit a.toAdd
      map_one' := Units.ext (LinearMap.ext fun g => by simp [monUnit_apply, mon_zero])
      map_mul' := fun a b => Units.ext (LinearMap.ext fun g => by
        simp [monUnit_apply, ← mul_assoc, mon_mul]) }
  show (Units.map (scaledRep n q e v : ScaledAlgebra n q e v →* Module.End K (Laurent K n))
    (xUnit ^ k)).val f = _
  rw [map_zpow, (polynomialRep_units n q e v).1,
    show monUnit (eps 0) = φ (Multiplicative.ofAdd (eps 0)) from rfl, ← map_zpow, ← ofAdd_zsmul]
  rfl

/-- The product `T_j ⋯ T_1` multiplies a symmetric polynomial by `v^j`. -/
theorem heckeUnit_down_inv_of_symmetric {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f) {j : ℕ}
    (hj : j ≤ n) :
    (Words.down (heckeUnit (n := n) v) j).val f = ((v ^ j : Kˣ) : K) • f ∧
      ((Words.down (heckeUnit (n := n) v) j)⁻¹).val f = (↑(v ^ j)⁻¹ : K) • f := by
  have h : (Words.down (heckeUnit (n := n) v) j).val f = ((v ^ j : Kˣ) : K) • f := by
    induction j with
    | zero => simp [Words.down]
    | succ j ih =>
      rw [Words.down, Units.val_mul, Module.End.mul_apply, ih (by omega), map_smul,
        heckeUnit_of_symmetric hf (by omega), smul_smul, ← Units.val_mul, ← pow_succ]
  refine ⟨h, ?_⟩
  have h' := congrArg ((Words.down (heckeUnit (n := n) v) j)⁻¹).val h
  rw [← Module.End.mul_apply, Units.inv_mul, Module.End.one_apply, map_smul] at h'
  conv_rhs => rw [h', smul_smul, Units.inv_mul, one_smul]

/-- The shift multiplies the first variable of a symmetric polynomial by `q⁻¹`. -/
theorem shift_of_symmetric {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f) :
    scaledShift q 1 f = scaleVariable q⁻¹ 0 f := by
  refine algHom_apply_eq_of_symmetric hf (finRotate (n + 1)) (χ := scaleVariable q⁻¹ 0)
    (χ' := (scaledShift q 1).toAlgHom) fun j => ?_
  show scaledShift q 1 (mon (eps j)) = _
  rw [← laurentVar_val j, shift_laurentVar q (Nat.le_of_lt_succ j.2), scaleVariable_mon]
  by_cases h : (j : ℕ) = n
  · rw [if_pos h, show j = Fin.last n from Fin.ext h, finRotate_last, Algebra.smul_def]
    simp [eps, laurentVar]
  · have h0 : finRotate (n + 1) j ≠ 0 := fun e => h (by
      have := congrArg Fin.val e
      rw [coe_finRotate] at this
      split_ifs at this with hl
      · exact congrArg Fin.val hl
      · simp at this)
    rw [if_neg h, ← laurentVar_val (finRotate (n + 1) j), coe_finRotate,
      if_neg (fun e => h (congrArg Fin.val e))]
    have h1 : j + 1 ≠ 0 := by simpa using h0
    simp [eps, Ne.symm h1]

/-- Moving the first variable of `x₁^k` times a scaled symmetric polynomial. -/
theorem movedFirst_mon_mul_scaleVariable {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f)
    (a : Kˣ) (k : ℤ) (i : Fin (n + 1)) :
    movedFirst (mon (k • eps 0) * scaleVariable a 0 f) i =
      mon (k • eps i) * scaleVariable a i f := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [Fin.val_castSucc] at ih
    rw [Fin.val_succ, movedFirst, dif_pos i.2, ih, map_mul, simpleSwap_mon, map_zsmul,
      swapExponent_eps, simpleSwap_scaleVariable, hf, Equiv.swap_apply_left]

/-- The function whose symmetrisation is taken is symmetric beyond the first variable. -/
theorem simpleSwap_mon_mul_scaleVariable {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f)
    (a : Kˣ) (k : ℤ) {j : Fin n} (hj : 1 ≤ (j : ℕ)) :
    simpleSwap j (mon (k • eps 0) * scaleVariable a 0 f) =
      mon (k • eps 0) * scaleVariable a 0 f := by
  have h : Equiv.swap j.castSucc j.succ (0 : Fin (n + 1)) = 0 :=
    Equiv.swap_apply_of_ne_of_ne (fun e => by simp [Fin.ext_iff] at e; omega)
      (Fin.succ_ne_zero j).symm
  rw [map_mul, simpleSwap_mon, map_zsmul, swapExponent_eps, simpleSwap_scaleVariable, hf, h]

/-- **The twisted sum of the `Y`** on a symmetric polynomial. -/
theorem incl_tauPlus_ySum (k : ℤ) {f : Laurent K n} (hf : ∀ i, simpleSwap i f = f) :
    incl K n (scaledRep n q 1 v
        (scalarTauWord n q 1 v c (FreeGroup.of 0 ^ k) (yLaurent (variableSum K n))) f) =
      const ((v ^ n * c ^ (-k) : Kˣ) : K) * ∑ i : Fin (n + 1),
        mixFactor ((↑v⁻¹ : K) ^ 2) n i * incl K n (mon (k • eps i) * scaleVariable q⁻¹ i f) := by
  set g : Laurent K n := mon (k • eps 0) * scaleVariable q⁻¹ 0 f
  obtain ⟨-, hp, ht⟩ := polynomialRep_units n q 1 v
  obtain ⟨-, hk⟩ := map_tauPlus_zpow (n := n) (q := q) (e := 1) (v := v) (c := c) k
  have hy : ∀ j : Fin (n + 1), scaledRep n q 1 v
      (scalarTauWord n q 1 v c (FreeGroup.of 0 ^ k) (y j : (ScaledAlgebra n q 1 v)ˣ)) f =
        ((v ^ n * c ^ (-k) : Kˣ) : K) •
          ((↑(v ^ (j : ℕ))⁻¹ : K) • ((Words.up (heckeUnit (n := n) v) j)⁻¹).val g) := by
    intro j
    set F := ((scalarTauWord n q 1 v c (FreeGroup.of 0 ^ k)).toAlgHom :
      ScaledAlgebra n q 1 v →* ScaledAlgebra n q 1 v)
    set ρ := (scaledRep n q 1 v : ScaledAlgebra n q 1 v →* Module.End K (Laurent K n))
    have hT : ⇑(Units.map F) ∘ tUnit = (tUnit : ℕ → (ScaledAlgebra n q 1 v)ˣ) :=
      funext fun i => Units.ext (scalarTauWord_tUnit _ i)
    have hF : Units.map F (y j) = (Words.up tUnit (j : ℕ))⁻¹ *
        (scalar _ (c ^ (-k)) * xUnit ^ k * piUnit * Words.down tUnit n) *
          (Words.down tUnit (j : ℕ))⁻¹ := by
      rw [y_eq (j : ℕ), y, map_mul, map_mul, map_mul, map_inv, map_inv, Words.map_up,
        Words.map_down, Words.map_down, hk, hT]
    have hρ : ⇑(Units.map ρ) ∘ tUnit = heckeUnit v := funext ht
    have hjn := Nat.le_of_lt_succ j.2
    show (Units.map ρ (Units.map F (y j))).val f = _
    rw [hF, map_mul, map_mul, map_mul, map_mul, map_mul, map_inv, map_inv, Words.map_up,
      Words.map_down, Words.map_down, hρ, hp, map_scalar]
    simp only [Units.val_mul, Module.End.mul_apply]
    rw [(heckeUnit_down_inv_of_symmetric hf hjn).2, map_smul,
      (heckeUnit_down_inv_of_symmetric hf le_rfl).1, smul_smul, map_smul, shiftUnit_apply,
      shift_of_symmetric hf, map_smul,
      show ∀ h, (Units.map ρ (xUnit ^ k)).val h = mon (k • eps 0) * h from
        polynomialRep_xUnit_zpow k, map_smul, scalar]
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe,
      Module.algebraMap_end_apply, map_smul, smul_smul]
    congr 1
    push_cast
    ring
  rw [variableSum, map_sum, map_sum, map_sum, LinearMap.sum_apply]
  simp only [yLaurent_mon_eps, hy]
  rw [← Finset.smul_sum, Algebra.smul_def, map_mul,
    Fin.sum_univ_eq_sum_range
      (fun i => (↑(v ^ i)⁻¹ : K) • ((Words.up (heckeUnit (n := n) v) i)⁻¹).val g),
    incl_sum_upInv (fun j hj => simpleSwap_mon_mul_scaleVariable hf _ k hj) le_rfl,
    ← Fin.sum_univ_eq_sum_range]
  refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
  rw [movedFirst_mon_mul_scaleVariable hf]

/-- The factor of the place `i` over all other variables. -/
theorem mixFactor_eq_prod (u : K) (i : Fin (n + 1)) :
    mixFactor u n i = ∏ j ∈ Finset.univ.erase i,
      (const u * ratVar K n i - ratVar K n j) / (ratVar K n i - ratVar K n j) := by
  rw [mixFactor]
  exact (Finset.prod_bij (fun (j : Fin (n + 1)) _ => (j : ℕ))
    (fun j hj => by simp [Fin.val_inj, Finset.ne_of_mem_erase hj, j.2])
    (fun a _ b _ h => Fin.val_injective h)
    (fun b hb => ⟨⟨b, by simp at hb; omega⟩, by simp [Fin.ext_iff] at hb ⊢; omega, rfl⟩)
    (fun j _ => rfl)).symm

/-- The reflection of the variables moves a scaling to the reflected place. -/
theorem reflectVars_scaleVariable (a : Kˣ) (i : Fin (n + 1)) (f : Laurent K n) :
    reflectVars (scaleVariable a i f) = scaleVariable a⁻¹ i.rev (reflectVars f) := by
  refine AlgHom.congr_fun (φ₁ := reflectVars.toAlgHom.comp (scaleVariable a i))
    (φ₂ := (scaleVariable a⁻¹ i.rev).comp reflectVars.toAlgHom) (laurent_algHom_ext fun k => ?_) f
  simp [scaleVariable_mon, reflectVars_mon, map_smul, reflectExponent, zpow_neg]

/-- The reflection of the variables on rational functions. -/
def rationalReflect : Rational K n ≃+* Rational K n :=
  IsFractionRing.ringEquivOfRingEquiv
    (reflectVars (K := K) (n := n) : Laurent K n ≃ₐ[K] Laurent K n).toRingEquiv

/-- The reflection of rational functions extends that of the polynomials. -/
theorem rationalReflect_incl (f : Laurent K n) :
    rationalReflect (incl K n f) = incl K n (reflectVars f) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap
    (K := Rational K n) (L := Rational K n) (reflectVars (K := K) (n := n)).toRingEquiv f

/-- The reflection fixes the scalars. -/
theorem rationalReflect_const (a : K) : rationalReflect (const a : Rational K n) = const a :=
  (rationalReflect_incl _).trans (congrArg _ (reflectVars.commutes a))

/-- The reflection of a variable. -/
theorem rationalReflect_ratVar (i : Fin (n + 1)) :
    rationalReflect (ratVar K n i) = (ratVar K n i.rev)⁻¹ := by
  rw [ratVar, rationalReflect_incl, laurentVar_val, reflectVars_mon, ratVar, laurentVar_val,
    ← incl_mon_neg]
  congr 2
  funext j
  simp [reflectExponent, eps, Pi.single_apply, Fin.rev_eq_iff]

/-- The reflected factor. -/
theorem rationalReflect_mixFactor (u : K) (i : Fin (n + 1)) :
    rationalReflect (mixFactor u n i.rev) = ∏ j ∈ Finset.univ.erase i,
      (ratVar K n i - const u * ratVar K n j) / (ratVar K n i - ratVar K n j) := by
  rw [mixFactor_eq_prod, map_prod]
  refine Finset.prod_equiv Fin.revPerm (fun j => by simp [Fin.rev_eq_iff]) fun j hj => ?_
  have hne : i ≠ j.rev := fun e => Finset.ne_of_mem_erase hj (by rw [e, Fin.rev_rev])
  have hi := ratVar_ne_zero (K := K) (n := n) i
  have hj' := ratVar_ne_zero (K := K) (n := n) j.rev
  have h1 := ratVar_sub_ne_zero (K := K) (Nat.le_of_lt_succ i.2) (Nat.le_of_lt_succ j.rev.2)
    (fun e => hne (Fin.ext e))
  have h2 := ratVar_sub_ne_zero (K := K) (Nat.le_of_lt_succ j.rev.2) (Nat.le_of_lt_succ i.2)
    (fun e => hne (Fin.ext e).symm)
  simp only [map_div₀, map_sub, map_mul, rationalReflect_const, rationalReflect_ratVar,
    Fin.rev_rev, Fin.revPerm_apply]
  field_simp
  ring

/-- **The twisted sum of the inverses of the `Y`** on a symmetric polynomial. -/
theorem incl_tauPlus_yInvSum (hq : c * c = q) (k : ℤ) {f : Laurent K n}
    (hf : ∀ i, simpleSwap i f = f) :
    incl K n (scaledRep n q 1 v (scalarTauWord n q 1 v c (FreeGroup.of 0 ^ k)
        (yLaurent (invertVars (variableSum K n)))) f) =
      const ((v ^ n * c ^ (-k) : Kˣ) : K) * ∑ i : Fin (n + 1),
        (∏ j ∈ Finset.univ.erase i, (ratVar K n i - const ((↑v⁻¹ : K) ^ 2) * ratVar K n j) /
          (ratVar K n i - ratVar K n j)) *
            incl K n (mon (-k • eps i) * scaleVariable q i f) := by
  have hf' := simpleSwap_invertVars hf
  have hrefl : reflectVars (invertVars f) = f := by
    rw [reflectVars_of_symmetric hf', invertVars_invertVars]
  conv_lhs => rw [← hrefl]
  rw [← reflectHom_yLaurent simpleSwap_variableSum, scalarTauWord_reflectHom (by rw [mul_one, hq]),
    polynomialRep_reflectHom, ← rationalReflect_incl, incl_tauPlus_ySum k hf', map_mul,
    rationalReflect_const, map_sum, ← Equiv.sum_comp Fin.revPerm fun i => _]
  refine congrArg₂ _ rfl (Finset.sum_congr rfl fun i _ => ?_)
  rw [map_mul, Fin.revPerm_apply, rationalReflect_mixFactor, rationalReflect_incl, map_mul,
    reflectVars_scaleVariable, inv_inv, Fin.rev_rev, hrefl, reflectVars_mon]
  congr 3
  congr 1
  funext j
  simp [reflectExponent, eps, Pi.single_apply, Fin.rev_eq_iff, apply_ite Neg.neg]

/-- The sum of the inverse variables is the inverted sum of the variables. -/
theorem invertVars_variableSum :
    invertVars (variableSum K n) = ∑ j : Fin (n + 1), mon (-eps j) := by
  simp [variableSum, invertVars_mon]

end SkeinStructure.Deformation

end
