/-
The relation of an empty triangle whose long side is the sum of two primitive vectors.
-/
import Canon.Lemmas.SkeinStructure.Deformation.CommutatorFormula
import Canon.Lemmas.SkeinStructure.Deformation.ExpCoeff
import Canon.Lemmas.SkeinStructure.Deformation.HorizontalBracket
import Canon.Lemmas.TopologicalVertex.Expansion

/-!
# The triangle relation on symmetric Laurent polynomials

For primitive `x`, `y` with `det x y = d > 0` a word takes `(0, 1)`, `(d, -1)` and `(d, 0)` to
`y`, `x` and `x + y` when these span an empty triangle with `d(x + y) = d`.  The normal form of the
commutator over the field of two variables is carried by that word and by the extension of the
field.

## Main definitions

* `SkeinStructure.Deformation.triangleSum r v d`: the coefficient on the right of the relation.

## Main results

* `SkeinStructure.Deformation.killsSymmetric_triangle`: the relation.
-/

noncomputable section

namespace SkeinStructure.Deformation

open DAHA.TypeA EllipticHall SymmetricFunction

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

omit [CharZero K] in
/-- The power sums of natural index as sums of powers of the variables. -/
theorem powerSumVars_natCast (i : ℕ) :
    powerSumVars K n (i : ℤ) = ∑ j, (mon (eps j) : Laurent K n) ^ i :=
  Finset.sum_congr rfl fun j _ => by
    simp [mon, AddMonoidAlgebra.single_pow]

/-- The coefficient on the right of the relation: the `d`-th complete function of the values
`(1 - t^(-i)) (1 - q^(-i) t^i) p_i`, with `q = r²` and `t = v²`. -/
def triangleSum (r v : Kˣ) (d : ℕ) : Laurent K n :=
  completeOfPowerSum (fun i => algebraMap K (Laurent K n)
    ((1 - ((v : K) ^ 2)⁻¹ ^ i) * (1 - (((r : K) ^ 2)⁻¹ * (v : K) ^ 2) ^ i)) *
      powerSumVars K n i) d

/-- The coefficient as one of a product of ratios. -/
theorem triangleSum_eq_coeff (r v : Kˣ) (d : ℕ) :
    triangleSum (n := n) r v d = PowerSeries.coeff d (∏ j : Fin (n + 1),
      ratioSeries (algebraMap K _ ((v : K) ^ 2)⁻¹) (mon (eps j)) *
        ratioSeries (algebraMap K _ ((v : K) ^ 2))
          (algebraMap K (Laurent K n) ((r : K) ^ 2)⁻¹ * mon (eps j))) := by
  simp only [triangleSum, powerSumVars_natCast]
  exact completeOfPowerSum_triangle _ _ (pow_ne_zero 2 v.ne_zero) _ d

section BaseChange

variable {F : Type*} [Field F] [CharZero F] (f : F →+* K) (r u : Fˣ)

omit [CharZero K] [CharZero F] in
/-- The base change of a Laurent polynomial in the `X` maps the coefficients. -/
theorem baseChange_ofLaurent (p : Laurent F n) :
    baseChange n f r u (scaledOfLaurent p) =
      scaledOfLaurent (AddMonoidAlgebra.mapRingHom (Exponent n) f p) := by
  let instF : _root_.Algebra F
      (ScaledAlgebra n ((Units.map (f : F →* K) r) ^ 2) 1 (Units.map (f : F →* K) u)) :=
    _root_.Algebra.compHom _ f
  obtain ⟨bx, -, bt, -, bc⟩ := baseChange_units (n := n) f r u
  let Θ₁ : Laurent F n →ₐ[F]
      ScaledAlgebra n ((Units.map (f : F →* K) r) ^ 2) 1 (Units.map (f : F →* K) u) :=
    { (baseChange n f r u).comp (scaledOfLaurent : Laurent F n →ₐ[F] ScaledAlgebra n (r ^ 2) 1 u).toRingHom
        with
      commutes' := fun c => (congrArg _ (AlgHom.commutes _ c)).trans (bc c) }
  let Θ₂ : Laurent F n →ₐ[F]
      ScaledAlgebra n ((Units.map (f : F →* K) r) ^ 2) 1 (Units.map (f : F →* K) u) :=
    { (scaledOfLaurent : Laurent K n →ₐ[K] ScaledAlgebra n ((Units.map (f : F →* K) r) ^ 2) 1
        (Units.map (f : F →* K) u)).toRingHom.comp (AddMonoidAlgebra.mapRingHom (Exponent n) f)
        with
      commutes' := fun c => by
        show scaledOfLaurent (AddMonoidAlgebra.mapRingHom (Exponent n) f (algebraMap F (Laurent F n) c)) =
          algebraMap K _ (f c)
        rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply,
          AddMonoidAlgebra.mapRingHom_single, ← AlgHom.commutes (scaledOfLaurent : Laurent K n →ₐ[K] _)]
        simp }
  refine AlgHom.congr_fun (laurent_algHom_ext (f := Θ₁) (g := Θ₂) fun j => ?_) p
  show baseChange n f r u (scaledOfLaurent (mon (eps j))) =
    scaledOfLaurent (AddMonoidAlgebra.mapRingHom (Exponent n) f (mon (eps j)))
  rw [mon, AddMonoidAlgebra.mapRingHom_single, map_one, ← mon, ← mon, ofLaurent_mon_eps,
    ofLaurent_mon_eps]
  have hx : Units.map (baseChange n f r u : ScaledAlgebra n (r ^ 2) 1 u →*
      ScaledAlgebra n ((Units.map (f : F →* K) r) ^ 2) 1 (Units.map (f : F →* K) u)) (x j) =
        x j := by
    rw [x, Words.map_lift, bx]
    exact congrArg (fun g => Words.lift g xUnit (j : ℕ)) (funext bt)
  exact congrArg Units.val hx

/-- The base change maps the coefficient of the relation to that of the extension. -/
theorem baseChange_triangleSum (d : ℕ) :
    baseChange n f r u (scaledOfLaurent (triangleSum r u d)) =
      scaledOfLaurent (triangleSum (Units.map (f : F →* K) r) (Units.map (f : F →* K) u) d) := by
  rw [baseChange_ofLaurent]
  refine congrArg _ ((map_completeOfPowerSum
    (AddMonoidAlgebra.mapRingHom (Exponent n) f).toRatAlgHom _ d).trans
      (completeOfPowerSum_congr (fun i _ => ?_) d))
  simp [powerSumVars, mon, map_sum]

end BaseChange

/-- **The relation** of primitive `x`, `y` with `det x y = d > 0` and `d(x + y) = d`: the
commutator is, on symmetric Laurent polynomials, the image of the coefficient under a word whose
matrix has the primitive part of `x + y` as first column. -/
theorem killsSymmetric_triangle {r v : Kˣ}
    (f : FractionRing (MvPolynomial (Fin 2) ℚ) →+* K)
    (hr : f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 0)) = r)
    (hv : f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 1)) = v)
    {x y : ℤ × ℤ} {d : ℕ} (hd : 0 < d) (hdet : det x y = d) (hdz : deg (x + y) = d) :
    ∃ g : FreeGroup (Fin 2),
      x + y = (d : ℤ) • ((modularImage g).1 0 0, (modularImage g).1 1 0) ∧
      KillsSymmetric (rayElement n r v y * rayElement n r v x -
        rayElement n r v x * rayElement n r v y -
          (((r : K)⁻¹ - r) ^ 2 * (r : K) ^ d / alpha ((r : K) ^ 2) ((v : K) ^ 2) 1) •
            scalarTauWord n (r ^ 2) 1 v r g (scaledOfLaurent (triangleSum r v d))) := by
  classical
  -- the word
  obtain ⟨p, hp⟩ : ∃ p : ℤ × ℤ, x + y = (d : ℤ) • p :=
    ⟨primitivePart (x + y), by rw [← hdz, deg_zsmul_primitivePart]⟩
  have hp1 : p.1 * (d : ℤ) = x.1 + y.1 := by
    rw [← Prod.fst_add, hp]; simp [mul_comm]
  have hp2 : p.2 * (d : ℤ) = x.2 + y.2 := by
    rw [← Prod.snd_add, hp]; simp [mul_comm]
  have hdet' : p.1 * y.2 - y.1 * p.2 = 1 := by
    refine mul_left_cancel₀ (show (d : ℤ) ≠ 0 by exact_mod_cast hd.ne') ?_
    simp only [det] at hdet
    linear_combination hdet + y.2 * hp1 - y.1 * hp2
  obtain ⟨g, hg⟩ := modularImage_surjective
    (⟨!![p.1, y.1; p.2, y.2], by rw [Matrix.det_fin_two_of]; linear_combination hdet'⟩ :
      Matrix.SpecialLinearGroup (Fin 2) ℤ)
  have hgp : ((modularImage g).1 0 0, (modularImage g).1 1 0) = p := by rw [hg]; simp
  have hgy : moveVec (modularImage g) (0, 1) = y := by rw [hg]; simp [moveVec]
  have hgx : moveVec (modularImage g) ((d : ℤ), -1) = x := by
    rw [hg]
    ext
    · simp [moveVec]; linear_combination hp1
    · simp [moveVec]; linear_combination hp2
  refine ⟨g, by rw [hgp, hp], ?_⟩
  -- the generic field
  let E := FractionRing (MvPolynomial (Fin 2) ℚ)
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) E
  have hne : ∀ i : Fin 2, algebraMap (MvPolynomial (Fin 2) ℚ) E (MvPolynomial.X i) ≠ 0 := fun i =>
    (map_ne_zero_iff _ hinj).2 (MvPolynomial.X_ne_zero i)
  let r₀ : Eˣ := Units.mk0 _ (hne 0)
  let v₀ : Eˣ := Units.mk0 _ (hne 1)
  have er : r = Units.map (f : E →* K) r₀ := Units.ext hr.symm
  have ev : v = Units.map (f : E →* K) v₀ := Units.ext hv.symm
  subst er ev
  set c₀ : E := ((r₀ : E)⁻¹ - r₀) ^ 2 * (r₀ : E) ^ d / alpha ((r₀ : E) ^ 2) ((v₀ : E) ^ 2) 1
  set a₀ : ScaledAlgebra n (r₀ ^ 2) 1 v₀ := rayElement n r₀ v₀ (0, 1) * rayElement n r₀ v₀ ((d : ℤ), -1) -
    rayElement n r₀ v₀ ((d : ℤ), -1) * rayElement n r₀ v₀ (0, 1) -
      c₀ • scaledOfLaurent (triangleSum r₀ v₀ d) with ha₀
  have hP : ∀ i : Fin 2, algebraMap (MvPolynomial (Fin 2) ℚ) E (MvPolynomial.X i) ^ 2 ≠ 1 :=
    fun i h => by
      rw [← map_pow, ← map_one (algebraMap (MvPolynomial (Fin 2) ℚ) E)] at h
      have h' := congrArg MvPolynomial.totalDegree (hinj h)
      simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.totalDegree_monomial] at h'
  have kills : KillsSymmetric a₀ := by
    intro p hp
    have hB : rayElement n r₀ v₀ (0, 1) =
        (yLaurent (∑ j, mon (eps j)) : ScaledAlgebra n (r₀ ^ 2) 1 v₀) := by
      rw [rayElement_vertical one_ne_zero]; simp [powerSumVars]
    have hA : rayElement n r₀ v₀ ((d : ℤ), -1) = scalarTauWord n (r₀ ^ 2) 1 v₀ r₀
        (FreeGroup.of 0 ^ (-(d : ℤ))) (yLaurent (∑ j, mon (-eps j))) := by
      have h : ((d : ℤ), (-1 : ℤ)) =
          moveVec (modularImage (FreeGroup.of 0 ^ (-(d : ℤ)))) (0, -1) := by
        rw [moveVec_plusWord]; simp
      rw [h, ← scalarTauWord_rayElement _ (by simp), rayElement_vertical (by simp)]
      simp [powerSumVars]
    rw [ha₀, map_sub (scaledRep n _ 1 v₀), LinearMap.sub_apply, hA, hB,
      polynomialRep_commutator (hP 0) (hP 1) ?_ hd.ne' hp, map_smul, LinearMap.smul_apply,
      polynomialRep_ofLaurent, triangleSum_eq_coeff, ← smul_eq_mul (a := PowerSeries.coeff d _)]
    · exact sub_self _
    · rw [Units.val_mk0, Units.val_mk0, ← map_pow, ← map_pow]
      intro h
      have h' := congrArg (MvPolynomial.coeff (Finsupp.single 1 2)) (hinj h)
      simp [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial,
        Finsupp.single_eq_single_iff] at h'
  have key := killsSymmetric_scalarTauWord_baseChange (n := n) (r := r₀) (u := v₀) rfl rfl f kills g
  simp only [ha₀, map_sub, map_mul, baseChange_smul, map_smul, baseChange_rayElement,
    baseChange_triangleSum] at key
  rw [scalarTauWord_rayElement _ (by simp), scalarTauWord_rayElement _ (by simp), hgy, hgx] at key
  convert key using 4
  simp [c₀, alpha, map_div₀]

end SkeinStructure.Deformation

end
