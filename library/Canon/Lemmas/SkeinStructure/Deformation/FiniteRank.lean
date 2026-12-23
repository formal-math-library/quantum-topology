/-
The elliptic Hall algebra on symmetric Laurent polynomials in finitely many variables.
-/
import Canon.Lemmas.SkeinStructure.Deformation.TriangleRelation

/-!
# The representations in finitely many variables

For algebraically independent `r`, `v` and `N = n + 1` the generator `u_(i,j)` of `E_{r², v²}`,
`d = d(i,j)`, acts on the symmetric Laurent polynomials in `N` variables as
`r^i (r v^n)^j / (r^(-d) - r^d)` times the ray element of `(i,j)`.  The factor makes
`(q⁻¹ - 1) u_(1,0)` the multiplication by `p₁`.

## Main definitions

* `SkeinStructure.Deformation.symmetricLaurent K n`: the symmetric Laurent polynomials.
* `SkeinStructure.Deformation.rayOperator n r v x`: the action of the ray element of `x` on them.
* `SkeinStructure.Deformation.rayScalar n r v x`: the factor.

## Main results

* `SkeinStructure.Deformation.exists_finiteRankRep`: the representation.
-/

noncomputable section

namespace SkeinStructure.Deformation

open DAHA.TypeA EllipticHall SymmetricFunction

variable {K : Type*} [Field K] {n : ℕ} {r v : Kˣ}

variable (K n) in
/-- The symmetric Laurent polynomials. -/
def symmetricLaurent : Submodule K (Laurent K n) where
  carrier := {f | ∀ i, simpleSwap i f = f}
  add_mem' hf hg i := by rw [map_add, hf i, hg i]
  zero_mem' i := map_zero _
  smul_mem' c f hf i := by rw [map_smul, hf i]

variable (n) in
/-- The action of the ray element of `x` on the symmetric Laurent polynomials. -/
def rayOperator (r v : Kˣ) (x : ℤ × ℤ) : Module.End K (symmetricLaurent K n) :=
  (scaledRep n (r ^ 2) 1 v (rayElement n r v x)).restrict fun _ hf =>
    simpleSwap_polynomialRep (commute_tUnit_rayElement x) hf

/-- The action is that of the ray element. -/
theorem coe_rayOperator (x : ℤ × ℤ) (f : symmetricLaurent K n) :
    (rayOperator n r v x f : Laurent K n) =
      scaledRep n (r ^ 2) 1 v (rayElement n r v x) f :=
  rfl

variable (n) in
/-- The monomial `r^i (r v^n)^j` of a vector `(i, j)`. -/
def rayCharacter (r v : Kˣ) (x : ℤ × ℤ) : Kˣ := r ^ x.1 * (r * v ^ n) ^ x.2

/-- The monomial of a sum. -/
theorem rayCharacter_add (x y : ℤ × ℤ) :
    rayCharacter n r v (x + y) = rayCharacter n r v x * rayCharacter n r v y := by
  simp only [rayCharacter, Prod.fst_add, Prod.snd_add, zpow_add]
  rw [mul_mul_mul_comm]

/-- The monomial of a multiple. -/
theorem rayCharacter_zsmul (k : ℤ) (x : ℤ × ℤ) :
    rayCharacter n r v (k • x) = rayCharacter n r v x ^ k := by
  simp only [rayCharacter, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_zpow, ← zpow_mul,
    mul_comm k]

variable (n) in
/-- The factor of the generator of `x`. -/
def rayScalar (r v : Kˣ) (x : ℤ × ℤ) : K :=
  (rayCharacter n r v x : K) / ((r : K)⁻¹ ^ deg x - (r : K) ^ deg x)

/-- What kills the symmetric polynomials may be scaled. -/
theorem KillsSymmetric.smul {q e : Kˣ} {a : ScaledAlgebra n q e v} (h : KillsSymmetric a) (c : K) :
    KillsSymmetric (c • a) := fun f hf => by rw [map_smul, LinearMap.smul_apply, h f hf, smul_zero]

variable [CharZero K] (f : FractionRing (MvPolynomial (Fin 2) ℚ) →+* K)
  (hr : f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 0)) = r)
  (hv : f (algebraMap (MvPolynomial (Fin 2) ℚ) _ (MvPolynomial.X 1)) = v)

omit [CharZero K] in
include f hr hv in
/-- The two parameters satisfy no monomial relation. -/
theorem eq_zero_of_monomial_eq_one {a b : ℤ} (h : r ^ a * v ^ b = 1) : a = 0 ∧ b = 0 := by
  let E := FractionRing (MvPolynomial (Fin 2) ℚ)
  have hne : ∀ i : Fin 2, algebraMap (MvPolynomial (Fin 2) ℚ) E (MvPolynomial.X i) ≠ 0 := fun i =>
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (MvPolynomial.X_ne_zero i)
  refine (independentParameters_variables (r := Units.mk0 _ (hne 0)) (v := Units.mk0 _ (hne 1))
    rfl rfl).eq_zero (a := a) (b := b) (Units.map_injective (f := (f : E →* K)) f.injective ?_)
  rw [map_one, map_mul, map_zpow, map_zpow, ← h]
  congr 2 <;> exact Units.ext (by simpa)

omit [CharZero K] in
include f hr hv in
/-- The powers of `r` are not `1`. -/
theorem inv_pow_sub_pow_ne_zero {d : ℕ} (hd : 0 < d) : (r : K)⁻¹ ^ d - (r : K) ^ d ≠ 0 := by
  intro h
  rw [sub_eq_zero, inv_pow] at h
  have h' : r ^ (2 * d : ℤ) * v ^ (0 : ℤ) = 1 := Units.ext (by
    rw [zpow_zero, mul_one, show (2 * (d : ℤ)) = ((d + d : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, pow_add, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one]
    nth_rewrite 1 [← h]
    exact inv_mul_cancel₀ (pow_ne_zero _ r.ne_zero))
  have := (eq_zero_of_monomial_eq_one f hr hv h').1
  omega

omit [CharZero K] in
include f hr hv in
/-- The constant `α₁` is not zero. -/
theorem alpha_one_ne_zero : alpha ((r : K) ^ 2) ((v : K) ^ 2) 1 ≠ 0 := by
  have h : ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) → ((r ^ a * v ^ b : Kˣ) : K) ≠ 1 := fun a b hab h => by
    have := eq_zero_of_monomial_eq_one f hr hv (Units.ext h)
    omega
  simp only [alpha, pow_one, Nat.cast_one, div_one, ne_eq, mul_eq_zero, sub_eq_zero, not_or]
  refine ⟨⟨fun e => h 2 0 (by omega) ?_, fun e => h 0 (-2) (by omega) ?_⟩,
    fun e => h (-2) 2 (by omega) ?_⟩ <;> simp [zpow_ofNat, ← e]

variable (n r v) in
/-- The map of the free algebra which gives the operators. -/
abbrev rayLift : FreeAlgebra K Index →ₐ[K] ScaledAlgebra n (r ^ 2) 1 v :=
  FreeAlgebra.lift K fun x : Index => rayScalar n r v (x : ℤ × ℤ) • rayElement n r v (x : ℤ × ℤ)

include f hr hv in
/-- The image of `θ` of a multiple of the first column of the matrix of a word. -/
theorem lift_theta (g : FreeGroup (Fin 2)) {d : ℕ} (hd : 0 < d) {z : Index}
    (hz : (z : ℤ × ℤ) = (d : ℤ) • ((modularImage g).1 0 0, (modularImage g).1 1 0)) :
    rayLift n r v (theta ((r : K) ^ 2) ((v : K) ^ 2) z) =
      (((rayCharacter n r v z : Kˣ) : K) * (r : K) ^ d) •
        scalarTauWord n (r ^ 2) 1 v r g (scaledOfLaurent (triangleSum r v d)) := by
  set p : ℤ × ℤ := ((modularImage g).1 0 0, (modularImage g).1 1 0) with hp
  have hp1 : deg p = 1 := deg_column g
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hdeg : ∀ i : ℕ, deg ((i : ℤ) • p) = i := fun i => by rw [deg_zsmul hp1]; simp
  have hprim : (primitiveIndex z : ℤ × ℤ) = p := by
    show primitivePart (z : ℤ × ℤ) = p
    rw [hz, primitivePart_zsmul hp1 hd', Int.sign_natCast_of_ne_zero hd.ne', one_smul]
  have hzd : deg (z : ℤ × ℤ) = d := by rw [hz, hdeg]
  let G : Laurent K n →ₐ[K] ScaledAlgebra n (r ^ 2) 1 v :=
    (scalarTauWord n (r ^ 2) 1 v r g).toAlgHom.comp scaledOfLaurent
  let φ : FreeAlgebra K Index →ₐ[K] Laurent K n := FreeAlgebra.lift K fun y =>
    rayScalar n r v (y : ℤ × ℤ) • powerSumVars K n (deg (y : ℤ × ℤ) : ℤ)
  have hscale : ∀ i (hi : 0 < i), (scale (primitiveIndex z) i hi : ℤ × ℤ) = (i : ℤ) • p :=
    fun i hi => by show (i : ℤ) • (primitiveIndex z : ℤ × ℤ) = _; rw [hprim]
  have hgen : ∀ i (hi : 0 < i), rayLift n r v (gen (scale (primitiveIndex z) i hi)) =
      G (φ (gen (scale (primitiveIndex z) i hi))) := fun i hi => by
    simp only [φ, gen, FreeAlgebra.lift_ι_apply, map_smul, hscale, hdeg]
    exact congrArg _ (rayElement_eq g (by exact_mod_cast hi.ne') rfl)
  have hG : rayLift n r v (theta ((r : K) ^ 2) ((v : K) ^ 2) z) =
      G (φ (theta ((r : K) ^ 2) ((v : K) ^ 2) z)) := by
    simp only [theta, expCoeff, map_sum, map_smul, map_list_prod, List.map_ofFn, Function.comp_def,
      hgen]
  have hval : ∀ (i : ℕ) (hi : 0 < i), φ (gen (scale (primitiveIndex z) i hi)) =
      rayScalar n r v ((i : ℤ) • p) • powerSumVars K n (i : ℤ) := fun i hi => by
    simp only [φ, gen, FreeAlgebra.lift_ι_apply, hscale, hdeg]
  rw [hG, theta, hzd, algHom_expCoeff _ _ _ φ
      (fun i => rayScalar n r v ((i : ℤ) • p) • powerSumVars K n (i : ℤ)) hval,
    completeOfPowerSum_congr (p' := fun i =>
      algebraMap K (Laurent K n) ((rayCharacter n r v p : K) * r) ^ i *
        (algebraMap K (Laurent K n)
          ((1 - ((v : K) ^ 2)⁻¹ ^ i) * (1 - (((r : K) ^ 2)⁻¹ * (v : K) ^ 2) ^ i)) *
            powerSumVars K n i)) (fun i hi => ?_) d,
    completeOfPowerSum_scale, ← map_pow, ← Algebra.smul_def, map_smul, mul_pow]
  · refine congrArg (fun c : K => (c * (r : K) ^ d) • G (triangleSum r v d)) ?_
    rw [hz, rayCharacter_zsmul, zpow_natCast, Units.val_pow_eq_pow_val]
  · rw [smul_smul, Algebra.smul_def, ← map_natCast (algebraMap K (Laurent K n)), ← map_pow,
      ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
    refine congrArg (fun c => algebraMap K (Laurent K n) c * _) ?_
    rw [rayScalar, hdeg, rayCharacter_zsmul, zpow_natCast, Units.val_pow_eq_pow_val, alpha,
      mul_pow]
    have h0 := inv_pow_sub_pow_ne_zero f hr hv hi
    have hi0 : (i : K) ≠ 0 := by exact_mod_cast hi.ne'
    have e : (1 - ((r : K) ^ 2) ^ i) *
        (((rayCharacter n r v p : Kˣ) : K) ^ i / ((r : K)⁻¹ ^ i - (r : K) ^ i)) =
        ((rayCharacter n r v p : Kˣ) : K) ^ i * (r : K) ^ i := by
      rw [mul_div_assoc', div_eq_iff h0, inv_pow, ← pow_mul, mul_comm 2, pow_mul]
      have hri := pow_ne_zero i r.ne_zero
      field_simp
    rw [← mul_assoc, mul_div_cancel₀ _ hi0, mul_pow]
    linear_combination ((1 - ((v : K) ^ 2)⁻¹ ^ i) *
      (1 - (((r : K) ^ 2)⁻¹ * (v : K) ^ 2) ^ i)) * e

include f hr hv in
/-- The image of the term of the relation for a multiple of the first column of a word. -/
theorem lift_hallTerm (g : FreeGroup (Fin 2)) {d : ℕ} (hd : 0 < d) {z : Index}
    (hz : (z : ℤ × ℤ) = (d : ℤ) • ((modularImage g).1 0 0, (modularImage g).1 1 0)) :
    rayLift n r v (hallTerm ((r : K) ^ 2) ((v : K) ^ 2) z) =
      (((rayCharacter n r v z : Kˣ) : K) * (r : K) ^ d / alpha ((r : K) ^ 2) ((v : K) ^ 2) 1) •
        scalarTauWord n (r ^ 2) 1 v r g (scaledOfLaurent (triangleSum r v d)) := by
  rw [hallTerm_of_ne _ _ (alpha_one_ne_zero f hr hv), map_smul, lift_theta f hr hv g hd hz, smul_smul, inv_mul_eq_div]

include f hr hv in
/-- For a primitive vector the term of the relation is the generator. -/
theorem lift_hallTerm_primitive {z : Index} (hz : deg (z : ℤ × ℤ) = 1) :
    rayLift n r v (hallTerm ((r : K) ^ 2) ((v : K) ^ 2) z) =
      rayScalar n r v (z : ℤ × ℤ) • rayElement n r v (z : ℤ × ℤ) := by
  obtain ⟨g, h0, h1⟩ := exists_word_column hz
  have hzg : (z : ℤ × ℤ) = ((1 : ℕ) : ℤ) • ((modularImage g).1 0 0, (modularImage g).1 1 0) := by
    rw [h0, h1, Nat.cast_one, one_smul]
  have h0 := inv_pow_sub_pow_ne_zero f hr hv one_pos
  have hα := alpha_one_ne_zero f hr hv
  have hT : triangleSum r v 1 = ((1 - ((v : K) ^ 2)⁻¹) * (1 - ((r : K) ^ 2)⁻¹ * (v : K) ^ 2)) •
      powerSumVars K n ((1 : ℕ) : ℤ) := by
    simp [triangleSum, completeOfPowerSum, Algebra.smul_def, ← AddMonoidAlgebra.one_def]
  rw [lift_hallTerm f hr hv g one_pos hzg, rayScalar, hz,
    rayElement_eq g (Int.natCast_ne_zero.2 one_ne_zero) hzg, hT, map_smul, map_smul, smul_smul]
  congr 1
  simp only [alpha, pow_one, Nat.cast_one, div_one] at hα ⊢
  simp only [pow_one] at h0
  obtain ⟨⟨a, b⟩, c⟩ := mul_ne_zero_iff.1 hα |>.imp_left mul_ne_zero_iff.1
  have hr0 : (r : K) ≠ 0 := r.ne_zero
  rw [show (r : K)⁻¹ - r = (1 - (r : K) ^ 2) / r by field_simp]
  generalize 1 - (r : K) ^ 2 = A at a ⊢
  generalize 1 - ((v : K) ^ 2)⁻¹ = B at b ⊢
  generalize 1 - ((r : K) ^ 2)⁻¹ * (v : K) ^ 2 = C at c ⊢
  field_simp

include f hr hv in
/-- The relation of two primitive vectors with positive determinant. -/
theorem killsSymmetric_lift_triangle {x y z : Index} (hx : deg (x : ℤ × ℤ) = 1)
    (hy : deg (y : ℤ × ℤ) = 1) (hz : (z : ℤ × ℤ) = x + y) {d : ℕ} (hd : 0 < d)
    (hdet : det (x : ℤ × ℤ) y = d) (hdz : deg (z : ℤ × ℤ) = d) :
    KillsSymmetric (rayLift n r v (gen y) * rayLift n r v (gen x) -
      rayLift n r v (gen x) * rayLift n r v (gen y) -
      rayLift n r v (hallTerm ((r : K) ^ 2) ((v : K) ^ 2) z)) := by
  obtain ⟨g, hg, h⟩ := killsSymmetric_triangle (n := n) f hr hv hd hdet (hz ▸ hdz)
  rw [lift_hallTerm f hr hv g hd (hz.trans hg)]
  simp only [gen, FreeAlgebra.lift_ι_apply, smul_mul_smul_comm]
  convert h.smul (rayScalar n r v (x : ℤ × ℤ) * rayScalar n r v (y : ℤ × ℤ)) using 1
  rw [smul_sub, smul_sub, smul_smul, mul_comm (rayScalar n r v (y : ℤ × ℤ))]
  refine congrArg (fun c : K => _ - c • _) ?_
  have h0 := inv_pow_sub_pow_ne_zero f hr hv one_pos
  have h1 : (1 : K) - (r : K) ^ 2 ≠ 0 := fun e => h0 (by
    rw [pow_one, pow_one, sub_eq_zero, ← one_mul ((r : K)⁻¹), mul_inv_eq_iff_eq_mul₀ r.ne_zero,
      ← sq, sub_eq_zero.1 e])
  simp only [rayScalar, hx, hy, hz, rayCharacter_add, pow_one, Units.val_mul] at h0 ⊢
  field_simp

include f hr hv in
/-- The relations of the elliptic Hall algebra hold on the symmetric Laurent polynomials. -/
theorem killsSymmetric_relation {a b : FreeAlgebra K Index}
    (h : IsHallRelation (hallTerm ((r : K) ^ 2) ((v : K) ^ 2)) a b) :
    KillsSymmetric (rayLift n r v a - rayLift n r v b) := by
  induction h using IsHallRelation.elim with
  | collinear x y h =>
    intro p _
    rw [map_mul, map_mul]
    simp only [gen, FreeAlgebra.lift_ι_apply, smul_mul_smul_comm,
      mul_comm (rayScalar n r v (y : ℤ × ℤ)),
      (rayElement_commute (n := n) (r := r) (v := v) x.2 y.2 h).eq, sub_self, map_zero,
      LinearMap.zero_apply]
  | triangle x y z hx he hz =>
    simp only [map_sub, map_mul, map_smul]
    set D := det (x : ℤ × ℤ) y with hD
    have hD0 : D ≠ 0 := he.1
    rcases he.deg_cases hx with ⟨hy, hd⟩ | ⟨hd, hy⟩
    · rw [← hz] at hd
      rcases hD0.lt_or_gt with hneg | hpos
      · have h := (killsSymmetric_lift_triangle (n := n) f hr hv hy hx
          (hz.trans (add_comm _ _)) (d := D.natAbs) (by omega)
          (by rw [show det (y : ℤ × ℤ) x = -D by rw [hD]; simp only [det]; ring]; omega) hd).smul
            (-1)
        rw [Int.sign_eq_neg_one_of_neg hneg, Int.cast_neg, Int.cast_one]
        convert h using 1
        module
      · rw [Int.sign_eq_one_of_pos hpos, Int.cast_one, one_smul]
        exact killsSymmetric_lift_triangle f hr hv hx hy hz (d := D.natAbs) (by omega)
          (by omega) hd
    · intro p _
      rw [← hz] at hd
      rw [lift_hallTerm_primitive f hr hv hd]
      obtain ⟨w, hw⟩ : ∃ w : ℤ × ℤ, (y : ℤ × ℤ) = (-D) • w := by
        have h1 : (D.natAbs : ℤ) ∣ (y : ℤ × ℤ).1 := hy ▸ Int.gcd_dvd_left _ _
        have h2 : (D.natAbs : ℤ) ∣ (y : ℤ × ℤ).2 := hy ▸ Int.gcd_dvd_right _ _
        obtain ⟨a, ha⟩ := Int.natAbs_dvd.1 h1
        obtain ⟨b, hb⟩ := Int.natAbs_dvd.1 h2
        exact ⟨(-a, -b), Prod.ext (by simp [ha]) (by simp [hb])⟩
      have hdet : w.1 * (x : ℤ × ℤ).2 - (x : ℤ × ℤ).1 * w.2 = 1 := by
        refine mul_left_cancel₀ hD0 ?_
        have e : D = (x : ℤ × ℤ).1 * ((-D) • w).2 - (x : ℤ × ℤ).2 * ((-D) • w).1 := by
          rw [← hw]; rfl
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e
        linear_combination -e
      obtain ⟨g, hg⟩ := modularImage_surjective
        (⟨!![w.1, (x : ℤ × ℤ).1; w.2, (x : ℤ × ℤ).2],
          by rw [Matrix.det_fin_two_of]; linear_combination hdet⟩ :
          Matrix.SpecialLinearGroup (Fin 2) ℤ)
      have ex : moveVec (modularImage g) (0, 1) = (x : ℤ × ℤ) := by rw [hg]; simp [moveVec]
      have ey : moveVec (modularImage g) (-D, 0) = (y : ℤ × ℤ) := by
        rw [hw, hg]; ext <;> simp [moveVec, mul_comm]
      have ez : moveVec (modularImage g) (-D, 1) = (z : ℤ × ℤ) := by
        rw [hz, ← ey, ← ex, ← moveVec_add]; simp
      have key := congrArg (scalarTauWord n (r ^ 2) 1 v r g)
        (rayElement_horizontal_bracket (n := n) (r := r) (v := v) (neg_ne_zero.2 hD0))
      rw [map_sub, map_mul, map_mul, map_smul, scalarTauWord_rayElement _ (by simpa using hD0),
        scalarTauWord_rayElement _ (by simp), scalarTauWord_rayElement _ (by simp), ex, ey, ez]
        at key
      simp only [gen, FreeAlgebra.lift_ι_apply, smul_mul_smul_comm,
        mul_comm (rayScalar n r v (y : ℤ × ℤ)), ← smul_sub, key, smul_smul, ← sub_smul]
      refine (congrArg (fun a => scaledRep n (r ^ 2) 1 v a p)
        ((congrArg (fun c : K => c • rayElement n r v (z : ℤ × ℤ)) (sub_eq_zero.2 ?_)).trans
          (zero_smul _ _))).trans (by simp)
      have h1 := inv_pow_sub_pow_ne_zero f hr hv one_pos
      have h2 := inv_pow_sub_pow_ne_zero f hr hv (Int.natAbs_pos.2 hD0)
      have e : ((r ^ (-D) : Kˣ) : K) - ((r ^ (- -D) : Kˣ) : K) =
          ((D.sign : ℤ) : K) * ((r : K)⁻¹ ^ D.natAbs - (r : K) ^ D.natAbs) := by
        obtain ⟨m, hm | hm⟩ := D.eq_nat_or_neg
        · have hs : D.sign = 1 := Int.sign_eq_one_of_pos (by omega)
          rw [hs]
          simp [hm]
        · have hs : D.sign = -1 := Int.sign_eq_neg_one_of_neg (by omega)
          rw [hs]
          simp [hm]
      rw [rayScalar, rayScalar, rayScalar, e, hx, hy, ← hD, hd, hz, rayCharacter_add, pow_one,
        pow_one, Units.val_mul]
      simp only [pow_one] at h1
      generalize (r : K)⁻¹ ^ D.natAbs - (r : K) ^ D.natAbs = Δ at h2 ⊢
      generalize (r : K)⁻¹ - (r : K) = E at h1 ⊢
      field_simp

include f hr hv in
/-- **The representation in `n + 1` variables.** -/
theorem exists_finiteRankRep :
    ∃ Φ : HallAlgebra ((r : K) ^ 2) ((v : K) ^ 2) →ₐ[K] Module.End K (symmetricLaurent K n),
      ∀ x : Index, Φ (HallAlgebra.u _ _ x) =
        rayScalar n r v (x : ℤ × ℤ) • rayOperator n r v (x : ℤ × ℤ) := by
  set φ : FreeAlgebra K Index →ₐ[K] Module.End K (symmetricLaurent K n) :=
    FreeAlgebra.lift K fun x : Index =>
      rayScalar n r v (x : ℤ × ℤ) • rayOperator n r v (x : ℤ × ℤ) with hφ
  have hval : ∀ w (p : symmetricLaurent K n),
      (φ w p : Laurent K n) = scaledRep n (r ^ 2) 1 v (rayLift n r v w) p := fun w => by
    induction w using FreeAlgebra.induction with
    | grade0 c => intro p; simp [Module.algebraMap_end_apply]
    | grade1 x => intro p; simp [hφ, coe_rayOperator]
    | mul a b ha hb =>
      intro p
      rw [map_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, ha, hb]
    | add a b ha hb =>
      intro p
      simp only [map_add, LinearMap.add_apply, Submodule.coe_add, ha, hb]
  have hrel : ∀ ⦃a b⦄, IsHallRelation (hallTerm ((r : K) ^ 2) ((v : K) ^ 2)) a b → φ a = φ b :=
    fun a b h => LinearMap.ext fun p => Subtype.ext <| by
      rw [hval, hval, ← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub]
      exact killsSymmetric_relation f hr hv h _ p.2
  exact ⟨RingQuot.liftAlgHom K ⟨φ, hrel⟩, fun x =>
    (RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _).trans (FreeAlgebra.lift_ι_apply _ x)⟩

end SkeinStructure.Deformation

end
