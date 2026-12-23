/-
The invariants of iterated cables from the specialised representation.
-/
import Canon.Lemmas.Homfly.TorusPlethysm.IdempotentExists
import Canon.Lemmas.Hecke.Seminormal.AdmissibleField
import Canon.Lemmas.SkeinStructure.AnnulusClosure.Hecke
import Canon.Lemmas.SkeinStructure.Deformation.BaseInputs
import Canon.Lemmas.SkeinStructure.Deformation.BoundaryComparison
import Canon.Lemmas.SkeinStructure.Deformation.MacdonaldLimit
import Canon.Lemmas.SkeinStructure.Deformation.PrincipalPowerSum
import Canon.Lemmas.SkeinStructure.Interface.IdempotentClosure
import Canon.Lemmas.SkeinStructure.UnknotEvaluation.SpaceSkein

/-!
# Iterated cables and their deformation

Let the skein of the solid torus carry the symmetric functions through `ι`, and let `ev` take `P_k`
to `(v^(-k) - v^k) / (s^k - s^(-k))`.  Where the parameters `q` and `t` of the representation `ρ`
take the value `s²`, its generators take values which agree with the gluing of the elements of the
torus; so the evaluation of an iterated cable is a monomial times the value of the iterated cabling
by `ρ`.

## Main results

* `SkeinStructure.Deformation.exists_isIdempotentClosure`: the elements `Q_μ` exist.
* `SkeinStructure.Deformation.eval_symmetric`: `ev` on symmetric functions of one degree.
* `SkeinStructure.Deformation.exists_rayFamily`: the specialised operators of all rays.
* `SkeinStructure.Deformation.exists_monomial_eval_foldr`: the evaluation of an iterated cable by
  operators on symmetric functions.
* `SkeinStructure.Deformation.exists_monomial_eval_cable`: the same by the representation `ρ`.
-/

noncomputable section

namespace SkeinStructure.Deformation

open MvPolynomial SymmetricFunction EllipticHall EllipticHall.HallAlgebra Homfly
  Homfly.FramedAnnulus

section Skein

variable {K : Type*} [Field K] {v s : Kˣ}

/-- The elements `Q_μ` exist when `s` is not a root of unity. -/
theorem exists_isIdempotentClosure (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1) (μ : YoungDiagram) :
    ∃ Q, IsIdempotentClosure v s μ Q := by
  classical
  have hadm : HeckeAlgebraB.ContentRep.Admissible (s * s) :=
    HeckeAlgebraB.ContentRep.admissible_of_pow_ne_one _ fun j hj e => hs ((2 * j : ℕ) : ℤ)
      (by omega) (Units.ext (by
        rw [zpow_natCast, Units.val_pow_eq_pow_val, pow_mul, Units.val_one, ← e, Units.val_mul,
          sq]))
  obtain ⟨α, hα⟩ := exists_unit_smul_mul_self (1 : Kˣ) s hadm μ
  let B : List (Fin (μ.cells.card - 1) × Bool) →
      SkeinAlgebra K (↑(1 : Kˣ)⁻¹ : K) ((s : K) - ↑s⁻¹) μ.cells.card := fun w =>
    SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.mk _ (FreeGroup.mk w))
  obtain ⟨f, hf⟩ : ∃ f, aistonMortonElement (1 : Kˣ) s μ = Finsupp.linearCombination K B f := by
    obtain ⟨a, ha⟩ := RingQuot.mkAlgHom_surjective K _ (aistonMortonElement (1 : Kˣ) s μ)
    rw [← ha]
    clear ha
    induction a using MonoidAlgebra.induction_linear with
    | zero => exact ⟨0, by rw [map_zero, map_zero]; rfl⟩
    | add a b ha hb =>
      obtain ⟨f, hf⟩ := ha
      obtain ⟨f', hf'⟩ := hb
      refine ⟨f + f', ?_⟩
      rw [map_add, map_add, ← hf, ← hf']
      rfl
    | single g c =>
      obtain ⟨x, rfl⟩ := Braid.BraidGroup.mk_surjective _ g
      refine ⟨Finsupp.single x.toWord c, ?_⟩
      rw [Finsupp.linearCombination_single, ← mul_one c, ← MonoidAlgebra.smul_single',
        mul_one, map_smul]
      show _ = c • SkeinAlgebra.ofBraid _ _ (Braid.BraidGroup.mk _ (FreeGroup.mk x.toWord))
      rw [FreeGroup.mk_toWord]
      rfl
  rw [Finsupp.linearCombination_apply] at hf
  exact ⟨(α : K)⁻¹ • f.sum fun w c => c • closure _ _ _ w,
    isIdempotentClosure_of _ f α.ne_zero hα hf
      (by rw [smul_smul, mul_inv_cancel₀ α.ne_zero, one_smul])⟩

variable [CharZero K]

/-- A multiplicative evaluation with the values of the unknot at the `P_k` is on the symmetric
functions of degree `d` the monomial `(v s)^(-d)` times the principal specialisation at
`t = s⁻²`, `a = v²`. -/
theorem eval_symmetric (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1)
    {ev : AnnulusAlgebra v s →ₗ[K] K} (hev : IsUnknotEvaluation v s ev)
    (hpow : ∀ k, 0 < k → ev (FramedAnnulus.powerSum v s k) =
      ((v : K)⁻¹ ^ k - (v : K) ^ k) / ((s : K) ^ k - (s : K)⁻¹ ^ k))
    (ι : MvPolynomial ℕ K →ₐ[K] AnnulusAlgebra v s)
    (hι : ∀ k, 0 < k → ι (SymmetricFunction.powerSum K k) = FramedAnnulus.powerSum v s k)
    {f : MvPolynomial ℕ K} {d : ℕ} (hf : IsWeightedHomogeneous partWeight f d) :
    ev (ι f) = (((v * s)⁻¹ ^ d : Kˣ) : K) *
      principalSpecialization ((s : K) ^ 2)⁻¹ ((v : K) ^ 2) f := by
  have ht : ∀ k, 0 < k → ((s : K) ^ 2)⁻¹ ^ k ≠ 1 := fun k hk e =>
    hs ((2 * k : ℕ) : ℤ) (by omega) (Units.ext (by
      rw [zpow_natCast, Units.val_pow_eq_pow_val, pow_mul, Units.val_one,
        ← inv_eq_one, ← inv_pow]
      exact e))
  let evHom : AnnulusAlgebra v s →ₐ[K] K :=
    AlgHom.ofLinearMap ev (UnknotEvaluation.map_one_of_isUnknotEvaluation hev)
      (UnknotEvaluation.map_mul_of_isUnknotEvaluation hev)
  have key : evHom.comp ι = (principalSpecialization ((s : K) ^ 2)⁻¹ ((v : K) ^ 2)).comp
      (degreeTwist ((((v * s)⁻¹ : Kˣ)) : K)) := algHom_ext_powerSum fun k hk => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, degreeTwist_powerSum, map_smul, smul_eq_mul,
      principalSpecialization_powerSum _ _ ht k hk, hι k hk, AlgHom.ofLinearMap_apply,
      hpow k hk]
    have hv0 := pow_ne_zero k v.ne_zero
    have hs0 := pow_ne_zero k s.ne_zero
    simp only [Units.val_inv_eq_inv_val, Units.val_mul, mul_inv, mul_pow, inv_pow, ← pow_mul]
    have hs2 : (s : K) ^ k * (s : K) ^ k ≠ 1 := fun e => hs ((2 * k : ℕ) : ℤ) (by omega)
      (Units.ext (by rw [zpow_natCast, Units.val_pow_eq_pow_val, two_mul, pow_add, Units.val_one]
                     exact e))
    rw [two_mul, pow_add, pow_add]
    field_simp [sub_ne_zero.2 hs2]
  refine (AlgHom.congr_fun key f).trans ?_
  rw [AlgHom.comp_apply, degreeTwist_of_isWeightedHomogeneous _ hf, map_smul, smul_eq_mul,
    Units.val_pow_eq_pow_val]

end Skein

section Rays

variable {R : Type*} [Field R] [CharZero R] {s : Rˣ}

/-- From maps `p_k ↦ (s^(-k) - s^k) U_(k x)` on the primitive vectors of the half plane, maps
taking `p_k` to `W_(k x)`, `W_z = (s^(-d) - s^d) U_z`, for all vectors with positive first
entry. -/
theorem exists_rayFamily {U : ℤ × ℤ → Module.End R (MvPolynomial ℕ R)}
    {ψ : ℤ × ℤ → (MvPolynomial ℕ R →ₐ[R] Module.End R (MvPolynomial ℕ R))}
    (hψ : ∀ x : Index, 0 ≤ (x : ℤ × ℤ).1 → ∀ k : ℕ, 0 < k →
      ψ x (powerSum R k) = qDiff s (-(k : ℤ)) • U ((k : ℤ) • (x : ℤ × ℤ))) :
    ∃ φ : ℤ × ℤ → (MvPolynomial ℕ R →ₐ[R] Module.End R (MvPolynomial ℕ R)),
      ∀ x : ℤ × ℤ, 0 < x.1 → ∀ k : ℕ, 0 < k → φ x (powerSum R k) =
        qDiff s (-(deg ((k : ℤ) * x.1, (k : ℤ) * x.2) : ℤ)) • U ((k : ℤ) * x.1, (k : ℤ) * x.2) := by
  have hD : ∀ d : ℕ, ∃ D : MvPolynomial ℕ R →ₐ[R] MvPolynomial ℕ R,
      ∀ k, 0 < k → D (powerSum R k) = powerSum R (d * k) := fun d => exists_algHom_powerSum _
  choose D hD using hD
  refine ⟨fun x => (ψ (primitivePart x)).comp (D (deg x)), fun x hx k hk => ?_⟩
  have hx0 : x ≠ 0 := fun e => hx.ne' (congrArg Prod.fst e)
  have hd : 0 < deg x := deg_pos hx0
  have hp : 0 ≤ (primitivePart x).1 := Int.ediv_nonneg hx.le (Int.natCast_nonneg _)
  have hdk : deg ((k : ℤ) * x.1, (k : ℤ) * x.2) = deg x * k := by
    simp only [deg, Int.gcd_mul_left, Int.natAbs_natCast, mul_comm k]
  rw [AlgHom.comp_apply, hD _ k hk,
    hψ ⟨primitivePart x, primitivePart_ne_zero hx0⟩ hp _ (Nat.mul_pos hd hk), hdk]
  congr 2
  show ((deg x * k : ℕ) : ℤ) • primitivePart x = _
  rw [Nat.cast_mul, mul_comm, mul_smul, deg_zsmul_primitivePart]
  exact Prod.ext (by simp) (by simp)

/-- **The evaluation of an iterated cable** is, up to a monomial which depends on the vectors and on
the degree alone, the principal specialisation at `t = s⁻²`, `a = v²` of the iterated cabling by
maps `p_k ↦ c^k (s^(-k) - s^k) U_(k x)`, `c` a power of `s`, where the operators `U` have the
relations of the triangles and the values on the two lines of the representation of Macdonald
operators. -/
theorem exists_monomial_eval_foldr {v : Rˣ} (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1)
    {U : ℤ × ℤ → Module.End R (MvPolynomial ℕ R)}
    (htri : ∀ x y, deg x = 1 → IsEmptyTriangle x y → 0 ≤ x.1 → 0 ≤ y.1 →
      U y * U x - U x * U y = ((Int.sign (EllipticHall.det x y) : R) *
        QuantumGroup.qInt s (deg (x + y) : ℤ) ^ 2) • U (x + y))
    (hU10 : ∀ a, (((s : R) ^ 2)⁻¹ - 1) • U (1, 0) a = SymmetricFunction.powerSum R 1 * a)
    (hU0 : ∀ k : ℤ, k ≠ 0 → ∀ μ, U (0, k) (schur R μ) =
      verticalEigenvalue ((s : R) ^ 2) ((s : R) ^ 2) μ k • schur R μ)
    (ι : MvPolynomial ℕ R →ₐ[R] AnnulusAlgebra v s)
    (hι : ∀ k, 0 < k → ι (SymmetricFunction.powerSum R k) = FramedAnnulus.powerSum v s k)
    (hschur : ∀ μ : YoungDiagram, IsIdempotentClosure v s μ (ι (schur R μ)))
    (T : ℤ × ℤ → TorusAlgebra v s)
    (hT : ∀ x Q, TorusAlgebra.IsSlopePowerSum v s x Q → Q = T x)
    (hbracket : ∀ x y, SatisfiesBracket s T x y)
    {ev : AnnulusAlgebra v s →ₗ[R] R} (hev : IsUnknotEvaluation v s ev)
    (hpow : ∀ k, 0 < k → ev (FramedAnnulus.powerSum v s k) =
      ((v : R)⁻¹ ^ k - (v : R) ^ k) / ((s : R) ^ k - (s : R)⁻¹ ^ k))
    {ψ : ℤ × ℤ → (MvPolynomial ℕ R →ₐ[R] Module.End R (MvPolynomial ℕ R))} {e : ℤ × ℤ → ℤ}
    (hψ : ∀ x : ℤ × ℤ, x ≠ 0 → 0 ≤ x.1 → ∀ k : ℕ, 0 < k → ψ x (powerSum R k) =
      (((s ^ e x : Rˣ) : R) ^ k * qDiff s (-(k : ℤ))) • U ((k : ℤ) • x))
    {xs : List (ℤ × ℤ)} (hxs : ∀ x ∈ xs, 0 < x.1 ∧ deg x = 1) (d : ℕ) :
    ∃ a b : ℤ, ∀ f, IsWeightedHomogeneous partWeight f d →
      IsWeightedHomogeneous partWeight (xs.foldr (fun x h => ψ x h 1) f)
        ((xs.map fun x : ℤ × ℤ => x.1.toNat).prod * d) ∧
      ∀ γs : List (Matrix.SpecialLinearGroup (Fin 2) ℤ), γs.map (fun γ => (γ 0 0, γ 1 0)) = xs →
        ((s ^ a * v ^ b : Rˣ) : R) * principalSpecialization ((s : R) ^ 2)⁻¹ ((v : R) ^ 2)
            (xs.foldr (fun x h => ψ x h 1) f) =
          ev (γs.foldr (fun γ F => cableMap v s γ F) (ι f)) := by
  -- the family with the bracket and its rays
  obtain ⟨φ, hφ⟩ := exists_rayFamily (s := s) (U := U)
    (ψ := fun x => (ψ x).comp (degreeTwist ((s ^ e x : Rˣ) : R)⁻¹)) fun x hx k hk => by
      rw [AlgHom.comp_apply, degreeTwist_powerSum, map_smul, hψ x x.2 hx k hk, smul_smul,
        ← mul_assoc, ← mul_pow, inv_mul_cancel₀ (Units.ne_zero _), one_pow, one_mul]
  set W : ℤ × ℤ → Module.End R (MvPolynomial ℕ R) := fun z => qDiff s (-(deg z : ℤ)) • U z
    with hW
  have hbr : ∀ x y, deg x = 1 → IsEmptyTriangle x y → 0 ≤ x.1 → 0 ≤ y.1 →
      SatisfiesBracket s W x y := fun x y hx he hx0 hy0 =>
    satisfiesBracket_of_triangle s hx he (htri x y hx he hx0 hy0)
  have hW10 : W (1, 0) = qDiff s (-1) • U (1, 0) := by simp [hW, deg]
  have hW0 : ∀ k : ℤ, W (0, k) = qDiff s (-(k.natAbs : ℤ)) • U (0, k) := fun k => by
    simp [hW, deg]
  have hd10 : RaisesDegree (W (1, 0)) 1 := by
    rw [hW10]
    exact (raisesDegree_one_zero hs hU10).smul _
  have hd0 : ∀ k : ℤ, k ≠ 0 → RaisesDegree (W (0, k)) 0 := fun k hk => by
    rw [hW0]
    exact (raisesDegree_zero_left (hU0 k hk)).smul _
  have hφdeg : ∀ x : ℤ × ℤ, 0 < x.1 → ∀ k : ℕ, 0 < k →
      RaisesDegree (φ x (SymmetricFunction.powerSum R k)) (k * x.1.toNat) := fun x hx k hk => by
    rw [hφ x hx k hk]
    exact raisesDegree_of_bracket_mul hs hbr hd10 hd0 hx hk
  have hpos : ∀ x ∈ xs, 0 < x.1 := fun x hx => (hxs x hx).1
  obtain ⟨N, hN⟩ := exists_foldr_eq_zpow_smul hφdeg (ψ := ψ) (e := e) (fun x hx => by
    refine ⟨hpos x hx, fun k hk => ?_⟩
    have hdk : deg ((k : ℤ) * x.1, (k : ℤ) * x.2) = k := by
      simp only [deg, Int.gcd_mul_left, Int.natAbs_natCast]
      rw [show Int.gcd x.1 x.2 = 1 from (hxs x hx).2, mul_one]
    rw [hψ x (fun h => (hpos x hx).ne' (congrArg Prod.fst h)) (hpos x hx).le k hk,
      hφ _ (hpos x hx) k hk, hdk, smul_smul]
    rfl) d
  obtain ⟨clo, hclo, -, -⟩ := AnnulusClosure.exists_closureMap (v := v) (s := s)
  set E := cableExponent d xs
  set D : ℕ := (xs.map fun x : ℤ × ℤ => x.1.toNat).prod * d
  refine ⟨-E.1 - D - N, E.2 - D, fun f hf => ?_⟩
  have hhom := isWeightedHomogeneous_foldr hφdeg hpos hf
  rw [hN f hf]
  refine ⟨(weightedHomogeneousSubmodule R partWeight D).smul_mem _ hhom, fun γs hγs => ?_⟩
  rw [foldr_cableMap_eq hs T hT hbracket ι hι hbr (l := s⁻¹) (m := v)
    (fun a => by rw [hW10]; exact boundaryAction_one_zero ι hι hT hs hU10 a)
    (fun k hk => by
      rw [hW0]
      exact exists_boundaryAction_zero_left ι hι hT hs clo hclo hschur hbracket htri hU10 hU0 hk)
    hd10 hd0 φ hφ γs (fun γ hγ => hpos (γ 0 0, γ 1 0) (hγs ▸
      (List.mem_map_of_mem hγ : (γ 0 0, γ 1 0) ∈ γs.map fun γ => (γ 0 0, γ 1 0)))) hf, hγs,
    map_smul, map_smul, eval_symmetric hs hev hpow ι hι hhom, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← mul_assoc, ← Units.val_mul, ← Units.val_mul]
  congr 2
  show _ = s⁻¹ ^ E.1 * v ^ E.2 * (v * s)⁻¹ ^ D
  rw [zpow_sub s _ N, mul_right_comm, inv_mul_cancel_right, ← zpow_natCast (v * s)⁻¹, mul_inv_rev,
    mul_zpow, inv_zpow', inv_zpow', inv_zpow', sub_eq_add_neg, sub_eq_add_neg, zpow_add, zpow_add,
    mul_mul_mul_comm]

end Rays

variable {A R L : Type*} [CommRing A] [Field R] [CharZero R] [Field L] [CharZero L] [Algebra A L]
  [IsFractionRing A L] {g : A →+* R}

/-- **The evaluation of an iterated cable**: where `q` and `t` take the value `s²` and `u` the
value `v²`, the principal specialisation of a cabling of `f` by `ρ` takes as value, up to a
monomial in `s` and `v` which depends on the vectors and the degree alone, the evaluation of the
iterated cable coloured by the value of `f`. -/
theorem exists_monomial_eval_cable {s v : Rˣ} {q t u : L}
    (hq : SpecializesTo g q ((s : R) ^ 2)) (ht : SpecializesTo g t ((s : R) ^ 2))
    (hu : SpecializesTo g u ((v : R) ^ 2)) (hs : ∀ n : ℤ, n ≠ 0 → s ^ n ≠ 1)
    (hα : ∀ i, 0 < i → alpha q t i ≠ 0)
    {ρ : nonnegative q t →ₐ[L] Module.End L (MvPolynomial ℕ L)}
    (hρ : IsMacdonaldRepresentation q t ρ) {c : ℕ → L} {e : ℤ}
    (hc : ∀ k : ℕ, 0 < k → SpecializesTo g (c k) (((s ^ e : Rˣ) : R) ^ k * qDiff s (-(k : ℤ))))
    (ι : MvPolynomial ℕ R →ₐ[R] AnnulusAlgebra v s)
    (hι : ∀ k, 0 < k → ι (SymmetricFunction.powerSum R k) = FramedAnnulus.powerSum v s k)
    (hschur : ∀ μ : YoungDiagram, IsIdempotentClosure v s μ (ι (schur R μ)))
    (T : ℤ × ℤ → TorusAlgebra v s)
    (hT : ∀ x Q, TorusAlgebra.IsSlopePowerSum v s x Q → Q = T x)
    (hbracket : ∀ x y, SatisfiesBracket s T x y)
    {ev : AnnulusAlgebra v s →ₗ[R] R} (hev : IsUnknotEvaluation v s ev)
    (hpow : ∀ k, 0 < k → ev (FramedAnnulus.powerSum v s k) =
      ((v : R)⁻¹ ^ k - (v : R) ^ k) / ((s : R) ^ k - (s : R)⁻¹ ^ k))
    (xs : List Index) (hxs : ∀ x ∈ xs, 0 < (x : ℤ × ℤ).1 ∧ deg (x : ℤ × ℤ) = 1) (d : ℕ) :
    ∃ a b : ℤ, ∀ φ : Index → MvPolynomial ℕ L →ₐ[L] nonnegative q t,
      (∀ x ∈ xs, IsRayMap c x (φ x)) → ∀ f f', IsWeightedHomogeneous partWeight f' d →
      PolySpecializesTo g f f' → ∃ r : R, SpecializesTo g
        (principalSpecialization t⁻¹ u (xs.foldr (fun x G => ρ (φ x G) 1) f)) r ∧
        ∀ γs : List (Matrix.SpecialLinearGroup (Fin 2) ℤ),
          γs.map (fun γ => (γ 0 0, γ 1 0)) = xs.map Subtype.val →
          ((s ^ a * v ^ b : Rˣ) : R) * r =
            ev (γs.foldr (fun γ F => cableMap v s γ F) (ι f')) := by
  obtain ⟨U, hU, hU10, hU0⟩ := exists_specialisedRepresentation hq ht hs hα hρ
  obtain ⟨ψ, hψ⟩ := exists_specialisedRayMap hq hs hc hU
  obtain ⟨a, b, hab⟩ := exists_monomial_eval_foldr hs
    (fun x y hx he hx0 hy0 =>
      specialisedFamily_triangle (x := x) (y := y) hq ht hs (hα 1 one_pos) hU hx he hx0 hy0)
    hU10 hU0 ι hι hschur T hT hbracket hev hpow (ψ := ψ) (e := fun _ => e)
    (fun x hx hx0 => (hψ ⟨x, hx⟩ hx0).1) (xs := xs.map Subtype.val)
    (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact hxs y hy) d
  refine ⟨a, b, fun φ hφ f f' hf' hff' => ⟨_, (polySpecializesTo_cabling
    (fun x hx => (hψ x (hxs x hx).1.le).2) hφ hff').principalSpecialization
      (ht.inv (pow_ne_zero _ s.ne_zero)) hu fun k hk e => ?_, (hab f' hf').2⟩⟩
  exact hs ((2 * k : ℕ) : ℤ) (by omega) (Units.ext (by
    rw [zpow_natCast, Units.val_pow_eq_pow_val, pow_mul, Units.val_one, ← inv_eq_one, ← inv_pow]
    exact e))

end SkeinStructure.Deformation

end
