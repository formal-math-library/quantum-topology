/-
The value of an iterated cabling at a rank.
-/
import Canon.Lemmas.DAHA.TypeA.StableDunkl
import Canon.Lemmas.DAHA.TypeA.Stable.IntegralData
import Canon.Lemmas.SkeinStructure.Deformation.VerticalScalar
import Canon.Lemmas.SkeinStructure.EllipticHall.RankCable
import Canon.Lemmas.SkeinStructure.EllipticHall.RankEvaluation
import Canon.Lemmas.SkeinStructure.EllipticHall.RankIntertwining
import Canon.Lemmas.SkeinStructure.Interface.IteratedJones

/-!
# Cable values and DAHA-Jones values

For projections `ι` of the symmetric functions to `N = n + 1` variables on which the
representations in finite rank act by ray elements, the value at `a = t^N` of an iterated cabling
divided by that of the function cabled is a monomial in `r`, `v`, `v^N` times the quotient of the
values at `(1, t, …, t^(N-1))` of the iterate of the same words and of the function projected,
with exponents that do not depend on `N`.

## Main results

* `SkeinStructure.evalRho_ne_zero_of_isMacdonaldPolynomial`: the Macdonald polynomials have
  non-zero values.
* `SkeinStructure.projection_rayElement`: the projections intertwine ray elements off the vertical
  line.
* `SkeinStructure.eval_cabling`: the comparison of the values.
-/

noncomputable section

namespace SkeinStructure

open MvPolynomial SymmetricFunction EllipticHall EllipticHall.HallAlgebra DAHA.TypeA Deformation

variable {K : Type*} [Field K] {n : ℕ} {r v : Kˣ}

/-- A Macdonald polynomial has a non-zero value at `t^(-ρ)` for independent parameters. -/
theorem evalRho_ne_zero_of_isMacdonaldPolynomial (hgen : IndependentParameters (r ^ 2) v)
    {μ : YoungDiagram} {P : Laurent K n} (hP : IsMacdonaldPolynomial (r ^ 2) v μ P) :
    evalRho v P ≠ 0 := by
  obtain ⟨D, -, hval⟩ := exists_integral_macdonaldData hgen
  rw [hP.unique hgen (D.isMacdonald μ n hP.length_le), D.evalRho_poly hP.length_le, hval,
    Polynomial.eval_mul, Polynomial.eval_C]
  exact mul_ne_zero (Units.ne_zero _)
    (mul_ne_zero (inv_ne_zero (boxNorm_ne_zero hgen μ))
      (boxValue_eval_ne_zero hgen μ hP.length_le))

/-- **Projections intertwine the ray elements**: for a representation of `E^≥` diagonal on the
basis `P` of Macdonald functions and one of the whole algebra by ray elements on a space `W` of
Laurent polynomials, a projection into `W` that takes `P` to joint eigenvectors carries `u_z`,
`z.1 > 0`, to the twisted ray element. -/
theorem projection_rayElement (hr : ∀ k : ℤ, k ≠ 0 → (r ^ 2) ^ k ≠ 1)
    (hv : ∀ k : ℤ, k ≠ 0 → (v ^ 2) ^ k ≠ 1)
    (hα : ∀ i, 0 < i → alpha ((r ^ 2 : Kˣ) : K) ((v ^ 2 : Kˣ) : K) i ≠ 0)
    {ρ : nonnegative ((r ^ 2 : Kˣ) : K) ((v ^ 2 : Kˣ) : K) →ₐ[K]
      Module.End K (MvPolynomial ℕ K)}
    (hρ : IsMacdonaldRepresentation ((r ^ 2 : Kˣ) : K) ((v ^ 2 : Kˣ) : K) ρ)
    (P : Module.Basis YoungDiagram K (MvPolynomial ℕ K))
    (hP : ∀ μ, IsMacdonaldFunction ((r ^ 2 : Kˣ) : K) ((v ^ 2 : Kˣ) : K) μ (P μ))
    (ι : MvPolynomial ℕ K →ₐ[K] Laurent K n)
    (hpow : ι (powerSum K 1) = powerSumVars K n 1)
    (hzero : ∀ μ : YoungDiagram, n + 1 < μ.colLen 0 → ι (P μ) = 0)
    (heig : ∀ μ : YoungDiagram, μ.colLen 0 ≤ n + 1 → ∀ k : ℤ, k ≠ 0 →
      scaledRep n (r ^ 2) 1 v (yLaurent (powerSumVars K n k)) (ι (P μ)) =
        spectralEval (r ^ 2) v μ.rowLen (powerSumVars K n k) • ι (P μ))
    (W : Submodule K (Laurent K n)) (hW : ∀ f, ι f ∈ W)
    (Φ : HallAlgebra ((r ^ 2 : Kˣ) : K) ((v ^ 2 : Kˣ) : K) →ₐ[K] Module.End K W)
    (hΦ : ∀ (x : Index) (f : W), (Φ (u _ _ x) f : Laurent K n) =
      (((r ^ (x : ℤ × ℤ).1 * (r * v ^ n) ^ (x : ℤ × ℤ).2 : Kˣ) : K) /
          ((r : K) ^ (-(deg (x : ℤ × ℤ) : ℤ)) - (r : K) ^ deg (x : ℤ × ℤ))) •
        scaledRep n (r ^ 2) 1 v (rayElement n r v x) (f : Laurent K n))
    (z : Index) (hz : 0 < (z : ℤ × ℤ).1) (f : MvPolynomial ℕ K) :
    ι (ρ (nonnegativeU _ _ z hz.le) f) =
      (((r ^ (z : ℤ × ℤ).1 * (r * v ^ n) ^ (z : ℤ × ℤ).2 : Kˣ) : K) /
          ((r : K) ^ (-(deg (z : ℤ × ℤ) : ℤ)) - (r : K) ^ deg (z : ℤ × ℤ))) •
        scaledRep n (r ^ 2) 1 v (rayElement n r v z) (ι f) := by
  set ι' : MvPolynomial ℕ K →ₗ[K] W := ι.toLinearMap.codRestrict W hW with hι'
  have h := intertwines_u hα ρ Φ ι' ?_ ?_ z hz f
  · exact (congrArg Subtype.val h).symm.trans (hΦ z (ι' f))
  · intro x hx h1 a
    refine Subtype.ext ((hΦ x (ι' a)).trans ?_)
    show _ • scaledRep n (r ^ 2) 1 v (rayElement n r v x) (ι a) = ι (ρ _ a)
    have hq : ((r ^ 2 : Kˣ) : K)⁻¹ - 1 ≠ 0 := fun e => hr 1 one_ne_zero (Units.ext (by
      rw [zpow_one, Units.val_one]
      exact inv_eq_one.1 (sub_eq_zero.1 e)))
    have hh := congrArg ι (hρ.horizontal x hx h1 a)
    rw [map_smul, map_mul, hpow] at hh
    have hd : deg ((1 : ℤ), (0 : ℤ)) = 1 := rfl
    have hr1 : (r : K) * r ≠ 1 := fun e => hr 1 one_ne_zero (Units.ext (by
      rw [zpow_one, Units.val_pow_eq_pow_val, sq, e, Units.val_one]))
    have hc : (r : K) / ((r : K)⁻¹ - r) * (((r : K) ^ 2)⁻¹ - 1) = 1 := by
      have hr0 := r.ne_zero
      field_simp
      exact div_self (sub_ne_zero.2 fun e => hr1 (by rw [← sq, ← e]))
    rw [h1, rayElement_horizontal one_ne_zero, polynomialRep_ofLaurent, ← hh, smul_smul]
    simp only [hd, zpow_zero, mul_one, zpow_one, pow_one, Nat.cast_one, zpow_neg_one,
      Units.val_pow_eq_pow_val, hc, one_smul]
  · intro x hx h0
    obtain ⟨⟨a, k⟩, hx0⟩ := x
    obtain rfl : a = 0 := h0
    have hk : k ≠ 0 := fun e => hx0 (by rw [e]; rfl)
    set e : K := (k.sign : K) / ((((r ^ 2) ^ (-k) : Kˣ) : K) - 1) *
      ((1 - (((v ^ 2) ^ ((n + 1 : ℤ) * k) : Kˣ) : K)) / (1 - (((v ^ 2) ^ k : Kˣ) : K))) with he
    suffices hlin : Φ (u _ _ ⟨(0, k), hx0⟩) ∘ₗ ι' =
        ι' ∘ₗ ρ (nonnegativeU _ _ ⟨(0, k), hx0⟩ hx) + e • ι' from
      ⟨e, fun f => (LinearMap.congr_fun hlin f :)⟩
    refine P.ext fun μ => Subtype.ext ((hΦ _ _).trans ?_)
    show _ • scaledRep n (r ^ 2) 1 v (rayElement n r v (0, k)) (ι (P μ)) =
      ι (ρ _ (P μ)) + _ • ι (P μ)
    rcases le_or_gt (μ.colLen 0) (n + 1) with hn | hn
    · rw [hρ.vertical k _ hx rfl μ _ (hP μ), map_smul, rayElement_vertical hk, heig μ hn k hk,
        smul_smul, ← add_smul]
      congr 1
      rw [he, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
        ← smul_spectralEval_powerSumVars r v hn (hr k hk) (hv k hk)]
      have hd : deg ((0 : ℤ), k) = k.natAbs := by simp [deg]
      simp only [hd, zpow_zero, one_mul, mul_zpow, zpow_mul, zpow_natCast,
        Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, Units.val_mul]
    · rw [hρ.vertical k _ hx rfl μ _ (hP μ), map_smul, hzero μ hn, map_zero, smul_zero, smul_zero,
        smul_zero, add_zero]

variable [CharZero K]

/-- **The value of an iterated cabling at a rank** is the quotient of the values at
`(1, t, …, t^(N-1))` of the iterate of Cherednik's maps times `r^a (r v^n)^b`, where `(a, b)` is
`rankExponent`. -/
theorem eval_cabling (hr : ∀ k : ℕ, 0 < k → (r : K) ^ (2 * k) ≠ 1)
    (hv : ∀ k : ℕ, 0 < k → ((v : K) ^ 2) ^ k ≠ 1)
    {t : K} (hα : ∀ i, 0 < i → alpha ((r ^ 2 : Kˣ) : K) t i ≠ 0)
    (hspan : Submodule.span K {P | ∃ μ, IsMacdonaldFunction ((r ^ 2 : Kˣ) : K) t μ P} = ⊤)
    {ρ : nonnegative ((r ^ 2 : Kˣ) : K) t →ₐ[K] Module.End K (MvPolynomial ℕ K)}
    (hρ : IsMacdonaldRepresentation ((r ^ 2 : Kˣ) : K) t ρ) (xs : List Index) (d : ℕ) :
    ∀ (n : ℕ) (ι : MvPolynomial ℕ K →ₐ[K] Laurent K n),
      (∀ k, 0 < k → ι (powerSum K k) = powerSumVars K n k) →
      (∀ m, ι (X m) = JacobiTrudi.completeHom (fun j : Fin (n + 1) => mon (eps j)) (m + 1)) →
      (∀ (z : Index) (hz : 0 < (z : ℤ × ℤ).1) (f : MvPolynomial ℕ K),
        ι (ρ (nonnegativeU _ t z hz.le) f) =
          (((r ^ (z : ℤ × ℤ).1 * (r * v ^ n) ^ (z : ℤ × ℤ).2 : Kˣ) : K) /
            ((r : K) ^ (-(deg (z : ℤ × ℤ) : ℤ)) - (r : K) ^ deg (z : ℤ × ℤ))) •
          scaledRep n (r ^ 2) 1 v (rayElement n r v z) (ι f)) →
      ∀ (gs : List (FreeGroup (Fin 2))), List.Forall₂ (fun (x : Index) g => 0 < (x : ℤ × ℤ).1 ∧
        (x : ℤ × ℤ) = ((modularImage g).1 0 0, (modularImage g).1 1 0)) xs gs →
      ∀ φ : Index → MvPolynomial ℕ K →ₐ[K] nonnegative ((r ^ 2 : Kˣ) : K) t,
      (∀ x ∈ xs, IsRayMap (fun k => ((r ^ 2 : Kˣ) : K)⁻¹ ^ k - 1) x (φ x)) →
      ∀ f, IsWeightedHomogeneous partWeight f d → evalRho v (ι f) ≠ 0 →
        ι f ∈ degreePart K n d →
        let g := xs.foldr (fun x G => ρ (φ x G) 1) f
        ι g ∈ degreePart K n (((xs.map fun x : Index => (x : ℤ × ℤ).1.toNat).prod * d : ℕ) : ℤ) →
        evalPow v (ι f) ≠ 0 ∧
        (principalSpecialization ((v : K) ^ 2) (Polynomial.X : Polynomial K) f).eval
            (((v : K) ^ 2) ^ (n + 1)) ≠ 0 ∧
          (principalSpecialization ((v : K) ^ 2) (Polynomial.X : Polynomial K) g).eval
              (((v : K) ^ 2) ^ (n + 1)) /
            (principalSpecialization ((v : K) ^ 2) (Polynomial.X : Polynomial K) f).eval
              (((v : K) ^ 2) ^ (n + 1)) =
            ((r ^ (rankExponent d (xs.map Subtype.val)).1 *
              (r * v ^ n) ^ (rankExponent d (xs.map Subtype.val)).2 : Kˣ) : K) *
              (evalPow v (gs.foldr (cableMap n r v) (ι f)) / evalPow v (ι f)) := by
  intro n ι hp hX hu gs hxg φ hφ f hf hne hfd g hgd
  set D : ℕ := (xs.map fun x : Index => (x : ℤ × ℤ).1.toNat).prod * d with hD
  have hq : ((r ^ 2 : Kˣ) : K)⁻¹ - 1 ≠ 0 := fun h => hr 1 one_pos (by
    rw [mul_one, ← Units.val_pow_eq_pow_val]
    exact inv_eq_one.1 (sub_eq_zero.1 h))
  have hxs : ∀ y ∈ xs, 0 ≤ (y : ℤ × ℤ).1 := by
    clear hD hφ hgd g
    induction hxg with
    | nil => simp
    | cons hy _ ih => exact List.forall_mem_cons.2 ⟨hy.1.le, ih⟩
  have hpow : ∀ {F : Laurent K n} {k : ℕ}, F ∈ degreePart K n k →
      evalPow v F = (v : K) ^ (n * k) * evalRho v F := fun {F k} hF => by
    rw [evalRho_eq_smul_evalPow v hF, zpow_neg, Units.val_inv_eq_inv_val, ← Nat.cast_mul,
      zpow_natCast, Units.val_pow_eq_pow_val, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ v.ne_zero), one_mul]
  have hgD := isWeightedHomogeneous_cabling hα hq hspan hρ hxs hφ hf
  rw [principalSpecialization_eval_rank v hv ι hX hf,
    principalSpecialization_eval_rank v hv ι hX hgD, ← hD, ← hpow hfd, ← hpow hgd,
    cabling_rank hr hα hq hspan hρ hp hu hxg hφ hf, map_smul, smul_eq_mul, mul_div_assoc]
  have h0 : evalPow v (ι f) ≠ 0 := by
    rw [hpow hfd]
    exact mul_ne_zero (pow_ne_zero _ v.ne_zero) hne
  exact ⟨h0, h0, rfl⟩

end SkeinStructure
