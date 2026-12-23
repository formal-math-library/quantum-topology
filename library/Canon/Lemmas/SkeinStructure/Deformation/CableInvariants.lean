/-
The deformed invariants of iterated cables from the skein inputs.
-/
import Canon.Lemmas.SkeinStructure.AnnulusClosure.Hecke
import Canon.Lemmas.SkeinStructure.Deformation.Assembly
import Canon.Lemmas.SkeinStructure.Deformation.DiagonalSpecialisation
import Canon.Lemmas.SkeinStructure.Deformation.MacdonaldExists
import Canon.Lemmas.SkeinStructure.SolidTorus.IdempotentUnique

/-!
# The deformed invariants of iterated cables

Given the evaluation at the unknot with its values at the `P_k`, the bracket of the elements
`P_x` of the torus and the symmetric functions in the skein of the solid torus, the invariants of
the iterated cables of the unknot have their deformation by the elliptic Hall algebra.

## Main results

* `SkeinStructure.Deformation.exists_deformation_of_skein`: the deformation from these inputs.
-/

noncomputable section

namespace SkeinStructure.Deformation

open MvPolynomial SymmetricFunction EllipticHall EllipticHall.HallAlgebra Homfly
  Homfly.FramedAnnulus

variable {R L : Type*} [Field R] [Field L]
  [Algebra (MvPolynomial (Fin 2) ℚ) R] [IsFractionRing (MvPolynomial (Fin 2) ℚ) R]
  [Algebra (MvPolynomial (Fin 3) ℚ) L] [IsFractionRing (MvPolynomial (Fin 3) ℚ) L]

/-- **The deformation of the invariants of iterated cables** from the evaluation at the unknot,
the bracket of the torus and the symmetric functions of the solid torus. -/
theorem exists_deformation_of_skein
    (s v : Rˣ) (hs : (s : R) = algebraMap (MvPolynomial (Fin 2) ℚ) R (X 0))
    (hv : (v : R) = algebraMap (MvPolynomial (Fin 2) ℚ) R (X 1))
    (σ σ' w : Lˣ) (hσ : (σ : L) = algebraMap (MvPolynomial (Fin 3) ℚ) L (X 0))
    (hσ' : (σ' : L) = algebraMap (MvPolynomial (Fin 3) ℚ) L (X 1))
    (hw : (w : L) = algebraMap (MvPolynomial (Fin 3) ℚ) L (X 2))
    (hev : ∃! ev, IsUnknotEvaluation v s ev)
    (hpow : ∀ ev, IsUnknotEvaluation v s ev → ∀ k, 0 < k →
      ev (FramedAnnulus.powerSum v s k) =
        ((v : R)⁻¹ ^ k - (v : R) ^ k) / ((s : R) ^ k - (s : R)⁻¹ ^ k))
    (ι : MvPolynomial ℕ R →ₐ[R] AnnulusAlgebra v s)
    (hι : ∀ k, 0 < k → ι (SymmetricFunction.powerSum R k) = FramedAnnulus.powerSum v s k)
    (hschur : ∀ μ : YoungDiagram, IsIdempotentClosure v s μ (ι (schur R μ)))
    (T : ℤ × ℤ → TorusAlgebra v s)
    (hT : ∀ x Q, TorusAlgebra.IsSlopePowerSum v s x Q → Q = T x)
    (hbracket : ∀ x y, SatisfiesBracket s T x y) :
    let q : L := (σ : L) ^ 2
    let t : L := (σ' : L) ^ 2
    let c : ℕ → L := fun k => (σ : L)⁻¹ ^ k - (σ : L) ^ k
    let ε : MvPolynomial ℕ L →ₐ[L] L := principalSpecialization t⁻¹ ((w : L) ^ 2)
    let atS : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ := aeval ![X 0, X 0, X 1]
    (∃! ev, IsUnknotEvaluation v s ev) ∧
    (∀ μ : YoungDiagram, ∃ Q, IsIdempotentClosure v s μ Q) ∧
    (∀ x : {x : ℤ × ℤ // x ≠ 0}, 0 < (x : ℤ × ℤ).1 → Int.gcd (x : ℤ × ℤ).1 (x : ℤ × ℤ).2 = 1 →
      ∃! φ : MvPolynomial ℕ L →ₐ[L] nonnegative q t, IsRayMap c x φ) ∧
    (∃! ρ, IsMacdonaldRepresentation q t ρ) ∧
    ∀ ρ, IsMacdonaldRepresentation q t ρ → ∀ ev, IsUnknotEvaluation v s ev →
    ∀ xs : List {x : ℤ × ℤ // x ≠ 0},
      (∀ x ∈ xs, 0 < (x : ℤ × ℤ).1 ∧ Int.gcd (x : ℤ × ℤ).1 (x : ℤ × ℤ).2 = 1) →
      ∀ d : ℕ, ∃ a b : ℤ, ∀ μ : YoungDiagram, μ.cells.card = d →
        ∀ φ : {x : ℤ × ℤ // x ≠ 0} → MvPolynomial ℕ L →ₐ[L] nonnegative q t,
          (∀ x ∈ xs, IsRayMap c x (φ x)) →
          let G := xs.foldr (fun x G => ρ (φ x G) 1) (schur L μ)
          ∃ P D : MvPolynomial (Fin 3) ℚ, atS D ≠ 0 ∧
            ε G * algebraMap _ L D = algebraMap _ L P ∧
            ∀ Q, IsIdempotentClosure v s μ Q →
            ∀ γs : List (Matrix.SpecialLinearGroup (Fin 2) ℤ),
              γs.map (fun γ => (γ 0 0, γ 1 0)) = xs.map Subtype.val →
              ((s ^ a * v ^ b : Rˣ) : R) * (algebraMap _ R (atS P) / algebraMap _ R (atS D)) =
                ev (γs.foldr (fun γ F => cableMap v s γ F) Q) := by
  intro q t c ε atS
  have : CharZero R := charZero_of_algebra_mvPolynomial R
  have : CharZero L := charZero_of_injective_ringHom
    (f := (algebraMap (MvPolynomial (Fin 3) ℚ) L).comp (algebraMap ℚ (MvPolynomial (Fin 3) ℚ)))
    (RingHom.injective _)
  obtain ⟨f, hf, hf'⟩ := Macdonald.exists_ringHom_of_three (L := L)
  rw [← hσ] at hf
  rw [← hσ'] at hf'
  have hα : ∀ i, 0 < i → alpha q t i ≠ 0 := fun i hi => alpha_ne_zero f hf hf' hi
  have hq : q⁻¹ - 1 ≠ 0 := sub_ne_zero.2 fun e =>
    (zpow_sq_ne_one f hf hf' one_ne_zero).1 (Units.ext (by
      rw [zpow_one, Units.val_pow_eq_pow_val, Units.val_one]
      exact inv_eq_one.1 e))
  have hspan : Submodule.span L {P | ∃ μ, IsMacdonaldFunction q t μ P} = ⊤ :=
    Macdonald.span_isMacdonaldFunction (Macdonald.independentParameters_of_ringHom f hf hf')
  have hsord : ∀ n : ℤ, n ≠ 0 → (s ^ n : Rˣ) ≠ 1 := fun n hn => zpow_parameter_ne_one hs hn
  obtain ⟨τ, hτ, -, -⟩ := AnnulusClosure.exists_closureMap (v := v) (s := s)
  refine ⟨hev, exists_isIdempotentClosure hsord,
    fun x hx _ => existsUnique_isRayMap (not_root_of_alpha_ne_zero q t hα) c x hx.le, ?_, ?_⟩
  · obtain ⟨ρ, hρ⟩ := exists_isMacdonaldRepresentation f hf hf'
    exact ⟨ρ, hρ, fun ρ' hρ' => isMacdonaldRepresentation_unique hα hq hspan hρ' hρ⟩
  intro ρ hρ ev hev' xs hxs d
  obtain ⟨hspσ, hspσ', hspw⟩ := specializesTo_diagonalEval s v σ σ' w hs hv hσ hσ' hw
  obtain ⟨a, b, hab⟩ := exists_monomial_eval_cable (hspσ.pow 2) (hspσ'.pow 2) (hspw.pow 2) hsord hα
    hρ (c := c) (e := 0) (fun k _ => by
      simpa [c, qDiff] using ((hspσ.inv s.ne_zero).pow k).sub (hspσ.pow k))
    ι hι hschur T hT hbracket hev' (hpow ev hev') xs hxs d
  refine ⟨a, b, fun μ hμ φ hφ => ?_⟩
  obtain ⟨r, hr, hval⟩ := hab φ hφ _ _ (hμ ▸ isWeightedHomogeneous_schur R μ)
    (polySpecializesTo_schur μ)
  obtain ⟨P, D, hD, hPD, rfl⟩ := exists_fraction_of_specializesTo hr
  refine ⟨P, D, hD, hPD, fun Q hQ γs hγs => ?_⟩
  rw [isIdempotentClosure_unique (τ _) (hτ _) hQ (hschur μ)]
  exact hval γs hγs

end SkeinStructure.Deformation

end
