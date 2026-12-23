/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.EquivariantConstantIso
import Canon.Lemmas.OblomkovRozansky.ClosureCech
import Canon.Lemmas.OblomkovRozansky.FinitenessUnfoldCech
import Canon.Lemmas.OblomkovRozansky.Markov.Projection

/-!
# The degrees of the pieces of a projection

The factorisation of rank `m + 1` beside an exterior dual has on the restricted space the
homology of the closure.  The characters by which the pieces of a projected crossing differ from
its pullback to the row space move the degrees into those of the constant or of the class of the
fibres, or to a degree at the first entry of the torus between the two.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.closurePiece`: the factorisation beside an exterior dual.
* `OblomkovRozansky.scalePower`, `OblomkovRozansky.Markov.negativeTorus`,
  `OblomkovRozansky.Markov.positiveTorus`: the characters.

## Main results

* `OblomkovRozansky.Markov.nonempty_homology_closurePiece`.
* `OblomkovRozansky.Markov.cochainDegree_mul_inv_negativeTorus`,
  `OblomkovRozansky.Markov.cochainDegree_mul_inv_positiveTorus`.
* `OblomkovRozansky.Markov.nonempty_homology_negativePiece`,
  `OblomkovRozansky.Markov.nonempty_homology_positivePiece`,
  `OblomkovRozansky.Markov.subsingleton_homology_middlePiece`.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace
open EquivariantFactorization (tensorObj constantObj ofPotentialEqObj)

namespace OblomkovRozansky

variable {n ℓ : ℕ}

/-! ### Degrees as characters -/

variable (n ℓ) in
/-- The character `(λ, μ) ↦ λ^(-k) μ^(-l)` of the scalars. -/
def scalePower (k l : ℤ) : ScaledTorus n ℓ →* ℂˣ where
  toFun s := s.2.1 ^ (-k) * s.2.2 ^ (-l)
  map_one' := by simp
  map_mul' s t := by
    simp only [Prod.snd_mul, Prod.fst_mul, mul_zpow]
    ac_rfl

theorem twistCharacter_mul (χ χ' : ScaledTorus n ℓ →* ℂˣ) (e e' : ℕ) :
    twistCharacter χ e * twistCharacter χ' e' = twistCharacter (χ * χ') (e + e') :=
  MonoidHom.ext fun x => Units.ext (by simp [twistCharacter, pow_add]; ring)

/-- Moving the degrees is multiplying by a character. -/
theorem cochainDegree_add (q t k l : ℤ) (ε : ZMod 2) (e : ℕ) :
    cochainDegree n ℓ (q + k) (t + l) (ε + e) =
      cochainDegree n ℓ q t ε * twistCharacter (scalePower n ℓ k l) e := by
  refine MonoidHom.ext fun x => ?_
  obtain ⟨⟨τ, a, b⟩, u⟩ := x
  have hq : a ^ (-(q + k)) = a ^ (-q) * a ^ (-k) := by rw [neg_add, zpow_add]
  have ht : b ^ (-1 - (t + l)) = b ^ (-1 - t) * b ^ (-l) := by
    rw [← zpow_add]
    congr 1
    ring
  have hε : ∀ v : ℤˣ, (Units.map (Int.castRingHom ℂ).toMonoidHom v) ^ ((ε + e).val + 1) =
      Units.map (Int.castRingHom ℂ).toMonoidHom v ^ (ε.val + 1) *
        Units.map (Int.castRingHom ℂ).toMonoidHom v ^ e := fun v => by
    rw [← pow_add, ← map_pow, ← map_pow]
    congr 1
    rw [Int.units_pow_eq_pow_mod_two, Int.units_pow_eq_pow_mod_two v (_ + e)]
    congr 1
    rw [ZMod.val_add, ZMod.val_natCast]
    omega
  show a ^ (-(q + k)) * b ^ (-1 - (t + l)) * _ = a ^ (-q) * b ^ (-1 - t) * _ *
    (a ^ (-k) * b ^ (-l) * _)
  rw [hq, ht, hε]
  ac_rfl

namespace Markov

variable {m : ℕ}

/-! ### The characters of the two signs -/

variable (m) in
/-- The character of the top piece of a negative crossing. -/
def negativeTorus : ScaledTorus (m + 2) 1 →* ℂˣ :=
  (classTorus m)⁻¹ * scalePower (m + 2) 1 (2 * m + 4) (m + 1)

variable (m) in
/-- The character of the piece of degree zero of a positive crossing. -/
def positiveTorus : ScaledTorus (m + 2) 1 →* ℂˣ :=
  scalePower (m + 2) 1 (2 * m + 3) 1

/-- A negative crossing moves the degrees into those of the class of the fibres. -/
theorem cochainDegree_mul_inv_negativeTorus (q t : ℤ) (ε : ZMod 2) :
    cochainDegree (m + 2) 1 (q + (2 * m + 3)) t (ε + 1 + (m + 1 : ℕ)) *
        (twistCharacter (negativeTorus m) 1)⁻¹ =
      weightMap m (cochainDegree (m + 1) 1 q t ε) * classShift m := by
  refine MonoidHom.ext fun x => ?_
  rw [MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv_eq_iff_eq_mul, ← MonoidHom.mul_apply,
    weightMap_cochainDegree_mul_classShift, mul_assoc, twistCharacter_mul, negativeTorus,
    show classTorus m * ((classTorus m)⁻¹ * scalePower (m + 2) 1 (2 * m + 4) (m + 1)) =
        scalePower (m + 2) 1 (2 * m + 4) (m + 1) from
      MonoidHom.ext fun s => by simp, zero_add]
  refine congrFun (congrArg DFunLike.coe ?_) x
  refine Eq.trans ?_ (cochainDegree_add _ _ _ _ _ _)
  congr 1
  · ring
  · ring
  · push_cast; ring

/-- A positive crossing moves the degrees into those of the constant. -/
theorem cochainDegree_mul_inv_positiveTorus (q t : ℤ) (ε : ZMod 2) :
    cochainDegree (m + 2) 1 (q + (2 * m + 3)) (t + 1) (ε + (m + 1 : ℕ)) *
        (twistCharacter (positiveTorus m) (m + 1))⁻¹ =
      weightMap m (cochainDegree (m + 1) 1 q t ε) := by
  refine MonoidHom.ext fun x => ?_
  rw [MonoidHom.mul_apply, MonoidHom.inv_apply, mul_inv_eq_iff_eq_mul, ← MonoidHom.mul_apply,
    weightMap_cochainDegree, positiveTorus, cochainDegree_add]

/-- A character of degree `p` at the first entry of the torus moves the degrees of rank `m + 2`
to degree `-p` there. -/
theorem cochainDegree_mul_inv_entryTorus (χ : ScaledTorus (m + 2) 1 →* ℂˣ) {p : ℤ}
    (hχ : ∀ u, χ (entryTorus m u) = u ^ p) (a : ℕ) (q t : ℤ) (ε : ZMod 2) (u : ℂˣ) :
    (cochainDegree (m + 2) 1 q t ε * (twistCharacter χ a)⁻¹) (entryTorus m u, 1) = u ^ (-p) := by
  rw [MonoidHom.mul_apply, MonoidHom.inv_apply, zpow_neg]
  simp [cochainDegree, twistCharacter, hχ]
  simp [entryTorus]

/-! ### The factorisation beside an exterior dual -/

/-- A factorisation beside an exterior dual, on the restricted space. -/
def closurePiece (X : MixedFactorization (configurationSpace (m + 1) 2) (potential (m + 1)))
    (k : ℕ) : MixedFactorization (restrictedSpace (m + 1)) fun _ => 0 :=
  ofPotentialEqObj (fun _ => add_zero _)
    (tensorObj (restrictToClosureObj X) (constantObj (restrictedSpace (m + 1))
      (exteriorDualRep (m + 1) k) (isRationalRep_exteriorDualRep k)))

/-- **Its homology is that of the closure.** -/
theorem nonempty_homology_closurePiece
    (X : MixedFactorization (configurationSpace (m + 1) 2) (potential (m + 1)))
    (k : ℕ) (q t : ℤ) (ε : ZMod 2) :
    Nonempty (((closurePiece X k).cechModule (closureCover (m + 1))).Homology Finset.univ
        (cochainDegree (m + 1) 1 q t ε) ≃ₗ[ℂ]
      ((invariantComplex (restrictToClosureObj X)).tensorExteriorDual k).Hypercohomology q t
        ε) := by
  obtain ⟨e₁⟩ := EquivariantFactorization.nonempty_cechHomology_constantIso
    (ConstantIso.ofPotentialEq
      (tensorObj (restrictToClosureObj X) (constantObj (restrictedSpace (m + 1))
        (exteriorDualRep (m + 1) k) (isRationalRep_exteriorDualRep k)))
      (F' := fun _ => (0 : ℂ)) (fun _ => add_zero _))
    (closureCover (m + 1)) (cochainDegree (m + 1) 1 q t ε)
  obtain ⟨e₂⟩ := nonempty_hypercohomology_tensorExteriorDual_equiv (restrictToClosureObj X) q t ε k
  exact ⟨e₁.trans e₂.symm⟩

/-! ### The pieces on the row space -/

variable (X : MixedFactorization (configurationSpace (m + 1) 2) (potential (m + 1)))
  (k : ℕ) (q t : ℤ) (ε : ZMod 2)

/-- **The top piece of a negative crossing has the homology of the closure.** -/
theorem nonempty_homology_negativePiece :
    Nonempty (((rowPullback (closurePiece X k)).cechModule (rowCover m)).Homology Finset.univ
        (cochainDegree (m + 2) 1 (q + (2 * m + 3)) t (ε + 1 + (m + 1 : ℕ)) *
          (twistCharacter (negativeTorus m) 1)⁻¹) ≃ₗ[ℂ]
      ((invariantComplex (restrictToClosureObj X)).tensorExteriorDual k).Hypercohomology q t
        ε) := by
  rw [cochainDegree_mul_inv_negativeTorus]
  obtain ⟨e₁⟩ := nonempty_projection_class (closurePiece X k) (cochainDegree (m + 1) 1 q t ε)
  obtain ⟨e₂⟩ := nonempty_homology_closurePiece X k q t ε
  exact ⟨e₁.trans e₂⟩

/-- **The piece of degree zero of a positive crossing has the homology of the closure.** -/
theorem nonempty_homology_positivePiece :
    Nonempty (((rowPullback (closurePiece X k)).cechModule (rowCover m)).Homology Finset.univ
        (cochainDegree (m + 2) 1 (q + (2 * m + 3)) (t + 1) (ε + (m + 1 : ℕ)) *
          (twistCharacter (positiveTorus m) (m + 1))⁻¹) ≃ₗ[ℂ]
      ((invariantComplex (restrictToClosureObj X)).tensorExteriorDual k).Hypercohomology q t
        ε) := by
  rw [cochainDegree_mul_inv_positiveTorus]
  obtain ⟨e₁⟩ := nonempty_projection_constant (closurePiece X k) (cochainDegree (m + 1) 1 q t ε)
  obtain ⟨e₂⟩ := nonempty_homology_closurePiece X k q t ε
  exact ⟨e₁.trans e₂⟩

/-- **Strictly between the two there is none**, in every degree. -/
theorem subsingleton_homology_middlePiece (χ : ScaledTorus (m + 2) 1 →* ℂˣ) {p : ℤ}
    (hχ : ∀ u, χ (entryTorus m u) = u ^ p) (hlo : -(m + 2 : ℤ) < p) (hhi : p < 0) (a : ℕ) :
    Subsingleton (((rowPullback (closurePiece X k)).cechModule (rowCover m)).Homology Finset.univ
      (cochainDegree (m + 2) 1 q t ε * (twistCharacter χ a)⁻¹)) := by
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, p = -(j : ℤ) := ⟨(-p).toNat, by omega⟩
  refine subsingleton_projection _ _ (j := j) (by omega) (by omega) fun u => ?_
  rw [cochainDegree_mul_inv_entryTorus χ hχ a q t ε u, neg_neg, zpow_natCast]

end Markov

end OblomkovRozansky
