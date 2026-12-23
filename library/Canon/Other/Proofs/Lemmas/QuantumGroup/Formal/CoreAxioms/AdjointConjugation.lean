import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.RootComulFirst
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Braiding

/-!
# Conjugations by the R-matrix as adjoint actions

With `R = ∑ a ⊗ b` conjugation takes `u ⊗ 1` to `R (u ⊗ 1) R⁻¹ = ∑ (a ▷ u) ⊗ b` by the hexagon
`(Δ ⊗ id) R = R₁₃ R₂₃` and `(S ⊗ id) R = R⁻¹`, and with `R⁻¹ = ∑ ā ⊗ b̄` it takes `1 ⊗ u` to
`R⁻¹ (1 ⊗ u) R = ∑ ā ⊗ (b̄ ▷ u)`.

## Main definitions

* `Canon.FormalQuantumGroup.adjointFirst`, `adjointSecond`: the square acting on itself adjointly
  in one leg and from the left in the other.

## Main statements

* `Canon.FormalQuantumGroup.adjointFirst_of_straight`: conjugation by an element with straight
  comultiplication.
* `Canon.FormalQuantumGroup.adjointFirst_rMatrix`, `adjointSecond_rMatrix_inv`: the conjugations.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*} [Fintype I] [DecidableEq I]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w) {M N : ℕ}

/-- An action restricted along a placing is the action along the composed legs. -/
theorem legAction_rootPlace {l : ℕ} {σ : Fin N → Fin M} {side : Fin N → Bool}
    (hinj : ∀ i j, i ≠ j → σ i ≠ σ j ∨ side i ≠ side j) (τ : Fin l ↪ Fin N)
    (W : RootPower D.a d l) :
    legAction h hinj (rootPlace D.a d τ W) =
      legAction h (σ := σ ∘ τ) (side := side ∘ τ)
        (fun _ _ hij ↦ hinj _ _ (τ.injective.ne hij)) W := by
  refine DFunLike.congr_fun (rootPower_actionHom_ext
    (φ := (legAction h hinj).comp (rootPlace D.a d τ))
    (ψ := legAction h (σ := σ ∘ τ) (side := side ∘ τ)
      fun _ _ hij ↦ hinj _ _ (τ.injective.ne hij)) fun i x ↦ LinearMap.ext fun z ↦ ?_) W
  rw [AlgHom.comp_apply, rootPlace_rootLeg]
  cases hi : side (τ i)
  · rw [legAction_rootLeg_left h _ hi, legAction_rootLeg_left h _ (i := i) hi]
    rfl
  · obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon) x
    change legAction h hinj (rootLeg D.a d (τ i) (FormalQuantumGroup.mk D.a d u)) z =
      legAction h _ (rootLeg D.a d i (FormalQuantumGroup.mk D.a d u)) z
    rw [legAction_rootLeg_right h _ hi, legAction_rootLeg_right h _ (i := i) hi]
    rfl

/-- The action by left multiplication in the same legs is left multiplication. -/
theorem legAction_left {σ : Fin N ↪ Fin M} (W : RootPower D.a d N) (z : RootPower D.a d M) :
    legAction h (σ := σ) (side := fun _ ↦ false) (fun _ _ hij ↦ Or.inl (σ.injective.ne hij)) W z =
      rootPlace D.a d σ W * z := by
  refine LinearMap.congr_fun (DFunLike.congr_fun (rootPower_actionHom_ext
    (φ := legAction h (σ := σ) (side := fun _ ↦ false)
      fun _ _ hij ↦ Or.inl (σ.injective.ne hij))
    (ψ := (Algebra.lmul (PowerSeries k) (RootPower D.a d M)).comp (rootPlace D.a d σ))
    fun i x ↦ LinearMap.ext fun z ↦ ?_) W) z
  rw [legAction_rootLeg_left h _ (i := i) rfl, AlgHom.comp_apply, rootPlace_rootLeg]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- The legs of the cube of the action adjoint in the first leg of the square. -/
theorem adjointFirst_injective : ∀ i j : Fin 3, i ≠ j → (![0, 0, 1] : Fin 3 → Fin 2) i ≠
    (![0, 0, 1] : Fin 3 → Fin 2) j ∨ ![false, true, false] i ≠ ![false, true, false] j := by
  decide

omit [Fintype I] [DecidableEq I] in
/-- The legs of the cube of the action adjoint in the second leg of the square. -/
theorem adjointSecond_injective : ∀ i j : Fin 3, i ≠ j → (![0, 1, 1] : Fin 3 → Fin 2) i ≠
    (![0, 1, 1] : Fin 3 → Fin 2) j ∨ ![false, false, true] i ≠ ![false, false, true] j := by
  decide

/-- The square acting on itself by `(x ⊗ y) (u ⊗ v) = (x ▷ u) ⊗ y v`. -/
def adjointFirst :
    RootPower D.a d 2 →ₐ[PowerSeries k] Module.End (PowerSeries k) (RootPower D.a d 2) :=
  (legAction h adjointFirst_injective).comp h.rootComulFirst

/-- The square acting on itself by `(x ⊗ y) (u ⊗ v) = x u ⊗ (y ▷ v)`. -/
def adjointSecond :
    RootPower D.a d 2 →ₐ[PowerSeries k] Module.End (PowerSeries k) (RootPower D.a d 2) :=
  (legAction h adjointSecond_injective).comp h.rootComulSecond

/-- A first leg acts adjointly. -/
theorem adjointFirst_zero (x y v : RootPower D.a d 1) :
    adjointFirst h (rootPlace D.a d (singleLeg 0) x)
        (rootPlace D.a d (singleLeg 0) y * rootPlace D.a d (singleLeg 1) v) =
      rootPlace D.a d (singleLeg 0) (sandwichLeg h (0 : Fin 1) (h.rootComul x) y) *
        rootPlace D.a d (singleLeg 1) v := by
  rw [adjointFirst, AlgHom.comp_apply, rootComulFirst_singleLeg_zero, legAction_rootPlace,
    ← sandwichLeg_zero_pair, sandwichLeg]
  congr 3 <;> funext i <;> fin_cases i <;> rfl

/-- A second leg multiplies from the left. -/
theorem adjointFirst_one (x : RootPower D.a d 1) (z : RootPower D.a d 2) :
    adjointFirst h (rootPlace D.a d (singleLeg 1) x) z = rootPlace D.a d (singleLeg 1) x * z := by
  rw [adjointFirst, AlgHom.comp_apply, rootComulFirst_singleLeg_one,
    legAction_singleLeg_left h _ (i := (2 : Fin 3)) rfl]
  rfl

/-- A first leg multiplies from the left. -/
theorem adjointSecond_zero (x : RootPower D.a d 1) (z : RootPower D.a d 2) :
    adjointSecond h (rootPlace D.a d (singleLeg 0) x) z = rootPlace D.a d (singleLeg 0) x * z := by
  rw [adjointSecond, AlgHom.comp_apply, rootComulSecond_singleLeg_zero,
    legAction_singleLeg_left h _ (i := (0 : Fin 3)) rfl]
  rfl

/-- A second leg acts adjointly. -/
theorem adjointSecond_one (x u y : RootPower D.a d 1) :
    adjointSecond h (rootPlace D.a d (singleLeg 1) x)
        (rootPlace D.a d (singleLeg 0) u * rootPlace D.a d (singleLeg 1) y) =
      rootPlace D.a d (singleLeg 0) u *
        rootPlace D.a d (singleLeg 1) (sandwichLeg h (0 : Fin 1) (h.rootComul x) y) := by
  rw [adjointSecond, AlgHom.comp_apply, rootComulSecond_singleLeg_one, legAction_rootPlace]
  refine LinearMap.congr_fun (linearMap_ext_pair
    (F := (legAction h _).toLinearMap.flip
      (rootPlace D.a d (singleLeg (0 : Fin 2)) u * rootPlace D.a d (singleLeg 1) y))
    (G := LinearMap.mulLeft (PowerSeries k) (rootPlace D.a d (singleLeg (0 : Fin 2)) u) ∘ₗ
      (rootPlace D.a d (singleLeg (1 : Fin 2))).toLinearMap ∘ₗ
        (sandwichLeg h (0 : Fin 1)).toLinearMap.flip y) fun p q ↦ ?_) (h.rootComul x)
  simp only [LinearMap.flip_apply, AlgHom.toLinearMap_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, sandwichLeg_pair, rootPlace_singleLeg_zero]
  rw [map_mul (legAction h _), Module.End.mul_apply, legAction_singleLeg_left h _
    (i := (0 : Fin 2)) rfl,
    legAction_singleLeg_right h _ (i := (1 : Fin 2)) rfl]
  change rootPlace D.a d (singleLeg (1 : Fin 2)) p *
    (rootPlace D.a d (singleLeg 0) u * rootPlace D.a d (singleLeg 1) y *
      rootPlace D.a d (singleLeg 1) (rootAntipode h q)) = _
  rw [map_mul, map_mul, mul_assoc (rootPlace D.a d (singleLeg (0 : Fin 2)) u), ← mul_assoc,
    (commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide) p u).eq, mul_assoc]

/-- An element of the square with straight comultiplication conjugates the first leg by the
adjoint action of its first leg. -/
theorem adjointFirst_of_straight (P : (RootPower D.a d 2)ˣ)
    (hΔ : h.rootComulFirst (P : RootPower D.a d 2) =
      rootPlace D.a d (pairLeg (show (0 : Fin 3) ≠ 2 by decide)) P *
        rootPlace D.a d (pairLeg (show (1 : Fin 3) ≠ 2 by decide)) P)
    (hS : rootAntipodeFirst h (P : RootPower D.a d 2) = ↑P⁻¹) (u : RootPower D.a d 1) :
    adjointFirst h (P : RootPower D.a d 2) (rootPlace D.a d (singleLeg 0) u) =
      (P : RootPower D.a d 2) * rootPlace D.a d (singleLeg 0) u *
        (↑P⁻¹ : RootPower D.a d 2) := by
  have hright : ∀ W : RootPower D.a d 2,
      legAction h adjointFirst_injective
          (rootPlace D.a d (pairLeg (show (1 : Fin 3) ≠ 2 by decide)) W)
          (rootPlace D.a d (singleLeg 0) u) =
        rootPlace D.a d (singleLeg 0) u * rootAntipodeFirst h W := fun W ↦ by
    rw [legAction_rootPlace]
    refine LinearMap.congr_fun (linearMap_ext_pair
      (F := (legAction h _).toLinearMap.flip (rootPlace D.a d (singleLeg (0 : Fin 2)) u))
      (G := LinearMap.mulLeft (PowerSeries k) (rootPlace D.a d (singleLeg (0 : Fin 2)) u) ∘ₗ
        rootAntipodeFirst h) fun p q ↦ ?_) W
    simp only [LinearMap.flip_apply, AlgHom.toLinearMap_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, rootAntipodeFirst_pair]
    rw [(commute_rootPlace (show singleLeg (0 : Fin 2) 0 ≠ singleLeg 1 0 by decide) p q).eq,
      map_mul, Module.End.mul_apply, legAction_singleLeg_right h _ (i := (0 : Fin 2)) rfl,
      legAction_singleLeg_left h _ (i := (1 : Fin 2)) rfl]
    change rootPlace D.a d (singleLeg (1 : Fin 2)) q *
      (rootPlace D.a d (singleLeg 0) u * rootPlace D.a d (singleLeg 0) (rootAntipode h p)) = _
    rw [← map_mul, (commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide)
      q _).eq, map_mul, mul_assoc]
  rw [adjointFirst, AlgHom.comp_apply, hΔ, map_mul, Module.End.mul_apply, hright, hS,
    legAction_rootPlace, mul_assoc]
  have e := legAction_left h (σ := Function.Embedding.refl (Fin 2))
    (P : RootPower D.a d 2)
    (rootPlace D.a d (singleLeg 0) u * (↑P⁻¹ : RootPower D.a d 2))
  rw [rootPlace_refl, AlgHom.id_apply] at e
  convert e using 4 <;> funext i <;> fin_cases i <;> rfl

/-- `R (u ⊗ 1) R⁻¹` is the adjoint action of the first leg of `R` on `u`. -/
theorem adjointFirst_rMatrix (u : RootPower D.a d 1) :
    adjointFirst h (rootRMatrix h : RootPower D.a d 2) (rootPlace D.a d (singleLeg 0) u) =
      (rootRMatrix h : RootPower D.a d 2) * rootPlace D.a d (singleLeg 0) u *
        (↑(rootRMatrix h)⁻¹ : RootPower D.a d 2) :=
  adjointFirst_of_straight h _ (by
    rw [rootComulFirst_rootRMatrix, coe_legBead_of_ne h (show (0 : Fin 3) ≠ 2 by decide),
      coe_legBead_of_ne h (show (1 : Fin 3) ≠ 2 by decide)]) h.antipodeLeft_rootRMatrix u

/-- `R⁻¹ (1 ⊗ u) R` is the adjoint action of the second leg of `R⁻¹` on `u`. -/
theorem adjointSecond_rMatrix_inv (u : RootPower D.a d 1) :
    adjointSecond h (↑(rootRMatrix h)⁻¹ : RootPower D.a d 2)
        (rootPlace D.a d (singleLeg 1) u) =
      (↑(rootRMatrix h)⁻¹ : RootPower D.a d 2) * rootPlace D.a d (singleLeg 1) u *
        (rootRMatrix h : RootPower D.a d 2) := by
  have hright : ∀ W : RootPower D.a d 2,
      legAction h adjointSecond_injective
          (rootPlace D.a d (pairLeg (show (0 : Fin 3) ≠ 2 by decide)) W)
          (rootPlace D.a d (singleLeg 1) u) =
        rootPlace D.a d (singleLeg 1) u * rootAntipodeSecond h W := fun W ↦ by
    rw [legAction_rootPlace]
    refine LinearMap.congr_fun (linearMap_ext_pair
      (F := (legAction h _).toLinearMap.flip (rootPlace D.a d (singleLeg (1 : Fin 2)) u))
      (G := LinearMap.mulLeft (PowerSeries k) (rootPlace D.a d (singleLeg (1 : Fin 2)) u) ∘ₗ
        rootAntipodeSecond h) fun p q ↦ ?_) W
    simp only [LinearMap.flip_apply, AlgHom.toLinearMap_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, rootAntipodeSecond_pair]
    rw [map_mul (legAction h _), Module.End.mul_apply, legAction_singleLeg_left h _
      (i := (0 : Fin 2)) rfl,
      legAction_singleLeg_right h _ (i := (1 : Fin 2)) rfl]
    change rootPlace D.a d (singleLeg (0 : Fin 2)) p *
      (rootPlace D.a d (singleLeg 1) u * rootPlace D.a d (singleLeg 1) (rootAntipode h q)) = _
    rw [← mul_assoc, (commute_rootPlace (show singleLeg (0 : Fin 2) 0 ≠ singleLeg 1 0 by decide)
      p u).eq, mul_assoc]
  have e₀ : h.rootComulSecond (↑(rootRMatrix h)⁻¹ : RootPower D.a d 2) =
      rootPlace D.a d (pairLeg (show (0 : Fin 3) ≠ 1 by decide)) ↑(rootRMatrix h)⁻¹ *
        rootPlace D.a d (pairLeg (show (0 : Fin 3) ≠ 2 by decide)) ↑(rootRMatrix h)⁻¹ := by
    have hu : Units.map h.rootComulSecond.toMonoidHom (rootRMatrix h) =
        legBead h (0 : Fin 3) 2 * legBead h (0 : Fin 3) 1 :=
          Units.ext (rootComulSecond_rootRMatrix h)
    have := congrArg (fun u : (RootPower D.a d 3)ˣ ↦ (↑u⁻¹ : RootPower D.a d 3)) hu
    simp only [← map_inv, mul_inv_rev, legBead, dif_neg (show (0 : Fin 3) ≠ 2 by decide),
      dif_neg (show (0 : Fin 3) ≠ 1 by decide)] at this
    exact this
  rw [adjointSecond, AlgHom.comp_apply, e₀, map_mul, Module.End.mul_apply, hright,
    h.antipodeRight_rootRMatrix_inv, legAction_rootPlace, mul_assoc]
  have e := legAction_left h (σ := Function.Embedding.refl (Fin 2))
    (↑(rootRMatrix h)⁻¹ : RootPower D.a d 2)
    (rootPlace D.a d (singleLeg 1) u * (rootRMatrix h : RootPower D.a d 2))
  rw [rootPlace_refl, AlgHom.id_apply] at e
  convert e using 4 <;> funext i <;> fin_cases i <;> rfl

end Canon.FormalQuantumGroup

end
