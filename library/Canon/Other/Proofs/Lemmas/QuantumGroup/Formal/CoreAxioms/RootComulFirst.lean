import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.AntipodeRMatrix
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.BraidBeads.Hexagon
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.Sandwich

/-!
# The comultiplication and the antipode on one leg of the R-matrix

The values on pure pairs of the comultiplication on the first leg of the square, the hexagon for
the flipped inverse of the R-matrix and the antipode in one leg: `(S ⊗ id) R = R⁻¹` and
`(id ⊗ S) R⁻¹ = R`.

## Main definitions

* `Canon.FormalQuantumGroup.rootAntipodeFirst`: the antipode in the first leg of a pair.

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.rootComulFirst_flip_rootRMatrix_inv`: the hexagon.
* `Canon.FormalQuantumGroup.IsStandardData.antipodeLeft_rootRMatrix`,
  `antipodeRight_rootRMatrix_inv`, `antipodeLeft_flip_rootRMatrix_inv`: the antipode in one leg.
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*}

section Series

variable {a : I → I → ℤ} {d : I → kˣ} {n M : ℕ}

/-- `k`-linear maps on series over a power that turn `ℏ` into `(√ℏ) ^ 2` and agree on pure tensors
are equal. -/
theorem squareLinear_ext
    {f g : PowerSeries (⨂[k] _ : Fin n, Free I k) →ₗ[k] RootPower a d M}
    (hf : ∀ u, f (X * u) = (X : PowerSeries k) ^ 2 • f u)
    (hg : ∀ u, g (X * u) = (X : PowerSeries k) ^ 2 • g u)
    (h : ∀ t : Fin n → Free I k,
      f (C (PiTensorProduct.tprod k t)) = g (C (PiTensorProduct.tprod k t))) : f = g := by
  have hC : ∀ b, f (C b) = g (C b) := fun b ↦ by
    induction b using PiTensorProduct.induction_on with
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | smul_tprod c t => rw [← smul_constant, map_smul, map_smul, h]
  have hdvd : ∀ N : ℕ, ∀ u, ∃ y, f u - g u = (X : PowerSeries k) ^ N • y := by
    intro N
    induction N with
    | zero => exact fun u ↦ ⟨f u - g u, by rw [pow_zero, one_smul]⟩
    | succ N ih =>
      intro u
      obtain ⟨v, hv⟩ : (X : PowerSeries (⨂[k] _ : Fin n, Free I k)) ∣
          u - C (constantCoeff u) := by rw [X_dvd_iff]; simp
      obtain ⟨y, hy⟩ := ih v
      refine ⟨(X : PowerSeries k) • y, ?_⟩
      rw [show u = C (constantCoeff u) + X * v by rw [← hv]; abel, map_add, map_add, hC,
        add_sub_add_left_eq_sub, hf, hg, ← smul_sub, hy, smul_smul, smul_smul, ← pow_add,
        ← pow_succ]
      congr 2
      omega
  refine LinearMap.ext fun u ↦ sub_eq_zero.1 ?_
  refine hasAdicSum_rootPower_unique (f := fun _ : Fin 0 ↦ (0 : RootPower a d M))
    (fun N ↦ ⟨∅, fun s _ ↦ ?_⟩) (fun N ↦ ⟨∅, fun s _ ↦ ⟨0, by simp⟩⟩)
  obtain ⟨y, hy⟩ := hdvd N u
  exact ⟨y, by simpa using hy⟩

variable (a d) in
/-- The class in `U_√ℏ` of a series in `ℏ`, as a linear map. -/
def squareClass (n : ℕ) : PowerSeries (⨂[k] _ : Fin n, Free I k) →ₗ[k] RootPower a d n :=
  ((rootMk a d n).comp (HAdic.squareParameter (k := k))).toLinearMap

theorem squareClass_apply (u : PowerSeries (⨂[k] _ : Fin n, Free I k)) :
    squareClass a d n u = rootMk a d n (HAdic.squareParameter (k := k) u) := rfl

theorem squareClass_X_mul (u : PowerSeries (⨂[k] _ : Fin n, Free I k)) :
    squareClass a d n (X * u) = (X : PowerSeries k) ^ 2 • squareClass a d n u := by
  simp only [squareClass_apply]
  rw [map_mul, ← pow_one (X : PowerSeries (⨂[k] _ : Fin n, Free I k)),
    HAdic.squareParameter_X_pow, mul_one, ← X_pow_smul_rootMk]

/-- A pure pair as a product of legs. -/
theorem squareClass_tprod_two (t : Fin 2 → Free I k) :
    squareClass a d 2 (C (PiTensorProduct.tprod k t)) =
      rootLeg a d 0 (mk a d (C (t 0))) * rootLeg a d 1 (mk a d (C (t 1))) := by
  simp only [squareClass_apply]
  rw [C_tprod_two, map_mul, map_mul, rootLeg_mk, rootLeg_mk]

end Series

variable [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → kˣ} {w : List I}

namespace IsStandardData

variable (h : IsStandardData D d w)

/-- The second hexagon, for the flipped inverse of the R-matrix. -/
theorem rootComulFirst_flip_rootRMatrix_inv :
    h.rootComulFirst (rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))
        (↑(rootRMatrix h)⁻¹ : RootPower D.a d 2)) =
      rootPlace D.a d (pairLeg (show (2 : Fin 3) ≠ 0 by decide)) ↑(rootRMatrix h)⁻¹ *
        rootPlace D.a d (pairLeg (show (2 : Fin 3) ≠ 1 by decide)) ↑(rootRMatrix h)⁻¹ := by
  have hu : Units.map h.rootComulSecond.toMonoidHom (rootRMatrix h) =
      legBead h (0 : Fin 3) 2 * legBead h (0 : Fin 3) 1 :=
    Units.ext (rootComulSecond_rootRMatrix h)
  have e := congrArg (fun v : (RootPower D.a d 3)ˣ ↦ (↑v⁻¹ : RootPower D.a d 3)) hu
  simp only [← map_inv, mul_inv_rev, legBead, dif_neg (show (0 : Fin 3) ≠ 2 by decide),
    dif_neg (show (0 : Fin 3) ≠ 1 by decide), Units.val_mul] at e
  rw [rootComulFirst_swap]
  refine (congrArg _ e).trans ?_
  rw [map_mul]
  change rootPlace D.a d _ (rootPlace D.a d _ _) * rootPlace D.a d _ (rootPlace D.a d _ _) = _
  rw [rootPlace_rootPlace, rootPlace_rootPlace]
  congr 3 <;> (ext i; fin_cases i <;> rfl)

end IsStandardData

variable (h : IsStandardData D d w)

/-- The antipode in the first leg of a pair. -/
def rootAntipodeFirst : RootPower D.a d 2 →ₗ[PowerSeries k] RootPower D.a d 2 :=
  (legAction h (σ := id) (side := ![true, false])
    fun _ _ hij ↦ Or.inl hij).toLinearMap.flip 1

/-- The antipode in the first leg of a pure pair. -/
theorem rootAntipodeFirst_pair (x y : RootPower D.a d 1) :
    rootAntipodeFirst h
        (rootPlace D.a d (singleLeg 0) x * rootPlace D.a d (singleLeg 1) y) =
      rootPlace D.a d (singleLeg 0) (rootAntipode h x) * rootPlace D.a d (singleLeg 1) y := by
  rw [rootAntipodeFirst, LinearMap.flip_apply, AlgHom.toLinearMap_apply, map_mul,
    Module.End.mul_apply, legAction_singleLeg_left h _ (i := 1) rfl,
    legAction_singleLeg_right h _ (i := 0) rfl, mul_one]
  exact (commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide) _ _).eq

namespace IsStandardData

/-- The antipode in the first leg of a series. -/
theorem antipodeLeft_rootMk (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) :
    legAction h (σ := (id : Fin 2 → Fin 2)) (side := ![true, false]) (fun _ _ hij ↦ Or.inl hij)
        (rootMk D.a d 2 (HAdic.squareParameter (k := k) u)) 1 =
      rootMk D.a d 2 (HAdic.squareParameter (k := k) (antipodeFirst d u)) := by
  refine LinearMap.congr_fun (squareLinear_ext
    (f := ((legAction h (σ := (id : Fin 2 → Fin 2)) (side := ![true, false])
      (fun _ _ hij ↦ Or.inl hij)).toLinearMap.flip 1).restrictScalars k ∘ₗ squareClass D.a d 2)
    (g := squareClass D.a d 2 ∘ₗ HAdic.applyOpAt
      ((cubeLeft d (commute_inLeg (I := I) (k := k))).comp HAdic.leg13) 1)
    (fun v ↦ ?_) (fun v ↦ ?_) (fun t ↦ ?_)) u
  · simp only [LinearMap.comp_apply, squareClass_X_mul, LinearMap.coe_restrictScalars,
      LinearMap.flip_apply, map_smul]
  · simp only [LinearMap.comp_apply, HAdic.applyOpAt_apply, AlgHom.comp_apply]
    rw [map_mul, HAdic.leg13, mapAlgHom_X, cubeLeft_X_mul, squareClass_X_mul]
  · simp only [LinearMap.comp_apply, LinearMap.coe_restrictScalars, LinearMap.flip_apply,
      squareClass_tprod_two]
    rw [HAdic.applyOpAt_apply, AlgHom.comp_apply,
      ← antipodeFirst, C_tprod_two, antipodeFirst_legs, AlgHom.toLinearMap_apply,
      map_mul, Module.End.mul_apply, legAction_rootLeg_left h _ (i := (1 : Fin 2)) rfl, mul_one,
      legAction_rootLeg_right h _ (i := (0 : Fin 2)) rfl, id_eq, id_eq]
    simp only [squareClass_apply, map_mul, ← rootLeg_mk]
    have hc : ∀ x y : FormalQuantumGroup D.a d,
        Commute (rootLeg D.a d (1 : Fin 2) x) (rootLeg D.a d 0 y) := fun x y ↦ by
      have := commute_rootPlace (a := D.a) (d := d) (σ := singleLeg (1 : Fin 2)) (τ := singleLeg 0)
        (by decide) (rootLeg D.a d 0 x) (rootLeg D.a d 0 y)
      rwa [rootPlace_rootLeg, rootPlace_rootLeg] at this
    exact (hc _ _).eq

/-- `(S ⊗ id) R = R⁻¹`. -/
theorem antipodeLeft_rootRMatrix :
    rootAntipodeFirst h (rootRMatrix h : RootPower D.a d 2) = ↑(rootRMatrix h)⁻¹ := by
  rw [rootAntipodeFirst, LinearMap.flip_apply, AlgHom.toLinearMap_apply, coe_rootRMatrix,
    antipodeLeft_rootMk]
  refine Units.eq_inv_of_mul_eq_one_right ?_
  rw [coe_rootRMatrix, ← map_mul, ← map_mul,
    rootMk_squareParameter_eq (v := 1)
      (antipodeFirst_mul_mem h.isFiniteType (isStandardRMatrix_rMatrixSeries h)),
    map_one, map_one]

/-- `(id ⊗ S) R⁻¹ = R`. -/
theorem antipodeRight_rootRMatrix_inv :
    rootAntipodeSecond h (↑(rootRMatrix h)⁻¹ : RootPower D.a d 2) = rootRMatrix h := by
  rw [coe_rootRMatrix_inv, coe_rootRMatrix]
  exact (rootAntipodeSecond_of_legTwist h (legTwist_rMatrix_mem h).1).1

/-- `(S ⊗ id)` of the flipped inverse of the R-matrix is the flipped R-matrix. -/
theorem antipodeLeft_flip_rootRMatrix_inv :
    rootAntipodeFirst h (rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))
        (↑(rootRMatrix h)⁻¹ : RootPower D.a d 2)) =
      rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide)) (rootRMatrix h) := by
  conv_rhs => rw [← h.antipodeRight_rootRMatrix_inv]
  refine LinearMap.congr_fun (linearMap_ext_pair
    (F := rootAntipodeFirst h ∘ₗ
      (rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))).toLinearMap)
    (G := (rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))).toLinearMap ∘ₗ
      rootAntipodeSecond h) fun p q ↦ ?_) (↑(rootRMatrix h)⁻¹ : RootPower D.a d 2)
  have e : ∀ a b : RootPower D.a d 1,
      rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))
          (rootPlace D.a d (singleLeg 0) a * rootPlace D.a d (singleLeg 1) b) =
        rootPlace D.a d (singleLeg 0) b * rootPlace D.a d (singleLeg 1) a := fun a b ↦ by
    rw [map_mul, rootPlace_rootPlace, rootPlace_rootPlace]
    exact (commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide) _ _).eq
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, e, rootAntipodeFirst_pair,
    rootAntipodeSecond_pair]

end IsStandardData

end Canon.FormalQuantumGroup

end
