import Canon.Bridge.Proofs.QuantumGroup.Formal.Clasp
import Canon.Hadic.Quasitriangular
import Canon.Lemmas.Hadic.TensorCommute
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.BraidBeads.Hexagon

/-!
# The universal R-matrix over series in a square root of the parameter

`Canon.FormalQuantumGroup.rootRMatrix` is an invertible element of the second completed tensor power
`Canon.FormalQuantumGroup.RootPower` of `U_ℏ` over the series in `√ℏ`. For a Cartan datum this power
is the completed tensor square of the official quantum group at `UhSqrt.parameter`, and there the
element is a universal R-matrix in the official sense `Hadic.IsUniversalRMatrix`.

## Main results

* `isUniversalRMatrix_of_cube`: the two hexagons may be checked in one completed tensor cube.
* `isUniversalRMatrix_rootRMatrix`: the R-matrix is a universal R-matrix.
* `isUniversalRMatrix_rMatrixOp`: so is the product `D Θ⁻¹` of the official library.
-/

noncomputable section

namespace Published3.Links.RootRMatrix

open PowerSeries Canon Canon.FormalQuantumGroup Bridge.UhFormal
open QuantumGroup (UhB UhSqrt)

open scoped TensorProduct

/-! ### Hexagons in a cube -/

section Criterion

universe u v

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A] {P : Type*} [Ring P]
  [Algebra k⟦X⟧ P]

open Hadic (completedTensor completedTensorMap)

/-- Two linear maps out of the completed tensor square, one of them through `θ`, agree if they do on
pure tensors. -/
theorem map_pair {B : Type*} [Ring B] [Algebra k⟦X⟧ B] [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) B]
    {f g : A →ₐ[k⟦X⟧] P} {F : completedTensor k A A →ₗ[k⟦X⟧] P}
    (hF : ∀ x y, F (Hadic.tmul k x y) = f x * g y) (θ : P →ₐ[k⟦X⟧] B)
    {G : completedTensor k A A →ₗ[k⟦X⟧] B}
    (hG : ∀ x y, G (Hadic.tmul k x y) = θ (f x) * θ (g y)) (z : completedTensor k A A) :
    θ (F z) = G z :=
  LinearMap.congr_fun (Hadic.completedTensor_linearMap_ext k (g₁ := θ.toLinearMap ∘ₗ F) (g₂ := G)
    fun x y => by
      rw [LinearMap.comp_apply, hF, AlgHom.toLinearMap_apply, map_mul, hG]) z

variable {l₀ l₁ l₂ : A →ₐ[k⟦X⟧] P} {p₀₁ p₀₂ p₁₂ c c' : completedTensor k A A →ₗ[k⟦X⟧] P}
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {R : completedTensor k A A}

/-- The first hexagon, from a map of a cube `P` to `(A ⊗̂ A) ⊗̂ A`. -/
theorem comul_fst_of_cube (h₀₁ : ∀ x y, p₀₁ (Hadic.tmul k x y) = l₀ x * l₁ y)
    (h₀₂ : ∀ x y, p₀₂ (Hadic.tmul k x y) = l₀ x * l₂ y)
    (h₁₂ : ∀ x y, p₁₂ (Hadic.tmul k x y) = l₁ x * l₂ y)
    (hc : ∀ x y, c (Hadic.tmul k x y) = p₀₁ (Δ x) * l₂ y) (hR : c R = p₀₂ R * p₁₂ R)
    {θ : P →ₐ[k⟦X⟧] completedTensor k (completedTensor k A A) A}
    (h₀ : ∀ x, θ (l₀ x) = Hadic.inl k _ A (Hadic.inl k A A x))
    (h₁ : ∀ x, θ (l₁ x) = Hadic.inl k _ A (Hadic.inr k A A x))
    (h₂ : ∀ x, θ (l₂ x) = Hadic.inr k _ A x) :
    completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) R =
      completedTensorMap k (Hadic.inl k A A) (AlgHom.id k⟦X⟧ A) R *
        completedTensorMap k (Hadic.inr k A A) (AlgHom.id k⟦X⟧ A) R := by
  have e₀₁ : ∀ z, θ (p₀₁ z) = Hadic.inl k _ A z :=
    map_pair h₀₁ θ (G := (Hadic.inl k _ A).toLinearMap) fun x y =>
      ((congrArg (Hadic.inl k _ A) (Hadic.inl_mul_inr k x y).symm).trans
        (map_mul (Hadic.inl k _ A) _ _)).trans (congrArg₂ (· * ·) (h₀ x) (h₁ y)).symm
  have e (i : A →ₐ[k⟦X⟧] completedTensor k A A) {l : A →ₐ[k⟦X⟧] P}
      {p : completedTensor k A A →ₗ[k⟦X⟧] P} (hp : ∀ x y, p (Hadic.tmul k x y) = l x * l₂ y)
      (hl : ∀ x, θ (l x) = Hadic.inl k _ A (i x)) :
      ∀ z, θ (p z) = completedTensorMap k i (AlgHom.id k⟦X⟧ A) z :=
    map_pair hp θ (G := (completedTensorMap k i (AlgHom.id k⟦X⟧ A)).toLinearMap) fun x y =>
      ((Hadic.completedTensorMap_tmul k i (AlgHom.id k⟦X⟧ A) x y).trans
        (Hadic.inl_mul_inr k _ _).symm).trans (congrArg₂ (· * ·) (hl x) (h₂ y)).symm
  have ec : θ.toLinearMap ∘ₗ c = (completedTensorMap k Δ (AlgHom.id k⟦X⟧ A)).toLinearMap :=
    Hadic.completedTensor_linearMap_ext k fun x y =>
      ((congrArg θ (hc x y)).trans ((map_mul θ _ _).trans
        (congrArg₂ (· * ·) (e₀₁ (Δ x)) (h₂ y)))).trans ((Hadic.inl_mul_inr k _ _).trans
          (Hadic.completedTensorMap_tmul k Δ (AlgHom.id k⟦X⟧ A) x y).symm)
  exact (LinearMap.congr_fun ec R).symm.trans ((congrArg θ hR).trans ((map_mul θ _ _).trans
    (congrArg₂ (· * ·) (e _ h₀₂ h₀ R) (e _ h₁₂ h₁ R))))

/-- The second hexagon, from a map of a cube `P` to `A ⊗̂ (A ⊗̂ A)`. -/
theorem comul_snd_of_cube (h₀₁ : ∀ x y, p₀₁ (Hadic.tmul k x y) = l₀ x * l₁ y)
    (h₀₂ : ∀ x y, p₀₂ (Hadic.tmul k x y) = l₀ x * l₂ y)
    (h₁₂ : ∀ x y, p₁₂ (Hadic.tmul k x y) = l₁ x * l₂ y)
    (hc : ∀ x y, c (Hadic.tmul k x y) = l₀ x * p₁₂ (Δ y)) (hR : c R = p₀₂ R * p₀₁ R)
    {θ : P →ₐ[k⟦X⟧] completedTensor k A (completedTensor k A A)}
    (h₀ : ∀ x, θ (l₀ x) = Hadic.inl k A _ x)
    (h₁ : ∀ x, θ (l₁ x) = Hadic.inr k A _ (Hadic.inl k A A x))
    (h₂ : ∀ x, θ (l₂ x) = Hadic.inr k A _ (Hadic.inr k A A x)) :
    completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ R =
      completedTensorMap k (AlgHom.id k⟦X⟧ A) (Hadic.inr k A A) R *
        completedTensorMap k (AlgHom.id k⟦X⟧ A) (Hadic.inl k A A) R := by
  have e₁₂ : ∀ z, θ (p₁₂ z) = Hadic.inr k A _ z :=
    map_pair h₁₂ θ (G := (Hadic.inr k A _).toLinearMap) fun x y =>
      ((congrArg (Hadic.inr k A _) (Hadic.inl_mul_inr k x y).symm).trans
        (map_mul (Hadic.inr k A _) _ _)).trans (congrArg₂ (· * ·) (h₁ x) (h₂ y)).symm
  have e (i : A →ₐ[k⟦X⟧] completedTensor k A A) {l : A →ₐ[k⟦X⟧] P}
      {p : completedTensor k A A →ₗ[k⟦X⟧] P} (hp : ∀ x y, p (Hadic.tmul k x y) = l₀ x * l y)
      (hl : ∀ x, θ (l x) = Hadic.inr k A _ (i x)) :
      ∀ z, θ (p z) = completedTensorMap k (AlgHom.id k⟦X⟧ A) i z :=
    map_pair hp θ (G := (completedTensorMap k (AlgHom.id k⟦X⟧ A) i).toLinearMap) fun x y =>
      ((Hadic.completedTensorMap_tmul k (AlgHom.id k⟦X⟧ A) i x y).trans
        (Hadic.inl_mul_inr k _ _).symm).trans (congrArg₂ (· * ·) (h₀ x) (hl y)).symm
  have ec : θ.toLinearMap ∘ₗ c = (completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ).toLinearMap :=
    Hadic.completedTensor_linearMap_ext k fun x y =>
      ((congrArg θ (hc x y)).trans ((map_mul θ _ _).trans
        (congrArg₂ (· * ·) (h₀ x) (e₁₂ (Δ y))))).trans ((Hadic.inl_mul_inr k _ _).trans
          (Hadic.completedTensorMap_tmul k (AlgHom.id k⟦X⟧ A) Δ x y).symm)
  exact (LinearMap.congr_fun ec R).symm.trans ((congrArg θ hR).trans ((map_mul θ _ _).trans
    (congrArg₂ (· * ·) (e _ h₀₂ h₂ R) (e _ h₀₁ h₁ R))))

variable (hP : ∀ {B : Type v} [Ring B] [Algebra k⟦X⟧ B] [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B]
  (f₀ f₁ f₂ : A →ₐ[k⟦X⟧] B), (∀ x y, Commute (f₀ x) (f₁ y)) → (∀ x y, Commute (f₀ x) (f₂ y)) →
    (∀ x y, Commute (f₁ x) (f₂ y)) → ∃ θ : P →ₐ[k⟦X⟧] B,
      (∀ x, θ (l₀ x) = f₀ x) ∧ (∀ x, θ (l₁ x) = f₁ x) ∧ ∀ x, θ (l₂ x) = f₂ x)

include hP

/-- A cube maps to `(A ⊗̂ A) ⊗̂ A`. -/
theorem exists_left : ∃ θ : P →ₐ[k⟦X⟧] completedTensor k (completedTensor k A A) A,
    (∀ x, θ (l₀ x) = Hadic.inl k _ A (Hadic.inl k A A x)) ∧
      (∀ x, θ (l₁ x) = Hadic.inl k _ A (Hadic.inr k A A x)) ∧
        ∀ x, θ (l₂ x) = Hadic.inr k _ A x :=
  hP ((Hadic.inl k _ A).comp (Hadic.inl k A A)) ((Hadic.inl k _ A).comp (Hadic.inr k A A))
    (Hadic.inr k _ A)
    (fun x y => by
      simp only [AlgHom.comp_apply]
      exact (Hadic.commute_inl_inr k x y).map (Hadic.inl k _ A))
    (fun x y => by
      simp only [AlgHom.comp_apply]
      exact Hadic.commute_inl_inr k _ y)
    fun x y => by
      simp only [AlgHom.comp_apply]
      exact Hadic.commute_inl_inr k _ y

/-- A cube maps to `A ⊗̂ (A ⊗̂ A)`. -/
theorem exists_right : ∃ θ : P →ₐ[k⟦X⟧] completedTensor k A (completedTensor k A A),
    (∀ x, θ (l₀ x) = Hadic.inl k A _ x) ∧
      (∀ x, θ (l₁ x) = Hadic.inr k A _ (Hadic.inl k A A x)) ∧
        ∀ x, θ (l₂ x) = Hadic.inr k A _ (Hadic.inr k A A x) :=
  hP (Hadic.inl k A _) ((Hadic.inr k A _).comp (Hadic.inl k A A))
    ((Hadic.inr k A _).comp (Hadic.inr k A A))
    (fun x y => by
      simp only [AlgHom.comp_apply]
      exact Hadic.commute_inl_inr k x _)
    (fun x y => by
      simp only [AlgHom.comp_apply]
      exact Hadic.commute_inl_inr k x _)
    fun x y => by
      simp only [AlgHom.comp_apply]
      exact (Hadic.commute_inl_inr k x y).map (Hadic.inr k A _)

/-- Let `P` be an algebra with three legs, to which commuting triples of maps out of `A` extend. An
invertible `R` that intertwines the coproduct with its opposite is a universal R-matrix as soon as
the hexagons hold in `P`. -/
theorem isUniversalRMatrix_of_cube (h₀₁ : ∀ x y, p₀₁ (Hadic.tmul k x y) = l₀ x * l₁ y)
    (h₀₂ : ∀ x y, p₀₂ (Hadic.tmul k x y) = l₀ x * l₂ y)
    (h₁₂ : ∀ x y, p₁₂ (Hadic.tmul k x y) = l₁ x * l₂ y)
    (hc : ∀ x y, c (Hadic.tmul k x y) = p₀₁ (Δ x) * l₂ y)
    (hc' : ∀ x y, c' (Hadic.tmul k x y) = l₀ x * p₁₂ (Δ y)) (hu : IsUnit R)
    (hm : ∀ x, R * Δ x = Hadic.completedTensorComm k A A (Δ x) * R)
    (hR : c R = p₀₂ R * p₁₂ R) (hR' : c' R = p₀₂ R * p₀₁ R) :
    Hadic.IsUniversalRMatrix k Δ R where
  isUnit := hu
  mul_comul := hm
  comul_fst := (exists_left hP).elim fun _ hθ =>
    comul_fst_of_cube h₀₁ h₀₂ h₁₂ hc hR hθ.1 hθ.2.1 hθ.2.2
  comul_snd := (exists_right hP).elim fun _ hθ =>
    comul_snd_of_cube h₀₁ h₀₂ h₁₂ hc' hR' hθ.1 hθ.2.1 hθ.2.2

end Criterion

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]

section Intertwines

variable {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w)

omit [CharZero k] in
/-- The R-matrix takes the comultiplication to its opposite. -/
theorem rootRMatrix_mul_rootComul (x : RootPower D.a d 1) :
    (rootRMatrix h : RootPower D.a d 2) * h.rootComul x =
      rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide)) (h.rootComul x) *
        rootRMatrix h := by
  obtain ⟨Δ, hΔ⟩ := isUniversalRMatrixFor_iff.2
    ⟨fun r hr => extend_comul_rel h.symmetric D.a_self (fun i j hij => D.a_nonpos hij) hr,
      (isStandardRMatrix_rMatrixSeries h).isUniversalRMatrix h.isFiniteType⟩
  have key : (MulSemiringAction.toAlgHom k⟦X⟧ (RootPower D.a d 2)
      (ConjAct.toConjAct (rootRMatrix h))).comp h.rootComul =
      (rootPlace D.a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))).comp h.rootComul := by
    refine rootPower_algHom_ext fun i y => ?_
    obtain ⟨u, rfl⟩ := FormalQuantumGroup.mk_surjective y
    rw [AlgHom.comp_apply, AlgHom.comp_apply, MulSemiringAction.toAlgHom_apply,
      ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, Units.mul_inv_eq_iff_eq_mul,
      Subsingleton.elim i 0, h.rootComul_rootLeg, rootPlace_pairLeg_one_zero_rootMk,
      coe_rootRMatrix]
    have hu := congrArg (tensorToRoot D.a d 2) (hΔ.flip_comul_mul u)
    rw [map_mul, map_mul] at hu
    exact hu.symm
  have hx := DFunLike.congr_fun key x
  rwa [AlgHom.comp_apply, AlgHom.comp_apply, MulSemiringAction.toAlgHom_apply,
    ConjAct.units_smul_def, ConjAct.ofConjAct_toConjAct, Units.mul_inv_eq_iff_eq_mul] at hx

end Intertwines

section Official

variable {C : QuantumGroup.CartanDatum I} {w : List I}

omit [Fintype I] [DecidableEq I] in
/-- Commuting maps out of `U_√h` extend to the third completed tensor power. -/
theorem exists_powerLift {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B] (f₀ f₁ f₂ : U k C →ₐ[k⟦X⟧] B)
    (h₁ : ∀ x y, Commute (f₀ x) (f₁ y)) (h₂ : ∀ x y, Commute (f₀ x) (f₂ y))
    (h₃ : ∀ x y, Commute (f₁ x) (f₂ y)) :
    ∃ θ : Power k C 3 →ₐ[k⟦X⟧] B, (∀ x, θ (legHom C 0 x) = f₀ x) ∧
      (∀ x, θ (legHom C 1 x) = f₁ x) ∧ ∀ x, θ (legHom C 2 x) = f₂ x := by
  have hc : ∀ i j : Fin 3, i ≠ j → ∀ x y, Commute (![f₀, f₁, f₂] i x) (![f₀, f₁, f₂] j y) := by
    intro i j hij x y
    fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, h₁ x y, h₂ x y, (h₁ y x).symm, absurd rfl hij, h₃ x y, (h₂ y x).symm,
      (h₃ y x).symm, absurd rfl hij]
  exact ⟨powerLift ![f₀, f₁, f₂] hc, DFunLike.congr_fun (powerLift_comp_legHom _ hc 0),
    DFunLike.congr_fun (powerLift_comp_legHom _ hc 1),
    DFunLike.congr_fun (powerLift_comp_legHom _ hc 2)⟩

omit [Fintype I] [DecidableEq I] in
/-- A pure tensor in two legs. -/
theorem place_tmul {p q : Fin 3} (hpq : p ≠ q) (x y : U k C) :
    ((rootPlace C.toOther.a (scaling k C) (pairLeg hpq)).toLinearMap ∘ₗ
      (square k C).toLinearMap) (Hadic.tmul k x y) = legHom C p x * legHom C q y := by
  rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgHom.toLinearMap_apply, square_tmul,
    map_mul, rootPlace_legHom, rootPlace_legHom, pairLeg_zero, pairLeg_one]

variable (h : IsStandardData C.toOther (scaling k C) w)

omit [Fintype I] [DecidableEq I] in
/-- The comultiplication in the first factor of a pure tensor. -/
theorem comulFirst_tmul (x y : U k C) :
    (h.rootComulFirst.toLinearMap ∘ₗ (square k C).toLinearMap) (Hadic.tmul k x y) =
      ((rootPlace C.toOther.a (scaling k C)
        (pairLeg (show (0 : Fin 3) ≠ 1 by decide))).toLinearMap ∘ₗ (square k C).toLinearMap)
          (UhB.comul k C (UhSqrt.parameter k) x) * legHom C 2 y := by
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgHom.toLinearMap_apply]
  rw [square_tmul, map_mul, square_comul h, ← placeLeg_single, ← placeLeg_single,
    ← placeLeg_single, rootComulFirst_singleLeg_zero, rootComulFirst_singleLeg_one]

omit [Fintype I] [DecidableEq I] in
/-- The comultiplication in the second factor of a pure tensor. -/
theorem comulSecond_tmul (x y : U k C) :
    (h.rootComulSecond.toLinearMap ∘ₗ (square k C).toLinearMap) (Hadic.tmul k x y) =
      legHom C 0 x * ((rootPlace C.toOther.a (scaling k C)
        (pairLeg (show (1 : Fin 3) ≠ 2 by decide))).toLinearMap ∘ₗ (square k C).toLinearMap)
          (UhB.comul k C (UhSqrt.parameter k) y) := by
  simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgHom.toLinearMap_apply]
  rw [square_tmul, map_mul, square_comul h, ← placeLeg_single, ← placeLeg_single,
    ← placeLeg_single, rootComulSecond_singleLeg_zero, rootComulSecond_singleLeg_one]

/-- **The R-matrix.** The R-matrix over the series in `√ℏ` is a universal R-matrix of the official
quantum group. -/
theorem isUniversalRMatrix_rootRMatrix :
    Hadic.IsUniversalRMatrix k (UhB.comul k C (UhSqrt.parameter k))
      ((square k C).symm (rootRMatrix h : RootPower C.toOther.a (scaling k C) 2)) := by
  refine isUniversalRMatrix_of_cube (l₀ := legHom C 0) (l₁ := legHom C 1) (l₂ := legHom C 2)
    exists_powerLift (place_tmul (show (0 : Fin 3) ≠ 1 by decide))
    (place_tmul (show (0 : Fin 3) ≠ 2 by decide)) (place_tmul (show (1 : Fin 3) ≠ 2 by decide))
    (comulFirst_tmul h) (comulSecond_tmul h) ?_ ?_ ?_ ?_
  · exact (rootRMatrix h).isUnit.map (square k C).symm
  · intro x
    refine (square k C).injective ?_
    rw [map_mul, map_mul, square_completedTensorComm, AlgEquiv.apply_symm_apply, square_comul h,
      rootRMatrix_mul_rootComul]
  · simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgHom.toLinearMap_apply,
      AlgEquiv.apply_symm_apply]
    rw [rootComulFirst_rootRMatrix, coe_legBead_of_ne, coe_legBead_of_ne]
  · simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgHom.toLinearMap_apply,
      AlgEquiv.apply_symm_apply]
    rw [rootComulSecond_rootRMatrix, coe_legBead_of_ne, coe_legBead_of_ne]

include h in
/-- The product `D Θ⁻¹` is a universal R-matrix. -/
theorem isUniversalRMatrix_rMatrixOp (hC : C.IsFiniteType) :
    Hadic.IsUniversalRMatrix k (UhB.comul k C (UhSqrt.parameter k))
      (UhB.rMatrixOp k C (UhSqrt.parameter k) hC w) := by
  rw [← (square k C).symm_apply_apply (UhB.rMatrixOp k C (UhSqrt.parameter k) hC w),
    square_rMatrixOp hC h]
  exact isUniversalRMatrix_rootRMatrix h

end Official

end Published3.Links.RootRMatrix
