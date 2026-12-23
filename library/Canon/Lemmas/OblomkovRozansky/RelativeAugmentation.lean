/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.LocusCoefficients
import Canon.Lemmas.OblomkovRozansky.ModuleCone

/-!
# The augmentation of a Koszul complex on an invariant subset

On the forms on `Z₁` with values in `W = ⊕_A θ^A V` let an operator lower `|A|` by at most one,
the part doing so being the contraction with invariant functions that cut out `Z₂` inside `Z₁`.
Then the coefficient of `θ^∅`, restricted to `Z₂`, is a map of semilinear modules with acyclic
cone onto the forms on `Z₂` with values in `V`. A product of stabilisations reaches the functions
on a subspace by finitely many such steps.

## Main definitions

* `MatrixFactorization.IsRelativePresentation`, `MatrixFactorization.IsRelativeKoszulModel`.
* `MatrixFactorization.RelativeAugmentation.bottomTotal`,
  `MatrixFactorization.RelativeAugmentation.augmentation`.

## Main results

* `MatrixFactorization.RelativeAugmentation.isSemilinearFactor_bottomTotal`.
* `MatrixFactorization.RelativeAugmentation.isModuleHom_augmentation`.
* `MatrixFactorization.RelativeAugmentation.isTotallyAcyclicFrom_augmentation`.
-/

noncomputable section

open OblomkovRozansky TensorProduct MatrixFactorization.Perturbation

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)}

/-- Invariant functions cut out `Z₂` in `Z₁` and their Koszul complex on `Z₁` is exact above
degree zero, with the functions vanishing on `Z₂` as boundaries in degree zero. -/
structure IsRelativePresentation (S : BorelSpace G R₀ n ℓ)
    (Z₁ Z₂ : SubMulAction (EquivGroup G n ℓ) S.Point) {ι : Type} [Fintype ι] [LinearOrder ι]
    (row : ι → S.leftInvariants) : Prop where
  le : Z₂ ≤ Z₁
  vanishes : ∀ a, ∀ z ∈ Z₂, (row a : S.Point → ℂ) z = 0
  exact : ∀ (j : ℕ) (c : Finset ι → S.leftInvariants), (∀ A, A.card ≠ j → c A = 0) →
    (j = 0 → ∀ z ∈ Z₂, (c ∅ : S.Point → ℂ) z = 0) →
    (j ≠ 0 → ∀ z ∈ Z₁, ∀ A', A'.card + 1 = j → KoszulForms.contraction
      (fun a => (row a : S.Point → ℂ) z) Finset.univ (fun A => (c A : S.Point → ℂ) z) A' = 0) →
    ∃ y : Finset ι → S.leftInvariants, (∀ A, A.card ≠ j + 1 → y A = 0) ∧
      ∀ z ∈ Z₁, ∀ A', A'.card = j → KoszulForms.contraction (fun a => (row a : S.Point → ℂ) z)
        Finset.univ (fun A => (y A : S.Point → ℂ) z) A' = (c A' : S.Point → ℂ) z

variable {S : BorelSpace G R₀ n ℓ} {Z Z₂ : SubMulAction (EquivGroup G n ℓ) S.Point} {ι : Type}
  [Fintype ι] [LinearOrder ι] {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
  [Module ℂ W]

open BorelSpace

/-- A semilinear operator on the forms on `Z` with values in `W = ⊕_A θ^A V` that lowers `|A|` by
at most one, the part doing so being the contraction with `row`, and an action on `W` preserving
the monomials for which it has the weight of `t`. -/
structure IsRelativeKoszulModel (P : S.InvariantForms)
    (D : Module.End ℂ (S.LocusForms Z W)) (ρ : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ W)
    (Φ : W ≃ₗ[ℂ] (Finset ι → V)) (row : ι → S.leftInvariants) : Prop where
  semilinear : IsSemilinearFactor ScalarForms.parity S.invariantCe P D
  weight : IntertwinesUpTo (S.locusAction Z ρ) (S.locusAction Z ρ) (degreeCharacter n ℓ 1) D
  diagonalisable : ⨆ χ, weightVectors ρ χ = ⊤
  graded : ∀ x A A', A ≠ A' → ∀ v, componentAt Φ A' (ρ x (monomialAt Φ A v)) = 0
  low : ∀ A A' : Finset ι, A'.card + 1 < A.card → ∀ v, S.locusBaseChange Z (componentAt Φ A')
    (D (S.toLocus Z W ((1 : S.InvariantForms) ⊗ₜ monomialAt Φ A v))) = 0
  lead : ∀ A A' : Finset ι, A'.card + 1 = A.card → ∀ v T (z : Z),
    componentAt Φ A' (S.locusEval Z W
        (D (S.toLocus Z W ((1 : S.InvariantForms) ⊗ₜ monomialAt Φ A v))) T z) =
      if T = ∅ then koszulCoeff (fun a => (row a : S.Point → ℂ)) z.1 A A' • v else 0

namespace RelativeAugmentation

variable {P : S.InvariantForms} {D : Module.End ℂ (S.LocusForms Z W)}
  {ρ : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ W} {Φ : W ≃ₗ[ℂ] (Finset ι → V)}
  {row : ι → S.leftInvariants}

variable (Φ) in
/-- The coefficient of `θ^A`. -/
abbrev coeff (Z : SubMulAction (EquivGroup G n ℓ) S.Point) (A : Finset ι) :
    S.LocusForms Z W →ₗ[S.InvariantForms] S.LocusForms Z V :=
  S.locusBaseChange Z (componentAt Φ A)

variable (Φ) in
/-- The element with one coefficient. -/
abbrev place (Z : SubMulAction (EquivGroup G n ℓ) S.Point) (A : Finset ι) :
    S.LocusForms Z V →ₗ[S.InvariantForms] S.LocusForms Z W :=
  S.locusBaseChange Z (monomialAt Φ A)

omit [Fintype ι] in
theorem coeff_place_self (A : Finset ι) (y : S.LocusForms Z V) :
    coeff Φ Z A (place Φ Z A y) = y :=
  ext_locusEval fun T z => by simp [componentAt_monomialAt_self]

omit [Fintype ι] in
theorem coeff_place_of_ne {A B : Finset ι} (h : A ≠ B) (y : S.LocusForms Z V) :
    coeff Φ Z A (place Φ Z B y) = 0 :=
  ext_locusEval fun T z => by simp [componentAt_monomialAt_of_ne Φ h]

theorem sum_place_coeff (y : S.LocusForms Z W) : ∑ A, place Φ Z A (coeff Φ Z A y) = y :=
  ext_locusEval fun T z => by simp [Finset.sum_apply, sum_monomialAt_componentAt]

theorem ext_coeff {y y' : S.LocusForms Z W} (h : ∀ A, coeff Φ Z A y = coeff Φ Z A y') :
    y = y' := by
  rw [← sum_place_coeff (Φ := Φ) y, ← sum_place_coeff (Φ := Φ) y']
  simp only [h]

variable (D Φ) in
/-- The component of the operator from `θ^A` to `θ^A'`. -/
def block (A A' : Finset ι) : Module.End ℂ (S.LocusForms Z V) :=
  (coeff Φ Z A').restrictScalars ℂ ∘ₗ D ∘ₗ (place Φ Z A).restrictScalars ℂ

omit [Fintype ι] in
theorem block_apply (A A' : Finset ι) (y : S.LocusForms Z V) :
    block D Φ A A' y = coeff Φ Z A' (D (place Φ Z A y)) :=
  rfl

theorem coeff_operator (y : S.LocusForms Z W) (A' : Finset ι) :
    coeff Φ Z A' (D y) = ∑ A, block D Φ A A' (coeff Φ Z A y) := by
  conv_lhs => rw [← sum_place_coeff (Φ := Φ) y, map_sum, map_sum]
  rfl

variable (hM : IsRelativeKoszulModel P D ρ Φ row)
include hM

theorem block_smul (A A' : Finset ι) (ω : S.InvariantForms) (y : S.LocusForms Z V) :
    block D Φ A A' (ω • y) = (if A = A' then S.invariantCe ω • y else 0) +
      ScalarForms.parity ω • block D Φ A A' y := by
  rw [block_apply, map_smul, hM.semilinear.map_smul, map_add, map_smul, map_smul]
  congr 1
  split_ifs with h
  · rw [h, coeff_place_self]
  · rw [coeff_place_of_ne (Ne.symm h), smul_zero]

theorem block_eq_zero {A A' : Finset ι} (h : A'.card + 1 < A.card) (y : S.LocusForms Z V) :
    block D Φ A A' y = 0 := by
  obtain ⟨x, rfl⟩ := (S.vanishingForms Z V).mkQ_surjective y
  induction x with
  | zero => simp
  | tmul ω v =>
    rw [show ω ⊗ₜ[ℂ] v = ω • ((1 : S.InvariantForms) ⊗ₜ[ℂ] v) by
      rw [smul_tmul', smul_eq_mul, mul_one], map_smul, block_smul hM,
      if_neg (fun e => by subst e; omega), block_apply, locusBaseChange_toLocus,
      LinearMap.baseChange_tmul]
    erw [hM.low A A' h, smul_zero, add_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]

/-- The component lowering `|A|` by one is the contraction. -/
theorem locusEval_block {A A' : Finset ι} (h : A'.card + 1 = A.card) (y : S.LocusForms Z V)
    (T : Finset (Root n ℓ)) (z : Z) :
    S.locusEval Z V (block D Φ A A' y) T z =
      ((-1 : ℂ) ^ T.card * koszulCoeff (fun a => (row a : S.Point → ℂ)) z.1 A A') •
        S.locusEval Z V y T z := by
  obtain ⟨x, rfl⟩ := (S.vanishingForms Z V).mkQ_surjective y
  induction x with
  | zero => simp
  | tmul ω v =>
    rw [show ω ⊗ₜ[ℂ] v = ω • ((1 : S.InvariantForms) ⊗ₜ[ℂ] v) by
      rw [smul_tmul', smul_eq_mul, mul_one], map_smul, block_smul hM,
      if_neg (fun e => by subst e; omega), zero_add,
      locusEval_smul_of_single (g := fun w : Z =>
        koszulCoeff (fun a => (row a : S.Point → ℂ)) w.1 A A' • v) ?_,
      locusEval_smul_of_single (g := fun _ : Z => v) (locusEval_one_tmul v)]
    · simp [ScalarForms.coeff_parity, Forms.totalSign, smul_smul, mul_assoc]
      congr 1
      ring
    funext U w
    rw [block_apply, locusBaseChange_toLocus, LinearMap.baseChange_tmul, locusEval_locusBaseChange,
      hM.lead A A' h v U w]
    by_cases hU : U = ∅
    · subst hU
      simp [Forms.single_apply_self]
    · simp [hU, Forms.single_apply_ne hU]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, map_add, Pi.add_apply, Pi.add_apply, Pi.add_apply,
      Pi.add_apply, ha, hb, smul_add]

variable (hP : IsRelativePresentation S Z Z₂ row)
include hP

/-- The components into `θ^∅` vanish on `Z₂`. -/
theorem restrict_block_empty {A : Finset ι} (hA : A ≠ ∅) (y : S.LocusForms Z V) :
    S.locusRestrict V hP.le (block D Φ A ∅ y) = 0 := by
  have hA' := Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 hA)
  rcases (show A.card = 1 ∨ 1 < A.card by omega) with h | h
  · refine ext_locusEval fun T z => ?_
    rw [locusEval_locusRestrict, locusEval_block hM (by simp [h]), koszulCoeff,
      Finset.sum_eq_zero fun a _ => by simp [hP.vanishes a z.1 z.2], mul_zero, zero_smul, map_zero]
    rfl
  · rw [block_eq_zero hM (by simpa using h), map_zero]

/-- The operator induced on the forms on `Z₂` with values in `V`. -/
def bottomTotal : Module.End ℂ (S.LocusForms Z₂ V) :=
  ((S.vanishingForms Z₂ V).restrictScalars ℂ).liftQ
    ((S.locusRestrict V hP.le).restrictScalars ℂ ∘ₗ block D Φ ∅ ∅ ∘ₗ
      (S.toLocus Z V).restrictScalars ℂ)
    (fun x hx => LinearMap.mem_ker.2 <| vanishingForms_induction
      (p := fun x => S.locusRestrict V hP.le (block D Φ ∅ ∅ (S.toLocus Z V x)) = 0)
      (fun a b ha hb => by rw [map_add, map_add, map_add, ha, hb, add_zero]) (by simp)
      (fun ω v hω => by
        rw [show ω ⊗ₜ[ℂ] v = ω • ((1 : S.InvariantForms) ⊗ₜ[ℂ] v) by
          rw [smul_tmul', smul_eq_mul, mul_one], map_smul, block_smul hM, if_pos rfl, map_add,
          map_smul, map_smul, smul_eq_zero_of_vanishes
            (fun T z hz => coeff_invariantCe_eq_zero hω T hz),
          smul_eq_zero_of_vanishes (fun T z hz => by
            simp [ScalarForms.coeff_parity, Forms.totalSign, hω T z hz]), add_zero]) hx) ∘ₗ
    (Submodule.Quotient.restrictScalarsEquiv ℂ (S.vanishingForms Z₂ V)).symm.toLinearMap

theorem bottomTotal_restrict (y : S.LocusForms Z V) :
    bottomTotal hM hP (S.locusRestrict V hP.le y) =
      S.locusRestrict V hP.le (block D Φ ∅ ∅ y) := by
  obtain ⟨x, rfl⟩ := (S.vanishingForms Z V).mkQ_surjective y
  rfl

omit hP in
theorem componentAt_action (x : ScaledTorus n ℓ × ℤˣ) (A : Finset ι) (w : W) :
    componentAt Φ A (ρ x w) =
      componentAt Φ A (ρ x (monomialAt Φ A (componentAt Φ A w))) := by
  conv_lhs => rw [← sum_monomialAt_componentAt Φ w, map_sum, map_sum]
  exact Finset.sum_eq_single A (fun B _ hB => hM.graded x B A hB _) (by simp)

omit hP in
/-- The torus and the parity on the coefficients of `θ^∅`. -/
def bottomAction : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ V where
  toFun x := componentAt Φ ∅ ∘ₗ ρ x ∘ₗ monomialAt Φ ∅
  map_one' := LinearMap.ext fun v => by simp [componentAt_monomialAt_self]
  map_mul' x y := LinearMap.ext fun v => by
    simp only [map_mul, LinearMap.comp_apply, Module.End.mul_apply]
    exact componentAt_action hM x ∅ _

omit hP in
theorem bottomAction_componentAt (x : ScaledTorus n ℓ × ℤˣ) (w : W) :
    bottomAction hM x (componentAt Φ ∅ w) = componentAt Φ ∅ (ρ x w) :=
  (componentAt_action hM x ∅ w).symm

omit hP in
theorem iSup_weightVectors_bottomAction : ⨆ χ, weightVectors (bottomAction hM) χ = ⊤ := by
  refine eq_top_iff.2 fun v _ => ?_
  rw [← componentAt_monomialAt_self Φ ∅ v]
  have hw : monomialAt Φ ∅ v ∈ ⨆ χ, weightVectors ρ χ := hM.diagonalisable ▸ Submodule.mem_top
  generalize monomialAt Φ ∅ v = w at hw
  induction hw using Submodule.iSup_induction' with
  | mem χ w hw =>
    exact Submodule.mem_iSup_of_mem χ fun s => by
      rw [bottomAction_componentAt hM, hw s, map_smul]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb

variable (Φ) in
/-- The coefficient of `θ^∅` on `Z₂`. -/
def augmentation : S.LocusForms Z W →ₗ[ℂ] S.LocusForms Z₂ V :=
  (S.locusRestrict V hP.le ∘ₗ coeff Φ Z ∅).restrictScalars ℂ

omit hM in
theorem augmentation_apply (y : S.LocusForms Z W) :
    augmentation Φ hP y = S.locusRestrict V hP.le (coeff Φ Z ∅ y) :=
  rfl

/-- The augmentation commutes with the operators. -/
theorem augmentation_operator (y : S.LocusForms Z W) :
    bottomTotal hM hP (augmentation Φ hP y) = augmentation Φ hP (D y) := by
  rw [augmentation_apply, augmentation_apply, bottomTotal_restrict, coeff_operator, map_sum,
    Finset.sum_eq_single ∅ (fun A _ hA => restrict_block_empty hM hP hA _) (by simp)]

omit hM in
theorem exists_augmentation_eq (y : S.LocusForms Z₂ V) : ∃ x, augmentation Φ hP x = y := by
  obtain ⟨x, rfl⟩ := (S.vanishingForms Z₂ V).mkQ_surjective y
  exact ⟨place Φ Z ∅ (S.toLocus Z V x), by rw [augmentation_apply, coeff_place_self]; rfl⟩

/-- The forms on `Z₂` with values in `V` are a semilinear factorisation. -/
theorem isSemilinearFactor_bottomTotal :
    IsSemilinearFactor ScalarForms.parity S.invariantCe P (bottomTotal hM hP) where
  map_smul ω y := by
    obtain ⟨x, rfl⟩ := exists_augmentation_eq (Φ := Φ) hP y
    have h : ∀ (α : S.InvariantForms) z,
        augmentation Φ hP (α • z) = α • augmentation Φ hP z := fun α z => by
      simp [augmentation_apply]
    rw [← h, augmentation_operator, hM.semilinear.map_smul, map_add, h, h, augmentation_operator]
  sq y := by
    obtain ⟨x, rfl⟩ := exists_augmentation_eq (Φ := Φ) hP y
    rw [augmentation_operator, augmentation_operator, hM.semilinear.sq, augmentation_apply,
      augmentation_apply, map_smul, map_smul]

/-- The augmentation intertwines the actions. -/
theorem intertwinesUpTo_augmentation :
    IntertwinesUpTo (S.locusAction Z ρ) (S.locusAction Z₂ (bottomAction hM)) 1
      (augmentation Φ hP) := fun s y => by
  rw [MonoidHom.one_apply, Units.val_one, one_smul, augmentation_apply, augmentation_apply,
    locusBaseChange_locusAction (ρ' := bottomAction hM)
      (fun w => (bottomAction_componentAt hM s w).symm), locusRestrict_locusAction]

/-- The induced operator has the weight of `t`. -/
theorem intertwinesUpTo_bottomTotal :
    IntertwinesUpTo (S.locusAction Z₂ (bottomAction hM)) (S.locusAction Z₂ (bottomAction hM))
      (degreeCharacter n ℓ 1) (bottomTotal hM hP) := fun s y => by
  obtain ⟨x, rfl⟩ := exists_augmentation_eq (Φ := Φ) hP y
  have h := intertwinesUpTo_augmentation hM hP
  simp only [IntertwinesUpTo, MonoidHom.one_apply, Units.val_one, one_smul] at h
  rw [augmentation_operator, h, hM.weight s x, map_smul, h, augmentation_operator]

/-- The augmentation is a map of semilinear modules. -/
theorem isModuleHom_augmentation :
    IsModuleHom (Ω := S.InvariantForms) (S.locusAction Z ρ)
      (S.locusAction Z₂ (bottomAction hM)) D (bottomTotal hM hP) (augmentation Φ hP) where
  map_smul' ω y := by simp [augmentation_apply]
  comm := augmentation_operator hM hP
  intertwines := intertwinesUpTo_augmentation hM hP

omit hM hP

/-- The cone of the augmentation. -/
abbrev Cone (Z Z₂ : SubMulAction (EquivGroup G n ℓ) S.Point) (W V : Type*) [AddCommGroup W]
    [Module ℂ W] [AddCommGroup V] [Module ℂ V] : Type _ :=
  S.LocusForms Z₂ V ×
    Twisted (ScalarForms.parity (I := Root n ℓ) (R := S.leftInvariants)) (S.LocusForms Z W)

omit [Fintype ι] [LinearOrder ι] in
theorem coeff_degreePart (i : ℤ) (A : Finset ι) (y : S.LocusForms Z W) :
    coeff Φ Z A (S.locusBaseChange Z (degreePart Φ i) y) =
      if (A.card : ℤ) = i then coeff Φ Z A y else 0 :=
  ext_locusEval fun T z => by
    rw [locusEval_locusBaseChange, locusEval_locusBaseChange, componentAt_degreePart]
    split_ifs <;> simp

variable (Φ Z Z₂) in
/-- The grading of the cone by `|A|`, the forms on `Z₂` in degree `-1`. -/
def coneGrading : FiniteGrading (Cone Z Z₂ W V) where
  lo := -1
  hi := Fintype.card ι + 1
  π i :=
    { toFun := fun y => (if i = -1 then y.1 else 0, toTwisted _ _
        (S.locusBaseChange Z (degreePart Φ i) ((toTwisted _ _).symm y.2)))
      map_zero' := by simp
      map_add' := fun y y' => by refine Prod.ext ?_ ?_ <;> simp [ite_add_ite] }
  π_self i y := by
    refine Prod.ext ?_ ((toTwisted _ _).symm.injective (ext_coeff (Φ := Φ) fun A => ?_))
    · show (if i = -1 then (if i = -1 then y.1 else 0) else 0) = _
      split_ifs <;> rfl
    · simp only [coeff_degreePart, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        LinearEquiv.symm_apply_apply]
      split_ifs <;> rfl
  π_of_ne {i j} hij y := by
    refine Prod.ext ?_ ((toTwisted _ _).symm.injective (ext_coeff (Φ := Φ) fun A => ?_))
    · show (if i = -1 then (if j = -1 then y.1 else 0) else 0) = (0 : S.LocusForms Z₂ V)
      split_ifs with h h' <;> first | omega | rfl
    · simp only [coeff_degreePart, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        LinearEquiv.symm_apply_apply, Prod.snd_zero, map_zero]
      split_ifs with h h' <;> first | omega | rfl
  π_eq_zero {i} hi y := by
    refine Prod.ext ?_ ((toTwisted _ _).symm.injective (ext_coeff (Φ := Φ) fun A => ?_))
    · exact if_neg (by omega)
    · have : (A.card : ℤ) ≠ i := by
        have := Finset.card_le_univ A
        omega
      simp [coeff_degreePart, this]
  sum_π y := by
    refine Prod.ext ?_ ((toTwisted _ _).symm.injective (ext_coeff (Φ := Φ) fun A => ?_))
    · rw [Prod.fst_sum]
      show ∑ i ∈ _, (if i = -1 then y.1 else 0) = y.1
      rw [Finset.sum_ite_eq', if_pos (by simp; omega)]
    · have := Finset.card_le_univ A
      simp only [Prod.snd_sum, map_sum, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        LinearEquiv.symm_apply_apply, coeff_degreePart]
      rw [Finset.sum_ite_eq, if_pos (by simp; omega)]

theorem coneGrading_apply (i : ℤ) (y : S.LocusForms Z₂ V) (x : S.LocusForms Z W) :
    (coneGrading Z Z₂ Φ).π i (y, toTwisted _ _ x) =
      (if i = -1 then y else 0, toTwisted _ _ (S.locusBaseChange Z (degreePart Φ i) x)) :=
  rfl

/-- The projections are linear over the forms. -/
theorem coneGrading_smul (i : ℤ) (ω : S.InvariantForms) (y : Cone Z Z₂ W V) :
    (coneGrading Z Z₂ Φ).π i (ω • y) = ω • (coneGrading Z Z₂ Φ).π i y := by
  obtain ⟨y, x⟩ := y
  obtain ⟨x, rfl⟩ := (toTwisted _ _).surjective x
  rw [Prod.smul_mk, smul_toTwisted, coneGrading_apply, coneGrading_apply, Prod.smul_mk,
    smul_toTwisted, map_smul, smul_ite, smul_zero]

/-- The projections are linear over `ℂ`. -/
theorem coneGrading_smul_const (i : ℤ) (c : ℂ) (y : Cone Z Z₂ W V) :
    (coneGrading Z Z₂ Φ).π i (c • y) = c • (coneGrading Z Z₂ Φ).π i y := by
  rw [← algebraMap_smul S.InvariantForms c y, coneGrading_smul, algebraMap_smul]

include hM in
/-- The projections commute with the torus and the parity. -/
theorem coneAction_coneGrading (ρ' : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ V) (i : ℤ)
    (x : ScaledTorus n ℓ × ℤˣ) (y : Cone Z Z₂ W V) :
    moduleConeAction ScalarForms.parity (degreeCharacter n ℓ 1) (S.locusAction Z₂ ρ')
        (S.locusAction Z ρ) x ((coneGrading Z Z₂ Φ).π i y) =
      (coneGrading Z Z₂ Φ).π i (moduleConeAction ScalarForms.parity (degreeCharacter n ℓ 1)
        (S.locusAction Z₂ ρ') (S.locusAction Z ρ) x y) := by
  obtain ⟨y, v⟩ := y
  obtain ⟨v, rfl⟩ := (toTwisted _ _).surjective v
  have hdeg : ∀ w, degreePart Φ i (ρ x w) = ρ x (degreePart Φ i w) := fun w =>
    Φ.injective (funext fun A => by
      show componentAt Φ A _ = componentAt Φ A _
      rw [componentAt_degreePart, componentAt_action hM x A (degreePart Φ i w),
        componentAt_degreePart]
      split_ifs
      · exact componentAt_action hM x A w
      · simp)
  rw [coneGrading_apply, moduleConeAction_apply, moduleConeAction_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  refine Prod.ext ?_ ((toTwisted _ _).symm.injective ?_)
  · show S.locusAction Z₂ ρ' x (if i = -1 then y else 0) =
      (if i = -1 then S.locusAction Z₂ ρ' x y else 0)
    split_ifs <;> simp
  · simp [coneGrading, ← locusBaseChange_locusAction hdeg, LinearMap.map_smul_of_tower]

include hM

/-- In degree one less only the contraction is left. -/
theorem locusEval_leading {x : S.LocusForms Z W} {i : ℤ}
    (hx : ∀ A : Finset ι, (A.card : ℤ) ≠ i → coeff Φ Z A x = 0) {A' : Finset ι}
    (hA' : (A'.card : ℤ) + 1 = i) (T : Finset (Root n ℓ)) (z : Z) :
    S.locusEval Z V (coeff Φ Z A' (D x)) T z =
      (-1 : ℂ) ^ T.card • KoszulForms.contraction (fun a => (row a : S.Point → ℂ) z.1) Finset.univ
        (fun A => S.locusEval Z V (coeff Φ Z A x) T z) A' := by
  rw [coeff_operator, map_sum, Finset.sum_apply, Finset.sum_apply, ← sum_mul_koszulCoeff,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  by_cases hA : (A.card : ℤ) = i
  · rw [locusEval_block hM (by omega), mul_smul]
  · simp [hx A hA]

include hP

/-- The operator of the cone lowers the degree by at most one. -/
theorem coneOperator_low (i j : ℤ) (hij : j < i + (-1)) (y : Cone Z Z₂ W V) :
    (coneGrading Z Z₂ Φ).π j (moduleConeOperator ScalarForms.parity (bottomTotal hM hP) D
      (augmentation Φ hP) ((coneGrading Z Z₂ Φ).π i y)) = 0 := by
  obtain ⟨y, x⟩ := y
  obtain ⟨x, rfl⟩ := (toTwisted _ _).surjective x
  rw [coneGrading_apply, moduleConeOperator_apply, LinearEquiv.symm_apply_apply, ← map_neg,
    coneGrading_apply]
  refine Prod.ext ?_ ((toTwisted _ _).symm.injective (ext_coeff (Φ := Φ) fun A' => ?_))
  · simp only [Prod.fst_zero]
    split_ifs with hj hi
    · omega
    · rw [map_zero, zero_add, augmentation_apply, coeff_degreePart,
        if_neg (by simp only [Finset.card_empty, Nat.cast_zero]; omega), map_zero]
    · rfl
  · simp only [LinearEquiv.symm_apply_apply, coeff_degreePart, Prod.snd_zero, map_zero, map_neg]
    split_ifs with hA'
    · rw [coeff_operator, Finset.sum_eq_zero, neg_zero]
      intro A _
      rw [coeff_degreePart]
      split_ifs with hA
      · rw [block_eq_zero hM (by omega)]
      · simp
    · simp

/-- The lowest component of the cone of the augmentation is exact. -/
theorem coneOperator_exact (i : ℤ) (y : Cone Z Z₂ W V) (hy : (coneGrading Z Z₂ Φ).π i y = y)
    (hcyc : (coneGrading Z Z₂ Φ).π (i + (-1)) (moduleConeOperator ScalarForms.parity
      (bottomTotal hM hP) D (augmentation Φ hP) y) = 0) :
    ∃ w, (coneGrading Z Z₂ Φ).π i (moduleConeOperator ScalarForms.parity (bottomTotal hM hP) D
      (augmentation Φ hP) ((coneGrading Z Z₂ Φ).π (i - (-1)) w)) = y := by
  obtain ⟨y, x⟩ := y
  obtain ⟨x, rfl⟩ := (toTwisted _ _).surjective x
  rw [coneGrading_apply, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at hy
  rw [moduleConeOperator_apply, LinearEquiv.symm_apply_apply, ← map_neg, coneGrading_apply,
    Prod.mk_eq_zero, LinearEquiv.map_eq_zero_iff] at hcyc
  have hx : ∀ A : Finset ι, (A.card : ℤ) ≠ i → coeff Φ Z A x = 0 := fun A hA => by
    rw [← hy.2, coeff_degreePart, if_neg hA]
  by_cases hi : i = -1
  · subst hi
    obtain ⟨w, rfl⟩ := (S.vanishingForms Z₂ V).mkQ_surjective y
    refine ⟨(0, toTwisted _ _ (place Φ Z ∅ (S.toLocus Z V w))), ?_⟩
    rw [coneGrading_apply, moduleConeOperator_apply, LinearEquiv.symm_apply_apply, ← map_neg,
      coneGrading_apply]
    refine Prod.ext ?_ ((toTwisted _ _).symm.injective (ext_coeff (Φ := Φ) fun A => ?_))
    · simp [augmentation_apply, coeff_degreePart, coeff_place_self]
      rfl
    · simp only [LinearEquiv.symm_apply_apply, coeff_degreePart]
      rw [if_neg (by omega), hx A (by omega)]
  obtain ⟨j, rfl⟩ | hneg : (∃ j : ℕ, (j : ℤ) = i) ∨ i < -1 := by
    rcases lt_or_ge i (-1) with h | h
    · exact Or.inr h
    · exact Or.inl ⟨i.toNat, Int.toNat_of_nonneg (by omega)⟩
  swap
  · have hx0 : x = 0 := ext_coeff (Φ := Φ) fun A => by rw [hx A (by omega), map_zero]
    refine ⟨0, ?_⟩
    rw [map_zero, map_zero, map_zero, hx0, map_zero]
    exact Prod.ext (by rw [← hy.1, if_neg hi]; rfl) rfl
  have hy0 : y = 0 := by rw [← hy.1, if_neg hi]
  subst hy0
  classical
  have hlift : ∀ A, ∃ r : S.InvariantForms ⊗[ℂ] V,
      S.toLocus Z V r = coeff Φ Z A x ∧ (A.card ≠ j → r = 0) := fun A => by
    by_cases hA : A.card = j
    · obtain ⟨r, hr⟩ := (S.vanishingForms Z V).mkQ_surjective (coeff Φ Z A x)
      exact ⟨r, hr, fun h => absurd hA h⟩
    · exact ⟨0, by rw [map_zero, hx A (by omega)], fun _ => rfl⟩
  choose r hr hr0 using hlift
  let b := Module.Free.chooseBasis ℂ V
  let co : Finset ι → Module.Free.ChooseBasisIndex ℂ V → S.InvariantForms := fun A k =>
    TensorProduct.equivFinsuppOfBasisRight b (r A) k
  have hco : ∀ A k T (z : Z), (co A k).coeff T z.1 =
      b.coord k (S.locusEval Z V (coeff Φ Z A x) T z) := fun A k T z => by
    rw [← hr, locusEval_toLocus]
    exact coord_tensorToForms b _ k T z.1
  choose c hc using fun (k : Module.Free.ChooseBasisIndex ℂ V) (T : Finset (Root n ℓ)) =>
    show ∃ c : Finset ι → S.leftInvariants, ∀ A, (c A : S.Point → ℂ) = (co A k).coeff T from
    ⟨fun A => ⟨(co A k).coeff T, regularMaps_complex.1 ((co A k).coeff_mem T)⟩, fun A => rfl⟩
  have hsol : ∀ k T, ∃ v : Finset ι → S.leftInvariants, (∀ A, A.card ≠ j + 1 → v A = 0) ∧
      ∀ z ∈ Z, ∀ A', A'.card = j → KoszulForms.contraction (fun a => (row a : S.Point → ℂ) z)
        Finset.univ (fun A => (v A : S.Point → ℂ) z) A' = (c k T A' : S.Point → ℂ) z := fun k T => by
    refine hP.exact j (c k T) (fun A hA => Subtype.ext (funext fun z => ?_))
      (fun h0 z hz => ?_) fun _ z hz A' hA' => ?_
    · simp [hc, co, hr0 A hA]
    · subst h0
      have h := hcyc.1
      rw [if_pos (by simp), map_zero, zero_add, augmentation_apply] at h
      have h' : S.locusEval Z₂ V (S.locusRestrict V hP.le (coeff Φ Z ∅ x)) T ⟨z, hz⟩ = 0 := by
        rw [h, map_zero]
        rfl
      rw [locusEval_locusRestrict] at h'
      rw [hc]
      exact (hco ∅ k T ⟨z, hP.le hz⟩).trans (by rw [h', map_zero])
    · have h := congrArg (fun w => S.locusEval Z V (coeff Φ Z A' w) T ⟨z, hz⟩) hcyc.2
      simp only [map_neg, map_zero, Pi.zero_apply, Pi.neg_apply, coeff_degreePart,
        if_pos (show (A'.card : ℤ) = (j : ℤ) + -1 by omega), neg_eq_zero,
        locusEval_leading hM hx (show (A'.card : ℤ) + 1 = j by omega),
        smul_eq_zero, pow_eq_zero_iff', neg_ne_zero.2 (one_ne_zero (α := ℂ)), false_and,
        false_or] at h
      have h' := congrArg (b.coord k) h
      rw [KoszulAugmentation.map_contraction, map_zero] at h'
      simpa only [hc, ← hco] using h'
  choose v hv hv' using hsol
  let K : Finset (Module.Free.ChooseBasisIndex ℂ V) := Finset.univ.biUnion fun A =>
    (TensorProduct.equivFinsuppOfBasisRight b (r A)).support
  let ω : Module.Free.ChooseBasisIndex ℂ V → Finset ι → S.InvariantForms := fun k A =>
    ScalarForms.mk (fun T => -((-1 : ℂ) ^ T.card • (v k T A : S.Point → ℂ)))
      fun T => Submodule.neg_mem _ (Submodule.smul_mem _ _ (regularMaps_complex.2 (v k T A).2))
  let u : Finset ι → S.LocusForms Z V := fun A => S.toLocus Z V (∑ k ∈ K, ω k A ⊗ₜ b k)
  refine ⟨(0, toTwisted _ _ (∑ A, place Φ Z A (u A))), ?_⟩
  rw [coneGrading_apply, moduleConeOperator_apply, LinearEquiv.symm_apply_apply, ← map_neg,
    coneGrading_apply]
  refine Prod.ext (by simp [hi]) ((toTwisted _ _).symm.injective (ext_coeff (Φ := Φ) fun A' => ?_))
  simp only [LinearEquiv.symm_apply_apply, coeff_degreePart, map_neg]
  by_cases hA' : (A'.card : ℤ) = j
  · rw [if_pos hA']
    refine ext_locusEval fun T z => b.ext_elem fun k => ?_
    have hu : ∀ A, coeff Φ Z A (S.locusBaseChange Z (degreePart Φ ((j : ℤ) - (-1)))
        (∑ B, place Φ Z B (u B))) = if (A.card : ℤ) = j - -1 then u A else 0 := fun A => by
      rw [coeff_degreePart, map_sum, Finset.sum_eq_single A
        (fun B _ hB => coeff_place_of_ne hB.symm _) (by simp), coeff_place_self]
    have hk : ∀ A, b.coord k (S.locusEval Z V
        (coeff Φ Z A (S.locusBaseChange Z (degreePart Φ ((j : ℤ) - (-1)))
          (∑ B, place Φ Z B (u B)))) T z) =
        if k ∈ K then (ω k A).coeff T z.1 else 0 := fun A => by
      rw [hu]
      split_ifs with hA hk
      · show b.coord k (tensorToForms (Root n ℓ) S.leftInvariants V (∑ k ∈ K, ω k A ⊗ₜ b k) T z.1) = _
        simp [Finsupp.single_apply, hk]
      · show b.coord k (tensorToForms (Root n ℓ) S.leftInvariants V (∑ k ∈ K, ω k A ⊗ₜ b k) T z.1) = _
        simp [Finsupp.single_apply, hk]
      · show b.coord k _ = -((-1 : ℂ) ^ T.card • (v k T A : S.Point → ℂ) z.1)
        rw [hv k T A (by omega)]
        simp
      · simp
    show b.coord k _ = b.coord k _
    simp only [map_neg, Pi.neg_apply]
    rw [locusEval_leading hM (i := (j : ℤ) - (-1)) (fun A hA => by
      rw [hu, if_neg hA]) (by omega), map_smul, KoszulAugmentation.map_contraction]
    simp only [hk, ← hco]
    by_cases hkK : k ∈ K
    · have hlin : KoszulForms.contraction (fun a => (row a : S.Point → ℂ) z.1) Finset.univ
          (fun A => if k ∈ K then (ω k A).coeff T z.1 else 0) A' =
          -((-1 : ℂ) ^ T.card * (c k T A' : S.Point → ℂ) z.1) := by
        have hfun : (fun A => if k ∈ K then (ω k A).coeff T z.1 else 0) =
            (-(-1 : ℂ) ^ T.card) • fun A => (v k T A : S.Point → ℂ) z.1 := funext fun A => by
          rw [if_pos hkK]
          show -((-1 : ℂ) ^ T.card • (v k T A : S.Point → ℂ) z.1) = _
          simp
        rw [← hv' k T z.1 z.2 A' (by omega), hfun, map_smul]
        simp
      rw [hlin, hc]
      simp [← mul_assoc, ← mul_pow]
    · have h0 : co A' k = 0 := Finsupp.notMem_support_iff.1 fun h =>
        hkK (Finset.mem_biUnion.2 ⟨A', Finset.mem_univ _, h⟩)
      simp [hkK, h0, KoszulForms.contraction_apply]
  · rw [if_neg hA', neg_zero, hx A' hA']

omit hP in
theorem iSup_weightVectors_locusAction_bottom :
    ⨆ ψ, weightVectors (S.locusAction Z₂ (bottomAction hM)) ψ = ⊤ :=
  iSup_weightVectors_locusAction (iSup_weightVectors_bottomAction hM)

/-- The cone of the augmentation is acyclic from every free factorisation. -/
theorem isTotallyAcyclicFrom_augmentation {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    {ρQ : ScaledTorus n ℓ × ℤˣ →* Module.End ℂ Q}
    {DQ : Module.End ℂ (S.InvariantForms ⊗[ℂ] Q)} (hPpar : ScalarForms.parity P = P)
    (hρQ : ⨆ χ, weightVectors ρQ χ = ⊤)
    (hwQ : IntertwinesUpTo (tensorAction S.invariantAction ρQ)
      (tensorAction S.invariantAction ρQ) (degreeCharacter n ℓ 1) DQ)
    (hQ : IsSemilinearFactor ScalarForms.parity S.invariantCe P DQ) :
    IsTotallyAcyclicFrom ScalarForms.parity (degreeCharacter n ℓ 1) ρQ DQ
      (moduleConeAction (ScalarForms.parity (I := Root n ℓ) (R := S.leftInvariants))
        (degreeCharacter n ℓ 1) (S.locusAction Z₂ (bottomAction hM)) (S.locusAction Z ρ))
      (moduleConeOperator ScalarForms.parity (bottomTotal hM hP) D (augmentation Φ hP)) :=
  isTotallyAcyclicFrom_of_leading
    (moduleConeAction_smul (locusAction_smul _) (locusAction_smul _) parity_invariantAction)
    iSup_weightVectors_invariantAction invariantAction_one hρQ
    (iSup_weightVectors_moduleConeAction (iSup_weightVectors_locusAction_bottom hM)
      (iSup_weightVectors_locusAction hM.diagonalisable))
    (intertwinesUpTo_moduleConeOperator (intertwinesUpTo_bottomTotal hM hP) hM.weight
      (intertwinesUpTo_augmentation hM hP))
    hwQ ScalarForms.parity_parity parity_invariantCe hPpar parity_invariantAction
    (isSemilinearFactor_moduleConeOperator (isSemilinearFactor_bottomTotal hM hP) hM.semilinear
      ScalarForms.parity_parity parity_invariantCe hPpar (isModuleHom_augmentation hM hP))
    hQ (coneGrading Z Z₂ Φ) coneGrading_smul_const (coneAction_coneGrading hM _)
    (fun ω i j hij y => by rw [coneGrading_smul, (coneGrading Z Z₂ Φ).π_of_ne hij.ne, smul_zero])
    (by norm_num) (coneOperator_low hM hP) (coneOperator_exact hM hP)

end RelativeAugmentation

end MatrixFactorization
