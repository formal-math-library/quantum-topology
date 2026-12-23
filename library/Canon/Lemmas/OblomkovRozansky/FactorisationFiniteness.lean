/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.WeightedCechLeading
import Canon.Lemmas.OblomkovRozansky.CoordinateSection
import Canon.Lemmas.OblomkovRozansky.FactorisationHomology

/-!
# Finiteness of the Čech complex of a factorization of zero

For a factorization of `0` on a space with trivial left group the cochains are the forms with
values in regular maps, and the total operator is the differential without generators, the
differential of the operators of the roots, and corrections that raise the degree of forms by two
or more.  So the homology of the Čech complex is finite-dimensional in every weight as soon as
that of the forms of the homology of the differential without generators is.

## Main results

* `MatrixFactorization.EquivariantFactorization.finiteDimensional_cechModule_homology`.
-/

noncomputable section

open OblomkovRozansky LocalizedCech LocalizedCech.WeightedModule MvPolynomial

namespace MatrixFactorization

variable {n ℓ : ℕ}

-- nested instance problems for quotients of submodules of the regular maps
set_option maxSynthPendingDepth 3

theorem formWeight_counter (T : Finset (Root n ℓ)) (x : ScaledTorus n ℓ × ℤˣ) (r : ℂˣ) :
    formWeight T ((x, r) : FormsTorus n ℓ) = formWeight T ((x, 1) : FormsTorus n ℓ) * r ^ T.card := by
  simp [formWeight, generatorWeight, Finset.prod_mul_distrib]

theorem formWeight_one_right {G : Type} [Group G] (T : Finset (Root n ℓ)) (s : ScaledTorus n ℓ) (u : ℤˣ) :
    formWeight T (((s, u), 1) : FormsTorus n ℓ) =
      monomialWeight G T ((1 : G), s) * Units.map (Int.castRingHom ℂ).toMonoidHom u ^ T.card := by
  simp [formWeight, generatorWeight, monomialWeight, rootWeight, rootScale,
    Finset.prod_mul_distrib]

namespace EquivariantFactorization

variable {R₀ : Subalgebra ℂ (Unit → ℂ)} {S : BorelSpace Unit R₀ n ℓ} {F : S.Point → ℂ} (P : MixedFactorization S F)
  {ι : Type} [LinearOrder ι] (φ : S.CoverFamily ι)

/-- The regular maps with the operators of the roots. -/
def regularOperators : RootOperators S where
  carrier := S.regularModule P.carrier
  action := P.valueAction
  action_smul := P.valueAction_smul
  iSup_weightVectors := P.iSup_weightVectors_valueAction
  operator := P.rootOp
  operator_smul := P.rootOp_smul
  operator_action := P.rootOp_valueAction

/-- The cycles of the differential without generators with the operators of the roots. -/
def cycleOperators (hF : F = 0) : RootOperators S where
  carrier := LinearMap.ker P.baseOp
  action := P.cycleAction
  action_smul x f m := Subtype.ext (P.valueAction_smul x f m.1)
  iSup_weightVectors := iSup_weightVectors_restrictAction _ _ fun v _ =>
    orbit_mem_span_characters P.iSup_weightVectors_valueAction v
  operator := P.cycleOperator hF
  operator_smul a f m := Subtype.ext (P.rootOp_smul a f m.1)
  operator_action a x m := Subtype.ext (P.rootOp_valueAction a x m.1)

-- the carriers of the modules of forms are functions to regular maps only up to unfolding
set_option backward.isDefEq.respectTransparency false

/-- The forms with regular values are the fixed cochains. -/
def formsEquiv : ((P.regularOperators).formsModule φ).carrier ≃ₗ[MvPolynomial ι ℂ]
    (P.cechModule φ).carrier where
  toFun m := (⟨fun T => (m T).1, BorelSpace.mem_fixedCochains_unit.2 fun T => (m T).2⟩ :
    S.fixedCochains P.rep)
  invFun m := fun T => ⟨m.1 T, m.2.1 T⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The forms of degree `z`. -/
def formsDegreeProj (z : ℤ) :
    Module.End (MvPolynomial ι ℂ) ((P.regularOperators).formsModule φ).carrier where
  toFun m := fun T => if (T.card : ℤ) = z then m T else 0
  map_add' m m' := funext fun T => by
    show (if (T.card : ℤ) = z then m T + m' T else 0) = (if _ then m T else 0) + if _ then m' T else 0
    split_ifs <;> simp
  map_smul' p m := funext fun T => by
    show (if (T.card : ℤ) = z then φ.evalRing p • m T else 0) =
      φ.evalRing p • if (T.card : ℤ) = z then m T else 0
    split_ifs <;> simp

omit [LinearOrder ι] in
theorem formsDegreeProj_apply (z : ℤ) (m : ((P.regularOperators).formsModule φ).carrier)
    (T : Finset (Root n ℓ)) :
    P.formsDegreeProj φ z m T = if (T.card : ℤ) = z then m T else 0 :=
  rfl

/-- The differential without generators on forms, with the sign of the degree. -/
def formsBaseOp :
    Module.End (MvPolynomial ι ℂ) ((P.regularOperators).formsModule φ).carrier where
  toFun m := fun T => (-1 : ℂ) ^ T.card • P.baseOp (m T)
  map_add' m m' := funext fun T => by
    show (-1 : ℂ) ^ T.card • P.baseOp (m T + m' T) = _
    rw [map_add, smul_add]
    rfl
  map_smul' p m := funext fun T => by
    show (-1 : ℂ) ^ T.card • P.baseOp (φ.evalRing p • m T) =
      φ.evalRing p • (-1 : ℂ) ^ T.card • P.baseOp (m T)
    rw [map_smul, smul_comm]

omit [LinearOrder ι] in
theorem formsBaseOp_apply (m : ((P.regularOperators).formsModule φ).carrier)
    (T : Finset (Root n ℓ)) : P.formsBaseOp φ m T = (-1 : ℂ) ^ T.card • P.baseOp (m T) :=
  rfl

omit [LinearOrder ι] in
/-- The actions on the two sides agree, up to the counter. -/
theorem fixedAction_formsEquiv (x : ScaledTorus n ℓ × ℤˣ)
    (m : ((P.regularOperators).formsModule φ).carrier) :
    (P.cechModule φ).action x (P.formsEquiv φ m) =
      P.formsEquiv φ (((P.regularOperators).formsModule φ).action (x, 1) m) := by
  obtain ⟨s, u⟩ := x
  refine Subtype.ext (funext fun T => funext fun z => ?_)
  show (P.fixedAction (s, u) (P.formsEquiv φ m)).1 T z =
    (formWeight T (((s, u), 1) : FormsTorus n ℓ) : ℂ) • (P.valueAction (s, u) (m T)).1 z
  rw [formWeight_one_right (G := Unit)]
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [fixedAction_one_right, valueAction_one, map_one, one_pow, mul_one]
    rfl
  · rw [fixedAction_neg_one, valueAction_neg_one, Units.val_mul, mul_smul, Units.val_pow_eq_pow_val,
      show ((Units.map (Int.castRingHom ℂ).toMonoidHom (-1 : ℤˣ) : ℂˣ) : ℂ) = -1 by simp]
    show (monomialWeight Unit T ((1 : Unit), s) : ℂ) • P.rep (torusIncl Unit n ℓ s)
        ((-1 : ℂ) ^ T.card • P.sign ((m T).1 ((torusIncl Unit n ℓ s)⁻¹ • z))) =
      (monomialWeight Unit T ((1 : Unit), s) : ℂ) • (-1 : ℂ) ^ T.card •
        P.rep (torusIncl Unit n ℓ s) (P.sign ((m T).1 ((torusIncl Unit n ℓ s)⁻¹ • z)))
    rw [map_smul]

omit [LinearOrder ι] in
theorem formsAction_counter (x : ScaledTorus n ℓ × ℤˣ) (r : ℂˣ)
    (m : ((P.regularOperators).formsModule φ).carrier) (T : Finset (Root n ℓ)) :
    ((P.regularOperators).formsModule φ).action (x, r) m T =
      ((r ^ T.card : ℂˣ) : ℂ) • ((P.regularOperators).formsModule φ).action (x, 1) m T := by
  show (formWeight T ((x, r) : FormsTorus n ℓ) : ℂ) • P.valueAction x (m T) =
    ((r ^ T.card : ℂˣ) : ℂ) • (formWeight T ((x, 1) : FormsTorus n ℓ) : ℂ) • P.valueAction x (m T)
  rw [formWeight_counter, smul_smul, mul_comm, Units.val_mul]

omit [LinearOrder ι] in
theorem formsDegreeProj_formsAction (z : ℤ) (y : FormsTorus n ℓ)
    (m : ((P.regularOperators).formsModule φ).carrier) :
    P.formsDegreeProj φ z (((P.regularOperators).formsModule φ).action y m) =
      ((P.regularOperators).formsModule φ).action y (P.formsDegreeProj φ z m) :=
  funext fun T => by
    show (if (T.card : ℤ) = z then (formWeight T y : ℂ) • P.valueAction y.1 (m T) else 0) =
      (formWeight T y : ℂ) • P.valueAction y.1 (if (T.card : ℤ) = z then m T else 0)
    split_ifs <;> simp

omit [LinearOrder ι] in
theorem formsBaseOp_formsAction (y : FormsTorus n ℓ)
    (m : ((P.regularOperators).formsModule φ).carrier) :
    P.formsBaseOp φ (((P.regularOperators).formsModule φ).action y m) =
      (degreeCharacter n ℓ (-1) y.1 : ℂ) •
        ((P.regularOperators).formsModule φ).action y (P.formsBaseOp φ m) :=
  funext fun T => by
    show (-1 : ℂ) ^ T.card • P.baseOp ((formWeight T y : ℂ) • P.valueAction y.1 (m T)) =
      (degreeCharacter n ℓ (-1) y.1 : ℂ) • (formWeight T y : ℂ) •
        P.valueAction y.1 ((-1 : ℂ) ^ T.card • P.baseOp (m T))
    rw [LinearMap.map_smul_of_tower, P.baseOp_valueAction, map_smul, smul_smul, smul_smul,
      smul_smul, smul_smul]
    congr 1
    ring

omit [LinearOrder ι] in
/-- A component of the total operator on forms that vanish two degrees below it. -/
theorem formsEquiv_symm_differential (m : ((P.regularOperators).formsModule φ).carrier)
    {T : Finset (Root n ℓ)} (h : ∀ U, U.card + 2 ≤ T.card → m U = 0) :
    (P.formsEquiv φ).symm ((P.cechModule φ).differential (P.formsEquiv φ m)) T =
      (-1 : ℂ) ^ T.card • P.baseOp (m T) + rootDifferential P.rootOp m T :=
  Subtype.ext <| by
    show P.total (fun U => (m U).1) T = _
    rw [P.total_apply_eq m T, P.higherPart_eq_zero fun U hU => by rw [h U hU]; rfl, add_zero]

omit [LinearOrder ι] in
/-- The differential of forms of a form of degree `z` lives in degree `z + 1`. -/
theorem rootDifferential_formsDegreeProj_eq_zero (z : ℤ)
    (m : ((P.regularOperators).formsModule φ).carrier) {T : Finset (Root n ℓ)}
    (hT : (T.card : ℤ) ≠ z + 1) :
    rootDifferential P.rootOp (P.formsDegreeProj φ z m) T = 0 := by
  rw [rootDifferential_apply_congr P.rootOp (y := 0) fun V hV => ?_, map_zero]
  · rfl
  · rw [formsDegreeProj_apply, if_neg (by omega)]
    rfl

omit [LinearOrder ι] in
theorem conj_formsEquiv_apply
    (f : Module.End (MvPolynomial ι ℂ) ((P.regularOperators).formsModule φ).carrier)
    (m : ((P.regularOperators).formsModule φ).carrier) :
    (P.formsEquiv φ).conj f (P.formsEquiv φ m) = P.formsEquiv φ (f m) := by
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]

/-- The projection to the cochains of a degree of forms. -/
def cochainDegreeProj (z : ℤ) : Module.End (MvPolynomial ι ℂ) (P.cechModule φ).carrier :=
  (P.formsEquiv φ).conj (P.formsDegreeProj φ z)

omit [LinearOrder ι] in
theorem cochainDegreeProj_apply (z : ℤ) (m : ((P.regularOperators).formsModule φ).carrier) :
    P.cochainDegreeProj φ z (P.formsEquiv φ m) =
      P.formsEquiv φ (P.formsDegreeProj φ z m) :=
  P.conj_formsEquiv_apply φ _ m

omit [LinearOrder ι] in
theorem sum_cochainDegreeProj :
    ∑ z ∈ Finset.Ico (0 : ℤ) (Fintype.card (Root n ℓ) + 1 : ℕ), P.cochainDegreeProj φ z = 1 := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨m, rfl⟩ := (P.formsEquiv φ).surjective y
  rw [LinearMap.sum_apply, Module.End.one_apply]
  simp only [cochainDegreeProj_apply]
  rw [← map_sum]
  refine congrArg (P.formsEquiv φ) (funext fun T => ?_)
  refine (Finset.sum_apply T _ _).trans ?_
  show (∑ z ∈ Finset.Ico (0 : ℤ) _, if (T.card : ℤ) = z then m T else 0) = m T
  rw [Finset.sum_ite_eq (Finset.Ico (0 : ℤ) _) (T.card : ℤ) fun _ => m T, if_pos]
  simp only [Finset.mem_Ico]
  have := T.card_le_univ
  omega

omit [LinearOrder ι] in
theorem cochainDegreeProj_mul (z w : ℤ) :
    P.cochainDegreeProj φ z * P.cochainDegreeProj φ w =
      if z = w then P.cochainDegreeProj φ z else 0 := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨m, rfl⟩ := (P.formsEquiv φ).surjective y
  rw [Module.End.mul_apply, cochainDegreeProj_apply, cochainDegreeProj_apply]
  rcases eq_or_ne z w with rfl | hzw
  · rw [if_pos rfl, cochainDegreeProj_apply]
    exact congrArg (P.formsEquiv φ) (funext fun T => by
      show (if (T.card : ℤ) = z then (if (T.card : ℤ) = z then m T else 0) else 0) =
        if (T.card : ℤ) = z then m T else 0
      split_ifs <;> rfl)
  · rw [if_neg hzw, LinearMap.zero_apply, ← map_zero (P.formsEquiv φ)]
    refine congrArg (P.formsEquiv φ) (funext fun T => ?_)
    show (if (T.card : ℤ) = z then (if (T.card : ℤ) = w then m T else 0) else 0) =
      (0 : S.regularModule P.carrier)
    split_ifs with h₁ h₂
    · exact absurd (h₁.symm.trans h₂) hzw
    all_goals rfl

omit [LinearOrder ι] in
/-- The total operator does not lower the degree of forms. -/
theorem cochainDegreeProj_differential_of_lt {z w : ℤ} (hzw : z < w) :
    P.cochainDegreeProj φ z * (P.cechModule φ).differential * P.cochainDegreeProj φ w = 0 := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨m, rfl⟩ := (P.formsEquiv φ).surjective y
  rw [Module.End.mul_apply, Module.End.mul_apply, cochainDegreeProj_apply, cochainDegreeProj,
    LinearMap.zero_apply, LinearEquiv.conj_apply_apply, ← map_zero (P.formsEquiv φ)]
  refine congrArg (P.formsEquiv φ) (funext fun T => ?_)
  rw [formsDegreeProj_apply]
  split_ifs with hT
  · rw [P.formsEquiv_symm_differential φ _ fun V hV => by
        rw [formsDegreeProj_apply, if_neg (by omega)],
      P.rootDifferential_formsDegreeProj_eq_zero φ w m (by omega), formsDegreeProj_apply,
      if_neg (by omega), map_zero, smul_zero, add_zero]
    rfl
  · rfl

omit [LinearOrder ι] in
/-- The component that keeps the degree of forms is the differential without generators. -/
theorem cochainDegreeProj_differential_self (z : ℤ) :
    P.cochainDegreeProj φ z * (P.cechModule φ).differential * P.cochainDegreeProj φ z =
      (P.formsEquiv φ).conj (P.formsBaseOp φ) * P.cochainDegreeProj φ z := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨m, rfl⟩ := (P.formsEquiv φ).surjective y
  rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, cochainDegreeProj_apply,
    conj_formsEquiv_apply, cochainDegreeProj, LinearEquiv.conj_apply_apply]
  refine congrArg (P.formsEquiv φ) (funext fun T => ?_)
  rw [formsDegreeProj_apply]
  split_ifs with hT
  · rw [P.formsEquiv_symm_differential φ _ fun V hV => by
        rw [formsDegreeProj_apply, if_neg (by omega)],
      P.rootDifferential_formsDegreeProj_eq_zero φ z m (by omega), add_zero, formsBaseOp_apply]
  · rw [formsBaseOp_apply, formsDegreeProj_apply, if_neg hT, map_zero, smul_zero]

omit [LinearOrder ι] in
/-- The component of degree one is the differential of the operators of the roots. -/
theorem cochainDegreeProj_differential_succ (z : ℤ) :
    P.cochainDegreeProj φ (z + 1) * (P.cechModule φ).differential * P.cochainDegreeProj φ z =
      (P.formsEquiv φ).conj ((P.regularOperators).formsModule φ).differential *
        P.cochainDegreeProj φ z := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨m, rfl⟩ := (P.formsEquiv φ).surjective y
  rw [Module.End.mul_apply, Module.End.mul_apply, Module.End.mul_apply, cochainDegreeProj_apply,
    conj_formsEquiv_apply, cochainDegreeProj, LinearEquiv.conj_apply_apply]
  refine congrArg (P.formsEquiv φ) (funext fun T => ?_)
  rw [formsDegreeProj_apply]
  split_ifs with hT
  · rw [P.formsEquiv_symm_differential φ _ fun V hV => by
        rw [formsDegreeProj_apply, if_neg (by omega)],
      formsDegreeProj_apply, if_neg (by omega), map_zero, smul_zero, zero_add]
    rfl
  · exact (P.rootDifferential_formsDegreeProj_eq_zero φ z m hT).symm

omit [LinearOrder ι] in
theorem cochainDegreeProj_formsBaseOp (z : ℤ) :
    P.cochainDegreeProj φ z * (P.formsEquiv φ).conj (P.formsBaseOp φ) =
      (P.formsEquiv φ).conj (P.formsBaseOp φ) * P.cochainDegreeProj φ z := by
  refine LinearMap.ext fun y => ?_
  obtain ⟨m, rfl⟩ := (P.formsEquiv φ).surjective y
  rw [Module.End.mul_apply, Module.End.mul_apply, conj_formsEquiv_apply, cochainDegreeProj_apply,
    cochainDegreeProj_apply, conj_formsEquiv_apply]
  refine congrArg (P.formsEquiv φ) (funext fun T => ?_)
  show (if (T.card : ℤ) = z then (-1 : ℂ) ^ T.card • P.baseOp (m T) else 0) =
    (-1 : ℂ) ^ T.card • P.baseOp (if (T.card : ℤ) = z then m T else 0)
  split_ifs <;> simp

variable (hF : F = 0)

theorem isHom_cycleSubtype : RootOperators.IsHom (M := P.cycleOperators hF)
    (N := P.regularOperators) (LinearMap.ker P.baseOp).subtype :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The forms of cycles among the cochains. -/
def cycleInclusion : ((P.cycleOperators hF).formsModule φ).carrier →ₗ[MvPolynomial ι ℂ]
    (P.cechModule φ).carrier :=
  (P.formsEquiv φ).toLinearMap ∘ₗ RootOperators.formsHom φ (M := P.cycleOperators hF)
    (N := P.regularOperators) (LinearMap.ker P.baseOp).subtype

omit [LinearOrder ι] in
theorem cycleInclusion_apply (a : ((P.cycleOperators hF).formsModule φ).carrier) :
    P.cycleInclusion φ hF a = P.formsEquiv φ (RootOperators.formsHom φ (M := P.cycleOperators hF)
      (N := P.regularOperators) (LinearMap.ker P.baseOp).subtype a) :=
  rfl

omit [LinearOrder ι] in
theorem range_cycleInclusion :
    LinearMap.range (P.cycleInclusion φ hF) =
      LinearMap.ker ((P.formsEquiv φ).conj (P.formsBaseOp φ)) := by
  refine SetLike.ext fun y => ?_
  obtain ⟨m, rfl⟩ := (P.formsEquiv φ).surjective y
  rw [LinearMap.mem_ker, conj_formsEquiv_apply]
  constructor
  · rintro ⟨a, ha⟩
    rw [← (P.formsEquiv φ).injective ((P.cycleInclusion_apply φ hF a).symm.trans ha),
      ← map_zero (P.formsEquiv φ)]
    refine congrArg (P.formsEquiv φ) (funext fun T => ?_)
    show (-1 : ℂ) ^ T.card • P.baseOp (a T).1 = (0 : S.regularModule P.carrier)
    rw [show P.baseOp (a T).1 = 0 from (a T).2, smul_zero]
  · intro h0
    have hm : ∀ T, m T ∈ LinearMap.ker P.baseOp := fun T => by
      have e₁ : (-1 : ℂ) ^ T.card • P.baseOp (m T) = 0 :=
        congrFun ((P.formsEquiv φ).injective (h0.trans (map_zero _).symm)) T
      exact (smul_eq_zero.1 e₁).resolve_left (by simp)
    exact ⟨fun T => ⟨m T, hm T⟩, rfl⟩

omit [LinearOrder ι] in
theorem cycleInclusion_action (x : ScaledTorus n ℓ × ℤˣ) (r : ℂˣ) (z : ℤ)
    (a : ((P.cycleOperators hF).formsModule φ).carrier) :
    P.cochainDegreeProj φ z
        (P.cycleInclusion φ hF (((P.cycleOperators hF).formsModule φ).action (x, r) a)) =
      ((r ^ z : ℂˣ) : ℂ) •
        (P.cechModule φ).action x (P.cochainDegreeProj φ z (P.cycleInclusion φ hF a)) := by
  rw [cycleInclusion_apply, cycleInclusion_apply, cochainDegreeProj_apply, cochainDegreeProj_apply,
    ← (P.isHom_cycleSubtype hF).formsHom_action φ (x, r) a, P.fixedAction_formsEquiv,
    P.formsDegreeProj_formsAction]
  refine Eq.trans (congrArg (P.formsEquiv φ) (funext fun T => ?_))
    (LinearMap.map_smul_of_tower (P.formsEquiv φ).toLinearMap _ _)
  rw [Pi.smul_apply, P.formsAction_counter]
  by_cases hT : (T.card : ℤ) = z
  · rw [← hT, zpow_natCast]
  · show _ • (formWeight T _ : ℂ) • P.valueAction x (if (T.card : ℤ) = z then _ else 0) =
      _ • (formWeight T _ : ℂ) • P.valueAction x (if (T.card : ℤ) = z then _ else 0)
    rw [if_neg hT, map_zero, smul_zero, smul_zero, smul_zero]

variable [IsNoetherianRing S.ring] [FiniteDimensional ℂ P.carrier]

theorem isHom_baseClass : RootOperators.IsHom (M := P.cycleOperators hF)
    (N := (P.homologyModule hF).toRootOperators) P.baseClass :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The classes of forms of cycles. -/
def cycleProjection : ((P.cycleOperators hF).formsModule φ).carrier →ₗ[MvPolynomial ι ℂ]
    ((P.homologyModule hF).formsModule φ).carrier :=
  RootOperators.formsHom φ (M := P.cycleOperators hF)
    (N := (P.homologyModule hF).toRootOperators) P.baseClass

omit [LinearOrder ι] in
theorem ker_cycleProjection :
    LinearMap.ker (P.cycleProjection φ hF) =
      (LinearMap.range ((P.formsEquiv φ).conj (P.formsBaseOp φ))).comap
        (P.cycleInclusion φ hF) := by
  refine SetLike.ext fun a => ?_
  constructor
  · intro ha
    have hb : ∀ T, ∃ f, P.baseOp f = (a T).1 := fun T =>
      (Submodule.Quotient.mk_eq_zero P.baseBoundaries).1 (congrFun ha T)
    choose f hf using hb
    refine ⟨P.formsEquiv φ fun T => (-1 : ℂ) ^ T.card • f T, ?_⟩
    rw [conj_formsEquiv_apply, cycleInclusion_apply]
    refine congrArg (P.formsEquiv φ) (funext fun T => ?_)
    rw [formsBaseOp_apply, LinearMap.map_smul_of_tower, smul_smul, ← mul_pow, neg_one_mul,
      neg_neg, one_pow, one_smul, hf]
    rfl
  · rintro ⟨y, hy⟩
    obtain ⟨m, rfl⟩ := (P.formsEquiv φ).surjective y
    rw [conj_formsEquiv_apply, cycleInclusion_apply] at hy
    refine funext fun T => (Submodule.Quotient.mk_eq_zero P.baseBoundaries).2
      ⟨(-1 : ℂ) ^ T.card • m T, ?_⟩
    rw [LinearMap.map_smul_of_tower]
    exact congrFun ((P.formsEquiv φ).injective hy) T

omit [LinearOrder ι] in
/-- The homology of the differential without generators is the leading part of the Čech complex. -/
theorem isLeadingPart :
    (P.cechModule φ).IsLeadingPart (A := (P.cycleOperators hF).formsModule φ)
      (M := (P.homologyModule hF).formsModule φ) (P.cochainDegreeProj φ)
      (Fintype.card (Root n ℓ) + 1) ((P.formsEquiv φ).conj (P.formsBaseOp φ))
      ((P.formsEquiv φ).conj ((P.regularOperators).formsModule φ).differential)
      (P.cycleInclusion φ hF) (P.cycleProjection φ hF) where
  sum_eq := P.sum_cochainDegreeProj φ
  proj := P.cochainDegreeProj_mul φ
  proj_action z x y := by
    obtain ⟨m, rfl⟩ := (P.formsEquiv φ).surjective y
    rw [cochainDegreeProj_apply, P.fixedAction_formsEquiv, P.fixedAction_formsEquiv,
      cochainDegreeProj_apply, P.formsDegreeProj_formsAction]
  lower _ _ h := P.cochainDegreeProj_differential_of_lt φ h
  diag := P.cochainDegreeProj_differential_self φ
  next := P.cochainDegreeProj_differential_succ φ
  comm := P.cochainDegreeProj_formsBaseOp φ
  base_action x y := by
    obtain ⟨m, rfl⟩ := (P.formsEquiv φ).surjective y
    rw [P.fixedAction_formsEquiv, conj_formsEquiv_apply, conj_formsEquiv_apply,
      P.formsBaseOp_formsAction, P.fixedAction_formsEquiv]
    exact LinearMap.map_smul_of_tower (P.formsEquiv φ).toLinearMap _ _
  step_action x y := by
    obtain ⟨m, rfl⟩ := (P.formsEquiv φ).surjective y
    have hdeg : formsDegree n ℓ ((x, 1) : FormsTorus n ℓ) = degreeCharacter n ℓ (-1) x := by
      simp [formsDegree]
    rw [P.fixedAction_formsEquiv, conj_formsEquiv_apply, conj_formsEquiv_apply,
      ((P.regularOperators).formsModule φ).differential_action, P.fixedAction_formsEquiv, hdeg]
    exact LinearMap.map_smul_of_tower (P.formsEquiv φ).toLinearMap _ _
  injective := (P.formsEquiv φ).injective.comp
    (RootOperators.formsHom_injective φ Subtype.val_injective)
  range_eq := P.range_cycleInclusion φ hF
  surjective := RootOperators.formsHom_surjective φ P.baseBoundaries.mkQ_surjective
  ker_eq := P.ker_cycleProjection φ hF
  action := P.cycleInclusion_action φ hF
  map_action x a := (P.isHom_baseClass hF).formsHom_action φ x a
  map_differential a := by
    refine ⟨?_, (P.isHom_baseClass hF).formsHom_differential φ a⟩
    rw [cycleInclusion_apply, cycleInclusion_apply, conj_formsEquiv_apply]
    exact congrArg (P.formsEquiv φ) ((P.isHom_cycleSubtype hF).formsHom_differential φ a)

variable {I : Finset ι}

/-- **Finiteness from the homology of the differential without generators.** -/
theorem finiteDimensional_cechModule_homology
    (hM : ∀ c, FiniteDimensional ℂ (((P.homologyModule hF).formsModule φ).Homology I c))
    (c : ScaledTorus n ℓ × ℤˣ →* ℂˣ) : FiniteDimensional ℂ ((P.cechModule φ).Homology I c) := by
  refine (P.isLeadingPart φ hF).finiteDimensional_homology ?_ hM c
  refine LinearMap.ext fun m => Subtype.ext ?_
  rw [Module.End.mul_apply, LinearMap.zero_apply]
  show P.total (P.total m.1) = 0
  rw [show P.total (P.total m.1) = S.potentialMul F m.1 from P.total_total m.1 m.2.1]
  refine funext fun T => funext fun z => ?_
  show F z • m.1 T z = 0
  rw [congrFun hF z]
  exact zero_smul ℂ _

end EquivariantFactorization

end MatrixFactorization
