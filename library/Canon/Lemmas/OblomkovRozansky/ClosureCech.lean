/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CechMap
import Canon.Lemmas.OblomkovRozansky.ChartWeight
import Canon.Lemmas.OblomkovRozansky.ClosureEvaluation
import Canon.Lemmas.OblomkovRozansky.GaugeFactorisation
import Canon.Lemmas.OblomkovRozansky.InvariantCech
import Canon.Lemmas.OblomkovRozansky.RationalInvariants
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# The hypercohomology of the closure as a Čech homology on the restricted space

Evaluation at `b = 1` turns the localisations of the derived invariants of a factorization on the
intersections of charts, tensored with a bundle, into those of the cochains of the factorization
tensored with the constant one.  It is bijective between the elements fixed by `B` and of a weight
and those of that weight, so the hypercohomology of the derived invariants is the homology of the
Čech complex of that tensor product on the cover by the chart functions of the triple.

## Main definitions

* `OblomkovRozansky.bundleModule`: the cochains of the tensor product, on the cover by the chart
  minors of the triple.
* `OblomkovRozansky.localEvaluation`: evaluation on an intersection of charts.

## Main results

* `OblomkovRozansky.nonempty_hypercohomology_equiv_cech`: the two homologies agree.
-/

noncomputable section

open MatrixFactorization TensorProduct LocalizedCech

namespace OblomkovRozansky

open FreeTriple

variable {n : ℕ}

-- The search for these instances is long in the presence of the imported files.
set_option synthInstance.maxHeartbeats 200000 in
local instance (priority := high) chartsSMulCommSelf (P : PeriodicComplex n)
    (J : Finset (ChartIndex n)) : SMulCommClass (functions n) (functions n) (P.Local J) :=
  inferInstance

set_option synthInstance.maxHeartbeats 200000 in
local instance (priority := high) chartsModule (P : PeriodicComplex n) (J : Finset (ChartIndex n)) :
    Module (functions n) (P.Local J) :=
  inferInstance

set_option synthInstance.maxHeartbeats 200000 in
local instance (priority := high) chartsSMul (P : PeriodicComplex n) (J : Finset (ChartIndex n)) :
    SMul (functions n) (P.Local J) :=
  inferInstance

set_option synthInstance.maxHeartbeats 200000 in
local instance (priority := high) chartsSMulComm (P : PeriodicComplex n)
    (J : Finset (ChartIndex n)) : SMulCommClass (functions n) ℂ (P.Local J) :=
  inferInstance

set_option synthInstance.maxHeartbeats 200000 in
local instance (priority := high) chartsTower (P : PeriodicComplex n) (J : Finset (ChartIndex n)) :
    IsScalarTower ℂ (functions n) (P.Local J) :=
  inferInstance

/-! ### The characters of the charts -/

/-- The character of the function of an intersection of charts, with values in the units. -/
def coverCharacter (J : Finset (ChartIndex n)) : EquivGroup Unit n 1 →* ℂˣ :=
  MonoidHom.toHomUnits
    { toFun := coverWeight J
      map_one' := by simp [coverWeight, chartWeight_one]
      map_mul' := fun g h => by simp [coverWeight, chartWeight_mul, Finset.prod_mul_distrib] }

theorem coe_coverCharacter (J : Finset (ChartIndex n)) (h : EquivGroup Unit n 1) :
    (coverCharacter J h : ℂ) = coverWeight J h :=
  rfl

theorem coverCharacter_rootSubgroup (J : Finset (ChartIndex n)) (a : Root n 1) (t : ℂ) :
    coverCharacter J (rootSubgroup a t) = 1 :=
  Units.ext (by simp [coe_coverCharacter, coverWeight, chartWeight_rootSubgroup])

theorem coverCharacter_pow_mem (J : Finset (ChartIndex n)) (k : ℕ) :
    (fun h => ((coverCharacter J ^ k) h : ℂ)) ∈ equivGroupRing unitFunctions n 1 := by
  convert Subalgebra.pow_mem _ (Subalgebra.prod_mem (equivGroupRing unitFunctions n 1)
    fun w (_ : w ∈ J) => chartWeight_mem (ofLex w.1)) k using 1
  funext h
  simp [coe_coverCharacter, coverWeight]

theorem closureCover_fn_apply (w : ChartIndex n) (z : RestrictedPoint n) :
    ((closureCover n).fn w : RestrictedPoint n → ℂ) z = evalAt z.triple (chartFunction w) := by
  show frameMinorFun 1 (ofLex w.1) _ = _
  rw [evalAt_chartMinor]
  simp [frameMinorFun, framePair, frameVec, closureFrame, closurePoint, FreeTriple.pair]

theorem coe_closureCover_weight (w : ChartIndex n) (s : ScaledTorus n 1) :
    ((closureCover n).weight w s : ℂ) = (coverWeight {w} (torusIncl Unit n 1 s))⁻¹ := by
  show (((∏ i, ∏ r ∈ Finset.Ici i, s.2.1⁻¹ * ((ofLex w.1 r).map (frameScale s.2⁻¹)).prod) *
    ∏ i, ∏ r ∈ Finset.Ici i, (s.1 0 r)⁻¹ : ℂˣ) : ℂ) = _
  have hp : ∀ a, (frameScale s.2⁻¹ a : ℂ) = (pairFactor (torusIncl Unit n 1 s) a)⁻¹ := fun a => by
    fin_cases a <;> simp [frameScale, pairFactor, torusIncl, strongIncl, mul_comm]
  have hl : ∀ l : List (Fin 2), (((l.map (frameScale s.2⁻¹)).prod : ℂˣ) : ℂ) =
      ((l.map (pairFactor (torusIncl Unit n 1 s))).prod)⁻¹ := fun l => by
    induction l with
    | nil => simp
    | cons a l ih => simp [ih, hp, mul_comm]
  simp only [coverWeight, chartWeight, Finset.prod_singleton, Units.val_mul, Units.coe_prod,
    Units.val_inv_eq_inv_val, hl, mul_inv_rev, ← Finset.prod_inv_distrib]
  rw [mul_comm]
  congr 1
  · simp [matrixPart, torusIncl, strongIncl, borelDiag]
  · refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun r _ => ?_
    rw [mul_comm]
    rfl

variable {U : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  {θ : Representation ℂ (EquivGroup Unit n 1) U} (hθ : IsRationalRep unitFunctions θ)
  (P : MixedFactorization (restrictedSpace n) fun _ => 0)

/-- The derived invariants tensored with the bundle. -/
def bundleComplex : PeriodicComplex n :=
  (invariantComplex P).tensorRep θ hθ

/-- An element of that complex as a tensor. -/
def asTensor : (bundleComplex hθ P).carrier ≃ₗ[ℂ] invariantSections P ⊗[ℂ] U :=
  LinearEquiv.refl ℂ _

omit [FiniteDimensional ℂ U] in
theorem asTensor_smul (f : functions n) (p : (bundleComplex hθ P).carrier) :
    asTensor hθ P (f • p) = f • asTensor hθ P p :=
  rfl

omit [FiniteDimensional ℂ U] in
theorem asTensor_rep (h : EquivGroup Unit n 1) (p : (bundleComplex hθ P).carrier) :
    asTensor hθ P ((bundleComplex hθ P).rep h p) =
      (invariantSectionsRep P).tprod θ h (asTensor hθ P p) :=
  rfl

/-- The factorization tensored with the constant one, as a module with weights. -/
def bundleModule : WeightedModule (closureCover n).signedWeight
    (MatrixFactorization.degreeCharacter n 1 (-1)) :=
  (EquivariantFactorization.tensorObj P
    (EquivariantFactorization.constantObj (restrictedSpace n) θ hθ)).cechModule (closureCover n)

/-- The values of an element of that module. -/
def moduleValue : (bundleModule hθ P).carrier →ₗ[ℂ]
    Finset (Root n 1) → (restrictedSpace n).Point → P.carrier ⊗[ℂ] U :=
  Submodule.subtype _

omit [FiniteDimensional ℂ U] in
theorem moduleValue_injective : Function.Injective (moduleValue hθ P) :=
  Submodule.injective_subtype _

omit [FiniteDimensional ℂ U] in
theorem moduleValue_mem (m : (bundleModule hθ P).carrier) :
    moduleValue hθ P m ∈ (restrictedSpace n).cochains (P.carrier ⊗[ℂ] U) :=
  (m : (restrictedSpace n).fixedCochains _).2.1

omit [FiniteDimensional ℂ U] in
theorem moduleValue_smul_X (w : ChartIndex n) (m : (bundleModule hθ P).carrier) :
    moduleValue hθ P ((MvPolynomial.X w : MvPolynomial (ChartIndex n) ℂ) • m) =
      (restrictedSpace n).potentialMul (fun z => evalAt z.triple (chartFunction w))
        (moduleValue hθ P m) :=
  (EquivariantFactorization.cechModule_smul_X _ (closureCover n) w m).trans
    (by rw [funext fun z => closureCover_fn_apply w z]; rfl)

omit [FiniteDimensional ℂ U] in
theorem moduleValue_smul_indexProd_one (J : Finset (ChartIndex n))
    (m : (bundleModule hθ P).carrier) (T : Finset (Root n 1)) (z : (restrictedSpace n).Point) :
    moduleValue hθ P (WeightedModule.indexProd J • m) T z =
      evalAt z.triple (coverFunction J) • moduleValue hθ P m T z := by
  induction J using Finset.induction_on generalizing m with
  | empty => simp [WeightedModule.indexProd]
  | insert w J hw ih =>
    rw [WeightedModule.indexProd, Finset.prod_insert hw, coverFunction, Finset.prod_insert hw,
      mul_smul, map_mul, mul_smul, moduleValue_smul_X, ← ih]
    rfl

omit [FiniteDimensional ℂ U] in
theorem moduleValue_smul_indexProd (J : Finset (ChartIndex n)) (k : ℕ)
    (m : (bundleModule hθ P).carrier) (T : Finset (Root n 1)) (z : (restrictedSpace n).Point) :
    moduleValue hθ P (WeightedModule.indexProd J ^ k • m) T z =
      evalAt z.triple (coverFunction J ^ k) • moduleValue hθ P m T z := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', mul_smul, map_mul, mul_smul, ← ih, moduleValue_smul_indexProd_one]

omit [FiniteDimensional ℂ U] in
theorem moduleValue_differential (m : (bundleModule hθ P).carrier) :
    moduleValue hθ P ((bundleModule hθ P).differential m) =
      (restrictedSpace n).totalOp (P.rep.tprod θ) (TensorProduct.map P.sign LinearMap.id)
        ((restrictedSpace n).leftField U P.diff) (moduleValue hθ P m) :=
  tensorObj_constantObj_total hθ _

omit [FiniteDimensional ℂ U] in
theorem moduleValue_action (s : ScaledTorus n 1) (m : (bundleModule hθ P).carrier) :
    moduleValue hθ P ((bundleModule hθ P).action (s, 1) m) =
      formsAction (restrictedSpace n) (P.rep.tprod θ) s (moduleValue hθ P m) :=
  EquivariantFactorization.fixedAction_one_right _ s m

omit [FiniteDimensional ℂ U] in
theorem moduleValue_action_neg_one (m : (bundleModule hθ P).carrier) :
    moduleValue hθ P ((bundleModule hθ P).action (1, -1) m) =
      Forms.totalSign (TensorProduct.map P.sign LinearMap.id) (moduleValue hθ P m) := by
  refine (EquivariantFactorization.fixedAction_neg_one _ 1 m).trans ?_
  rw [map_one]
  rfl

/-- An element of the module with given values. -/
def moduleMk {g : Finset (Root n 1) → (restrictedSpace n).Point → P.carrier ⊗[ℂ] U}
    (hg : g ∈ (restrictedSpace n).cochains (P.carrier ⊗[ℂ] U)) : (bundleModule hθ P).carrier :=
  (⟨g, hg, fun _ => BorelSpace.formRep_one g⟩ :
    (restrictedSpace n).fixedCochains (P.rep.tprod θ))

omit [FiniteDimensional ℂ U] in
theorem moduleValue_moduleMk {g : Finset (Root n 1) → (restrictedSpace n).Point → P.carrier ⊗[ℂ] U}
    (hg : g ∈ (restrictedSpace n).cochains (P.carrier ⊗[ℂ] U)) :
    moduleValue hθ P (moduleMk hθ P hg) = g :=
  rfl

/-- Evaluation at `b = 1` with values in the module. -/
def toModule : (bundleComplex hθ P).carrier →ₗ[ℂ] (bundleModule hθ P).carrier where
  toFun p := moduleMk hθ P (evaluateSection_mem P (asTensor hθ P p))
  map_add' p q := moduleValue_injective hθ P <| by
    rw [map_add (moduleValue hθ P), moduleValue_moduleMk, moduleValue_moduleMk,
      moduleValue_moduleMk, map_add, map_add]
  map_smul' c p := moduleValue_injective hθ P <| by
    rw [RingHom.id_apply, map_smul (moduleValue hθ P), moduleValue_moduleMk,
      moduleValue_moduleMk, map_smul, map_smul]

omit [FiniteDimensional ℂ U] in
theorem moduleValue_toModule (p : (bundleComplex hθ P).carrier) :
    moduleValue hθ P (toModule hθ P p) = evaluateSection P (asTensor hθ P p) :=
  moduleValue_moduleMk hθ P (evaluateSection_mem P _)

omit [FiniteDimensional ℂ U] in
theorem toModule_smul_coverFunction (J : Finset (ChartIndex n)) (k : ℕ)
    (p : (bundleComplex hθ P).carrier) :
    toModule hθ P (coverFunction J ^ k • p) =
      WeightedModule.indexProd J ^ k • toModule hθ P p :=
  moduleValue_injective hθ P <| funext fun T => funext fun z => by
    rw [moduleValue_smul_indexProd, moduleValue_toModule, moduleValue_toModule]
    rw [asTensor_smul, evaluateSection_smul]
    rfl

/-! ### The localisations -/

variable (J : Finset (ChartIndex n))

omit [FiniteDimensional ℂ U] in
theorem exists_smul_eq_toLocal (x : (bundleComplex hθ P).Local J) :
    ∃ (k : ℕ) (p : (bundleComplex hθ P).carrier),
      coverFunction J ^ k • x = (bundleComplex hθ P).toLocal J p := by
  induction x using LocalizedModule.induction_on with
  | h m s =>
    obtain ⟨k, hk⟩ := (Submonoid.mem_powers_iff _ _).1 s.2
    exact ⟨k, m, by rw [hk, PeriodicComplex.smul_mk]⟩

omit [FiniteDimensional ℂ U] in
theorem exists_localEvaluation (x : (bundleComplex hθ P).Local J) :
    ∃ y : (bundleModule hθ P).Local J, ∀ (k : ℕ) (p : (bundleComplex hθ P).carrier),
      coverFunction J ^ k • x = (bundleComplex hθ P).toLocal J p →
        WeightedModule.indexProd J ^ k • y = (bundleModule hθ P).toLocal J (toModule hθ P p) := by
  obtain ⟨k, p, hp⟩ := exists_smul_eq_toLocal hθ P J x
  obtain ⟨y, hy⟩ := (bundleModule hθ P).exists_smul_pow_eq J k (toModule hθ P p)
  refine ⟨y, fun l q hq => (bundleModule hθ P).smul_pow_injective J k ?_⟩
  have h : (bundleComplex hθ P).toLocal J (coverFunction J ^ k • q) =
      (bundleComplex hθ P).toLocal J (coverFunction J ^ l • p) := by
    rw [map_smul, map_smul, ← hp, ← hq, smul_comm]
  obtain ⟨⟨_, a, rfl⟩, ha⟩ :=
    (IsLocalizedModule.eq_iff_exists (Submonoid.powers (coverFunction J))
      ((bundleComplex hθ P).toLocal J)).1 h
  change coverFunction J ^ a • coverFunction J ^ k • q =
    coverFunction J ^ a • coverFunction J ^ l • p at ha
  rw [smul_smul, smul_smul, ← pow_add, ← pow_add] at ha
  have e := congrArg (toModule hθ P) ha
  rw [toModule_smul_coverFunction, toModule_smul_coverFunction] at e
  show WeightedModule.indexProd J ^ k • WeightedModule.indexProd J ^ l • y =
    WeightedModule.indexProd J ^ k • (bundleModule hθ P).toLocal J (toModule hθ P q)
  rw [smul_comm, hy]
  refine (bundleModule hθ P).smul_pow_injective J a ?_
  simp only [← map_smul, smul_smul, ← pow_add, e]

/-- Evaluation on an intersection of charts, as a function. -/
def localEvaluationFun (x : (bundleComplex hθ P).Local J) : (bundleModule hθ P).Local J :=
  (exists_localEvaluation hθ P J x).choose

omit [FiniteDimensional ℂ U] in
theorem smul_localEvaluationFun {x : (bundleComplex hθ P).Local J} {k : ℕ}
    {p : (bundleComplex hθ P).carrier}
    (h : coverFunction J ^ k • x = (bundleComplex hθ P).toLocal J p) :
    WeightedModule.indexProd J ^ k • localEvaluationFun hθ P J x =
      (bundleModule hθ P).toLocal J (toModule hθ P p) :=
  (exists_localEvaluation hθ P J x).choose_spec k p h

/-- Evaluation on an intersection of charts. -/
def localEvaluation : (bundleComplex hθ P).Local J →ₗ[ℂ] (bundleModule hθ P).Local J where
  toFun := localEvaluationFun hθ P J
  map_add' x y := by
    obtain ⟨k, p, hp⟩ := exists_smul_eq_toLocal hθ P J x
    obtain ⟨l, q, hq⟩ := exists_smul_eq_toLocal hθ P J y
    refine (bundleModule hθ P).smul_pow_injective J (k + l) ?_
    show _ • _ = _ • (_ + _)
    rw [smul_localEvaluationFun hθ P J (x := x + y) (k := k + l)
        (p := coverFunction J ^ l • p + coverFunction J ^ k • q)
        (by rw [map_add, map_smul, map_smul, ← hp, ← hq, smul_add, smul_smul, smul_smul, pow_add,
          mul_comm (coverFunction J ^ k)]),
      map_add, toModule_smul_coverFunction, toModule_smul_coverFunction, map_add, map_smul,
      map_smul, ← smul_localEvaluationFun hθ P J hp, ← smul_localEvaluationFun hθ P J hq, smul_add,
      smul_smul, smul_smul, pow_add, mul_comm (WeightedModule.indexProd J ^ k)]
  map_smul' c x := by
    obtain ⟨k, p, hp⟩ := exists_smul_eq_toLocal hθ P J x
    refine (bundleModule hθ P).smul_pow_injective J k ?_
    show _ • _ = _ • (c • _)
    rw [smul_localEvaluationFun hθ P J (x := c • x) (k := k) (p := c • p)
        (by rw [LinearMap.map_smul_of_tower, ← hp, smul_comm]),
      map_smul, LinearMap.map_smul_of_tower, ← smul_localEvaluationFun hθ P J hp, smul_comm]

omit [FiniteDimensional ℂ U] in
theorem smul_localEvaluation {x : (bundleComplex hθ P).Local J} {k : ℕ}
    {p : (bundleComplex hθ P).carrier}
    (h : coverFunction J ^ k • x = (bundleComplex hθ P).toLocal J p) :
    WeightedModule.indexProd J ^ k • localEvaluation hθ P J x =
      (bundleModule hθ P).toLocal J (toModule hθ P p) :=
  smul_localEvaluationFun hθ P J h

omit [FiniteDimensional ℂ U] in
/-- Evaluation commutes with the restrictions. -/
theorem localEvaluation_restriction {i : ChartIndex n} (hi : i ∈ J)
    (x : (bundleComplex hθ P).Local (J.erase i)) :
    localEvaluation hθ P J ((bundleComplex hθ P).restriction (J.erase i) J x) =
      LocalizedCech.restrict (fun j => (MvPolynomial.X j : MvPolynomial (ChartIndex n) ℂ))
        (bundleModule hθ P).toLocal (J.erase i) J (localEvaluation hθ P (J.erase i) x) := by
  obtain ⟨k, p, hp⟩ := exists_smul_eq_toLocal hθ P (J.erase i) x
  have hc : coverFunction J ^ k = coverFunction {i} ^ k * coverFunction (J.erase i) ^ k := by
    rw [← mul_pow]
    simp only [coverFunction, Finset.prod_singleton, Finset.mul_prod_erase _ _ hi]
  have hd : WeightedModule.indexProd J ^ k =
      WeightedModule.indexProd {i} ^ k * WeightedModule.indexProd (J.erase i) ^ k := by
    rw [← mul_pow]
    simp only [WeightedModule.indexProd, Finset.prod_singleton, Finset.mul_prod_erase _ _ hi]
  refine (bundleModule hθ P).smul_pow_injective J k ?_
  show _ • _ = _ • _
  rw [smul_localEvaluation hθ P J (p := coverFunction {i} ^ k • p) ?_,
    toModule_smul_coverFunction, map_smul, hd, mul_smul,
    ← LinearMap.map_smul (LocalizedCech.restrict
      (fun j => (MvPolynomial.X j : MvPolynomial (ChartIndex n) ℂ)) (bundleModule hθ P).toLocal
      (J.erase i) J),
    smul_localEvaluation hθ P (J.erase i) hp, LocalizedCech.restrict_apply _ _ (J.erase_subset i)]
  rw [LinearMap.coe_restrictScalars, hc, mul_smul,
    ← LinearMap.map_smul (LocalizedCech.restrict (fun w : ChartIndex n => chartFunction w)
      (bundleComplex hθ P).toLocal (J.erase i) J), hp,
    LocalizedCech.restrict_apply _ _ (J.erase_subset i), map_smul]

omit [FiniteDimensional ℂ U] in
/-- Evaluation commutes with the parity. -/
theorem localEvaluation_sign (x : (bundleComplex hθ P).Local J) {k : ℕ}
    {p : (bundleComplex hθ P).carrier}
    (h : coverFunction J ^ k • x = (bundleComplex hθ P).toLocal J p) :
    WeightedModule.indexProd J ^ k •
        localEvaluation hθ P J ((bundleComplex hθ P).localMap J (bundleComplex hθ P).sign x) =
      (bundleModule hθ P).toLocal J ((bundleModule hθ P).action (1, -1) (toModule hθ P p)) := by
  rw [smul_localEvaluation hθ P J (p := (bundleComplex hθ P).sign p)
    (by rw [← map_smul, h, LocalizedCech.localEnd_apply])]
  refine congrArg _ (moduleValue_injective hθ P ?_)
  rw [moduleValue_action_neg_one, moduleValue_toModule, moduleValue_toModule]
  exact evaluateSection_sign hθ P (asTensor hθ P p)

omit [FiniteDimensional ℂ U] in
/-- Evaluation commutes with the torus. -/
theorem localEvaluation_torus (s : ScaledTorus n 1) {x : (bundleComplex hθ P).Local J} {k : ℕ}
    {p : (bundleComplex hθ P).carrier}
    (h : coverFunction J ^ k • x = (bundleComplex hθ P).toLocal J p) :
    WeightedModule.indexProd J ^ k •
        localEvaluation hθ P J ((bundleComplex hθ P).localRep J (torusIncl Unit n 1 s) x) =
      coverWeight J (torusIncl Unit n 1 s) ^ k •
        (bundleModule hθ P).toLocal J ((bundleModule hθ P).action (s, 1) (toModule hθ P p)) := by
  set g := torusIncl Unit n 1 s
  rw [smul_localEvaluation hθ P J (p := coverWeight J g ^ k • (bundleComplex hθ P).rep g p) ?_,
    map_smul, LinearMap.map_smul_of_tower]
  · refine congrArg _ (congrArg _ (moduleValue_injective hθ P ?_))
    rw [moduleValue_action, moduleValue_toModule, moduleValue_toModule]
    exact evaluateSection_rep P s (asTensor hθ P p)
  · rw [LinearMap.map_smul_of_tower, ← PeriodicComplex.localRep_toLocal, ← h,
      PeriodicComplex.localRep_smul, functionRep_coverFunction, smul_assoc, smul_smul, ← mul_pow,
      coverWeight_mul_inv, one_pow, one_smul]

/-! ### The sections fixed by the Borel subgroup -/

/-- A section on an intersection of charts fixed by `B`. -/
def IsBorelFixed (x : (bundleComplex hθ P).Local J) : Prop :=
  ∀ b : borelSubgroup n,
    (bundleComplex hθ P).localRep J (((), fun _ => b, 1) : EquivGroup Unit n 1) x = x

variable {hθ P J}

omit [FiniteDimensional ℂ U] in
theorem isBorelFixed_torus {x : (bundleComplex hθ P).Local J} (hx : IsBorelFixed hθ P J x)
    (s : ScaledTorus n 1) :
    IsBorelFixed hθ P J ((bundleComplex hθ P).localRep J (torusIncl Unit n 1 s) x) := fun b => by
  set g := torusIncl Unit n 1 s
  have e : (((), fun _ => b, 1) : EquivGroup Unit n 1) * g =
      g * (((), fun _ => (g.2.1 0)⁻¹ * b * g.2.1 0, 1) : EquivGroup Unit n 1) := by
    refine Prod.ext rfl (Prod.ext (funext fun k => ?_) ((one_mul _).trans (mul_one _).symm))
    obtain rfl : k = 0 := Subsingleton.elim _ _
    show b * g.2.1 0 = g.2.1 0 * ((g.2.1 0)⁻¹ * b * g.2.1 0)
    simp [mul_assoc]
  rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, hx]

omit [FiniteDimensional ℂ U] in
/-- An element fixed by `B` is a fraction with an equivariant numerator. -/
theorem IsBorelFixed.exists_isEquivariantSection {x : (bundleComplex hθ P).Local J}
    (hx : IsBorelFixed hθ P J x) :
    ∃ (k : ℕ) (p : (bundleComplex hθ P).carrier),
      coverFunction J ^ k • x = (bundleComplex hθ P).toLocal J p ∧
        IsEquivariantSection P θ (coverCharacter J ^ k) (asTensor hθ P p) := by
  obtain ⟨k, p₀, hp⟩ := exists_smul_eq_toLocal hθ P J x
  refine ⟨k + 1, coverFunction J • p₀, by rw [map_smul, ← hp, smul_smul, pow_succ'], ?_⟩
  intro T z
  rw [asTensor_smul]
  set g : EquivGroup Unit n 1 := ((), fun _ => z.b, 1)
  have h0 : (bundleComplex hθ P).toLocal J (coverWeight J g ^ k • (bundleComplex hθ P).rep g p₀) =
      (bundleComplex hθ P).toLocal J p₀ := by
    rw [LinearMap.map_smul_of_tower, ← PeriodicComplex.localRep_toLocal, ← hp,
      PeriodicComplex.localRep_smul, functionRep_coverFunction, smul_assoc, smul_smul, ← mul_pow,
      coverWeight_mul_inv, one_pow, one_smul, hx z.b]
  obtain ⟨⟨_, a, rfl⟩, ha⟩ :=
    (IsLocalizedModule.eq_iff_exists (Submonoid.powers (coverFunction J))
      ((bundleComplex hθ P).toLocal J)).1 h0
  have hv : ∀ q : invariantSections P ⊗[ℂ] U,
      sectionValue U P (coverFunction J ^ a • q) T z =
        evalAt (moved z) (coverFunction J ^ a) • sectionValue U P q T z :=
    fun q => sectionValue_smul P _ q T z
  have e := congrArg (fun q => sectionValue U P (asTensor hθ P q) T z) ha
  change sectionValue U P (asTensor hθ P (coverFunction J ^ a • _)) T z =
    sectionValue U P (asTensor hθ P (coverFunction J ^ a • _)) T z at e
  rw [asTensor_smul, asTensor_smul, map_smul (asTensor hθ P), asTensor_rep, hv, hv] at e
  rw [map_smul, Pi.smul_apply, Pi.smul_apply, sectionValue_rep] at e
  have hpt : actPoint (g, z) = identityPoint z.point := by
    refine ClosurePoint.ext ?_ ?_
    · show z.b⁻¹ * ((scalingPart n g)⁻¹ • z).b = 1
      rw [show scalingPart n g = 1 from rfl, inv_one, one_smul, inv_mul_cancel]
    · show ((scalingPart n g)⁻¹ • z).point = z.point
      rw [show scalingPart n g = 1 from rfl, inv_one, one_smul]
  rw [hpt, show scalingPart n g = 1 from rfl, show scalingStrong n g = 1 from rfl, map_one, map_one,
    Units.val_one, one_smul, ← evaluateSection_apply, Module.End.one_eq_id] at e
  have hmv : evalAt (moved z) (coverFunction J) =
      coverWeight J g * evalAt z.point.triple (coverFunction J) :=
    evalAt_smul_coverFunction J g _
  rw [sectionValue_smul, evaluateSection_smul, BorelSpace.potentialMul, map_smul,
    show pointElement z = g from rfl, MonoidHom.pow_apply, Units.val_pow_eq_pow_val,
    coe_coverCharacter]
  show evalAt (moved z) (coverFunction J) • _ = _ • evalAt z.point.triple (coverFunction J) • _
  by_cases h : evalAt (moved z) (coverFunction J) = 0
  · have h' : evalAt z.point.triple (coverFunction J) = 0 := by
      rw [hmv] at h
      exact (mul_eq_zero.1 h).resolve_left fun h0 => by
        simpa [h0] using coverWeight_mul_inv J g
    rw [h, h', zero_smul, zero_smul, smul_zero]
  · have hne : evalAt (moved z) (coverFunction J ^ a) ≠ 0 := by
      rw [map_pow]
      exact pow_ne_zero _ h
    rw [← smul_right_injective _ hne e, smul_smul, smul_smul, hmv, pow_succ]
    congr 1
    ring

/-- Evaluation commutes with the differential on elements fixed by `B`. -/
theorem IsBorelFixed.localEvaluation_differential {x : (bundleComplex hθ P).Local J}
    (hx : IsBorelFixed hθ P J x) :
    localEvaluation hθ P J
        ((bundleComplex hθ P).localMap J (bundleComplex hθ P).differential x) =
      LocalizedCech.localEnd (fun j => (MvPolynomial.X j : MvPolynomial (ChartIndex n) ℂ))
        (bundleModule hθ P).toLocal J (bundleModule hθ P).differential
        (localEvaluation hθ P J x) := by
  obtain ⟨k, p, hp, hpe⟩ := hx.exists_isEquivariantSection
  refine (bundleModule hθ P).smul_pow_injective J k ?_
  show _ • _ = _ • _
  rw [smul_localEvaluation hθ P J (p := (bundleComplex hθ P).differential p)
      (by rw [← map_smul, hp, LocalizedCech.localEnd_apply]),
    ← map_smul, smul_localEvaluation hθ P J hp, LocalizedCech.localEnd_apply]
  refine congrArg _ (moduleValue_injective hθ P ?_)
  rw [moduleValue_differential, moduleValue_toModule, moduleValue_toModule]
  exact hpe.evaluateSection_differential hθ fun a t => by
    rw [MonoidHom.pow_apply, coverCharacter_rootSubgroup, one_pow]

omit [FiniteDimensional ℂ U] in
theorem indexProd_smul_eq_zero {m : (bundleModule hθ P).carrier}
    (h : (bundleModule hθ P).toLocal J m = 0) : WeightedModule.indexProd J ^ 1 • m = 0 := by
  obtain ⟨⟨_, a, rfl⟩, ha⟩ := (IsLocalizedModule.eq_zero_iff
    (Submonoid.powers (WeightedModule.indexProd J)) ((bundleModule hθ P).toLocal J)).1 h
  change WeightedModule.indexProd J ^ a • m = 0 at ha
  refine moduleValue_injective hθ P (funext fun T => funext fun z => ?_)
  have e := congrFun (congrFun (congrArg (moduleValue hθ P) ha) T) z
  rw [moduleValue_smul_indexProd, map_zero, map_pow] at e
  rw [moduleValue_smul_indexProd, map_zero, pow_one]
  show _ = (0 : P.carrier ⊗[ℂ] U)
  rcases smul_eq_zero.1 e with h0 | h0
  · rw [pow_eq_zero_iff'.1 h0 |>.1, zero_smul]
  · rw [h0, smul_zero]

/-- Evaluation is injective on the elements fixed by `B`. -/
theorem IsBorelFixed.eq_zero {x : (bundleComplex hθ P).Local J} (hx : IsBorelFixed hθ P J x)
    (h0 : localEvaluation hθ P J x = 0) : x = 0 := by
  obtain ⟨k, p, hp, hpe⟩ := hx.exists_isEquivariantSection
  have hz : coverFunction J • p = 0 := by
    have e0 := smul_localEvaluation hθ P J hp
    rw [h0, smul_zero] at e0
    have e1 := congrArg (moduleValue hθ P) (indexProd_smul_eq_zero e0.symm)
    refine (asTensor hθ P).injective (sectionValue_injective P (funext fun T => funext fun z => ?_))
    have e2 := congrFun (congrFun e1 T) z.point
    rw [moduleValue_smul_indexProd, pow_one, moduleValue_toModule, map_zero] at e2
    rw [map_zero, map_zero, asTensor_smul, sectionValue_smul, hpe T z]
    show evalAt (moved z) (coverFunction J) • _ = (0 : P.carrier ⊗[ℂ] U)
    rw [show moved z = pointElement z • z.point.triple from rfl, evalAt_smul_coverFunction,
      mul_smul, smul_comm (evalAt z.point.triple _), ← map_smul, e2]
    simp
  refine ((Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units
    ((bundleComplex hθ P).toLocal J) (⟨_, k + 1, rfl⟩ : Submonoid.powers (coverFunction J)))).1 ?_
  show coverFunction J ^ (k + 1) • x = coverFunction J ^ (k + 1) • 0
  rw [smul_zero, pow_succ', mul_smul, hp, ← map_smul, hz, map_zero]

theorem IsBorelFixed.eq {x y : (bundleComplex hθ P).Local J} (hx : IsBorelFixed hθ P J x)
    (hy : IsBorelFixed hθ P J y) (h : localEvaluation hθ P J x = localEvaluation hθ P J y) :
    x = y :=
  sub_eq_zero.1 (IsBorelFixed.eq_zero (x := x - y)
    (fun b => by rw [map_sub, hx, hy]) (by rw [map_sub, h, sub_self]))

/-- A character on the torus and the parity, trivial on the diagonal torus. -/
abbrev IsUnitOnDiagonal (c : ScaledTorus n 1 × ℤˣ →* ℂˣ) : Prop :=
  ∀ t : Fin 1 → Fin n → ℂˣ, c ((t, 1), 1) = 1

/-- The weight vectors for the torus and the parity in the sections. -/
def IsOfWeight (c : ScaledTorus n 1 × ℤˣ →* ℂˣ) (x : (bundleComplex hθ P).Local J) : Prop :=
  (∀ s : ScaledTorus n 1,
    (bundleComplex hθ P).localRep J (torusIncl Unit n 1 s) x = (c (s, 1) : ℂ) • x) ∧
  (bundleComplex hθ P).localMap J (bundleComplex hθ P).sign x = (c (1, -1) : ℂ) • x

theorem weightProd_apply (s : ScaledTorus n 1) (u : ℤˣ) :
    ((WeightedModule.weightProd (closureCover n).signedWeight J (s, u) : ℂˣ) : ℂ) =
      (coverWeight J (torusIncl Unit n 1 s))⁻¹ := by
  simp [WeightedModule.weightProd, BorelSpace.CoverFamily.signedWeight, coe_closureCover_weight,
    coverWeight, Finset.prod_inv_distrib]

omit [FiniteDimensional ℂ U] in
theorem action_eq_comp (s : ScaledTorus n 1) (u : ℤˣ) (m : (bundleModule hθ P).carrier) :
    (bundleModule hθ P).action (s, u) m =
      (bundleModule hθ P).action (s, 1) ((bundleModule hθ P).action (1, u) m) := by
  rw [← Module.End.mul_apply, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul]

omit [FiniteDimensional ℂ U] in
theorem action_smul_indexProd (g : ScaledTorus n 1 × ℤˣ) (m : (bundleModule hθ P).carrier) :
    (bundleModule hθ P).action g (WeightedModule.indexProd J ^ 1 • m) =
      (((WeightedModule.weightProd (closureCover n).signedWeight J) g : ℂˣ) : ℂ) •
        WeightedModule.indexProd J ^ 1 • (bundleModule hθ P).action g m := by
  rw [pow_one]
  induction J using Finset.induction_on generalizing m with
  | empty => simp [WeightedModule.indexProd, WeightedModule.weightProd]
  | insert i J hi ih =>
    rw [WeightedModule.indexProd, WeightedModule.weightProd, Finset.prod_insert hi,
      Finset.prod_insert hi, mul_smul, WeightedModule.action_smul, ih, MonoidHom.mul_apply,
      Units.val_mul, smul_comm (MvPolynomial.X i : MvPolynomial (ChartIndex n) ℂ)]
    simp only [WeightedModule.indexProd, WeightedModule.weightProd, mul_smul]

omit [FiniteDimensional ℂ U] in
/-- Evaluation carries weights to weights. -/
theorem IsBorelFixed.localEvaluation_mem_localWeight {x : (bundleComplex hθ P).Local J}
    {c : ScaledTorus n 1 × ℤˣ →* ℂˣ} (hx : IsBorelFixed hθ P J x) (hc : IsOfWeight c x) :
    localEvaluation hθ P J x ∈ (bundleModule hθ P).localWeight J c := by
  obtain ⟨k, p, hp, -⟩ := hx.exists_isEquivariantSection
  set M := bundleModule hθ P
  set m := toModule hθ P p
  have hm := smul_localEvaluation hθ P J hp
  have h1 : ∀ s : ScaledTorus n 1,
      WeightedModule.indexProd J ^ 1 • M.action (s, 1) m =
        WeightedModule.indexProd J ^ 1 •
          (((c * WeightedModule.weightProd (closureCover n).signedWeight J ^ k) (s, 1) : ℂˣ) : ℂ) •
            m := by
    intro s
    rw [← sub_eq_zero, ← smul_sub]
    refine indexProd_smul_eq_zero ?_
    have e := localEvaluation_torus hθ P J s hp
    rw [hc.1 s, map_smul, smul_comm, hm] at e
    rw [map_sub, sub_eq_zero, LinearMap.map_smul_of_tower, MonoidHom.mul_apply, Units.val_mul,
      MonoidHom.pow_apply, Units.val_pow_eq_pow_val, weightProd_apply, mul_comm, mul_smul, e,
      smul_smul, ← mul_pow, inv_mul_cancel₀, one_pow, one_smul]
    exact fun h0 => by simpa [h0] using coverWeight_mul_inv J (torusIncl Unit n 1 s)
  have h2 : WeightedModule.indexProd J ^ 1 • M.action (1, -1) m =
      WeightedModule.indexProd J ^ 1 •
        (((c * WeightedModule.weightProd (closureCover n).signedWeight J ^ k) (1, -1) : ℂˣ) : ℂ) •
          m := by
    rw [← sub_eq_zero, ← smul_sub]
    refine indexProd_smul_eq_zero ?_
    have e := localEvaluation_sign hθ P J x hp
    rw [hc.2, map_smul, smul_comm, hm] at e
    rw [map_sub, sub_eq_zero, LinearMap.map_smul_of_tower, MonoidHom.mul_apply, Units.val_mul,
      MonoidHom.pow_apply, Units.val_pow_eq_pow_val, weightProd_apply, map_one, ← e]
    simp [coverWeight, chartWeight_one]
    rfl
  have hX := action_smul_indexProd (hθ := hθ) (P := P) (J := J)
  refine ⟨k + 1, WeightedModule.indexProd J ^ 1 • m, ?_, ?_⟩
  swap
  · rw [map_smul, ← hm, smul_smul, ← pow_add, add_comm]
  rintro ⟨s, u⟩
  rw [hX]
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [h1, smul_comm (WeightedModule.indexProd J ^ 1), smul_smul]
    congr 1
    simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, Units.val_mul,
      Units.val_pow_eq_pow_val]
    exact mul_comm _ _ |>.trans (mul_assoc _ _ _)
  · have hxs : WeightedModule.indexProd J ^ 1 • M.action (s, -1) m =
        WeightedModule.indexProd J ^ 1 •
          (((c * WeightedModule.weightProd (closureCover n).signedWeight J ^ k) (s, -1) : ℂˣ) : ℂ) •
            m := by
      have e := congrArg (M.action (s, 1)) h2
      rw [hX, hX, map_smul, ← action_eq_comp] at e
      have e' := smul_right_injective M.carrier (Units.ne_zero _) e
      rw [e', smul_comm (WeightedModule.indexProd J ^ 1), h1,
        smul_comm (WeightedModule.indexProd J ^ 1),
        smul_smul, ← Units.val_mul, ← map_mul, Prod.mk_mul_mk, mul_one, one_mul,
        smul_comm (WeightedModule.indexProd J ^ 1)]
    rw [hxs, smul_comm (WeightedModule.indexProd J ^ 1), smul_smul]
    congr 1
    simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, Units.val_mul,
      Units.val_pow_eq_pow_val]
    exact mul_comm _ _ |>.trans (mul_assoc _ _ _)

/-- **Every section of a weight is the evaluation of one fixed by `B`.** -/
theorem exists_isBorelFixed_eq {c : ScaledTorus n 1 × ℤˣ →* ℂˣ} (hdiag : IsUnitOnDiagonal c)
    {y : (bundleModule hθ P).Local J} (hy : y ∈ (bundleModule hθ P).localWeight J c) :
    ∃ x, IsBorelFixed hθ P J x ∧ IsOfWeight c x ∧ localEvaluation hθ P J x = y := by
  obtain ⟨k, m, hm, hk⟩ := hy
  have hwt : ∀ g, (bundleModule hθ P).action g m =
      (((c * WeightedModule.weightProd (closureCover n).signedWeight J ^ k) g : ℂˣ) : ℂ) • m :=
    hm
  obtain ⟨p', hpe, hpg⟩ := exists_isEquivariantSection (P := P) hθ (coverCharacter_pow_mem J k)
    (moduleValue_mem hθ P m) fun t => by
      have e := congrArg (moduleValue hθ P) (hwt ((t, 1), 1))
      rw [moduleValue_action, map_smul] at e
      rw [e]
      congr 1
      rw [MonoidHom.mul_apply, hdiag, one_mul, MonoidHom.pow_apply, Units.val_pow_eq_pow_val,
        weightProd_apply, Units.val_inv_eq_inv_val, MonoidHom.pow_apply, Units.val_pow_eq_pow_val,
        coe_coverCharacter, inv_pow]
      rfl
  obtain ⟨p, rfl⟩ := (asTensor hθ P).surjective p'
  obtain ⟨x, hx⟩ := ((Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units
    ((bundleComplex hθ P).toLocal J) (⟨_, k, rfl⟩ : Submonoid.powers (coverFunction J)))).2
      ((bundleComplex hθ P).toLocal J p)
  change coverFunction J ^ k • x = (bundleComplex hθ P).toLocal J p at hx
  have hev : toModule hθ P p = m := moduleValue_injective hθ P
    ((moduleValue_toModule hθ P p).trans hpg)
  have hxy : localEvaluation hθ P J x = y :=
    (bundleModule hθ P).smul_pow_injective J k
      ((smul_localEvaluation hθ P J hx).trans (by rw [hev]; exact hk.symm))
  have hfix : IsBorelFixed hθ P J x := fun b => by
    set g : EquivGroup Unit n 1 := ((), fun _ => b, 1)
    refine ((Module.End.isUnit_iff _).1 (IsLocalizedModule.map_units
      ((bundleComplex hθ P).toLocal J) (⟨_, k, rfl⟩ : Submonoid.powers (coverFunction J)))).1 ?_
    show coverFunction J ^ k • _ = coverFunction J ^ k • x
    have e : (bundleComplex hθ P).rep g p = ((coverCharacter J ^ k) g)⁻¹.val • p :=
      (asTensor hθ P).injective (by rw [asTensor_rep, map_smul, hpe.rep_borel b])
    have hw : coverWeight J g⁻¹ ^ k • coverFunction J ^ k •
        (bundleComplex hθ P).localRep J g x =
        coverWeight J g⁻¹ ^ k • coverFunction J ^ k • x := by
      rw [← smul_assoc, ← functionRep_coverFunction, ← PeriodicComplex.localRep_smul, hx,
        PeriodicComplex.localRep_toLocal, e, LinearMap.map_smul_of_tower]
      congr 1
    refine smul_right_injective _ (pow_ne_zero k fun h0 => ?_) hw
    simpa [h0] using coverWeight_mul_inv J g
  refine ⟨x, hfix, ⟨fun s => ?_, ?_⟩, hxy⟩
  · refine (isBorelFixed_torus hfix s).eq (fun b => by rw [map_smul, hfix b])
      ((bundleModule hθ P).smul_pow_injective J k ?_)
    show _ • _ = _ • _
    rw [localEvaluation_torus hθ P J s hx, hev, hwt, LinearMap.map_smul_of_tower, map_smul,
      smul_comm (WeightedModule.indexProd J ^ k), smul_localEvaluation hθ P J hx, hev, smul_smul,
      MonoidHom.mul_apply, Units.val_mul, MonoidHom.pow_apply, Units.val_pow_eq_pow_val,
      weightProd_apply, mul_left_comm, ← mul_pow, mul_inv_cancel₀, one_pow, mul_one]
    exact fun h0 => by simpa [h0] using coverWeight_mul_inv J (torusIncl Unit n 1 s)
  · refine IsBorelFixed.eq (fun b => ?_) (fun b => by rw [map_smul, hfix b])
      ((bundleModule hθ P).smul_pow_injective J k ?_)
    · rw [show (bundleComplex hθ P).localRep J _
          ((bundleComplex hθ P).localMap J (bundleComplex hθ P).sign x) =
          (bundleComplex hθ P).localMap J (bundleComplex hθ P).sign
            ((bundleComplex hθ P).localRep J _ x) from
        ((PeriodicComplex.localHom_localRep (bundleComplex hθ P).sign (c := 1)
          (fun m => by rw [one_smul, (bundleComplex hθ P).sign_rep]) x).trans (one_smul _ _)).symm,
        hfix b]
    show _ • _ = _ • _
    rw [localEvaluation_sign hθ P J x hx, hev, hwt, LinearMap.map_smul_of_tower, map_smul,
      smul_comm (WeightedModule.indexProd J ^ k), smul_localEvaluation hθ P J hx, hev,
      MonoidHom.mul_apply, Units.val_mul, MonoidHom.pow_apply, Units.val_pow_eq_pow_val,
      weightProd_apply, map_one]
    simp [coverWeight, chartWeight_one]

/-! ### Cochains -/

variable (hθ P)

theorem rootLie_eq_zero_of_ceMap_eq_zero {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (EquivGroup Unit n 1) W} (hρ : IsRationalRep unitFunctions ρ)
    {x : Finset (Root n 1) → W} (h : ceMap hρ x = 0) (a : Root n 1) : rootLie hρ a (x ∅) = 0 := by
  have e := congrFun h {a}
  rw [ceMap_eq, LinearMap.sum_apply, Finset.sum_apply,
    Finset.sum_eq_single a (fun b _ hb => ?_) (fun h' => absurd (Finset.mem_univ a) h')] at e
  · rw [LinearMap.sub_apply, Pi.sub_apply, LinearMap.sum_apply, Finset.sum_apply,
      Finset.sum_eq_zero (fun j _ => ?_), sub_zero] at e
    · change (if a ∈ ({a} : Finset (Root n 1)) then Forms.shuffle {a} (Finset.erase {a} a) •
        rootLie hρ a (x (Finset.erase {a} a)) else 0) = 0 at e
      simpa [Forms.shuffle] using e
    · have hne : Root.mk a.copy a.row j j.2.1 ∉ ({a} : Finset (Root n 1)) := fun h' => by
        simpa using (j.2.2).ne (congrArg Root.col (Finset.mem_singleton.1 h'))
      exact if_neg hne
  · rw [LinearMap.sub_apply, Pi.sub_apply, LinearMap.sum_apply, Finset.sum_apply,
      Finset.sum_eq_zero (fun j _ => ?_), sub_zero]
    · exact if_neg (by simpa using hb)
    · have hab : ∀ p q : Root n 1, p ≠ q → ∀ y : Finset (Root n 1) → W,
          formsExt p (formsExt q y) {a} = 0 := fun p q hpq y => by
        show (if p ∈ ({a} : Finset (Root n 1)) then
          _ • (if q ∈ Finset.erase {a} p then _ else (0 : W)) else 0) = 0
        split_ifs with h1 h2
        · simp only [Finset.mem_erase, Finset.mem_singleton] at h1 h2
          exact absurd (h2.2.trans h1.symm) h2.1
        · exact smul_zero _
        · rfl
      exact hab _ _ (fun h' => j.2.2.ne (congrArg Root.col h')) _

/-- The homogeneous cochains with invariant values and no forms. -/
def invariantCechCochains (q t : ℤ) (ε : ZMod 2) : Submodule ℂ (bundleComplex hθ P).Cochain :=
  (bundleComplex hθ P).gradedCochains q t ε ⊓
    LinearMap.ker ((bundleComplex hθ P).formsPart 0 - 1) ⊓
    ⨅ J, LinearMap.ker (ceMap ((bundleComplex hθ P).isRationalRep_localRep J) ∘ₗ LinearMap.proj J)

omit [FiniteDimensional ℂ U] in
theorem mem_invariantCechCochains {q t : ℤ} {ε : ZMod 2} {x : (bundleComplex hθ P).Cochain} :
    x ∈ invariantCechCochains hθ P q t ε ↔ x ∈ (bundleComplex hθ P).gradedCochains q t ε ∧
      (bundleComplex hθ P).formsPart 0 x = x ∧
      ∀ J, ceMap ((bundleComplex hθ P).isRationalRep_localRep J) (x J) = 0 := by
  simp [invariantCechCochains, sub_eq_zero, and_assoc]

/-- The cochains of evaluations. -/
def cochainEvaluation : (bundleComplex hθ P).Cochain →ₗ[ℂ] (bundleModule hθ P).Cochain :=
  LinearMap.pi fun J =>
    localEvaluation hθ P J ∘ₗ LinearMap.proj ∅ ∘ₗ LinearMap.proj J

omit [FiniteDimensional ℂ U] in
theorem cochainEvaluation_apply (x : (bundleComplex hθ P).Cochain) (J : Finset (ChartIndex n)) :
    cochainEvaluation hθ P x J = localEvaluation hθ P J (x J ∅) :=
  rfl

variable {hθ P} {q t : ℤ} {ε : ZMod 2}

omit [FiniteDimensional ℂ U] in
theorem apply_eq_zero_of_mem_invariantCechCochains {x : (bundleComplex hθ P).Cochain}
    (hx : x ∈ invariantCechCochains hθ P q t ε) (J : Finset (ChartIndex n)) {T : Finset (Root n 1)}
    (hT : T.card ≠ 0) : x J T = 0 := by
  rw [← ((mem_invariantCechCochains hθ P).1 hx).2.1, PeriodicComplex.formsPart_apply, if_neg hT]

theorem cochainDegree_mul_degreeCharacter (j : ℕ) (s : ScaledTorus n 1) (u : ℤˣ) :
    (((cochainDegree n 1 q t ε * MatrixFactorization.degreeCharacter n 1 (-1) ^ j) (s, u) : ℂˣ) :
        ℂ) =
      (s.2.1 : ℂ) ^ (-q) * (s.2.2 : ℂ) ^ ((j : ℤ) - 1 - t) * ((u : ℤ) : ℂ) ^ (ε.val + 1 + j) := by
  rw [MonoidHom.mul_apply, MonoidHom.pow_apply, Units.val_mul, Units.val_pow_eq_pow_val,
    cochainDegree_apply, show ((j : ℤ) - 1 - t) = (-1 - t) + j by ring,
    zpow_add₀ (Units.ne_zero _), zpow_natCast, pow_add _ (ε.val + 1)]
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp [MatrixFactorization.degreeCharacter, mul_comm, mul_left_comm]
  · simp [MatrixFactorization.degreeCharacter]
    rw [neg_pow]
    ring

theorem isUnitOnDiagonal_cochainDegree (j : ℕ) :
    IsUnitOnDiagonal (cochainDegree n 1 q t ε * MatrixFactorization.degreeCharacter n 1 (-1) ^ j) :=
  fun t' => Units.ext (by
    rw [cochainDegree_mul_degreeCharacter]
    simp)

omit [FiniteDimensional ℂ U] in
theorem isOfWeight_of_mem_gradedCochains {x : (bundleComplex hθ P).Cochain}
    (hx : x ∈ (bundleComplex hθ P).gradedCochains q t ε) (J : Finset (ChartIndex n)) :
    IsOfWeight (cochainDegree n 1 q t ε *
      MatrixFactorization.degreeCharacter n 1 (-1) ^ J.card) (x J ∅) := by
  obtain ⟨-, h1, h2⟩ := hx J ∅
  refine ⟨fun s => ?_, ?_⟩
  · have e := h2 ((), s)
    rw [show monomialWeight Unit (∅ : Finset (Root n 1)) = 1 from Finset.prod_empty,
      MonoidHom.one_apply, Units.val_one, one_smul] at e
    rw [cochainDegree_mul_degreeCharacter]
    simp only [Units.val_one, Int.cast_one, one_pow, mul_one]
    exact e
  · rw [h1, cochainDegree_mul_degreeCharacter]
    congr 1
    simp [pow_add, pow_succ]

omit [FiniteDimensional ℂ U] in
theorem isBorelFixed_of_mem_invariantCechCochains {x : (bundleComplex hθ P).Cochain}
    (hx : x ∈ invariantCechCochains hθ P q t ε) (J : Finset (ChartIndex n)) :
    IsBorelFixed hθ P J (x J ∅) :=
  rep_eq_self_of_rootLie_eq_zero ((bundleComplex hθ P).isRationalRep_localRep J)
    (fun a => rootLie_eq_zero_of_ceMap_eq_zero _
      (((mem_invariantCechCochains hθ P).1 hx).2.2 J) a)
    fun c => by
      have e := (isOfWeight_of_mem_gradedCochains ((mem_invariantCechCochains hθ P).1 hx).1 J).1
        (fun _ => c, 1)
      rw [isUnitOnDiagonal_cochainDegree J.card, Units.val_one, one_smul] at e
      exact e

omit [FiniteDimensional ℂ U] in
theorem cochainEvaluation_mem_graded {x : (bundleComplex hθ P).Cochain}
    (hx : x ∈ invariantCechCochains hθ P q t ε) :
    cochainEvaluation hθ P x ∈
      (bundleModule hθ P).graded Finset.univ (cochainDegree n 1 q t ε) := by
  refine ⟨fun J hJ => ?_, fun J => ?_⟩
  · obtain rfl : J = ∅ := by
      by_contra h
      exact hJ ⟨Finset.nonempty_iff_ne_empty.2 h, J.subset_univ⟩
    rw [cochainEvaluation_apply, ((((mem_invariantCechCochains hθ P).1 hx).1 ∅ ∅)).1 rfl, map_zero]
  · exact (isBorelFixed_of_mem_invariantCechCochains hx J).localEvaluation_mem_localWeight
      (isOfWeight_of_mem_gradedCochains ((mem_invariantCechCochains hθ P).1 hx).1 J)

theorem eq_zero_of_cochainEvaluation_eq_zero {x : (bundleComplex hθ P).Cochain}
    (hx : x ∈ invariantCechCochains hθ P q t ε) (h0 : cochainEvaluation hθ P x = 0) : x = 0 := by
  funext J T
  by_cases hT : T.card = 0
  · obtain rfl := Finset.card_eq_zero.1 hT
    exact (isBorelFixed_of_mem_invariantCechCochains hx J).eq_zero (congrFun h0 J)
  · exact apply_eq_zero_of_mem_invariantCechCochains hx J hT

theorem exists_cochainEvaluation_eq {y : (bundleModule hθ P).Cochain}
    (hy : y ∈ (bundleModule hθ P).graded Finset.univ (cochainDegree n 1 q t ε)) :
    ∃ x ∈ invariantCechCochains hθ P q t ε, cochainEvaluation hθ P x = y := by
  have h : ∀ J, ∃ v : (bundleComplex hθ P).Local J, IsBorelFixed hθ P J v ∧
      IsOfWeight (cochainDegree n 1 q t ε *
        MatrixFactorization.degreeCharacter n 1 (-1) ^ J.card) v ∧
      localEvaluation hθ P J v = y J ∧ (J = ∅ → v = 0) := fun J => by
    obtain ⟨v, h1, h2, h3⟩ := exists_isBorelFixed_eq (isUnitOnDiagonal_cochainDegree J.card)
      (hy.2 J)
    refine ⟨v, h1, h2, h3, fun hJ => h1.eq_zero ?_⟩
    rw [h3, hy.1 J fun h => h.1.ne_empty hJ]
  choose v hfix hwt hev hv0 using h
  refine ⟨fun J T => if T.card = 0 then v J else 0, (mem_invariantCechCochains hθ P).2
    ⟨fun J T => ?_, ?_, fun J => ?_⟩, funext fun J => ?_⟩
  · by_cases hT : T.card = 0
    swap
    · simp [hT]
    obtain rfl := Finset.card_eq_zero.1 hT
    simp only [Finset.card_empty, if_true]
    refine ⟨hv0 J, ?_, fun s => ?_⟩
    · rw [(hwt J).2, cochainDegree_mul_degreeCharacter]
      congr 1
      simp [pow_add, pow_succ]
    · rw [show monomialWeight Unit (∅ : Finset (Root n 1)) = 1 from Finset.prod_empty,
        MonoidHom.one_apply, Units.val_one, one_smul]
      refine ((hwt J).1 s.2).trans ?_
      rw [cochainDegree_mul_degreeCharacter]
      simp
  · funext J T
    rw [PeriodicComplex.formsPart_apply]
    split_ifs <;> rfl
  · funext T
    rw [Pi.zero_apply, ceMap_eq, LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hl : rootLie ((bundleComplex hθ P).isRationalRep_localRep J) a (v J) = 0 := by
      rw [rootLie_eq]
      have e : ∀ s : ℂ, (bundleComplex hθ P).localRep J (rootSubgroup a s) (v J) = v J :=
        fun s => by
          convert hfix J ((rootSubgroup (G := Unit) a s).2.1 0) using 3
          exact Prod.ext rfl (Prod.ext (funext fun k => by rw [Subsingleton.elim k 0]) rfl)
      simp only [e]
      exact curveDeriv_const _
    rw [LinearMap.sub_apply, Pi.sub_apply, LinearMap.sum_apply, Finset.sum_apply,
      Finset.sum_eq_zero fun j _ => ?_, sub_zero]
    · show (if a ∈ T then Forms.shuffle {a} (T.erase a) •
        rootLie ((bundleComplex hθ P).isRationalRep_localRep J) a
          (if (T.erase a).card = 0 then v J else 0) else 0) = 0
      split_ifs <;> simp [hl]
    · rw [Module.End.mul_apply, Module.End.mul_apply]
      have hint : formsInt a (fun T : Finset (Root n 1) => if T.card = 0 then v J else 0) = 0 := by
        funext U
        show (if a ∈ U then (0 : (bundleComplex hθ P).Local J) else _ •
          (if (insert a U).card = 0 then v J else 0)) = 0
        split_ifs with h1 h2
        · rfl
        · simp at h2
        · exact smul_zero _
      rw [hint, map_zero, map_zero]
      rfl
  · rw [cochainEvaluation_apply]
    exact (congrArg _ (if_pos Finset.card_empty)).trans (hev J)

omit [FiniteDimensional ℂ U] in
theorem coverProjection_hyperDifferential_mem_invariantCechCochains
    {x : (bundleComplex hθ P).Cochain} (hx : x ∈ invariantCechCochains hθ P q (t - 1) (ε + 1)) :
    (bundleComplex hθ P).coverProjection ((bundleComplex hθ P).hyperDifferential x) ∈
      invariantCechCochains hθ P q t ε := by
  obtain ⟨hg, hf, hce⟩ := (mem_invariantCechCochains hθ P).1 hx
  have hx0 : ∀ T, x ∅ T = 0 := fun T => (hg ∅ T).1 rfl
  have hcov : (bundleComplex hθ P).coverProjection
      ((bundleComplex hθ P).hyperDifferential x) = (bundleComplex hθ P).hyperDifferential x := by
    funext J T
    by_cases hJ : J = ∅
    · subst hJ
      simp [PeriodicComplex.coverProjection,
        (bundleComplex hθ P).hyperDifferential_empty hx0]
    · simp [PeriodicComplex.coverProjection, hJ]
  rw [hcov]
  have htop : ∀ J T, T.card ≠ 0 → (bundleComplex hθ P).hyperDifferential x J T = 0 :=
    fun J T hT => by
      rw [PeriodicComplex.hyperDifferential_apply,
        apply_eq_zero_of_mem_invariantCechCochains hx J hT,
        map_zero, smul_zero, zero_add, Finset.sum_eq_zero fun i _ => by
          rw [apply_eq_zero_of_mem_invariantCechCochains hx _ hT, map_zero, smul_zero],
        zero_add, hce J, Pi.zero_apply, smul_zero]
  have hw : (bundleComplex hθ P).formsPart 0 ((bundleComplex hθ P).hyperDifferential x) =
      (bundleComplex hθ P).hyperDifferential x := funext fun J => funext fun T => by
    rw [PeriodicComplex.formsPart_apply]
    split_ifs with hT
    · rfl
    · exact (htop J T hT).symm
  refine (mem_invariantCechCochains hθ P).2 ⟨?_, hw, ?_⟩
  · have h := (bundleComplex hθ P).coverProjection_hyperDifferential_mem_gradedCochains hg
    rwa [Module.End.mul_apply, hcov, sub_add_cancel, add_assoc, show (1 : ZMod 2) + 1 = 0 from rfl,
      add_zero] at h
  · exact PeriodicComplex.ceMap_eq_zero_of_formsPart_zero hw fun J T _ => by
      rw [PeriodicComplex.hyperDifferential_hyperDifferential]
      rfl

/-- Evaluation commutes with the differentials. -/
theorem cochainEvaluation_hyperDifferential {x : (bundleComplex hθ P).Cochain}
    (hx : x ∈ invariantCechCochains hθ P q t ε) :
    cochainEvaluation hθ P
        ((bundleComplex hθ P).coverProjection ((bundleComplex hθ P).hyperDifferential x)) =
      (bundleModule hθ P).coverDifferential Finset.univ (cochainEvaluation hθ P x) := by
  funext J
  rw [cochainEvaluation_apply, WeightedModule.coverDifferential_apply]
  by_cases hJ : J = ∅
  · subst hJ
    rw [LocalizedCech.proj_apply_of_notMem fun h => h.1.ne_empty rfl]
    simp [PeriodicComplex.coverProjection]
  rw [LocalizedCech.proj_apply_of_mem (show J ∈ cover Finset.univ from
      ⟨Finset.nonempty_iff_ne_empty.2 hJ, J.subset_univ⟩),
    LocalizedCech.differential_apply]
  have e : (bundleComplex hθ P).coverProjection ((bundleComplex hθ P).hyperDifferential x) J ∅ =
      (bundleComplex hθ P).hyperDifferential x J ∅ := by
    simp [PeriodicComplex.coverProjection, hJ]
  rw [e, PeriodicComplex.hyperDifferential_apply,
    ((mem_invariantCechCochains hθ P).1 hx).2.2 J, Pi.zero_apply, smul_zero, add_zero, map_add,
    map_smul, (isBorelFixed_of_mem_invariantCechCochains hx J).localEvaluation_differential,
    cochainEvaluation_apply, Finset.card_empty, add_zero, map_sum]
  have hs : ∀ (k : ℕ) (v : (bundleModule hθ P).Local J),
      ((-1 : MvPolynomial (ChartIndex n) ℂ) ^ k) • v = (-1 : ℂ) ^ k • v := fun k v => by
    rw [← algebraMap_smul (MvPolynomial (ChartIndex n) ℂ) ((-1 : ℂ) ^ k) v, map_pow, map_neg,
      map_one]
  rw [hs]
  refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
  rw [map_smul, LocalizedCech.sign, hs, localEvaluation_restriction hθ P J hi,
    cochainEvaluation_apply]
  have key : ∀ I I' : Finset (ChartIndex n), I = I' →
      LocalizedCech.restrict (fun j => (MvPolynomial.X j : MvPolynomial (ChartIndex n) ℂ))
        (bundleModule hθ P).toLocal I J (localEvaluation hθ P I (x I ∅)) =
      LocalizedCech.restrict (fun j => (MvPolynomial.X j : MvPolynomial (ChartIndex n) ℂ))
        (bundleModule hθ P).toLocal I' J (localEvaluation hθ P I' (x I' ∅)) := by
    rintro I _ rfl
    rfl
  exact congrArg _ (key _ _ (Finset.ext fun a => by simp))

/-! ### The comparison of the homologies -/

variable (hθ P) (q t : ℤ) (ε : ZMod 2)

theorem cochainDegree_mul_degreeCharacter_one :
    cochainDegree n 1 q t ε * MatrixFactorization.degreeCharacter n 1 (-1) =
      cochainDegree n 1 q (t - 1) (ε + 1) := by
  refine MonoidHom.ext fun ⟨s, u⟩ => Units.ext ?_
  have h := cochainDegree_mul_degreeCharacter (q := q) (t := t) (ε := ε) 1 s u
  simp only [MonoidHom.mul_apply, MonoidHom.pow_apply, pow_one] at h ⊢
  rw [h, cochainDegree_apply, show ((1 : ℕ) : ℤ) - 1 - t = -1 - (t - 1) by omega]
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, pow_succ,
      PeriodicComplex.neg_one_pow_val_add_one]
    ring

/-- **The hypercohomology of the derived invariants with values in a bundle is the Čech homology
of the factorization tensored with the constant one.** -/
theorem nonempty_hypercohomology_equiv_cech :
    Nonempty ((bundleComplex hθ P).Hypercohomology q t ε ≃ₗ[ℂ]
      (bundleModule hθ P).Homology Finset.univ (cochainDegree n 1 q t ε)) := by
  set Q := bundleComplex hθ P with hQ
  set M := bundleModule hθ P with hM
  let S : Submodule ℂ Q.Cochain :=
    invariantCechCochains hθ P q t ε ⊓ LinearMap.ker (Q.coverProjection * Q.hyperDifferential)
  let toHyper : S →ₗ[ℂ] Q.Hypercohomology q t ε :=
    Submodule.mkQ _ ∘ₗ Submodule.inclusion
      (show S ≤ Q.hyperCycles q t ε from fun x hx =>
        ⟨((mem_invariantCechCochains hθ P).1 hx.1).1, hx.2⟩)
  let toCech : S →ₗ[ℂ] M.Homology Finset.univ (cochainDegree n 1 q t ε) :=
    Submodule.mkQ _ ∘ₗ ((cochainEvaluation hθ P).restrict fun x (hx : x ∈ S) =>
      ⟨cochainEvaluation_mem_graded hx.1, by
        show M.coverDifferential Finset.univ (cochainEvaluation hθ P x) = 0
        rw [← cochainEvaluation_hyperDifferential hx.1,
          show Q.coverProjection (Q.hyperDifferential x) = 0 from hx.2, map_zero]⟩)
  have hcyc : ∀ z ∈ Q.hyperCycles q t ε, Q.hyperDifferential z = 0 := fun z hz => funext fun J =>
    funext fun T => by
      by_cases hJ : J = ∅
      · subst hJ
        exact Q.hyperDifferential_empty (fun U => (hz.1 ∅ U).1 rfl) T
      · have e := congrFun (congrFun
          (show Q.coverProjection (Q.hyperDifferential z) = 0 from hz.2) J) T
        simpa [PeriodicComplex.coverProjection, hJ] using e
  have hcov : ∀ {t' : ℤ} {ε' : ZMod 2}, ∀ y ∈ Q.gradedCochains q t' ε',
      Q.coverProjection (Q.hyperDifferential y) = Q.hyperDifferential y := fun y hy => by
    funext J T
    by_cases hJ : J = ∅
    · subst hJ
      simp [PeriodicComplex.coverProjection, Q.hyperDifferential_empty (fun U => (hy ∅ U).1 rfl)]
    · simp [PeriodicComplex.coverProjection, hJ]
  have hH : Function.Surjective toHyper := fun a => by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨y, hy, hw, hce⟩ := PeriodicComplex.exists_invariant_cycle z.2.1 (hcyc z z.2)
    have hb : Q.hyperDifferential y ∈ Q.hyperBoundaries q t ε := ⟨y, hy, hcov y hy⟩
    have hz' := sub_mem z.2 (Q.hyperBoundaries_le_hyperCycles q t ε hb)
    refine ⟨⟨_, (mem_invariantCechCochains hθ P).2 ⟨hz'.1, hw, hce⟩, hz'.2⟩,
      (Submodule.Quotient.eq _).2 ?_⟩
    show (z : Q.Cochain) - Q.hyperDifferential y - z ∈ Q.hyperBoundaries q t ε
    simpa using neg_mem hb
  have hC : Function.Surjective toCech := fun a => by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨x, hx, hxy⟩ := exists_cochainEvaluation_eq y.2.1
    refine ⟨⟨x, hx, ?_⟩, congrArg Submodule.Quotient.mk (Subtype.ext hxy)⟩
    show Q.coverProjection (Q.hyperDifferential x) = 0
    refine eq_zero_of_cochainEvaluation_eq_zero (q := q) (t := t + 1) (ε := ε + 1)
      (coverProjection_hyperDifferential_mem_invariantCechCochains ?_) ?_
    · rwa [add_sub_cancel_right, add_assoc, show (1 : ZMod 2) + 1 = 0 from rfl, add_zero]
    · rw [cochainEvaluation_hyperDifferential hx, hxy]
      exact y.2.2
  have hker : LinearMap.ker toHyper = LinearMap.ker toCech := by
    ext x
    have h1 : x ∈ LinearMap.ker toHyper ↔ (x : Q.Cochain) ∈ Q.hyperBoundaries q t ε :=
      Submodule.Quotient.mk_eq_zero _
    have h2 : x ∈ LinearMap.ker toCech ↔
        cochainEvaluation hθ P x ∈ M.boundaries Finset.univ (cochainDegree n 1 q t ε) :=
      Submodule.Quotient.mk_eq_zero _
    rw [h1, h2, PeriodicComplex.hyperBoundaries, WeightedModule.boundaries, Submodule.mem_map,
      Submodule.mem_map, cochainDegree_mul_degreeCharacter_one]
    constructor
    · rintro ⟨y, hy, e⟩
      have e' : Q.hyperDifferential y = (x : Q.Cochain) := (hcov y hy).symm.trans e
      obtain ⟨y', hy', hf, hce, hd⟩ := PeriodicComplex.exists_invariant_primitive hy
        (by rw [e']; exact ((mem_invariantCechCochains hθ P).1 x.2.1).2.1)
      have hy'' := (mem_invariantCechCochains hθ P).2 ⟨hy', hf, hce⟩
      exact ⟨_, cochainEvaluation_mem_graded hy'', by
        rw [← cochainEvaluation_hyperDifferential hy'', hcov y' hy', hd, e']⟩
    · rintro ⟨w, hw, e⟩
      obtain ⟨y, hy, rfl⟩ := exists_cochainEvaluation_eq hw
      refine ⟨y, ((mem_invariantCechCochains hθ P).1 hy).1, ?_⟩
      show Q.coverProjection (Q.hyperDifferential y) = (x : Q.Cochain)
      refine sub_eq_zero.1 (eq_zero_of_cochainEvaluation_eq_zero
        (sub_mem (coverProjection_hyperDifferential_mem_invariantCechCochains hy) x.2.1) ?_)
      rw [map_sub, cochainEvaluation_hyperDifferential hy, e, sub_self]
  exact ⟨(LinearMap.quotKerEquivOfSurjective toHyper hH).symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ hker ≪≫ₗ LinearMap.quotKerEquivOfSurjective toCech hC⟩

/-- **The homology `ℍ^k` of a closure on the restricted space.** -/
theorem nonempty_hypercohomology_tensorExteriorDual_equiv (k : ℕ) :
    Nonempty (((invariantComplex P).tensorExteriorDual k).Hypercohomology q t ε ≃ₗ[ℂ]
      ((EquivariantFactorization.tensorObj P (EquivariantFactorization.constantObj
        (restrictedSpace n) (exteriorDualRep n k) (isRationalRep_exteriorDualRep k))).cechModule
          (closureCover n)).Homology Finset.univ (cochainDegree n 1 q t ε)) :=
  nonempty_hypercohomology_equiv_cech (isRationalRep_exteriorDualRep k) P q t ε

end OblomkovRozansky
