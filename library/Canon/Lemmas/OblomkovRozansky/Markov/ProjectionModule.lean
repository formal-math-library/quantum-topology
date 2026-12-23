/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.Markov.FibreClassFunction
import Canon.Lemmas.OblomkovRozansky.Markov.RowModel
import Canon.Lemmas.OblomkovRozansky.RootLevels
import Canon.Lemmas.OblomkovRozansky.WeightedCechClassMap

/-!
# The modules of the projection forgetting a row

A factorisation of zero of rank `n + 1` pulled back to the row space has, on the joint cover by the
charts of both ranks, a module with weights to which the module of the factorisation maps.  The
sets of indices meeting the charts of rank `n + 2` form an exact subquotient, since their minors
are multiples of those of rank `n + 1`, and the constant and the class of the fibres give maps to
the sets meeting both parts.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main definitions

* `OblomkovRozansky.Markov.rowPullback P`: the factorisation on the row space.
* `OblomkovRozansky.Markov.jointModule P`: its module on the joint cover.
* `OblomkovRozansky.Markov.rowLevels P`: the splitting by the roots of the first row.
* `OblomkovRozansky.Markov.pullModule P k`: the map from the module of rank `n + 1`, with the
  sign of degree `k`.

## Main results

* `OblomkovRozansky.Markov.exactOn_jointModule`: the exact subquotient.
* `OblomkovRozansky.Markov.isClassData_constant`, `OblomkovRozansky.Markov.isClassData_classFn`.
-/

noncomputable section

open Matrix MatrixFactorization MatrixFactorization.BorelSpace LocalizedCech
  LocalizedCech.WeightedModule MvPolynomial

namespace OblomkovRozansky.Markov

open FreeTriple (matrixPart pairFactor evalAt)

variable {n : ℕ}

/-! ### The joint cover -/

/-- In the order of the joint cover the charts of rank `n + 1` come before those of rank `n + 2`. -/
theorem baseEmbedding_lt_fibreEmbedding (i : ChartIndex (n + 1)) (b : ChartIndex (n + 2)) :
    baseEmbedding n i < fibreEmbedding n b :=
  Sum.Lex.inl_lt_inr i b

/-- Every index of the joint cover is a chart of rank `n + 1` or one of rank `n + 2`. -/
theorem map_baseEmbedding_union_fibreSet :
    Finset.univ.map (baseEmbedding n).toEmbedding ∪ fibreSet n = Finset.univ := by
  refine Finset.eq_univ_of_forall fun a => ?_
  rcases a with i | i
  exacts [Finset.mem_union_left _ (Finset.mem_map_of_mem _ (Finset.mem_univ i)),
    Finset.mem_union_right _ (Finset.mem_map_of_mem _ (Finset.mem_univ i))]

/-- No chart of rank `n + 1` is one of rank `n + 2`. -/
theorem baseEmbedding_notMem_fibreSet (i : ChartIndex (n + 1)) : baseEmbedding n i ∉ fibreSet n :=
  fun h => by
    obtain ⟨b, -, hb⟩ := Finset.mem_map.1 h
    exact (baseEmbedding_lt_fibreEmbedding i b).ne' hb

variable (n) in
/-- Both covers of the row space at once. -/
def jointCover : (rowSpace n).CoverFamily (JointIndex n) where
  fn a := Sum.elim (rowBaseCover n).fn (rowCover n).fn (ofLex a)
  weight a := Sum.elim (rowBaseCover n).weight (rowCover n).weight (ofLex a)
  fn_smul a := by
    rcases a with i | i
    exacts [(rowBaseCover n).fn_smul i, (rowCover n).fn_smul i]

/-! ### The factorisation on the row space -/

/-- Forgetting the first row needs no correction along the roots. -/
theorem forgetRow_rootPart (r : Root (n + 2) 1) (t : ℂ) : (forgetRow n).rootPart r t = 1 :=
  Prod.ext (Subsingleton.elim _ _) rfl

/-- So the forms pulled back from rank `n + 1` are fixed by the corrections along the roots. -/
theorem isRootFixed_forgetRow {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (EquivGroup Unit (n + 2) 1) W)
    (M : Finset (Root (n + 2) 1) → RestrictedPoint (n + 1) → W) :
    (forgetRow n).IsRootFixed ρ M := fun r t T => by
  rw [forgetRow_rootPart, map_one]
  rfl

/-- A factorisation of zero of rank `n + 1` on the row space. -/
@[reducible]
def rowPullback (P : MixedFactorization (restrictedSpace (n + 1)) fun _ => 0) :
    MixedFactorization (rowSpace n) fun _ => 0 :=
  let Q := (forgetRow n).pullbackObj (inflateObj P) fun w => ⟨fun _ => w, const_mem_regularMaps _,
    fun r t => by rw [forgetRow_rootPart, map_one]; rfl, fun _ => rfl⟩
  { carrier := P.carrier
    rep := (P.rep.comp (dropHom Unit (n + 1) 1)).comp (forgetRow n).groupHom
    rational := Q.rational
    sign := P.sign
    sign_sign := P.sign_sign
    sign_rep := Q.sign_rep
    diff := (forgetRow n).pull (inflateForms (S := restrictedSpace (n + 1)) P.diff)
    homogeneous := Q.homogeneous
    filtered := Q.filtered
    total_total := Q.total_total }

variable (P : MixedFactorization (restrictedSpace (n + 1)) fun _ => 0)

/-- Its cochains on both covers. -/
abbrev jointModule : WeightedModule (jointCover n).signedWeight (degreeCharacter (n + 2) 1 (-1)) :=
  (rowPullback P).cechModule (jointCover n)

/-- The cochains of the factorisation of rank `n + 1`. -/
abbrev baseModule :
    WeightedModule (closureCover (n + 1)).signedWeight (degreeCharacter (n + 1) 1 (-1)) :=
  P.cechModule (closureCover (n + 1))

/-- Forms of rank `n + 1` on the row space. -/
abbrev pullForms {W : Type*} [AddCommGroup W] [Module ℂ W] :
    (Finset (Root (n + 1) 1) → RestrictedPoint (n + 1) → W) →ₗ[ℂ]
      Finset (Root (n + 2) 1) → RowPoint n → W :=
  (forgetRow n).pull ∘ₗ inflateForms (S := restrictedSpace (n + 1))

/-- The value of a pulled back form is that of the form, with its roots read in one rank more, at
the point without its first row. -/
theorem pullForms_apply {W : Type*} [AddCommGroup W] [Module ℂ W]
    (m : Finset (Root (n + 1) 1) → RestrictedPoint (n + 1) → W) (T : Finset (Root (n + 2) 1))
    (z : RowPoint n) :
    pullForms m T z = ∑ B, Forms.reindexCoeff (forgetRow n).rootMap B T •
      ∑ A, Forms.reindexCoeff Root.succ A B • m A z.drop := by
  rw [pullForms, LinearMap.comp_apply, Forms.reindex_apply]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [Forms.reindex_apply]
  rfl

/-- Cochains of rank `n + 1` pull back to cochains on the row space. -/
theorem pullForms_mem {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ (EquivGroup Unit (n + 2) 1) W)
    {m : Finset (Root (n + 1) 1) → RestrictedPoint (n + 1) → W}
    (hm : m ∈ (restrictedSpace (n + 1)).cochains W) :
    pullForms m ∈ (rowSpace n).fixedCochains ρ :=
  ⟨(forgetRow n).pull_mem_cochains (inflateForms_mem_cochains hm), fun g => by
    rw [show ((g, 1, 1) : StrongGroup Unit (n + 2) 1) = 1 from rfl]
    exact formRep_one _⟩

/-- The pullback of forms commutes with the total differentials. -/
theorem total_pullForms {m : Finset (Root (n + 1) 1) → RestrictedPoint (n + 1) → P.carrier}
    (hm : m ∈ (restrictedSpace (n + 1)).cochains P.carrier) :
    (rowPullback P).total (pullForms m) = pullForms (P.total m) := by
  have h := (forgetRow n).totalOp_pull (inflateObj P)
    ((forgetRow n).isRationalRep_pullRep (inflateObj P).rational) (fun _ _ _ => rfl)
    (σ' := P.sign) rfl (inflateForms_mem_cochains hm) (isRootFixed_forgetRow _ _)
  refine h.trans (congrArg (forgetRow n).pull ?_)
  exact totalOp_inflate P.rational P.sign P.diff hm

/-- The pullback of forms commutes with the parity. -/
theorem totalSign_pullForms {W : Type*} [AddCommGroup W] [Module ℂ W] (σ : W →ₗ[ℂ] W)
    (m : Finset (Root (n + 1) 1) → RestrictedPoint (n + 1) → W) :
    Forms.totalSign σ (pullForms m) = pullForms (Forms.totalSign σ m) := by
  funext T z
  simp only [Forms.totalSign, pullForms_apply, map_sum, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun A _ => ?_
  by_cases hB : Forms.reindexCoeff (forgetRow n).rootMap B T = 0
  · simp [hB]
  by_cases hA : Forms.reindexCoeff Root.succ A B = 0
  · simp [hA]
  rw [(Forms.eq_image_of_reindexCoeff_ne_zero _ hB).2, (Forms.eq_image_of_reindexCoeff_ne_zero _
    hA).2]
  rw [smul_comm, smul_comm ((-1 : ℂ) ^ A.card)]

variable (n) in
/-- Forgetting the first entry of the torus, with the parity. -/
def signedDrop : ScaledTorus (n + 2) 1 × ℤˣ →* ScaledTorus (n + 1) 1 × ℤˣ :=
  (dropScaled n).prodMap (MonoidHom.id ℤˣ)

/-- Every element of the smaller torus comes from one of the larger torus. -/
theorem signedDrop_surjective : Function.Surjective (signedDrop n) :=
  fun x => ⟨((fun k => Fin.cons 1 (x.1.1 k), x.1.2), x.2),
    Prod.ext (Prod.ext (_root_.funext fun k => _root_.funext fun i => by
      simp [signedDrop, dropScaled]) rfl) rfl⟩

variable (n) in
/-- Characters of rank `n + 1` read in one rank more. -/
def weightMap : (ScaledTorus (n + 1) 1 × ℤˣ →* ℂˣ) →* (ScaledTorus (n + 2) 1 × ℤˣ →* ℂˣ) :=
  MonoidHom.compHom' (signedDrop n)

/-- Different characters of rank `n + 1` stay different in one rank more. -/
theorem weightMap_injective : Function.Injective (weightMap n) := fun _ _ h =>
  MonoidHom.ext fun x => by
    obtain ⟨y, rfl⟩ := signedDrop_surjective x
    exact DFunLike.congr_fun h y

/-- The torus acts on pulled back forms through its last entries. -/
theorem formsAction_pullForms (s : ScaledTorus (n + 2) 1)
    (m : Finset (Root (n + 1) 1) → RestrictedPoint (n + 1) → P.carrier) :
    formsAction (rowSpace n) (rowPullback P).rep s (pullForms m) =
      pullForms (formsAction (restrictedSpace (n + 1)) P.rep (dropScaled n s) m) := by
  funext T z
  show (monomialWeight Unit T ((1 : Unit), s) : ℂ) • (rowPullback P).rep
      (torusIncl Unit (n + 2) 1 s) (pullForms m T ((torusIncl Unit (n + 2) 1 s)⁻¹ • z)) = _
  simp only [pullForms_apply, map_sum, map_smul, Finset.smul_sum, formsAction_apply,
    Pi.smul_apply]
  refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun A _ => ?_
  by_cases hB : Forms.reindexCoeff (forgetRow n).rootMap B T = 0
  · simp [hB]
  by_cases hA : Forms.reindexCoeff Root.succ A B = 0
  · simp [hA]
  rw [(forgetRow n).monomialWeight_rootMap hB, monomialWeight_succ hA, RowPoint.drop_smul,
    map_inv, dropHom_torusIncl,
    show (rowPullback P).rep (torusIncl Unit (n + 2) 1 s) =
      P.rep (torusIncl Unit (n + 1) 1 (dropScaled n s)) by
        rw [← dropHom_torusIncl]
        rfl]
  simp only [smul_smul]
  congr 1
  rw [show dropStrong Unit (n + 1) 1 ((forgetRow n).strongHom ((1 : Unit), s)) =
    ((1 : Unit), dropScaled n s) from rfl]
  ring

/-- The values of a cochain on both covers. -/
def jointValue : (jointModule P).carrier →ₗ[ℂ]
    Finset (Root (n + 2) 1) → RowPoint n → P.carrier :=
  Submodule.subtype _

/-- The values of a cochain of rank `n + 1`. -/
def baseValue : (baseModule P).carrier →ₗ[ℂ]
    Finset (Root (n + 1) 1) → RestrictedPoint (n + 1) → P.carrier :=
  Submodule.subtype _

/-- A cochain on both covers is determined by its values. -/
theorem jointValue_injective : Function.Injective (jointValue P) :=
  Submodule.injective_subtype _

/-- The values of a cochain of rank `n + 1` form a cochain of the restricted space. -/
theorem baseValue_mem (m : (baseModule P).carrier) :
    baseValue P m ∈ (restrictedSpace (n + 1)).cochains P.carrier :=
  (m : (restrictedSpace (n + 1)).fixedCochains P.rep).2.1

/-- The variable of a chart multiplies the values by the function of the chart. -/
theorem jointValue_smul_X (a : JointIndex n) (x : (jointModule P).carrier) :
    jointValue P ((X a : MvPolynomial (JointIndex n) ℂ) • x) =
      (rowSpace n).potentialMul ((jointCover n).fn a : RowPoint n → ℂ) (jointValue P x) :=
  EquivariantFactorization.cechModule_smul_X _ (jointCover n) a x

/-- The variable of a chart of rank `n + 1` multiplies the values by the function of the chart. -/
theorem baseValue_smul_X (i : ChartIndex (n + 1)) (m : (baseModule P).carrier) :
    baseValue P ((X i : MvPolynomial (ChartIndex (n + 1)) ℂ) • m) =
      (restrictedSpace (n + 1)).potentialMul
        ((closureCover (n + 1)).fn i : RestrictedPoint (n + 1) → ℂ) (baseValue P m) :=
  EquivariantFactorization.cechModule_smul_X _ (closureCover (n + 1)) i m

/-- The differential of the module on both covers is the total differential of the values. -/
theorem jointValue_differential (x : (jointModule P).carrier) :
    jointValue P ((jointModule P).differential x) = (rowPullback P).total (jointValue P x) :=
  rfl

/-- The differential of the module of rank `n + 1` is the total differential of the values. -/
theorem baseValue_differential (m : (baseModule P).carrier) :
    baseValue P ((baseModule P).differential m) = P.total (baseValue P m) :=
  rfl

/-- The torus acts on the values by its action on forms. -/
theorem jointValue_action_one (s : ScaledTorus (n + 2) 1) (x : (jointModule P).carrier) :
    jointValue P ((jointModule P).action (s, 1) x) =
      formsAction (rowSpace n) (rowPullback P).rep s (jointValue P x) :=
  EquivariantFactorization.fixedAction_one_right _ s x

/-- With the sign `-1` the action on the values also takes the parity. -/
theorem jointValue_action_neg_one (s : ScaledTorus (n + 2) 1) (x : (jointModule P).carrier) :
    jointValue P ((jointModule P).action (s, -1) x) =
      formsAction (rowSpace n) (rowPullback P).rep s (Forms.totalSign P.sign (jointValue P x)) :=
  EquivariantFactorization.fixedAction_neg_one _ s x

/-- In rank `n + 1` the torus acts on the values by its action on forms. -/
theorem baseValue_action_one (s : ScaledTorus (n + 1) 1) (m : (baseModule P).carrier) :
    baseValue P ((baseModule P).action (s, 1) m) =
      formsAction (restrictedSpace (n + 1)) P.rep s (baseValue P m) :=
  EquivariantFactorization.fixedAction_one_right _ s m

/-- In rank `n + 1` the sign `-1` also takes the parity of the values. -/
theorem baseValue_action_neg_one (s : ScaledTorus (n + 1) 1) (m : (baseModule P).carrier) :
    baseValue P ((baseModule P).action (s, -1) m) =
      formsAction (restrictedSpace (n + 1)) P.rep s (Forms.totalSign P.sign (baseValue P m)) :=
  EquivariantFactorization.fixedAction_neg_one _ s m

/-- A cochain of rank `n + 1` on the row space. -/
def pullCochain : (baseModule P).carrier →ₗ[ℂ] (jointModule P).carrier :=
  (pullForms ∘ₗ baseValue P).codRestrict _ fun m => pullForms_mem _ (baseValue_mem P m)

/-- The values of a pulled back cochain are the pulled back values. -/
theorem jointValue_pullCochain (m : (baseModule P).carrier) :
    jointValue P (pullCochain P m) = pullForms (baseValue P m) :=
  rfl

/-- The pullback of cochains sends the variable of a chart to that of the same chart in the joint
cover. -/
theorem pullCochain_smul_X (i : ChartIndex (n + 1)) (m : (baseModule P).carrier) :
    pullCochain P ((X i : MvPolynomial (ChartIndex (n + 1)) ℂ) • m) =
      (X (baseEmbedding n i) : MvPolynomial (JointIndex n) ℂ) • pullCochain P m := by
  refine jointValue_injective P ?_
  rw [jointValue_smul_X, jointValue_pullCochain, jointValue_pullCochain, baseValue_smul_X]
  funext T z
  simp only [pullForms_apply, potentialMul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun A _ => ?_
  rw [smul_comm (Forms.reindexCoeff Root.succ A B), smul_comm (Forms.reindexCoeff _ B T)]
  rfl

/-- The pullback of cochains is linear over the polynomials in the charts of rank `n + 1`. -/
theorem pullCochain_smul (p : MvPolynomial (ChartIndex (n + 1)) ℂ) (m : (baseModule P).carrier) :
    pullCochain P (p • m) = rename (baseEmbedding n) p • pullCochain P m := by
  induction p using MvPolynomial.induction_on generalizing m with
  | C a =>
    rw [rename_C, ← algebraMap_eq, ← algebraMap_eq, algebraMap_smul, algebraMap_smul,
      _root_.map_smul]
  | add p q hp hq => rw [add_smul, map_add, hp, hq, map_add, add_smul]
  | mul_X p i hp => rw [mul_smul, hp, pullCochain_smul_X, map_mul, rename_X, mul_smul]

/-- The action of a sign is linear over the polynomials in the charts. -/
theorem action_sign_smul (k : ℕ) (p : MvPolynomial (ChartIndex (n + 1)) ℂ)
    (m : (baseModule P).carrier) :
    (baseModule P).action (1, (-1) ^ k) (p • m) = p • (baseModule P).action (1, (-1) ^ k) m := by
  induction p using MvPolynomial.induction_on generalizing m with
  | C a => rw [← algebraMap_eq, algebraMap_smul, algebraMap_smul, _root_.map_smul]
  | add p q hp hq => rw [add_smul, map_add, hp, hq, add_smul]
  | mul_X p i hp =>
    rw [mul_smul, hp, (baseModule P).action_smul,
      show ((closureCover (n + 1)).signedWeight i (1, (-1) ^ k) : ℂ) = 1 by
        simp [CoverFamily.signedWeight], one_smul, mul_smul]

/-- The map of modules, with the sign of degree `k`. -/
def pullModule (k : ℕ) : (baseModule P).carrier →ₗ[MvPolynomial (ChartIndex (n + 1)) ℂ]
    ((jointModule P).comapIndex (baseEmbedding n)).carrier where
  toFun m := pullCochain P ((baseModule P).action (1, (-1) ^ k) m)
  map_add' m m' := by rw [map_add, map_add]
  map_smul' p m := by
    rw [action_sign_smul, pullCochain_smul]
    rfl

/-- The map of modules is the pullback of cochains after the action of the sign of degree `k`. -/
theorem pullModule_apply (k : ℕ) (m : (baseModule P).carrier) :
    (pullModule P k m : (jointModule P).carrier) =
      pullCochain P ((baseModule P).action (1, (-1) ^ k) m) :=
  rfl

/-- The map of modules preserves the weights, read in one rank more. -/
theorem pullModule_mem_weightSpace (k : ℕ) {b : ScaledTorus (n + 1) 1 × ℤˣ →* ℂˣ}
    {m : (baseModule P).carrier} (hm : m ∈ (baseModule P).weightSpace b) :
    pullModule P k m ∈ (jointModule P).weightSpace (weightMap n b) := by
  rintro ⟨s, u⟩
  set m' := (baseModule P).action (1, (-1) ^ k) m with hm'def
  have hm' : m' ∈ (baseModule P).weightSpace b := by
    rw [hm'def, (baseModule P).mem_weightSpace.1 hm]
    exact Submodule.smul_mem _ _ hm
  refine jointValue_injective P ?_
  show jointValue P ((jointModule P).action (s, u) (pullCochain P m')) =
    jointValue P ((b (dropScaled n s, u) : ℂ) • pullCochain P m')
  rw [← _root_.map_smul (pullCochain P), ← (baseModule P).mem_weightSpace.1 hm',
    jointValue_pullCochain]
  rcases Int.units_eq_one_or u with rfl | rfl
  · refine (jointValue_action_one P s _).trans ?_
    refine (formsAction_pullForms P s (baseValue P m')).trans ?_
    rw [baseValue_action_one]
  · refine (jointValue_action_neg_one P s _).trans ?_
    refine (congrArg (formsAction (rowSpace n) (rowPullback P).rep s)
      (totalSign_pullForms P.sign (baseValue P m'))).trans ?_
    refine (formsAction_pullForms P s _).trans ?_
    rw [baseValue_action_neg_one]

/-- The map of modules commutes with the differentials up to the sign of degree `k`. -/
theorem pullModule_differential (k : ℕ) (m : (baseModule P).carrier) :
    pullModule P k ((baseModule P).differential m) =
      (-1 : ℂ) ^ k • ((jointModule P).differential (pullModule P k m) :
        (jointModule P).carrier) := by
  set m' := (baseModule P).action (1, (-1) ^ k) m with hm'def
  have h := (baseModule P).differential_action (1, (-1) ^ k) m
  have hd : (degreeCharacter (n + 1) 1 (-1) (1, (-1) ^ k) : ℂ) = (-1) ^ k := by
    simp [degreeCharacter, ← inv_pow, inv_neg]
  rw [hd, ← hm'def] at h
  refine jointValue_injective P ?_
  rw [pullModule_apply, pullModule_apply, ← hm'def, _root_.map_smul (jointValue P),
    jointValue_differential, jointValue_pullCochain, jointValue_pullCochain]
  refine Eq.trans ?_ (congrArg ((-1 : ℂ) ^ k • ·)
    (total_pullForms P (baseValue_mem P m'))).symm
  rw [← baseValue_differential, ← _root_.map_smul pullForms, ← _root_.map_smul (baseValue P), h,
    smul_smul, ← mul_pow]
  simp

/-! ### The degree in the roots of the first row -/

variable (n) in
/-- The roots of the first row of rank `n + 2`. -/
abbrev rowRoots : Finset (Root (n + 2) 1) :=
  Finset.univ.filter fun a => a.row = 0

/-- The pulled back factorisation has no part of the differential along the roots of the first row.
-/
theorem rowPullback_diff_eq_zero {U : Finset (Root (n + 2) 1)}
    (hU : ∃ a ∈ U, a ∈ rowRoots n) : (rowPullback P).diff U = 0 := by
  obtain ⟨a, haU, ha⟩ := hU
  funext z
  show pullForms P.diff U z = 0
  rw [pullForms_apply]
  refine Finset.sum_eq_zero fun B _ => ?_
  by_cases hB : Forms.reindexCoeff (forgetRow n).rootMap B U = 0
  · rw [hB, zero_smul]
  rw [Finset.sum_eq_zero fun A _ => ?_, smul_zero]
  by_cases hA : Forms.reindexCoeff Root.succ A B = 0
  · rw [hA, zero_smul]
  exfalso
  obtain ⟨b, hbB, rfl⟩ := Finset.mem_image.1
    ((Forms.eq_image_of_reindexCoeff_ne_zero _ hB).1 ▸ haU)
  obtain ⟨c, -, rfl⟩ := Finset.mem_image.1
    ((Forms.eq_image_of_reindexCoeff_ne_zero _ hA).1 ▸ hbB)
  exact Fin.succ_ne_zero c.row (Finset.mem_filter.1 ha).2

/-- The degree in the roots of the first row. -/
def rowLevels : (jointModule P).LevelSplit :=
  (rowPullback P).rootLevels (jointCover n) (rowRoots n) (isBracketGraded_firstRow (n + 1))
    fun _ hU => rowPullback_diff_eq_zero P hU

/-! ### The invariant functions as scalars -/

/-- An invariant function as an operator on the module. -/
def invariantScalars : (rowSpace n).rootInvariants →+*
    Module.End (MvPolynomial (JointIndex n) ℂ) (jointModule P).carrier where
  toFun f :=
    { toFun := fun m => (⟨(rowSpace n).potentialMul (f : RowPoint n → ℂ) m.1,
        potentialMul_mem_fixedCochains f.2.1 m.2⟩ :
          (rowSpace n).fixedCochains (rowPullback P).rep)
      map_add' := fun _ _ => Subtype.ext (funext fun _ => funext fun _ => smul_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => funext fun _ => smul_comm _ _ _) }
  map_one' := LinearMap.ext fun _ => Subtype.ext (funext fun _ => funext fun _ => one_smul _ _)
  map_mul' _ _ := LinearMap.ext fun _ => Subtype.ext (funext fun _ => funext fun _ => mul_smul _ _ _)
  map_zero' := LinearMap.ext fun _ => Subtype.ext (funext fun _ => funext fun _ => zero_smul _ _)
  map_add' _ _ := LinearMap.ext fun _ => Subtype.ext (funext fun _ => funext fun _ => add_smul _ _ _)

/-- The invariant function of a chart acts as the variable of the chart. -/
theorem invariantScalars_jointCover (a : JointIndex n) :
    invariantScalars P ((jointCover n).fn a) =
      (X a : MvPolynomial (JointIndex n) ℂ) • (1 : Module.End (MvPolynomial (JointIndex n) ℂ)
        (jointModule P).carrier) :=
  LinearMap.ext fun m => Subtype.ext
    (EquivariantFactorization.cechModule_smul_X _ (jointCover n) a m).symm

/-- The invariant functions commute with the differential. -/
theorem commute_invariantScalars (f : (rowSpace n).rootInvariants) :
    invariantScalars P f * (jointModule P).differential =
      (jointModule P).differential * invariantScalars P f :=
  LinearMap.ext fun m => Subtype.ext ((rowPullback P).total_potentialMul f.2 m.2.1).symm

/-- A semi-invariant function shifts the weights by its character. -/
theorem shiftsWeights_invariantScalars (f : (rowSpace n).rootInvariants)
    (χ : ScaledTorus (n + 2) 1 →* ℂˣ)
    (hf : ∀ s z, (f : RowPoint n → ℂ) ((torusIncl Unit (n + 2) 1 s)⁻¹ • z) =
      (χ s : ℂ) * (f : RowPoint n → ℂ) z) :
    ShiftsWeights (invariantScalars P f) (χ.comp (MonoidHom.fst _ ℤˣ)) := by
  rintro ⟨s, u⟩ m
  refine jointValue_injective P ?_
  have hv : ∀ x, jointValue P (invariantScalars P f x) =
      (rowSpace n).potentialMul (f : RowPoint n → ℂ) (jointValue P x) := fun x => rfl
  have hfm : ∀ (g : Finset (Root (n + 2) 1) → RowPoint n → P.carrier),
      formsAction (rowSpace n) (rowPullback P).rep s
          ((rowSpace n).potentialMul (f : RowPoint n → ℂ) g) =
        (χ s : ℂ) • (rowSpace n).potentialMul (f : RowPoint n → ℂ)
          (formsAction (rowSpace n) (rowPullback P).rep s g) := fun g => by
    funext T z
    show (monomialWeight Unit T ((1 : Unit), s) : ℂ) •
        (rowPullback P).rep (torusIncl Unit (n + 2) 1 s)
          ((f : RowPoint n → ℂ) ((torusIncl Unit (n + 2) 1 s)⁻¹ • z) •
            g T ((torusIncl Unit (n + 2) 1 s)⁻¹ • z)) =
      (χ s : ℂ) • (f : RowPoint n → ℂ) z • (monomialWeight Unit T ((1 : Unit), s) : ℂ) •
        (rowPullback P).rep (torusIncl Unit (n + 2) 1 s) (g T ((torusIncl Unit (n + 2) 1 s)⁻¹ • z))
    rw [hf, _root_.map_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  show jointValue P ((jointModule P).action (s, u) _) =
    jointValue P ((χ s : ℂ) • invariantScalars P f _)
  rw [map_smul (jointValue P)]
  rcases Int.units_eq_one_or u with rfl | rfl
  · rw [jointValue_action_one, hv, hv, jointValue_action_one, hfm]
  · rw [jointValue_action_neg_one, hv, hv, jointValue_action_neg_one, ← hfm]
    congr 1
    funext T z
    show (-1 : ℂ) ^ T.card • P.sign ((f : RowPoint n → ℂ) z • jointValue P m T z) =
      (f : RowPoint n → ℂ) z • (-1 : ℂ) ^ T.card • P.sign (jointValue P m T z)
    rw [_root_.map_smul, smul_comm]

/-! ### The exact subquotient -/

/-- The minors of the words are invariant under the root subgroups. -/
theorem det_wordMatrix_rootSubgroup (r : Root (n + 2) 1) (t : ℂ) (p : FreeTriple (n + 2))
    (l : Fin (n + 2) → List (Fin 2)) :
    (wordMatrix ((rootSubgroup r t : EquivGroup Unit (n + 2) 1) • p).pair
        ((rootSubgroup r t : EquivGroup Unit (n + 2) 1) • p).v l).det =
      (wordMatrix p.pair p.v l).det := by
  set h : EquivGroup Unit (n + 2) 1 := rootSubgroup r t
  have hp : pairFactor h = fun _ => 1 := funext fun a => by
    fin_cases a <;> simp [pairFactor, h, rootSubgroup]
  rw [FreeTriple.pair_smul, FreeTriple.v_smul, hp, show (h.2.2.1 : ℂ) = 1 from rfl, one_smul,
    show (fun a => (1 : ℂ) • conj (matrixPart h) p.pair a) = conj (matrixPart h) p.pair from
      funext fun a => one_smul _ _, wordMatrix_conj, det_mul,
    show (matrixPart h : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) =
      Matrix.transvection r.row r.col t by
        simp [h, matrixPart, rootSubgroup, Subsingleton.elim r.copy 0],
    det_transvection_of_ne _ _ r.row_lt_col.ne, one_mul]

/-- The minor of a word before a chart of rank `n + 1`, as an invariant function. -/
def memberFn (l : List (Fin 2)) (w : Fin (n + 1) → List (Fin 2)) :
    (rowSpace n).rootInvariants :=
  ⟨(rowPolynomial n (memberPolynomial l w)).1, ⟨(rowPolynomial n (memberPolynomial l w)).2,
    fun g z => by rw [show ((g, 1, 1) : EquivGroup Unit (n + 2) 1) = 1 from rfl, one_smul]⟩,
    fun r t z => by
      rw [rowPolynomial_memberPolynomial, rowPolynomial_memberPolynomial]
      exact det_wordMatrix_rootSubgroup r t z.1.1 _⟩

/-- The function of a chart of rank `n + 2` is a multiple of that of a chart of rank `n + 1`. -/
theorem exists_rowCover_eq_mul (w : ChartIndex (n + 2)) :
    ∃ (w' : ChartIndex (n + 1)) (a : (rowSpace n).rootInvariants),
      (rowCover n).fn w = a * (rowBaseCover n).fn w' := by
  obtain ⟨w', a, j, hw⟩ := exists_chart_eq_cons w
  refine ⟨w', memberFn (a :: ofLex w'.1 j) (ofLex w'.1), Subtype.ext ?_⟩
  rw [Subalgebra.coe_mul, mul_comm, rowCover_fn_eq hw, map_mul, Subalgebra.coe_mul,
    rowBaseCover_fn_eq]
  rfl

/-- The differential of the module on both covers squares to zero, as the potential vanishes. -/
theorem jointModule_differential_sq :
    (jointModule P).differential * (jointModule P).differential = 0 :=
  LinearMap.ext fun m => Subtype.ext <| ((rowPullback P).total_total _ m.2.1).trans <|
    funext fun T => funext fun z => zero_smul ℂ (m.1 T z)

/-- **The sets meeting the charts of rank `n + 2` form an exact subquotient.** -/
theorem exactOn_jointModule :
    ExactOn (fun i => (X i : MvPolynomial (JointIndex n) ℂ)) (jointModule P).toLocal
      (jointModule P).differential
      {J | J ⊆ Finset.univ.map (baseEmbedding n).toEmbedding ∪ fibreSet n ∧
        ¬J ⊆ Finset.univ.map (baseEmbedding n).toEmbedding} := by
  classical
  let R := (rowSpace n).rootInvariants
  let : Module R (jointModule P).carrier := Module.compHom _ (invariantScalars P)
  have : SMulCommClass ℂ R (jointModule P).carrier :=
    ⟨fun c f m => (LinearMap.map_smul_of_tower (invariantScalars P f) c m).symm⟩
  let d : Module.End R (jointModule P).carrier :=
    { toFun := (jointModule P).differential
      map_add' := map_add (jointModule P).differential
      map_smul' := fun f m => (LinearMap.congr_fun (commute_invariantScalars P f) m).symm }
  rw [map_baseEmbedding_union_fibreSet]
  refine exactOn_of_leading (g := (jointCover n).fn) (d := d) (S := (∅ : Set R))
    (fun i m => (LinearMap.congr_fun (invariantScalars_jointCover P i) m).symm)
    (LinearMap.ext fun m => LinearMap.congr_fun (jointModule_differential_sq P) m) (by simp)
    { lo := 0, hi := 1, π := fun i => if i = 0 then 1 else 0
      π_self := fun i => by split_ifs <;> simp
      π_of_ne := fun h => by split_ifs <;> simp_all
      π_eq_zero := fun h => if_neg (by omega)
      sum_π := by simp [Finset.sum_ite_eq']
      comm := fun i => by split_ifs <;> simp }
    (fun i j _ m => rfl) (jointModule_differential_sq P) (Finset.subset_univ _) fun a _ => ?_
  rcases a with i | i
  · exact Ideal.le_radical (Ideal.subset_span (Or.inr ⟨toLex (Sum.inl i),
      Finset.mem_map_of_mem (baseEmbedding n).toEmbedding (Finset.mem_univ i), rfl⟩))
  · obtain ⟨w', b, e⟩ := exists_rowCover_eq_mul i
    refine Ideal.le_radical ?_
    show (rowCover n).fn i ∈ _
    rw [e]
    exact Ideal.mul_mem_left _ b (Ideal.subset_span (Or.inr ⟨toLex (Sum.inl w'),
      Finset.mem_map_of_mem (baseEmbedding n).toEmbedding (Finset.mem_univ w'), rfl⟩))

/-! ### The classes -/

/-- The charts of rank `n + 2` in a set of joint indices. -/
def fibrePart (K : Finset (JointIndex n)) : Finset (ChartIndex (n + 2)) :=
  Finset.univ.filter fun b => fibreEmbedding n b ∈ K

/-- A set of charts of rank `n + 2` is the image of these charts. -/
theorem map_fibrePart {K : Finset (JointIndex n)} (hK : K ⊆ fibreSet n) :
    (fibrePart K).map (fibreEmbedding n).toEmbedding = K := by
  ext a
  simp only [fibrePart, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding]
  refine ⟨fun ⟨b, hb, e⟩ => e ▸ hb, fun ha => ?_⟩
  obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 (hK ha)
  exact ⟨b, ha, rfl⟩

/-- A set of charts of rank `n + 2` has as many elements as it has such charts. -/
theorem card_fibrePart {K : Finset (JointIndex n)} (hK : K ⊆ fibreSet n) :
    (fibrePart K).card = K.card := by
  conv_rhs => rw [← map_fibrePart hK, Finset.card_map]

/-- Leaving out a chart of rank `n + 2` leaves it out among these charts. -/
theorem fibrePart_erase (K : Finset (JointIndex n)) (b : ChartIndex (n + 2)) :
    fibrePart (K.erase (fibreEmbedding n b)) = (fibrePart K).erase b := by
  ext a
  simp [fibrePart, (fibreEmbedding n).injective.eq_iff]

/-- The cocycle of the constant one: each member at itself. -/
def constantClass (K : Finset (JointIndex n)) :
    Module.End (MvPolynomial (JointIndex n) ℂ) (jointModule P).carrier :=
  if K.card = 1 then indexProd K • 1 else 0

/-- The cocycle of the class of the fibres. -/
def fibreClass (K : Finset (JointIndex n)) :
    Module.End (MvPolynomial (JointIndex n) ℂ) (jointModule P).carrier :=
  if K.card = n + 2 then invariantScalars P (classFn (fibrePart K)) else 0

/-- The charts of rank `n + 1` come before every member of the set of those of rank `n + 2`. -/
theorem baseEmbedding_lt_of_mem (i : ChartIndex (n + 1)) :
    ∀ b ∈ fibreSet n, baseEmbedding n i < b := fun b hb => by
  obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 hb
  exact baseEmbedding_lt_fibreEmbedding i b

/-- The constant one gives a map to the sets that meet both parts, of degree `1` and without a shift
of the weights. -/
theorem isClassData_constant :
    IsClassData (baseEmbedding n) (pullModule P 1) (fibreSet n) (constantClass P) 1 (weightMap n)
      1 where
  lt := baseEmbedding_lt_of_mem
  union := map_baseEmbedding_union_fibreSet
  injective := weightMap_injective
  map_index _ := rfl
  map_degree := rfl
  map_mem _ _ hm := pullModule_mem_weightSpace P 1 hm
  comm := pullModule_differential P 1
  pos := Nat.one_pos
  eq_zero _ hK := if_neg hK
  cocycle K _ hK := by
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hK
    have ea : ({a, b} : Finset (JointIndex n)).erase a = {b} := by simp [hab]
    have eb : ({a, b} : Finset (JointIndex n)).erase b = {a} := by ext; simp; grind
    rw [Finset.sum_pair hab, ea, eb]
    simp only [constantClass, Finset.card_singleton, if_true, indexProd, Finset.prod_singleton,
      smul_smul, LocalizedCech.sign]
    rw [← add_smul]
    have h := sign_mul_sign_add (R := MvPolynomial (JointIndex n) ℂ) (i := a) (j := b)
      (J := {a, b}) (by simp) (by simp) hab
    rw [ea, eb] at h
    simp only [LocalizedCech.sign, Finset.filter_singleton, lt_irrefl, if_false, Finset.card_empty,
      pow_zero, mul_one] at h
    refine (congrArg (· • (1 : Module.End (MvPolynomial (JointIndex n) ℂ) (jointModule P).carrier))
      ?_).trans (zero_smul (MvPolynomial (JointIndex n) ℂ) _)
    linear_combination (X a * X b : MvPolynomial (JointIndex n) ℂ) * h
  comm_differential K := by
    rw [constantClass]
    split_ifs <;> simp
  shift K _ := by
    rintro ⟨s, u⟩ m
    rw [constantClass]
    split_ifs with h
    · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h
      simp only [indexProd, Finset.prod_singleton, LinearMap.smul_apply, Module.End.one_apply,
        WeightedModule.weightProd]
      rw [MonoidHom.mul_apply, MonoidHom.one_apply, _root_.one_mul]
      exact (jointModule P).action_smul (s, u) a m
    · simp

/-- The relation of the classes of the fibres. -/
theorem sum_fibreClass {K : Finset (JointIndex n)} (hKB : K ⊆ fibreSet n)
    (hK : K.card = n + 2 + 1) :
    ∑ b ∈ K, (sign b K * X b : MvPolynomial (JointIndex n) ℂ) • fibreClass P (K.erase b) = 0 := by
  have hK' : (fibrePart K).card = n + 2 + 1 := by rw [card_fibrePart hKB, hK]
  have h := congrArg (invariantScalars P) (sum_classFn hK')
  rw [map_sum, map_zero] at h
  conv_lhs => arg 1; rw [← map_fibrePart hKB]
  rw [Finset.sum_map, ← h]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hbK : fibreEmbedding n b ∈ K := (Finset.mem_filter.1 hb).2
  have hsign : (sign (fibreEmbedding n b) K : MvPolynomial (JointIndex n) ℂ) =
      algebraMap ℂ _ ((-1 : ℂ) ^ ((fibrePart K).filter (· < b)).card) := by
    rw [map_pow, map_neg, map_one, LocalizedCech.sign]
    conv_lhs => rw [← map_fibrePart hKB, Finset.filter_map, Finset.card_map]
    congr 2
    exact Finset.filter_congr fun a _ => (fibreEmbedding n).lt_iff_lt
  rw [RelEmbedding.coe_toEmbedding, hsign, fibreClass,
    if_pos (by rw [Finset.card_erase_of_mem hbK, hK]; rfl), fibrePart_erase, mul_smul,
    algebraMap_smul]
  refine LinearMap.ext fun m => jointValue_injective P ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, _root_.map_smul (jointValue P),
    jointValue_smul_X]
  funext T z
  show (-1 : ℂ) ^ _ • ((rowCover n).fn b).1 z • (classFn ((fibrePart K).erase b)).1 z •
      jointValue P m T z =
    ((-1 : ℂ) ^ _ • (((rowCover n).fn b).1 * (classFn ((fibrePart K).erase b)).1)) z •
      jointValue P m T z
  simp only [Pi.smul_apply, Pi.mul_apply, smul_smul, smul_eq_mul]

/-- The weights of a set of charts of rank `n + 2` multiply to the product over these charts. -/
theorem weightProd_fibrePart {K : Finset (JointIndex n)} (hKB : K ⊆ fibreSet n)
    (x : ScaledTorus (n + 2) 1 × ℤˣ) :
    WeightedModule.weightProd (jointCover n).signedWeight K x =
      ∏ w ∈ fibrePart K, (rowCover n).weight w x.1 := by
  conv_lhs => rw [← map_fibrePart hKB]
  rw [WeightedModule.weightProd, Finset.prod_map, MonoidHom.finsetProd_apply]
  rfl

/-- The class of the fibres shifts the weights by its character and those of the charts. -/
theorem shiftsWeights_fibreClass {K : Finset (JointIndex n)} (hKB : K ⊆ fibreSet n) :
    ShiftsWeights (fibreClass P K) (classWeight.comp (MonoidHom.fst _ ℤˣ) *
      WeightedModule.weightProd (jointCover n).signedWeight K) := by
  rw [fibreClass]
  split_ifs with h
  swap
  · intro s m
    simp
  intro x m
  refine (shiftsWeights_invariantScalars P (classFn (fibrePart K))
    (classWeight * ∏ w ∈ fibrePart K, (rowCover n).weight w) (fun s z => by
      rw [classFn_smul]
      simp [MonoidHom.finsetProd_apply]) x m).trans ?_
  congr 1
  rw [MonoidHom.comp_apply, MonoidHom.mul_apply, MonoidHom.mul_apply, weightProd_fibrePart hKB,
    MonoidHom.finsetProd_apply]
  rfl

/-- The class of the fibres gives a map to the sets that meet both parts, of degree `n + 2`, which
shifts the weights by the character of the class. -/
theorem isClassData_classFn :
    IsClassData (baseEmbedding n) (pullModule P (n + 2)) (fibreSet n) (fibreClass P) (n + 2)
      (weightMap n) (classWeight.comp (MonoidHom.fst _ ℤˣ)) where
  lt := baseEmbedding_lt_of_mem
  union := map_baseEmbedding_union_fibreSet
  injective := weightMap_injective
  map_index _ := rfl
  map_degree := rfl
  map_mem _ _ hm := pullModule_mem_weightSpace P _ hm
  comm := pullModule_differential P _
  pos := Nat.succ_pos _
  eq_zero _ hK := if_neg hK
  cocycle _ hKB hK := sum_fibreClass P hKB hK
  comm_differential K := by
    rw [fibreClass]
    split_ifs
    · exact commute_invariantScalars P _
    · simp
  shift _ hKB := shiftsWeights_fibreClass P hKB

end OblomkovRozansky.Markov
