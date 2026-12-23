/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FixedAugmentation
import Canon.Lemmas.OblomkovRozansky.MiddleDegree

/-!
# From the forms on an image to the fixed forms on the fibre product

Let `F ⊆ 𝒳_3` be a stable subset of the fibre of a convolution with a crossing, `σ` a semi-invariant
function on it and `Im ⊆ 𝒳_2` a subset containing the image under `π₁₃` of the points of `F` where
`σ` is not zero, and suppose that the semi-invariant functions on `F` are the multiples of `σ` by
functions on `Im`. Then the forms on `Im` map to the forms on `F` fixed
by the middle torus, twisted by a character of degree at least `-1`, by a map with acyclic cone:
in the grading by the degree in the middle copy the lowest component is the differential of the
middle copy, exact by the vanishing of the higher cohomology on the fibre.

## Main definitions

* `OblomkovRozansky.imageHom`: the map.

## Main results

* `OblomkovRozansky.isModuleHom_imageHom`.
* `OblomkovRozansky.isTotallyAcyclicFrom_imageHom`.
-/

noncomputable section

open Matrix MatrixFactorization TensorProduct
open MatrixFactorization.BorelSpace MatrixFactorization.Perturbation

namespace OblomkovRozansky

variable {n : ℕ}

/-- The torus of the middle copy inside the group. -/
theorem torusIncl_copyTorusHom_one (t : Fin n → ℂˣ) :
    torusIncl (GL (Fin n) ℂ) n 3 (copyTorusHom n (1 : Fin 3) t) = middleBorel (borelDiag t) := by
  refine Prod.ext rfl (Prod.ext (funext fun k => ?_) rfl)
  show borelDiag ((Pi.mulSingle (1 : Fin 3) t : Fin 3 → Fin n → ℂˣ) k) = _
  by_cases hk : k = 1
  · subst hk
    simp [middleBorel]
  · simp [middleBorel, hk]

/-- A representation on `ℂ` is the sum of its weight spaces. -/
theorem iSup_weightVectors_complex {S : Type*} [Monoid S] (ρ : S →* Module.End ℂ ℂ) :
    ⨆ χ, weightVectors ρ χ = ⊤ := by
  have h : ∀ s v, ρ s v = v * ρ s 1 := fun s v => by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  refine eq_top_iff.2 fun v _ => Submodule.mem_iSup_of_mem
    { toFun := fun s => ρ s 1, map_one' := by simp, map_mul' := fun s t => by
        rw [map_mul, Module.End.mul_apply, h s (ρ t 1), mul_comm] } fun s => ?_
  rw [h, mul_comm]
  rfl

variable {j : Fin (n - 1)}
  {F : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 3) (configurationSpace n 3).Point}
  {ρF : ScaledTorus n 3 × ℤˣ →* Module.End ℂ ℂ} {c : Fin n → ℤ}
  (hρF : ∀ t, ρF ((MonoidHom.inl (ScaledTorus n 3) ℤˣ).comp (copyTorusHom n (1 : Fin 3)) t) 1 =
    (borelCharacter c (borelDiag t) : ℂ))

/-- The torus and the parity on the class of `1`. -/
theorem locusAction_locusOne (ρ : ScaledTorus n 3 × ℤˣ →* Module.End ℂ ℂ)
    (s : ScaledTorus n 3 × ℤˣ) :
    (configurationSpace n 3).locusAction F ρ s (locusOne F) = ρ s 1 • locusOne F := by
  rw [locusOne, locusAction_toLocus, tensorAction_tmul, invariantAction_one,
    ← LinearMap.map_smul_of_tower, ← TensorProduct.tmul_smul, smul_eq_mul, mul_one]

include hρF in
/-- The middle torus on a form, at a point. -/
theorem locusEval_locusAction_middle (ω : (configurationSpace n 3).InvariantForms)
    (t : Fin n → ℂˣ) (T : Finset (Root n 3)) (z : F) :
    (configurationSpace n 3).locusEval F ℂ ((configurationSpace n 3).locusAction F ρF
        ((MonoidHom.inl (ScaledTorus n 3) ℤˣ).comp (copyTorusHom n (1 : Fin 3)) t)
        (ω • locusOne F)) T z =
      (borelCharacter c (borelDiag t) : ℂ) *
        ((monomialWeight (GL (Fin n) ℂ) T ((1 : GL (Fin n) ℂ), copyTorusHom n (1 : Fin 3) t) : ℂ) *
          ω.coeff T ((middleBorel (borelDiag t))⁻¹ • z.1)) := by
  rw [locusAction_smul, locusAction_locusOne, hρF, smul_comm, map_smul, Pi.smul_apply,
    Pi.smul_apply, locusEval_smul_locusOne, smul_eq_mul]
  congr 1
  show ((configurationSpace n 3).invariantAction
    (copyTorusHom n (1 : Fin 3) t, 1) ω).coeff T z.1 = _
  rw [invariantAction_one_right, coeff_invariantTorusAction, formsAction_apply, Pi.smul_apply,
    BorelSpace.mapRep_apply, torusIncl_copyTorusHom_one]
  rfl

include hρF in
/-- The forms fixed by the middle torus are the twisted ones. -/
theorem smul_locusOne_mem_iff (ω : (configurationSpace n 3).InvariantForms) :
    ω • locusOne F ∈ (proj13 n).locusInvariants F ρF ↔ IsMiddleTwisted c F ω.coeff := by
  refine ⟨fun h T t z hz => ?_, fun h t => ext_locusEval fun T z => ?_⟩
  · have h1 := congrFun (congrFun
      (congrArg ((configurationSpace n 3).locusEval F ℂ) (h t)) T) ⟨z, hz⟩
    simp only [MonoidHom.one_apply, one_smul, MonoidHom.comp_apply] at h1
    rw [locusEval_smul_locusOne] at h1
    rw [Units.val_inv_eq_inv_val, eq_inv_mul_iff_mul_eq₀ (Units.ne_zero _)]
    exact (locusEval_locusAction_middle hρF ω t T ⟨z, hz⟩).symm.trans h1
  · simp only [MonoidHom.one_apply, one_smul, MonoidHom.comp_apply]
    refine (locusEval_locusAction_middle hρF ω t T z).trans ?_
    rw [locusEval_smul_locusOne, h T t z.1 z.2, Units.val_inv_eq_inv_val,
      mul_inv_cancel_left₀ (Units.ne_zero _)]

variable (hF : F ≤ fibreAmbient j)
  {σ : (configurationSpace n 3).leftInvariants}
  (hsemi : ∀ b, ∀ z ∈ F, σ.1 (middleBorel b • z) = (borelCharacter c b : ℂ) * σ.1 z)

include hρF hsemi in
theorem ofFunction_smul_locusOne_mem :
    ScalarForms.ofFunction (Root n 3) (configurationSpace n 3).leftInvariants σ • locusOne F ∈
      (proj13 n).locusInvariants F ρF := by
  refine (smul_locusOne_mem_iff hρF _).2 fun T t z hz => ?_
  rw [ScalarForms.coeff_ofFunction]
  by_cases hT : T = ∅
  · subst hT
    rw [Forms.single_apply_self]
    have h := hsemi (borelDiag t) _ (F.smul_mem (middleBorel (borelDiag t))⁻¹ hz)
    rw [smul_inv_smul] at h
    rw [monomialWeight, Finset.prod_empty, MonoidHom.one_apply, Units.val_one, one_mul,
      Units.val_inv_eq_inv_val, h, inv_mul_cancel_left₀ (Units.ne_zero _)]
  · simp [Forms.single_apply_ne hT]

/-- The section `σ` as a fixed form on `F`. -/
def sectionForm : (proj13 n).locusInvariants F ρF :=
  ⟨_, ofFunction_smul_locusOne_mem hρF hsemi⟩

variable {Im : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}
  (hmaps : ∀ z ∈ F, σ.1 z ≠ 0 → (proj13 n).toMorphism.toFun z ∈ Im)

/-- The value of a multiple of the section by a form on `𝒳_2`. -/
theorem locusEval_smul_sectionForm (ω : (configurationSpace n 2).InvariantForms)
    (T : Finset (Root n 3)) (z : F) :
    (configurationSpace n 3).locusEval F ℂ
        ((ω • sectionForm hρF hsemi : (proj13 n).locusInvariants F ρF) :
          (configurationSpace n 3).LocusForms F ℂ) T z =
      ((proj13 n).toMorphism.invariantComap ω).coeff T z.1 * σ.1 z.1 := by
  rw [Projection.coe_smul_locusInvariants, sectionForm, ← mul_smul, locusEval_smul_locusOne,
    ← (ScalarForms.commute_ofFunction σ _).eq, ScalarForms.coeff_ofFunction_mul, mul_comm]

/-- The forms on the image, times the section. -/
def imageHom : (configurationSpace n 2).LocusForms Im ℂ →ₗ[ℂ] (proj13 n).locusInvariants F ρF :=
  ((((configurationSpace n 2).vanishingForms Im ℂ).restrictScalars ℂ).liftQ
    (((LinearMap.toSpanSingleton (configurationSpace n 2).InvariantForms
        ((proj13 n).locusInvariants F ρF) (sectionForm hρF hsemi)).restrictScalars ℂ) ∘ₗ
      (TensorProduct.rid ℂ (configurationSpace n 2).InvariantForms).toLinearMap)
    (fun x hx => by
      refine LinearMap.mem_ker.2 (vanishingForms_induction (p := fun x =>
        TensorProduct.rid ℂ (configurationSpace n 2).InvariantForms x •
          sectionForm (F := F) hρF hsemi = 0)
        (fun a b ha hb => by rw [map_add, add_smul, ha, hb, add_zero])
        (by rw [map_zero, zero_smul]) (fun ω v hω => ?_) hx)
      refine Subtype.ext (ext_locusEval fun T z => ?_)
      rw [locusEval_smul_sectionForm hρF hsemi]
      simp only [rid_tmul, map_smul, Submodule.coe_zero, map_zero, Pi.zero_apply, Pi.smul_apply,
        smul_eq_mul]
      by_cases hT : middleDegree T = 0
      · obtain ⟨U, rfl⟩ : ∃ U, Root.join 1 U ∅ = T := ⟨Root.outerPart 1 T, by
          conv_rhs => rw [← Root.join_parts (1 : Fin 3) T]
          rw [Finset.card_eq_zero.1 ((middleDegree_eq_card_innerPart T).symm.trans hT)]⟩
        rcases eq_or_ne (σ.1 z.1) 0 with hσ | hσ
        · rw [hσ, mul_zero]
        · rw [coeff_invariantComap_join, hω U _ (hmaps z.1 z.2 hσ), mul_zero, zero_mul]
      · rw [coeff_invariantComap_eq_zero ω hT, Pi.zero_apply, mul_zero, zero_mul])) ∘ₗ
  (Submodule.Quotient.restrictScalarsEquiv ℂ
    ((configurationSpace n 2).vanishingForms Im ℂ)).symm.toLinearMap

theorem imageHom_toLocus (ω : (configurationSpace n 2).InvariantForms) (v : ℂ) :
    imageHom hρF hsemi hmaps ((configurationSpace n 2).toLocus Im ℂ (ω ⊗ₜ v)) =
      (v • ω) • sectionForm hρF hsemi :=
  rfl

/-- Every form on the image is a multiple of the class of `1`. -/
theorem exists_smul_toLocus_one (y : (configurationSpace n 2).LocusForms Im ℂ) :
    ∃ ω : (configurationSpace n 2).InvariantForms, y = ω • (configurationSpace n 2).toLocus Im ℂ
      ((1 : (configurationSpace n 2).InvariantForms) ⊗ₜ 1) := by
  obtain ⟨x, rfl⟩ := ((configurationSpace n 2).vanishingForms Im ℂ).mkQ_surjective y
  refine ⟨TensorProduct.rid ℂ _ x, ?_⟩
  rw [← map_smul, smul_tmul', smul_eq_mul, mul_one]
  exact congrArg _ ((TensorProduct.rid ℂ _).symm_apply_apply x).symm

theorem imageHom_smul_one (ω : (configurationSpace n 2).InvariantForms) :
    imageHom hρF hsemi hmaps (ω • (configurationSpace n 2).toLocus Im ℂ
      ((1 : (configurationSpace n 2).InvariantForms) ⊗ₜ 1)) = ω • sectionForm hρF hsemi := by
  rw [← map_smul, smul_tmul', smul_eq_mul, mul_one, imageHom_toLocus, one_smul]

theorem imageHom_smul (ω : (configurationSpace n 2).InvariantForms)
    (y : (configurationSpace n 2).LocusForms Im ℂ) :
    imageHom hρF hsemi hmaps (ω • y) = ω • imageHom hρF hsemi hmaps y := by
  obtain ⟨α, rfl⟩ := exists_smul_toLocus_one y
  rw [← mul_smul, imageHom_smul_one, imageHom_smul_one, mul_smul]

variable {ρI : ScaledTorus n 2 × ℤˣ →* Module.End ℂ ℂ}
  (hact : ∀ s, (proj13 n).locusInvariantsAction F ρF s (sectionForm hρF hsemi) =
    ρI s 1 • sectionForm hρF hsemi)
  {P₀ : (configurationSpace n 2).InvariantForms}
  {DF : Module.End ℂ ((configurationSpace n 3).LocusForms F ℂ)}
  (hDF : IntertwinesUpTo ((configurationSpace n 3).locusAction F ρF)
    ((configurationSpace n 3).locusAction F ρF) (degreeCharacter n 3 1) DF)
  (hNF : IsSemilinearFactor ScalarForms.parity (configurationSpace n 3).invariantCe
    ((proj13 n).toMorphism.invariantComap P₀) DF)
  {DI : Module.End ℂ ((configurationSpace n 2).LocusForms Im ℂ)}
  (hDI : IntertwinesUpTo ((configurationSpace n 2).locusAction Im ρI)
    ((configurationSpace n 2).locusAction Im ρI) (degreeCharacter n 2 1) DI)
  (hNI : IsSemilinearFactor ScalarForms.parity (configurationSpace n 2).invariantCe P₀ DI)
  (hcomm : (proj13 n).fixedEnd hDF (sectionForm hρF hsemi) =
    imageHom hρF hsemi hmaps (DI ((configurationSpace n 2).toLocus Im ℂ
      ((1 : (configurationSpace n 2).InvariantForms) ⊗ₜ 1))))

theorem imageHom_one :
    imageHom hρF hsemi hmaps ((configurationSpace n 2).toLocus Im ℂ
      ((1 : (configurationSpace n 2).InvariantForms) ⊗ₜ 1)) = sectionForm hρF hsemi := by
  rw [imageHom_toLocus, one_smul, one_smul]

include hNF hNI hcomm in
/-- It commutes with the operators. -/
theorem fixedEnd_imageHom (y : (configurationSpace n 2).LocusForms Im ℂ) :
    (proj13 n).fixedEnd hDF (imageHom hρF hsemi hmaps y) = imageHom hρF hsemi hmaps (DI y) := by
  obtain ⟨α, rfl⟩ := exists_smul_toLocus_one y
  rw [imageHom_smul_one, hNI.map_smul, map_add, imageHom_smul, imageHom_smul, imageHom_one,
    ((proj13 n).isSemilinearFactor_fixedEnd hDF hNF).map_smul, hcomm]

include hact in
/-- It commutes with the actions. -/
theorem locusInvariantsAction_imageHom (s : ScaledTorus n 2 × ℤˣ)
    (y : (configurationSpace n 2).LocusForms Im ℂ) :
    (proj13 n).locusInvariantsAction F ρF s (imageHom hρF hsemi hmaps y) =
      imageHom hρF hsemi hmaps ((configurationSpace n 2).locusAction Im ρI s y) := by
  obtain ⟨α, rfl⟩ := exists_smul_toLocus_one y
  have h1 := ((proj13 n).isFixedPart_locusInvariants F ρF).map_action_smul
    (proj13 n).invariantComap_invariantAction (locusAction_smul (Z := F) ρF) s α
    (sectionForm hρF hsemi)
  rw [imageHom_smul_one, h1, hact, locusAction_smul, imageHom_smul, locusAction_toLocus,
    tensorAction_tmul, invariantAction_one, imageHom_toLocus, smul_one_smul]

include hact hNF hNI hcomm in
/-- It is a map of modules over the invariant forms downstairs. -/
theorem isModuleHom_imageHom :
    IsModuleHom (Ω := (configurationSpace n 2).InvariantForms)
      ((configurationSpace n 2).locusAction Im ρI) ((proj13 n).locusInvariantsAction F ρF) DI
      ((proj13 n).fixedEnd hDF) (imageHom hρF hsemi hmaps) where
  map_smul' := imageHom_smul hρF hsemi hmaps
  comm := fixedEnd_imageHom hρF hsemi hmaps hDF hNF hNI hcomm
  intertwines s y := by
    rw [MonoidHom.one_apply, Units.val_one, one_smul]
    exact locusInvariantsAction_imageHom hρF hsemi hmaps hact s y

/-- The component of degree `i` of the cone. -/
def imageGrading : FiniteGrading ((proj13 n).locusInvariants F ρF ×
    Twisted (ScalarForms.parity (I := Root n 2) (R := (configurationSpace n 2).leftInvariants))
      ((configurationSpace n 2).LocusForms Im ℂ)) where
  lo := -(Fintype.card (Root n 3) : ℤ)
  hi := 2
  π i :=
    { toFun := fun x => (⟨middleGrade F (-i) x.1.1, fun t => by
          rw [MonoidHom.comp_apply, MonoidHom.one_apply, one_smul,
            ← middleGrade_locusAction]
          exact congrArg _ (by simpa using x.1.2 t)⟩,
        if i = 1 then x.2 else 0)
      map_zero' := by refine Prod.ext (Subtype.ext ?_) ?_ <;> simp
      map_add' := fun x y => by
        refine Prod.ext (Subtype.ext ?_) ?_ <;> simp [ite_add_ite] }
  π_self i x := by
    refine Prod.ext (Subtype.ext (ext_locusEval fun T z => ?_)) ?_
    · show (configurationSpace n 3).locusEval F ℂ (middleGrade F (-i) (middleGrade F (-i) x.1.1))
        T z = (configurationSpace n 3).locusEval F ℂ (middleGrade F (-i) x.1.1) T z
      simp only [locusEval_middleGrade]
      split_ifs <;> rfl
    · show (if i = 1 then (if i = 1 then x.2 else 0) else 0) = if i = 1 then x.2 else 0
      split_ifs <;> rfl
  π_of_ne {i k} hik x := by
    refine Prod.ext (Subtype.ext (ext_locusEval fun T z => ?_)) ?_
    · show (configurationSpace n 3).locusEval F ℂ (middleGrade F (-i) (middleGrade F (-k) x.1.1))
        T z = (configurationSpace n 3).locusEval F ℂ 0 T z
      simp only [locusEval_middleGrade, map_zero, Pi.zero_apply]
      split_ifs with h h' <;> first | rfl | omega
    · show (if i = 1 then (if k = 1 then x.2 else 0) else 0) = 0
      split_ifs with h h' <;> first | rfl | omega
  π_eq_zero {i} hi x := by
    refine Prod.ext (Subtype.ext (ext_locusEval fun T z => ?_)) ?_
    · show (configurationSpace n 3).locusEval F ℂ (middleGrade F (-i) x.1.1) T z =
        (configurationSpace n 3).locusEval F ℂ 0 T z
      rw [locusEval_middleGrade, if_neg (by have := middleDegree_le T; omega), map_zero]
      rfl
    · exact if_neg (by omega)
  sum_π x := by
    refine Prod.ext (Subtype.ext (ext_locusEval fun T z => ?_)) ?_
    · rw [Prod.fst_sum, Submodule.coe_sum, map_sum, Finset.sum_apply, Finset.sum_apply]
      show ∑ i ∈ _, (configurationSpace n 3).locusEval F ℂ (middleGrade F (-i) x.1.1) T z = _
      simp only [locusEval_middleGrade]
      rw [Finset.sum_eq_single (-(middleDegree T : ℤ)) (fun i _ hi => if_neg (by omega))
        (fun h => absurd (Finset.mem_Ico.2 ⟨by have := middleDegree_le T; omega, by omega⟩) h),
        if_pos (neg_neg _).symm]
    · rw [Prod.snd_sum]
      show ∑ i ∈ _, (if i = 1 then x.2 else 0) = x.2
      rw [Finset.sum_ite_eq', if_pos (Finset.mem_Ico.2 ⟨by omega, by omega⟩)]

theorem imageGrading_apply_fst (i : ℤ) (x : (proj13 n).locusInvariants F ρF ×
    Twisted (ScalarForms.parity (I := Root n 2) (R := (configurationSpace n 2).leftInvariants))
      ((configurationSpace n 2).LocusForms Im ℂ)) :
    (((imageGrading (F := F) (ρF := ρF) (Im := Im)).π i x).1 :
      (configurationSpace n 3).LocusForms F ℂ) = middleGrade F (-i) x.1.1 :=
  rfl

theorem imageGrading_apply_snd (i : ℤ) (x : (proj13 n).locusInvariants F ρF ×
    Twisted (ScalarForms.parity (I := Root n 2) (R := (configurationSpace n 2).leftInvariants))
      ((configurationSpace n 2).LocusForms Im ℂ)) :
    ((imageGrading (F := F) (ρF := ρF) (Im := Im)).π i x).2 = if i = 1 then x.2 else 0 :=
  rfl

/-- The components of the grading are linear over the forms downstairs. -/
theorem imageGrading_smul (i : ℤ) (ω : (configurationSpace n 2).InvariantForms)
    (x : (proj13 n).locusInvariants F ρF ×
      Twisted (ScalarForms.parity (I := Root n 2) (R := (configurationSpace n 2).leftInvariants))
        ((configurationSpace n 2).LocusForms Im ℂ)) :
    (imageGrading (F := F) (ρF := ρF) (Im := Im)).π i (ω • x) =
      ω • (imageGrading (F := F) (ρF := ρF) (Im := Im)).π i x := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · show middleGrade F (-i) ((proj13 n).toMorphism.invariantComap ω • x.1.1) =
      (proj13 n).toMorphism.invariantComap ω • middleGrade F (-i) x.1.1
    exact middleGrade_smul (fun T hT => coeff_invariantComap_eq_zero ω hT) _ _
  · show (if i = 1 then ω • x.2 else 0) = ω • if i = 1 then x.2 else 0
    split_ifs <;> simp

/-- An element of degree `k` is the class of a form of degree `k`. -/
theorem exists_smul_locusOne_of_middleGrade {k : ℕ}
    {y : (configurationSpace n 3).LocusForms F ℂ} (hy : middleGrade F (k : ℤ) y = y) :
    ∃ ω : (configurationSpace n 3).InvariantForms, y = ω • locusOne F ∧
      ∀ T, middleDegree T ≠ k → ω.coeff T = 0 := by
  obtain ⟨ω, rfl⟩ := exists_smul_locusOne F y
  refine ⟨middleProj k ω, by rw [← middleGrade_smul_locusOne, hy], fun T hT => ?_⟩
  rw [coeff_middleProj, if_neg (by omega)]

variable (hD1 : ∀ T (z : F), middleDegree T ≠ 0 →
  (configurationSpace n 3).locusEval F ℂ (DF (locusOne F)) T z = 0)

include hNF hD1 in
/-- The operator on a form of degree `k`, at a monomial of another degree: only the
differential acts. -/
theorem locusEval_apply_smul_locusOne {k : ℕ} {ω : (configurationSpace n 3).InvariantForms}
    (hω : ∀ T, middleDegree T ≠ k → ω.coeff T = 0) {T : Finset (Root n 3)}
    (hT : middleDegree T ≠ k) (z : F) :
    (configurationSpace n 3).locusEval F ℂ (DF (ω • locusOne F)) T z =
      (configurationSpace n 3).ce (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 3) ℂ)
        ω.coeff T z.1 := by
  rw [hNF.map_smul, map_add, Pi.add_apply, Pi.add_apply, locusEval_smul_locusOne,
    coeff_invariantCe, add_eq_left, locusEval_smul]
  simp only [Forms.mul]
  refine Finset.sum_eq_zero fun U hU => ?_
  by_cases hd : middleDegree (T \ U) = 0
  · have hUk : middleDegree U ≠ k := fun h => hT (by
      have := congrArg Finset.card (Finset.filter_union (fun a : Root n 3 => a.copy = 1) U (T \ U))
      rw [Finset.union_sdiff_of_subset (Finset.mem_powerset.1 hU), Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter Finset.disjoint_sdiff)] at this
      simp only [middleDegree] at h hd ⊢
      omega)
    simp [ScalarForms.coeff_parity, Forms.totalSign, hω U hUk]
  · rw [hD1 _ z hd]
    simp

include hF hρF hNF hD1 in
/-- **Fixed cycles of positive degree for the leading component are boundaries.** -/
theorem exists_leading_boundary [Fact ((configurationSpace n 3).IsClosedLocus F)]
    (hc : -1 ≤ twistDegree j c) {k : ℕ}
    {y : (configurationSpace n 3).LocusForms F ℂ} (hfix : y ∈ (proj13 n).locusInvariants F ρF)
    (hy : middleGrade F ((k + 1 : ℕ) : ℤ) y = y)
    (hcyc : middleGrade F ((k + 2 : ℕ) : ℤ) (DF y) = 0) :
    ∃ x : (configurationSpace n 3).LocusForms F ℂ, x ∈ (proj13 n).locusInvariants F ρF ∧
      middleGrade F ((k : ℕ) : ℤ) x = x ∧ middleGrade F ((k + 1 : ℕ) : ℤ) (DF x) = y := by
  obtain ⟨ω, rfl, hω⟩ := exists_smul_locusOne_of_middleGrade hy
  have hce : ∀ T, ∀ z ∈ F, (configurationSpace n 3).ceOn
      (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 3) ℂ) {1} ω.coeff T z = 0 := by
    intro T z hz
    by_cases hT : middleDegree T = k + 2
    · have h := congrArg (fun x => (configurationSpace n 3).locusEval F ℂ x T ⟨z, hz⟩) hcyc
      simp only [locusEval_middleGrade, hT, if_pos, map_zero, Pi.zero_apply] at h
      rwa [locusEval_apply_smul_locusOne hNF hD1 hω (by omega) ⟨z, hz⟩,
        ce_apply_succ hω hT] at h
    · exact ceOn_middle_apply_eq_zero hω hT z
  obtain ⟨Y, hY, hYc, hYω⟩ := exists_ceOn_middle_eq hF c hc
    (fun T => regularMaps_complex.1 (ω.coeff_mem T))
    (fun T hT z _ => by
      rw [hω T (by rw [middleDegree_eq_card_innerPart, hT, Finset.card_empty]; omega)]
      rfl)
    ((smul_locusOne_mem_iff hρF ω).1 hfix) hce
  let Y' : (configurationSpace n 3).InvariantForms :=
    middleProj k (ScalarForms.mk Y fun T => regularMaps_complex.2 (hY T))
  have hY' : ∀ T, middleDegree T ≠ k → Y'.coeff T = 0 := fun T hT => by
    rw [coeff_middleProj, if_neg (by omega)]
  refine ⟨Y' • locusOne F, (smul_locusOne_mem_iff hρF _).2 fun T t z hz => ?_, ?_, ?_⟩
  · rw [coeff_middleProj]
    split_ifs
    · exact hYc T t z hz
    · simp
  · refine ext_locusEval fun T z => ?_
    rw [locusEval_middleGrade, locusEval_smul_locusOne]
    split_ifs with h
    · rfl
    · rw [hY' T (by omega), Pi.zero_apply]
  · refine ext_locusEval fun T z => ?_
    rw [locusEval_middleGrade, locusEval_smul_locusOne]
    split_ifs with h
    · have hT : middleDegree T = k + 1 := by omega
      rw [locusEval_apply_smul_locusOne hNF hD1 hY' (by omega), ce_apply_succ hY' hT]
      refine Eq.trans ?_ (hYω T z.1 z.2)
      refine ceOn_middle_congr (mem_cochains_of_mem_invariantCochains Y'.coeff_mem)
        (fun U => regularMaps_complex.2 (BorelSpace.mem_leftInvariants.1 (hY U)).1)
        (fun U hU => ?_) hT z.1
      rw [coeff_middleProj, if_pos (by omega)]
      rfl
    · rw [hω T (by omega), Pi.zero_apply]

include hF hρF hNF hD1 in
/-- **A fixed cycle of degree zero is a multiple of the section.** -/
theorem exists_eq_imageHom_of_cycle [Fact ((configurationSpace n 3).IsClosedLocus F)]
    (hsurj : ∀ G ∈ (configurationSpace n 3).leftInvariants,
      (∀ b, ∀ z ∈ F, G (middleBorel b • z) = (borelCharacter c b : ℂ) * G z) →
      ∃ a ∈ (configurationSpace n 2).leftInvariants,
        ∀ z ∈ F, G z = a ((proj13 n).toMorphism.toFun z) * σ.1 z)
    {y : (proj13 n).locusInvariants F ρF} (hy : middleGrade F ((0 : ℕ) : ℤ) y.1 = y.1)
    (hcyc : middleGrade F ((1 : ℕ) : ℤ) (DF y.1) = 0) :
    ∃ m, imageHom hρF hsemi hmaps m = y := by
  classical
  obtain ⟨ω, hyω, hω⟩ := exists_smul_locusOne_of_middleGrade hy
  have htw : IsMiddleTwisted c F ω.coeff := (smul_locusOne_mem_iff hρF ω).1 (hyω ▸ y.2)
  have hωmem : ∀ T, ω.coeff T ∈ (configurationSpace n 3).leftInvariants :=
    fun T => regularMaps_complex.1 (ω.coeff_mem T)
  have hG : ∀ U : Finset (Root n 2), ∀ b, ∀ z ∈ F,
      ω.coeff (Root.join 1 U ∅) (middleBorel b • z) =
        (borelCharacter c b : ℂ) * ω.coeff (Root.join 1 U ∅) z := by
    intro U b z hz
    let x : Finset (Root n 1) → (chartSpace hF ∅).Point → ℂ :=
      fun A w => middleSlice U ω.coeff A w.1
    have hsingle : x = Forms.single ∅ (x ∅) := funext fun A => by
      by_cases hA : A = ∅
      · subst hA
        rw [Forms.single_apply_self]
      · rw [Forms.single_apply_ne hA]
        funext w
        simp [x, middleSlice_apply, hω (Root.join 1 U A) (by
          rw [middleDegree_join]; exact fun h => hA (Finset.card_eq_zero.1 h))]
    have hce : (chartSpace hF ∅).ce (1 : Representation ℂ (EquivGroup Unit n 1) ℂ) x = 0 := by
      funext A w
      have h := middleSlice_ceOn hF U hωmem A w
      have h0 : (configurationSpace n 3).ceOn
          (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 3) ℂ) {1} ω.coeff
          (Root.join 1 U A) w.1 = 0 := by
        by_cases hA : A.card = 1
        · have h1 := congrArg (fun x => (configurationSpace n 3).locusEval F ℂ x (Root.join 1 U A)
            ⟨w.1, w.2.1⟩) hcyc
          simp only [locusEval_middleGrade, middleDegree_join, hA, if_pos, map_zero,
            Pi.zero_apply] at h1
          have hd : middleDegree (Root.join (1 : Fin 3) U A) = 0 + 1 := by
            rw [middleDegree_join, hA]
          rwa [hyω, locusEval_apply_smul_locusOne hNF hD1 hω (by omega) ⟨w.1, w.2.1⟩,
            ce_apply_succ hω hd] at h1
        · exact ceOn_middle_apply_eq_zero hω (by rw [middleDegree_join]; exact fun e => hA e) w.1
      rw [middleSlice_apply, h0, mul_zero] at h
      exact (mul_eq_zero.1 h.symm).resolve_left (pow_ne_zero _ (by norm_num))
    rw [hsingle] at hce
    have hx0 : ∀ w, x ∅ w = ω.coeff (Root.join 1 U ∅) w.1 := fun w => by
      simp [x, middleSlice_apply, Root.joinSign]
    obtain ⟨g, w, hw⟩ := exists_chartPoint hF hz
    have h := apply_borel_smul_of_lie_eq_zero (S := chartSpace hF ∅) (borelCharacter c)
      (borelCharacter_borelTransvection c)
      (f := x ∅) (Subalgebra.smul_mem _ (chartRestrict hF ∅ ⟨_, hωmem (Root.join 1 U ∅)⟩).2 _)
      (lie_eq_zero_of_ce_single_empty hce)
      (fun t w => (htw.isTwisted_middleSlice hF U).apply_empty t w) b w
    have he : (singleBorel b • w).1 =
        ((g, 1, 1) : EquivGroup (GL (Fin n) ℂ) n 3) • middleBorel b • z := by
      rw [coe_singleBorel_smul, hw, ← SemigroupAction.mul_smul, ← SemigroupAction.mul_smul]
      congr 1
      simp [middleBorel]
    rw [← (hωmem _).2 g z, ← (hωmem _).2 g (middleBorel b • z), ← hw, ← he, ← hx0, ← hx0]
    exact h
  choose a ha haG using fun U => hsurj _ (hωmem (Root.join 1 U ∅)) (hG U)
  let α : (configurationSpace n 2).InvariantForms :=
    ScalarForms.mk a fun U => regularMaps_complex.2 (ha U)
  refine ⟨α • (configurationSpace n 2).toLocus Im ℂ
    ((1 : (configurationSpace n 2).InvariantForms) ⊗ₜ 1), Subtype.ext (ext_locusEval fun T z => ?_)⟩
  rw [imageHom_smul_one, locusEval_smul_sectionForm hρF hsemi, hyω, locusEval_smul_locusOne]
  by_cases hT : middleDegree T = 0
  · obtain ⟨U, rfl⟩ : ∃ U, Root.join 1 U ∅ = T := ⟨Root.outerPart 1 T, by
      conv_rhs => rw [← Root.join_parts (1 : Fin 3) T]
      rw [Finset.card_eq_zero.1 ((middleDegree_eq_card_innerPart T).symm.trans hT)]⟩
    rw [coeff_invariantComap_join, haG U z.1 z.2]
    rfl
  · rw [coeff_invariantComap_eq_zero α hT, hω T hT, Pi.zero_apply, zero_mul]

include hρF in
/-- The map is injective when only zero kills the section. -/
theorem imageHom_injective
    (hinj : ∀ a ∈ (configurationSpace n 2).leftInvariants,
      (∀ z ∈ F, a ((proj13 n).toMorphism.toFun z) * σ.1 z = 0) → ∀ w ∈ Im, a w = 0) :
    Function.Injective (imageHom hρF hsemi hmaps) := by
  refine (injective_iff_map_eq_zero _).2 fun m hm => ?_
  obtain ⟨α, rfl⟩ := exists_smul_toLocus_one m
  rw [imageHom_smul_one] at hm
  refine smul_eq_zero_of_vanishes (fun U w hw => hinj _ (regularMaps_complex.1 (α.coeff_mem U))
    (fun z hz => ?_) w hw) _
  have h := congrArg (fun x : (proj13 n).locusInvariants F ρF =>
    (configurationSpace n 3).locusEval F ℂ x.1 (Root.join 1 U ∅) ⟨z, hz⟩) hm
  simp only [locusEval_smul_sectionForm hρF hsemi, coeff_invariantComap_join, Submodule.coe_zero,
    map_zero, Pi.zero_apply] at h
  exact h

/-- The grading commutes with the actions of the cone. -/
theorem moduleConeAction_imageGrading (ρI : ScaledTorus n 2 × ℤˣ →* Module.End ℂ ℂ) (i : ℤ)
    (s : ScaledTorus n 2 × ℤˣ) (x : (proj13 n).locusInvariants F ρF ×
      Twisted (ScalarForms.parity (I := Root n 2) (R := (configurationSpace n 2).leftInvariants))
        ((configurationSpace n 2).LocusForms Im ℂ)) :
    moduleConeAction ScalarForms.parity (degreeCharacter n 2 1)
        ((proj13 n).locusInvariantsAction F ρF) ((configurationSpace n 2).locusAction Im ρI) s
        ((imageGrading (F := F) (ρF := ρF) (Im := Im)).π i x) =
      (imageGrading (F := F) (ρF := ρF) (Im := Im)).π i
        (moduleConeAction ScalarForms.parity (degreeCharacter n 2 1)
          ((proj13 n).locusInvariantsAction F ρF) ((configurationSpace n 2).locusAction Im ρI) s
          x) := by
  obtain ⟨y, w⟩ := x
  refine Prod.ext (Subtype.ext ?_) ?_
  · exact (middleGrade_locusAction (-i) ρF _ y.1).symm
  · rw [imageGrading_apply_snd]
    show (((degreeCharacter n 2 1 s)⁻¹ : ℂˣ) : ℂ) • (toTwisted _ _)
        ((configurationSpace n 2).locusAction Im ρI s ((toTwisted _ _).symm
          (if i = 1 then w else 0))) = _
    split_ifs
    · rfl
    · simp only [map_zero, smul_zero]

/-- The first component of the degree `i` part of the operator of the cone. -/
theorem imageGrading_operator (i : ℤ) (y : (proj13 n).locusInvariants F ρF)
    (w : (configurationSpace n 2).LocusForms Im ℂ) :
    (((imageGrading (F := F) (ρF := ρF) (Im := Im)).π i
      (moduleConeOperator ScalarForms.parity ((proj13 n).fixedEnd hDF) DI
        (imageHom hρF hsemi hmaps) (y, toTwisted _ _ w))).1 :
      (configurationSpace n 3).LocusForms F ℂ) =
      middleGrade F (-i) (DF y.1 + (imageHom hρF hsemi hmaps w).1) := by
  rw [imageGrading_apply_fst, moduleConeOperator_apply, LinearEquiv.symm_apply_apply]
  exact congrArg _ (congrArg₂ (· + ·) (Projection.coe_fixedEnd _ hDF y) rfl)

/-- An element whose two components have the degree is in the degree. -/
theorem imageGrading_of_homogeneous {i : ℤ} {y : (proj13 n).locusInvariants F ρF}
    (hy : middleGrade F (-i) y.1 = y.1) {w : (configurationSpace n 2).LocusForms Im ℂ}
    (hw : i ≠ 1 → w = 0) :
    (imageGrading (F := F) (ρF := ρF) (Im := Im)).π i (y, toTwisted _ _ w) =
      (y, toTwisted _ _ w) := by
  refine Prod.ext (Subtype.ext hy) ?_
  rw [imageGrading_apply_snd]
  split_ifs with hi
  · rfl
  · rw [hw hi, map_zero]

include hρF hD1 hNF in
/-- The operator of the cone lowers the degree by at most one. -/
theorem imageGrading_low (i k : ℤ) (hk : k < i - 1)
    (x : (proj13 n).locusInvariants F ρF ×
      Twisted (ScalarForms.parity (I := Root n 2) (R := (configurationSpace n 2).leftInvariants))
        ((configurationSpace n 2).LocusForms Im ℂ)) :
    (imageGrading (F := F) (ρF := ρF) (Im := Im)).π k
      (moduleConeOperator ScalarForms.parity ((proj13 n).fixedEnd hDF) DI
        (imageHom hρF hsemi hmaps)
        ((imageGrading (F := F) (ρF := ρF) (Im := Im)).π i x)) = 0 := by
  obtain ⟨y, w⟩ := x
  obtain ⟨w, rfl⟩ := (toTwisted _ _).surjective w
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [imageGrading_apply_fst]
    show middleGrade F (-k) (((proj13 n).fixedEnd hDF
        ((imageGrading (F := F) (ρF := ρF) (Im := Im)).π i (y, toTwisted _ _ w)).1 +
      imageHom hρF hsemi hmaps ((toTwisted _ _).symm
        (if i = 1 then toTwisted _ _ w else 0))).1) = 0
    rw [Submodule.coe_add, map_add, Projection.coe_fixedEnd, imageGrading_apply_fst]
    have h1 : middleGrade F (-k) (DF (middleGrade F (-i) y.1)) = 0 := by
      rcases le_or_gt i 0 with hi | hi
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = -i := ⟨(-i).toNat, by omega⟩
        obtain ⟨ω, hω, hdeg⟩ := exists_smul_locusOne_of_middleGrade (k := m)
          (y := middleGrade F (-i) y.1) (by
            rw [hm]
            refine ext_locusEval fun T z => ?_
            simp only [locusEval_middleGrade]
            split_ifs <;> rfl)
        refine ext_locusEval fun T z => ?_
        rw [locusEval_middleGrade, map_zero]
        split_ifs with hT
        · rw [hω, locusEval_apply_smul_locusOne hNF hD1 hdeg (by omega),
            ce_apply_eq_zero hdeg (by omega) (by omega)]
          rfl
        · rfl
      · rw [show middleGrade F (-i) y.1 = 0 from ext_locusEval fun T z => by
          rw [locusEval_middleGrade, if_neg (by omega), map_zero]; rfl, map_zero, map_zero]
    rw [h1, zero_add]
    split_ifs with hi
    · refine ext_locusEval fun T z => ?_
      rw [locusEval_middleGrade, map_zero, LinearEquiv.symm_apply_apply]
      split_ifs with hT
      · obtain ⟨α, rfl⟩ := exists_smul_toLocus_one w
        rw [imageHom_smul_one, locusEval_smul_sectionForm hρF hsemi,
          coeff_invariantComap_eq_zero α (by omega), Pi.zero_apply, zero_mul]
        rfl
      · rfl
    · simp
  · rw [imageGrading_apply_snd]
    show (if k = 1 then -(toTwisted _ _ (DI ((toTwisted _ _).symm
      (if i = 1 then toTwisted _ _ w else 0)))) else 0) = 0
    split_ifs <;> first | omega | rfl | simp

/-- The image of the map has degree zero. -/
theorem middleGrade_imageHom (k : ℤ) (m : (configurationSpace n 2).LocusForms Im ℂ) :
    middleGrade F k (imageHom hρF hsemi hmaps m).1 =
      if k = 0 then (imageHom hρF hsemi hmaps m).1 else 0 := by
  obtain ⟨α, rfl⟩ := exists_smul_toLocus_one m
  refine ext_locusEval fun T z => ?_
  rw [imageHom_smul_one, locusEval_middleGrade, apply_ite ((configurationSpace n 3).locusEval F ℂ),
    map_zero]
  split_ifs with h1 h2 h3
  · rfl
  · rw [locusEval_smul_sectionForm hρF hsemi, coeff_invariantComap_eq_zero α (by omega),
      Pi.zero_apply, zero_mul]
    rfl
  · rw [locusEval_smul_sectionForm hρF hsemi, coeff_invariantComap_eq_zero α (by omega),
      Pi.zero_apply, zero_mul]
  · rfl

include hρF hF hD1 hNF in
/-- The lowest component is exact in degree zero. -/
theorem exists_imageGrading_eq_zero [Fact ((configurationSpace n 3).IsClosedLocus F)]
    (hsurj : ∀ G ∈ (configurationSpace n 3).leftInvariants,
      (∀ b, ∀ z ∈ F, G (middleBorel b • z) = (borelCharacter c b : ℂ) * G z) →
      ∃ a ∈ (configurationSpace n 2).leftInvariants,
        ∀ z ∈ F, G z = a ((proj13 n).toMorphism.toFun z) * σ.1 z)
    {y : (proj13 n).locusInvariants F ρF} (hy : middleGrade F ((0 : ℕ) : ℤ) y.1 = y.1)
    (hcyc : middleGrade F ((0 + 1 : ℕ) : ℤ) (DF y.1) = 0) :
    ∃ p, (imageGrading (F := F) (ρF := ρF) (Im := Im)).π 0
      (moduleConeOperator ScalarForms.parity ((proj13 n).fixedEnd hDF) DI
        (imageHom hρF hsemi hmaps)
        ((imageGrading (F := F) (ρF := ρF) (Im := Im)).π (0 + 1) p)) = (y, 0) := by
  obtain ⟨m, hm⟩ := exists_eq_imageHom_of_cycle hρF hF hsemi hmaps hNF hD1 hsurj hy hcyc
  refine ⟨(0, toTwisted _ _ m), ?_⟩
  rw [imageGrading_of_homogeneous (by simp only [Submodule.coe_zero, map_zero])
    (fun h => absurd (zero_add 1) h)]
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [imageGrading_operator hρF hsemi hmaps hDF, Submodule.coe_zero, map_zero, zero_add, hm]
    exact hy
  · rw [imageGrading_apply_snd, if_neg (by norm_num)]

include hρF hF hD1 hNF in
/-- The lowest component is exact in negative degrees. -/
theorem exists_imageGrading_eq_neg [Fact ((configurationSpace n 3).IsClosedLocus F)]
    (hc : -1 ≤ twistDegree j c) {i : ℤ} {k : ℕ}
    (hk : ((k + 1 : ℕ) : ℤ) = -i)
    {y : (proj13 n).locusInvariants F ρF} (hy : middleGrade F ((k + 1 : ℕ) : ℤ) y.1 = y.1)
    (hcyc : middleGrade F ((k + 1 + 1 : ℕ) : ℤ) (DF y.1) = 0) :
    ∃ p, (imageGrading (F := F) (ρF := ρF) (Im := Im)).π i
      (moduleConeOperator ScalarForms.parity ((proj13 n).fixedEnd hDF) DI
        (imageHom hρF hsemi hmaps)
        ((imageGrading (F := F) (ρF := ρF) (Im := Im)).π (i + 1) p)) = (y, 0) := by
  obtain ⟨v, hv, hvk, hvy⟩ := exists_leading_boundary hρF hF hNF hD1 hc (k := k) y.2 hy hcyc
  have hi : -(i + 1) = ((k : ℕ) : ℤ) := by omega
  refine ⟨(⟨v, hv⟩, toTwisted _ _ 0), ?_⟩
  rw [imageGrading_of_homogeneous (hi ▸ hvk) (fun _ => rfl)]
  refine Prod.ext (Subtype.ext ?_) ?_
  · rw [imageGrading_operator hρF hsemi hmaps hDF, map_zero, Submodule.coe_zero, add_zero, ← hk]
    exact hvy
  · rw [imageGrading_apply_snd, if_neg (by omega)]

include hρF in
/-- The lowest component is exact in degree one. -/
theorem exists_imageGrading_eq_one
    (hinj : ∀ a ∈ (configurationSpace n 2).leftInvariants,
      (∀ z ∈ F, a ((proj13 n).toMorphism.toFun z) * σ.1 z = 0) → ∀ w ∈ Im, a w = 0)
    {y : (proj13 n).locusInvariants F ρF} {w : (configurationSpace n 2).LocusForms Im ℂ}
    (hy : y.1 = 0) (hop : middleGrade F (-(1 - 1)) (DF y.1 + (imageHom hρF hsemi hmaps w).1) = 0) :
    ∃ p, (imageGrading (F := F) (ρF := ρF) (Im := Im)).π 1
      (moduleConeOperator ScalarForms.parity ((proj13 n).fixedEnd hDF) DI
        (imageHom hρF hsemi hmaps)
        ((imageGrading (F := F) (ρF := ρF) (Im := Im)).π (1 + 1) p)) =
      (y, toTwisted _ _ w) := by
  have hy0 : y = 0 := Subtype.ext hy
  rw [hy0, Submodule.coe_zero, map_zero, zero_add, middleGrade_imageHom, if_pos (by norm_num)]
    at hop
  have hw0 : w = 0 := imageHom_injective hρF hsemi hmaps hinj
    ((Subtype.ext hop : imageHom hρF hsemi hmaps w = 0).trans (map_zero _).symm)
  exact ⟨0, by simp only [hy0, hw0, map_zero, Prod.mk_zero_zero]⟩

include hρF hF hD1 hNF in
/-- The lowest component is exact in degrees at most zero. -/
theorem exists_imageGrading_eq_of_nonpos [Fact ((configurationSpace n 3).IsClosedLocus F)]
    (hc : -1 ≤ twistDegree j c)
    (hsurj : ∀ G ∈ (configurationSpace n 3).leftInvariants,
      (∀ b, ∀ z ∈ F, G (middleBorel b • z) = (borelCharacter c b : ℂ) * G z) →
      ∃ a ∈ (configurationSpace n 2).leftInvariants,
        ∀ z ∈ F, G z = a ((proj13 n).toMorphism.toFun z) * σ.1 z)
    {i : ℤ} (hi : i ≤ 0) {y : (proj13 n).locusInvariants F ρF}
    (hy : middleGrade F (-i) y.1 = y.1) (hop : middleGrade F (-(i - 1)) (DF y.1) = 0) :
    ∃ p, (imageGrading (F := F) (ρF := ρF) (Im := Im)).π i
      (moduleConeOperator ScalarForms.parity ((proj13 n).fixedEnd hDF) DI
        (imageHom hρF hsemi hmaps)
        ((imageGrading (F := F) (ρF := ρF) (Im := Im)).π (i + 1) p)) = (y, 0) := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = -i := ⟨(-i).toNat, by omega⟩
  rw [show -(i - 1) = ((k + 1 : ℕ) : ℤ) by omega] at hop
  rw [← hk] at hy
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · subst h0
    obtain rfl : i = 0 := neg_eq_zero.1 (hk.symm.trans Nat.cast_zero)
    exact exists_imageGrading_eq_zero hρF hF hsemi hmaps (DI := DI) hDF hNF hD1 hsurj hy hop
  · obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact exists_imageGrading_eq_neg hρF hF hsemi hmaps (DI := DI) hDF hNF hD1 hc hk hy hop

include hρF hF hD1 hNF in
/-- The lowest component of the cone is exact. -/
theorem imageGrading_exact [Fact ((configurationSpace n 3).IsClosedLocus F)]
    (hc : -1 ≤ twistDegree j c)
    (hsurj : ∀ G ∈ (configurationSpace n 3).leftInvariants,
      (∀ b, ∀ z ∈ F, G (middleBorel b • z) = (borelCharacter c b : ℂ) * G z) →
      ∃ a ∈ (configurationSpace n 2).leftInvariants,
        ∀ z ∈ F, G z = a ((proj13 n).toMorphism.toFun z) * σ.1 z)
    (hinj : ∀ a ∈ (configurationSpace n 2).leftInvariants,
      (∀ z ∈ F, a ((proj13 n).toMorphism.toFun z) * σ.1 z = 0) → ∀ w ∈ Im, a w = 0)
    (i : ℤ) (x : (proj13 n).locusInvariants F ρF ×
      Twisted (ScalarForms.parity (I := Root n 2) (R := (configurationSpace n 2).leftInvariants))
        ((configurationSpace n 2).LocusForms Im ℂ))
    (hx : (imageGrading (F := F) (ρF := ρF) (Im := Im)).π i x = x)
    (hx' : (imageGrading (F := F) (ρF := ρF) (Im := Im)).π (i - 1)
      (moduleConeOperator ScalarForms.parity ((proj13 n).fixedEnd hDF) DI
        (imageHom hρF hsemi hmaps) x) = 0) :
    ∃ y, (imageGrading (F := F) (ρF := ρF) (Im := Im)).π i
      (moduleConeOperator ScalarForms.parity ((proj13 n).fixedEnd hDF) DI
        (imageHom hρF hsemi hmaps)
        ((imageGrading (F := F) (ρF := ρF) (Im := Im)).π (i + 1) y)) = x := by
  obtain ⟨y, w⟩ := x
  obtain ⟨w, rfl⟩ := (toTwisted _ _).surjective w
  have hy : middleGrade F (-i) y.1 = y.1 := congrArg Subtype.val (congrArg Prod.fst hx)
  have hw : (if i = 1 then toTwisted _ _ w else 0) = toTwisted _ _ w := congrArg Prod.snd hx
  have hop : middleGrade F (-(i - 1))
      (DF y.1 + (imageHom hρF hsemi hmaps w).1) = 0 := by
    rw [← imageGrading_operator hρF hsemi hmaps hDF (DI := DI), hx']
    rfl
  have hneg : ∀ z : (configurationSpace n 3).LocusForms F ℂ, ∀ k : ℤ, k < 0 →
      middleGrade F k z = 0 := fun z k hk => ext_locusEval fun T p => by
    rw [locusEval_middleGrade, if_neg (by omega), map_zero]
    rfl
  by_cases hi : i = 1
  · subst hi
    exact exists_imageGrading_eq_one hρF hsemi hmaps (DI := DI) hDF hinj
      (by rw [← hy, hneg _ _ (by norm_num)]) hop
  · rw [if_neg hi] at hw
    have hw0 : w = 0 := (toTwisted _ _).injective (hw.symm.trans (map_zero _).symm)
    subst hw0
    clear hx hx' hw hinj
    rw [map_zero, Submodule.coe_zero, add_zero] at hop
    rw [map_zero]
    rcases le_or_gt i 0 with hle | hgt
    · exact exists_imageGrading_eq_of_nonpos hρF hF hsemi hmaps (DI := DI) hDF hNF hD1 hc hsurj
        hle hy hop
    · refine ⟨0, ?_⟩
      rw [show y = 0 from Subtype.ext (by rw [← hy, hneg _ _ (by omega)]; rfl)]
      simp only [map_zero, Prod.mk_zero_zero]

include hρF hF hact hD1 hNF hNI hcomm hDI in
/-- **The forms on the image compute the fixed forms on the fibre product.** -/
theorem isTotallyAcyclicFrom_imageHom [Fact ((configurationSpace n 3).IsClosedLocus F)]
    (hc : -1 ≤ twistDegree j c)
    (hsurj : ∀ G ∈ (configurationSpace n 3).leftInvariants,
      (∀ b, ∀ z ∈ F, G (middleBorel b • z) = (borelCharacter c b : ℂ) * G z) →
      ∃ a ∈ (configurationSpace n 2).leftInvariants,
        ∀ z ∈ F, G z = a ((proj13 n).toMorphism.toFun z) * σ.1 z)
    (hinj : ∀ a ∈ (configurationSpace n 2).leftInvariants,
      (∀ z ∈ F, a ((proj13 n).toMorphism.toFun z) * σ.1 z = 0) → ∀ w ∈ Im, a w = 0)
    {Q : Type*} [AddCommGroup Q] [Module ℂ Q]
    {ρQ : ScaledTorus n 2 × ℤˣ →* Module.End ℂ Q}
    {DQ : Module.End ℂ ((configurationSpace n 2).InvariantForms ⊗[ℂ] Q)}
    (hpar : ScalarForms.parity P₀ = P₀) (hρQ : ⨆ χ, weightVectors ρQ χ = ⊤)
    (hwQ : IntertwinesUpTo (tensorAction (configurationSpace n 2).invariantAction ρQ)
      (tensorAction (configurationSpace n 2).invariantAction ρQ) (degreeCharacter n 2 1) DQ)
    (hQ : IsSemilinearFactor ScalarForms.parity (configurationSpace n 2).invariantCe P₀ DQ) :
    IsTotallyAcyclicFrom ScalarForms.parity (degreeCharacter n 2 1) ρQ DQ
      (moduleConeAction
        (ScalarForms.parity (I := Root n 2) (R := (configurationSpace n 2).leftInvariants))
        (degreeCharacter n 2 1) ((proj13 n).locusInvariantsAction F ρF)
        ((configurationSpace n 2).locusAction Im ρI))
      (moduleConeOperator ScalarForms.parity ((proj13 n).fixedEnd hDF) DI
        (imageHom hρF hsemi hmaps)) := by
  have hfix := (proj13 n).isFixedPart_locusInvariants F ρF
  exact isTotallyAcyclicFrom_of_leading
    (moduleConeAction_smul
      (hfix.map_action_smul (proj13 n).invariantComap_invariantAction (locusAction_smul ρF))
      (locusAction_smul ρI) parity_invariantAction)
    iSup_weightVectors_invariantAction invariantAction_one hρQ
    (iSup_weightVectors_moduleConeAction
      (hfix.iSup_weightVectors
        (iSup_weightVectors_locusAction (iSup_weightVectors_complex ρF)))
      (iSup_weightVectors_locusAction (iSup_weightVectors_complex ρI)))
    (intertwinesUpTo_moduleConeOperator ((proj13 n).intertwinesUpTo_fixedEnd hDF) hDI
      (isModuleHom_imageHom hρF hsemi hmaps hact hDF hNF hNI hcomm).intertwines)
    hwQ ScalarForms.parity_parity parity_invariantCe hpar parity_invariantAction
    (isSemilinearFactor_moduleConeOperator ((proj13 n).isSemilinearFactor_fixedEnd hDF hNF) hNI
      ScalarForms.parity_parity parity_invariantCe hpar
      (isModuleHom_imageHom hρF hsemi hmaps hact hDF hNF hNI hcomm))
    hQ (imageGrading (F := F) (ρF := ρF) (Im := Im))
    (fun i r x => by
      rw [← algebraMap_smul (configurationSpace n 2).InvariantForms r x, imageGrading_smul,
        algebraMap_smul])
    (fun i s x => moduleConeAction_imageGrading ρI i s x)
    (fun ω i k hki x => by
      rw [imageGrading_smul,
        (imageGrading (F := F) (ρF := ρF) (Im := Im)).π_of_ne hki.ne, smul_zero])
    (t := -1) (by norm_num)
    (fun i k hk x => imageGrading_low hρF hsemi hmaps hDF hNF hD1 i k (by omega) x)
    (fun i x hx hx' => by
      simpa [sub_neg_eq_add] using imageGrading_exact hρF hF hsemi hmaps hDF hNF hD1 hc hsurj hinj
        i x hx (by simpa [← sub_eq_add_neg] using hx'))

end OblomkovRozansky
