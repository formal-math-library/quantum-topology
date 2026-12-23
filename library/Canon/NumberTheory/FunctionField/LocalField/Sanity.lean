import Canon.NumberTheory.FunctionField.LocalField
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.FunctionField
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.HahnSeries.Valuation
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RingHom.StandardSmooth
import Mathlib.RingTheory.SimpleRing.Basic

universe u

open AlgebraicGeometry CategoryTheory IsLocalRing
open scoped PowerSeries LaurentSeries TensorProduct

/-- The function field of `P¹` over `F_q` is `F_q(t)`: `RatFunc F_q` is a function field over
`F_q`. -/
theorem functionField_ratFunc (Fq : Type*) [Field Fq] [Fintype Fq] :
    FunctionField Fq (RatFunc Fq) :=
  inferInstance

/-- `F((t))` has characteristic `p` for every field `F` of characteristic `p` (e.g. `F_p`), while
`ℚ_p` has characteristic `0`. -/
theorem charP_laurentSeries_charZero_padic (p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [CharP F p] : CharP F⸨X⸩ p ∧ CharZero ℚ_[p] :=
  ⟨charP_of_injective_algebraMap (algebraMap F F⸨X⸩).injective p, inferInstance⟩

section Norm

variable {K : Type*} [Field K] {α : ℝ} (h₀ : 0 < α) (h₁ : α < 1)

/-- `|x| = α^n` whenever `v(x) = n`. -/
theorem AddValuation.toAbsoluteValueInt_eq_zpow (v : AddValuation K (WithTop ℤ)) {x : K} {n : ℤ}
    (hx : v x = n) : v.toAbsoluteValueInt α h₀ h₁ x = α ^ n := by
  have key : ∀ (w : AddValuation K (WithTop ℝ)) (y : K) (r : ℝ), w y = r →
      w.toAbsoluteValue α h₀ h₁ y = α ^ r := by
    intro w y r h
    show (if hy : w y = ⊤ then (0 : ℝ) else α ^ (w y).untop hy) = α ^ r
    split_ifs with hy
    · rw [h] at hy
      exact absurd hy WithTop.coe_ne_top
    · congr 1
      exact WithTop.coe_injective ((WithTop.coe_untop _ hy).trans h)
  unfold AddValuation.toAbsoluteValueInt
  rw [key _ x n (by change (Int.castAddHom ℝ).withTopMap (v x) = _; rw [hx]; rfl),
    Real.rpow_intCast]

/-- On `F((t))`, the norm of `t^N` is `α^N` (`N ∈ ℤ`). -/
theorem laurentSeries_toAbsoluteValueInt_single (N : ℤ) :
    (HahnSeries.addVal ℤ K).toAbsoluteValueInt α h₀ h₁ (HahnSeries.single N 1) = α ^ N :=
  AddValuation.toAbsoluteValueInt_eq_zpow h₀ h₁ _ (by
    rw [HahnSeries.addVal_apply_of_ne (HahnSeries.single_ne_zero one_ne_zero),
      HahnSeries.order_single one_ne_zero])

/-- On `ℚ_p`, the norm of `p^N` is `α^N`. -/
theorem padic_toAbsoluteValueInt_pow (p : ℕ) [Fact p.Prime] (N : ℕ) :
    (Padic.addValuation (p := p)).toAbsoluteValueInt α h₀ h₁ ((p : ℚ_[p]) ^ N) = α ^ (N : ℤ) :=
  AddValuation.toAbsoluteValueInt_eq_zpow h₀ h₁ _ (by
    rw [Padic.addValuation.apply (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)),
      Padic.valuation_pow, Padic.valuation_p, mul_one])

/-- On `F((t))`, nonzero constants have norm `1` (the valuation is trivial on `F`). -/
theorem laurentSeries_toAbsoluteValueInt_C {c : K} (hc : c ≠ 0) :
    (HahnSeries.addVal ℤ K).toAbsoluteValueInt α h₀ h₁ (HahnSeries.C c) = 1 := by
  rw [AddValuation.toAbsoluteValueInt_eq_zpow h₀ h₁ _ (n := 0) (by
    rw [HahnSeries.addVal_apply_of_ne (HahnSeries.C_ne_zero hc), HahnSeries.order_C]),
    zpow_zero]

end Norm

/-- The chosen `q^{1/2}` squares to `q`. -/
theorem RingEquiv.positiveSqrt_sq {k : Type*} [Field k] (ι : k ≃+* ℂ) (q : ℕ) :
    ι.positiveSqrt q ^ 2 = q := by
  apply ι.injective
  rw [map_pow, map_natCast, RingEquiv.positiveSqrt, RingEquiv.apply_symm_apply,
    ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg q), Complex.ofReal_natCast]

/-- For `q = 4` the chosen square root is `2`, not `-2`. -/
theorem RingEquiv.positiveSqrt_four {k : Type*} [Field k] (ι : k ≃+* ℂ) :
    ι.positiveSqrt 4 = 2 := by
  apply ι.injective
  have h : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
    rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [RingEquiv.positiveSqrt, RingEquiv.apply_symm_apply, map_ofNat, h, Complex.ofReal_ofNat]

/-- A smooth projective curve is nonempty: the empty scheme is not a curve. -/
theorem SmoothProjectiveCurve.nonempty {F : Type u} [Field F] (C : SmoothProjectiveCurve F) :
    Nonempty C.toScheme :=
  C.connectedSpace.toNonempty

/-- The structure morphism of a smooth projective curve is smooth in Mathlib's sense. -/
theorem SmoothProjectiveCurve.smooth {F : Type u} [Field F] (C : SmoothProjectiveCurve F) :
    Smooth C.hom :=
  have := C.smoothOfRelativeDimension
  SmoothOfRelativeDimension.smooth 1 C.hom

/-- The structure morphism of a smooth projective curve is separated (it is proper). -/
theorem SmoothProjectiveCurve.isSeparated_hom {F : Type u} [Field F]
    (C : SmoothProjectiveCurve F) : IsSeparated C.hom :=
  have := C.isProper
  inferInstance

section ProjectiveLine

open MvPolynomial HomogeneousLocalization

namespace ProjectiveLineModel

variable (F : Type u) [Field F]

/-- `F[t]` presented over `F` by one variable and no relations. -/
noncomputable def polynomialSubmersivePresentation :
    Algebra.SubmersivePresentation F (MvPolynomial Unit F) Unit PEmpty.{1} where
  toGenerators := Algebra.Generators.mvPolynomial F Unit
  relation := PEmpty.elim
  span_range_relation_eq_ker := by
    rw [Algebra.Generators.ker_mvPolynomial, Set.range_eq_empty, Ideal.span_empty]
  map := PEmpty.elim
  map_inj a := a.elim
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_isEmpty,
      map_one]
    exact isUnit_one

/-- `F → F[t]` is standard smooth of relative dimension one. -/
theorem isStandardSmoothOfRelativeDimension_polynomial :
    RingHom.IsStandardSmoothOfRelativeDimension 1 (algebraMap F (MvPolynomial Unit F)) := by
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  exact (polynomialSubmersivePresentation F).isStandardSmoothOfRelativeDimension
    (by simp [Algebra.Presentation.dimension])

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The grading of `F[X₀, X₁]` by total degree. -/
abbrev grading : ℕ → Submodule F (MvPolynomial (Fin 2) F) := homogeneousSubmodule (Fin 2) F

lemma X_mem (i : Fin 2) : (X i : MvPolynomial (Fin 2) F) ∈ grading F 1 :=
  isHomogeneous_X F i

lemma algebraMap_gradeZero_bijective :
    Function.Bijective (algebraMap F (grading F 0)) := by
  refine ⟨fun a b h => C_injective (Fin 2) F (congrArg Subtype.val h), fun p => ?_⟩
  have hp : (p : MvPolynomial (Fin 2) F) ∈ (1 : Submodule F (MvPolynomial (Fin 2) F)) := by
    rw [← homogeneousSubmodule_zero]; exact p.2
  obtain ⟨c, hc⟩ := Submodule.mem_one.1 hp
  exact ⟨c, Subtype.ext hc⟩

lemma adjoin_X : Algebra.adjoin (grading F 0)
    (Set.range (X : Fin 2 → MvPolynomial (Fin 2) F)) = ⊤ := by
  refine eq_top_iff.2 fun p hp' => ?_
  clear hp'
  have hp : p ∈ Algebra.adjoin F (Set.range (X : Fin 2 → MvPolynomial (Fin 2) F)) := by
    rw [adjoin_range_X]; trivial
  induction hp using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap c => exact Subalgebra.algebraMap_mem _ (algebraMap F (grading F 0) c)
  | add x y _ _ hx hy => exact add_mem hx hy
  | mul x y _ _ hx hy => exact mul_mem hx hy

/-- `F ≅ 𝒜₀`, the constants of `F[X₀, X₁]`. -/
noncomputable def gradeZeroEquiv : F ≃+* grading F 0 :=
  RingEquiv.ofBijective _ (algebraMap_gradeZero_bijective F)

variable {F}

/-- The coordinate `X_{i+1}/X_i` on the chart `D₊(X_i)` of `ℙ¹`. -/
noncomputable def chartCoord (i : Fin 2) : Away (grading F) (X i) :=
  Away.mk (grading F) (X_mem F i) 1 (X (i + 1)) (by simpa using X_mem F (i + 1))

/-- The constants `F → (F[X₀, X₁]_{X_i})₀`. -/
noncomputable def chartConst (i : Fin 2) : F →+* Away (grading F) (X i) :=
  (fromZeroRingHom (grading F) _).comp (algebraMap F (grading F 0))

/-- `F[t] → (F[X₀, X₁]_{X_i})₀`, `t ↦ X_{i+1}/X_i`. -/
noncomputable def chartInv (i : Fin 2) : MvPolynomial Unit F →+* Away (grading F) (X i) :=
  eval₂Hom (chartConst i) fun _ => chartCoord i

/-- Dehomogenisation `F[X₀, X₁] → F[t]`, `X_i ↦ 1`, `X_{i+1} ↦ t`. -/
noncomputable def dehom (i : Fin 2) : MvPolynomial (Fin 2) F →+* MvPolynomial Unit F :=
  (aeval (R := F) fun k : Fin 2 => if k = i then 1 else X ()).toRingHom

/-- `(F[X₀, X₁]_{X_i})₀ → F[t]`, induced by dehomogenisation. -/
noncomputable def chartFwd (i : Fin 2) : Away (grading F) (X i) →+* MvPolynomial Unit F :=
  (IsLocalization.Away.lift (S := Localization.Away (X i : MvPolynomial (Fin 2) F)) (X i)
    (g := dehom i) (by simp [dehom])).comp
    (algebraMap (Away (grading F) (X i)) (Localization.Away (X i)))

lemma chartFwd_chartInv (i : Fin 2) (p : MvPolynomial Unit F) : chartFwd i (chartInv i p) = p := by
  suffices h : (chartFwd i).comp (chartInv i) = RingHom.id _ from RingHom.congr_fun h p
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun _ => ?_)
  · simp only [chartFwd, chartInv, chartConst, RingHom.comp_apply, eval₂Hom_C]
    change IsLocalization.Away.lift _ _ (Localization.mk _ 1) = _
    rw [Localization.mk_one_eq_algebraMap, IsLocalization.Away.lift, IsLocalization.lift_eq]
    simp [dehom]
  · simp only [chartFwd, chartInv, chartCoord, RingHom.comp_apply, eval₂Hom_X']
    change IsLocalization.Away.lift _ _ (Localization.mk _ _) = _
    rw [Localization.mk_eq_mk'_apply, IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
    fin_cases i <;> simp [dehom]

lemma chartInv_surjective (i : Fin 2) : Function.Surjective (chartInv (F := F) i) := by
  let S : Subalgebra (grading F 0) (Away (grading F) (X i)) :=
    { (chartInv i).range with
      algebraMap_mem' := fun r => by
        obtain ⟨c, rfl⟩ := (algebraMap_gradeZero_bijective F).2 r
        exact ⟨C c, by simp [chartInv, chartConst]; rfl⟩ }
  have htop := Away.adjoin_mk_prod_pow_eq_top (X_mem F i) (Fin 2) X (adjoin_X F) (fun _ => 1)
    (fun k => X_mem F k)
  have hle : (⊤ : Subalgebra (grading F 0) (Away (grading F) (X i))) ≤ S := by
    rw [← htop, Algebra.adjoin_le_iff]
    rintro _ ⟨a, ai, hai, -, rfl⟩
    refine ⟨X () ^ ai (i + 1), ?_⟩
    ext
    simp only [smul_eq_mul, mul_one, Fin.sum_univ_two] at hai
    subst hai
    simp [chartInv, chartCoord, Localization.mk_pow]
    rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    refine ⟨1, ?_⟩
    fin_cases i <;> simp <;> ring
  intro x
  exact hle (Algebra.mem_top (x := x))

lemma chartInv_bijective (i : Fin 2) : Function.Bijective (chartInv (F := F) i) :=
  ⟨Function.LeftInverse.injective (chartFwd_chartInv i), chartInv_surjective i⟩

/-- The chart `F[t] ≅ (F[X₀, X₁]_{X_i})₀`. -/
noncomputable def chartEquiv (i : Fin 2) : MvPolynomial Unit F ≃+* Away (grading F) (X i) :=
  RingEquiv.ofBijective _ (chartInv_bijective i)

lemma isStandardSmoothOfRelativeDimension_chartConst (i : Fin 2) :
    RingHom.IsStandardSmoothOfRelativeDimension 1 (chartConst (F := F) i) := by
  have h : chartConst (F := F) i = (chartEquiv (F := F) i).toRingHom.comp (algebraMap F _) := by
    ext c
    simp [chartEquiv, chartInv]
  have := (RingHom.IsStandardSmoothOfRelativeDimension.equiv (chartEquiv (F := F) i)).comp
    (isStandardSmoothOfRelativeDimension_polynomial F)
  rw [zero_add] at this
  rwa [h]

variable (F)

/-- The projective line `ℙ¹_F = Proj F[X₀, X₁]`. -/
noncomputable abbrev projectiveLine : Scheme.{u} := Proj (grading F)

/-- The structure morphism `ℙ¹_F → Spec F`. -/
noncomputable def projectiveLineHom : projectiveLine F ⟶ Spec (CommRingCat.of F) :=
  Proj.toSpecZero (grading F) ≫ Spec.map (gradeZeroEquiv F).toCommRingCatIso.hom

instance : Algebra.FiniteType (grading F 0) (MvPolynomial (Fin 2) F) :=
  by classical exact ⟨⟨Finset.univ.image X, by simp [adjoin_X]⟩⟩

instance : IsProper (projectiveLineHom F) := by
  unfold projectiveLineHom
  infer_instance

lemma basicOpen_ι (i : Fin 2) : (Proj.basicOpen (grading F) (X i)).ι =
    (Proj.basicOpenIsoSpec _ _ (X_mem F i) one_pos).hom ≫
      Proj.awayι _ _ (X_mem F i) one_pos := by
  rw [← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]

lemma iSup_basicOpen : ⨆ i : Fin 2, Proj.basicOpen (grading F) (X i) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' _ _ (fun i => ⟨1, X_mem F i⟩) (adjoin_X F)

instance : SmoothOfRelativeDimension 1 (projectiveLineHom F) := by
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
      (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1))
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension 1) _
    (iSup_basicOpen F) fun i => ?_
  rw [basicOpen_ι, Category.assoc, projectiveLineHom, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp]
  refine IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension.{u} 1) ?_ _
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)
    (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1))]
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    (isStandardSmoothOfRelativeDimension_chartConst i)

/-- The generic point of `ℙ¹_F`: the zero ideal of `F[X₀, X₁]`. -/
noncomputable def genericPt : ProjectiveSpectrum (grading F) where
  asHomogeneousIdeal := ⊥
  isPrime := by
    rw [HomogeneousIdeal.toIdeal_bot]
    exact Ideal.isPrime_bot
  not_irrelevant_le h := by
    have hX : (X 0 : MvPolynomial (Fin 2) F) ∈ HomogeneousIdeal.irrelevant (grading F) := by
      rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
        DirectSum.decompose_of_mem_ne _ (X_mem F 0) one_ne_zero]
    have := h hX
    rw [← HomogeneousIdeal.mem_iff, HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at this
    exact X_ne_zero _ this

instance (i : Fin 2) : IsDomain (Away (grading F) (X i)) :=
  Function.Injective.isDomain (chartEquiv (F := F) i).symm (chartEquiv i).symm.injective

instance : ConnectedSpace (projectiveLine F) := by
  have hU (i : Fin 2) :
      _root_.IsConnected ((Proj.basicOpen (grading F) (X i) : Set (projectiveLine F))) := by
    rw [← Proj.opensRange_awayι _ _ (X_mem F i) one_pos]
    exact isConnected_range (Proj.awayι _ _ (X_mem F i) one_pos).continuous
  let x : projectiveLine F := genericPt F
  have hx (i : Fin 2) : x ∈ Proj.basicOpen (grading F) (X i) := by
    show X i ∉ (genericPt F).asHomogeneousIdeal
    intro h
    change X i ∈ (⊥ : HomogeneousIdeal (grading F)).toIdeal at h
    rw [HomogeneousIdeal.toIdeal_bot, Ideal.mem_bot] at h
    exact X_ne_zero _ h
  rw [connectedSpace_iff_univ]
  convert (hU 0).union ⟨_, hx 0, hx 1⟩ (hU 1)
  refine (Set.eq_univ_of_forall fun y => ?_).symm
  have hy : y ∈ ⨆ i : Fin 2, Proj.basicOpen (grading F) (X i) := by
    rw [iSup_basicOpen F]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 hy
  fin_cases i
  exacts [Or.inl hi, Or.inr hi]

/-- The projective line `ℙ¹_F = Proj F[X₀, X₁]` as a smooth projective curve over the field `F`:
smooth of relative dimension one (its charts `D₊(X_i)` are `Spec F[t]`), proper, and connected. -/
noncomputable def projectiveLineCurve : SmoothProjectiveCurve F where
  toScheme := projectiveLine F
  hom := projectiveLineHom F
  smoothOfRelativeDimension := inferInstance
  isProper := inferInstance
  connectedSpace := inferInstance

end ProjectiveLineModel

end ProjectiveLine

/-- Every field `F` has a smooth projective curve: `ℙ¹_F = Proj F[X₀, X₁]` (smooth of relative
dimension one, proper, connected). A change of the relative dimension fails here. -/
theorem nonempty_smoothProjectiveCurve (F : Type u) [Field F] :
    Nonempty (SmoothProjectiveCurve F) :=
  ⟨ProjectiveLineModel.projectiveLineCurve F⟩

/-- `k((t))` with ring of integers `k[[t]]` is a local field over `k`, for every field `k`. -/
theorem isEqualCharLocalField_laurentSeries (K : Type*) [Field K] :
    IsEqualCharLocalField K K⟦X⟧ K⸨X⸩ where
  isAdicComplete := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  bijective_residue := by
    refine ⟨(algebraMap K _).injective, fun r => ?_⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective (I := maximalIdeal K⟦X⟧) r
    refine ⟨PowerSeries.constantCoeff f, ?_⟩
    rw [IsScalarTower.algebraMap_apply K K⟦X⟧ (ResidueField K⟦X⟧),
      ResidueField.algebraMap_eq]
    show Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _
    rw [Ideal.Quotient.eq, ← PowerSeries.ker_coeff_eq_max_ideal, RingHom.mem_ker]
    simp only [PowerSeries.algebraMap_eq, map_sub, PowerSeries.constantCoeff_C, sub_self]
  isFractionRing := inferInstance

/-- `ℂ((t))` with ring of integers `ℂ[[t]]` is a local field over `ℂ` in Zhu's sense (the case
`F = k((t))`, `O = k[[t]]` with `k = ℂ`; Zhu, An introduction to affine Grassmannians and the
geometric Satake equivalence, §0.3.4). -/
theorem isEqualCharLocalField_complex_laurentSeries : IsEqualCharLocalField ℂ ℂ⟦X⟧ ℂ⸨X⸩ :=
  isEqualCharLocalField_laurentSeries ℂ

/-- `ℂ((t))` is not a local field over `ℚ`: its residue field `ℂ` is not `ℚ`. -/
theorem not_isEqualCharLocalField_rat_complex : ¬ IsEqualCharLocalField ℚ ℂ⟦X⟧ ℂ⸨X⸩ := by
  intro h
  obtain ⟨q, hq⟩ := h.bijective_residue.2 (PowerSeries.residueFieldOfPowerSeries.symm Complex.I)
  have h2 := RingHom.congr_fun (RingHom.ext_rat
    ((PowerSeries.residueFieldOfPowerSeries (k := ℂ)).toRingHom.comp
      (algebraMap ℚ (ResidueField ℂ⟦X⟧))) (Rat.castHom ℂ)) q
  simp only [RingHom.comp_apply, hq, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.apply_symm_apply, Rat.coe_castHom] at h2
  simpa only [Complex.I_im, Complex.ratCast_im, one_ne_zero] using congrArg Complex.im h2

section Tensor

variable (k O R : Type*) [Field k] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [Algebra k O] [CommRing R] [Algebra k R]

/-- `Ô⊗R` is complete for the ideal generated by `𝔪`. -/
theorem IsEqualCharLocalField.isAdicComplete_completedTensor :
    IsAdicComplete ((maximalIdeal O).map (algebraMap O (O ⊗[k] R)))
      (IsEqualCharLocalField.completedTensor k O R) :=
  AdicCompletion.isAdicComplete (Ideal.FG.map (IsNoetherian.noetherian (maximalIdeal O)) _)

/-- For `R = 0`, `Ô⊗R = 0` (`D_{F,0}` is empty). -/
theorem IsEqualCharLocalField.subsingleton_completedTensor [Subsingleton R] :
    Subsingleton (IsEqualCharLocalField.completedTensor k O R) := by
  have h : (1 : O ⊗[k] R) = 0 := by
    rw [Algebra.TensorProduct.one_def, Subsingleton.elim (1 : R) 0, TensorProduct.tmul_zero]
  refine subsingleton_of_zero_eq_one ?_
  rw [← map_zero (algebraMap (O ⊗[k] R) (IsEqualCharLocalField.completedTensor k O R)), ← h,
    map_one]

/-- In `F̂⊗R` the image of every nonzero element of `O` (in particular of `t`) is invertible. -/
theorem IsEqualCharLocalField.isUnit_puncturedCompletedTensor {a : O} (ha : a ≠ 0) :
    IsUnit (algebraMap (IsEqualCharLocalField.completedTensor k O R)
      (IsEqualCharLocalField.puncturedCompletedTensor k O R)
      (algebraMap O (IsEqualCharLocalField.completedTensor k O R) a)) :=
  IsLocalization.map_units (IsEqualCharLocalField.puncturedCompletedTensor k O R)
    (⟨_, Submonoid.mem_map_of_mem _ (mem_nonZeroDivisors_of_ne_zero ha)⟩ :
      (nonZeroDivisors O).map (algebraMap O (IsEqualCharLocalField.completedTensor k O R)))

/-- For `R = 0`, `F̂⊗R = 0` (`D*_{F,0}` is empty). -/
theorem IsEqualCharLocalField.subsingleton_puncturedCompletedTensor [Subsingleton R] :
    Subsingleton (IsEqualCharLocalField.puncturedCompletedTensor k O R) := by
  have := IsEqualCharLocalField.subsingleton_completedTensor k O R
  refine subsingleton_of_zero_eq_one ?_
  rw [← map_zero (algebraMap (IsEqualCharLocalField.completedTensor k O R) _),
    Subsingleton.elim (0 : IsEqualCharLocalField.completedTensor k O R) 1, map_one]

/-- At `O = k[[t]]`, `R = k`: `Ô⊗k ≅ k[[t]]` as `k[[t]]`-algebras (`O ⊗_k k = O` is already
`t`-adically complete); `D_{F,k}` is the disc `Spec k[[t]]`. -/
theorem IsEqualCharLocalField.nonempty_completedTensor_algEquiv_powerSeries :
    Nonempty (IsEqualCharLocalField.completedTensor k k⟦X⟧ k ≃ₐ[k⟦X⟧] k⟦X⟧) := by
  let e : k⟦X⟧ ≃+* k⟦X⟧ ⊗[k] k := (Algebra.TensorProduct.rid k k⟦X⟧ k⟦X⟧).symm.toRingEquiv
  have he : (e : k⟦X⟧ →+* k⟦X⟧ ⊗[k] k) = algebraMap k⟦X⟧ (k⟦X⟧ ⊗[k] k) :=
    RingHom.ext fun a => (Algebra.TensorProduct.rid k k⟦X⟧ k⟦X⟧).symm.commutes a
  have : IsAdicComplete ((maximalIdeal k⟦X⟧).map (algebraMap k⟦X⟧ (k⟦X⟧ ⊗[k] k)))
      (k⟦X⟧ ⊗[k] k) := by
    rw [← he, Ideal.map_coe, IsAdicComplete.congr_ringEquiv, PowerSeries.maximalIdeal_eq_span_X]
    infer_instance
  exact ⟨((AdicCompletion.ofAlgEquiv _).symm.restrictScalars k⟦X⟧).trans
    (Algebra.TensorProduct.rid k k⟦X⟧ k⟦X⟧)⟩

/-- `Ô⊗k` is not the zero ring. -/
theorem IsEqualCharLocalField.nontrivial_completedTensor :
    Nontrivial (IsEqualCharLocalField.completedTensor k k⟦X⟧ k) :=
  (IsEqualCharLocalField.nonempty_completedTensor_algEquiv_powerSeries k).some.toRingEquiv
    |>.symm.injective.nontrivial

/-- `t` is not invertible in `Ô⊗k` (the disc is not the punctured disc). -/
theorem IsEqualCharLocalField.not_isUnit_algebraMap_X_completedTensor :
    ¬ IsUnit (algebraMap k⟦X⟧ (IsEqualCharLocalField.completedTensor k k⟦X⟧ k) PowerSeries.X) := by
  intro h
  obtain ⟨φ⟩ := IsEqualCharLocalField.nonempty_completedTensor_algEquiv_powerSeries k
  have hX : (PowerSeries.X : k⟦X⟧) ∈ maximalIdeal k⟦X⟧ := by
    rw [PowerSeries.maximalIdeal_eq_span_X]
    exact Ideal.mem_span_singleton_self _
  refine (mem_maximalIdeal _).1 hX ?_
  simpa only [AlgEquiv.commutes, Algebra.algebraMap_self, RingHom.id_apply] using h.map φ

/-- `F̂⊗k` is not the zero ring (it is `k((t))`). -/
theorem IsEqualCharLocalField.nontrivial_puncturedCompletedTensor :
    Nontrivial (IsEqualCharLocalField.puncturedCompletedTensor k k⟦X⟧ k) := by
  obtain ⟨φ⟩ := IsEqualCharLocalField.nonempty_completedTensor_algEquiv_powerSeries k
  have : IsDomain (IsEqualCharLocalField.completedTensor k k⟦X⟧ k) :=
    φ.toRingEquiv.toMulEquiv.isDomain _
  have hle : (nonZeroDivisors k⟦X⟧).map
      (algebraMap k⟦X⟧ (IsEqualCharLocalField.completedTensor k k⟦X⟧ k)) ≤
      nonZeroDivisors (IsEqualCharLocalField.completedTensor k k⟦X⟧ k) := by
    rintro _ ⟨a, ha, rfl⟩
    refine mem_nonZeroDivisors_of_ne_zero fun h0 => nonZeroDivisors.ne_zero ha ?_
    simpa only [AlgEquiv.commutes, Algebra.algebraMap_self, RingHom.id_apply, map_zero]
      using congrArg φ h0
  exact (IsLocalization.injective _ hle).nontrivial

end Tensor

section Trait

variable (K : Type u) [Field K]

/-- `k[[t]]` is a henselian local ring (it is `t`-adically complete). -/
theorem henselianLocalRing_powerSeries : HenselianLocalRing K⟦X⟧ where
  toIsLocalRing := inferInstance
  is_henselian f hf a₀ h₁ h₂ := by
    rw [PowerSeries.maximalIdeal_eq_span_X] at h₁ ⊢
    exact HenselianRing.is_henselian f hf a₀ h₁ (h₂.map _)

/-- `Spec k[[t]]` is a trait. -/
theorem isTrait_spec_powerSeries : (Spec (CommRingCat.of K⟦X⟧)).IsTrait :=
  ⟨CommRingCat.of K⟦X⟧, inferInstanceAs (IsDomain K⟦X⟧),
    inferInstanceAs (IsDiscreteValuationRing K⟦X⟧), ⟨Iso.refl _⟩⟩

/-- The spectrum of a field is not a trait. -/
theorem not_isTrait_spec_field : ¬ (Spec (CommRingCat.of K)).IsTrait := by
  rintro ⟨V, _, hV, ⟨e⟩⟩
  exact IsDiscreteValuationRing.not_isField V (MulEquiv.isField (Field.toIsField K)
    (Spec.fullyFaithful.preimageIso e).unop.commRingCatIsoToRingEquiv.toMulEquiv)

/-- `Spec k[[t]]` is a henselian trait. -/
theorem isHenselianTrait_spec_powerSeries : (Spec (CommRingCat.of K⟦X⟧)).IsHenselianTrait :=
  ⟨CommRingCat.of K⟦X⟧, inferInstanceAs (IsDomain K⟦X⟧),
    inferInstanceAs (IsDiscreteValuationRing K⟦X⟧), henselianLocalRing_powerSeries K,
    ⟨Iso.refl _⟩⟩

/-- A henselian trait is a trait. -/
theorem Scheme.IsHenselianTrait.isTrait {S : Scheme.{u}} (h : S.IsHenselianTrait) : S.IsTrait := by
  obtain ⟨V, hd, hV, -, e⟩ := h
  exact ⟨V, hd, hV, e⟩

/-- A strictly local trait is a henselian trait. -/
theorem Scheme.IsStrictlyLocalTrait.isHenselianTrait {S : Scheme.{u}}
    (h : S.IsStrictlyLocalTrait) : S.IsHenselianTrait := by
  obtain ⟨V, hd, hV, hh, -, e⟩ := h
  exact ⟨V, hd, hV, hh, e⟩

/-- `Spec k[[t]]` is a strictly local trait when `k` is algebraically closed. -/
theorem isStrictlyLocalTrait_spec_powerSeries [IsAlgClosed K] :
    (Spec (CommRingCat.of K⟦X⟧)).IsStrictlyLocalTrait := by
  have := IsAlgClosed.of_ringEquiv K _ (PowerSeries.residueFieldOfPowerSeries (k := K)).symm
  exact ⟨CommRingCat.of K⟦X⟧, inferInstanceAs (IsDomain K⟦X⟧),
    inferInstanceAs (IsDiscreteValuationRing K⟦X⟧), henselianLocalRing_powerSeries K,
    IsSepClosed.of_isAlgClosed _, ⟨Iso.refl _⟩⟩

end Trait

