import Canon.AlgebraicGeometry.Hitchin.Stability
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Smooth.StandardSmooth

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MvPolynomial

namespace NT.Witnesses.AlgebraicGeometry.Hitchin.Stability

section Trivial

variable (Γ : Type u) [Finite Γ]

/-- The codiagonal `∐_Γ Y → Y`. -/
abbrev codiag (Y : Scheme.{u}) : (∐ fun _ : Γ => Y) ⟶ Y := Sigma.desc fun _ => 𝟙 Y

/-- Base change of the codiagonal: `∐_Γ T = T ×_Y ∐_Γ Y` over `g : T → Y`. -/
theorem isPullback_codiag {T Y : Scheme.{u}} (g : T ⟶ Y) :
    IsPullback (Limits.Sigma.map fun _ : Γ => g) (codiag Γ T) (codiag Γ Y) g := by
  have H := FinitaryPreExtensive.isPullback_sigmaDesc (ι := Γ) (ι' := PUnit.{u + 1})
    (fun _ : Γ => 𝟙 Y) (fun _ : PUnit.{u + 1} => g)
  have hc : pullback.fst (𝟙 Y) g = pullback.snd (𝟙 Y) g ≫ g := by
    simpa using pullback.condition (f := 𝟙 Y) (g := g)
  have h1 : pullback.snd (𝟙 Y) g ≫ pullback.lift g (𝟙 T) (by simp) = 𝟙 _ :=
    pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, hc, Category.id_comp])
      (by rw [Category.assoc, pullback.lift_snd, Category.comp_id, Category.id_comp])
  let e₁ : (∐ fun p : Γ × PUnit.{u + 1} => pullback (𝟙 Y) g) ≅ ∐ fun _ : Γ => T :=
    { hom := Sigma.desc fun p => pullback.snd _ _ ≫ Sigma.ι (fun _ : Γ => T) p.1
      inv := Sigma.desc fun γ => pullback.lift g (𝟙 T) (by simp) ≫
        Sigma.ι (fun _ : Γ × PUnit.{u + 1} => pullback (𝟙 Y) g) (γ, PUnit.unit)
      hom_inv_id := by
        ext ⟨γ, ⟨⟩⟩ : 1
        rw [Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc, ← Category.assoc, h1,
          Category.id_comp, Category.comp_id]
      inv_hom_id := by
        ext γ : 1
        rw [Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc, pullback.lift_snd_assoc,
          Category.id_comp, Category.comp_id] }
  let e₃ : (∐ fun _ : PUnit.{u + 1} => T) ≅ T :=
    { hom := Sigma.desc fun _ => 𝟙 T
      inv := Sigma.ι (fun _ : PUnit.{u + 1} => T) PUnit.unit
      hom_inv_id := by
        ext ⟨⟩ : 1
        simp
      inv_hom_id := by simp }
  refine H.of_iso e₁ (Iso.refl _) e₃ (Iso.refl _) ?_ ?_ ?_ ?_
  · ext ⟨γ, ⟨⟩⟩ : 1
    simp [e₁, hc]
  · ext ⟨γ, ⟨⟩⟩ : 1
    simp [e₁, e₃]
  · simp
  · ext ⟨⟩ : 1
    simp [e₃]

variable {Γ}

variable [Group Γ] in
/-- The right action `(δ, y) ↦ (δ γ, y)` on `∐_Γ Y`. -/
def trivAct (Y : Scheme.{u}) (γ : Γ) : (∐ fun _ : Γ => Y) ⟶ ∐ fun _ : Γ => Y :=
  Sigma.desc fun δ => Sigma.ι (fun _ : Γ => Y) (δ * γ)

omit [Finite Γ] in
variable [Group Γ] in
@[reassoc (attr := simp)]
theorem ι_trivAct (Y : Scheme.{u}) (γ δ : Γ) :
    Sigma.ι (fun _ : Γ => Y) δ ≫ trivAct Y γ = Sigma.ι (fun _ : Γ => Y) (δ * γ) :=
  Sigma.ι_desc _ _

omit [Finite Γ] in
variable [Group Γ] in
theorem trivAct_sigmaMap {T Y : Scheme.{u}} (g : T ⟶ Y) (γ : Γ) :
    trivAct T γ ≫ Limits.Sigma.map (fun _ : Γ => g) =
      Limits.Sigma.map (fun _ : Γ => g) ≫ trivAct Y γ := by
  ext δ : 1
  simp

omit [Finite Γ] in
variable (Γ) in
theorem ι_codiag (Y : Scheme.{u}) (γ : Γ) : Sigma.ι (fun _ : Γ => Y) γ ≫ codiag Γ Y = 𝟙 Y :=
  Sigma.ι_desc _ _

variable (Γ) in
/-- The codiagonal of `Spec ℤ` is `Spec` of the diagonal `ℤ → ℤ^Γ`, a finite map. -/
theorem isFinite_codiag_specZ : IsFinite (codiag Γ (Spec (.of (ULift.{u} ℤ)))) := by
  have e : codiag Γ (Spec (.of (ULift.{u} ℤ))) =
      sigmaSpec (fun _ : Γ => CommRingCat.of (ULift.{u} ℤ)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) (Γ → ULift.{u} ℤ))) := by
    ext γ : 1
    rw [Sigma.ι_desc, ι_sigmaSpec_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact (Spec.map_id _).symm
  rw [e]
  have : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) (Γ → ULift.{u} ℤ)))) := by
    rw [IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.mpr inferInstance
  infer_instance

variable (Γ) in
theorem isFinite_codiag (Y : Scheme.{u}) : IsFinite (codiag Γ Y) :=
  MorphismProperty.of_isPullback (P := @IsFinite)
    (isPullback_codiag Γ (specULiftZIsTerminal.{u}.from Y)) (isFinite_codiag_specZ Γ)

variable [Group Γ]

variable (Γ) in
/-- `∐_Γ ∐_Γ Y ≅ ∐_{Γ × Γ} Y ×_Y Y`, `(γ, δ, y) ↦ (δ γ, δ, y)`. -/
def shearIso (Y : Scheme.{u}) :
    (∐ fun _ : Γ => ∐ fun _ : Γ => Y) ≅ ∐ fun _ : Γ × Γ => pullback (𝟙 Y) (𝟙 Y) where
  hom := Sigma.desc fun γ => Sigma.desc fun δ => pullback.lift (𝟙 Y) (𝟙 Y) rfl ≫
    Sigma.ι (fun _ : Γ × Γ => pullback (𝟙 Y) (𝟙 Y)) (δ * γ, δ)
  inv := Sigma.desc fun p => pullback.fst _ _ ≫ Sigma.ι (fun _ : Γ => Y) p.2 ≫
    Sigma.ι (fun _ : Γ => ∐ fun _ : Γ => Y) (p.2⁻¹ * p.1)
  hom_inv_id := by
    ext γ δ : 2
    rw [Sigma.ι_desc_assoc, Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc,
      pullback.lift_fst_assoc, Category.id_comp, Category.comp_id, inv_mul_cancel_left]
  inv_hom_id := by
    ext ⟨a, b⟩ : 1
    have h : pullback.fst (𝟙 Y) (𝟙 Y) ≫ pullback.lift (𝟙 Y) (𝟙 Y) rfl = 𝟙 _ :=
      pullback.hom_ext (by rw [Category.assoc, pullback.lift_fst, Category.id_comp,
        Category.comp_id]) (by rw [Category.assoc, pullback.lift_snd, Category.id_comp,
          Category.comp_id, ← Category.comp_id (pullback.fst _ _), pullback.condition,
          Category.comp_id])
    rw [Sigma.ι_desc_assoc, Category.assoc, Category.assoc, Sigma.ι_desc,
      Sigma.ι_desc, ← Category.assoc, h, Category.id_comp, Category.comp_id,
      mul_inv_cancel_left]

variable (Γ) in
/-- The trivial `Γ`-torsor `∐_Γ Y → Y`. -/
def trivialTorsor (Y : Scheme.{u}) : Scheme.FiniteGroupTorsor Γ Y where
  tot := ∐ fun _ : Γ => Y
  proj := codiag Γ Y
  act := trivAct Y
  act_one := by
    ext δ : 1
    simp
  act_mul γ δ := by
    ext ε : 1
    simp [mul_assoc]
  act_proj γ := by
    ext δ : 1
    simp
  isFinite := isFinite_codiag Γ Y
  etale :=
    have : IsZariskiLocalAtSource @Etale := HasRingHomProperty.instIsZariskiLocalAtSource
    IsZariskiLocalAtSource.sigmaDesc fun _ => inferInstance
  surjective := Surjective.sigmaDesc_of_union_range_eq_univ
    (Set.eq_univ_of_forall fun y => Set.mem_iUnion.2 ⟨1, y, rfl⟩)
  isIso_shear := by
    have H := FinitaryPreExtensive.isPullback_sigmaDesc (ι := Γ) (ι' := Γ)
      (fun _ : Γ => 𝟙 Y) (fun _ : Γ => 𝟙 Y)
    convert (inferInstance : IsIso ((shearIso Γ Y).hom ≫ H.isoPullback.hom)) using 1
    apply pullback.hom_ext
    · ext γ δ : 2
      rw [Sigma.ι_desc_assoc, pullback.lift_fst, Category.assoc, IsPullback.isoPullback_hom_fst,
        shearIso, Sigma.ι_desc_assoc, Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc,
        pullback.lift_fst_assoc, Category.id_comp, ι_trivAct]
    · ext γ δ : 2
      rw [Sigma.ι_desc_assoc, pullback.lift_snd, Category.assoc, IsPullback.isoPullback_hom_snd,
        shearIso, Sigma.ι_desc_assoc, Sigma.ι_desc_assoc, Category.assoc, Sigma.ι_desc,
        pullback.lift_snd_assoc, Category.id_comp, Category.comp_id]

end Trivial

section ProjectiveLine

/-- The polynomial algebra `R[t]` with one generator and no relations. -/
def polyPresentation (R : Type) [CommRing R] :
    Algebra.SubmersivePresentation R (MvPolynomial (Fin 1) R) (Fin 1) PEmpty.{1} where
  toGenerators := Algebra.Generators.mvPolynomial R (Fin 1)
  relation := PEmpty.elim
  span_range_relation_eq_ker := by
    rw [Algebra.Generators.ker_mvPolynomial]
    simp
  map := PEmpty.elim
  map_inj a := a.elim
  jacobian_isUnit := by
    rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det, Matrix.det_isEmpty,
      map_one]
    exact isUnit_one

theorem polyPresentation_dimension (R : Type) [CommRing R] :
    (polyPresentation R).dimension = 1 := by
  simp [Algebra.Presentation.dimension]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- `ℚ[X₀, X₁]` graded by total degree. -/
abbrev grading : ℕ → Submodule ℚ (MvPolynomial (Fin 2) ℚ) := homogeneousSubmodule (Fin 2) ℚ

theorem X_mem (i : Fin 2) : (X i : MvPolynomial (Fin 2) ℚ) ∈ grading (1 • 1) :=
  (mem_homogeneousSubmodule _ _).2 (isHomogeneous_X ℚ i)

/-- The scalars `ℚ → ℚ[X₀, X₁]₀`. -/
abbrev scalars : ℚ →+* grading 0 := algebraMap ℚ (grading 0)

/-- The scalars `ℚ → (ℚ[X₀, X₁]_{X i})₀`. -/
abbrev chartScalars (i : Fin 2) : ℚ →+* HomogeneousLocalization.Away grading (X i) :=
  (HomogeneousLocalization.fromZeroRingHom grading _).comp scalars

/-- The affine coordinate `X j / X i` on the chart `D₊(X i)`. -/
def coord (i j : Fin 2) : HomogeneousLocalization.Away grading (X i) :=
  HomogeneousLocalization.Away.mk grading (X_mem i) 1 (X j) (X_mem j)

/-- `ℚ[t] → (ℚ[X₀, X₁]_{X i})₀`, `t ↦ X j / X i`. -/
def chartMap (i j : Fin 2) :
    MvPolynomial (Fin 1) ℚ →+* HomogeneousLocalization.Away grading (X i) :=
  eval₂Hom (chartScalars i) fun _ => coord i j

/-- Dehomogenisation `X i ↦ 1`, `X j ↦ t`. -/
def dehom (i : Fin 2) : MvPolynomial (Fin 2) ℚ →+* MvPolynomial (Fin 1) ℚ :=
  (aeval (R := ℚ) fun k : Fin 2 =>
    if k = i then (1 : MvPolynomial (Fin 1) ℚ) else X 0).toRingHom

theorem isUnit_dehom (i : Fin 2) : IsUnit (dehom i (X i)) := by
  simp [dehom]

/-- `(ℚ[X₀, X₁]_{X i})₀ → ℚ[t]`, inverse to `chartMap`. -/
def chartInv (i : Fin 2) : HomogeneousLocalization.Away grading (X i) →+* MvPolynomial (Fin 1) ℚ :=
  (IsLocalization.Away.lift (S := Localization.Away (X i : MvPolynomial (Fin 2) ℚ)) (X i)
    (isUnit_dehom i)).comp (algebraMap (HomogeneousLocalization.Away grading (X i)) _)

theorem chartInv_coord (i j : Fin 2) (hij : i ≠ j) : chartInv i (coord i j) = X 0 := by
  change IsLocalization.Away.lift (X i) (isUnit_dehom i)
    (Localization.mk (X j) ⟨X i ^ 1, _⟩ : Localization.Away (X i : MvPolynomial (Fin 2) ℚ)) = X 0
  rw [Localization.mk_eq_mk', IsLocalization.Away.lift, IsLocalization.lift_mk'_spec]
  simp [dehom, hij.symm]

theorem chartInv_chartScalars (i : Fin 2) (q : ℚ) : chartInv i (chartScalars i q) = C q := by
  change IsLocalization.Away.lift (X i) (isUnit_dehom i)
    (algebraMap (MvPolynomial (Fin 2) ℚ) (Localization.Away (X i : MvPolynomial (Fin 2) ℚ))
      (C q)) = C q
  rw [IsLocalization.Away.lift, IsLocalization.lift_eq]
  simp [dehom]

theorem chartInv_chartMap (i j : Fin 2) (hij : i ≠ j) :
    (chartInv i).comp (chartMap i j) = RingHom.id _ := by
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun k => ?_)
  · simp only [RingHom.coe_comp, Function.comp_apply, chartMap, eval₂Hom_C, RingHom.id_apply]
    exact chartInv_chartScalars i r
  · rw [Subsingleton.elim k 0]
    simp [chartMap, chartInv_coord i j hij]

theorem adjoin_X_eq_top :
    Algebra.adjoin (grading 0) (Set.range (X : Fin 2 → MvPolynomial (Fin 2) ℚ)) = ⊤ := by
  rw [eq_top_iff]
  intro p _
  clear ‹p ∈ ⊤›
  induction p using MvPolynomial.induction_on with
  | C a => exact Subalgebra.algebraMap_mem _ (scalars a)
  | add p q hp hq => exact add_mem hp hq
  | mul_X p i hp => exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)

/-- A degree-`0` polynomial is a constant. -/
theorem eq_C_of_mem_zero (c : MvPolynomial (Fin 2) ℚ) (hc : c ∈ grading 0) :
    c = C (coeff 0 c) :=
  totalDegree_eq_zero_iff_eq_C.1
    (Nat.le_zero.1 ((mem_homogeneousSubmodule _ _).1 hc).totalDegree_le)

theorem scalars_surjective : Function.Surjective scalars := fun c =>
  ⟨coeff 0 c.1, Subtype.ext ((eq_C_of_mem_zero c.1 c.2).trans rfl).symm⟩

theorem gen_eq (i j : Fin 2) (hij : i ≠ j) (a : ℕ) (ai : Fin 2 → ℕ)
    (hai : ∑ k, ai k • 1 = a • 1)
    (h : (∏ k, X k ^ ai k : MvPolynomial (Fin 2) ℚ) ∈ grading (a • 1)) :
    HomogeneousLocalization.Away.mk grading (X_mem i) a (∏ k, X k ^ ai k) h = coord i j ^ ai j := by
  apply HomogeneousLocalization.val_injective
  simp only [coord, HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_pow,
    Localization.mk_pow]
  rw [Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  refine ⟨1, ?_⟩
  simp only [Fin.sum_univ_two, smul_eq_mul, mul_one] at hai
  subst hai
  simp only [OneMemClass.coe_one, one_mul, SubmonoidClass.coe_pow, Fin.prod_univ_two]
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> ring

theorem chartMap_chartInv (i j : Fin 2) (hij : i ≠ j)
    (x : HomogeneousLocalization.Away grading (X i)) :
    chartMap i j (chartInv i x) = x := by
  have hx : x ∈ (⊤ : Subalgebra (grading 0) _) := trivial
  rw [← HomogeneousLocalization.Away.adjoin_mk_prod_pow_eq_top (X_mem i) (Fin 2) X adjoin_X_eq_top
    (fun _ => 1) X_mem] at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨a, ai, hai, -, rfl⟩ := hx
    rw [gen_eq i j hij a ai hai, map_pow, map_pow, chartInv_coord i j hij]
    simp [chartMap]
  | algebraMap r =>
    obtain ⟨q, rfl⟩ := scalars_surjective r
    change chartMap i j (chartInv i (chartScalars i q)) = chartScalars i q
    rw [chartInv_chartScalars, chartMap, eval₂Hom_C]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]

/-- The chart `(ℚ[X₀, X₁]_{X i})₀ ≅ ℚ[t]`, `t = X j / X i`. -/
def chartEquiv (i j : Fin 2) (hij : i ≠ j) :
    MvPolynomial (Fin 1) ℚ ≃+* HomogeneousLocalization.Away grading (X i) :=
  RingEquiv.ofRingHom (chartMap i j) (chartInv i)
    (RingHom.ext (chartMap_chartInv i j hij)) (chartInv_chartMap i j hij)

/-- `ℚ ≅ ℚ[X₀, X₁]₀`. -/
def gradeZeroEquiv : ℚ ≃+* grading 0 :=
  RingEquiv.ofBijective scalars ⟨fun m n h => by
    have h' : C m = (C n : MvPolynomial (Fin 2) ℚ) := congrArg Subtype.val h
    exact C_injective _ _ h', scalars_surjective⟩

theorem chartScalars_eq (i j : Fin 2) (hij : i ≠ j) :
    chartScalars i = (chartEquiv i j hij).toRingHom.comp (algebraMap ℚ _) := by
  refine RingHom.ext fun q => ?_
  change chartScalars i q = chartMap i j (C q)
  rw [chartMap, eval₂Hom_C]

/-- The projective line `ℙ¹_ℚ = Proj ℚ[X₀, X₁]`. -/
abbrev projectiveLine : Scheme.{0} := Proj grading

/-- The structure map `ℙ¹_ℚ → Spec ℚ[X₀, X₁]₀ ≅ Spec ℚ`. -/
def toSpecQ : projectiveLine ⟶ Spec (.of ℚ) :=
  Proj.toSpecZero grading ≫ Spec.map (CommRingCat.ofHom scalars)

instance isIso_SpecMap_scalars : IsIso (Spec.map (CommRingCat.ofHom scalars)) :=
  inferInstanceAs (IsIso (Spec.map gradeZeroEquiv.toCommRingCatIso.hom))

instance : Algebra.FiniteType (grading 0) (MvPolynomial (Fin 2) ℚ) :=
  ⟨⟨Finset.univ.image X, by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact adjoin_X_eq_top⟩⟩

theorem iSup_basicOpen_X : ⨆ i : Fin 2, Proj.basicOpen grading (X i) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' grading X (fun i => ⟨1, X_mem i⟩) adjoin_X_eq_top

/-- The open immersion of the chart `Spec (ℚ[X₀, X₁]_{X i})₀` into `ℙ¹_ℚ`. -/
abbrev chart (i : Fin 2) :
    Spec (.of (HomogeneousLocalization.Away grading (X i))) ⟶ projectiveLine :=
  Proj.awayι grading (X i) (X_mem i) one_pos

theorem chart_toSpecQ (i : Fin 2) :
    chart i ≫ toSpecQ = Spec.map (CommRingCat.ofHom (chartScalars i)) := by
  rw [toSpecQ, Proj.awayι_toSpecZero_assoc, ← Spec.map_comp]
  rfl

theorem isProper_toSpecQ : IsProper toSpecQ := by
  rw [toSpecQ]
  infer_instance

theorem smoothOfRelativeDimension_toSpecZero :
    SmoothOfRelativeDimension 1 (Proj.toSpecZero grading) := by
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @SmoothOfRelativeDimension 1)
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @SmoothOfRelativeDimension 1) _
    iSup_basicOpen_X fun i => ?_
  have hι : (Proj.basicOpen grading (X i)).ι =
      (Proj.basicOpenIsoSpec grading (X i) (X_mem i) one_pos).hom ≫
        Proj.awayι grading (X i) (X_mem i) one_pos := by
    rw [← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc]
  rw [hι, Category.assoc]
  refine IsZariskiLocalAtSource.comp (P := @SmoothOfRelativeDimension 1) ?_ _
  rw [Proj.awayι_toSpecZero, HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
  refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ ?_
  have hij : i ≠ i + 1 := by fin_cases i <;> decide
  have h : (algebraMap ℚ (MvPolynomial (Fin 1) ℚ)).IsStandardSmoothOfRelativeDimension 1 :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).2
      ((polyPresentation ℚ).isStandardSmoothOfRelativeDimension (polyPresentation_dimension ℚ))
  have e : HomogeneousLocalization.fromZeroRingHom grading (Submonoid.powers (X i)) =
      ((chartEquiv i (i + 1) hij).toRingHom.comp (algebraMap ℚ _)).comp
        gradeZeroEquiv.symm.toRingHom := by
    rw [← chartScalars_eq]
    ext x
    obtain ⟨q, rfl⟩ := gradeZeroEquiv.surjective x
    simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, RingEquiv.symm_apply_apply]
    rfl
  rw [e]
  exact RingHom.isStandardSmoothOfRelativeDimension_respectsIso.right _ _
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso.left _ _ h)

theorem smoothOfRelativeDimension_toSpecQ : SmoothOfRelativeDimension 1 toSpecQ := by
  have := smoothOfRelativeDimension_toSpecZero
  rw [toSpecQ]
  exact inferInstanceAs (SmoothOfRelativeDimension (1 + 0) _)

/-- `(ℚ[X₀, X₁]_{X₀})₀ → ℚ`, `X₁ / X₀ ↦ a`. -/
def ptRingHom (a : ℚ) : HomogeneousLocalization.Away grading (X 0) →+* ℚ :=
  (eval fun _ => a).comp (chartInv 0)

/-- The `ℚ`-point `[1 : a]` of `ℙ¹_ℚ`. -/
def point (a : ℚ) : Spec (.of ℚ) ⟶ projectiveLine :=
  Spec.map (CommRingCat.ofHom (ptRingHom a)) ≫ chart 0

theorem point_toSpecQ (a : ℚ) : point a ≫ toSpecQ = 𝟙 _ := by
  rw [point, Category.assoc, chart_toSpecQ, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    Subsingleton.elim ((ptRingHom a).comp (chartScalars 0)) (RingHom.id ℚ)]
  exact Spec.map_id _

theorem ptRingHom_coord (a : ℚ) : ptRingHom a (coord 0 1) = a := by
  simp [ptRingHom, chartInv_coord 0 1 (by decide)]

theorem mem_point_asIdeal (a : ℚ) (r : HomogeneousLocalization.Away grading (X 0)) :
    r ∈ ((Spec.map (CommRingCat.ofHom (ptRingHom a))).base
      (IsLocalRing.closedPoint ℚ) : PrimeSpectrum _).asIdeal ↔ ptRingHom a r = 0 := by
  change ptRingHom a r ∈ IsLocalRing.maximalIdeal ℚ ↔ _
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not]

theorem rationalPoint_point_ne :
    Scheme.rationalPoint (k := ℚ) (point 0) ≠ Scheme.rationalPoint (k := ℚ) (point 1) := by
  intro h
  have h' : (Spec.map (CommRingCat.ofHom (ptRingHom 0))).base (IsLocalRing.closedPoint ℚ) =
      (Spec.map (CommRingCat.ofHom (ptRingHom 1))).base (IsLocalRing.closedPoint ℚ) :=
    (chart 0).isOpenEmbedding.injective h
  have h0 := (mem_point_asIdeal 0 (coord 0 1)).2 (ptRingHom_coord 0)
  rw [h', mem_point_asIdeal, ptRingHom_coord] at h0
  exact one_ne_zero h0

theorem rationalPoint_point_one_mem :
    Scheme.rationalPoint (k := ℚ) (point 1) ∈ Proj.basicOpen grading (X 1) := by
  change (Spec.map (CommRingCat.ofHom (ptRingHom 1))).base (IsLocalRing.closedPoint ℚ) ∈
    chart 0 ⁻¹ᵁ Proj.basicOpen grading (X 1)
  rw [Proj.awayι_preimage_basicOpen (hm' := one_pos) (g_deg := X_mem 1)]
  have e : HomogeneousLocalization.Away.isLocalizationElem (X_mem 0) (X_mem 1) = coord 0 1 := by
    apply HomogeneousLocalization.val_injective
    simp [coord, HomogeneousLocalization.Away.val_mk]
  refine (PrimeSpectrum.mem_basicOpen _ _).2 fun h => ?_
  rw [mem_point_asIdeal, e, ptRingHom_coord] at h
  exact one_ne_zero h

theorem geometricallyIrreducible_chart (i : Fin 2) :
    GeometricallyIrreducible (chart i ≫ toSpecQ) := by
  have hij : i ≠ i + 1 := by fin_cases i <;> decide
  have : IsIso (Spec.map (CommRingCat.ofHom (chartEquiv i (i + 1) hij).toRingHom)) :=
    inferInstanceAs (IsIso (Spec.map (chartEquiv i (i + 1) hij).toCommRingCatIso.hom))
  have hA : Spec.map (CommRingCat.ofHom (algebraMap ℚ (MvPolynomial (Fin 1) ℚ))) =
      (AffineSpace.SpecIso (Fin 1) (.of ℚ)).inv ≫ 𝔸(Fin 1; Spec (.of ℚ)) ↘ Spec (.of ℚ) :=
    (AffineSpace.SpecIso_inv_over (n := Fin 1) (CommRingCat.of ℚ)).symm
  have : MorphismProperty.RespectsIso @GeometricallyIrreducible.{0} :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  rw [chart_toSpecQ, chartScalars_eq i (i + 1) hij, CommRingCat.ofHom_comp, Spec.map_comp,
    MorphismProperty.cancel_left_of_respectsIso (P := @GeometricallyIrreducible), hA,
    MorphismProperty.cancel_left_of_respectsIso (P := @GeometricallyIrreducible)]
  infer_instance

theorem geometricallyConnected_toSpecQ : GeometricallyConnected toSpecQ := by
  refine ⟨geometrically_iff_of_isClosedUnderIsomorphisms.mpr fun K _ y => ?_⟩
  let φ : ∀ i : Fin 2, pullback (chart i ≫ toSpecQ) y ⟶ pullback toSpecQ y := fun i =>
    pullback.map _ _ _ _ (chart i) (𝟙 _) (𝟙 _) (by simp) (by simp)
  have hirr (i : Fin 2) : IsPreirreducible (Set.range (φ i)) := by
    have : IrreducibleSpace ↥(pullback (chart i ≫ toSpecQ) y) :=
      geometrically_iff_of_isClosedUnderIsomorphisms.mp
        (geometricallyIrreducible_chart i).geometrically_irreducibleSpace K y
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).isPreirreducible.image _
      (φ i).continuous.continuousOn
  have hrange (i : Fin 2) : Set.range (φ i) =
      pullback.fst toSpecQ y ⁻¹' (Proj.basicOpen grading (X i) : Set projectiveLine) := by
    rw [Scheme.Pullback.range_map, ← Proj.opensRange_awayι grading (X i) (X_mem i) one_pos]
    simp
  have hcov : Set.range (φ 0) ∪ Set.range (φ 1) = Set.univ := by
    rw [hrange, hrange, ← Set.preimage_union]
    have h : Proj.basicOpen grading (X 0) ⊔ Proj.basicOpen grading (X 1) = ⊤ := by
      rw [eq_top_iff, ← iSup_basicOpen_X]
      exact iSup_le fun i => by fin_cases i; exacts [le_sup_left, le_sup_right]
    rw [← TopologicalSpace.Opens.coe_sup, h, TopologicalSpace.Opens.coe_top, Set.preimage_univ]
  let s : Spec (.of K) ⟶ pullback toSpecQ y := pullback.lift (y ≫ point 1) (𝟙 _)
    (by rw [Category.assoc, point_toSpecQ, Category.comp_id, Category.id_comp])
  obtain ⟨t⟩ : Nonempty (Spec (.of K)) := inferInstance
  let p := s t
  have hp : pullback.fst toSpecQ y p = Scheme.rationalPoint (k := ℚ) (point 1) := by
    change (pullback.fst toSpecQ y) (s t) = _
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst, Scheme.Hom.comp_apply]
    exact congrArg _ (Subsingleton.elim _ _)
  have hq1 := rationalPoint_point_one_mem
  have hq0 : Scheme.rationalPoint (k := ℚ) (point 1) ∈ Proj.basicOpen grading (X 0) := by
    rw [← Proj.opensRange_awayι grading (X 0) (X_mem 0) one_pos]
    exact ⟨_, rfl⟩
  have hp0 : p ∈ Set.range (φ 0) := by
    rw [hrange]
    exact (Set.mem_preimage.2 (hp ▸ hq0))
  have hp1 : p ∈ Set.range (φ 1) := by
    rw [hrange]
    exact (Set.mem_preimage.2 (hp ▸ hq1))
  have hpc : _root_.IsPreconnected (Set.univ : Set ↥(pullback toSpecQ y)) := by
    rw [← hcov]
    exact (hirr 0).isPreconnected.union p hp0 hp1 (hirr 1).isPreconnected
  exact { isPreconnected_univ := hpc, toNonempty := ⟨p⟩ }

end ProjectiveLine

/-- The trivial torsor `Spec ℚ ⊔ Spec ℚ → Spec ℚ` under `Γ = ℤ/2` (written multiplicatively), the
nontrivial element swapping the two points.
See more: ngo-lemme-fondamental, §8.6.3.
Catalogue: nt-con-global-curve-realizing-prescribed-local-data-at-a-point-v-an. -/
def trivialTorsorZModTwo :
    Scheme.FiniteGroupTorsor (Multiplicative (ZMod 2)) (Spec (.of ℚ)) :=
  trivialTorsor _ _

/-- `O_v = 𝒪̂_{ℙ¹_ℚ, [1 : 0]}`, the completed local ring of `ℙ¹_ℚ` at `v = [1 : 0]`. -/
abbrev completedLocalRing : Type :=
  projectiveLine.completedStalk (Scheme.rationalPoint (k := ℚ) (point 0))

instance : Algebra ℚ completedLocalRing :=
  RingHom.toAlgebra ((algebraMap (projectiveLine.presheaf.stalk
    (Scheme.rationalPoint (k := ℚ) (point 0))) completedLocalRing).comp
      (Scheme.stalkScalars toSpecQ (Scheme.rationalPoint (k := ℚ) (point 0))))

/-- Ngô's datum on `X = ℙ¹_ℚ`: `v = [1 : 0]`, `∞ = [1 : 1]`, `O_v = 𝒪̂_{X,v}`, `Γ = ℤ/2`, and
`ρ_κ`, `ρ_{κ,v}` the trivial `ℤ/2`-torsors (every finite étale cover of `ℙ¹_ℚ̄` is trivial),
trivialised at `∞` by the sheet `1`, with `α_v` the identity of sheets over `X_v → X`.
See more: ngo-lemme-fondamental, §8.6.3.
Catalogue: nt-con-global-curve-realizing-prescribed-local-data-at-a-point-v-an. -/
def globalCurveDatumProjectiveLine :
    Scheme.GlobalCurveDatum ℚ (Multiplicative (ZMod 2)) completedLocalRing
      (trivialTorsor _ (Spec (.of completedLocalRing))) where
  curve := projectiveLine
  toSpec := toSpecQ
  isProper := isProper_toSpecQ
  smooth := smoothOfRelativeDimension_toSpecQ
  geometricallyConnected := geometricallyConnected_toSpecQ
  v := point 0
  v_toSpec := point_toSpecQ 0
  infty := point 1
  infty_toSpec := point_toSpecQ 1
  rationalPoint_ne := rationalPoint_point_ne
  complIso := RingEquiv.refl _
  complIso_algebraMap _ := rfl
  torsor := trivialTorsor _ projectiveLine
  trivInfty := point 1 ≫
    Sigma.ι (fun _ : Multiplicative (ZMod 2) => (projectiveLine : Scheme.{0}))
      (1 : Multiplicative (ZMod 2))
  trivInfty_proj := (Category.assoc _ _ _).trans
    ((congrArg (point 1 ≫ ·) (ι_codiag _ _ _)).trans (Category.comp_id _))
  locIso := Limits.Sigma.map fun _ => Scheme.completionMap _ (RingEquiv.refl completedLocalRing)
  locIso_act γ := trivAct_sigmaMap _ γ
  isPullback := isPullback_codiag _ _

end NT.Witnesses.AlgebraicGeometry.Hitchin.Stability
