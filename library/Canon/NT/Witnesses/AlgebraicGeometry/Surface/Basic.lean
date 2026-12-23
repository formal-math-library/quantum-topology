import Canon.AlgebraicGeometry.Surface.Basic
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.RingTheory.KrullDimension.Polynomial

universe u

open AlgebraicGeometry Polynomial

namespace NT.Witnesses.AlgebraicGeometry.Surface.Basic

theorem isRegular_spec (R : CommRingCat.{u}) [IsRegularRing R] : (Spec R).IsRegular where
  isRegularLocalRing_stalk := by
    intro (x : PrimeSpectrum R)
    let _ : Algebra R ((Spec R).presheaf.stalk x) := StructureSheaf.stalkAlgebra R x
    have : IsLocalization.AtPrime ((Spec R).presheaf.stalk x) x.asIdeal :=
      StructureSheaf.IsLocalization.to_stalk R x
    let e := IsLocalization.algEquiv x.asIdeal.primeCompl (Localization.AtPrime x.asIdeal)
      ((Spec R).presheaf.stalk x)
    exact .of_ringEquiv e.toRingEquiv

/-- The arithmetic surface `𝔸¹_ℤ = Spec ℤ[T]` is a regular surface. -/
theorem isRegularSurface_affineLineInt : (Spec (.of ℤ[X])).IsRegularSurface where
  toIsRegular := isRegular_spec (.of ℤ[X])
  topologicalKrullDim_eq_two := by
    refine (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans ?_
    rw [Polynomial.ringKrullDim_of_isNoetherianRing,
      IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField]
    rfl

section Line

open CategoryTheory MvPolynomial Order

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The projective plane `ℙ²_ℚ = Proj ℚ[x₀, x₁, x₂]`. -/
noncomputable abbrev projectivePlane : Scheme.{0} := Proj (homogeneousSubmodule (Fin 3) ℚ)

theorem isHomogeneousElem_X (i : Fin 3) :
    SetLike.IsHomogeneousElem (homogeneousSubmodule (Fin 3) ℚ) (X i : MvPolynomial (Fin 3) ℚ) :=
  ⟨1, (mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X ℚ i)⟩

theorem X_zero_mem_irrelevant :
    (X 0 : MvPolynomial (Fin 3) ℚ) ∈ HomogeneousIdeal.irrelevant (homogeneousSubmodule (Fin 3) ℚ) :=
  HomogeneousIdeal.mem_irrelevant_of_mem _ Nat.one_pos
    ((mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X ℚ 0))

theorem not_X_two_dvd_X {i : Fin 3} (hi : i ≠ 2) : ¬ (X 2 : MvPolynomial (Fin 3) ℚ) ∣ X i := by
  intro h
  have := map_dvd (MvPolynomial.eval fun j : Fin 3 ↦ if j = 2 then (0 : ℚ) else 1) h
  simp [hi] at this

theorem not_X_two_dvd_X_zero : ¬ (X 2 : MvPolynomial (Fin 3) ℚ) ∣ X 0 :=
  not_X_two_dvd_X (by decide)

/-- The homogeneous prime `(x₂)` of `ℚ[x₀, x₁, x₂]`. -/
noncomputable def lineHomogeneousIdeal : HomogeneousIdeal (homogeneousSubmodule (Fin 3) ℚ) :=
  ⟨Ideal.span {X 2}, Ideal.homogeneous_span _ _ fun x hx ↦ by
    rw [Set.mem_singleton_iff.mp hx]; exact isHomogeneousElem_X 2⟩

/-- The generic point of the line `V(x₂)`: the homogeneous prime `(x₂)`. -/
noncomputable def linePoint : ProjectiveSpectrum (homogeneousSubmodule (Fin 3) ℚ) where
  asHomogeneousIdeal := lineHomogeneousIdeal
  isPrime := (Ideal.span_singleton_prime (X_ne_zero 2)).mpr X_prime
  not_irrelevant_le h :=
    not_X_two_dvd_X_zero (Ideal.mem_span_singleton.mp (h X_zero_mem_irrelevant))

/-- The generic point of `ℙ²_ℚ`: the homogeneous prime `(0)`. -/
noncomputable def planeGenericPoint : ProjectiveSpectrum (homogeneousSubmodule (Fin 3) ℚ) where
  asHomogeneousIdeal := ⊥
  isPrime := Ideal.isPrime_bot
  not_irrelevant_le h := X_ne_zero (R := ℚ) (0 : Fin 3) (Ideal.mem_bot.mp (h X_zero_mem_irrelevant))

/-- A prime of `ℚ[x₀, x₁, x₂]` inside `(x₂)` and not containing `x₂` is `(0)`. -/
theorem eq_bot_of_le_span_X_two {P : Ideal (MvPolynomial (Fin 3) ℚ)} (hP : P.IsPrime)
    (hle : P ≤ Ideal.span {X 2}) (hX : X 2 ∉ P) : P = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  induction hn : f.totalDegree using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp (hle hf)
    have hg : g ∈ P := (hP.mem_or_mem hf).resolve_left hX
    rw [Ideal.mem_bot]
    by_contra h0
    have hg0 : g ≠ 0 := by rintro rfl; exact h0 (mul_zero _)
    have hdeg := totalDegree_mul_of_isDomain (X_ne_zero (R := ℚ) (2 : Fin 3)) hg0
    rw [totalDegree_X] at hdeg
    exact hg0 (Ideal.mem_bot.mp (ih g.totalDegree (by omega) hg rfl))

/-- In the order of homogeneous primes, `(x₂)` has height one. -/
theorem height_linePoint : height linePoint = 1 := by
  refine le_antisymm ?_ ?_
  · rw [← Nat.cast_one, height_le_coe_iff]
    intro y hy
    have hbot : y.asHomogeneousIdeal.toIdeal = ⊥ := by
      refine eq_bot_of_le_span_X_two y.isPrime hy.le fun hX ↦ hy.not_ge ?_
      change Ideal.span {X 2} ≤ y.asHomogeneousIdeal.toIdeal
      exact (Ideal.span_singleton_le_iff_mem _).mpr hX
    have : IsMin y := fun z hz ↦ by
      change y.asHomogeneousIdeal.toIdeal ≤ z.asHomogeneousIdeal.toIdeal
      rw [hbot]; exact bot_le
    rw [height_eq_zero.mpr this]
    exact Nat.cast_lt.mpr Nat.one_pos
  · rw [Order.one_le_iff_ne_zero, Ne, height_eq_zero, not_isMin_iff]
    refine ⟨planeGenericPoint, lt_of_le_of_ne ?_ fun h ↦ ?_⟩
    · change (⊥ : _root_.Ideal _) ≤ _
      exact bot_le
    · have h' := congrArg (fun p : ProjectiveSpectrum _ ↦ p.asHomogeneousIdeal.toIdeal) h
      change (⊥ : _root_.Ideal _) = Ideal.span {X 2} at h'
      exact X_ne_zero (R := ℚ) (2 : Fin 3)
        (Ideal.mem_bot.mp (h' ▸ Ideal.mem_span_singleton_self _))

/-- The points of `ℙ²_ℚ`, ordered by generalisation, are the homogeneous primes in reverse. -/
def projectivePlaneOrderIso :
    projectivePlaneᵒᵈ ≃o ProjectiveSpectrum (homogeneousSubmodule (Fin 3) ℚ) where
  toEquiv := OrderDual.ofDual
  map_rel_iff' := fun {_ _} ↦ (ProjectiveSpectrum.le_iff_mem_closure _ _ _).trans
    (specializes_iff_mem_closure.symm.trans Scheme.le_iff_specializes.symm)

/-- The generic point `(x₂)` of the line, as a point of the scheme `ℙ²_ℚ`. -/
noncomputable abbrev lineGenericPoint : projectivePlane := linePoint

/-- The generic point `(x₂)` of the line has codimension one in `ℙ²_ℚ`. -/
theorem coheight_lineGenericPoint : coheight lineGenericPoint = 1 :=
  (height_orderIso projectivePlaneOrderIso (OrderDual.toDual linePoint)).symm.trans height_linePoint

/-- The line `V(x₂) ⊆ ℙ²_ℚ`: the closure of its generic point `(x₂)`. -/
noncomputable def lineClosed : TopologicalSpace.Closeds projectivePlane :=
  ⟨closure {lineGenericPoint}, isClosed_closure⟩

/-- The ideal sheaf of the reduced line `V(x₂) ⊆ ℙ²_ℚ`. -/
noncomputable abbrev lineIdealSheaf : projectivePlane.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal lineClosed

/-- The evaluation at `[1 : 0 : 0]`. -/
noncomputable abbrev evalPointOne : MvPolynomial (Fin 3) ℚ →+* ℚ :=
  MvPolynomial.eval fun i : Fin 3 ↦ if i = 0 then (1 : ℚ) else 0

/-- The closed point `[1 : 0 : 0]` of `ℙ²_ℚ`: the homogeneous core of the kernel of
`evalPointOne`. -/
noncomputable def pointOne : ProjectiveSpectrum (homogeneousSubmodule (Fin 3) ℚ) where
  asHomogeneousIdeal := (RingHom.ker evalPointOne).homogeneousCore _
  isPrime := (RingHom.ker_isPrime evalPointOne).homogeneousCore
  not_irrelevant_le h := by
    have := Ideal.toIdeal_homogeneousCore_le _ _ (h X_zero_mem_irrelevant)
    simp [RingHom.mem_ker] at this

theorem X_mem_pointOne {i : Fin 3} (hi : i ≠ 0) :
    (X i : MvPolynomial (Fin 3) ℚ) ∈ pointOne.asHomogeneousIdeal :=
  Ideal.mem_homogeneousCore_of_homogeneous_of_mem (isHomogeneousElem_X i)
    (by simp [RingHom.mem_ker, hi])

/-- Non-degeneracy: the line `V(x₂)` is not a point; it also contains `[1 : 0 : 0]`, a
specialisation of its generic point `(x₂)` other than `(x₂)` itself. -/
theorem exists_mem_lineClosed_ne : ∃ y ∈ lineClosed, y ≠ lineGenericPoint := by
  refine ⟨(pointOne : projectivePlane), ?_, fun h ↦ ?_⟩
  · change pointOne ∈ closure ({linePoint} : Set (ProjectiveSpectrum _))
    rw [← ProjectiveSpectrum.le_iff_mem_closure]
    change Ideal.span {X 2} ≤ pointOne.asHomogeneousIdeal.toIdeal
    exact (Ideal.span_singleton_le_iff_mem _).mpr (X_mem_pointOne (by decide))
  · have h1 := X_mem_pointOne (i := 1) (by decide)
    have h' : pointOne = linePoint := h
    rw [h'] at h1
    exact not_X_two_dvd_X (i := 1) (by decide) (Ideal.mem_span_singleton.mp h1)

theorem range_lineIdealSheaf_subschemeι :
    Set.range lineIdealSheaf.subschemeι = closure {lineGenericPoint} := by
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.coe_support_vanishingIdeal]
  rfl

instance : IrreducibleSpace lineIdealSheaf.subscheme := by
  have hirr : IsIrreducible (Set.range lineIdealSheaf.subschemeι) := by
    rw [range_lineIdealSheaf_subschemeι]
    exact isIrreducible_singleton.closure
  have := Subtype.irreducibleSpace hirr
  exact (Homeomorph.irreducibleSpace_iff
    (Scheme.Hom.isEmbedding lineIdealSheaf.subschemeι).toHomeomorph).mpr this

instance : IsReduced lineIdealSheaf.subscheme := by
  have (U : projectivePlane.affineOpens) :
      _root_.IsReduced (Γ(projectivePlane, U) ⧸ lineIdealSheaf.ideal U) := by
    rw [← Ideal.isRadical_iff_quotient_reduced, Scheme.IdealSheafData.vanishingIdeal_ideal]
    exact PrimeSpectrum.isRadical_vanishingIdeal _
  have (U : projectivePlane.affineOpens) :
      IsReduced (lineIdealSheaf.subschemeCover.openCover.X U) :=
    inferInstanceAs (IsReduced (Spec (.of (Γ(projectivePlane, U) ⧸ lineIdealSheaf.ideal U))))
  exact @IsReduced.of_openCover _ lineIdealSheaf.subschemeCover.openCover this

instance : IsIntegral lineIdealSheaf.subscheme :=
  isIntegral_of_irreducibleSpace_of_isReduced _

/-- The inclusion of the line sends its generic point to `(x₂)`. -/
theorem subschemeι_genericPoint_line :
    lineIdealSheaf.subschemeι (genericPoint lineIdealSheaf.subscheme) = lineGenericPoint := by
  have h := (genericPoint_spec lineIdealSheaf.subscheme).image
    lineIdealSheaf.subschemeι.continuous
  rw [Set.image_univ, range_lineIdealSheaf_subschemeι, closure_closure] at h
  exact h.eq isGenericPoint_closure

theorem algebraMap_gradeZero_bijective :
    Function.Bijective (algebraMap ℚ (homogeneousSubmodule (Fin 3) ℚ 0)) := by
  refine ⟨fun x y hxy ↦ ?_, fun p ↦ ?_⟩
  · have := congrArg Subtype.val hxy
    simp only [SetLike.GradeZero.coe_algebraMap, MvPolynomial.algebraMap_eq] at this
    exact MvPolynomial.C_injective _ _ this
  · have hp : p.1.IsHomogeneous 0 := (mem_homogeneousSubmodule 0 p.1).mp p.2
    refine ⟨coeff 0 p.1, Subtype.ext ?_⟩
    simp only [SetLike.GradeZero.coe_algebraMap, MvPolynomial.algebraMap_eq]
    by_cases h0 : p.1 = 0
    · rw [h0]; simp
    · exact (totalDegree_eq_zero_iff_eq_C.mp (hp.totalDegree h0)).symm

/-- The structure morphism `ℙ²_ℚ ⟶ Spec ℚ`. -/
noncomputable def projectivePlaneToSpec : projectivePlane ⟶ Spec (.of ℚ) :=
  Proj.toSpecZero (homogeneousSubmodule (Fin 3) ℚ) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℚ (homogeneousSubmodule (Fin 3) ℚ 0)))

instance : IsProper projectivePlaneToSpec := by
  have : IsScalarTower ℚ (homogeneousSubmodule (Fin 3) ℚ 0) (MvPolynomial (Fin 3) ℚ) :=
    IsScalarTower.of_algebraMap_eq (R := ℚ) (S := homogeneousSubmodule (Fin 3) ℚ 0)
      (A := MvPolynomial (Fin 3) ℚ) fun _ ↦ rfl
  have : Algebra.FiniteType (homogeneousSubmodule (Fin 3) ℚ 0) (MvPolynomial (Fin 3) ℚ) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℚ _ _
  have : IsIso (CommRingCat.ofHom (algebraMap ℚ (homogeneousSubmodule (Fin 3) ℚ 0))) :=
    (RingEquiv.ofBijective _ algebraMap_gradeZero_bijective).toCommRingCatIso.isIso_hom
  unfold projectivePlaneToSpec
  infer_instance

instance : IsLocallyNoetherian lineIdealSheaf.subscheme :=
  LocallyOfFiniteType.isLocallyNoetherian (lineIdealSheaf.subschemeι ≫ projectivePlaneToSpec)

/-- The line `V(x₂) ≅ ℙ¹_ℚ` in the projective plane `ℙ²_ℚ = Proj ℚ[x₀, x₁, x₂]`, with its
reduced induced structure, is a curve on `ℙ²_ℚ`: an integral closed subscheme whose generic
point `(x₂)` has codimension one, proper over `ℚ`. -/
noncomputable def curveOn_line : projectivePlane.CurveOn where
  ideal := lineIdealSheaf
  isIntegral := inferInstance
  isLocallyNoetherian := inferInstance
  coheight_eq_one := by rw [subschemeι_genericPoint_line]; exact coheight_lineGenericPoint
  exists_isProper := ⟨ℚ, inferInstance, lineIdealSheaf.subschemeι ≫ projectivePlaneToSpec,
    inferInstance⟩

end Line

end NT.Witnesses.AlgebraicGeometry.Surface.Basic
