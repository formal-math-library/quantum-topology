/-
The signed maps of the diagram of genus zero.
-/
import Canon.FloerApplications.ContactIndependence.ImageOrientation.Sanity
import Canon.FloerApplications.ContactIndependence.IntegralTriangleMap.Sanity
import Canon.Lemmas.FloerTheory.StripExamples.PointTransverse
import Canon.Published5.HolomorphicTriangle
import Canon.Lemmas.StatementNotions.SignedTriangleMap.SignedMaps

/-!
# Signed maps without circles

The diagram of genus zero of the three-sphere has no circles and one generator, and a step from it
to itself has one holomorphic triangle.  A top generator sits at level zero with the coefficient `1`
or `-1`, so the signed maps of the step are the identity of `ℤ` and its negative.

## Main results

* `StatementNotions.NoCircles.exists_isSignedUpperMap_iff`, `exists_isSignedLowerMap_iff`: these two
  maps are signed maps, and no others.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer FloerAnalysis FarFloer.ContactIndependence
open MeasureTheory (Lp)
open FarFloer.ContactIndependence.IntegralTriangleMapSanity
open PointOrientation (pointOrientation isNearlySymmetricPathFor_zeroDim emptyBorder)
open StabilisationExample (baseSphere base)
open Canon.Models.RiemannSphereOnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace StatementNotions.NoCircles

section Point

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {a b c a' b' : Fin 0 → Set S}

/-- With no circles every holomorphic triangle is regular. -/
theorem hasRegularTriangles_point
    (K : EndomorphismFamily 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0)) :
    Published5.HasRegularTriangles K (torus a) (torus b) (torus c) := by
  intro x y u hu
  refine ⟨hu, 0, fun _ => 0, contMDiff_const,
    fun _ v w _ => Subsingleton.elim (α := Fin 0 → ℂ) v w,
    fun p _ _ _ => ⟨0, fun z ξ _ _ => ?_, ?_⟩⟩
  · exact Filter.Eventually.of_forall fun z => Subsingleton.elim _ _
  · rintro ⟨f, hf⟩
    exact ⟨0, Subtype.ext (Lp.ext (Filter.Eventually.of_forall fun z => Subsingleton.elim _ _))⟩

/-- With no circles every system of orientations is the image of every other. -/
theorem isImageOrientation_point
    {𝒥 𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0))}
    {J J' : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0)}
    (o : CoherentOrientation 𝒥 (torus a) (torus b))
    (o' : CoherentOrientation 𝒥' (torus a') (torus b')) (hJ : J ∈ 𝒥) (hJ' : J' ∈ 𝒥') :
    IsImageOrientation (Diffeomorph.refl 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0) ∞) J J' o
      o' := by
  have h : ∀ a : Fin 0 → Set S, torus a = univ := fun a =>
    Subsingleton.eq_univ_of_nonempty ⟨_, (TopGeneratorSanity.origin a a).2.1⟩
  exact ImageOrientationSanity.isImageOrientation_point _ o o'
    ((image_id _).trans ((h a).trans (h a').symm)) ((image_id _).trans ((h b).trans (h b').symm))
    hJ hJ'

/-- With no circles a top generator is `[x, 0]` or `-[x, 0]`. -/
theorem exists_eq_single {B : Set S} {V : Set (SymmetricProductSpace S 0)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    {o : CoherentOrientation (nearlySymmetricFor V g) (torus a) (torus b)} {z : S}
    {J : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0)}
    {θ : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ ℤ} (h : IsIntegralTopGenerator a b z B o J θ) :
    ∃ k : ℤˣ, θ = Finsupp.single (TopGeneratorSanity.origin a b, ⟨0, self_mem_Iic⟩) (k : ℤ) := by
  rcases (isIntegralTopGenerator_point_iff a b z o h.1 θ).1 h with h | h
  · exact ⟨1, h⟩
  · exact ⟨-1, h.trans (Finsupp.single_neg _ (1 : ℤ)).symm⟩

end Point

variable (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier) (J : base.StructurePath)

/-- The diagram of genus zero has one generator in each structure. -/
theorem nonempty_unique_spinGenerators : Nonempty (Unique (base.spinGenerators s)) := by
  obtain ⟨x, hx⟩ : (base.spinGenerators s).Nonempty := by
    rw [SphereVectorField.subsingleton_vectorFieldClass.elim s SphereVertices.frameClass]
    exact SphereDiagram.spinGenerators_nonempty
  exact ⟨⟨⟨x, hx⟩⟩, fun _ => Subtype.ext (Subtype.ext (Subsingleton.elim
    (α := SymmetricProductSpace (OnePoint ℂ) 0) _ _))⟩

/-- A multiple of the identity of its group `ĤF` has one coefficient. -/
theorem hasCoefficients_smul_id (o : base.Orientations) (k : ℤ) :
    HasCoefficients (fun (_ _ : base.spinGenerators s) n => if n = 0 then k else 0)
      (k • (LinearMap.id : base.integralHomology o J .hat (base.spinGenerators s) →ₗ[ℤ[X]]
        base.integralHomology o J .hat (base.spinGenerators s))) := by
  obtain ⟨_⟩ := nonempty_unique_spinGenerators s
  rw [hasCoefficients_iff, ScalarMaps.levelMap_eq_smul _ k fun _ _ _ => rfl]
  exact ScalarMaps.inducesOnHomology_smul_id _

/-- The multiples of the identity of its group `ĤF` differ. -/
theorem smul_id_injective (o : base.Orientations) {k l : ℤ}
    (h : k • (LinearMap.id : base.integralHomology o J .hat (base.spinGenerators s) →ₗ[ℤ[X]]
      base.integralHomology o J .hat (base.spinGenerators s)) = l • LinearMap.id) : k = l := by
  obtain ⟨⟨⟨x⟩, -⟩⟩ := nonempty_unique_spinGenerators s
  have hd : levelDifferential (integralCoefficients o J (base.spinGenerators s))
      Flavour.hat.levels = 0 := by
    refine Finsupp.lhom_ext fun p r => ?_
    rw [levelDifferential, Finsupp.linearCombination_single]
    exact (congrArg (r • ·) (finsum_eq_zero_of_forall_eq_zero fun _ => Finsupp.single_eq_zero.2
      (ScalarMaps.count_eq_zero (S := OnePoint ℂ) _ _ _ _ _ _ _ _))).trans (smul_zero r)
  exact ScalarMaps.smul_id_injective hd (x, ⟨0, rfl⟩) h

/-- The multiples by units are the identity and its negative, and zero is none of them. -/
theorem forall_iff_and_not_zero {o : base.Orientations}
    {P : (base.integralHomology o J .hat (base.spinGenerators s) →ₗ[ℤ[X]]
      base.integralHomology o J .hat (base.spinGenerators s)) → Prop}
    (h : ∀ e, P e ↔ ∃ u : ℤˣ, e = (u : ℤ) • LinearMap.id) :
    (∀ e, P e ↔ e = LinearMap.id ∨ e = -LinearMap.id) ∧ ¬ P 0 := by
  refine ⟨fun e => (h e).trans ⟨?_, ?_⟩, fun h0 => ?_⟩
  · rintro ⟨u, rfl⟩
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨1, by simp⟩
    · exact ⟨-1, by simp⟩
  · obtain ⟨u, hu⟩ := (h 0).1 h0
    exact u.ne_zero (smul_id_injective s J o (hu.symm.trans (zero_smul ℤ _).symm))

variable {s J}

/-- Every signed map of a step of the upper circles is the identity or its negative. -/
theorem exists_eq_smul_id_of_isSignedUpperMap
    {σ : UpperTriangleStep (X := baseSphere) .hat s base J base J} {o : base.Orientations}
    {e : base.integralHomology o J .hat (base.spinGenerators s) →ₗ[ℤ[X]]
      base.integralHomology o J .hat (base.spinGenerators s)} (h : IsSignedUpperMap σ o o e) :
    ∃ u : ℤˣ, e = (u : ℤ) • LinearMap.id := by
  have : Subsingleton base.SymProduct :=
    inferInstanceAs (Subsingleton (SymmetricProductSpace (OnePoint ℂ) 0))
  obtain ⟨J₂, oβ, oγ, θ, τ, K, F, hθ, hK, -, hF, -, he⟩ := h
  obtain ⟨k, hθ⟩ := exists_eq_single hθ
  obtain ⟨ψ, r, hs, hn⟩ := IntegralTriangleMapSanity.exists_levelCount_eq _ τ base.basepoint hK
    (TopGeneratorSanity.origin _ _) (TopGeneratorSanity.origin _ _) (TopGeneratorSanity.origin _ _)
  obtain ⟨d, hd⟩ : ∃ d : ℤˣ, τ.sign ψ K r emptyBorder = (d : ℤ) :=
    hs.elim (fun e => ⟨1, e⟩) fun e => ⟨-1, e⟩
  refine ⟨k * d, InducesOnHomology.unique (hasCoefficients_iff.1 he) (hasCoefficients_iff.1 ?_)⟩
  refine (congrArg (fun F => HasCoefficients F _)
    (funext fun x => funext fun y => funext fun n => ?_)).mpr (hasCoefficients_smul_id s J o _)
  obtain ⟨x, hx⟩ := x
  obtain rfl : x = TopGeneratorSanity.origin _ _ := TopGeneratorSanity.eq_origin _ _ x
  refine (finsum_eq_single _ (TopGeneratorSanity.origin _ _)
    fun v hv => absurd (Subtype.ext (Subsingleton.elim (α := base.SymProduct) _ _)) hv).trans ?_
  rw [if_pos ((Subsingleton.elim (α := base.SymProduct) (F _) y.1.1) ▸ hF _), hθ]
  refine (congrArg _ (Finsupp.sum_single_index (zero_mul _))).trans ?_
  refine (congrArg (fun c : ℤ => _ * ((k : ℤ) * c)) (hn _)).trans ((one_mul _).trans ?_)
  rw [add_zero, hd, mul_ite, mul_zero, Units.val_mul]

/-- **The signed maps of a step of the upper circles** from the diagram of genus zero to itself are
the identity and its negative, and zero is none. -/
theorem exists_isSignedUpperMap_iff (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier)
    (J : base.StructurePath) :
    ∃ (σ : UpperTriangleStep (X := baseSphere) .hat s base J base J) (o : base.Orientations),
      (∀ e, IsSignedUpperMap σ o o e ↔ e = LinearMap.id ∨ e = -LinearMap.id) ∧
        ¬ IsSignedUpperMap σ o o 0 := by
  obtain ⟨σ, -⟩ := TriangleStepSanity.exists_upper_isMap_id .hat s J
  have : Subsingleton base.SymProduct :=
    inferInstanceAs (Subsingleton (SymmetricProductSpace (OnePoint ℂ) 0))
  obtain ⟨F, h₁, h₂, -⟩ := σ.exists_isNearlySymmetric
  obtain ⟨⟨K, hK₁⟩, -⟩ := GenusZeroTriangles.holdsForGenericTriangleFamily (P := fun _ => True)
    h₁ h₂ J J σ.output (fun _ => trivial) 1 le_rfl
  have hK : K ∈ triangleFamilies (range ∘ base.lower) (range ∘ base.upper) (range ∘ σ.third)
      σ.marked σ.nearDiagonal σ.metric J J σ.output := ⟨1, hK₁⟩
  have hJ : ∀ J, J ∈ nearlySymmetricFor σ.nearDiagonal σ.metric :=
    isNearlySymmetricPathFor_zeroDim (d := base.genus + 1 - 1) rfl _ _ _
  have hc : ∀ x y : base.SymProduct, Carries σ.surfaceEquiv x y := fun x y =>
    ⟨fun k => k.elim0, Equiv.refl _, Subsingleton.elim (α := base.SymProduct) _ _,
      Subsingleton.elim (α := base.SymProduct) _ _⟩
  refine ⟨σ, pointOrientation (X := ↥(SymmetricProductSpace (OnePoint ℂ) 0)) _ _ _,
    forall_iff_and_not_zero s J fun e => ⟨exists_eq_smul_id_of_isSignedUpperMap, ?_⟩⟩
  rintro ⟨u, rfl⟩
  refine ⟨J, pointOrientation (X := ↥(SymmetricProductSpace (OnePoint ℂ) 0)) _ _ _,
    pointOrientation (X := ↥(SymmetricProductSpace (OnePoint ℂ) 0)) _ _ _,
    Finsupp.single (TopGeneratorSanity.origin _ _, ⟨0, self_mem_Iic⟩) 1,
    pointTriangles ∅ u, K, .refl ..,
    (isIntegralTopGenerator_point_iff _ _ _ _ (isRegular_point _ _ ⟨F, h₂⟩ J) _).2 (Or.inl rfl), hK,
    hasRegularTriangles_point K, fun x => hc x _, ?_, ?_⟩
  · exact isImageOrientation_point _ _ (hJ _)
      (isNearlySymmetricPathFor_zeroDim (d := base.genus + 1 - 1) rfl _ _ _ J)
  refine (congrArg (fun F => HasCoefficients F _)
    (funext fun x => funext fun y => funext fun n => ?_)).mpr (hasCoefficients_smul_id s J _ _)
  refine (middleCoefficient_point ∅ u _ 1 _ _ n base.basepoint hK _ 1 x.1
    (TopGeneratorSanity.origin _ _) (hc _ _)).trans ?_
  simp

/-- Every signed map of a step of the lower circles is the identity or its negative. -/
theorem exists_eq_smul_id_of_isSignedLowerMap
    {σ : LowerTriangleStep (X := baseSphere) .hat s base J base J} {o : base.Orientations}
    {e : base.integralHomology o J .hat (base.spinGenerators s) →ₗ[ℤ[X]]
      base.integralHomology o J .hat (base.spinGenerators s)} (h : IsSignedLowerMap σ o o e) :
    ∃ u : ℤˣ, e = (u : ℤ) • LinearMap.id := by
  have : Subsingleton base.SymProduct :=
    inferInstanceAs (Subsingleton (SymmetricProductSpace (OnePoint ℂ) 0))
  obtain ⟨J₂, oα, oγ, θ, τ, K, F, hθ, hK, -, hF, -, he⟩ := h
  obtain ⟨k, hθ⟩ := exists_eq_single hθ
  obtain ⟨ψ, r, hs, hn⟩ := IntegralTriangleMapSanity.exists_levelCount_eq _ τ base.basepoint hK
    (TopGeneratorSanity.origin _ _) (TopGeneratorSanity.origin _ _) (TopGeneratorSanity.origin _ _)
  obtain ⟨d, hd⟩ : ∃ d : ℤˣ, τ.sign ψ K r emptyBorder = (d : ℤ) :=
    hs.elim (fun e => ⟨1, e⟩) fun e => ⟨-1, e⟩
  refine ⟨k * d, InducesOnHomology.unique (hasCoefficients_iff.1 he) (hasCoefficients_iff.1 ?_)⟩
  refine (congrArg (fun F => HasCoefficients F _)
    (funext fun x => funext fun y => funext fun n => ?_)).mpr (hasCoefficients_smul_id s J o _)
  obtain ⟨x, hx⟩ := x
  obtain rfl : x = TopGeneratorSanity.origin _ _ := TopGeneratorSanity.eq_origin _ _ x
  refine (finsum_eq_single _ (TopGeneratorSanity.origin _ _)
    fun v hv => absurd (Subtype.ext (Subsingleton.elim (α := base.SymProduct) _ _)) hv).trans ?_
  rw [if_pos ((Subsingleton.elim (α := base.SymProduct) (F _) y.1.1) ▸ hF _)]
  refine (congrArg (fun t => _ * Finsupp.sum t _) hθ).trans ?_
  refine (congrArg _ (Finsupp.sum_single_index (zero_mul _))).trans ?_
  refine (congrArg (fun c : ℤ => _ * ((k : ℤ) * c)) (hn _)).trans ((one_mul _).trans ?_)
  rw [add_zero, hd, mul_ite, mul_zero, Units.val_mul]

/-- **The signed maps of a step of the lower circles** from the diagram of genus zero to itself are
the identity and its negative, and zero is none. -/
theorem exists_isSignedLowerMap_iff (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier)
    (J : base.StructurePath) :
    ∃ (σ : LowerTriangleStep (X := baseSphere) .hat s base J base J) (o : base.Orientations),
      (∀ e, IsSignedLowerMap σ o o e ↔ e = LinearMap.id ∨ e = -LinearMap.id) ∧
        ¬ IsSignedLowerMap σ o o 0 := by
  obtain ⟨σ, -⟩ := TriangleStepSanity.exists_lower_isMap_id .hat s J
  have : Subsingleton base.SymProduct :=
    inferInstanceAs (Subsingleton (SymmetricProductSpace (OnePoint ℂ) 0))
  obtain ⟨F, h₁, -, h₃⟩ := σ.exists_isNearlySymmetric
  obtain ⟨⟨K, hK₁⟩, -⟩ := GenusZeroTriangles.holdsForGenericTriangleFamily (P := fun _ => True)
    h₃ h₁ J J σ.output (fun _ => trivial) 1 le_rfl
  have hK : K ∈ triangleFamilies (range ∘ σ.third) (range ∘ base.lower) (range ∘ base.upper)
      σ.marked σ.nearDiagonal σ.metric J J σ.output := ⟨1, hK₁⟩
  have hJ : ∀ J, J ∈ nearlySymmetricFor σ.nearDiagonal σ.metric :=
    isNearlySymmetricPathFor_zeroDim (d := base.genus + 1 - 1) rfl _ _ _
  have hc : ∀ x y : base.SymProduct, Carries σ.surfaceEquiv x y := fun x y =>
    ⟨fun k => k.elim0, Equiv.refl _, Subsingleton.elim (α := base.SymProduct) _ _,
      Subsingleton.elim (α := base.SymProduct) _ _⟩
  refine ⟨σ, pointOrientation (X := ↥(SymmetricProductSpace (OnePoint ℂ) 0)) _ _ _,
    forall_iff_and_not_zero s J fun e => ⟨exists_eq_smul_id_of_isSignedLowerMap, ?_⟩⟩
  rintro ⟨u, rfl⟩
  refine ⟨J, pointOrientation (X := ↥(SymmetricProductSpace (OnePoint ℂ) 0)) _ _ _,
    pointOrientation (X := ↥(SymmetricProductSpace (OnePoint ℂ) 0)) _ _ _,
    Finsupp.single (TopGeneratorSanity.origin _ _, ⟨0, self_mem_Iic⟩) 1,
    pointTriangles _ u, K, .refl ..,
    (isIntegralTopGenerator_point_iff _ _ _ _ (isRegular_point _ _ ⟨F, h₃⟩ J) _).2 (Or.inl rfl), hK,
    hasRegularTriangles_point K, fun x => hc x _, ?_, ?_⟩
  · exact isImageOrientation_point _ _ (hJ _)
      (isNearlySymmetricPathFor_zeroDim (d := base.genus + 1 - 1) rfl _ _ _ J)
  refine (congrArg (fun F => HasCoefficients F _)
    (funext fun x => funext fun y => funext fun n => ?_)).mpr (hasCoefficients_smul_id s J _ _)
  refine (firstCoefficient_point _ u _ 1 _ _ n base.basepoint hK _ 1 x.1
    (TopGeneratorSanity.origin _ _) (hc _ _)).trans ?_
  simp

end StatementNotions.NoCircles

end
