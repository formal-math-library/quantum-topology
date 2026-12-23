/-
The finger moves of the two circles of the standard torus as steps of the triangle maps.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.Lemmas.FloerTheory.TriangleStepTests.FingerTriples
import Canon.Lemmas.FloerTheory.TriangleStepTests.Witnesses.FingerTopGenerator
import Canon.Lemmas.FloerAnalysis.Naturality.SphereVertices
import Canon.Lemmas.FloerAnalysis.SpinClass.JoinedGenerators
import Canon.Lemmas.FloerAnalysis.SpinClass.SphereVectorField
import Canon.Lemmas.FloerAnalysis.TripleDiagram.SpherePairing
import Canon.Lemmas.HeegaardFloer.SpinClassPushforward
import Canon.Models.FloerAnalysis.CliffordSpinClass

/-!
# Steps of the finger moves in genus one

On the standard torus of the three-sphere the longitude `x = π` is moved to the finger
`x = π + cos y`, and the meridian `y = π` to `y = π + cos x`.  These are an upper and a lower step
between the standard diagram and the one with the moved circle.

## Main definitions

* `FloerAnalysis.FingerSteps.upperStep`, `FloerAnalysis.FingerSteps.lowerStep`: the two steps.
* `FloerAnalysis.FingerSteps.upperSource`, `upperTarget`, `upperTheta`: the generators of the two
  diagrams and the crossing of the longitude and the finger that is their top generator; likewise
  for the lower circle.
-/

open scoped Manifold ContDiff Real
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis

namespace FingerSteps

open CliffordFinger TorusSphereMaps FloerTheory.CliffordMoves StabilisationExample

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The finger move of the upper circle as a *step* from the standard diagram, for paths that are
nearly symmetric for its data. -/
def upperStep (f : Flavour) (s : baseSphere.SpinClass) {J K : upperBase.StructurePath}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk upperData.nearDiagonal
      upperData.metric J)
    (hK : IsNearlySymmetricPathFor SymmetricProductSpace.mk upperData.nearDiagonal
      upperData.metric K) :
    UpperTriangleStep (X := baseSphere) f s upperBase J upperImage K where
  toTripleData := upperData
  surfaceEquiv := Homeomorph.refl _
  holomorphic := ⟨mdifferentiable_id, mdifferentiable_id⟩
  bodies_eq := ⟨rfl, rfl⟩
  inclusion_eq := ⟨rfl, rfl⟩
  lower_eq := ranges_upperImage.1
  upper_eq := ranges_upperImage.2
  isEquivalent := Relation.ReflTransGen.single (Or.inl isotopy_finger)
  isAdmissible := ⟨upperVector, fun _ _ _ h => (eq_zero_of_hasChernPairing_sphere h).symm,
    fun _ _ _ h => (eq_zero_of_hasChernPairing_sphere h).symm, fun _ _ => rfl,
    (isTriangleAdmissibleFor_vectors f).1⟩
  output := K
  intertwines := intertwines_id K
  isNearlySymmetric := ⟨hJ, hK⟩

/-- The finger move of the lower circle as a *step* from the standard diagram, for paths that are
nearly symmetric for its data. -/
def lowerStep (f : Flavour) (s : baseSphere.SpinClass) {J K : lowerBase.StructurePath}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk lowerData.nearDiagonal
      lowerData.metric J)
    (hK : IsNearlySymmetricPathFor SymmetricProductSpace.mk lowerData.nearDiagonal
      lowerData.metric K) :
    LowerTriangleStep (X := baseSphere) f s lowerBase J lowerImage K where
  toTripleData := lowerData
  surfaceEquiv := Homeomorph.refl _
  holomorphic := ⟨mdifferentiable_id, mdifferentiable_id⟩
  bodies_eq := ⟨rfl, rfl⟩
  inclusion_eq := ⟨rfl, rfl⟩
  lower_eq := ranges_lowerImage.1
  upper_eq := ranges_lowerImage.2
  isEquivalent := Relation.ReflTransGen.single (Or.inl isotopy_finger')
  isAdmissible := ⟨lowerVector, fun _ _ _ h => (eq_zero_of_hasChernPairing_sphere h).symm,
    fun _ _ _ h => (eq_zero_of_hasChernPairing_sphere h).symm, fun _ _ => rfl,
    (isTriangleAdmissibleFor_vectors f).2⟩
  output := K
  intertwines := intertwines_id K
  isNearlySymmetric := ⟨hJ, hK⟩

/-! ### Generators and corners -/

open FloerTheory.FingerTriangle IsGeneratorSpinClass

/-- The standard circles on the torus have a compatible field. -/
theorem exists_compatibleField_standard :
    ∃ w, IsCompatibleField lowerTorus upperTorus (fun i => torusEmbed ∘ lowerCircle i)
      (fun i => torusEmbed ∘ upperCircle i) w := by
  obtain ⟨w, hw, -⟩ := CliffordGradient.isGeneratorSpinClass_of_coe
    (α := fun i => torusEmbed ∘ lowerCircle i) (β := fun i => torusEmbed ∘ upperCircle i)
    (z := torusEmbed point)
    (x := fun _ => torusEmbed (AngleTorus.mk (Circle.exp π) (Circle.exp π)))
    (fun u => by
      show (torusEmbed (AngleTorus.mk u (Circle.exp π)) : EuclideanSpace ℝ (Fin 4)) = _
      rw [coe_torusEmbed]
      simp [Circle.coe_exp, neg_div])
    (fun u => by
      show (torusEmbed (AngleTorus.mk (Circle.exp π) u) : EuclideanSpace ℝ (Fin 4)) = _
      rw [coe_torusEmbed]
      simp [Circle.coe_exp, neg_div])
    (by
      show (torusEmbed (AngleTorus.mk 1 (Circle.exp (-(π / 2)))) : EuclideanSpace ℝ (Fin 4)) = _
      rw [coe_torusEmbed]
      simp [Circle.coe_exp, neg_div])
    (by rw [coe_torusEmbed]; simp [Circle.coe_exp, neg_div]) SphereVertices.frameClass
  exact ⟨w, hw⟩

/-- So have their images under a twist of the torus that extends to the sphere. -/
theorem exists_compatibleField_twist
    (Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hT : Φ '' lowerTorus = lowerTorus ∧ Φ '' upperTorus = upperTorus)
    (τ : AngleTorus → AngleTorus) (hτ : ⇑Φ ∘ torusEmbed = torusEmbed ∘ τ) :
    ∃ w, IsCompatibleField lowerTorus upperTorus (fun i => torusEmbed ∘ (τ ∘ lowerCircle i))
      (fun i => torusEmbed ∘ (τ ∘ upperCircle i)) w := by
  obtain ⟨w, hw⟩ := exists_compatibleField_standard
  have h := isCompatibleField_pushField Φ hw
  have e : ∀ c : Circle → AngleTorus, ⇑Φ ∘ (torusEmbed ∘ c) = torusEmbed ∘ (τ ∘ c) := fun c =>
    congrArg (fun k => k ∘ c) hτ
  simp only [e, hT.1, hT.2] at h
  exact ⟨_, h⟩

/-- On the sphere each generator of a diagram with a compatible field has every class. -/
theorem mem_spinGenerators {D : AnalyticDiagram baseSphere.orientation}
    (hw : ∃ w, IsCompatibleField D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) w)
    (s : Manifold.VectorFieldClass (𝓡 3) baseSphere.carrier)
    (x : D.Generator) : x ∈ D.spinGenerators s := by
  obtain ⟨w, hw⟩ := hw
  obtain ⟨t, ht⟩ := SpinClass.exists_mem_spinGenerators D hw x
  exact SphereVectorField.subsingleton_vectorFieldClass.elim t s ▸ ht

/-- A point of the torus on a circle is a point of the torus of that circle in the first symmetric
product. -/
theorem single_mem_torus {γ : Fin (1 + 1 - 1) → Circle → AngleTorus} {q : AngleTorus}
    (hq : q ∈ range (γ 0)) : single q ∈ torus (range ∘ γ) :=
  ⟨fun _ => q, fun k => by rwa [Subsingleton.elim (α := Fin 1) k 0], rfl⟩

/-- The circles of the twisted diagrams that are not fingers are the standard ones. -/
theorem range_twist_standard :
    range (torusTwist ∘ lowerCircle 0) = range (lowerCircle 0) ∧
      range (torusTwist' ∘ upperCircle 0) = range (upperCircle 0) := by
  have hone : ∀ γ : Fin (1 + 1 - 1) → Circle → AngleTorus, Manifold3.circleSet γ = range (γ 0) :=
    fun γ => Subset.antisymm (iUnion_subset fun i => by rw [Subsingleton.elim (α := Fin 1) i 0])
      (subset_iUnion (fun i => range (γ i)) 0)
  have h := circleSet_torusTwist_lower
  have h' := circleSet_torusTwist'_upper
  rw [hone] at h h'
  exact ⟨range_comp _ _ ▸ h, range_comp _ _ ▸ h'⟩

/-- The crossing of the standard circles, the generator of the standard diagram. -/
def upperSource (s : baseSphere.SpinClass) : upperBase.spinGenerators s :=
  ⟨⟨xCorner, single_mem_torus ⟨Circle.exp π, rfl⟩, single_mem_torus ⟨Circle.exp π, rfl⟩⟩,
    mem_spinGenerators (D := upperBase) exists_compatibleField_standard s _⟩

/-- The crossing of the lower circle and the finger: the generator after the move. -/
def upperTarget (s : baseSphere.SpinClass) : upperImage.spinGenerators s :=
  ⟨⟨vCorner, single_mem_torus (γ := fun i => torusTwist ∘ lowerCircle i)
      (range_twist_standard.1 ▸ ⟨Circle.exp (π - 1), rfl⟩),
    single_mem_torus (γ := fun i => torusTwist ∘ upperCircle i) (by
      rw [← finger_eq]
      refine ⟨Circle.exp π, ?_⟩
      show AngleTorus.mk (Circle.exp (fingerHeight 1 _)) _ = _
      rw [fingerHeight, one_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi,
        ← sub_eq_add_neg])⟩,
    mem_spinGenerators (D := upperImage) (exists_compatibleField_twist sphereTwist
      (image_torus _ fun x => (sq_add_sq_sphereTwist x).1) torusTwist sphereTwist_comp) s _⟩

/-- The crossing of the upper circle and the finger from which the triangles start. -/
def upperTheta : ↥(torus (range ∘ upperBase.upper) ∩ torus (range ∘ upperData.third)) :=
  ⟨thetaCorner, single_mem_torus ⟨Circle.exp (π / 2), rfl⟩,
    single_mem_torus ⟨Circle.exp (π / 2), by
      show AngleTorus.mk (Circle.exp (fingerHeight 1 _)) _ = _
      rw [fingerHeight, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two,
        mul_zero, add_zero]⟩⟩

/-- The crossing of the standard circles, as the generator of the diagram pointed for the move of
the lower circle. -/
def lowerSource (s : baseSphere.SpinClass) : lowerBase.spinGenerators s :=
  ⟨⟨xCorner, single_mem_torus ⟨Circle.exp π, rfl⟩, single_mem_torus ⟨Circle.exp π, rfl⟩⟩,
    mem_spinGenerators (D := lowerBase) exists_compatibleField_standard s _⟩

/-- The crossing of the finger of the lower circle and the upper circle, the generator of the
diagram with that finger. -/
def lowerTarget (s : baseSphere.SpinClass) : lowerImage.spinGenerators s :=
  ⟨⟨lowerVCorner, single_mem_torus (γ := fun i => torusTwist' ∘ lowerCircle i) (by
      rw [← finger'_eq]
      refine ⟨Circle.exp π, ?_⟩
      show swap (AngleTorus.mk (Circle.exp (fingerHeight 1 _)) _) = _
      rw [fingerHeight, one_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi,
        ← sub_eq_add_neg]
      rfl),
    single_mem_torus (γ := fun i => torusTwist' ∘ upperCircle i)
      (range_twist_standard.2 ▸ ⟨Circle.exp (π - 1), rfl⟩)⟩,
    mem_spinGenerators (D := lowerImage) (exists_compatibleField_twist sphereTwist'
      (image_torus _ fun x => (sq_add_sq_sphereTwist x).2) torusTwist' sphereTwist'_comp) s _⟩

/-- The crossing of the finger and the lower circle from which the triangles start. -/
def lowerTheta : ↥(torus (range ∘ lowerData.third) ∩ torus (range ∘ lowerBase.lower)) :=
  ⟨lowerThetaCorner, single_mem_torus ⟨Circle.exp (π / 2), by
      show swap (AngleTorus.mk (Circle.exp (fingerHeight 1 _)) _) = _
      rw [fingerHeight, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_two,
        mul_zero, add_zero]
      rfl⟩, single_mem_torus ⟨Circle.exp (π / 2), rfl⟩⟩

/-! ### The generators are unique -/

/-- The standard circles cross once. -/
theorem eq_xCorner {p : SymmetricProductSpace AngleTorus 1}
    (hp : p ∈ torus (range ∘ lowerCircle) ∩ torus (range ∘ upperCircle)) : p = xCorner := by
  obtain ⟨a, ha⟩ := (mem_torus_iff _ _).1 hp.1
  obtain ⟨b, hb⟩ := (mem_torus_iff _ _).1 hp.2
  rw [← single_coord p, xCorner]
  refine congrArg single (Prod.ext ?_ ?_)
  · exact (congrArg (fun q : AngleTorus => q.1) hb).symm
  · exact (congrArg (fun q : AngleTorus => q.2) ha).symm

/-- The standard diagram has one generator. -/
theorem eq_upperSource {s : baseSphere.SpinClass} (x : upperBase.spinGenerators s) :
    x = upperSource s :=
  Subtype.ext (Subtype.ext (eq_xCorner x.1.2))

/-- The diagram with the finger of the upper circle has one generator. -/
theorem eq_upperTarget {s : baseSphere.SpinClass} (y : upperImage.spinGenerators s) :
    y = upperTarget s := by
  refine Subtype.ext (Subtype.ext (eq_vCorner ?_))
  have e : (range ∘ fun i => torusTwist ∘ lowerCircle i) = range ∘ lowerCircle := funext fun i => by
    rw [Subsingleton.elim (α := Fin 1) i 0]
    exact range_twist_standard.1
  have e' : (range ∘ fun i => torusTwist ∘ upperCircle i) = range ∘ finger :=
    funext fun i => congrArg range (finger_eq i).symm
  exact e ▸ e' ▸ y.1.2

/-- The standard diagram, pointed for the move of the lower circle, has one generator. -/
theorem eq_lowerSource {s : baseSphere.SpinClass} (x : lowerBase.spinGenerators s) :
    x = lowerSource s :=
  Subtype.ext (Subtype.ext (eq_xCorner x.1.2))

/-- The diagram with the finger of the lower circle has one generator. -/
theorem eq_lowerTarget {s : baseSphere.SpinClass} (y : lowerImage.spinGenerators s) :
    y = lowerTarget s := by
  refine Subtype.ext (Subtype.ext (eq_lowerVCorner ?_))
  have e : (range ∘ fun i => torusTwist' ∘ lowerCircle i) = range ∘ finger' :=
    funext fun i => congrArg range (finger'_eq i).symm
  have e' : (range ∘ fun i => torusTwist' ∘ upperCircle i) = range ∘ upperCircle := by
    funext i
    rw [Subsingleton.elim (α := Fin 1) i 0]
    exact range_twist_standard.2
  exact e ▸ e' ▸ y.1.2

end FingerSteps

end FloerAnalysis

end
