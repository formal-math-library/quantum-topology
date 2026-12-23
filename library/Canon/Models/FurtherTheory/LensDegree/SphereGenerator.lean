/-
The generator of the diagram of genus one of the three-sphere.
-/
import Canon.HeegaardFloer.Invariance.Sanity
import Canon.HeegaardFloer.RelativeGrading.Sanity
import Canon.Lemmas.FurtherTheory.LensDegree.Diagrams
import Canon.Lemmas.FloerAnalysis.Diagram.TorusSquare

/-!
# The generator of the diagram of the three-sphere

The circles `y = 0` and `x = 0` of the torus of two angles cross once.  So the diagram of genus one
of the three-sphere has one generator, every class of disks at it has index and multiplicity zero,
nothing is counted, and every function is a relative grading.

## Main results

* `FloerAnalysis.LensDiagram.sphereGenerator`, `FloerAnalysis.LensDiagram.eq_sphereGenerator`: the
  generator, and that there is no other.
* `FloerAnalysis.LensDiagram.gradingIndeterminacy_sphere`,
  `FloerAnalysis.LensDiagram.isRelativeGrading_sphere`: its gradings.
* `FloerAnalysis.LensDiagram.levelCount_sphere`: its counts.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer

noncomputable section

namespace FloerAnalysis.LensDiagram

open FramedUnknot

/-- The circle `y = 0` as a set. -/
theorem range_comp_curveA : range ∘ curveA = TorusModel.meridian (Circle.exp 0) :=
  funext fun i => by
    rw [Circle.exp_zero]
    exact Set.ext fun _ => TorusCircles.mem_range_meridianCurve

/-- The circle `x = 0` as a set. -/
theorem range_comp_curveB : range ∘ curveB = TorusModel.longitude (Circle.exp 0) :=
  funext fun i => by
    rw [Circle.exp_zero]
    exact Set.ext fun _ => TorusCircles.mem_range_longitudeCurve

/-- The tori of the two circles meet in one point. -/
theorem torus_curveA_inter_torus_curveB : torus (range ∘ curveA) ∩ torus (range ∘ curveB) =
    {SymmetricProductSpace.mk fun _ => AngleTorus.proj 0} := by
  rw [range_comp_curveA, range_comp_curveB, TorusModel.torus_inter_torus]
  rfl

/-- **The generator** of the diagram of the three-sphere. -/
def sphereGenerator : sphereDiagram.Generator :=
  ⟨SymmetricProductSpace.mk fun _ => AngleTorus.proj 0,
    (Set.ext_iff.1 torus_curveA_inter_torus_curveB _).2 rfl⟩

/-- There is no other generator. -/
theorem eq_sphereGenerator (x : sphereDiagram.Generator) : x = sphereGenerator :=
  Subtype.ext ((Set.ext_iff.1 torus_curveA_inter_torus_curveB _).1 x.2)

/-- Every class of disks between the two tori has index zero. -/
theorem eq_zero_of_isMaslovIndex {x y : SymmetricProductSpace AngleTorus 1}
    (hx : x ∈ torus (range ∘ curveA) ∩ torus (range ∘ curveB))
    (hy : y ∈ torus (range ∘ curveA) ∩ torus (range ∘ curveB))
    (φ : WhitneyClass (torus (range ∘ curveA)) (torus (range ∘ curveB)) x y) {μ : ℤ}
    (h : HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ curveA) (range ∘ curveB) φ μ) :
    μ = 0 := by
  suffices ∀ a b : Fin 1 → Set AngleTorus, a = TorusModel.meridian (Circle.exp 0) →
      b = TorusModel.longitude (Circle.exp 0) → x ∈ torus a ∩ torus b → y ∈ torus a ∩ torus b →
      ∀ φ : WhitneyClass (torus a) (torus b) x y,
        HasClassMaslovIndex SymmetricProductSpace.mk a b φ μ → μ = 0 from
    this _ _ range_comp_curveA range_comp_curveB hx hy φ h
  rintro _ _ rfl rfl hx hy φ h
  exact (TorusModel.isMaslovIndex_iff hx hy φ μ).1 h

/-- Every class of disks between the two tori has multiplicity zero at the basepoint. -/
theorem eq_zero_of_hasClassMultiplicity {x y : SymmetricProductSpace AngleTorus 1}
    (φ : WhitneyClass (torus (range ∘ curveA)) (torus (range ∘ curveB)) x y) {n : ℤ}
    (h : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ curveA) (range ∘ curveB) point φ
      n) : n = 0 := by
  suffices ∀ a b : Fin 1 → Set AngleTorus, a = TorusModel.meridian (Circle.exp 0) →
      b = TorusModel.longitude (Circle.exp 0) → ∀ φ : WhitneyClass (torus a) (torus b) x y,
        HasClassMultiplicity SymmetricProductSpace.mk a b point φ n → n = 0 from
    this _ _ range_comp_curveA range_comp_curveB φ h
  rintro _ _ rfl rfl φ h
  obtain ⟨p, rfl⟩ := TorusModel.symmDiffeomorph.toHomeomorph.surjective x
  obtain ⟨r, rfl⟩ := TorusModel.symmDiffeomorph.toHomeomorph.surjective y
  obtain ⟨ψ, rfl⟩ := (MaslovTransport.classEquiv TorusModel.symmDiffeomorph.toHomeomorph
    (q := fun p : Fin 1 → AngleTorus => p) (fun _ => rfl) _ _ p r).surjective φ
  obtain ⟨u, hu, -, hn⟩ := (ComplexTransport.hasClassMultiplicity_classEquiv_iff
    TorusModel.symmDiffeomorph.toHomeomorph (q := fun p : Fin 1 → AngleTorus => p)
    (fun _ => rfl) _ _ _ ψ n).1 h
  have hne : Circle.exp Real.pi ≠ Circle.exp 0 := by
    rw [Circle.exp_zero]
    exact exp_pi_ne_one
  exact TorusModel.eq_zero_of_hasMultiplicity hu hne hne hn

/-- The diagram of the sphere has exact gradings. -/
theorem exact_sphere (x y : sphereDiagram.Generator) (M : sphereDiagram.Generator → ℤ)
    (φ : WhitneyClass (torus (range ∘ sphereDiagram.lower)) (torus (range ∘ sphereDiagram.upper))
      x.1 y.1) (μ n : ℤ)
    (hμ : HasClassMaslovIndex SymmetricProductSpace.mk (range ∘ sphereDiagram.lower)
      (range ∘ sphereDiagram.upper) φ μ)
    (hn : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ sphereDiagram.lower)
      (range ∘ sphereDiagram.upper) sphereDiagram.basepoint φ n) : M x - M y = μ - 2 * n := by
  have h1 : μ = 0 := eq_zero_of_isMaslovIndex x.2 y.2 φ hμ
  have h2 : n = 0 := eq_zero_of_hasClassMultiplicity φ hn
  rw [eq_sphereGenerator x, eq_sphereGenerator y, h1, h2, sub_self, mul_zero, sub_zero]

/-- Every function is a relative grading of the diagram of the sphere. -/
theorem isRelativeGrading_sphere (G : Set sphereDiagram.Generator)
    (M : sphereDiagram.Generator → ℤ) : sphereDiagram.IsRelativeGrading G M :=
  (RelativeGradingSanity.isRelativeGradingModel_iff_exact.1 fun x _ y _ => exact_sphere x y M).2

/-- Its gradings have no indeterminacy. -/
theorem gradingIndeterminacy_sphere (G : Set sphereDiagram.Generator) :
    sphereDiagram.gradingIndeterminacy G = 0 :=
  (RelativeGradingSanity.isRelativeGradingModel_iff_exact.1 fun x _ y _ =>
    exact_sphere x y fun _ => 0).1

/-- No disk of the diagram of the sphere is counted. -/
theorem levelCount_sphere (J : sphereDiagram.StructurePath) (x y : sphereDiagram.Generator)
    (n : ℤ) : levelCount SymmetricProductSpace.mk (range ∘ sphereDiagram.lower)
      (range ∘ sphereDiagram.upper) sphereDiagram.basepoint J x.1 y.1 n = 0 := by
  unfold levelCount
  split_ifs
  · rfl
  · exact VanishingDifferential.diskCount_eq_zero J
      (fun φ h => one_ne_zero (eq_zero_of_isMaslovIndex x.2 y.2 φ h)) _

/-- Where the complement of the circles of a diagram is connected, every periodic domain is zero. -/
theorem periodicDomain_eq_zero {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)
    (hO : IsPreconnected (univ \ (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)))
    (φ : M → ℤ) (h : Manifold3.IsPeriodicDomain (D.lowerBody ∩ D.upperBody)
      (Manifold3.circleSet fun i => D.inclusion ∘ D.lower i)
      (Manifold3.circleSet fun i => D.inclusion ∘ D.upper i) {D.inclusion D.basepoint} φ)
    (y) (hy : y ∈ (D.lowerBody ∩ D.upperBody) \
      (Manifold3.circleSet (fun i => D.inclusion ∘ D.lower i) ∪
        Manifold3.circleSet fun i => D.inclusion ∘ D.upper i)) : φ y = 0 := by
  obtain ⟨hφ, hb, -⟩ := h
  have hsc := D.isDiagram.complexStructure
  have himg : ∀ {q} {γ : Fin (D.genus + 1 - 1) → Circle → D.Surface},
      D.inclusion q ∈ Manifold3.circleSet (fun i => D.inclusion ∘ γ i) ↔
        q ∈ Manifold3.circleSet γ := by
    intro q γ
    simp [Manifold3.mem_circleSet, hsc.isEmbedding.injective.eq_iff]
  have hoff : ∀ q, q ∈ univ \ (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper) ↔
      D.inclusion q ∈ (D.lowerBody ∩ D.upperBody) \
      (Manifold3.circleSet (fun i => D.inclusion ∘ D.lower i) ∪
        Manifold3.circleSet fun i => D.inclusion ∘ D.upper i) := fun q => by
    simp only [mem_sdiff, mem_union, himg, mem_univ, ← hsc.range_eq, mem_range_self]
  obtain ⟨p, rfl⟩ : y ∈ range D.inclusion := hsc.range_eq ▸ hy.1
  have hz : D.basepoint ∈ univ \ (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper) :=
    (hoff _).2 (Manifold3.isPointedHeegaardDiagram_one_iff.1 D.isDiagram.isPointed).2.2
  have hmem := (hO.image _ hsc.isEmbedding.continuous.continuousOn).subset_connectedComponentIn
    (mem_image_of_mem _ ((hoff p).2 hy)) (image_subset_iff.2 fun q hq => (hoff q).1 hq)
    (mem_image_of_mem _ hz)
  exact (hφ _ hy _ hmem).symm.trans (hb _ rfl)

/-- The diagram of the sphere is admissible: its one region contains the basepoint. -/
theorem isAdmissibleFor_sphere (f : Flavour) (s) : sphereDiagram.IsAdmissibleFor f s :=
  InvarianceSanity.isAdmissibleFor_of_eq_zero _ s
    (periodicDomain_eq_zero sphereDiagram (TorusCross.isPreconnected_compl_cross 1 1)) f

end FloerAnalysis.LensDiagram

end
