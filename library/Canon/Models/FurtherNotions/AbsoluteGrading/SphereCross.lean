/-
The degree of the one generator of a diagram of the three-sphere without disks.
-/
import Canon.HeegaardFloer.AbsoluteGrading
import Canon.Lemmas.FurtherTheory.TwoHandle.TranslateCurves
import Canon.Lemmas.FloerTheory.HatBoundary.StraightCircles
import Canon.Lemmas.FloerAnalysis.CLS.Juxtaposition
import Canon.Lemmas.HeegaardFloer.GenusZeroPlusDegree
import Canon.Lemmas.FurtherNotions.ChernSquare.NoSquare
import Canon.Models.FurtherTheory.LensDegree.SphereGenerator

/-!
# A diagram of the three-sphere with one crossing

Where a diagram of the three-sphere has one generator, and its classes of disks have index and
multiplicity zero, the generator has the degree of the bottom of `HF⁺(S³)`.  The circles `y = 0` and
`x = π / 2` of the torus of two angles are such a diagram, with the basepoint `(π, π)`.

## Main definitions

* `FurtherNotions.AbsoluteGrading.crossDiagram`: the diagram.

## Main results

* `FurtherNotions.AbsoluteGrading.deg_eq_zero_of_unique`: the degree of one generator without disks.
* `FurtherNotions.AbsoluteGrading.deg_crossGenerator`: the degree of the generator of the diagram.
-/

open scoped Manifold ContDiff Real
open Set hiding inclusion
open Function Metric HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.LensDiagram
open FloerAnalysis.FramedUnknot FloerAnalysis.TorusTranslate

noncomputable section

namespace FurtherNotions.AbsoluteGrading

/-- **The degree of one generator without disks** of a diagram of the three-sphere is zero, where
the bottom of `HF⁺(S³)` has degree zero, and the generator belongs to every `Spin^c` structure. -/
theorem deg_eq_zero_of_unique {deg : DegreeFamily} (h : HasSphereBottomZero deg)
    {o : Manifold.Orientation (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {D : AnalyticDiagram o} (hg : 0 < D.genus) {s} (hs : D.IsAdmissibleFor .plus s)
    {x : D.Generator} (hx : ∀ y, y = x)
    (h0 : ∀ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 x.1)
      (μ n : ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
        HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          D.basepoint φ n → μ = 0 ∧ n = 0) :
    x ∈ D.spinGenerators s ∧ deg D x = 0 := by
  obtain ⟨J, -, ⟨c, hc0, M, a, k, hl, hc, hk⟩, hlow⟩ :=
    AnalyticDiagramSanity.exists_of_holdsForGenericPath _ (h D s hg hs)
  have hd : D.gradingIndeterminacy (D.spinGenerators s) = 0 :=
    (RelativeGradingSanity.isRelativeGradingModel_iff_exact (M := fun _ => 0).1
      fun y _ y' _ φ μ n hμ hn => by
        obtain rfl := hx y
        obtain rfl := hx y'
        obtain ⟨rfl, rfl⟩ := h0 φ μ n hμ hn
        rfl).1
  have hcount : ∀ (y y' : D.Generator) n, levelCount SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint J y.1 y'.1 n = 0 := fun y y' n => by
    obtain rfl := hx y
    obtain rfl := hx y'
    unfold levelCount
    split_ifs
    · rfl
    · exact VanishingDifferential.diskCount_eq_zero J (fun φ hφ => by
        obtain ⟨n, hn, -⟩ := RelativeGradingSanity.existsUnique_multiplicity_basepoint D φ
        exact one_ne_zero (h0 φ 1 n hφ hn).1) _
  have key := exists_ne_zero_homologyDegree_iff D J hd (fun y y' => hcount y.1 y'.1) ⟨M, hl.1⟩
  obtain ⟨y, hy, i, rfl⟩ := (key k).1 ⟨c, hc, hc0⟩
  obtain rfl := hx y
  obtain ⟨c', hc', hne⟩ := (key (M y)).2 ⟨_, hy, 0, by simp⟩
  have hle := hlow ⟨c', hne, M, a, _, hl, hc', rfl⟩
  refine ⟨hy, ?_⟩
  rw [hl.2 _ hy]
  push_cast at hk hle
  linarith [(Nat.cast_nonneg i : (0 : ℚ) ≤ i)]

/-- The circle `x = π / 2` is straight. -/
theorem isStraight_dual (i : Fin 1) : IsStraight (dual i) Complex.I :=
  ⟨(π / 2 : ℝ), fun θ => by simp [dual, TorusCircles.longitudeCurve, AngleTorus.proj]⟩

/-- The circle `x = π / 2` is simple. -/
theorem injective_dual (i : Fin 1) : Injective (dual i) := fun _ _ h => congrArg Prod.snd h

/-- The basepoint is off the two circles. -/
theorem point_notMem_circles :
    point ∉ circleSet curveA ∪ circleSet dual := fun h =>
  ChernSquare.point_mem_offTriple (Or.inl h)

/-- The two circles form a Heegaard diagram on the Clifford torus. -/
theorem isHeegaardDiagram_dual : IsHeegaardDiagram 1 (lowerBody coordSphere)
    (upperBody coordSphere) (fun i => inclusion (lensMap coordSphere 1 0) ∘ curveA i)
      fun i => inclusion (lensMap coordSphere 1 0) ∘ dual i := by
  have hK := isPlaneCollar_sphere
  have hS := hK.isSurfaceComplexStructure
  have hemb : ∀ {γ : Circle → AngleTorus} {w : ℂ}, IsStraight γ w → Injective γ →
      Topology.IsEmbedding (inclusion (lensMap coordSphere 1 0) ∘ γ) := fun hγ hi =>
    ((hS.contMDiff.continuous.comp hγ.continuous).isClosedEmbedding
      (hS.isEmbedding.injective.comp hi)).isEmbedding
  refine isHeegaardDiagram_of_range isLensSpaceProjection_coordSphere one_pos
    (c := Circle.exp (π / 2)) (fun i => hemb (isStraight_curveA i) (injective_curveA i))
    (fun i => hemb (isStraight_dual i) (injective_dual i)) (range_curveA hK) fun i => ?_
  refine congrArg range (funext fun u => ?_)
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  have e : dual i (Circle.exp θ) = AngleTorus.proj ((π / 2 : ℝ) + θ * Complex.I) := by
    simp [dual, TorusCircles.longitudeCurve, AngleTorus.proj]
  rw [comp_apply, e, inclusion_lensMap hK]
  simp

/-- **The diagram of the three-sphere** with the circles `y = 0` and `x = π / 2` and the basepoint
`(π, π)`. -/
def crossDiagram : AnalyticDiagram (Manifold.sphereOrientation 3) :=
  isPlaneCollar_sphere.straightDiagram isStraight_curveA isStraight_dual injective_curveA
    injective_dual (by simp) isHeegaardDiagram_dual point_notMem_circles

/-- The tori of the two circles meet in one point. -/
theorem torus_curveA_inter_torus_dual : torus (range ∘ curveA) ∩ torus (range ∘ dual) =
    {ChernSquare.single (π / 2) 0} := by
  rw [range_comp_curveA, show range ∘ dual = TorusModel.longitude (Circle.exp (π / 2)) from
    funext fun _ => Set.ext fun _ => TorusCircles.mem_range_longitudeCurve,
    TorusModel.torus_inter_torus]
  rfl

/-- The generator of the diagram. -/
def crossGenerator : crossDiagram.Generator :=
  ⟨ChernSquare.single (π / 2) 0, (Set.ext_iff.1 torus_curveA_inter_torus_dual _).2 rfl⟩

/-- A class of disks between straight circles of different slopes has multiplicity zero. -/
theorem eq_zero_of_hasClassMultiplicity {α β : Fin 1 → Circle → AngleTorus} {u v : ℂ}
    {x : SymmetricProductSpace AngleTorus 1} {w : AngleTorus} (hα : ∀ i, IsStraight (α i) u)
    (hβ : ∀ i, IsStraight (β i) v) (huv : u.re * v.im - u.im * v.re ≠ 0)
    (hx : x ∈ torus (range ∘ α) ∩ torus (range ∘ β)) (hwα : ∀ k, w ∉ range (α k))
    (hwβ : ∀ k, w ∉ range (β k)) {φ : WhitneyClass (torus (range ∘ α)) (torus (range ∘ β)) x x}
    {n : ℤ} (h : HasClassMultiplicity SymmetricProductSpace.mk (range ∘ α) (range ∘ β) w φ n) :
    n = 0 := by
  refine DiagramClasses.hasClassMultiplicity_unique hwα hwβ h
    (hasClassMultiplicity_refl SymmetricProductSpace.mk_eq_mk_iff hwα hx ?_)
  rw [(FloerTheory.HatBoundary.subsingleton_whitneyClass hα hβ huv).elim φ
    ((WhitneyPath.classEquiv hx hx).symm _)]
  exact Equiv.apply_symm_apply _ _

/-- **The generator has degree zero** where the bottom of `HF⁺(S³)` has, and it belongs to every
`Spin^c` structure. -/
theorem deg_crossGenerator {deg : DegreeFamily} (h : HasSphereBottomZero deg)
    (s : Manifold.VectorFieldClass (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    crossGenerator ∈ crossDiagram.spinGenerators s ∧ deg crossDiagram crossGenerator = 0 := by
  have hz : ∀ k : Fin 1, point ∉ range (curveA k) ∧ point ∉ range (dual k) := fun k =>
    ⟨fun h => point_notMem_circles (Or.inl (mem_iUnion.2 ⟨k, h⟩)),
      fun h => point_notMem_circles (Or.inr (mem_iUnion.2 ⟨k, h⟩))⟩
  refine deg_eq_zero_of_unique h one_pos (InvarianceSanity.isAdmissibleFor_of_eq_zero _ s
    (periodicDomain_eq_zero crossDiagram (TorusCross.isPreconnected_compl_cross _ 1)) _)
    (fun y => Subtype.ext ((Set.ext_iff.1 torus_curveA_inter_torus_dual _).1 y.2))
    fun φ μ n hμ hn => ⟨(FloerTheory.HatBoundary.isMaslovIndex_iff_eq_zero isStraight_curveA
      isStraight_dual injective_curveA injective_dual (by simp) φ).1 hμ, ?_⟩
  exact eq_zero_of_hasClassMultiplicity isStraight_curveA isStraight_dual (by simp)
    crossGenerator.2 (fun k => (hz k).1) (fun k => (hz k).2) hn

end FurtherNotions.AbsoluteGrading

end
