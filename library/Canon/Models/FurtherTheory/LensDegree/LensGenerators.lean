/-
The generators of the diagrams of the lens spaces and the triangles that lead to them.
-/
import Canon.HeegaardFloer.AbsoluteGrading
import Canon.Lemmas.FurtherTheory.LensDegree.UnknotShift
import Canon.Lemmas.FloerAnalysis.CLS.MaslovSplice
import Canon.Manifold3.RationalHomologySphere.Sanity
import Canon.Models.FurtherTheory.LensDegree.SphereGenerator
import Canon.Models.FloerAnalysis.SineBigonClass

/-!
# The generators of the diagrams of the lens spaces

The diagram of `L(p, 1)` has the generators `FloerAnalysis.LensDiagram.lensGenerator k`, and the
triangle `FloerAnalysis.FramedUnknot.lensTriangle` of the two-handle cobordism of the unknot with
framing `-p` leads to each of them from the generator of the three-sphere.

## Main definitions

* `FloerAnalysis.LensDiagram.lensGenerator k`: the generators.

## Main results

* `FloerAnalysis.LensDiagram.isTopIntersectionPoint`: the one common point of the circles `x = 0`
  and `y = m x + π / 2` is the top generator.
* `FloerAnalysis.LensDiagram.hasSameLowerHalf`: the diagrams of the sphere and of `L(p, 1)` have one
  surface and one lower circle.
* `FloerAnalysis.LensDiagram.isRationalHomologySphere`: `L(p, 1)` is a rational homology sphere.
-/

open scoped Manifold ContDiff Real
open Set HeegaardFloer Metric

noncomputable section

namespace FloerAnalysis.LensDiagram

open FramedUnknot Manifold3

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

/-- The one common point of the circles `x = 0` and `y = m x + π / 2` is the top generator. -/
theorem isTopIntersectionPoint (m : ℤ) :
    IsTopIntersectionPoint (range ∘ curveB) (range ∘ curveC m) point
      (SymmetricProductSpace.mk fun _ => AngleTorus.proj ((π / 2 : ℝ) * Complex.I)) := by
  have hθ : range (curveB 0) ∩ range (curveC m 0) =
      {AngleTorus.proj ((π / 2 : ℝ) * Complex.I)} := by
    rw [inter_curveB_curveC]
    simp [AngleTorus.proj]
  have hmem : (SineBigon.single (AngleTorus.proj ((π / 2 : ℝ) * Complex.I))) ∈
      torus (range ∘ curveB) ∩ torus (range ∘ curveC m) :=
    ⟨SineBigon.single_mem_torus_iff.2 (hθ.superset rfl).1,
      SineBigon.single_mem_torus_iff.2 (hθ.superset rfl).2⟩
  refine ⟨hmem, fun θ' hθ' => ?_⟩
  obtain ⟨⟨q, hq, rfl⟩, hq'⟩ := id hθ'
  obtain rfl : q = fun _ => AngleTorus.proj ((π / 2 : ℝ) * Complex.I) := by
    have e : q = fun _ => q 0 := funext fun i => by rw [Subsingleton.elim i 0]
    rw [e] at hq' ⊢
    exact funext fun _ => hθ.subset ⟨hq 0, SineBigon.single_mem_torus_iff.1 hq'⟩
  have hC : (1 + m * Complex.I : ℂ) ≠ 0 := fun h => by simpa using congrArg Complex.re h
  exact ⟨_, 0, 0, MaslovSplice.maslovIndex_refl
    (IsStraight.isCurveFamily isStraight_curveB injective_curveB Complex.I_ne_zero)
    (IsStraight.isCurveFamily (isStraight_curveC m) (injective_curveC m) hC)
    (IsStraight.crosses isStraight_curveB (isStraight_curveC m) (by simp)) hmem,
    hasClassMultiplicity_refl (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p')
      (fun k hk => attaching_curveB.2.2.2 (mem_iUnion.2 ⟨k, hk⟩)) hmem (Equiv.apply_symm_apply _ _),
    by simp [degreeDrop]⟩

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {p : ℕ}
  {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M} {o : Manifold.Orientation (𝓡 3) M}

/-- The last corners of the triangles are common points of the circles `y = 0` and
`y = -p x + π / 2`. -/
theorem single_lensPoint_mem (hp : 0 < p) (k : ℤ) : SineBigon.single (lensPoint p k) ∈
    torus (range ∘ curveA) ∩ torus (range ∘ curveC (-p)) := by
  have hT := isStraightTriangle hp k
  rw [← hT.proj_right]
  exact ⟨SineBigon.single_mem_torus_iff.2 (by simpa using hT.first 1),
    SineBigon.single_mem_torus_iff.2 (by simpa using hT.third 0)⟩

/-- **The generators** of the diagram of the lens space. -/
def lensGenerator (h : IsLensSpaceProjection (𝓡 3) p 1 f) (hp : 0 < p)
    (ho : (Manifold.sphereOrientation 3).Preserves o (f ∘ coordSphere.symm)) (k : ℤ) :
    (lensDiagram h hp ho).Generator :=
  ⟨SineBigon.single (lensPoint p k), single_lensPoint_mem hp k⟩

/-- A lens space is a rational homology sphere. -/
theorem isRationalHomologySphere (h : IsLensSpaceProjection (𝓡 3) p 1 f) (hp : 0 < p) :
    IsRationalHomologySphere (𝓡 3) M := by
  have := h.compactSpace
  have := h.connectedSpace
  obtain ⟨x⟩ : Nonempty M := inferInstance
  obtain ⟨e⟩ := h.nonempty_fundamentalGroup_mulEquiv hp x
  have : NeZero p := ⟨hp.ne'⟩
  have : Finite (FundamentalGroup M x) := Finite.of_equiv _ e.symm.toEquiv
  have : Finite (Abelianization (FundamentalGroup M x)) :=
    Finite.of_surjective _ QuotientGroup.mk_surjective
  exact RationalHomologySphereSanity.isRationalHomologySphere_of_finite_abelianization (by simp) x

/-- The identity of the torus matches the lower halves of the diagrams of the sphere and of the lens
space. -/
theorem hasSameLowerHalf (h : IsLensSpaceProjection (𝓡 3) p 1 f) (hp : 0 < p)
    (ho : (Manifold.sphereOrientation 3).Preserves o (f ∘ coordSphere.symm)) :
    HasSameLowerHalf sphereDiagram (lensDiagram h hp ho)
      (Diffeomorph.refl 𝓘(ℝ, ℂ) AngleTorus ∞) := by
  have hd : ∀ x : AngleTorus, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ)
      (Diffeomorph.refl 𝓘(ℝ, ℂ) AngleTorus ∞) x : ℂ →L[ℝ] ℂ).det := fun x => by
    rw [Diffeomorph.coe_refl, mfderiv_id]
    exact one_pos.trans_eq (LinearMap.det_id (A := ℝ) (M := ℂ)).symm
  exact ⟨hd, rfl, rfl⟩

end FloerAnalysis.LensDiagram

end
