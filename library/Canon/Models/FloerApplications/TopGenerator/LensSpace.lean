/-
The complex of a diagram of a lens space for a regular path.
-/
import Canon.HeegaardFloer.CorrectionTerm.Witnesses.LensDegrees
import Canon.Lemmas.HeegaardFloer.Conjugation.GenericPaths
import Canon.Published2.RegularPath
import Canon.StatementNotions.ChainNaturality.Witnesses.LensPair

/-!
# The crossings of a lens space

On a Heegaard torus the circles `y = 0` and `y = π / 2 - p x` are a diagram of the lens space
`L(p, 1)`.  They cross `p` times.  A class of discs leads from a crossing to itself, so each
crossing is torsion, no two of them are in one `Spin^c` structure, and nothing is counted.

## Main results

* `FarFloer.TopGeneratorModel.isRegular_lens`: the path at the complex structure is regular.
* `FarFloer.TopGeneratorModel.exists_generators_ne`: for `p ≥ 2` there are two crossings.
* `FarFloer.TopGeneratorModel.count_lens`: nothing is counted.
-/

open scoped Manifold ContDiff ENNReal Real
open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.LensDiagram Manifold3
open FloerAnalysis.FramedUnknot

noncomputable section

namespace FarFloer.TopGeneratorModel

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {p : ℕ}
  {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M} (h : IsLensSpaceProjection (𝓡 3) p 1 f)
  (hp : 0 < p) (ho : (Manifold.sphereOrientation 3).Preserves o (f ∘ coordSphere.symm))

/-- **The path at the complex structure is regular** for the diagram of a lens space. -/
theorem isRegular_lens : Published2.RegularPath.IsRegular (range ∘ (lensDiagram h hp ho).lower)
    (range ∘ (lensDiagram h hp ho).upper) (lensDiagram h hp ho).marked
    (lensDiagram h hp ho).nearDiagonal (lensDiagram h hp ho).metric
    (complexStructurePath (lensDiagram h hp ho).SymProduct) := by
  have hg := StatementNotions.LensInvolution.path_mem_genericPaths
    (isPlaneCollar_lensMap (s := 1) h hp rfl ho) isStraight_curveA (isStraight_curveC (-p))
    injective_curveA (injective_curveC (-p)) (by simpa using hp.ne')
    (isHeegaardDiagram_lens h hp (isPlaneCollar_lensMap h hp (by rfl) ho)) (z := point)
    (fun h => h.elim attaching_curveA.2.2.2 (attaching_curveC (-p)).2.2.2)
    (a := 0) (b := 1) (c := p) (d := 1) (by simp) (by simp) (by simpa using hp.ne')
  have ⟨_, hJ, _⟩ := (lensDiagram h hp ho).exists_isNearlySymmetric
  exact ⟨⟨hg.1, fun _ _ => ⟨hJ, hg.1⟩⟩,
    GenericPaths.isTransverseStripFamily_const_iff.2 hg.2.2⟩

/-- **For `p ≥ 2` the circles cross more than once.** -/
theorem exists_generators_ne (hp2 : 2 ≤ p) : ∃ x y : (lensDiagram h hp ho).Generator, x ≠ y := by
  refine ⟨lensGenerator h hp ho 0, lensGenerator h hp ho 1, fun e => ?_⟩
  obtain ⟨m, h1⟩ := Circle.exp_eq_exp.1
    (congrArg Prod.fst (SineBigon.single_injective (congrArg Subtype.val e)))
  have hp' : (p : ℝ) ≠ 0 := by positivity
  rw [Complex.ofReal_re, Complex.ofReal_re, height, height] at h1
  field_simp at h1
  have h3 : (p : ℤ) * -m = 1 := by
    exact_mod_cast show (p : ℝ) * -m = 1 by push_cast at h1; linarith
  have := Int.le_of_dvd one_pos ⟨-m, h3.symm⟩
  omega

include hp in
/-- No class of discs joins two different crossings. -/
theorem eq_of_whitneyClass {x y : (lensDiagram h hp ho).Generator}
    (φ : WhitneyClass (torus (range ∘ (lensDiagram h hp ho).lower))
      (torus (range ∘ (lensDiagram h hp ho).upper)) x.1 y.1) : x = y :=
  (LensDegrees.isLineDiagram_lens h hp ho).eq_of_whitneyClass (by omega) φ

/-- Every crossing is torsion. -/
theorem isTorsionGenerator_lens (x : (lensDiagram h hp ho).Generator) :
    IsTorsionGenerator (range ∘ (lensDiagram h hp ho).lower)
      (range ∘ (lensDiagram h hp ho).upper) (lensDiagram h hp ho).basepoint x :=
  fun φ _ _ hμ hn => sub_eq_zero.1
    ((LensDegrees.isLineDiagram_lens h hp ho).index_eq (by omega) φ hμ hn)

/-- Nothing is counted. -/
theorem count_lens (x y : (lensDiagram h hp ho).Generator)
    (J : (lensDiagram h hp ho).StructurePath)
    (W : WhitneyClass (torus (range ∘ (lensDiagram h hp ho).lower))
      (torus (range ∘ (lensDiagram h hp ho).upper)) x.1 y.1 →
      Set C(closedBall (0 : ℂ) 1, (lensDiagram h hp ho).SymProduct) → ℤ) (n : ℤ) :
    AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk
      (range ∘ (lensDiagram h hp ho).lower) (range ∘ (lensDiagram h hp ho).upper)
      (lensDiagram h hp ho).basepoint J x.1 y.1 W n = 0 := by
  classical
  unfold AnalyticDiagram.integralHomology.count
  split_ifs
  · rfl
  · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h' =>
      ((LensDegrees.isLineDiagram_lens h hp ho).countsNothing (by omega)).2 x y φ
        ((h'.1 1).2 rfl)

end FarFloer.TopGeneratorModel

end
