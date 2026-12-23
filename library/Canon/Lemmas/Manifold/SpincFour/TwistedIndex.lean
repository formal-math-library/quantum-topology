/-
The index of the spinor bundle twisted by its dual is the signature.
-/
import Canon.Lemmas.Manifold.HodgeDecomposition.ParallelFrame
import Canon.Lemmas.Manifold.SpincFour.FormKernel

/-!
# The index of `S ⊗ S*` is the signature

Through Clifford multiplication the Dirac operator of `S ⊗ S*` is `d + δ` on forms, and the
chirality of the first factor is the signature grading, so on a closed four-manifold the index of
the first half is the signature.

## Main results

* `DeterminantConnection.dirac_endomorphismSection`: the operator is `d + δ`.
* `DeterminantConnection.index_twisted_eq_signature`.
-/

open Bundle Matrix Module Set Filter
open scoped Manifold ContDiff Matrix Topology Kronecker

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.SpincStructureFour.DeterminantConnection

open CliffordFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o} (A : DeterminantConnection S)

/-- **The twisted Dirac operator on forms is `d + δ`.** -/
theorem dirac_endomorphismSection {s : ∀ x : M, FormsAt 4 x}
    (hs : ∀ q, IsSmoothForm (𝓡 4) fun x => s x q) :
    A.twistedSpinorBundle.dirac (S.endomorphismSection s) =
      S.endomorphismSection (totalD s + totalCodiff g o s) := by
  funext c p
  obtain ⟨F, O, hO, hc, hOt, hF, hpos, hpar⟩ := exists_parallelFrame g o c
  have hsrc := mem_extChartAt_source (I := 𝓡 4) c
  have hid : chartedFrame c F c = F (extChartAt (𝓡 4) c c) :=
    ContinuousLinearMap.ext fun v =>
      tangentCoordChange_self (I := 𝓡 4) (v := F (extChartAt (𝓡 4) c c) v) hsrc
  have hL : IsPosOrthoFrame g o c (F (extChartAt (𝓡 4) c c)) := by
    have h := hpos _ hc
    rwa [chartFrameMap_center c F fun q L => IsPosOrthoFrame g o q L] at h
  show A.twistedSpinorBundle.diracAt (S.indexAt c) (S.endomorphismSection s) c p =
    S.formEndomorphism c (totalD s c + totalCodiff g o s c) p.1 p.2
  rw [A.diracAt_endomorphismSection (S.mem_baseSet_at c) hO hc hOt hF hpos hpar hs, hid,
    S.formEndomorphism_eq c hL, pointCoeff_totalOperator_parallel hs hO hc hOt hF hpos hpar,
    show frameReading c F s = fun z => FormCoeff.pull (F z) (chartCoeff c s z) from
      funext (frameReading_eq c F s)]

variable [T2Space M] [CompactSpace M]

/-- The kernel of the first half of the twisted operator has the dimension of the harmonic
families of grading one. -/
theorem finrank_ker_diracPlusHalf_twisted :
    finrank ℂ (LinearMap.ker (diracPlusHalf A.isGrading_twistedSpinorBundle)) =
      finrank ℝ (gradedHarmonic g o 1) := by
  rw [← A.finrank_twistedKernel (fun _ hs => A.dirac_endomorphismSection hs) (one_mul 1)]
  have e : (LinearMap.ker (diracPlusHalf A.isGrading_twistedSpinorBundle)).map
      (plusHalf A.isGrading_twistedSpinorBundle).subtype = A.twistedKernel 1 := by
    ext ψ
    simp only [Submodule.mem_map, LinearMap.mem_ker, twistedKernel, Submodule.mem_inf,
      Complex.ofReal_one, one_smul]
    refine ⟨?_, fun h => ⟨⟨ψ, h.2⟩, Subtype.ext h.1, rfl⟩⟩
    rintro ⟨φ, hφ, rfl⟩
    exact ⟨congrArg Subtype.val hφ, LinearMap.mem_ker.1 φ.2⟩
  rw [← e, Submodule.finrank_map_subtype_eq]

/-- The kernel of the second half of the twisted operator has the dimension of the harmonic
families of grading minus one. -/
theorem finrank_ker_diracMinusHalf_twisted :
    finrank ℂ (LinearMap.ker (diracMinusHalf A.isGrading_twistedSpinorBundle)) =
      finrank ℝ (gradedHarmonic g o (-1)) := by
  rw [← A.finrank_twistedKernel (fun _ hs => A.dirac_endomorphismSection hs) (e := -1)
    (by norm_num)]
  have e : (LinearMap.ker (diracMinusHalf A.isGrading_twistedSpinorBundle)).map
      (minusHalf A.isGrading_twistedSpinorBundle).subtype = A.twistedKernel (-1) := by
    ext ψ
    simp only [Submodule.mem_map, LinearMap.mem_ker, twistedKernel, Submodule.mem_inf,
      Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul, sub_neg_eq_add]
    refine ⟨?_, fun h => ⟨⟨ψ, h.2⟩, Subtype.ext h.1, rfl⟩⟩
    rintro ⟨φ, hφ, rfl⟩
    exact ⟨congrArg Subtype.val hφ, LinearMap.mem_ker.1 φ.2⟩
  rw [← e, Submodule.finrank_map_subtype_eq]

/-- **The index of the first half of `S ⊗ S*` is the signature.** -/
theorem index_twisted_eq_signature :
    (diracPlusHalf A.isGrading_twistedSpinorBundle).index = signature 1 o := by
  borelize (EuclideanSpace ℝ (Fin 4))
  set μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 4)) := MeasureTheory.Measure.addHaar
  let _ := complexNormedAddCommGroup A.twistedSpinorBundle μ
  let _ := complexInnerProductSpace A.twistedSpinorBundle μ
  let _ := (bundleCharts A.twistedSpinorBundle).normedAddCommGroup μ
  let _ := (bundleCharts A.twistedSpinorBundle).innerProductSpace μ
  have hG := isGradedOperator_diracEnd A.isGrading_twistedSpinorBundle μ
  rw [(index_diracPlusHalf A.isGrading_twistedSpinorBundle).2.2,
    HeatTrace.ker_adjoint_comp hG.adjoint, HeatTrace.ker_comp_adjoint hG.adjoint,
    finrank_ker_diracPlusHalf_twisted, finrank_ker_diracMinusHalf_twisted,
    finrank_gradedHarmonic_sub_finrank]

end Manifold.SpincStructureFour.DeterminantConnection
