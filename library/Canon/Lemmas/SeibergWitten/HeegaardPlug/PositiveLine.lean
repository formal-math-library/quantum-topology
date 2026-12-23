/-
The lines through a Heegaard surface are positive.
-/
import Canon.Lemmas.Checks.Heegaard.ComplexOrientation
import Canon.Lemmas.FloerAnalysis.Diag.ComplexOrientation
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Chart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Skeleton

/-!
# The direction of lines through a Heegaard surface

Lines which go from the first to the second handlebody of a Heegaard splitting are positive, if the
surface has a complex structure.

## Main result

* `SeibergWitten.HeegaardPlug.isPositiveLine_of_isSurfaceComplexStructure`
-/

open Complex Filter HeegaardFloer Manifold Module Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The frame `(1, 0), (i, 0), (0, 1)`. -/
private def frame : Basis (Fin 3) ℝ (ℂ × ℝ) :=
  (basisOneI.prod (Basis.singleton (Fin 1) ℝ)).reindex finSumFinEquiv

private theorem frame_apply (k : Fin 3) :
    frame k = ![((1 : ℂ), (0 : ℝ)), (I, 0), (0, 1)] k := by
  fin_cases k <;> simp [frame] <;> rfl

private theorem finrank_eq : finrank ℝ (ℂ × ℝ) = 3 := by simp [finrank_real_complex]

/-- The product of a Riemann surface and the line is oriented. -/
private theorem exists_orientation (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ω S] : ∃ O : Manifold.Orientation (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (S × ℝ),
      ∀ q, O.toFun q = (frame.reindex (finCongr finrank_eq.symm)).orientation := by
  obtain ⟨oS, hS⟩ := FloerAnalysis.Diag.exists_complexPositive_orientation S
  let r := ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation
  let O := oS.prod (Orientation.ofModel 𝓘(ℝ, ℝ) r)
  obtain ⟨w, hw⟩ : ∃ w : _root_.Orientation ℝ (ℂ × ℝ) (Fin (finrank ℝ (ℂ × ℝ))),
      ∀ q, O.toFun q = w := ⟨_, fun q => congrArg
        (fun w : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ)) => w.prod r) (hS q.1)⟩
  let w' := (frame.reindex (finCongr finrank_eq.symm)).orientation
  obtain h | h := _root_.Orientation.eq_or_eq_neg w w' (Fintype.card_fin _)
  · exact ⟨O, fun q => (hw q).trans h⟩
  · exact ⟨-O, fun q => (congrArg Neg.neg ((hw q).trans h)).trans (_root_.neg_neg w')⟩

/-- **Lines through a Heegaard surface are positive** if they go from the first handlebody to the
second one. -/
theorem isPositiveLine_of_isSurfaceComplexStructure [T2Space M] [IsManifold 𝓘(ℂ) ω S]
    {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} {H₁ H₂ : Set M} {ι : S → M}
    (h : IsSurfaceComplexStructure o g H₁ H₂ ι) {l : OpenPartialHomeomorph (S × ℝ) M}
    (hl : IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) l)
    (hs : ∀ p, OrdConnected {t | (p, t) ∈ l.source}) (h0 : ∀ p, (p, 3 / 2) ∈ l.source)
    (hι : ∀ p, l (p, 3 / 2) = ι p) (h₂ : ∀ p, ∀ᶠ t in 𝓝[>] (3 / 2), l (p, t) ∈ H₂) :
    IsPositiveLine o l := by
  obtain ⟨O, hO⟩ := exists_orientation S
  obtain rfl : (fun p => l (p, 3 / 2)) = ι := funext hι
  have h3 : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  -- the frame tells whether the orientation is preserved
  have key {q : S × ℝ} (v : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (l q)))
      (hv : ∀ k, mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) l q (frame k) = v k) :
      O.PreservesAt o l q ↔ (v.reindex (finCongr h3.symm)).orientation = o.toFun (l q) := by
    constructor
    · rintro ⟨A, hA, h4⟩
      rw [← h4, hO]
      refine ((reindex_map_orientation_eq_iff finrank_eq h3 _ frame v A).2 ?_).symm
      have h5 : (fun k => A (frame k)) = v := funext fun k => (hA _).trans (hv k)
      exact one_pos.trans_eq ((congrArg v.det h5).trans v.det_self).symm
    · intro h4
      refine Orientation.preservesAt_of_basis_det_pos finrank_eq h3 frame v (hO q) h4.symm ?_
      exact one_pos.trans_eq ((congrArg v.det (funext hv)).trans v.det_self).symm
  rintro ⟨p, t⟩ hq v hv
  refine (key v fun k => ?_).1 (Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
    (n := ∞) (by simp) (U := (fun t => (p, t)) '' {t | (p, t) ∈ l.source})
    ((hs p).isPreconnected.image _ (Continuous.prodMk_right p).continuousOn) ?_
    ⟨3 / 2, h0 p, rfl⟩ ?_ ⟨t, hq, rfl⟩)
  · rw [hv, frame_apply]
  · rintro _ ⟨s, hs, rfl⟩
    exact hl.isLocalDiffeomorphAt hs
  -- the surface
  have hd := hl.isLocalDiffeomorphAt (h0 p)
  let L := hd.mfderivToContinuousLinearEquiv (by simp)
  have hm : HasMFDerivAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) l (p, 3 / 2)
      (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) l (p, 3 / 2)) :=
    (hd.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  refine (key (frame.map L.toLinearEquiv) fun _ => rfl).2 ?_
  have h4 (v : ℂ) : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (fun p => l (p, 3 / 2)) p v =
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) l (p, 3 / 2) (v, (0 : ℝ)) := by
    exact congrArg (fun A : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A v)
      (hm.comp p ((hasMFDerivAt_id p).prodMk (hasMFDerivAt_const _ p))).mfderiv
  have h5 : Continuous fun t : ℝ => (p, 3 / 2 + t) := by fun_prop
  refine Checks.Heegaard.orientation_eq_of_isSurfaceComplexStructure h (x := p) (v := 1) (v' := I)
    (by simp) (c := fun t => l (p, 3 / 2 + t)) ?_ (by simp) ?_ _ ?_ ?_ ?_
  · exact hm.continuousAt.comp_of_eq h5.continuousAt (by simp)
  · have h6 : Tendsto (fun t : ℝ => 3 / 2 + t) (𝓝[>] 0) (𝓝[>] (3 / 2)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
        (Continuous.tendsto' (by fun_prop) _ _ (by simp)), ?_⟩
      filter_upwards [self_mem_nhdsWithin] with t ht
      simpa using ht
    exact h6.eventually (h₂ p)
  · have h6 := (hm.comp (3 / 2 : ℝ) ((hasMFDerivAt_const p _).prodMk (hasMFDerivAt_id _))).2
    simp only [writtenInExtChartAt, mfld_simps] at h6
    have h7 : HasFDerivAt
        (fun t : ℝ => chartAt (EuclideanSpace ℝ (Fin 3)) (l (p, 3 / 2)) (l (p, t)))
        (_ : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (3 / 2) := hasFDerivWithinAt_univ.1 h6
    exact (h7.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_id 0).const_add (3 / 2))
      (by simp)).congr_deriv (congrArg L (frame_apply 2)).symm
  · exact (congrArg L (frame_apply 0)).trans (h4 1).symm
  · exact (congrArg L (frame_apply 1)).trans (h4 I).symm

end SeibergWitten.HeegaardPlug
