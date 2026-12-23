import Canon.Bridge.Proofs.Skein.Ribbon.SlabSpace
import Canon.Lemmas.Skein.CompressInterval
import Canon.Bridge.Proofs.CGP.Picture.Drawn
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Other.Proofs.Lemmas.FiniteType.Box.Thinning

/-!
# An oriented coordinate cube as a box of an embedded space

An oriented coordinate cube is defined on all of space and injective on the closed cube only.  Near
the closed cube it is the restriction of an orientation preserving embedding of space.

## Main results

* `Links5.RibbonRelation.exists_positiveEmbedding_cube`
-/

universe w

open Set Function Filter RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5.RibbonRelation

open Canon.Skein (IsPositiveEmbedding)
open RibbonSkein.OtherBridge

variable {M : Type w} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **An oriented coordinate cube is a box of an embedded space.** -/
theorem exists_positiveEmbedding_cube {β : ℝ × ℝ × ℝ → M} (hβ : IsOrientedCube o β) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → M, IsPositiveEmbedding o.toOther φ ∧
      ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, φ ∘ slabChart (-1) 1 =ᶠ[𝓝 p] β := by
  obtain ⟨N, hN, hNi⟩ := hβ.2.2.exists_mem_nhdsSet isCompact_Icc
    (fun p _ => hβ.1.continuous.continuousAt) fun p _ => by
      obtain ⟨A, hA, -⟩ := hβ.2.1 p
      obtain ⟨Φ, h, e⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
        BoundarylessManifold.isInteriorPoint (.of_forall fun q => hβ.1 q)
        (by rw [show ⇑(mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) β p) = A from funext fun v => (hA v).symm]
            exact A.bijective)
      exact ⟨Φ.source, Φ.open_source.mem_nhds h, (Φ.toPartialEquiv.injOn.congr e.symm)⟩
  obtain ⟨U, hU, hcU, hUN⟩ := mem_nhdsSet_iff_exists.1 hN
  obtain ⟨δ, hδ, hball⟩ := (isCompact_Icc (a := (0 : ℝ × ℝ × ℝ))
    (b := 1)).exists_thickening_subset_open hU hcU
  obtain ⟨f, hf, hfd, hfm, hfi⟩ := Skein.Bigon.exists_compressLineIcc
    (l := -δ) (lo := -(δ / 2)) (hi := 1 + δ / 2) (r := 1 + δ) (by linarith) (by linarith)
    (by linarith)
  have hclose : ∀ t, ∃ t' ∈ Icc (0 : ℝ) 1, |f t - t'| < δ := fun t => by
    obtain ⟨h0, h1⟩ := hfm t
    rcases le_total (f t) 0 with h | h
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    rcases le_total 1 (f t) with h' | h'
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    · exact ⟨f t, ⟨h, h'⟩, by simpa using hδ⟩
  let F : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun p => (f p.1, f p.2.1, f p.2.2)
  have hF : ContDiff ℝ ∞ F := (hf.comp contDiff_fst).prodMk
    ((hf.comp contDiff_snd.fst).prodMk (hf.comp contDiff_snd.snd))
  have hFU : ∀ p, F p ∈ U := fun p => by
    obtain ⟨a, ha, ha'⟩ := hclose p.1
    obtain ⟨b, hb, hb'⟩ := hclose p.2.1
    obtain ⟨c, hc, hc'⟩ := hclose p.2.2
    refine hball (Metric.mem_thickening_iff.2
      ⟨(a, b, c), ⟨⟨ha.1, hb.1, hc.1⟩, ha.2, hb.2, hc.2⟩, ?_⟩)
    simp only [F, Prod.dist_eq, Real.dist_eq, max_lt_iff]
    exact ⟨ha', hb', hc'⟩
  have hFi : Injective F := fun p q h => by
    have hi := (strictMono_of_deriv_pos hfd).injective
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨h2, h3⟩ := Prod.mk.inj h2
    exact Prod.ext (hi h1) (Prod.ext (hi h2) (hi h3))
  have hFd : ∀ p, 0 < det3 (fderiv ℝ F p (1, 0, 0)) (fderiv ℝ F p (0, 1, 0))
      (fderiv ℝ F p (0, 0, 1)) := fun p => by
    have hd : ∀ t, HasFDerivAt f _ t := fun t =>
      (hf.differentiable (by simp) t).hasDerivAt.hasFDerivAt
    rw [show fderiv ℝ F p = _ from (((hd p.1).comp p hasFDerivAt_fst).prodMk
      (((hd p.2.1).comp p (hasFDerivAt_fst.comp p hasFDerivAt_snd)).prodMk
        ((hd p.2.2).comp p (hasFDerivAt_snd.comp p hasFDerivAt_snd)))).fderiv]
    simpa [det3] using mul_pos (hfd p.1) (mul_pos (hfd p.2.1) (hfd p.2.2))
  have hS : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).Preserves
      (Manifold.Orientation.euclidean 3) (slabChart (-1) 1) :=
    (isOrientedCube_slabChart isPositiveEmbedding_id_euclidean neg_one_lt_one').2.1
  let φ : EuclideanSpace ℝ (Fin 3) → M := fun x => β (F (slabInv (-1) 1 x))
  have hφs : ContMDiff (𝓡 3) (𝓡 3) ∞ φ := hβ.1.comp
    (hF.comp (show ContDiff ℝ ∞ (slabInv (-1) 1) by unfold slabInv; fun_prop)).contMDiff
  have hne : (-1 : ℝ) ≠ 1 := neg_one_lt_one'.ne
  have hφS : φ ∘ slabChart (-1) 1 = β ∘ F := funext fun p => by
    simp only [φ, comp_apply, slabInv_slabChart hne]
  have hpos : (Manifold.Orientation.euclidean 3).Preserves o φ := fun x => by
    rw [← slabChart_slabInv hne x]
    refine (hS _).of_comp_right ?_ (hφs.mdifferentiableAt (by simp))
      (contDiff_slabChart.differentiable (by simp) _).mdifferentiableAt
    rw [hφS]
    exact (hβ.2.1 _).comp (preservesAt_space_of_det3_pos (hFd _))
      (hβ.1.mdifferentiableAt (by simp)) (hF.differentiable (by simp) _).mdifferentiableAt
  refine ⟨φ, Canon.Skein.isPositiveEmbedding_of_isOrientationPreserving hφs (fun x y h => ?_) ?_,
    fun p hp => ?_⟩
  · have h' := congrArg (slabChart (-1) 1) (hFi (hNi (hUN (hFU _)) (hUN (hFU _)) h))
    rwa [slabChart_slabInv hne, slabChart_slabInv hne] at h'
  · have h' := (Manifold.Orientation.preserves_toOther_iff _ _ _).2 hpos
    rwa [Manifold.Orientation.toOther_euclidean] at h'
  · rw [hφS]
    have hev : ∀ t ∈ Icc (0 : ℝ) 1, ∀ᶠ u in 𝓝 t, f u = u := fun t ht => by
      filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo (-(δ / 2)) (1 + δ / 2) from
        ⟨by linarith [ht.1], by linarith [ht.2]⟩)] with u hu
      exact hfi u ⟨hu.1.le, hu.2.le⟩
    filter_upwards [continuous_fst.continuousAt.eventually (hev p.1 ⟨hp.1.1, hp.2.1⟩),
      continuous_snd.fst.continuousAt.eventually (hev p.2.1 ⟨hp.1.2.1, hp.2.2.1⟩),
      continuous_snd.snd.continuousAt.eventually (hev p.2.2 ⟨hp.1.2.2, hp.2.2.2⟩)] with q h1 h2 h3
    exact congrArg β (Prod.ext h1 (Prod.ext h2 h3))

end Links5.RibbonRelation

end
