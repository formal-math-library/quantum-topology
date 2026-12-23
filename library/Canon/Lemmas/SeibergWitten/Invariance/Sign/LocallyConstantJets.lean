import Canon.Lemmas.Manifold.CircleLattice.Cover
import Canon.Lemmas.Manifold.FrameHodge.Harmonic

/-!
# Functions of class `L²_1` without derivative are constant

* `SeibergWitten.ae_eq_const_of_frameSobolevJets`: a function of class `L²_1` without derivative is
  constant on a connected manifold.
-/

open MeasureTheory Set Module Quaternion Manifold Filter Manifold.SobolevEmbedding
open scoped Manifold ContDiff ENNReal Topology RealInnerProductSpace

noncomputable section

namespace SeibergWitten

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **A function of class `L²_1` without derivative is constant** on a connected manifold. -/
theorem ae_eq_const_of_frameSobolevJets [ConnectedSpace M] (he : IsLocalFrameOn I E ∞ e univ)
    (f : ↥(frameSobolevJets ℝ he)) (hf : ∀ᵐ x ∂frameVolume e, (f.1 x).2 = 0) :
    ∃ c : ℝ, ∀ᵐ x ∂frameVolume e, (f.1 x).1 = c := by
  obtain ⟨L, hL⟩ := exists_jetComp he ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℍ[ℝ]))
  have hval : MemLp (fun x => (f.1 x).1 • (1 : ℍ[ℝ])) 2 (frameVolume e) :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (1 : ℍ[ℝ])).comp_memLp'
      ((ContinuousLinearMap.fst ℝ ℝ (Fin 3 → ℝ)).comp_memLp' (Lp.memLp f.1))
  have h1 : ∀ k, FrameHodge.imCoord k (1 : ℍ[ℝ]) = 0 := fun k => by
    fin_cases k <;> simp [FrameHodge.imCoord_apply]
  obtain ⟨q, hq, hfq, hSq⟩ := FrameHodge.exists_contMDiff_ae_eq_of_weak he
    (h := fun x => (f.1 x).1 • (1 : ℍ[ℝ])) (k := fun _ => (0 : ℍ[ℝ])) hval contMDiff_const
    fun φ hφ => by
      refine Eq.trans ?_ ((FrameHodge.integral_inner_signatureAt he (L f) hφ).symm.trans ?_)
      · exact integral_congr_ae ((hL f).mono fun x hx => by simp [hx])
      · refine integral_congr_ae ((hL f).and hf |>.mono fun x hx => ?_)
        have hzero : FrameHodge.signatureAt he x ((L f).1 x) = 0 := by
          rw [hx.1, ← FrameHodge.mk_coord (FrameHodge.signatureAt he x _),
            FrameHodge.reCoord_signatureAt,
            funext fun k => FrameHodge.imCoord_signatureAt he x _ k]
          ext <;> simp [hx.2, h1, FrameHodge.mk, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
        simp [hzero]
  have hd := (FrameHodge.frameDeriv_reCoord_eq_zero_of_signature_eq_zero he hq hSq).1
  set g : M → ℝ := fun y => FrameHodge.reCoord (q y)
  have hg : ContMDiff I 𝓘(ℝ) ∞ g := FrameHodge.reCoord.contMDiff.comp hq
  have hd0 : ∀ x, mvfderiv I g x = mvfderiv I (fun _ : M => (0 : ℝ)) x := fun x => by
    refine ContinuousLinearMap.coe_injective ((he.toBasisAt (mem_univ x)).ext fun k => ?_)
    show mvfderiv I g x (he.toBasisAt (mem_univ x) k) =
      mvfderiv I (fun _ : M => (0 : ℝ)) x (he.toBasisAt (mem_univ x) k)
    rw [he.toBasisAt_coe (mem_univ x) k]
    show frameDeriv e k g x = _
    rw [hd k x, mvfderiv_const]
    rfl
  obtain ⟨c, hc⟩ := CircleLattice.exists_eq_const_of_mvfderiv_eq (I := I) (f := g)
    (g := fun _ : M => (0 : ℝ)) isOpen_univ isPreconnected_univ
    (fun x _ => hg.mdifferentiableAt (by simp)) (fun _ _ => mdifferentiableAt_const)
    (fun x _ => hd0 x)
  refine ⟨c, hfq.mono fun x hx => ?_⟩
  have h2 : g x = c := by simpa using hc x (mem_univ x)
  rw [← h2]
  show _ = FrameHodge.reCoord (q x)
  rw [← hx]
  simp [FrameHodge.reCoord_apply]

end SeibergWitten
