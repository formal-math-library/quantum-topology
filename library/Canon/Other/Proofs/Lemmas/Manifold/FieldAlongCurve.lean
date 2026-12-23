import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# A field along a piece of a curve

A smooth curve whose parameter extends to a smooth function near one of its points is, near that
point, an integral curve of a smooth field.

## Main results

* `Canon.exists_field_along`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A curve with a smooth local left inverse is an integral curve of a smooth local field. -/
theorem exists_field_along {γ : ℝ → M} {J : Set ℝ} (hJ : IsOpen J) (h0 : (0 : ℝ) ∈ J)
    (hγ : ContMDiffOn 𝓘(ℝ) I ∞ γ J) {L : M → ℝ} {N : Set M} (hN : IsOpen N) (hN0 : γ 0 ∈ N)
    (hL : ContMDiffOn I 𝓘(ℝ) ∞ L N) (hLγ : ∀ᶠ t in 𝓝 (0 : ℝ), L (γ t) = t) :
    ∃ (W : Set M) (Y : (x : M) → TangentSpace I x), IsOpen W ∧ γ 0 ∈ W ∧
      CMDiff[W] ∞ (fun x ↦ (⟨x, Y x⟩ : TangentBundle I M)) ∧ IsMIntegralCurveAt γ Y 0 := by
  set e := trivializationAt E (TangentSpace I) (γ 0)
  have he0 : γ 0 ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  set J' := J ∩ γ ⁻¹' e.baseSet
  have hJ' : IsOpen J' := hγ.continuousOn.isOpen_inter_preimage hJ e.open_baseSet
  -- the velocity in coordinates
  let w : ℝ → E := fun t ↦ (e (⟨γ t, mfderiv 𝓘(ℝ) I γ t (1 : ℝ)⟩ : TangentBundle I M)).2
  have hw : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, E) ∞ w J' := fun t ht ↦ by
    have hv : ContMDiffWithinAt 𝓘(ℝ) I.tangent ∞
        (fun t ↦ (⟨γ t, mfderiv 𝓘(ℝ) I γ t (1 : ℝ)⟩ : TangentBundle I M)) J' t := by
      have hsec : ContMDiff 𝓘(ℝ) 𝓘(ℝ).tangent ∞
          (fun t : ℝ ↦ (⟨t, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ)) :=
        (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := 𝓘(ℝ)) (n := ∞)).comp
          (contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const) :
            ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun t : ℝ ↦ (t, (1 : ℝ)))
      have h := ((hγ.mono inter_subset_left).contMDiffOn_tangentMapWithin (m := ∞) le_rfl
        hJ'.uniqueMDiffOn).comp hsec.contMDiffOn fun u (hu : u ∈ J') ↦ hu
      refine (h t ht).congr (fun u hu ↦ ?_) ?_ <;>
      · show _ = tangentMapWithin 𝓘(ℝ) I γ J' ⟨_, (1 : ℝ)⟩
        rw [tangentMapWithin, mfderivWithin_of_mem_nhds (hJ'.mem_nhds (by assumption))]
    exact (((e.contMDiffWithinAt_iff (f := fun t ↦
      (⟨γ t, mfderiv 𝓘(ℝ) I γ t (1 : ℝ)⟩ : TangentBundle I M)) (e.mem_source.2 ht.2))).1 hv).2
  set W := (N ∩ e.baseSet) ∩ L ⁻¹' J'
  have hW : IsOpen W :=
    (hL.continuousOn.mono inter_subset_left).isOpen_inter_preimage (hN.inter e.open_baseSet) hJ'
  have hW0 : γ 0 ∈ W := ⟨⟨hN0, he0⟩, by
    show L (γ 0) ∈ J'
    rw [hLγ.self_of_nhds]
    exact ⟨h0, he0⟩⟩
  let Y : (x : M) → TangentSpace I x := fun x ↦ e.symmL ℝ x (w (L x))
  refine ⟨W, Y, hW, hW0, ?_, ?_⟩
  · rw [e.contMDiffOn_section_iff hW fun x hx ↦ hx.1.2]
    refine (hw.comp (hL.mono fun x hx ↦ hx.1.1) fun x hx ↦ hx.2).congr fun x hx ↦ ?_
    show (e ⟨x, e.symmL ℝ x (w (L x))⟩).2 = _
    rw [e.symmL_apply hx.1.2]
    exact (congrArg Prod.snd (e.apply_mk_symm hx.1.2 (w (L x))) :)
  · filter_upwards [hLγ, hJ'.mem_nhds ⟨h0, he0⟩] with t ht htJ
    have hd := ((hγ.contMDiffAt (hJ.mem_nhds htJ.1)).mdifferentiableAt (by simp)).hasMFDerivAt
    have hY : (Y (γ t) : E) = mfderiv 𝓘(ℝ) I γ t (1 : ℝ) := by
      show e.symmL ℝ (γ t) (w (L (γ t))) = _
      rw [ht]
      show e.symmL ℝ (γ t) (e ⟨γ t, _⟩).2 = _
      rw [show (e ⟨γ t, mfderiv 𝓘(ℝ) I γ t (1 : ℝ)⟩).2 =
        e.continuousLinearMapAt ℝ (γ t) (mfderiv 𝓘(ℝ) I γ t (1 : ℝ)) from
          (congrFun (e.coe_linearMapAt_of_mem htJ.2) _).symm]
      exact e.symmL_continuousLinearMapAt htJ.2 _
    refine hd.congr_mfderiv ?_
    refine ContinuousLinearMap.ext fun s : ℝ ↦ ?_
    refine Eq.trans ?_ (congrArg (s • ·) hY).symm
    exact (congrArg _ (mul_one s)).symm.trans ((mfderiv 𝓘(ℝ) I γ t).map_smul s (1 : ℝ))

end Canon

end
