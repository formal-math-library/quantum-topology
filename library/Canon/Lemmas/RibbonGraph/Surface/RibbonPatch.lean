/-
A patch of surface in space along a ribbon of a diagram over a surface.
-/
import Canon.Lemmas.RibbonGraph.Surface.SpaceMap
import Canon.Lemmas.RibbonGraph.Surface.LegDirection

/-!
# A patch along a ribbon

Near a point of a ribbon the core curve and the framing span a small patch of surface in
`M × ℝ`: in a chart of `M` it is `(s, a) ↦ γ s + a • ν s`.

## Main statements

* `RibbonGraphB.spaceDeriv_congr`: the differential is local.
* `RibbonGraphB.exists_ribbon_patch`: the patch.
-/

open Set Function Bundle Filter
open scoped ContDiff Topology Manifold

noncomputable section

namespace RibbonGraphB

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- Maps into `M × ℝ` that agree near a point have the same differential there. -/
theorem spaceDeriv_congr {f g : F → M × ℝ} {x : F} (h : f =ᶠ[𝓝 x] g) (w : F) :
    spaceDeriv f x w = spaceDeriv g x w := by
  have h1 : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y).1) x =
      mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ × ℝ) (fun y => (g y).1) x :=
    Filter.EventuallyEq.mfderiv_eq (h.mono fun y hy => congrArg Prod.fst hy)
  have h2 : fderiv ℝ (fun y => (f y).2) x = fderiv ℝ (fun y => (g y).2) x :=
    Filter.EventuallyEq.fderiv_eq (h.mono fun y hy => congrArg Prod.snd hy)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact (congrArg (fun L => (L w : ℝ × ℝ).1) h1 :)
  · exact (congrArg (fun L => (L w : ℝ × ℝ).2) h1 :)
  · exact (congrArg (fun L => L w) h2 :)

/-- A periodic curve has periodic velocity. -/
theorem spaceDeriv_periodic {γ : ℝ → M × ℝ}
    (hγ : MDifferentiable 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) γ) {c : ℝ} (hp : Periodic γ c)
    (s w : ℝ) : spaceDeriv γ (s + c) w = spaceDeriv γ s w := by
  have h := spaceDeriv_comp (P := γ) (g := fun y => y + c) (x := s) (hγ _)
    ((hasFDerivAt_id s).add_const c) w
  rw [show (fun y => γ (y + c)) = γ from funext hp] at h
  exact h.symm

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]

/-- **The patch along a ribbon.** Near a parameter `s₀` of a smooth curve `γ` in `M × ℝ` with
smooth vectors `ν` along it there is a smooth patch whose core is the curve and whose
differential along the core carries `(u, v)` to `u γ' + v ν`. -/
theorem exists_ribbon_patch {γ : ℝ → M × ℝ} {ν : ℝ → ℝ × ℝ × ℝ}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ γ)
    (hν : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ fun s =>
      (⟨(γ s).1, ((ν s).1, (ν s).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M))
    (hν3 : ContDiff ℝ ∞ fun s => (ν s).2.2) (s₀ : ℝ) :
    ∃ (O : Set (ℝ × ℝ)) (P : ℝ × ℝ → M × ℝ), IsOpen O ∧ (s₀, 0) ∈ O ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ P O ∧
      ∀ s, (s, 0) ∈ O → P (s, 0) = γ s ∧
        ∀ u v : ℝ, spaceDeriv P (s, 0) (u, v) = u • spaceDeriv γ s 1 + v • ν s := by
  set c := chartAt (ℝ × ℝ) (γ s₀).1 with hc
  have hγ1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun s => (γ s).1 := contMDiff_fst.comp hγ
  set J : Set ℝ := (fun s => (γ s).1) ⁻¹' c.source with hJ
  have hJo : IsOpen J := c.open_source.preimage hγ1.continuous
  -- the framing in the chart
  set μ : ℝ → ℝ × ℝ := fun s =>
    (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) c ⟨(γ s).1, ((ν s).1, (ν s).2.1)⟩).2 with hμ
  have hμsm : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ μ J := by
    have h1 := (contMDiffOn_chart (I := 𝓘(ℝ, ℝ × ℝ)) (n := ∞) (x := (γ s₀).1)).contMDiffOn_tangentMapWithin
      (m := ∞) le_rfl c.open_source.uniqueMDiffOn
    have h2 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
        (fun s => tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) c ⟨(γ s).1, ((ν s).1, (ν s).2.1)⟩) J := by
      refine (h1.comp hν.contMDiffOn fun s hs => hs).congr fun s hs => ?_
      exact (tangentMapWithin_eq_tangentMap (c.open_source.uniqueMDiffWithinAt hs)
        ((mdifferentiable_chart (γ s₀).1).mdifferentiableAt hs)).symm
    exact (contMDiff_snd_tangentBundle_modelSpace (ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)).comp_contMDiffOn h2
  set Φ : ℝ × ℝ → ℝ × ℝ := fun p => c (γ p.1).1 + p.2 • μ p.1 with hΦ
  have hfst : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (Prod.fst : ℝ × ℝ → ℝ) (J ×ˢ univ) :=
    contDiff_fst.contMDiff.contMDiffOn
  have hΦsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ Φ (J ×ˢ univ) :=
    ((contMDiffOn_chart.comp hγ1.contMDiffOn fun s hs => hs).comp hfst fun p hp => hp.1).add
      ((contDiff_snd (E := ℝ)).contMDiff.contMDiffOn.smul
        (hμsm.comp hfst fun p hp => hp.1))
  set O : Set (ℝ × ℝ) := J ×ˢ univ ∩ Φ ⁻¹' c.target with hO
  have hOo : IsOpen O :=
    hΦsm.continuousOn.isOpen_inter_preimage (hJo.prod isOpen_univ) c.open_target
  set P : ℝ × ℝ → M × ℝ := fun p => (c.symm (Φ p), (γ p.1).2 + p.2 * (ν p.1).2.2) with hP
  have hPsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ P O := by
    refine (contMDiffOn_chart_symm.comp (hΦsm.mono inter_subset_left) fun p hp => hp.2).prodMk ?_
    have h2 : ContDiff ℝ ∞ fun s => (γ s).2 :=
      contMDiff_iff_contDiff.1 (contMDiff_snd.comp hγ)
    exact ((h2.comp contDiff_fst).add
      (contDiff_snd.mul (hν3.comp contDiff_fst))).contMDiff.contMDiffOn
  have hmem : ∀ s, (γ s).1 ∈ c.source → (s, (0 : ℝ)) ∈ O := fun s hs => by
    refine ⟨⟨hs, mem_univ _⟩, ?_⟩
    show c (γ s).1 + (0 : ℝ) • μ s ∈ c.target
    rw [zero_smul, add_zero]
    exact c.map_source hs
  refine ⟨O, P, hOo, hmem s₀ (mem_chart_source _ _), hPsm, fun s hs => ?_⟩
  have hsJ : (γ s).1 ∈ c.source := hs.1.1
  have hPd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) P (s, 0) :=
    (hPsm.contMDiffAt (hOo.mem_nhds hs)).mdifferentiableAt (by simp)
  have hcore : ∀ t, (γ t).1 ∈ c.source → P (t, 0) = γ t := fun t ht => by
    refine Prod.ext ?_ ?_
    · show c.symm (c (γ t).1 + (0 : ℝ) • μ t) = (γ t).1
      rw [zero_smul, add_zero, c.left_inv ht]
    · show (γ t).2 + 0 * _ = (γ t).2
      ring
  refine ⟨hcore s hsJ, fun u v => ?_⟩
  have hu : spaceDeriv P (s, 0) (1, 0) = spaceDeriv γ s 1 := by
    have h := spaceDeriv_comp (P := P) (g := fun t : ℝ => (t, (0 : ℝ))) (x := s) hPd
      ((hasFDerivAt_id s).prodMk (hasFDerivAt_const (0 : ℝ) s)) 1
    refine h.symm.trans (spaceDeriv_congr ?_ 1)
    filter_upwards [hJo.mem_nhds hsJ] with t ht using hcore t ht
  have hv : spaceDeriv P (s, 0) (0, 1) = ν s := by
    have h := spaceDeriv_comp (P := P) (g := fun a : ℝ => (s, a)) (x := (0 : ℝ)) hPd
      ((hasFDerivAt_const s (0 : ℝ)).prodMk (hasFDerivAt_id (0 : ℝ))) 1
    refine h.symm.trans ?_
    have hline : HasFDerivAt (fun a : ℝ => c (γ s).1 + a • μ s)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (μ s)) 0 :=
      ((hasFDerivAt_id (0 : ℝ)).smul_const (μ s)).const_add _
    have hsymm : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) c.symm (c (γ s).1 + (0 : ℝ) • μ s) := by
      rw [zero_smul, add_zero]
      exact (mdifferentiable_chart (γ s₀).1).mdifferentiableAt_symm (c.map_source hsJ)
    have h1 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun a : ℝ => c.symm (c (γ s).1 + a • μ s)) (0 : ℝ)
        (1 : ℝ) : ℝ × ℝ) = ((ν s).1, (ν s).2.1) := by
      refine (mfderiv_comp_apply (0 : ℝ) hsymm hline.hasMFDerivAt.mdifferentiableAt (1 : ℝ)).trans ?_
      rw [hline.hasMFDerivAt.mfderiv]
      show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) c.symm (c (γ s).1 + (0 : ℝ) • μ s) ((1 : ℝ) • μ s) = _
      rw [zero_smul, add_zero, one_smul]
      exact congrArg (fun L => L ((ν s).1, (ν s).2.1))
        ((mdifferentiable_chart (I := 𝓘(ℝ, ℝ × ℝ)) (γ s₀).1).symm_comp_deriv hsJ)
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · exact (congrArg Prod.fst h1 :)
    · exact (congrArg Prod.snd h1 :)
    · show fderiv ℝ (fun a : ℝ => (γ s).2 + a * (ν s).2.2) 0 1 = _
      rw [fderiv_const_add, fderiv_mul_const (differentiableAt_fun_id)]
      simp
  rw [spaceDeriv_apply_eq_add, hu, hv]

end RibbonGraphB

end
