/-
Reparametrising a diagram over a surface so that its curves and squares stay over the surface.
-/
import Canon.Lemmas.RibbonGraph.Surface.RibbonPatch
import Canon.Lemmas.RibbonGraph.Surface.StackSupport
import Canon.Lemmas.RibbonGraph.Surface.Motion

/-!
# Confining the curves and squares of a diagram

The curves and squares of a diagram over `U` are defined on the whole line and plane, and only
their parts at the parameters in the interval and in the unit square are asked to lie over `U`.
Composed with a smooth map of the line into a small neighbourhood of `[0, 1]` that is the
identity near it, they draw the same figure and lie over `U` at every parameter.

## Main statements

* `RibbonGraphB.exists_smooth_retraction`: the map of the line.
* `RibbonGraphB.SurfaceDiagram.exists_figure_eq_forall_fst_mem`: the confined diagram.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

/-- There is a smooth map of the line into `(-δ, 1 + δ)` that is the identity near `[0, 1]`. -/
theorem exists_smooth_retraction {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ s, ρ s ∈ Ioo (-δ) (1 + δ)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ρ =ᶠ[𝓝 s] id := by
  set χ : ℝ → ℝ := fun s => Real.smoothTransition ((s + δ) * (2 / δ)) *
    Real.smoothTransition ((1 + δ - s) * (2 / δ)) with hχ
  have hχs : ContDiff ℝ ∞ χ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).mul contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp
        ((contDiff_const.sub contDiff_id).mul contDiff_const))
  refine ⟨fun s => 1 / 2 + χ s * (s - 1 / 2),
    contDiff_const.add (hχs.mul (contDiff_id.sub contDiff_const)), fun s => ?_, fun s hs => ?_⟩
  · by_cases hs : χ s = 0
    · simp only [hs, zero_mul, add_zero]
      constructor <;> linarith
    · obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hs
      have h1' : -δ < s := by
        by_contra h
        exact h1 (Real.smoothTransition.zero_of_nonpos
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
      have h2' : s < 1 + δ := by
        by_contra h
        exact h2 (Real.smoothTransition.zero_of_nonpos
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)))
      have hmem := convex_Ioo (-δ) (1 + δ) (show (1 / 2 : ℝ) ∈ Ioo (-δ) (1 + δ) by
        constructor <;> linarith) (show s ∈ Ioo (-δ) (1 + δ) from ⟨h1', h2'⟩)
        (show 0 ≤ 1 - χ s from sub_nonneg.2 (mul_le_one₀ (Real.smoothTransition.le_one _)
          (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)))
        (show 0 ≤ χ s from mul_nonneg (Real.smoothTransition.nonneg _)
          (Real.smoothTransition.nonneg _)) (by ring)
      simp only [smul_eq_mul] at hmem
      have e : (1 - χ s) * (1 / 2) + χ s * s = 1 / 2 + χ s * (s - 1 / 2) := by ring
      rwa [e] at hmem
  · filter_upwards [Ioo_mem_nhds (show -(δ / 2) < s by linarith [hs.1])
      (show s < 1 + δ / 2 by linarith [hs.2])] with u hu
    have h : ∀ x : ℝ, δ / 2 ≤ x → 1 ≤ x * (2 / δ) := fun x hx => by
      rw [mul_div_assoc', le_div_iff₀ hδ]
      linarith
    simp only [hχ, Real.smoothTransition.one_of_one_le (h (u + δ) (by linarith [hu.1])),
      Real.smoothTransition.one_of_one_le (h (1 + δ - u) (by linarith [hu.2])), id_eq]
    ring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- **Confining a diagram.** Every diagram over `U` has the figure of one whose curves and squares
lie over `U` at all parameters. -/
theorem SurfaceDiagram.exists_figure_eq_forall_fst_mem (S : SurfaceDiagram U A B) :
    ∃ S' : SurfaceDiagram U A B, S'.figure = S.figure ∧ (∀ r s, (S'.strand r s).1 ∈ U) ∧
      ∀ c q, (S'.plaque c q).1 ∈ U := by
  classical
  set J : Set ℝ := ⋂ r, (fun s => (S.strand r s).1) ⁻¹' (U : Set M) with hJ
  have hJo : IsOpen J := isOpen_iInter_of_finite fun r =>
    U.isOpen.preimage (S.strand_contMDiff r).1.continuous
  set J₂ : Set (ℝ × ℝ) := ⋂ c, (fun q => (S.plaque c q).1) ⁻¹' (U : Set M) with hJ₂
  have hJ₂o : IsOpen J₂ := isOpen_iInter_of_finite fun c =>
    U.isOpen.preimage (S.plaque_contMDiff c).1.continuous
  obtain ⟨δ₁, hδ₁, hJδ⟩ := isCompact_Icc.exists_thickening_subset_open hJo
    (show Icc (0 : ℝ) 1 ⊆ J from fun s hs => mem_iInter.2 fun r => S.strand_fst_mem r hs)
  obtain ⟨δ₂, hδ₂, hJ₂δ⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)).exists_thickening_subset_open hJ₂o
    (fun q hq => mem_iInter.2 fun c => (S.plaque_mem c q hq).1)
  obtain ⟨ρ, hρ, hρI, hρid⟩ := exists_smooth_retraction (lt_min hδ₁ hδ₂)
  have hnear : ∀ s, ∃ u ∈ Icc (0 : ℝ) 1, dist (ρ s) u < min δ₁ δ₂ := by
    intro s
    obtain ⟨h1, h2⟩ := hρI s
    rcases lt_or_ge (ρ s) 0 with h | h
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_neg h]
      linarith
    · rcases le_or_gt (ρ s) 1 with h' | h'
      · exact ⟨ρ s, ⟨h, h'⟩, by rw [dist_self]; exact lt_min hδ₁ hδ₂⟩
      · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        linarith
  have hρ1 : ∀ s, ρ s ∈ J := fun s => by
    obtain ⟨u, hu, hd⟩ := hnear s
    exact hJδ (Metric.mem_thickening_iff.2 ⟨u, hu, hd.trans_le (min_le_left _ _)⟩)
  have hρ2 : ∀ q : ℝ × ℝ, (ρ q.1, ρ q.2) ∈ J₂ := fun q => by
    obtain ⟨u, hu, hd⟩ := hnear q.1
    obtain ⟨w, hw, hd'⟩ := hnear q.2
    exact hJ₂δ (Metric.mem_thickening_iff.2 ⟨(u, w), ⟨hu, hw⟩, by
      rw [Prod.dist_eq]
      exact max_lt (hd.trans_le (min_le_right _ _)) (hd'.trans_le (min_le_right _ _))⟩)
  set ρr : Fin S.graph.ribbons → ℝ → ℝ := fun r => if S.graph.annular r = true then id else ρ
    with hρr
  have hρrs : ∀ r, ContDiff ℝ ∞ (ρr r) := fun r => by
    simp only [hρr]
    split_ifs
    · exact contDiff_id
    · exact hρ
  have hρrid : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ρr r =ᶠ[𝓝 s] id := fun r s hs => by
    simp only [hρr]
    split_ifs
    · exact Filter.EventuallyEq.rfl
    · exact hρid s hs
  have hρrv : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ρr r s = s := fun r s hs => (hρrid r s hs).self_of_nhds
  have hρv : ∀ q ∈ unitSquare, ((ρ q.1, ρ q.2) : ℝ × ℝ) = q := fun q hq =>
    Prod.ext (hρid _ hq.1).self_of_nhds (hρid _ hq.2).self_of_nhds
  have hρ2ev : ∀ q ∈ unitSquare, (fun y : ℝ × ℝ => (ρ y.1, ρ y.2)) =ᶠ[𝓝 q] id := fun q hq => by
    filter_upwards [(continuous_fst.tendsto q).eventually (hρid _ hq.1),
      (continuous_snd.tendsto q).eventually (hρid _ hq.2)] with y h1 h2
    exact Prod.ext h1 h2
  have hρ2s : ContDiff ℝ ∞ fun y : ℝ × ℝ => (ρ y.1, ρ y.2) :=
    (hρ.comp contDiff_fst).prodMk (hρ.comp contDiff_snd)
  have hsd : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1,
      spaceDeriv (fun u => S.strand r (ρr r u)) s 1 = spaceDeriv (S.strand r) s 1 := fun r s hs =>
    spaceDeriv_congr ((hρrid r s hs).mono fun u hu => congrArg (S.strand r) hu) 1
  have hpd : ∀ c, ∀ q ∈ unitSquare, ∀ w,
      spaceDeriv (fun y : ℝ × ℝ => S.plaque c (ρ y.1, ρ y.2)) q w =
        spaceDeriv (S.plaque c) q w := fun c q hq w =>
    spaceDeriv_congr ((hρ2ev q hq).mono fun y hy => congrArg (S.plaque c) hy) w
  refine ⟨{
    graph := S.graph
    colouring := S.colouring
    strand := fun r s => S.strand r (ρr r s)
    framing := fun r s => S.framing r (ρr r s)
    plaque := fun c q => S.plaque c (ρ q.1, ρ q.2)
    boundary_covered := fun top a ha => by
      obtain ⟨b, hb, h⟩ := S.boundary_covered top a ha
      exact ⟨b, hb, by rw [hρrv _ _ (level_mem_Icc _), h]⟩
    plaque_upward := fun c q hq => by
      rw [hpd c q hq]
      exact S.plaque_upward c q hq
    strand_contMDiff := fun r => ⟨(S.strand_contMDiff r).1.comp (hρrs r).contMDiff,
      (S.strand_contMDiff r).2.comp (hρrs r)⟩
    framing_contMDiff := fun r => ⟨(S.framing_contMDiff r).1.comp (hρrs r).contMDiff,
      (S.framing_contMDiff r).2.comp (hρrs r)⟩
    plaque_contMDiff := fun c => ⟨(S.plaque_contMDiff c).1.comp hρ2s.contMDiff,
      (S.plaque_contMDiff c).2.comp hρ2s⟩
    framing_independent := fun r s hs => by
      rw [hsd r s hs, hρrv r s hs]
      exact S.framing_independent r s hs
    plaque_immersion := fun c q hq => by
      rw [funext (hpd c q hq)]
      exact S.plaque_immersion c q hq
    annular_periodic := fun r hr => by
      have e : ρr r = id := by simp [hρr, hr]
      simp only [e, id_eq]
      exact S.annular_periodic r hr
    strand_injective := fun r r' s s' hs hs' h =>
      S.strand_injective r r' s s' hs hs' (by rwa [hρrv r s hs, hρrv r' s' hs'] at h)
    plaque_injective := fun c c' q q' hq hq' h =>
      S.plaque_injective c c' q q' hq hq' (by rwa [hρv q hq, hρv q' hq'] at h)
    strand_plaque := fun r c s q hs hq h =>
      S.strand_plaque r c s q hs hq (by rwa [hρrv r s hs, hρv q hq] at h)
    legs_attached := fun c top => by
      obtain ⟨xs, h1, h2, h3⟩ := S.legs_attached c top
      refine ⟨xs, h1, h2, ?_⟩
      rw [List.forall₂_iff_zip] at h3 ⊢
      refine ⟨h3.1, fun {b x} hbx => ?_⟩
      have hx := h2 x (List.of_mem_zip hbx).2
      have hq : ((x, level top) : ℝ × ℝ) ∈ unitSquare :=
        ⟨⟨hx.1.le, hx.2.le⟩, level_mem_Icc top⟩
      have h := h3.2 hbx
      unfold IsSurfaceLegAt at h ⊢
      dsimp only
      rw [hsd _ _ (level_mem_Icc _), hpd c _ hq, hpd c _ hq, hρrv _ _ (level_mem_Icc _),
        hρv _ hq]
      exact h
    strand_mem := fun r s hs h => by
      rw [hρrv r s hs]
      exact S.strand_mem r s hs h
    plaque_mem := fun c q hq => by
      rw [hρv q hq]
      exact S.plaque_mem c q hq
    free_end := fun b hb => by
      obtain ⟨top, a, ha, h1, h2, h3, h4, h5⟩ := S.free_end b hb
      refine ⟨top, a, ha, h1, h2, ?_⟩
      unfold IsSurfaceVerticalEnd
      dsimp only
      rw [hρrv _ _ (level_mem_Icc _)]
      refine ⟨h3, h4, ?_⟩
      filter_upwards [h5, self_mem_nhdsWithin] with s hs hsI
      rw [hρrv _ _ hsI]
      exact hs }, ?_, fun r s => ?_, fun c q => ?_⟩
  · refine Prod.ext ?_ ?_
    · ext z
      simp only [figure, mem_ofPred_eq]
      refine exists_congr fun r => exists_congr fun s => and_congr_right fun hs => ?_
      rw [hρrv r s hs, hsd r s hs]
    · simp only [figure]
      refine congrArg range (funext fun c => Prod.ext (funext fun q => ?_) rfl)
      exact congrArg (S.plaque c) (hρv q q.2)
  · show (S.strand r (ρr r s)).1 ∈ U
    by_cases hr : S.graph.annular r = true
    · have e : S.strand r s = S.strand r (Int.fract s) := by
        rw [Int.fract, ← mul_one ((⌊s⌋ : ℝ)), (S.annular_periodic r hr).1.sub_int_mul_eq]
      simp only [hρr, if_pos hr, id_eq, e]
      exact S.strand_fst_mem r ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    · simp only [hρr, if_neg hr]
      exact mem_iInter.1 (hρ1 s) r
  · exact mem_iInter.1 (hρ2 q) c

end RibbonGraphB

end
