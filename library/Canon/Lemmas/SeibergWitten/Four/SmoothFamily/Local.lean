/-
Smoothness of a family of Seiberg-Witten configurations is local.
-/
import Canon.Lemmas.SeibergWitten.Four.SmoothTopology

/-!
# Smooth families of configurations in dimension four

A family of configurations is smooth as soon as near every parameter and every point its
connection forms and spinor coordinates are jointly smooth in one frame and one chart there: a
change of frame adds to the connection forms a form that does not depend on the connection and
multiplies spinor coordinates by a smooth matrix, and a change of chart pulls back by a
diffeomorphism.

## Main results

* `Manifold.SpincStructureFour.Configuration.formRead_change`: change of frame and chart of
  connection forms.
* `Manifold.SpincStructureFour.Configuration.spinorRead_change`: the same for spinors.
* `Manifold.SpincStructureFour.contMDiffOn_prod_self_iff`: parameters in a normed space.
* `Manifold.SpincStructureFour.isSmoothFamily_of_local`: smoothness is local.
-/

open Set Filter Metric Bundle Matrix
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace Manifold.SpincStructureFour

open FloerAnalysis.PathSpace (change changeDomain)

private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}

namespace Configuration

/-- Connection forms in another frame and chart, through those of a configuration `c₀`. -/
theorem formRead_change (c c₀ : Configuration S) {i j : S.Index} {x₀ x₁ : M} {y : E4}
    (hy : y ∈ changeDomain E4 x₀ x₁) (hi : (extChartAt (𝓡 4) x₀).symm y ∈ S.baseSet i)
    (hj : (extChartAt (𝓡 4) x₀).symm y ∈ S.baseSet j) :
    c.formRead i x₀ y = changePullback ℝ 1 x₀ x₁ y (c.formRead j x₁ (change x₀ x₁ y) +
      (c₀.formRead i x₁ (change x₀ x₁ y) - c₀.formRead j x₁ (change x₀ x₁ y))) := by
  simp only [formRead]
  rw [formInChart_change _ hy]
  refine congrArg _ (ContinuousAlternatingMap.ext fun v => ?_)
  have hs : (extChartAt (𝓡 4) x₁).symm (change x₀ x₁ y) = (extChartAt (𝓡 4) x₀).symm y :=
    (extChartAt (𝓡 4) x₁).left_inv hy.2
  have := c.connection.form_sub_form_eq c₀.connection (hs.symm ▸ hi) (hs.symm ▸ hj)
    fun k => tangentCoordChange (𝓡 4) x₁ ((extChartAt (𝓡 4) x₁).symm (change x₀ x₁ y))
      ((extChartAt (𝓡 4) x₁).symm (change x₀ x₁ y)) (v k)
  simp only [ContinuousAlternatingMap.add_apply, ContinuousAlternatingMap.sub_apply,
    formInChart_apply] at this ⊢
  linarith

/-- Spinor coordinates in another frame and chart. -/
theorem spinorRead_change (c : Configuration S) {i j : S.Index} {x₀ x₁ : M} {y : E4}
    (hy : y ∈ changeDomain E4 x₀ x₁) (hi : (extChartAt (𝓡 4) x₀).symm y ∈ S.baseSet i)
    (hj : (extChartAt (𝓡 4) x₀).symm y ∈ S.baseSet j) :
    c.spinorRead i x₀ y =
      S.coordPlus i j ((extChartAt (𝓡 4) x₀).symm y) *ᵥ c.spinorRead j x₁ (change x₀ x₁ y) := by
  have hs : (extChartAt (𝓡 4) x₁).symm (change x₀ x₁ y) = (extChartAt (𝓡 4) x₀).symm y :=
    (extChartAt (𝓡 4) x₁).left_inv hy.2
  simp only [spinorRead, plusCoord, hs]
  rw [mulVec_mulVec, S.coordPlus_mul i j _ _ ⟨⟨hi, hj⟩, S.mem_baseSet_at _⟩]

end Configuration

/-- Smoothness on a product of normed spaces in the sense of manifolds is the usual one. -/
theorem contMDiffOn_prod_self_iff {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : P × E4 → G} {s : Set (P × E4)} :
    ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, E4)) 𝓘(ℝ, G) ∞ f s ↔ ContDiffOn ℝ ∞ f s := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffOn_iff_contDiffOn]


variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ F H} {P : Type*} [TopologicalSpace P] [ChartedSpace H P]
  {c : P → Configuration S} {W : Set P}

/-- **Smoothness of families is local.** -/
theorem isSmoothFamily_of_local
    (h : ∀ p ∈ W, ∀ x : M, ∃ (i : S.Index) (x₀ : M), x ∈ S.baseSet i ∧
      x ∈ (extChartAt (𝓡 4) x₀).source ∧
      ContMDiffWithinAt (J.prod 𝓘(ℝ, E4)) 𝓘(ℝ, E4 [⋀^Fin 1]→L[ℝ] ℝ) ∞
        (fun q : P × E4 => (c q.1).formRead i x₀ q.2) (W ×ˢ S.chartDomain i x₀)
        (p, extChartAt (𝓡 4) x₀ x) ∧
      ContMDiffWithinAt (J.prod 𝓘(ℝ, E4)) 𝓘(ℝ, Fin 2 → ℂ) ∞
        (fun q : P × E4 => (c q.1).spinorRead i x₀ q.2) (W ×ˢ S.chartDomain i x₀)
        (p, extChartAt (𝓡 4) x₀ x)) :
    IsSmoothFamily J c W := by
  have key : ∀ i x₀, ∀ p ∈ W, ∀ y ∈ S.chartDomain i x₀,
      ContMDiffWithinAt (J.prod 𝓘(ℝ, E4)) 𝓘(ℝ, E4 [⋀^Fin 1]→L[ℝ] ℝ) ∞
        (fun q : P × E4 => (c q.1).formRead i x₀ q.2) (W ×ˢ S.chartDomain i x₀) (p, y) ∧
      ContMDiffWithinAt (J.prod 𝓘(ℝ, E4)) 𝓘(ℝ, Fin 2 → ℂ) ∞
        (fun q : P × E4 => (c q.1).spinorRead i x₀ q.2) (W ×ˢ S.chartDomain i x₀) (p, y) := by
    intro i x₀ p hp y hy
    obtain ⟨j, x₁, hj, hx₁, hform, hspin⟩ := h p hp ((extChartAt (𝓡 4) x₀).symm y)
    set V : Set E4 := S.chartDomain i x₀ ∩ changeDomain E4 x₀ x₁ ∩ S.chartDomain j x₀ with hV
    have hVo : IsOpen V := ((S.isOpen_chartDomain i x₀).inter
      (FloerAnalysis.PathSpace.isOpen_changeDomain x₀ x₁)).inter (S.isOpen_chartDomain j x₀)
    have hyV : y ∈ V := ⟨⟨hy, hy.1, hx₁⟩, hy.1, hj⟩
    have hchange : ContDiffOn ℝ ∞ (change x₀ x₁) V :=
      (FloerAnalysis.PathSpace.contDiffOn_change x₀ x₁).mono fun z hz => hz.1.2
    have hsymm : ∀ z ∈ V, (extChartAt (𝓡 4) x₁).symm (change x₀ x₁ z) =
        (extChartAt (𝓡 4) x₀).symm z := fun z hz => (extChartAt (𝓡 4) x₁).left_inv hz.1.2.2
    have hdom : ∀ z ∈ V, change x₀ x₁ z ∈ S.chartDomain i x₁ ∧
        change x₀ x₁ z ∈ S.chartDomain j x₁ := fun z hz =>
      ⟨⟨(FloerAnalysis.PathSpace.change_mem hz.1.2).1,
          by rw [mem_preimage, hsymm z hz]; exact hz.1.1.2⟩,
        (FloerAnalysis.PathSpace.change_mem hz.1.2).1,
          by rw [mem_preimage, hsymm z hz]; exact hz.2.2⟩
    have hy' : extChartAt (𝓡 4) x₁ ((extChartAt (𝓡 4) x₀).symm y) = change x₀ x₁ y := rfl
    rw [hy'] at hform hspin
    have hsnd : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E4 → G},
        ContDiffOn ℝ ∞ f V →
        ContMDiffWithinAt (J.prod 𝓘(ℝ, E4)) 𝓘(ℝ, G) ∞ (fun q : P × E4 => f q.2) (W ×ˢ V)
          (p, y) :=
      fun hf => (hf.contMDiffOn y hyV).comp (p, y)
        contMDiffWithinAt_snd fun q (hq : q ∈ W ×ˢ V) => hq.2
    have hmove : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : P × E4 → G},
        ContMDiffWithinAt (J.prod 𝓘(ℝ, E4)) 𝓘(ℝ, G) ∞ f (W ×ˢ S.chartDomain j x₁)
          (p, change x₀ x₁ y) →
        ContMDiffWithinAt (J.prod 𝓘(ℝ, E4)) 𝓘(ℝ, G) ∞
          (fun q : P × E4 => f (q.1, change x₀ x₁ q.2)) (W ×ˢ V) (p, y) :=
      fun hf => hf.comp (p, y) (contMDiffWithinAt_fst.prodMk (hsnd hchange))
        fun q (hq : q ∈ W ×ˢ V) => show (q.1, change x₀ x₁ q.2) ∈ W ×ˢ S.chartDomain j x₁ from
          ⟨hq.1, (hdom _ hq.2).2⟩
    have hnhds : W ×ˢ V ∈ 𝓝[W ×ˢ S.chartDomain i x₀] (p, y) := by
      rw [nhdsWithin_prod_eq]
      exact prod_mem_prod self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hVo.mem_nhds hyV))
    constructor
    · refine ContMDiffWithinAt.mono_of_mem_nhdsWithin ?_ hnhds
      refine ((hsnd ((contDiffOn_changePullback ℝ 1 x₀ x₁).mono fun z hz => hz.1.2)).clm_apply
        ((hmove hform).add (hsnd ((((c p).contDiffOn_formRead i x₁).comp hchange
          fun z hz => (hdom z hz).1).sub (((c p).contDiffOn_formRead j x₁).comp hchange
          fun z hz => (hdom z hz).2))))).congr (fun q hq => ?_) ?_
      · exact (c q.1).formRead_change (c p) hq.2.1.2 hq.2.1.1.2 hq.2.2.2
      · exact (c p).formRead_change (c p) hyV.1.2 hyV.1.1.2 hyV.2.2
    · refine ContMDiffWithinAt.mono_of_mem_nhdsWithin ?_ hnhds
      have hL : ∀ a b, ContDiffOn ℝ ∞
          (fun z => S.coordPlus i j ((extChartAt (𝓡 4) x₀).symm z) a b) V := fun a b =>
        contMDiffOn_iff_contDiffOn.1 ((S.contMDiffOn_coordPlus i j a b).comp
          ((contMDiffOn_extChartAt_symm x₀).mono fun _ hz => hz.1.1.1)
          fun z hz => ⟨hz.1.1.2, hz.2.2⟩)
      refine (contMDiffWithinAt_pi_space.2 fun a => ?_).congr (fun q hq =>
        (c q.1).spinorRead_change hq.2.1.2 hq.2.1.1.2 hq.2.2.2)
        ((c p).spinorRead_change hyV.1.2 hyV.1.1.2 hyV.2.2)
      simp only [mulVec, dotProduct]
      exact ContMDiffWithinAt.sum fun b _ =>
        ((contDiff_fst.mul contDiff_snd).contMDiff (n := ∞)).contMDiffAt.comp_contMDiffWithinAt
          (p, y) ((hsnd (hL a b)).prodMk_space (contMDiffWithinAt_pi_space.1 (hmove hspin) b))
  refine ⟨fun i x₀ => fun q hq => (key i x₀ q.1 hq.1 q.2 hq.2).1, fun i q hq => ?_⟩
  have hx := mem_extChartAt_source (I := 𝓡 4) q.2
  have h1 := (key i q.2 q.1 hq.1 _ (extChartAt_mem_chartDomain hx hq.2)).2
  have h2 : ContMDiffWithinAt (J.prod (𝓡 4)) (J.prod 𝓘(ℝ, E4)) ∞
      (fun r : P × M => (r.1, extChartAt (𝓡 4) q.2 r.2))
      (W ×ˢ (S.baseSet i ∩ (extChartAt (𝓡 4) q.2).source)) q :=
    contMDiffWithinAt_fst.prodMk ((contMDiffAt_extChartAt.contMDiffWithinAt
      (s := S.baseSet i ∩ (extChartAt (𝓡 4) q.2).source)).comp q contMDiffWithinAt_snd
      fun r hr => hr.2)
  have h3 := (h1.comp q h2 fun r (hr : r ∈ W ×ˢ (S.baseSet i ∩ (extChartAt (𝓡 4) q.2).source)) =>
    show (r.1, extChartAt (𝓡 4) q.2 r.2) ∈ W ×ˢ S.chartDomain i q.2 from
      ⟨hr.1, extChartAt_mem_chartDomain hr.2.2 hr.2.1⟩).congr
    (f₁ := fun r : P × M => S.plusCoord i (c r.1).spinor.1 r.2) (fun r hr => ?_) ?_
  · refine ContMDiffWithinAt.mono_of_mem_nhdsWithin h3 ?_
    rw [← Prod.mk.eta (p := q), nhdsWithin_prod_eq]
    exact prod_mem_prod self_mem_nhdsWithin (inter_mem self_mem_nhdsWithin
      (mem_nhdsWithin_of_mem_nhds (extChartAt_source_mem_nhds q.2)))
  · simp only [Function.comp_apply, Configuration.spinorRead,
      (extChartAt (𝓡 4) q.2).left_inv hr.2.2]
  · simp only [Function.comp_apply, Configuration.spinorRead,
      (extChartAt (𝓡 4) q.2).left_inv hx]

end Manifold.SpincStructureFour
