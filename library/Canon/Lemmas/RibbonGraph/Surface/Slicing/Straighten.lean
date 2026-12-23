/-
Straightening the regular levels of a ribbon diagram over a surface.
-/
import Canon.Lemmas.RibbonGraph.Surface.Slicing.Level
import Canon.Lemmas.RibbonGraph.Surface.Slicing.StraightenCoords
import Canon.Lemmas.RibbonGraph.Surface.LevelMap
import Canon.Lemmas.RibbonGraph.Surface.Generic.Push
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Separation.Hausdorff

/-!
# Straightening regular levels

A regular level strictly between the bottom and the top of a ribbon diagram becomes straight
under a motion of `M × ℝ` which moves each horizontal surface in itself and is the identity
outside a small compact neighbourhood of the crossings. Near a crossing the motion is read in
the chart at the point of the surface, where it is affine in each plane.

## Main definitions

* `RibbonGraphB.IsHorizontalMotion`: a motion of `M × ℝ` along the horizontal surfaces.

## Main statements

* `RibbonGraphB.SurfaceDiagram.exists_straightening`: the motion which straightens a level.
* `RibbonGraphB.SurfaceDiagram.isStraightLevel_mapSpace`: the image of the diagram under it is
  straight at the level.
-/

open CategoryTheory MonoidalCategory Set Function Filter Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- A smooth motion of `M × ℝ` from the identity by injective maps which keep the height and the
orientation, supported in a compact set. -/
structure IsHorizontalMotion (F : ℝ → M × ℝ → M × ℝ) (K : Set (M × ℝ)) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
    (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => F z.1 z.2)
  zero : ∀ x, F 0 x = x
  isCompact : IsCompact K
  eq_self : ∀ t, ∀ x ∉ K, F t x = x
  snd_eq : ∀ t x, (F t x).2 = x.2
  injective : ∀ t, Injective (F t)
  det3_pos : ∀ t x, 0 < det3 (spaceMapDeriv (F t) x (1, 0, 0)) (spaceMapDeriv (F t) x (0, 1, 0))
    (spaceMapDeriv (F t) x (0, 0, 1))

namespace IsHorizontalMotion

variable {F G : ℝ → M × ℝ → M × ℝ} {K L : Set (M × ℝ)}

/-- The motion that stands still. -/
theorem refl : IsHorizontalMotion (M := M) (fun _ x => x) ∅ where
  contMDiff := contMDiff_snd
  zero _ := rfl
  isCompact := isCompact_empty
  eq_self _ _ _ := rfl
  snd_eq _ _ := rfl
  injective _ := injective_id
  det3_pos _ x := by simp [spaceMapDeriv_id, det3]

/-- Each map of the motion is smooth. -/
theorem contMDiff_apply (hF : IsHorizontalMotion F K) (t : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (F t) :=
  hF.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)

/-- A point that the motion moves into its support lies in it. -/
theorem apply_mem_iff (hF : IsHorizontalMotion F K) (t : ℝ) {x : M × ℝ} :
    F t x ∈ K ↔ x ∈ K := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> by_contra hn
  · exact hn (hF.eq_self t x hn ▸ h)
  · exact hn ((hF.injective t (hF.eq_self t _ hn)).symm ▸ h)

/-- The differential of each map of the motion keeps the vertical component. -/
theorem spaceMapDeriv_height (hF : IsHorizontalMotion F K) (t : ℝ) (x : M × ℝ) (v : ℝ × ℝ × ℝ) :
    (spaceMapDeriv (F t) x v).2.2 = v.2.2 := by
  have h : (fun y => (F t y).2) = Prod.snd := funext (hF.snd_eq t)
  show mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun y => (F t y).2) x
    ((v.1, v.2.1), v.2.2) = v.2.2
  rw [h, mfderiv_snd]
  rfl

/-- One motion after another is a motion supported in the union of their supports. -/
theorem comp (hG : IsHorizontalMotion G L) (hF : IsHorizontalMotion F K) :
    IsHorizontalMotion (fun t x => G t (F t x)) (K ∪ L) where
  contMDiff := hG.contMDiff.comp (contMDiff_fst.prodMk hF.contMDiff)
  zero x := by rw [hF.zero, hG.zero]
  isCompact := hF.isCompact.union hG.isCompact
  eq_self t x hx := by
    rw [hF.eq_self t x fun h => hx (Or.inl h), hG.eq_self t x fun h => hx (Or.inr h)]
  snd_eq t x := by rw [hG.snd_eq, hF.snd_eq]
  injective t := (hG.injective t).comp (hF.injective t)
  det3_pos t x := by
    have e : ∀ v, spaceMapDeriv (fun y => G t (F t y)) x v =
        spaceMapCLM (G t) (F t x) (spaceMapDeriv (F t) x v) := fun v =>
      spaceMapDeriv_comp ((hG.contMDiff_apply t).mdifferentiableAt (by simp))
        ((hF.contMDiff_apply t).mdifferentiableAt (by simp)) v
    rw [e, e, e, det3_map]
    exact mul_pos (hG.det3_pos t _) (hF.det3_pos t x)

end IsHorizontalMotion

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]

/-- The horizontal part of the differential of a map of `M × ℝ` which is read in a chart as a
map `Φ` of the height and the point of the plane. -/
theorem tangentCoordChange_spaceMapDeriv {Θ : M × ℝ → M × ℝ} {q : M × ℝ} {x : M}
    {Φ : ℝ × ℝ × ℝ → ℝ × ℝ}
    (hΘ : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Θ q)
    (hq : q.1 ∈ (chartAt (ℝ × ℝ) x).source) (hΘq : (Θ q).1 ∈ (chartAt (ℝ × ℝ) x).source)
    (h : ∀ᶠ y in 𝓝 q, chartAt (ℝ × ℝ) x (Θ y).1 = Φ (y.2, chartAt (ℝ × ℝ) x y.1))
    (hΦ : DifferentiableAt ℝ Φ (q.2, chartAt (ℝ × ℝ) x q.1)) (v : ℝ × ℝ × ℝ) :
    tangentCoordChange 𝓘(ℝ, ℝ × ℝ) (Θ q).1 x (Θ q).1
        ((spaceMapDeriv Θ q v).1, (spaceMapDeriv Θ q v).2.1) =
      fderiv ℝ Φ (q.2, chartAt (ℝ × ℝ) x q.1)
        (v.2.2, tangentCoordChange 𝓘(ℝ, ℝ × ℝ) q.1 x q.1 (v.1, v.2.1)) := by
  have hl : mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ)
      (fun y => chartAt (ℝ × ℝ) x (Θ y).1) q ((v.1, v.2.1), v.2.2) =
      tangentCoordChange 𝓘(ℝ, ℝ × ℝ) (Θ q).1 x (Θ q).1
        ((spaceMapDeriv Θ q v).1, (spaceMapDeriv Θ q v).2.1) := by
    refine (mfderiv_comp_apply (g := chartAt (ℝ × ℝ) x) q
      (mdifferentiableAt_atlas (chart_mem_atlas _ _) hΘq) hΘ.fst _).trans ?_
    rw [mfderiv_chartAt_eq_tangentCoordChange hΘq]
    rfl
  have hfst : HasMFDerivAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ)
      (fun y : M × ℝ => chartAt (ℝ × ℝ) x y.1) q
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (chartAt (ℝ × ℝ) x) q.1).comp
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) :=
    (mdifferentiableAt_atlas (chart_mem_atlas _ _) hq).hasMFDerivAt.comp q (hasMFDerivAt_fst q)
  have hsnd := hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ)) q
  have hpair : HasMFDerivAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y : M × ℝ => ((y.2, chartAt (ℝ × ℝ) x y.1) : ℝ × ℝ × ℝ)) q
      ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).prod
        ((mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (chartAt (ℝ × ℝ) x) q.1).comp
          (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))) :=
    ⟨hsnd.1.prodMk hfst.1, hsnd.2.prodMk hfst.2⟩
  rw [← hl, Filter.EventuallyEq.mfderiv_eq h,
    show (fun y : M × ℝ => Φ (y.2, chartAt (ℝ × ℝ) x y.1)) =
      Φ ∘ fun y => (y.2, chartAt (ℝ × ℝ) x y.1) from rfl,
    (HasMFDerivAt.comp q hΦ.hasFDerivAt.hasMFDerivAt hpair).mfderiv]
  show fderiv ℝ Φ _ (v.2.2, mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (chartAt (ℝ × ℝ) x) q.1
    ((v.1, v.2.1) : ℝ × ℝ)) = _
  rw [mfderiv_chartAt_eq_tangentCoordChange hq]
  rfl

variable [IsOrientedAtlas M] [T2Space M]

/-- A contracting motion of each plane, supported in the image of a chart, is read through the
chart as a motion of `M × ℝ` along the horizontal surfaces. -/
theorem exists_chart_motion (x : M) {D : ℝ × ℝ × ℝ → ℝ × ℝ} (hD : ContDiff ℝ ∞ D) {l δ R : ℝ}
    (hR : Metric.closedBall (chartAt (ℝ × ℝ) x x) R ⊆ (chartAt (ℝ × ℝ) x).target)
    (hD0 : ∀ z : ℝ × ℝ × ℝ,
      z.2 ∉ Metric.closedBall (chartAt (ℝ × ℝ) x x) R ∨ δ < |z.1 - l| → D z = 0)
    (hDL : ∀ h, LipschitzWith (1 / 2) fun u => D (h, u)) :
    ∃ G : ℝ → M × ℝ → M × ℝ,
      IsHorizontalMotion G (((chartAt (ℝ × ℝ) x).symm ''
        Metric.closedBall (chartAt (ℝ × ℝ) x x) R) ×ˢ Metric.closedBall l δ) ∧
      ∀ q : M × ℝ, q.1 ∈ (chartAt (ℝ × ℝ) x).source →
        (G 1 q).1 ∈ (chartAt (ℝ × ℝ) x).source ∧ chartAt (ℝ × ℝ) x (G 1 q).1 =
          chartAt (ℝ × ℝ) x q.1 + D (q.2, chartAt (ℝ × ℝ) x q.1) := by
  classical
  set e := chartAt (ℝ × ℝ) x with he
  set B := Metric.closedBall (e x) R with hB
  set τ : ℝ → ℝ := fun t => Real.smoothTransition t with hτ
  have hτm : ∀ t, τ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  set g : ℝ → ℝ → M → M := fun t h p =>
    if p ∈ e.source then e.symm (e p + τ t • D (h, e p)) else p with hg
  -- each map of the plane carries the image of the chart into itself
  have htarget : ∀ t h, ∀ u ∈ e.target, u + τ t • D (h, u) ∈ e.target := by
    intro t h u hu
    by_cases hub : u ∈ B
    · refine hR ?_
      by_contra hn
      set w := u + τ t • D (h, u) with hw
      have h0 : D (h, w) = 0 := hD0 (h, w) (Or.inl hn)
      have h1 : w = u := add_smul_injective (hDL h) (hτm t)
        (show w + τ t • D (h, w) = w by rw [h0, smul_zero, add_zero])
      exact hn (h1 ▸ hub)
    · rw [hD0 (h, u) (Or.inl hub), smul_zero, add_zero]
      exact hu
  have hgs : ∀ t h, ∀ p ∈ e.source,
      g t h p ∈ e.source ∧ e (g t h p) = e p + τ t • D (h, e p) := by
    intro t h p hp
    simp only [hg, if_pos hp]
    exact ⟨e.map_target (htarget t h _ (e.map_source hp)),
      e.right_inv (htarget t h _ (e.map_source hp))⟩
  have hgi : ∀ t h, Injective (g t h) := by
    intro t h p p' hpp
    by_cases hp : p ∈ e.source <;> by_cases hp' : p' ∈ e.source
    · refine e.injOn hp hp' (add_smul_injective (hDL h) (hτm t) ?_)
      show e p + τ t • D (h, e p) = e p' + τ t • D (h, e p')
      rw [← (hgs t h p hp).2, ← (hgs t h p' hp').2, hpp]
    · refine absurd ?_ hp'
      rw [show p' = g t h p' from (if_neg hp').symm, ← hpp]
      exact (hgs t h p hp).1
    · refine absurd ?_ hp
      rw [show p = g t h p from (if_neg hp).symm, hpp]
      exact (hgs t h p' hp').1
    · simpa only [hg, if_neg hp, if_neg hp'] using hpp
  set K : Set (M × ℝ) := (e.symm '' B) ×ˢ Metric.closedBall l δ with hK
  have hKc : IsCompact K :=
    (((isCompact_closedBall _ _).image_of_continuousOn (e.continuousOn_symm.mono hR))).prod
      (isCompact_closedBall _ _)
  set G : ℝ → M × ℝ → M × ℝ := fun t => levelMap (g t) id id with hG
  have hG1 : ∀ t q, G t q = (g t q.2 q.1, q.2) := fun t q => rfl
  have hoff : ∀ t, ∀ q ∉ K, G t q = q := by
    intro t q hq
    by_cases hp : q.1 ∈ e.source
    · have h0 : D (q.2, e q.1) = 0 := by
        refine hD0 _ ?_
        by_contra hn
        simp only [not_or, not_not, not_lt] at hn
        exact hq ⟨⟨e q.1, hn.1, e.left_inv hp⟩,
          Metric.mem_closedBall.2 (Real.dist_eq _ _ ▸ hn.2)⟩
      refine Prod.ext ?_ rfl
      show g t q.2 q.1 = q.1
      simp only [hg, if_pos hp, h0, smul_zero, add_zero, e.left_inv hp]
    · exact Prod.ext (show g t q.2 q.1 = q.1 from if_neg hp) rfl
  have hsm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × M × ℝ => G z.1 z.2) := by
    intro z
    by_cases hz : z.2 ∈ K
    · set O : Set (ℝ × M × ℝ) := {z | z.2.1 ∈ e.source} with hO
      have hOo : IsOpen O := e.open_source.preimage (continuous_fst.comp continuous_snd)
      have hzO : z ∈ O := by
        obtain ⟨⟨u, hu, hu'⟩, -⟩ := hz
        show z.2.1 ∈ e.source
        rw [← hu']
        exact e.map_target (hR hu)
      have hp : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ × ℝ) ∞
          (fun z : ℝ × M × ℝ => e z.2.1) O :=
        (contMDiffOn_chart (x := x)).comp
          (contMDiff_fst.comp contMDiff_snd).contMDiffOn fun z hz => hz
      have hu : ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ × ℝ) ∞
          (fun z : ℝ × M × ℝ => e z.2.1 + τ z.1 • D (z.2.2, e z.2.1)) O :=
        hp.add (((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).contMDiff.comp
          contMDiff_fst).contMDiffOn.smul (hD.contMDiff.comp_contMDiffOn
            ((contMDiff_snd.comp contMDiff_snd).contMDiffOn.prodMk_space hp)))
      have hw := (((contMDiffOn_chart_symm (x := x)).comp hu fun z hz =>
        htarget _ _ _ (e.map_source hz)).prodMk
          (contMDiff_snd.comp contMDiff_snd).contMDiffOn).contMDiffAt (hOo.mem_nhds hzO)
      exact hw.congr_of_eventuallyEq (eventually_of_mem (hOo.mem_nhds hzO) fun z hz =>
        Prod.ext (show g z.1 z.2.2 z.2.1 = _ from if_pos hz) rfl)
    · exact contMDiffAt_snd.congr_of_eventuallyEq (eventually_of_mem
        ((hKc.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds hz) fun w hw =>
          hoff _ _ hw)
  refine ⟨G, ⟨hsm, fun q => ?_, hKc, hoff, fun t q => rfl, fun t => ?_, fun t q => ?_⟩,
    fun q hq => ?_⟩
  · by_cases hp : q.1 ∈ e.source
    · refine Prod.ext ?_ rfl
      show g 0 q.2 q.1 = q.1
      simp only [hg, hτ, if_pos hp, Real.smoothTransition.zero, zero_smul, add_zero, e.left_inv hp]
    · exact Prod.ext (show g 0 q.2 q.1 = q.1 from if_neg hp) rfl
  · intro q q' h
    have h2 : q.2 = q'.2 := (congrArg Prod.snd h :)
    have h1 : g t q.2 q.1 = g t q'.2 q'.1 := (congrArg Prod.fst h :)
    rw [← h2] at h1
    exact Prod.ext (hgi _ _ h1) h2
  · by_cases hq : q ∈ K
    swap
    · have h : ∀ᶠ y in 𝓝 q, G t y = y :=
        eventually_of_mem (hKc.isClosed.isOpen_compl.mem_nhds hq) fun y hy => hoff t y hy
      simp [spaceMapDeriv_of_eventually_eq_id h, det3]
    obtain ⟨⟨u, hu, hu'⟩, -⟩ := hq
    have hp : q.1 ∈ e.source := hu' ▸ e.map_target (hR hu)
    set Φ : ℝ × ℝ × ℝ → ℝ × ℝ := fun z => z.2 + τ t • D z with hΦ
    have hΦd : DifferentiableAt ℝ Φ (q.2, e q.1) :=
      differentiableAt_snd.add ((hD.differentiable (by simp)).differentiableAt.const_smul (τ t))
    have hsmt : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (G t) :=
      hsm.comp (contMDiff_const.prodMk contMDiff_id)
    have hev : ∀ᶠ y in 𝓝 q, e (G t y).1 = Φ (y.2, e y.1) :=
      eventually_of_mem ((e.open_source.preimage continuous_fst).mem_nhds hp)
        fun y hy => (hgs t y.2 y.1 hy).2
    have hg0 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
        (fun z : ℝ × M => g t z.1 z.2) :=
      contMDiff_fst.comp (hsmt.comp (contMDiff_snd.prodMk contMDiff_fst))
    set L : ℝ × ℝ →L[ℝ] ℝ × ℝ := mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (g t q.2) q.1 with hL
    set A : ℝ × ℝ →L[ℝ] ℝ × ℝ := fderiv ℝ (fun u => D (q.2, u)) (e q.1) with hA
    set T : ℝ × ℝ →L[ℝ] ℝ × ℝ := tangentCoordChange 𝓘(ℝ, ℝ × ℝ) q.1 x q.1 with hT
    set T' : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      tangentCoordChange 𝓘(ℝ, ℝ × ℝ) (g t q.2 q.1) x (g t q.2 q.1) with hT'
    have key : T'.comp L = (ContinuousLinearMap.id ℝ (ℝ × ℝ) + τ t • A).comp T := by
      refine ContinuousLinearMap.ext fun w => ?_
      have h1 : spaceMapDeriv (G t) q (w.1, w.2, 0) = mapDeriv (g t q.2) q.1 (w.1, w.2, 0) :=
        spaceMapCLM_levelMap_horizontal hg0 contDiff_id contDiff_id q w.1 w.2
      have h2 := tangentCoordChange_spaceMapDeriv (hsmt.mdifferentiableAt (by simp)) hp
        (hgs t q.2 q.1 hp).1 hev hΦd (w.1, w.2, 0)
      rw [h1] at h2
      have h3 : HasFDerivAt (fun u => Φ (q.2, u))
          (ContinuousLinearMap.id ℝ (ℝ × ℝ) + τ t • A) (e q.1) :=
        (hasFDerivAt_id _).add (HasFDerivAt.const_smul (c := τ t) (((hD.comp
          (contDiff_const.prodMk contDiff_id)).differentiable (by simp)).differentiableAt.hasFDerivAt
            : HasFDerivAt (fun u => D (q.2, u)) A (e q.1)))
      have h4 := (hΦd.hasFDerivAt.comp (e q.1) (hasFDerivAt_prodMk_right q.2 (e q.1))).unique h3
      exact h2.trans (congrArg (fun Z : ℝ × ℝ →L[ℝ] ℝ × ℝ => Z (T w)) h4 :)
    have hdetA : 0 < (ContinuousLinearMap.id ℝ (ℝ × ℝ) + τ t • A).det :=
      det_id_add_smul_pos ((norm_fderiv_le_of_lipschitz ℝ (hDL q.2)).trans_lt (by norm_num))
        (hτm t)
    have hmul : T'.det * L.det = (ContinuousLinearMap.id ℝ (ℝ × ℝ) + τ t • A).det * T.det := by
      have := congrArg (fun Z : ℝ × ℝ →L[ℝ] ℝ × ℝ => LinearMap.det (Z : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ)) key
      show LinearMap.det _ * LinearMap.det _ = LinearMap.det _ * LinearMap.det _
      rw [← LinearMap.det_comp, ← LinearMap.det_comp]
      exact this
    have hTp : 0 < T.det := det_tangentCoordChange_self_pos rfl hp
    have hTp' : 0 < T'.det := det_tangentCoordChange_self_pos rfl (hgs t q.2 q.1 hp).1
    have hLp : 0 < L.det := pos_of_mul_pos_right (hmul ▸ mul_pos hdetA hTp) hTp'.le
    show 0 < det3 (spaceMapCLM (G t) q (1, 0, 0)) (spaceMapCLM (G t) q (0, 1, 0))
      (spaceMapCLM (G t) q (0, 0, 1))
    rw [hG, det3_spaceMapCLM_levelMap hg0 contDiff_id contDiff_id, deriv_id, mul_one]
    exact hLp
  · obtain ⟨h1, h2⟩ := hgs 1 q.2 q.1 hq
    refine ⟨h1, ?_⟩
    rw [show (G 1 q).1 = g 1 q.2 q.1 from rfl, h2]
    simp [hτ, Real.smoothTransition.one]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {U : Opens M}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

namespace SurfaceDiagram

omit [T2Space M] in
/-- A ribbon and its framing read in the chart at one of its points, with the framing moved
along the velocity to the horizontal plane: where the speed is not zero this vector is not
zero. -/
theorem exists_crossing_reading (S : SurfaceDiagram U A B) (r : Fin S.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hne : S.speed r s ≠ 0) :
    ∃ (I : Set ℝ) (N : ℝ → ℝ × ℝ), IsOpen I ∧ s ∈ I ∧
      ContDiffOn ℝ ∞ (fun y => chartAt (ℝ × ℝ) (S.strand r s).1 (S.strand r y).1) I ∧
      ContDiffOn ℝ ∞ N I ∧ N s ≠ 0 ∧
      ∀ y ∈ I, (S.strand r y).1 ∈ (chartAt (ℝ × ℝ) (S.strand r s).1).source ∧
        tangentCoordChange 𝓘(ℝ, ℝ × ℝ) (S.strand r y).1 (S.strand r s).1 (S.strand r y).1
            ((S.framing r y).1, (S.framing r y).2.1) =
          N y + ((S.framing r y).2.2 / S.speed r y) •
            deriv (fun y => chartAt (ℝ × ℝ) (S.strand r s).1 (S.strand r y).1) y ∧
        S.speed r y ≠ 0 := by
  set x := (S.strand r s).1 with hx
  set e := chartAt (ℝ × ℝ) x with he
  set γ : ℝ → ℝ × ℝ := fun y => e (S.strand r y).1 with hγ
  set I : Set ℝ := (fun y => (S.strand r y).1) ⁻¹' e.source ∩ S.speed r ⁻¹' {0}ᶜ with hI
  have hIo : IsOpen I := (e.open_source.preimage (S.strand_contMDiff r).1.continuous).inter
    (isOpen_compl_singleton.preimage (S.continuous_speed r))
  have hsI : s ∈ I := ⟨mem_chart_source _ _, hne⟩
  have hγs : ContDiffOn ℝ ∞ γ I :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_chart (x := x)).comp
      (S.strand_contMDiff r).1.contMDiffOn fun y hy => hy.1)
  set w : ℝ → ℝ × ℝ := fun y => tangentCoordChange 𝓘(ℝ, ℝ × ℝ) (S.strand r y).1 x
    (S.strand r y).1 ((S.framing r y).1, (S.framing r y).2.1) with hw
  have hws : ContDiffOn ℝ ∞ w I := by
    intro y hy
    have h := ((trivializationAt (ℝ × ℝ) (TangentSpace 𝓘(ℝ, ℝ × ℝ)) x).contMDiffAt_iff
      (f := fun y => (⟨(S.strand r y).1, ((S.framing r y).1, (S.framing r y).2.1)⟩ :
        TangentBundle 𝓘(ℝ, ℝ × ℝ) M)) (x₀ := y)
      ((Trivialization.mem_source _).2 hy.1)).1 ((S.framing_contMDiff r).1 y)
    exact (contMDiffAt_iff_contDiffAt.1 h.2).contDiffWithinAt
  refine ⟨I, fun y => w y - ((S.framing r y).2.2 / S.speed r y) • deriv γ y, hIo, hsI, hγs,
    hws.sub (((S.framing_contMDiff r).2.contDiffOn.div
      (((contDiff_succ_iff_deriv (n := ∞)).1 (S.strand_contMDiff r).2).2.2).contDiffOn
      fun y hy => hy.2).smul (hγs.deriv_of_isOpen hIo le_rfl)), ?_,
    fun y hy => ⟨hy.1, (sub_add_cancel _ _).symm, hy.2⟩⟩
  intro h0
  have hw0 : w s = ((S.framing r s).1, (S.framing r s).2.1) :=
    tangentCoordChange_self (by simp)
  have hd : deriv γ s =
      ((spaceDeriv (S.strand r) s 1).1, (spaceDeriv (S.strand r) s 1).2.1) := by
    rw [← fderiv_apply_one_eq_deriv]
    exact (mfderiv_chart_comp ((S.strand_contMDiff r).1.mdifferentiableAt (by simp))
      (mem_chart_source _ _) 1).trans (tangentCoordChange_self (by simp))
  set m := (S.framing r s).2.2 / S.speed r s with hm
  have hf : S.framing r s = m • spaceDeriv (S.strand r) s 1 := by
    have h1 := sub_eq_zero.1 h0
    rw [hw0, hd] at h1
    refine Prod.ext (congrArg Prod.fst h1 :) (Prod.ext (congrArg Prod.snd h1 :) ?_)
    show _ = m * (spaceDeriv (S.strand r) s 1).2.2
    rw [S.spaceDeriv_snd_snd, hm, div_mul_cancel₀ _ hne]
  have hi := S.framing_independent r s hs
  rw [hf, LinearIndependent.pair_iff] at hi
  exact one_ne_zero (neg_eq_zero.1 (hi m (-1) (by simp)).2)

/-- A motion inside a given open set around a crossing which makes the ribbon vertical near the
crossing, with a constant horizontal part of its framing. -/
theorem exists_straightening_at (S : SurfaceDiagram U A B) (r : Fin S.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hne : S.speed r s ≠ 0) {Ω : Set (M × ℝ)} (hΩ : IsOpen Ω)
    (hsΩ : S.strand r s ∈ Ω) :
    ∃ (G : ℝ → M × ℝ → M × ℝ) (K : Set (M × ℝ)) (w : ℝ × ℝ), IsHorizontalMotion G K ∧ K ⊆ Ω ∧
      ∀ᶠ y in 𝓝 s, (G 1 (S.strand r y)).1 = (S.strand r s).1 ∧
        ((spaceMapDeriv (G 1) (S.strand r y) (S.framing r y)).1,
          (spaceMapDeriv (G 1) (S.strand r y) (S.framing r y)).2.1) = w := by
  obtain ⟨I, N, hIo, hsI, hγs, hNs, hN0, hI⟩ := S.exists_crossing_reading r hs hne
  set x := (S.strand r s).1 with hx
  set e := chartAt (ℝ × ℝ) x with he
  set γ : ℝ → ℝ × ℝ := fun y => e (S.strand r y).1 with hγ
  set φ : ℝ → ℝ := fun y => (S.strand r y).2 with hφ
  obtain ⟨J, a, Bm, hJ, hlJ, ha, hBm, ha0, hB0, hev⟩ :=
    exists_affine_straightening hIo hsI (S.strand_contMDiff r).2 hne hγs hNs hN0
  -- a box around the crossing inside the given open set
  have hΩ' : ∀ᶠ z in 𝓝 (γ s, φ s), z.1 ∈ e.target ∧ ((e.symm z.1, z.2) : M × ℝ) ∈ Ω := by
    have h1 : γ s ∈ e.target := e.map_source (mem_chart_source _ _)
    refine ((continuous_fst.tendsto (γ s, φ s)).eventually (e.open_target.mem_nhds h1)).and ?_
    refine ((ContinuousAt.comp (g := e.symm) (f := Prod.fst) (x := (γ s, φ s))
      (e.continuousAt_symm h1) continuousAt_fst).prodMk
      continuousAt_snd).preimage_mem_nhds (hΩ.mem_nhds ?_)
    show ((e.symm (γ s), φ s) : M × ℝ) ∈ Ω
    rw [hγ, e.left_inv (mem_chart_source _ _)]
    exact hsΩ
  obtain ⟨R, hR, hbox⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hΩ'
  obtain ⟨D, hD, hD0, hDL, hDev⟩ :=
    exists_horizontal_motion hJ hlJ ha hBm ha0 hB0 (γ s) hR hR
  have hsub : ∀ u ∈ Metric.closedBall (γ s) R, ∀ h ∈ Metric.closedBall (φ s) R,
      u ∈ e.target ∧ ((e.symm u, h) : M × ℝ) ∈ Ω := fun u hu h hh =>
    hbox (show (u, h) ∈ Metric.closedBall (γ s, φ s) R by
      rw [← closedBall_prod_same]; exact ⟨hu, hh⟩)
  obtain ⟨G, hG, hGe⟩ := exists_chart_motion x hD (l := φ s) (δ := R) (R := R)
    (fun u hu => (hsub u hu (φ s) (Metric.mem_closedBall_self hR.le)).1) hD0 hDL
  refine ⟨G, _, N s, hG, ?_, ?_⟩
  · rintro ⟨p, h⟩ ⟨⟨u, hu, rfl⟩, hh⟩
    exact (hsub u hu h hh).2
  set Φ : ℝ × ℝ × ℝ → ℝ × ℝ := fun z => z.2 + D z with hΦ
  have hΦd : Differentiable ℝ Φ := differentiable_snd.add (hD.differentiable (by simp))
  have hcur : ∀ᶠ y in 𝓝 s, ∀ᶠ z in 𝓝 (φ y, γ y), D z = a z.1 + Bm z.1 (z.2 - γ s) :=
    ((((S.strand_contMDiff r).2.continuous.continuousAt (x := s)).prodMk
      (hγs.continuousOn.continuousAt (hIo.mem_nhds hsI))).tendsto).eventually hDev.eventually_nhds
  filter_upwards [hcur.eventually_nhds, hev.eventually_nhds, hIo.eventually_mem hsI]
    with y hy hy' hyI
  obtain ⟨hsrc, hfr, hsp⟩ := hI y hyI
  have hc : ∀ᶠ z in 𝓝 y, Φ (φ z, γ z) = γ s := by
    filter_upwards [hy, hy'] with z hz hz'
    rw [hΦ]
    simp only [hz.self_of_nhds]
    exact hz'.1
  obtain ⟨h1, h2⟩ := hGe (S.strand r y) hsrc
  have hpt : (G 1 (S.strand r y)).1 = x := by
    refine e.injOn h1 (mem_chart_source _ _) ?_
    rw [h2]
    exact hc.self_of_nhds
  refine ⟨hpt, ?_⟩
  have hdy := hΦd (φ y, γ y)
  -- the velocity of the image is vertical
  have hvel : fderiv ℝ Φ (φ y, γ y) (S.speed r y, deriv γ y) = 0 := by
    have h3 : HasDerivAt (fun z => ((φ z, γ z) : ℝ × ℝ × ℝ)) (S.speed r y, deriv γ y) y :=
      (S.hasDerivAt_height r y).prodMk
        (((hγs.differentiableOn (by simp)).differentiableAt (hIo.mem_nhds hyI)).hasDerivAt)
    have h4 : HasDerivAt (Φ ∘ fun z => (φ z, γ z))
        (fderiv ℝ Φ (φ y, γ y) (S.speed r y, deriv γ y)) y :=
      hdy.hasFDerivAt.comp_hasDerivAt y h3
    exact h4.unique ((hasDerivAt_const y (γ s)).congr_of_eventuallyEq hc)
  -- horizontally the map is affine
  have hhor : fderiv ℝ Φ (φ y, γ y) (0, N y) = N s := by
    have h3 : HasFDerivAt (fun u => Φ (φ y, u))
        (ContinuousLinearMap.id ℝ (ℝ × ℝ) + Bm (φ y)) (γ y) := by
      have h4 : HasFDerivAt (fun u => u + (a (φ y) + Bm (φ y) (u - γ s)))
          (ContinuousLinearMap.id ℝ (ℝ × ℝ) + Bm (φ y)) (γ y) :=
        (hasFDerivAt_id _).add
          (((Bm (φ y)).hasFDerivAt.comp (γ y) ((hasFDerivAt_id _).sub_const _)).const_add _)
      refine h4.congr_of_eventuallyEq ?_
      filter_upwards [((continuous_const.prodMk continuous_id).tendsto (γ y)).eventually
        hy.self_of_nhds] with u hu
      have hu' : D (φ y, u) = a (φ y) + Bm (φ y) (u - γ s) := hu
      simp only [hΦ, hu']
    have h5 := (hdy.hasFDerivAt.comp (γ y) (hasFDerivAt_prodMk_right (φ y) (γ y))).unique h3
    exact (congrArg (fun Z : ℝ × ℝ →L[ℝ] ℝ × ℝ => Z (N y)) h5 :).trans hy'.self_of_nhds.2
  have hread := tangentCoordChange_spaceMapDeriv (x := x) (Φ := Φ)
    ((hG.contMDiff_apply 1).mdifferentiableAt (by simp)) hsrc h1
    (eventually_of_mem ((e.open_source.preimage continuous_fst).mem_nhds hsrc)
      fun q hq => (hGe q hq).2) hdy (S.framing r y)
  rw [hpt] at hread
  refine (tangentCoordChange_self (by simp)).symm.trans (hread.trans ?_)
  have hsplit : ((S.framing r y).2.2, tangentCoordChange 𝓘(ℝ, ℝ × ℝ) (S.strand r y).1 x
      (S.strand r y).1 ((S.framing r y).1, (S.framing r y).2.1)) =
      ((S.framing r y).2.2 / S.speed r y) • (S.speed r y, deriv γ y) + ((0 : ℝ), N y) := by
    rw [hfr]
    refine Prod.ext ?_ (add_comm _ _)
    simp [div_mul_cancel₀ _ hsp]
  exact (congrArg (fderiv ℝ Φ (φ y, γ y)) hsplit :).trans
    (by rw [map_add, map_smul, hvel, smul_zero, zero_add, hhor])

/-- The crossings of a regular level strictly between the bottom and the top are straightened by
a motion along the horizontal surfaces, supported in a given neighbourhood of the crossings, over
the surface, at heights near the level, and away from the coupons. -/
theorem exists_straightening (S : SurfaceDiagram U A B) {l : ℝ} (hl : S.IsRegularLevel l)
    (hl01 : l ∈ Ioo (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) {O : Opens M}
    (hO : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (S.strand r s).2 = l → (S.strand r s).1 ∈ O) :
    ∃ (F : ℝ → M × ℝ → M × ℝ) (K : Set (M × ℝ)), IsHorizontalMotion F K ∧
      K ⊆ ((O ⊓ U : Opens M) : Set M) ×ˢ Ioo (l - ε) (l + ε) ∧
      K ⊆ univ ×ˢ Ioo (0 : ℝ) 1 ∧ (∀ c, ∀ q ∈ unitSquare, S.plaque c q ∉ K) ∧
      ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (S.strand r s).2 = l → ∀ᶠ y in 𝓝[Icc 0 1] s,
        (F 1 (S.strand r y)).1 = (F 1 (S.strand r s)).1 ∧
          (spaceMapDeriv (F 1) (S.strand r y) (S.framing r y)).1 =
            (spaceMapDeriv (F 1) (S.strand r s) (S.framing r s)).1 ∧
          (spaceMapDeriv (F 1) (S.strand r y) (S.framing r y)).2.1 =
            (spaceMapDeriv (F 1) (S.strand r s) (S.framing r s)).2.1 := by
  classical
  set X : Set M := {p | ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, S.strand r s = (p, l)} with hX
  have hXf : X.Finite := by
    refine (Set.finite_iUnion fun r =>
      (hl.finite_crossings r).image fun s => (S.strand r s).1).subset ?_
    rintro p ⟨r, s, hs, h⟩
    exact mem_iUnion.2 ⟨r, s, ⟨hs, congrArg Prod.snd h⟩, congrArg Prod.fst h⟩
  have hXU : ∀ p ∈ X, p ∈ O ⊓ U := by
    rintro p ⟨r, s, hs, h⟩
    have h1 : (S.strand r s).1 = p := congrArg Prod.fst h
    exact h1 ▸ ⟨hO r s hs (congrArg Prod.snd h), S.strand_fst_mem r hs⟩
  obtain ⟨W, hW, hWd⟩ := hXf.t2_separation
  set P : Set (M × ℝ) := ⋃ c, S.plaque c '' unitSquare with hP
  have hPc : IsClosed P := (isCompact_iUnion fun c =>
    (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).image
      (S.contMDiff_plaque c).continuous).isClosed
  set Ω : M → Set (M × ℝ) := fun p =>
    (W p ∩ (O ⊓ U : Opens M)) ×ˢ (Ioo (l - ε) (l + ε) ∩ Ioo 0 1) \ P with hΩ
  have hΩo : ∀ p, IsOpen (Ω p) := fun p =>
    (((hW p).2.inter (O ⊓ U).isOpen).prod (isOpen_Ioo.inter isOpen_Ioo)).sdiff hPc
  have hpΩ : ∀ p ∈ X, ((p, l) : M × ℝ) ∈ Ω p := by
    intro p hp
    refine ⟨⟨⟨(hW p).1, hXU p hp⟩, ⟨by linarith, by linarith⟩, hl01⟩, ?_⟩
    rw [hP, mem_iUnion]
    rintro ⟨c, q, hq, h⟩
    exact hl.avoid c q hq (congrArg Prod.snd h)
  -- one motion for each point of the surface, composed
  have key : ∀ T : Finset M, (T : Set M) ⊆ X → ∃ (F : ℝ → M × ℝ → M × ℝ) (K : Set (M × ℝ)),
      IsHorizontalMotion F K ∧ K ⊆ ⋃ p ∈ T, Ω p ∧
      ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (S.strand r s).2 = l → (S.strand r s).1 ∈ T →
        ∃ w : ℝ × ℝ, ∀ᶠ y in 𝓝 s, (F 1 (S.strand r y)).1 = (S.strand r s).1 ∧
          ((spaceMapDeriv (F 1) (S.strand r y) (S.framing r y)).1,
            (spaceMapDeriv (F 1) (S.strand r y) (S.framing r y)).2.1) = w := by
    intro T
    induction T using Finset.induction with
    | empty =>
      exact fun _ => ⟨_, ∅, IsHorizontalMotion.refl, empty_subset _,
        fun r s _ _ h => absurd h (Finset.notMem_empty _)⟩
    | insert p T hpT ih =>
      intro hTX
      have hpX : p ∈ X := hTX (Finset.mem_coe.2 (Finset.mem_insert_self p T))
      obtain ⟨F, K, hF, hK, hFs⟩ :=
        ih fun q hq => hTX (Finset.mem_coe.2 (Finset.mem_insert_of_mem hq))
      obtain ⟨r₀, s₀, hs₀, h₀⟩ := id hpX
      obtain ⟨G, L, w, hG, hL, hGs⟩ := S.exists_straightening_at r₀ hs₀
        (hl.speed_ne r₀ s₀ hs₀ (congrArg Prod.snd h₀)) (hΩo p) (h₀ ▸ hpΩ p hpX)
      have hdisj : ∀ q ∈ X, q ≠ p → ((q, l) : M × ℝ) ∉ Ω p := fun q hq hne h =>
        Set.disjoint_left.1 (hWd hq hpX hne) (hW q).1 h.1.1.1
      refine ⟨fun t y => G t (F t y), K ∪ L, hG.comp hF, ?_, fun r s hs hsl hsT => ?_⟩
      · rw [Finset.set_biUnion_insert]
        exact union_subset (hK.trans subset_union_right) (hL.trans subset_union_left)
      have hst : S.strand r s = ((S.strand r s).1, l) := Prod.ext rfl hsl
      have hcont : Continuous (S.strand r) := (S.contMDiff_strand r).continuous
      by_cases hp : (S.strand r s).1 = p
      · -- the new point: the motion before it stands still there
        refine ⟨w, ?_⟩
        have hK' : S.strand r s ∉ K := by
          intro h
          obtain ⟨q, hq, hq'⟩ := mem_iUnion₂.1 (hK h)
          have hne : q ≠ p := fun h => hpT (h ▸ hq)
          rw [hst, hp] at hq'
          exact Set.disjoint_left.1 (hWd (hTX (Finset.mem_coe.2 (Finset.mem_insert_of_mem hq)))
            hpX hne) hq'.1.1.1 (hW p).1
        have hGr : ∀ᶠ y in 𝓝 s, (G 1 (S.strand r y)).1 = (S.strand r s).1 ∧
            ((spaceMapDeriv (G 1) (S.strand r y) (S.framing r y)).1,
              (spaceMapDeriv (G 1) (S.strand r y) (S.framing r y)).2.1) = w := by
          have heq : S.strand r s = S.strand r₀ s₀ := by rw [hst, hp, h₀]
          have hp₀ : (S.strand r s).1 = (S.strand r₀ s₀).1 := congrArg Prod.fst heq
          rw [hp₀]
          obtain ⟨rfl, rfl | ⟨hr, h1⟩⟩ := S.strand_injective r r₀ s s₀ hs hs₀ heq
          · exact hGs
          obtain ⟨n, hn⟩ : ∃ n : ℤ, s₀ = s + n := by
            rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.1 h1 with h2 | h2
            · exact ⟨-1, by push_cast; linarith⟩
            · exact ⟨1, by push_cast; linarith⟩
          have hn' : Tendsto (fun y : ℝ => y + n) (𝓝 s) (𝓝 s₀) :=
            hn ▸ (continuous_add_const (n : ℝ)).tendsto s
          filter_upwards [hn'.eventually hGs] with y hy
          rwa [show S.strand r (y + n) = S.strand r y by
              simpa using (S.annular_periodic r hr).1.int_mul n y,
            show S.framing r (y + n) = S.framing r y by
              simpa using (S.annular_periodic r hr).2.int_mul n y] at hy
        filter_upwards [hGr, (hcont.tendsto s).eventually
          (hF.isCompact.isClosed.isOpen_compl.eventually_mem hK')] with y hy hy'
        have hFy : ∀ᶠ z in 𝓝 (S.strand r y), G 1 (F 1 z) = G 1 z :=
          eventually_of_mem (hF.isCompact.isClosed.isOpen_compl.mem_nhds hy')
            fun z hz => by rw [hF.eq_self 1 z hz]
        rw [spaceMapDeriv_congr hFy, hFy.self_of_nhds]
        exact hy
      · -- a point treated before: the new motion stands still at its image
        have hsT' : (S.strand r s).1 ∈ T := Finset.mem_of_mem_insert_of_ne hsT hp
        obtain ⟨w', hw'⟩ := hFs r s hs hsl hsT'
        refine ⟨w', ?_⟩
        have hFc : Continuous (F 1) := (hF.contMDiff_apply 1).continuous
        have hlim : F 1 (S.strand r s) ∉ L := by
          intro h
          have h1 : F 1 (S.strand r s) = ((S.strand r s).1, l) :=
            Prod.ext hw'.self_of_nhds.1 ((hF.snd_eq 1 _).trans hsl)
          rw [h1] at h
          exact hdisj _ ⟨r, s, hs, hst⟩ hp (hL h)
        filter_upwards [hw', ((hFc.comp hcont).tendsto s).eventually
          (hG.isCompact.isClosed.isOpen_compl.eventually_mem hlim)] with y hy hy'
        have hGy : ∀ᶠ z in 𝓝 (S.strand r y), G 1 (F 1 z) = F 1 z :=
          (hFc.tendsto _).eventually (eventually_of_mem
            (hG.isCompact.isClosed.isOpen_compl.mem_nhds hy') fun z hz => hG.eq_self 1 z hz)
        rw [spaceMapDeriv_congr hGy, hGy.self_of_nhds]
        exact hy
  obtain ⟨F, K, hF, hK, hFs⟩ := key hXf.toFinset (by simp)
  have hKΩ : ∀ z ∈ K, ∃ p, z ∈ Ω p := fun z hz => by
    obtain ⟨p, -, hp⟩ := mem_iUnion₂.1 (hK hz)
    exact ⟨p, hp⟩
  refine ⟨F, K, hF, fun z hz => ?_, fun z hz => ?_, fun c q hq hcq => ?_, fun r s hs hsl => ?_⟩
  · obtain ⟨p, hp⟩ := hKΩ z hz
    exact ⟨hp.1.1.2, hp.1.2.1⟩
  · obtain ⟨p, hp⟩ := hKΩ z hz
    exact ⟨mem_univ _, hp.1.2.2⟩
  · obtain ⟨p, hp⟩ := hKΩ _ hcq
    exact hp.2 (mem_iUnion.2 ⟨c, q, hq, rfl⟩)
  · obtain ⟨w, hw⟩ := hFs r s hs hsl
      (hXf.mem_toFinset.2 ⟨r, s, hs, Prod.ext rfl hsl⟩)
    have h0 := hw.self_of_nhds
    refine (hw.filter_mono nhdsWithin_le_nhds).mono fun y hy => ⟨hy.1.trans h0.1.symm, ?_, ?_⟩
    · exact (congrArg Prod.fst (hy.2.trans h0.2.symm) :)
    · exact (congrArg Prod.snd (hy.2.trans h0.2.symm) :)

omit [T2Space M] in
/-- A motion along the horizontal surfaces away from the coupons, which makes the ribbons
vertical near a regular level with constant horizontal parts of the framings, carries the
diagram to one that is straight at the level. -/
theorem isStraightLevel_mapSpace (S : SurfaceDiagram U A B) {l : ℝ} (hl : S.IsRegularLevel l)
    {F : ℝ → M × ℝ → M × ℝ} {K : Set (M × ℝ)} (hF : IsHorizontalMotion F K)
    (hK : ∀ c, ∀ q ∈ unitSquare, S.plaque c q ∉ K)
    (hst : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (S.strand r s).2 = l → ∀ᶠ y in 𝓝[Icc 0 1] s,
        (F 1 (S.strand r y)).1 = (F 1 (S.strand r s)).1 ∧
          (spaceMapDeriv (F 1) (S.strand r y) (S.framing r y)).1 =
            (spaceMapDeriv (F 1) (S.strand r s) (S.framing r s)).1 ∧
          (spaceMapDeriv (F 1) (S.strand r y) (S.framing r y)).2.1 =
            (spaceMapDeriv (F 1) (S.strand r s) (S.framing r s)).2.1)
    {hΘ hinj hin hface hder hdet hup} :
    (S.mapSpace (Θ := F 1) hΘ hinj hin hface hder hdet hup).IsStraightLevel l where
  avoid c q hq h := by
    have e : F 1 (S.plaque c q) = S.plaque c q := hF.eq_self 1 _ (hK c q hq)
    exact hl.avoid c q hq ((congrArg Prod.snd e).symm.trans h)
  speed_ne r s hs h := by
    have e : (fun y => (F 1 (S.strand r y)).2) = fun y => (S.strand r y).2 :=
      funext fun y => hF.snd_eq 1 _
    show deriv (fun y => (F 1 (S.strand r y)).2) s ≠ 0
    rw [e]
    exact hl.speed_ne r s hs ((hF.snd_eq 1 _).symm.trans h)
  straight r s hs h := hst r s hs ((hF.snd_eq 1 _).symm.trans h)

end SurfaceDiagram

end RibbonGraphB

end
