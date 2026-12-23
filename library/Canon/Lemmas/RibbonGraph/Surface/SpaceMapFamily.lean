/-
Smooth families of maps of space over a surface: open conditions.
-/
import Canon.Lemmas.RibbonGraph.Surface.SpaceMap
import Canon.Lemmas.RibbonGraph.Surface.OrientedChart
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Manifold.Orientation.Prod

/-!
# Smooth families of maps of `M × ℝ`

Let `G p`, for `p` in a finite-dimensional space of parameters, be a family of maps of `M × ℝ`,
smooth in the parameter and the point together on an open set, for an oriented surface `M`. The
points at which `G p` keeps the orientation of space form an open set, and so do the parameters
of a square that `G p` keeps upward. Near a compact set on which `G p₀` is injective and keeps
the orientation, the same holds for all nearby parameters.

## Main statements

* `RibbonGraphB.eventually_det3_spaceMapDeriv_pos`: keeping the orientation is an open
  condition.
* `RibbonGraphB.eventually_height_spaceDeriv_pos`: keeping a square upward is an open condition.
* `RibbonGraphB.exists_injOn_isLocalDiffeomorphAt`: being injective and keeping the orientation
  near a compact set is an open condition.
-/

open Set Function
open scoped ContDiff Topology Manifold

noncomputable section

namespace RibbonGraphB

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- On the surface the derivative of a change of preferred charts has positive determinant. -/
theorem det_tangentCoordChange_self_pos [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
    {x x₀ z : M} (hx : z = x) (h : z ∈ (chartAt (ℝ × ℝ) x₀).source) :
    0 < (tangentCoordChange 𝓘(ℝ, ℝ × ℝ) x x₀ z).det := by
  subst hx
  have hfun : (extChartAt 𝓘(ℝ, ℝ × ℝ) x₀ ∘ (extChartAt 𝓘(ℝ, ℝ × ℝ) z).symm) =
      ((chartAt (ℝ × ℝ) z).symm ≫ₕ chartAt (ℝ × ℝ) x₀) := by
    funext p
    simp
  rw [tangentCoordChange_def, hfun, ModelWithCorners.range_eq_univ, fderivWithin_univ]
  simpa using det_fderiv_chartAt_symm_trans_pos (chart_mem_atlas _ x₀) h

/-- The change of coordinates of `M × ℝ` between preferred charts is that of `M` times the
identity of the line. -/
theorem tangentCoordChange_space [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] {p q z : M × ℝ}
    (hp : z.1 ∈ (chartAt (ℝ × ℝ) p.1).source) (hq : z.1 ∈ (chartAt (ℝ × ℝ) q.1).source)
    (v : ℝ × ℝ × ℝ) :
    ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ
        (tangentCoordChange (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) p q z
          ((ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm v)) =
      liftPlane (tangentCoordChange 𝓘(ℝ, ℝ × ℝ) p.1 q.1 z.1) v := by
  have hline : ∀ a b c : ℝ, tangentCoordChange 𝓘(ℝ, ℝ) a b c = ContinuousLinearMap.id ℝ ℝ := by
    intro a b c
    simp [ContinuousLinearMap.one_def]
  rw [tangentCoordChange_prod ⟨by simpa using hp, by simpa using hq⟩ ⟨by simp [chartAt_self_eq], by simp [chartAt_self_eq]⟩, hline]
  rfl

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {G : P → M × ℝ → M × ℝ} {O : Set (P × M × ℝ)}

/-- The maps of a smooth family are smooth near the points of its domain. -/
theorem contMDiffAt_family (hO : IsOpen O)
    (hG : ContMDiffOn (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : P × M × ℝ => G z.1 z.2) O)
    {p : P} {q : M × ℝ} (h : (p, q) ∈ O) :
    ∀ᶠ y in 𝓝 q, ContMDiffAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (G p) y := by
  have hc : Continuous fun y : M × ℝ => ((p, y) : P × M × ℝ) := by fun_prop
  filter_upwards [(hO.preimage hc).mem_nhds h] with y hy
  exact (hG.contMDiffAt (hO.mem_nhds hy)).comp y
    (contMDiffAt_const.prodMk contMDiffAt_id)

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]

/-- Keeping the orientation of space is an open condition on the parameter and the point of a
smooth family. -/
theorem eventually_det3_spaceMapDeriv_pos [IsOrientedAtlas M] (hO : IsOpen O)
    (hG : ContMDiffOn (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : P × M × ℝ => G z.1 z.2) O)
    {z₀ : P × M × ℝ} (hz₀ : z₀ ∈ O)
    (h : 0 < det3 (spaceMapDeriv (G z₀.1) z₀.2 (1, 0, 0))
      (spaceMapDeriv (G z₀.1) z₀.2 (0, 1, 0)) (spaceMapDeriv (G z₀.1) z₀.2 (0, 0, 1))) :
    ∀ᶠ z in 𝓝 z₀, 0 < det3 (spaceMapDeriv (G z.1) z.2 (1, 0, 0))
      (spaceMapDeriv (G z.1) z.2 (0, 1, 0)) (spaceMapDeriv (G z.1) z.2 (0, 0, 1)) := by
  set D := inTangentCoordinates (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
    (Prod.snd : P × M × ℝ → M × ℝ) (fun z : P × M × ℝ => G z.1 z.2)
    (fun z => mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (G z.1) z.2) z₀
    with hD
  have hcont : ContinuousAt D z₀ := by
    have h1 : ContMDiffAt ((𝓘(ℝ, P).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))).prod
        (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (uncurry fun (z : P × M × ℝ) (y : M × ℝ) => G z.1 y) (z₀, z₀.2) :=
      (hG.contMDiffAt (hO.mem_nhds hz₀)).comp (z₀, z₀.2)
        ((contMDiffAt_fst.comp _ contMDiffAt_fst).prodMk contMDiffAt_snd)
    exact (h1.mfderiv _ _ (m := ∞) contMDiffAt_snd le_rfl).continuousAt
  set e : Fin 3 → ℝ × ℝ × ℝ := ![(1, 0, 0), (0, 1, 0), (0, 0, 1)] with he
  set κ : P × M × ℝ → Fin 3 → ℝ × ℝ × ℝ := fun z i =>
    ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ
      (D z ((ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm (e i))) with hκ
  have hnear : ∀ᶠ z in 𝓝 z₀, z ∈ O ∧ z.2.1 ∈ (chartAt (ℝ × ℝ) z₀.2.1).source ∧
      (G z.1 z.2).1 ∈ (chartAt (ℝ × ℝ) (G z₀.1 z₀.2).1).source := by
    have hc : ContinuousAt (fun z : P × M × ℝ => (G z.1 z.2).1) z₀ :=
      continuousAt_fst.comp (hG.continuousOn.continuousAt (hO.mem_nhds hz₀))
    exact Filter.inter_mem (hO.mem_nhds hz₀) (Filter.inter_mem
      ((continuous_fst.comp continuous_snd).continuousAt.preimage_mem_nhds
        (chart_source_mem_nhds _ _)) (hc.preimage_mem_nhds (chart_source_mem_nhds _ _)))
  have hval : ∀ᶠ z in 𝓝 z₀, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ det3 (κ z 0) (κ z 1) (κ z 2) =
      a * b * det3 (spaceMapDeriv (G z.1) z.2 (1, 0, 0))
        (spaceMapDeriv (G z.1) z.2 (0, 1, 0)) (spaceMapDeriv (G z.1) z.2 (0, 0, 1)) := by
    filter_upwards [hnear] with z hz
    obtain ⟨hzO, hsrc, htgt⟩ := hz
    set T := tangentCoordChange 𝓘(ℝ, ℝ × ℝ) (G z.1 z.2).1 (G z₀.1 z₀.2).1 (G z.1 z.2).1
    set S := tangentCoordChange 𝓘(ℝ, ℝ × ℝ) z₀.2.1 z.2.1 z.2.1
    have hS : 0 < S.det := by
      have h1 := det_tangentCoordChange_self_pos (x := z.2.1) rfl hsrc
      have h2 : (tangentCoordChange 𝓘(ℝ, ℝ × ℝ) z.2.1 z₀.2.1 z.2.1).comp S =
          ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
        refine ContinuousLinearMap.ext fun v => ?_
        refine (tangentCoordChange_comp ⟨⟨?_, ?_⟩, ?_⟩).trans (tangentCoordChange_self ?_)
        all_goals simp [hsrc]
      have h3 : (tangentCoordChange 𝓘(ℝ, ℝ × ℝ) z.2.1 z₀.2.1 z.2.1).det * S.det = 1 :=
        (LinearMap.det_comp _ _).symm.trans
          ((congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L.det) h2).trans LinearMap.det_id)
      refine pos_of_mul_pos_right (lt_of_lt_of_eq one_pos h3.symm) h1.le
    refine ⟨T.det, S.det, det_tangentCoordChange_self_pos rfl htgt, hS, ?_⟩
    have hd : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
        (G z.1) z.2 :=
      (contMDiffAt_family hO hG (show (z.1, z.2) ∈ O from hzO)).self_of_nhds.mdifferentiableAt
        (by simp)
    have key : ∀ i, κ z i = liftPlane T (spaceMapCLM (G z.1) z.2 (liftPlane S (e i))) := by
      intro i
      rw [spaceMapCLM_apply, spaceMapDeriv_eq_mfderiv hd]
      simp only [hκ, hD]
      erw [inTangentCoordinates_eq (I := 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
        (I' := 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (Prod.snd : P × M × ℝ → M × ℝ)
        (fun z : P × M × ℝ => G z.1 z.2) _ (x₀ := z₀) (x := z)
        (by simp [prodChartedSpace_chartAt, hsrc, chartAt_self_eq])
        (by simp [prodChartedSpace_chartAt, htgt, chartAt_self_eq])]
      rw [← tangentCoordChange_space (p := z₀.2) (q := z.2) (z := z.2) hsrc
        (mem_chart_source _ _) (e i), ← tangentCoordChange_space (p := G z.1 z.2)
        (q := G z₀.1 z₀.2) (z := G z.1 z.2) (mem_chart_source _ _) htgt]
      erw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
      rfl
    rw [key, key, key, det3_liftPlane, det3_map, det3_liftPlane]
    simp only [he, spaceMapCLM_apply, det3, Matrix.cons_val]
    norm_num
    ring
  obtain ⟨a, b, ha, hb, heq⟩ := hval.self_of_nhds
  have hpos : 0 < det3 (κ z₀ 0) (κ z₀ 1) (κ z₀ 2) := heq ▸ mul_pos (mul_pos ha hb) h
  have hcκ : ∀ i, ContinuousAt (fun z => κ z i) z₀ := fun i =>
    (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).continuous.continuousAt.comp
      (hcont.clm_apply continuousAt_const)
  have hcdet : ContinuousAt (fun z => det3 (κ z 0) (κ z 1) (κ z 2)) z₀ := by
    have := hcκ 0
    have := hcκ 1
    have := hcκ 2
    unfold det3
    fun_prop
  filter_upwards [hval, hcdet.eventually (lt_mem_nhds hpos)] with z ⟨a, b, ha, hb, heq⟩ hz
  rw [heq] at hz
  exact pos_of_mul_pos_right hz (mul_pos ha hb).le

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] in
/-- Keeping a square upward is an open condition on the parameter and the parameters of the
square. -/
theorem eventually_height_spaceDeriv_pos (hO : IsOpen O)
    (hG : ContMDiffOn (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : P × M × ℝ => G z.1 z.2) O)
    {κ : ℝ × ℝ → M × ℝ}
    (hκ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ κ)
    {z₀ : P × ℝ × ℝ} (hz₀ : (z₀.1, κ z₀.2) ∈ O)
    (h : 0 < (spaceMapDeriv (G z₀.1) (κ z₀.2) (spaceDeriv κ z₀.2 (0, 1))).2.2) :
    ∀ᶠ z in 𝓝 z₀, 0 < (spaceMapDeriv (G z.1) (κ z.2) (spaceDeriv κ z.2 (0, 1))).2.2 := by
  set g : P × ℝ × ℝ → ℝ := fun z => (G z.1 (κ z.2)).2 with hg
  set O' : Set (P × ℝ × ℝ) := {z | (z.1, κ z.2) ∈ O} with hO'
  have hκc : Continuous κ := hκ.continuous
  have hO'o : IsOpen O' := hO.preimage (by fun_prop)
  have hsm : ContDiffOn ℝ ∞ g O' := by
    suffices h' : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞ g O' from
      contMDiffOn_iff_contDiffOn.1 (by
        rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
        exact h')
    have hm : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ))
        (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) ∞
        (fun z : P × ℝ × ℝ => ((z.1, κ z.2) : P × M × ℝ)) O' :=
      (contMDiff_fst.prodMk (hκ.comp contMDiff_snd)).contMDiffOn
    exact contMDiff_snd.comp_contMDiffOn (hG.comp hm fun z hz => hz)
  have hval : ∀ z ∈ O', (spaceMapDeriv (G z.1) (κ z.2) (spaceDeriv κ z.2 (0, 1))).2.2 =
      fderiv ℝ g z (0, (0, 1)) := by
    intro z hz
    rw [← spaceMapCLM_apply, ← spaceDeriv_comp_space
      ((contMDiffAt_family hO hG hz).self_of_nhds.mdifferentiableAt (by simp))
      (hκ.mdifferentiableAt (by simp))]
    show fderiv ℝ (fun y => (G z.1 (κ y)).2) z.2 (0, 1) = _
    have hd : HasFDerivAt g (fderiv ℝ g z) z :=
      ((hsm.contDiffAt (hO'o.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have hcomp := HasFDerivAt.comp (f := fun y => (z.1, y)) z.2 hd
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) z.1 z.2)
    exact congrArg (fun L => L (0, 1)) hcomp.fderiv
  have hc : ContinuousAt (fun z => fderiv ℝ g z (0, (0, 1))) z₀ :=
    ((hsm.continuousOn_fderiv_of_isOpen hO'o (by simp)).continuousAt
      (hO'o.mem_nhds hz₀)).clm_apply continuousAt_const
  rw [hval z₀ hz₀] at h
  filter_upwards [hO'o.mem_nhds hz₀, hc.eventually (lt_mem_nhds h)] with z hz hz'
  rwa [hval z hz]

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] in
/-- A map of `M × ℝ` to `N × ℝ` that keeps the orientation at a point has bijective differential
there. -/
theorem bijective_mfderiv_of_det3_pos {Θ : M × ℝ → N × ℝ} {q : M × ℝ}
    (hΘ : MDifferentiableAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Θ q)
    (h : 0 < det3 (spaceMapCLM Θ q (1, 0, 0)) (spaceMapCLM Θ q (0, 1, 0))
      (spaceMapCLM Θ q (0, 0, 1))) :
    Bijective (mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Θ q) := by
  set L : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ :=
    mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) Θ q with hL
  have hinj : Injective L := by
    intro u v huv
    have h1 : spaceMapCLM Θ q (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ u) =
        spaceMapCLM Θ q (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ v) := by
      rw [spaceMapCLM_eq_mfderiv hΘ, spaceMapCLM_eq_mfderiv hΘ]
      erw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply]
      exact congrArg (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ) huv
    exact (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).injective (injective_of_det3_pos _ h h1)
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hinj⟩

variable [IsOrientedAtlas M] [FiniteDimensional ℝ P] [T2Space M]

/-- Near a compact set on which the maps with parameters in a compact set are injective and keep
the orientation, the maps with nearby parameters are injective local diffeomorphisms keeping the
orientation. -/
theorem exists_injOn_isLocalDiffeomorphAt (hO : IsOpen O)
    (hG : ContMDiffOn (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun z : P × M × ℝ => G z.1 z.2) O)
    {P₀ : Set P} (hP₀ : IsCompact P₀) {K : Set (M × ℝ)} (hK : IsCompact K)
    (hsub : P₀ ×ˢ K ⊆ O) (hinj : ∀ p ∈ P₀, InjOn (G p) K)
    (hdet : ∀ p ∈ P₀, ∀ q ∈ K, 0 < det3 (spaceMapDeriv (G p) q (1, 0, 0))
      (spaceMapDeriv (G p) q (0, 1, 0)) (spaceMapDeriv (G p) q (0, 0, 1))) :
    ∃ (Q : Set P) (V : Set (M × ℝ)), IsOpen Q ∧ IsOpen V ∧ P₀ ⊆ Q ∧ K ⊆ V ∧ Q ×ˢ V ⊆ O ∧
      ∀ p ∈ Q, InjOn (G p) V ∧ ∀ q ∈ V,
        (0 < det3 (spaceMapDeriv (G p) q (1, 0, 0)) (spaceMapDeriv (G p) q (0, 1, 0))
          (spaceMapDeriv (G p) q (0, 0, 1))) ∧
        IsLocalDiffeomorphAt (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
          (G p) q := by
  set Φ : P × M × ℝ → P × M × ℝ := fun z => (z.1, G z.1 z.2) with hΦ
  have hΦat : ∀ z ∈ O, ∀ᶠ y in 𝓝 z, ContMDiffAt (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) ∞ Φ y := fun z hz => by
    filter_upwards [hO.mem_nhds hz] with y hy
    exact contMDiffAt_fst.prodMk (hG.contMDiffAt (hO.mem_nhds hy))
  have hloc : ∀ z ∈ P₀ ×ˢ K, ∃ u ∈ 𝓝 z, InjOn Φ u := by
    rintro ⟨p, q⟩ hz
    have hzO := hsub hz
    have hGd := (hG.contMDiffAt (hO.mem_nhds hzO)).mdifferentiableAt (by simp)
    have hfam := (contMDiffAt_family hO hG hzO).self_of_nhds.mdifferentiableAt
      (n := ∞) (by simp)
    have hder : mfderiv (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
        (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) Φ (p, q) =
        (ContinuousLinearMap.fst ℝ P ((ℝ × ℝ) × ℝ)).prod
          (mfderiv (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
            (fun z : P × M × ℝ => G z.1 z.2) (p, q)) := by
      rw [hΦ, mfderiv_prodMk mdifferentiableAt_fst hGd, mfderiv_fst]
      rfl
    set L : P × (ℝ × ℝ) × ℝ →L[ℝ] P × (ℝ × ℝ) × ℝ :=
      mfderiv (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
        (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) Φ (p, q) with hL
    have hbij : Bijective L := by
      have hinjL : Injective L := by
        rw [injective_iff_map_eq_zero]
        rintro ⟨u, v⟩ huv
        replace huv := (congrArg (fun T => T (u, v)) hder).symm.trans huv
        have hu : u = 0 := congrArg Prod.fst huv
        subst hu
        have h2 : mfderiv (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
            (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (fun z : P × M × ℝ => G z.1 z.2) (p, q)
              ((0 : P), v) = 0 := congrArg Prod.snd huv
        have h3 : mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
            (G p) q v = 0 := by
          have hι : mfderiv (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))
              (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (fun y : M × ℝ => (p, y)) q v =
              ((0 : P), v) := by
            exact congrArg (fun T => T v) (mfderiv_prod_right (I := 𝓘(ℝ, P))
              (I' := 𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (x₀ := p) (y₀ := q))
          exact (mfderiv_comp_apply (g := fun z : P × M × ℝ => G z.1 z.2) q hGd
            (mdifferentiableAt_const.prodMk mdifferentiableAt_id) v).trans ((congrArg _ hι).trans h2)
        have hv : v = 0 := (bijective_mfderiv_of_det3_pos hfam (hdet p hz.1 q hz.2)).1
          (h3.trans (map_zero _).symm)
        rw [hv]
        rfl
      exact ⟨hinjL, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hinjL⟩
    obtain ⟨g, hg, hgΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (hΦat _ hzO) hbij
    exact ⟨g.source, g.open_source.mem_nhds hg, fun a ha b hb hab =>
      g.toPartialEquiv.injOn ha hb (((hgΦ ha).symm.trans hab).trans (hgΦ hb))⟩
  obtain ⟨T, hTo, hsubT, hTinj⟩ := InjOn.exists_isOpen_superset (f := Φ)
    (s := P₀ ×ˢ K) (fun a ha b hb hab => by
      have h1 : a.1 = b.1 := (congrArg (fun z : P × M × ℝ => z.1) hab :)
      have h2 : G a.1 a.2 = G b.1 b.2 := (congrArg (fun z : P × M × ℝ => z.2) hab :)
      rw [← h1] at h2
      exact Prod.ext h1 (hinj a.1 ha.1 ha.2 hb.2 h2))
    (hP₀.prod hK) (fun z hz => (hΦat z (hsub hz)).self_of_nhds.continuousAt) hloc
  set D : Set (P × M × ℝ) := {z | 0 < det3 (spaceMapDeriv (G z.1) z.2 (1, 0, 0))
    (spaceMapDeriv (G z.1) z.2 (0, 1, 0)) (spaceMapDeriv (G z.1) z.2 (0, 0, 1))} with hDdef
  have hDo : IsOpen (O ∩ T ∩ D) := isOpen_iff_mem_nhds.2 fun z hz =>
    Filter.inter_mem ((hO.inter hTo).mem_nhds hz.1)
      (eventually_det3_spaceMapDeriv_pos hO hG hz.1.1 hz.2)
  obtain ⟨Q, V, hQ, hV, hPQ, hKV, hQV⟩ := generalized_tube_lemma hP₀ hK hDo
    fun z hz => ⟨⟨hsub hz, hsubT hz⟩, hdet z.1 hz.1 z.2 hz.2⟩
  refine ⟨Q, V, hQ, hV, hPQ, hKV, fun z hz => (hQV hz).1.1, fun p hp => ⟨?_, fun q hq => ?_⟩⟩
  · intro a ha b hb hab
    exact congrArg Prod.snd (hTinj (hQV (show (p, a) ∈ Q ×ˢ V from ⟨hp, ha⟩)).1.2
      (hQV (show (p, b) ∈ Q ×ˢ V from ⟨hp, hb⟩)).1.2 (Prod.ext rfl hab : Φ (p, a) = Φ (p, b)))
  · have hpq := hQV (show (p, q) ∈ Q ×ˢ V from ⟨hp, hq⟩)
    refine ⟨hpq.2, Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (contMDiffAt_family hO hG hpq.1.1) ?_⟩
    exact bijective_mfderiv_of_det3_pos
      ((contMDiffAt_family hO hG hpq.1.1).self_of_nhds.mdifferentiableAt (by simp)) hpq.2

end RibbonGraphB

end
