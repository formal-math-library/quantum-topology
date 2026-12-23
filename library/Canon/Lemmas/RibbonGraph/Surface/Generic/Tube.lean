/-
Tubes around the squares of a family of coupons.
-/
import Canon.Lemmas.RibbonGraph.Surface.Generic.Push
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Mathlib.Topology.Separation.Hausdorff

/-!
# Tubes around moving squares

Let `κ t c`, `t ∈ [0, 1]`, be smooth families of upward squares in `M × ℝ`, disjoint and
embedded at each time, for an oriented surface `M`. A tube around them is a parametrisation
`T c (t, x, y, z)` of neighbourhoods of the squares which extends `κ t c (x, y)` at `z = 0`,
keeps the height of `κ t c (x, y)` whatever `z` is, and keeps the orientation of space.

## Main statements

* `RibbonGraphB.eventually_det3_spaceDeriv_pos`: keeping the orientation of space is an open
  condition for families of parametrised pieces of space.
* `RibbonGraphB.exists_tubes`: the tubes.
-/

open Set Function Filter
open scoped ContDiff Topology Manifold

noncomputable section

namespace RibbonGraphB

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]
  {T : ℝ × ℝ × ℝ × ℝ → M × ℝ} {W : Set (ℝ × ℝ × ℝ × ℝ)}

omit [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] in
/-- A member of a smooth family of parametrised pieces of space is differentiable. -/
theorem mdifferentiableAt_slice (hW : IsOpen W)
    (hT : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ T W)
    {w : ℝ × ℝ × ℝ × ℝ} (hw : w ∈ W) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (fun u => T (w.1, u)) w.2 :=
  ((hT.contMDiffAt (hW.mem_nhds hw)).comp w.2
    (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffAt).mdifferentiableAt (by simp)

/-- The determinant of the differential of a member of a smooth family of parametrised pieces of
space stays positive near a point at which it is positive. -/
theorem eventually_det3_spaceDeriv_pos (hW : IsOpen W)
    (hT : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ T W)
    {w₀ : ℝ × ℝ × ℝ × ℝ} (hw₀ : w₀ ∈ W)
    (h : 0 < det3 (spaceDeriv (fun u => T (w₀.1, u)) w₀.2 (1, 0, 0))
      (spaceDeriv (fun u => T (w₀.1, u)) w₀.2 (0, 1, 0))
      (spaceDeriv (fun u => T (w₀.1, u)) w₀.2 (0, 0, 1))) :
    ∀ᶠ w in 𝓝 w₀, 0 < det3 (spaceDeriv (fun u => T (w.1, u)) w.2 (1, 0, 0))
      (spaceDeriv (fun u => T (w.1, u)) w.2 (0, 1, 0))
      (spaceDeriv (fun u => T (w.1, u)) w.2 (0, 0, 1)) := by
  set e := chartAt (ℝ × ℝ) (T w₀).1 with he
  set V : Set (ℝ × ℝ × ℝ × ℝ) := W ∩ (fun w => (T w).1) ⁻¹' e.source with hV
  have hT₁ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun w => (T w).1) W :=
    contMDiff_fst.comp_contMDiffOn hT
  have hVo : IsOpen V := hT₁.continuousOn.isOpen_inter_preimage hW e.open_source
  set E : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ := fun w => e (T w).1 with hE
  set H : ℝ × ℝ × ℝ × ℝ → ℝ := fun w => (T w).2 with hH
  have hEs : ContDiffOn ℝ ∞ E V := contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_chart (x := (T w₀).1)).comp (hT₁.mono inter_subset_left) fun w hw => hw.2)
  have hHs : ContDiffOn ℝ ∞ H V := contMDiffOn_iff_contDiffOn.1
    (contMDiff_snd.comp_contMDiffOn (hT.mono inter_subset_left))
  set col : ℝ × ℝ × ℝ × ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun w v =>
    ((fderiv ℝ E w (0, v)).1, (fderiv ℝ E w (0, v)).2, fderiv ℝ H w (0, v)) with hcol
  have hcolc : ∀ v, ContinuousOn (fun w => col w v) V := by
    intro v
    have h1 := (hEs.continuousOn_fderiv_of_isOpen hVo (by simp)).clm_apply
      (continuousOn_const (c := ((0 : ℝ), v)))
    have h2 := (hHs.continuousOn_fderiv_of_isOpen hVo (by simp)).clm_apply
      (continuousOn_const (c := ((0 : ℝ), v)))
    exact (continuous_fst.comp_continuousOn h1).prodMk
      ((continuous_snd.comp_continuousOn h1).prodMk h2)
  have hval : ∀ w ∈ V, ∃ a : ℝ, 0 < a ∧
      det3 (col w (1, 0, 0)) (col w (0, 1, 0)) (col w (0, 0, 1)) =
        a * det3 (spaceDeriv (fun u => T (w.1, u)) w.2 (1, 0, 0))
          (spaceDeriv (fun u => T (w.1, u)) w.2 (0, 1, 0))
          (spaceDeriv (fun u => T (w.1, u)) w.2 (0, 0, 1)) := by
    intro w hw
    refine ⟨_, det_tangentCoordChange_self_pos (x := (T w).1) (x₀ := (T w₀).1) rfl hw.2, ?_⟩
    have hι : HasFDerivAt (fun u : ℝ × ℝ × ℝ => (w.1, u))
        (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ)) w.2 := hasFDerivAt_prodMk_right w.1 w.2
    have hkey : ∀ v, col w v =
        liftPlane (tangentCoordChange 𝓘(ℝ, ℝ × ℝ) (T w).1 (T w₀).1 (T w).1)
          (spaceDeriv (fun u => T (w.1, u)) w.2 v) := by
      intro v
      have hd := (mdifferentiableAt_slice hW hT hw.1).fst
      have h1 : fderiv ℝ E w (0, v) = fderiv ℝ (fun u => E (w.1, u)) w.2 v :=
        (congrArg (fun L => L v) (HasFDerivAt.comp (f := fun u : ℝ × ℝ × ℝ => (w.1, u)) w.2
          ((hEs.contDiffAt (hVo.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
            hι).fderiv).symm
      have h2 : fderiv ℝ H w (0, v) = fderiv ℝ (fun u => H (w.1, u)) w.2 v :=
        (congrArg (fun L => L v) (HasFDerivAt.comp (f := fun u : ℝ × ℝ × ℝ => (w.1, u)) w.2
          ((hHs.contDiffAt (hVo.mem_nhds hw)).differentiableAt (by simp)).hasFDerivAt
            hι).fderiv).symm
      have h3 : fderiv ℝ (fun u => E (w.1, u)) w.2 v = tangentCoordChange 𝓘(ℝ, ℝ × ℝ) (T w).1
          (T w₀).1 (T w).1 (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun u => (T (w.1, u)).1) w.2 v) :=
        mfderiv_chart_comp hd hw.2 v
      simp only [hcol, h1, h2, h3]
      rfl
    simp only [hkey, det3_liftPlane]
  have hw₀V : w₀ ∈ V := ⟨hw₀, mem_chart_source _ _⟩
  have hc : ContinuousAt (fun w => det3 (col w (1, 0, 0)) (col w (0, 1, 0)) (col w (0, 0, 1)))
      w₀ := by
    have hc := fun v => (hcolc v).continuousAt (hVo.mem_nhds hw₀V)
    have := hc (1, 0, 0)
    have := hc (0, 1, 0)
    have := hc (0, 0, 1)
    unfold det3
    fun_prop
  obtain ⟨a, ha, heq⟩ := hval w₀ hw₀V
  have hpos := hc.eventually (lt_mem_nhds (heq ▸ mul_pos ha h))
  filter_upwards [hpos, hVo.mem_nhds hw₀V] with w hw hwV
  obtain ⟨b, hb, heq'⟩ := hval w hwV
  exact pos_of_mul_pos_right (heq' ▸ hw) hb.le

omit [IsOrientedAtlas M] in
/-- The map `w ↦ (w.1, T w)` has bijective differential where the member of the family keeps
the orientation. -/
theorem isLocalDiffeomorphAt_timeTube (hW : IsOpen W)
    (hT : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ T W)
    {w : ℝ × ℝ × ℝ × ℝ} (hw : w ∈ W)
    (h : 0 < det3 (spaceDeriv (fun u => T (w.1, u)) w.2 (1, 0, 0))
      (spaceDeriv (fun u => T (w.1, u)) w.2 (0, 1, 0))
      (spaceDeriv (fun u => T (w.1, u)) w.2 (0, 0, 1))) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) ∞
      (fun w => (w.1, T w)) w := by
  have hsm : ∀ᶠ y in 𝓝 w, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ)
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) ∞ (fun w => (w.1, T w)) y := by
    filter_upwards [hW.mem_nhds hw] with y hy
    exact contDiff_fst.contMDiff.contMDiffAt.prodMk (hT.contMDiffAt (hW.mem_nhds hy))
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) T w :=
    (hT.contMDiffAt (hW.mem_nhds hw)).mdifferentiableAt (by simp)
  have hι : DifferentiableAt ℝ (fun u : ℝ × ℝ × ℝ => (w.1, u)) w.2 :=
    (hasFDerivAt_prodMk_right w.1 w.2).differentiableAt
  set D : ℝ × ℝ × ℝ × ℝ →L[ℝ] (ℝ × ℝ) × ℝ :=
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) T w with hD
  set L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
    (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ : ((ℝ × ℝ) × ℝ) →L[ℝ] ℝ × ℝ × ℝ).comp
      (D.comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ × ℝ))) with hL
  have hLv : ∀ v, L v = spaceDeriv (fun u => T (w.1, u)) w.2 v := by
    intro v
    rw [spaceDeriv_comp_model (g := T) hd hι, spaceDeriv_eq_mfderiv hd,
      (hasFDerivAt_prodMk_right w.1 w.2).fderiv]
    rfl
  simp only [← hLv] at h
  have hinj : Injective L := injective_of_det3_pos L h
  have hG : mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
      (fun w => (w.1, T w)) w = (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).prod D := by
    rw [mfderiv_prodMk (contDiff_fst.contMDiff.mdifferentiableAt (n := ∞) (by simp)) hd,
      mfderiv_eq_fderiv, fderiv_fst]
    rfl
  set G : ℝ × ℝ × ℝ × ℝ →L[ℝ] ℝ × (ℝ × ℝ) × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ × ℝ)).prod D with hGdef
  have hGinj : Injective G := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a, v⟩ hv
    obtain rfl : a = 0 := congrArg Prod.fst hv
    have h2 : L v = 0 :=
      (congrArg (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ) (congrArg Prod.snd hv)).trans (map_zero _)
    rw [hinj (h2.trans (map_zero L).symm)]
    rfl
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint hsm ?_
  rw [hG]
  exact ⟨hGinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := G.toLinearMap) (by simp)).1 hGinj⟩

variable [T2Space M]

/-- **Tubes around moving squares.** Disjoint embedded upward squares moving in an open set of
`ℝ × M × ℝ` have tubes inside it: height preserving, orientation preserving extensions of the
squares with disjoint images. -/
theorem exists_tubes {ι : Type*} [Finite ι] {κ : ℝ → ι → ℝ × ℝ → M × ℝ}
    (hκ : ∀ c, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × ℝ × ℝ => κ z.1 c z.2))
    (himm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare, Injective (spaceDeriv (κ t c) q))
    (hup : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare, 0 < (spaceDeriv (κ t c) q (0, 1)).2.2)
    (hinj : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c c', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare,
      κ t c q = κ t c' q' → c = c' ∧ q = q')
    {N : Set (ℝ × M × ℝ)} (hN : IsOpen N)
    (hκN : ∀ t ∈ Icc (0 : ℝ) 1, ∀ c, ∀ q ∈ unitSquare, (t, κ t c q) ∈ N) :
    ∃ (T : ι → ℝ × ℝ × ℝ × ℝ → M × ℝ) (W : Set (ℝ × ℝ × ℝ × ℝ)), IsOpen W ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, (t, q.1, q.2, (0 : ℝ)) ∈ W) ∧
      (∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (T c) W) ∧
      (∀ c t x y, T c (t, x, y, 0) = κ t c (x, y)) ∧
      (∀ c w, (T c w).2 = (κ w.1 c (w.2.1, w.2.2.1)).2) ∧
      (∀ c, ∀ w ∈ W, 0 < det3 (spaceDeriv (fun u => T c (w.1, u)) w.2 (1, 0, 0))
        (spaceDeriv (fun u => T c (w.1, u)) w.2 (0, 1, 0))
        (spaceDeriv (fun u => T c (w.1, u)) w.2 (0, 0, 1))) ∧
      (∀ c, ∀ w ∈ W, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ)
        (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) ∞ (fun w => (w.1, T c w)) w) ∧
      (∀ c c', ∀ w ∈ W, ∀ w' ∈ W, w.1 = w'.1 → T c w = T c' w' → c = c' ∧ w = w') ∧
      ∀ c, ∀ w ∈ W, (w.1, T c w) ∈ N := by
  have hsq : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  set Q : Set (ℝ × ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ unitSquare with hQ
  have hQc : IsCompact Q := isCompact_Icc.prod hsq
  have hpush := fun c => exists_horizontal_push (hκ c) hQc
    (fun q hq => himm q.1 hq.1 c q.2 hq.2) (fun q hq => hup q.1 hq.1 c q.2 hq.2)
  choose O P hO hO0 hP hP0 hPd using hpush
  set ρ : ℝ × ℝ × ℝ × ℝ → (ℝ × ℝ × ℝ) × ℝ := fun w => ((w.1, w.2.1, w.2.2.1), w.2.2.2) with hρ
  have hρs : ContDiff ℝ ∞ ρ := by fun_prop
  set T : ι → ℝ × ℝ × ℝ × ℝ → M × ℝ := fun c w =>
    (P c (ρ w), (κ w.1 c (w.2.1, w.2.2.1)).2) with hTdef
  set W₀ : Set (ℝ × ℝ × ℝ × ℝ) := ⋂ c, ρ ⁻¹' O c with hW₀def
  have hW₀ : IsOpen W₀ := isOpen_iInter_of_finite fun c => (hO c).preimage hρs.continuous
  have h0W₀ : ∀ t x y : ℝ, (t, x, y, (0 : ℝ)) ∈ W₀ := fun t x y => mem_iInter.2 fun c => hO0 c _
  have hTs : ∀ c, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (T c) W₀ := by
    intro c
    refine ((hP c).comp hρs.contMDiff.contMDiffOn fun w hw => mem_iInter.1 hw c).prodMk ?_
    exact (contMDiff_snd.comp ((hκ c).comp
      (ContDiff.contMDiff (f := fun w : ℝ × ℝ × ℝ × ℝ => (w.1, w.2.1, w.2.2.1))
        (by fun_prop)))).contMDiffOn
  have hT0 : ∀ c t x y, T c (t, x, y, 0) = κ t c (x, y) := fun c t x y =>
    Prod.ext (hP0 c (t, x, y)) rfl
  set K₀ : Set (ℝ × ℝ × ℝ × ℝ) := (fun q : ℝ × ℝ × ℝ => (q.1, q.2.1, q.2.2, (0 : ℝ))) '' Q
    with hK₀def
  have hK₀ : IsCompact K₀ := hQc.image (by fun_prop)
  -- at the squares the differential keeps the orientation
  have hdet : ∀ c, ∀ w ∈ K₀, 0 < det3 (spaceDeriv (fun u => T c (w.1, u)) w.2 (1, 0, 0))
      (spaceDeriv (fun u => T c (w.1, u)) w.2 (0, 1, 0))
      (spaceDeriv (fun u => T c (w.1, u)) w.2 (0, 0, 1)) := by
    rintro c _ ⟨⟨t, x, y⟩, hq, rfl⟩
    have hd := mdifferentiableAt_slice hW₀ (hTs c) (h0W₀ t x y)
    have hι₁ : HasFDerivAt (fun q : ℝ × ℝ => (q.1, q.2, (0 : ℝ)))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0)) (x, y) :=
      hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const _ _))
    have hι₂ : HasFDerivAt (fun z : ℝ => (x, y, z))
        ((0 : ℝ →L[ℝ] ℝ).prod ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ))) 0 :=
      (hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
    have e1 : ∀ u : ℝ × ℝ, spaceDeriv (fun v => T c (t, v)) (x, y, 0) (u.1, u.2, 0) =
        spaceDeriv (κ t c) (x, y) u := by
      intro u
      have := spaceDeriv_comp_model (g := fun v => T c (t, v))
        (ι := fun q : ℝ × ℝ => (q.1, q.2, (0 : ℝ))) (x := (x, y)) hd hι₁.differentiableAt u
      simp only [hT0, Prod.mk.eta, hι₁.fderiv] at this
      exact this.symm
    have e2 : spaceDeriv (fun v => T c (t, v)) (x, y, 0) (0, 0, 1) =
        ((mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun z => P c ((t, x, y), z)) 0 (1 : ℝ) : ℝ × ℝ).1,
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun z => P c ((t, x, y), z)) 0 (1 : ℝ) : ℝ × ℝ).2,
          0) := by
      have := spaceDeriv_comp_model (g := fun v => T c (t, v))
        (ι := fun z : ℝ => (x, y, z)) (x := 0) hd hι₂.differentiableAt 1
      rw [hι₂.fderiv] at this
      refine this.symm.trans ?_
      refine Prod.ext rfl (Prod.ext rfl ?_)
      show fderiv ℝ (fun _ : ℝ => (κ t c (x, y)).2) 0 1 = 0
      simp
    simp only [e1 (1, 0), e1 (0, 1), e2]
    exact hPd c (t, x, y) hq
  set W₁ : Set (ℝ × ℝ × ℝ × ℝ) := ⋂ c, interior {w | w ∈ W₀ ∧
    0 < det3 (spaceDeriv (fun u => T c (w.1, u)) w.2 (1, 0, 0))
      (spaceDeriv (fun u => T c (w.1, u)) w.2 (0, 1, 0))
      (spaceDeriv (fun u => T c (w.1, u)) w.2 (0, 0, 1)) ∧ (w.1, T c w) ∈ N} with hW₁def
  have hW₁ : IsOpen W₁ := isOpen_iInter_of_finite fun c => isOpen_interior
  have hKW₁ : K₀ ⊆ W₁ := fun w hw => mem_iInter.2 fun c => mem_interior_iff_mem_nhds.2 <| by
    have hwW : w ∈ W₀ := by
      obtain ⟨q, -, rfl⟩ := hw
      exact h0W₀ _ _ _
    have hc : ContinuousAt (fun w : ℝ × ℝ × ℝ × ℝ => (w.1, T c w)) w :=
      continuous_fst.continuousAt.prodMk ((hTs c).continuousOn.continuousAt (hW₀.mem_nhds hwW))
    have hwN : (w.1, T c w) ∈ N := by
      obtain ⟨⟨t, x, y⟩, hq, rfl⟩ := hw
      show (t, T c (t, x, y, 0)) ∈ N
      rw [hT0]
      exact hκN t hq.1 c (x, y) hq.2
    exact Filter.inter_mem (hW₀.mem_nhds hwW) (Filter.inter_mem
      (eventually_det3_spaceDeriv_pos hW₀ (hTs c) hwW (hdet c w hw))
      (hc.preimage_mem_nhds (hN.mem_nhds hwN)))
  have hW₁mem : ∀ c, ∀ w ∈ W₁, w ∈ W₀ ∧
      0 < det3 (spaceDeriv (fun u => T c (w.1, u)) w.2 (1, 0, 0))
        (spaceDeriv (fun u => T c (w.1, u)) w.2 (0, 1, 0))
        (spaceDeriv (fun u => T c (w.1, u)) w.2 (0, 0, 1)) ∧ (w.1, T c w) ∈ N :=
    fun c w hw => (interior_subset (mem_iInter.1 hw c) :)
  have hloc : ∀ c, ∀ w ∈ W₁, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ × ℝ)
      (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) ∞ (fun w => (w.1, T c w)) w := fun c w hw =>
    isLocalDiffeomorphAt_timeTube hW₀ (hTs c) (hW₁mem c w hw).1 (hW₁mem c w hw).2.1
  -- injectivity near the squares, for all of them at once
  let tι : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  set F : ι × ℝ × ℝ × ℝ × ℝ → ℝ × M × ℝ := fun z => (z.2.1, T z.1 z.2) with hFdef
  have hFat : ∀ c, ∀ w ∈ W₁, ContinuousAt F (c, w) := fun c w hw => by
    rw [continuousAt_prod_of_discrete_left]
    exact (hloc c w hw).contMDiffAt.continuousAt
  obtain ⟨U, hU, hKU, hUinj⟩ := InjOn.exists_isOpen_superset (f := F) (s := univ ×ˢ K₀)
    (by
      rintro ⟨c, _⟩ ⟨-, ⟨t, x, y⟩, hq, rfl⟩ ⟨c', _⟩ ⟨-, ⟨t', x', y'⟩, hq', rfl⟩ hh
      obtain rfl : t = t' := congrArg Prod.fst hh
      have h2 : κ t c (x, y) = κ t c' (x', y') := by
        rw [← hT0, ← hT0]
        exact congrArg Prod.snd hh
      obtain ⟨rfl, h3⟩ := hinj t hq.1 c c' (x, y) hq.2 (x', y') hq'.2 h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
      rfl)
    (isCompact_univ.prod hK₀) (fun z hz => hFat z.1 z.2 (hKW₁ hz.2)) (fun z hz => by
      obtain ⟨s, hs, hsi⟩ := (hloc z.1 z.2 (hKW₁ hz.2)).exists_injOn
      refine ⟨{z.1} ×ˢ s, prod_mem_nhds (IsOpen.mem_nhds (isOpen_discrete _) rfl) hs, ?_⟩
      rintro ⟨c, w⟩ ⟨hc, hw⟩ ⟨c', w'⟩ ⟨hc', hw'⟩ hh
      obtain rfl : c = z.1 := hc
      obtain rfl : c' = z.1 := hc'
      exact congrArg _ (hsi hw hw' hh))
  set W : Set (ℝ × ℝ × ℝ × ℝ) := W₁ ∩ ⋂ c, (fun w => (c, w)) ⁻¹' U with hWdef
  refine ⟨T, W, hW₁.inter (isOpen_iInter_of_finite fun c => hU.preimage (by fun_prop)),
    fun t ht q hq => ?_, fun c => (hTs c).mono fun w hw => (hW₁mem c w hw.1).1, hT0,
    fun c w => rfl, fun c w hw => (hW₁mem c w hw.1).2.1, fun c w hw => hloc c w hw.1, ?_,
    fun c w hw => (hW₁mem c w hw.1).2.2⟩
  · have hmem : (t, q.1, q.2, (0 : ℝ)) ∈ K₀ := ⟨(t, q), ⟨ht, hq⟩, rfl⟩
    exact ⟨hKW₁ hmem, mem_iInter.2 fun c => hKU (show (c, _) ∈ univ ×ˢ K₀ from ⟨trivial, hmem⟩)⟩
  · intro c c' w hw w' hw' h1 h2
    exact Prod.mk.inj (hUinj (mem_iInter.1 hw.2 c) (mem_iInter.1 hw'.2 c') (Prod.ext h1 h2))

end RibbonGraphB

end
