import Canon.Other.Proofs.Lemmas.Manifold.Interval.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TraceBordism
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Pushing the trace into its interior

A decreasing height that stays finite at the boundary and is the inverse distance away from it
moves the trace into its interior by a map with bijective differentials.

## Main results

* `Canon.RokhlinTrace.exists_heightProfile`, `Canon.RokhlinTrace.exists_inwardMap`.
-/

noncomputable section

open Set Function Topology Metric Module TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Canon.RokhlinTrace

open Canon.Manifold SpinBall Link.IsOpenTubeFamily

/-- A positive height, decreasing on `[0, ∞)`, which is the inverse from `1` on. -/
theorem exists_heightProfile : ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ (∀ s, 0 < η s) ∧
    (∀ s, 0 ≤ s → deriv η s < 0) ∧ ∀ s, 1 ≤ s → η s = s⁻¹ := by
  set σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hσ.continuous_deriv (by simp)).continuousOn
  set c : ℝ := (2 * (|B| + 1))⁻¹ with hc
  have hc0 : 0 < c := by positivity
  set u : ℝ → ℝ := fun s ↦ s * σ ((s + c / 2) / (c / 4)) with hu
  have hu_eq : ∀ s, -(c / 4) ≤ s → u s = s := fun s hs ↦ by
    show s * σ _ = s
    rw [show σ ((s + c / 2) / (c / 4)) = 1 from Real.smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ (by positivity)]
      linarith), mul_one]
  have hu_lb : ∀ s, -(c / 2) ≤ u s := fun s ↦ by
    rcases le_or_gt s (-(c / 2)) with h | h
    · show -(c / 2) ≤ s * σ _
      rw [show σ ((s + c / 2) / (c / 4)) = 0 from Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)), mul_zero]
      linarith
    · have h₁ := Real.smoothTransition.nonneg ((s + c / 2) / (c / 4))
      have h₂ := Real.smoothTransition.le_one ((s + c / 2) / (c / 4))
      show -(c / 2) ≤ s * σ _
      rcases le_or_gt 0 s with hs | hs
      · nlinarith [mul_nonneg hs h₁]
      · nlinarith [mul_le_mul_of_nonpos_left h₂ hs.le]
  set ρ : ℝ → ℝ := fun s ↦ u s + c * σ (1 - u s) with hρ
  have hρ0 : ∀ s, 0 < ρ s := fun s ↦ by
    show 0 < u s + c * σ (1 - u s)
    rcases le_or_gt (u s) 0 with h | h
    · rw [show σ (1 - u s) = 1 from Real.smoothTransition.one_of_one_le (by linarith), mul_one]
      linarith [hu_lb s]
    · have := mul_nonneg hc0.le (Real.smoothTransition.nonneg (1 - u s))
      linarith
  have hud : ContDiff ℝ ∞ u :=
    contDiff_id.mul (hσ.comp ((contDiff_id.add contDiff_const).div_const _))
  have hρd : ContDiff ℝ ∞ ρ := hud.add (contDiff_const.mul (hσ.comp (contDiff_const.sub hud)))
  have hderiv : ∀ s, 0 ≤ s → 0 < deriv ρ s := fun s hs ↦ by
    have he : ρ =ᶠ[𝓝 s] fun t ↦ t + c * σ (1 - t) := by
      filter_upwards [eventually_ge_nhds (show -(c / 4) < s by linarith)] with t ht
      show u t + c * σ (1 - u t) = _
      rw [hu_eq t ht]
    have hd : HasDerivAt (fun t ↦ t + c * σ (1 - t)) (1 + c * (deriv σ (1 - s) * -1)) s :=
      (hasDerivAt_id s).add ((((hσ.differentiable (by simp)) (1 - s)).hasDerivAt.comp s
        ((hasDerivAt_id s).const_sub 1)).const_mul c)
    rw [he.deriv_eq, hd.deriv]
    rcases le_or_gt s 1 with h1 | h1
    · have hb := (hB (1 - s) ⟨by linarith, by linarith⟩).trans (le_abs_self B)
      have hcB : c * |B| < 1 := by
        rw [hc, inv_mul_lt_iff₀ (by positivity)]
        linarith [abs_nonneg B]
      nlinarith [mul_le_mul_of_nonneg_left ((le_abs_self (deriv σ (1 - s))).trans
        (Real.norm_eq_abs _ ▸ hb)) hc0.le]
    · have h0 : deriv σ (1 - s) = 0 := by
        have : σ =ᶠ[𝓝 (1 - s)] fun _ ↦ 0 := by
          filter_upwards [eventually_le_nhds (show 1 - s < 0 by linarith)] with t ht using
            Real.smoothTransition.zero_of_nonpos ht
        rw [this.deriv_eq, deriv_const]
      rw [h0]
      simp
  refine ⟨fun s ↦ (ρ s)⁻¹, hρd.inv fun s ↦ (hρ0 s).ne', fun s ↦ inv_pos.2 (hρ0 s),
    fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [deriv_fun_inv'' ((hρd.differentiable (by simp)) s) (hρ0 s).ne']
    exact div_neg_of_neg_of_pos (neg_lt_zero.2 (hderiv s hs)) (sq_pos_of_pos (hρ0 s))
  · show (u s + c * σ (1 - u s))⁻¹ = s⁻¹
    rw [hu_eq s (by linarith), show σ (1 - s) = 0 from
      Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]

/-- A line direction stretched by a function with bijective differential. -/
theorem bijective_differential_prodMap_id {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H N] {k : N → ℝ} {p : M × N}
    (hk : MDifferentiableAt I 𝓘(ℝ) k p.2) (hb : Bijective (differential I 𝓘(ℝ) k p.2)) :
    Bijective (differential ((𝓡 3).prod I) ((𝓡 3).prod 𝓘(ℝ)) (Prod.map id k) p) := by
  have e : differential ((𝓡 3).prod I) ((𝓡 3).prod 𝓘(ℝ)) (Prod.map id k) p =
      (ContinuousLinearMap.id ℝ _).prodMap (differential I 𝓘(ℝ) k p.2) :=
    (mfderiv_prodMap mdifferentiableAt_id hk).trans (by rw [mfderiv_id]; rfl)
  rw [e]
  exact bijective_id.prodMap hb

/-- A function of the line with non-zero derivative has bijective differential. -/
theorem bijective_differential_of_deriv_ne_zero {k : ℝ → ℝ} {t : ℝ} (hk : deriv k t ≠ 0) :
    Bijective (differential 𝓘(ℝ) 𝓘(ℝ) k t) := by
  have e : ∀ x, differential 𝓘(ℝ) 𝓘(ℝ) k t x = x * deriv k t := fun x ↦ by
    rw [differential, mfderiv_eq_fderiv]
    exact fderiv_eq_smul_deriv x
  exact ⟨fun x y h ↦ mul_right_cancel₀ hk (by rw [← e, ← e, h]),
    fun y ↦ ⟨y / deriv k t, by rw [e, div_mul_cancel₀ _ hk]⟩⟩

variable {L : Link} [NeZero L.numComponents]
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {M : ClosedOrientedManifold 3} {ψ : SphereThree → M.carrier}
  {σ : Fin L.numComponents → ℝ × ℂ → M.carrier}

open scoped Classical in
/-- The interior with the part above height one reparametrised by `η`. -/
def stretchEnd (g : L.IsSurgeryGluing M.orientation τ ψ σ) (η : ℝ → ℝ)
    (x : TraceInterior g.tubes) : TraceInterior g.tubes :=
  if 1 < height g.tubes x then
    (collarEndDiffeo g).symm (Prod.map id (fun t ↦ η t⁻¹) (collarEnd g x)) else x

variable {g : L.IsSurgeryGluing M.orientation τ ψ σ} {η : ℝ → ℝ}

/-- Below height `exp 1` nothing moves. -/
theorem stretchEnd_of_lt (hη : ∀ s, 1 ≤ s → η s = s⁻¹) {x : TraceInterior g.tubes}
    (hx : height g.tubes x < Real.exp 1) : stretchEnd g η x = x := by
  unfold stretchEnd
  split_ifs with h
  · have hl := collarEnd_snd g h
    have h₀ : 0 < (collarEnd g x).2 := hl ▸ Real.log_pos h
    have h₁ : (collarEnd g x).2 < 1 :=
      hl ▸ (Real.log_lt_iff_lt_exp (one_pos.trans h)).2 hx
    rw [show Prod.map id (fun t ↦ η t⁻¹) (collarEnd g x) = collarEnd g x from
      Prod.ext rfl ((hη _ ((one_le_inv₀ h₀).2 h₁.le)).trans (inv_inv _))]
    exact (collarEndDiffeo g).left_inv h
  · rfl

theorem stretch_mem_target (hpos : ∀ s, 0 < η s) (p : M.carrier × ℝ) :
    Prod.map id (fun t ↦ η t⁻¹) p ∈ (collarEndDiffeo g).target := by
  rw [target_collarEndDiffeo]
  exact hpos _

/-- The reparametrised interior map is smooth with bijective differentials. -/
theorem contMDiffAt_stretchEnd (hd : ContDiff ℝ ∞ η) (hpos : ∀ s, 0 < η s)
    (hdec : ∀ s, 0 ≤ s → deriv η s < 0) (hη : ∀ s, 1 ≤ s → η s = s⁻¹)
    (x : TraceInterior g.tubes) :
    ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (stretchEnd g η) x ∧
      Bijective (differential 𝓘(ℝ, V) 𝓘(ℝ, V) (stretchEnd g η) x) := by
  rcases lt_or_ge 1 (height g.tubes x) with h | h
  · have hev : stretchEnd g η =ᶠ[𝓝 x] (collarEndDiffeo g).symm ∘
        (Prod.map (id : M.carrier → M.carrier) (fun t ↦ η t⁻¹) ∘ collarEnd g) := by
      filter_upwards [(isOpen_lt continuous_const (continuous_height g.tubes)).mem_nhds h] with y hy
      exact if_pos hy
    have ht : 0 < (collarEnd g x).2 := collarEnd_snd g h ▸ Real.log_pos h
    have hG := isLocalDiffeomorphAt_collarEnd g h
    have hS : IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ, V) ∞ (collarEndDiffeo g).symm
        (Prod.map id (fun t ↦ η t⁻¹) (collarEnd g x)) :=
      ⟨(collarEndDiffeo g).symm, stretch_mem_target hpos _, fun _ _ ↦ rfl⟩
    have hk : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) ∞ (fun t ↦ η t⁻¹) (collarEnd g x).2 :=
      (hd.contDiffAt.comp _ (contDiffAt_inv ℝ ht.ne')).contMDiffAt
    have hP : ContMDiffAt ((𝓡 3).prod 𝓘(ℝ)) ((𝓡 3).prod 𝓘(ℝ)) ∞
        (Prod.map (id : M.carrier → M.carrier) fun t ↦ η t⁻¹) (collarEnd g x) :=
      contMDiffAt_id.prodMap hk
    refine ⟨(hS.contMDiffAt.comp x (hP.comp x hG.contMDiffAt)).congr_of_eventuallyEq hev, ?_⟩
    rw [show differential 𝓘(ℝ, V) 𝓘(ℝ, V) (stretchEnd g η) x = differential 𝓘(ℝ, V) 𝓘(ℝ, V)
        ((collarEndDiffeo g).symm ∘
          (Prod.map (id : M.carrier → M.carrier) (fun t ↦ η t⁻¹) ∘ collarEnd g)) x
        from hev.mfderiv_eq,
      differential_comp (f := Prod.map (id : M.carrier → M.carrier) (fun t ↦ η t⁻¹) ∘ collarEnd g)
        (hS.mdifferentiableAt (by simp))
        ((hP.comp x hG.contMDiffAt).mdifferentiableAt (by simp)),
      differential_comp (hP.mdifferentiableAt (by simp)) (hG.mdifferentiableAt (by simp))]
    refine (bijective_differential hS (by simp)).comp
      ((bijective_differential_prodMap_id (hk.mdifferentiableAt (by simp))
        (bijective_differential_of_deriv_ne_zero ?_)).comp (bijective_differential hG (by simp)))
    have hdd : HasDerivAt (fun t ↦ η t⁻¹)
        (deriv η (collarEnd g x).2⁻¹ * -((collarEnd g x).2 ^ 2)⁻¹) (collarEnd g x).2 :=
      ((hd.differentiable (by simp)) _).hasDerivAt.comp _ (hasDerivAt_inv ht.ne')
    rw [hdd.deriv]
    exact mul_ne_zero (hdec _ (inv_pos.2 ht).le).ne (neg_ne_zero.2 (by positivity))
  · have hev : stretchEnd g η =ᶠ[𝓝 x] id := by
      filter_upwards [(isOpen_lt (continuous_height g.tubes) continuous_const).mem_nhds
        (show height g.tubes x < Real.exp 1 from h.trans_lt (Real.one_lt_exp_iff.2 one_pos))]
        with y hy using stretchEnd_of_lt hη hy
    refine ⟨contMDiffAt_id.congr_of_eventuallyEq hev, ?_⟩
    rw [show differential 𝓘(ℝ, V) 𝓘(ℝ, V) (stretchEnd g η) x =
        differential 𝓘(ℝ, V) 𝓘(ℝ, V) (id : TraceInterior g.tubes → TraceInterior g.tubes) x
        from hev.mfderiv_eq, differential, mfderiv_id]
    exact bijective_id

variable (g)

/-- The trace moves into its interior by a map with bijective differentials, along the collar by
a decreasing height. -/
theorem exists_inwardMap :
    ∃ (j : (traceBordism g).carrier → TraceInterior g.tubes) (η : ℝ → ℝ),
      ContMDiff (collarModel 3) 𝓘(ℝ, V) 1 j ∧
      (∀ x, Bijective (differential (collarModel 3) 𝓘(ℝ, V) j x)) ∧
      ContDiff ℝ ∞ η ∧ (∀ s, 0 < η s) ∧ deriv η 0 < 0 ∧
      ∀ q (hq : q ∉ L.sphereImage) (s : ℝ), 0 ≤ s →
        j ((traceBordism g).inCollar (ψ q, halfLineMk s)) =
          OpenGluing.left (gluingMap g.tubes)
            ⟨polarChart (q, η s), polarChart_mem_ballPart.2 (.inr hq)⟩ := by
  obtain ⟨η, hd, hpos, hdec, hη⟩ := exists_heightProfile
  let fL : CollaredInterior g.tubes → TraceInterior g.tubes :=
    stretchEnd g η ∘ (toCollared g.tubes).symm
  let fR : M.Collar → TraceInterior g.tubes :=
    (collarEndDiffeo g).symm ∘ Prod.map (id : M.carrier → M.carrier) (η ∘ halfLineCoord)
  have hagree : ∀ p ∈ (collarGluing g).source, fR p = fL (collarGluing g p) := by
    intro p hp
    obtain ⟨hH, -⟩ := log_height_attachCollar g (mem_source_collarGluing.1 hp)
    have hm := collarHeight_mem_target g (mem_source_collarGluing.1 hp)
    show _ = stretchEnd g η ((toCollared g.tubes).symm
      (toCollared g.tubes ((collarEndDiffeo g).symm (collarHeight p))))
    rw [Diffeomorph.symm_apply_apply, stretchEnd, if_pos hH, ← collarEndDiffeo_apply,
      show collarEndDiffeo g ((collarEndDiffeo g).symm (collarHeight p)) = collarHeight p from
        (collarEndDiffeo g).right_inv hm]
    simp only [fR, Function.comp_apply, collarHeight, Prod.map, id_eq, inv_inv]
  have htar : ∀ p : M.Collar, Prod.map (id : M.carrier → M.carrier) (η ∘ halfLineCoord) p ∈
      (collarEndDiffeo g).target := fun p ↦ by
    rw [target_collarEndDiffeo]
    exact hpos _
  have hS : ∀ p : M.Collar, IsLocalDiffeomorphAt ((𝓡 3).prod 𝓘(ℝ)) 𝓘(ℝ, V) ∞
      (collarEndDiffeo g).symm (Prod.map id (η ∘ halfLineCoord) p) := fun p ↦
    ⟨(collarEndDiffeo g).symm, htar p, fun _ _ ↦ rfl⟩
  have hk : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ (η ∘ halfLineCoord) :=
    hd.contMDiff.comp contMDiff_halfLineCoord
  have hP : ContMDiff (collarModel 3) ((𝓡 3).prod 𝓘(ℝ)) ∞
      (Prod.map (id : M.carrier → M.carrier) (η ∘ halfLineCoord)) :=
    contMDiff_id.prodMap hk
  have hfR : ContMDiff (collarModel 3) 𝓘(ℝ, V) ∞ fR := fun p ↦
    (hS p).contMDiffAt.comp p (hP p)
  have hfL : ContMDiff (collarModel 3) 𝓘(ℝ, V) ∞ fL := fun a ↦
    (contMDiffAt_stretchEnd hd hpos hdec hη _).1.comp a
      ((toCollared g.tubes).symm.contMDiff a)
  let j : (traceBordism g).carrier → TraceInterior g.tubes := OpenGluing.desc (collarGluing g) fL fR
  have hj : ContMDiff (collarModel 3) 𝓘(ℝ, V) ∞ j := OpenGluing.contMDiff_desc hagree hfL hfR
  refine ⟨j, η, hj.of_le (by simp), fun x ↦ ?_, hd, hpos, hdec 0 le_rfl, fun q hq s hs ↦ ?_⟩
  · obtain ⟨a, rfl⟩ | ⟨p, -, rfl⟩ := OpenGluing.exists_left_or_right (Φ := collarGluing g) x
    · have hl := OpenGluing.isLocalDiffeomorph_left (Φ := collarGluing g) a
      have hb : Bijective (differential (collarModel 3) 𝓘(ℝ, V) fL a) := by
        rw [differential_comp
          ((contMDiffAt_stretchEnd hd hpos hdec hη _).1.mdifferentiableAt (by simp))
          ((toCollared g.tubes).symm.mdifferentiable (by simp) a)]
        exact (contMDiffAt_stretchEnd hd hpos hdec hη _).2.comp
          (bijective_differential ((toCollared g.tubes).symm.isLocalDiffeomorph a) (by simp))
      rw [← show j ∘ OpenGluing.left (collarGluing g) = fL from rfl,
        differential_comp ((hj _).mdifferentiableAt (by simp))
          (hl.mdifferentiableAt (by simp))] at hb
      exact ((bijective_differential hl (by simp)).of_comp_iff _).1 hb
    · have hl := OpenGluing.isLocalDiffeomorph_right (Φ := collarGluing g) p
      have hb : Bijective (differential (collarModel 3) 𝓘(ℝ, V) fR p) := by
        rw [differential_comp ((hS p).mdifferentiableAt (by simp))
          ((hP p).mdifferentiableAt (by simp))]
        refine (bijective_differential (hS p) (by simp)).comp
          (bijective_differential_prodMap_id ((hk p.2).mdifferentiableAt (by simp)) ?_)
        rw [differential_comp ((hd.contMDiff _).mdifferentiableAt (by simp))
          ((contMDiff_halfLineCoord (n := 1) _).mdifferentiableAt one_ne_zero),
          differential_halfLineCoord]
        exact (bijective_differential_of_deriv_ne_zero
          (hdec _ (halfLineCoord_nonneg _)).ne).comp
            ⟨fun a b hab ↦ PiLp.ext fun i ↦ by rwa [Subsingleton.elim i 0],
              fun a ↦ ⟨WithLp.toLp 2 fun _ ↦ a, rfl⟩⟩
      rw [← show j ∘ OpenGluing.right (collarGluing g) = fR from
          funext (OpenGluing.desc_right hagree),
        differential_comp ((hj _).mdifferentiableAt (by simp))
          (hl.mdifferentiableAt (by simp))] at hb
      exact ((bijective_differential hl (by simp)).of_comp_iff _).1 hb
  · show OpenGluing.desc (collarGluing g) fL fR (OpenGluing.right _ (ψ q, halfLineMk s)) = _
    rw [OpenGluing.desc_right hagree]
    have hH : 1 < height g.tubes (OpenGluing.left (gluingMap g.tubes)
        ⟨polarChart (q, η s), polarChart_mem_ballPart.2 (.inr hq)⟩) := by
      rw [height_left, norm_polarChart]
      exact Real.one_lt_exp_iff.2 (hpos s)
    have he : collarEnd g (OpenGluing.left (gluingMap g.tubes)
        ⟨polarChart (q, η s), polarChart_mem_ballPart.2 (.inr hq)⟩) =
          Prod.map id (η ∘ halfLineCoord) (ψ q, halfLineMk s) := by
      rw [collarEnd_left, direction_polarChart, norm_polarChart, Real.log_exp]
      simp [hs]
    show (collarEndDiffeo g).symm _ = _
    rw [← he]
    exact (collarEndDiffeo g).left_inv hH

end Canon.RokhlinTrace

end
