/-
The angle of the annulus in a window of a decomposing surface.
-/
import Canon.Lemmas.BorderedFloer.CurveFloer.LuneTurning
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Compatible
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The angle of an annulus in a window

The strip of a window between the heights `-1` and `1` on the boundary lies in one annulus.  The
velocity across the annulus has a continuous angle on the strip.  It makes no full turn between
the two edges, since read in the coordinates of the annulus the vertical segments of the strip are
embedded arcs from one side to the other, whose secants from their ends never are horizontal.

## Main results

* `Sutured.GoodSurface.Window.exists_isAngle`: every window has an angle.
-/

open scoped Manifold ContDiff Topology
open Set Function Manifold Filter BorderedFloer.CurveFloer

noncomputable section

namespace Sutured.GoodSurface

/-- An embedded arc rising from one horizontal line to another, and a field which is nowhere
opposite to its velocity and points up at both ends: the field makes no half turn. -/
theorem halfTurns_eq_of_rising {c c' A : ℝ → ℝ × ℝ} {φ : ℝ → ℝ}
    (hd : ∀ v ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt c (c' v) (Icc (-1) 1) v)
    (hc : ContinuousOn c' (Icc (-1) 1)) (h0 : ∀ v ∈ Icc (-1 : ℝ) 1, c' v ≠ 0)
    (hinj : InjOn c (Icc (-1) 1)) (hbot : ∀ v ∈ Ioc (-1 : ℝ) 1, (c (-1)).2 < (c v).2)
    (htop : ∀ v ∈ Ico (-1 : ℝ) 1, (c v).2 < (c 1).2)
    (hφ : ContinuousOn φ (Icc (-1) 1)) (hφA : ∀ v ∈ Icc (-1 : ℝ) 1, IsAngle (φ v) (A v))
    (hop : ∀ v ∈ Icc (-1 : ℝ) 1, ∀ l : ℝ, 0 < l → c' v ≠ -(l • A v))
    (hend : ∀ v : ℝ, v = -1 ∨ v = 1 → (A v).2 * (c' v).2 = 1) :
    halfTurns (φ (-1)) = halfTurns (φ 1) ∧ 0 < Real.sin (φ (-1)) ∧ 0 < Real.sin (φ 1) := by
  have hm : (-1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hp : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain ⟨F, hF, hFd, hFs⟩ := exists_secant_angle (by norm_num) hd hc h0 hinj
  have c1 : ContinuousOn (fun t => F (-1, t)) (Icc (-1) 1) :=
    hF.comp (by fun_prop) fun t ht => ⟨le_rfl, ht.1, ht.2⟩
  have c2 : ContinuousOn (fun s => F (s, 1)) (Icc (-1) 1) :=
    hF.comp (by fun_prop) fun s hs => ⟨hs.1, hs.2, le_rfl⟩
  have key : ∀ (G : ℝ → ℝ) (s : Set ℝ) (p : ℝ), ContinuousWithinAt G s p → p ∈ closure s →
      (∀ t ∈ s, 0 < Real.sin (G t)) → 0 ≤ Real.sin (G p) := fun G s p hG hps ht =>
    isClosed_Ici.closure_subset_iff.2 (by
      rintro _ ⟨t, hts, rfl⟩
      exact (ht t hts).le)
      ((Real.continuous_sin.continuousAt.comp_continuousWithinAt hG).mem_closure_image hps)
  have hne : ∀ v, v = -1 ∨ v = 1 → v ∈ Icc (-1 : ℝ) 1 → Real.sin (F (v, v)) ≠ 0 := by
    intro v hv hvI h
    have := hend v hv
    rw [(hFd v hvI).snd_eq_zero_iff.2 h, mul_zero] at this
    exact zero_ne_one this
  have e1 : ∀ t ∈ Ioc (-1 : ℝ) 1, 0 < Real.sin (F (-1, t)) := fun t ht =>
    (hFs (-1) t le_rfl ht.1 ht.2).snd_pos_iff.1 (by simpa using hbot t ht)
  have e2 : ∀ s ∈ Ico (-1 : ℝ) 1, 0 < Real.sin (F (s, 1)) := fun s hs =>
    (hFs s 1 hs.1 hs.2 le_rfl).snd_pos_iff.1 (by simpa using htop s hs)
  have sm : 0 < Real.sin (F (-1, -1)) :=
    (key _ _ (-1) ((c1 _ hm).mono Ioc_subset_Icc_self)
      (by rw [closure_Ioc (by norm_num)]; exact hm) e1).lt_of_ne (hne _ (Or.inl rfl) hm).symm
  have sp : 0 < Real.sin (F (1, 1)) :=
    (key _ _ 1 ((c2 _ hp).mono Ico_subset_Icc_self)
      (by rw [closure_Ico (by norm_num)]; exact hp) e2).lt_of_ne (hne _ (Or.inr rfl) hp).symm
  have hF1 : halfTurns (F (-1, -1)) = halfTurns (F (-1, 1)) :=
    halfTurns_eq_of_isPreconnected isPreconnected_Icc c1 (fun t ht => by
      rcases eq_or_lt_of_le ht.1 with h | h
      · subst h; exact sm.ne'
      · exact (e1 t ⟨h, ht.2⟩).ne') hm hp
  have hF2 : halfTurns (F (-1, 1)) = halfTurns (F (1, 1)) :=
    halfTurns_eq_of_isPreconnected isPreconnected_Icc c2 (fun s hs => by
      rcases eq_or_lt_of_le hs.2 with h | h
      · subst h; exact sp.ne'
      · exact (e2 s ⟨hs.1, h⟩).ne') hm hp
  have hA : ∀ v, v = -1 ∨ v = 1 → v ∈ Icc (-1 : ℝ) 1 → 0 < Real.sin (F (v, v)) →
      0 < Real.sin (φ v) := fun v hv hvI hs =>
    (hφA v hvI).snd_pos_iff.1
      (pos_of_mul_pos_left (by rw [hend v hv]; exact one_pos) ((hFd v hvI).snd_pos_iff.2 hs).le)
  have am := hA _ (Or.inl rfl) hm sm
  have ap := hA _ (Or.inr rfl) hp sp
  refine ⟨?_, am, ap⟩
  have h := halfTurns_sub_eq isPreconnected_Icc hφ
    (hF.comp (continuous_id.prodMk continuous_id).continuousOn fun t ht => ⟨ht.1, le_rfl, ht.2⟩)
    (fun v hv hcos => ?_) hm hp (mul_pos am sm) (mul_pos ap sp)
  · simp only [Function.comp_apply, id_eq] at h
    omega
  simp only [Function.comp_apply, id_eq] at hcos
  obtain ⟨r, hr, hrA⟩ := hφA v hv
  obtain ⟨r', hr', hrF⟩ := hFd v hv
  have hs : Real.sin (φ v - F (v, v)) = 0 := by
    nlinarith [Real.sin_sq_add_cos_sq (φ v - F (v, v))]
  have hsin : Real.sin (F (v, v)) = -Real.sin (φ v) := by
    have := Real.sin_sub (φ v) (φ v - F (v, v))
    rw [sub_sub_cancel, hcos, hs] at this
    linarith
  have hcos' : Real.cos (F (v, v)) = -Real.cos (φ v) := by
    have := Real.cos_sub (φ v) (φ v - F (v, v))
    rw [sub_sub_cancel, hcos, hs] at this
    linarith
  refine hop v hv (r' / r) (div_pos hr' hr) ?_
  rw [hrA, hrF, hsin, hcos']
  simp only [Prod.smul_mk, Prod.neg_mk, smul_eq_mul, Prod.mk.injEq]
  constructor <;> field_simp

/-- The preimage of the vertical vector under a linear map, mirrored when the map reverses the
plane, is nowhere opposite to the image of the vertical vector. -/
theorem ne_neg_smul_of_preimage {ε l p q α β x y : ℝ} (hε : ε * ε = 1) (hl : 0 < l)
    (hd : 0 < ε * (p * β - α * q)) (h1 : x * p + y * α = 0) (h2 : x * q + y * β = 1) :
    (-(ε * x), y) ≠ -(l • ((α, β) : ℝ × ℝ)) := by
  intro h
  simp only [Prod.smul_mk, Prod.neg_mk, smul_eq_mul, Prod.mk.injEq, neg_inj] at h
  obtain ⟨hx, rfl⟩ := h
  have hx' : x = ε * l * α := by linear_combination ε * hx - x * hε
  subst hx'
  rcases eq_or_ne α 0 with h0 | h0
  · subst h0
    nlinarith [mul_nonneg hl.le (mul_self_nonneg β)]
  · have hpq : ε * p = β := mul_left_cancel₀ (mul_ne_zero hl.ne' h0) (by linear_combination h1)
    have h3 : ε * (p * β - α * q) * l = -1 := by
      linear_combination (-1 : ℝ) * h2 + (l * β) * hpq
    nlinarith [mul_pos hd hl]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ}

namespace Window

variable (W : Window S)

/-- The differential of the coordinates of a window reads vectors. -/
theorem mfderiv_coords {p : M} (hp : p ∈ range W.chart) (a : TangentSpace (𝓡∂ 3) p) :
    (mfderiv (𝓡∂ 3) (𝓡∂ 3) W.coords p a : EuclideanSpace ℝ (Fin 3)) = W.read p a := by
  have ho : IsOpen (range W.chart) := W.isOpenEmbedding.isOpen_range
  refine ((W.frame (W.coords p)).symm_apply_eq.2 ?_).symm
  have hd : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) W.coords p :=
    ((W.contMDiffOn_coords p hp).contMDiffAt (ho.mem_nhds hp)).mdifferentiableAt (by simp)
  have he : W.chart ∘ W.coords =ᶠ[𝓝 p] id := by
    filter_upwards [ho.mem_nhds hp] with q hq using W.chart_coords hq
  have hc := mfderiv_comp p (W.contMDiff.mdifferentiable (by simp) _) hd
  rw [he.mfderiv_eq, mfderiv_id] at hc
  exact DFunLike.congr_fun hc a

/-- A lift of the collar `i` to the plane. -/
def liftedCollar (i : Fin γ.numAnnuli) (q : ℝ × ℝ) : M :=
  γ.collar i (Circle.exp q.1, q.2)

/-- The lifted collar read in the window. -/
def collarReading (i : Fin γ.numAnnuli) (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (W.coords (liftedCollar i q)).1

/-- The position and the height of the lifted collar in the window. -/
def collarPlane (i : Fin γ.numAnnuli) (q : ℝ × ℝ) : ℝ × ℝ :=
  (W.collarReading i q 1, W.collarReading i q 2)

/-- The part of the plane whose lifted collar is in the window. -/
def collarDomain (i : Fin γ.numAnnuli) : Set (ℝ × ℝ) :=
  liftedCollar i ⁻¹' range W.chart

theorem contMDiff_liftedCollar (i : Fin γ.numAnnuli) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) ∞ (liftedCollar (γ := γ) i) :=
  (γ.collar i).contMDiff.comp ((contMDiff_circleExp.comp contDiff_fst.contMDiff).prodMk
    contDiff_snd.contMDiff)

theorem isOpen_collarDomain (i : Fin γ.numAnnuli) : IsOpen (W.collarDomain i) :=
  W.isOpenEmbedding.isOpen_range.preimage (contMDiff_liftedCollar i).continuous

theorem contDiffOn_collarPlane (i : Fin γ.numAnnuli) :
    ContDiffOn ℝ ∞ (W.collarPlane i) (W.collarDomain i) := by
  have h : ContDiffOn ℝ ∞ (W.collarReading i) (W.collarDomain i) :=
    contMDiffOn_iff_contDiffOn.1 ((𝓡∂ 3).contMDiff.comp_contMDiffOn
      (W.contMDiffOn_coords.comp (contMDiff_liftedCollar i).contMDiffOn fun _ hq => hq))
  exact ((EuclideanSpace.proj (1 : Fin 3) (𝕜 := ℝ)).contDiff.comp_contDiffOn h).prodMk
    ((EuclideanSpace.proj (2 : Fin 3) (𝕜 := ℝ)).contDiff.comp_contDiffOn h)

theorem hasFDerivAt_collarReading {i : Fin γ.numAnnuli} {q : ℝ × ℝ} (hq : q ∈ W.collarDomain i) :
    ∃ D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3), HasFDerivAt (W.collarReading i) D q ∧
      ∀ w, D w = W.read (liftedCollar i q)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) (liftedCollar (γ := γ) i) q w) := by
  have hdC : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) W.coords (liftedCollar i q) :=
    ((W.contMDiffOn_coords _ hq).contMDiffAt
      (W.isOpenEmbedding.isOpen_range.mem_nhds hq)).mdifferentiableAt (by simp)
  have hdΓ := (contMDiff_liftedCollar (γ := γ) i).mdifferentiable (by simp) q
  have h := ((𝓡∂ 3).hasMFDerivAt (x := W.coords (liftedCollar i q))).comp q
    (hdC.hasMFDerivAt.comp q hdΓ.hasMFDerivAt)
  exact ⟨_, hasMFDerivAt_iff_hasFDerivAt.1 h, fun w => W.mfderiv_coords hq _⟩

/-- Where the lifted collar is in the window: on the boundary, on the side of its height. -/
theorem collarReading_spec {i : Fin γ.numAnnuli} {q : ℝ × ℝ} (hq : q ∈ W.collarDomain i) :
    W.collarReading i q 0 = 0 ∧ (1 ≤ q.2 ↔ 1 ≤ W.collarReading i q 2) ∧
      (q.2 ≤ -1 ↔ W.collarReading i q 2 ≤ -1) := by
  set x := W.coords (liftedCollar i q) with hx
  have hc : W.chart x = γ.collar i (Circle.exp q.1, q.2) := W.chart_coords hq
  have hP := W.mem_rPlus_iff x
  have hM := W.mem_rMinus_iff x
  rw [hc, γ.mem_rPlus_iff] at hP
  rw [hc, γ.mem_rMinus_iff] at hM
  have h0 : x.1 0 = 0 := by
    rcases le_or_gt 1 q.2 with h1 | h1
    · exact (hP.1 h1).1
    rcases le_or_gt q.2 (-1) with h2 | h2
    · exact (hM.1 h2).1
    · exact ((W.mem_annuli_iff x).1
        (hc ▸ mem_iUnion.2 ⟨i, (Circle.exp q.1, q.2), ⟨h2.le, h1.le⟩, rfl⟩)).1
  exact ⟨h0, ⟨fun h => (hP.1 h).2, fun h => hP.2 ⟨h0, h⟩⟩,
    ⟨fun h => (hM.1 h).2, fun h => hM.2 ⟨h0, h⟩⟩⟩

/-- The differential of the lifted collar in the window is parallel to the boundary. -/
theorem hasFDerivAt_collarReading_apply_zero {i : Fin γ.numAnnuli} {q : ℝ × ℝ}
    (hq : q ∈ W.collarDomain i) {D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hD : HasFDerivAt (W.collarReading i) D q) (w : ℝ × ℝ) : D w 0 = 0 := by
  have h0 : (fun p => W.collarReading i p 0) =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
    filter_upwards [(W.isOpen_collarDomain i).mem_nhds hq] with p hp
    exact (W.collarReading_spec hp).1
  have h := ((EuclideanSpace.proj (0 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp q hD).unique
    ((hasFDerivAt_const (0 : ℝ) q).congr_of_eventuallyEq h0)
  simpa using DFunLike.congr_fun h w

/-- The velocity across the annulus, read in the window. -/
theorem read_velocity {i : Fin γ.numAnnuli} {q : ℝ × ℝ} (hq : q ∈ W.collarDomain i) :
    W.read (γ.collar i (Circle.exp q.1, q.2))
        ((mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (Circle.exp q.1, s)) q.2 (1 : ℝ) :
          EuclideanSpace ℝ (Fin 3))) =
      !₂[0, (fderiv ℝ (W.collarPlane i) q (0, 1)).1, (fderiv ℝ (W.collarPlane i) q (0, 1)).2] := by
  obtain ⟨D, hD, hDr⟩ := W.hasFDerivAt_collarReading hq
  have hline : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => (q.1, s)) q.2
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)).hasMFDerivAt
  have hdΓ := (contMDiff_liftedCollar (γ := γ) i).mdifferentiable (by simp) q
  have hv := DFunLike.congr_fun (hdΓ.hasMFDerivAt.comp q.2 hline).mfderiv (1 : ℝ)
  have hP : HasFDerivAt (W.collarPlane i)
      (((EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp D).prod
        ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).comp D)) q :=
    ((EuclideanSpace.proj (1 : Fin 3) (𝕜 := ℝ)).hasFDerivAt.comp q hD).prodMk
      ((EuclideanSpace.proj (2 : Fin 3) (𝕜 := ℝ)).hasFDerivAt.comp q hD)
  have hD0 : (D (0, 1)) 0 = 0 := W.hasFDerivAt_collarReading_apply_zero hq hD _
  have hD' : D (0, 1) = W.read (γ.collar i (Circle.exp q.1, q.2))
      ((mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (Circle.exp q.1, s)) q.2 (1 : ℝ) :
        EuclideanSpace ℝ (Fin 3))) := by
    rw [hDr]
    exact congrArg (fun a : EuclideanSpace ℝ (Fin 3) => W.read (liftedCollar i q) a) hv.symm
  rw [← hD', hP.fderiv]
  ext j
  fin_cases j <;> simp [hD0]

/-- The lifted collar has injective differential in the window. -/
theorem injective_fderiv_collarPlane {i : Fin γ.numAnnuli} {q : ℝ × ℝ} (hq : q ∈ W.collarDomain i) :
    Injective (fderiv ℝ (W.collarPlane i) q) := by
  obtain ⟨D, hD, hDr⟩ := W.hasFDerivAt_collarReading hq
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hP := ((EuclideanSpace.proj (1 : Fin 3) (𝕜 := ℝ)).hasFDerivAt.comp q hD).prodMk
    ((EuclideanSpace.proj (2 : Fin 3) (𝕜 := ℝ)).hasFDerivAt.comp q hD)
  rw [show fderiv ℝ (W.collarPlane i) q = _ from hP.fderiv] at hw
  have hD0 : (D w) 0 = 0 := W.hasFDerivAt_collarReading_apply_zero hq hD w
  have hzero : D w = 0 := by
    simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
      Prod.mk_eq_zero] at hw
    ext j
    fin_cases j
    exacts [hD0, hw.1, hw.2]
  have hdΓ := (contMDiff_liftedCollar (γ := γ) i).mdifferentiable (by simp) q
  let L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) (liftedCollar (γ := γ) i) q
  have hL : L w = 0 := by
    have h : W.read (liftedCollar i q) (L w) = 0 := (hDr w).symm.trans hzero
    exact (W.frame _).symm.map_eq_zero_iff.1 h
  obtain ⟨ν, hν⟩ : ∃ ν : TangentSpace (𝓡∂ 3) (γ.collar i (Circle.exp q.1, q.2)),
      Manifold.IsOutwardPointing (𝓡∂ 3) (γ.collar i (Circle.exp q.1, q.2)) ν := by
    rw [show γ.collar i (Circle.exp q.1, q.2) = W.chart (W.coords (liftedCollar i q)) from
      (W.chart_coords hq).symm]
    exact ⟨_, (W.isOutwardPointing_write_iff (W.collarReading_spec hq).1
      (EuclideanSpace.single 0 (-1))).2 (by simp)⟩
  obtain ⟨b, hb, -⟩ := γ.positive i (Circle.exp q.1) q.2 ν hν
  have hline1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => (q.1 + s, q.2)) 0
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ)) :=
    (((hasFDerivAt_id (0 : ℝ)).const_add q.1).prodMk (hasFDerivAt_const q.2 0)).hasMFDerivAt
  have hline2 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => (q.1, s)) q.2
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    ((hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)).hasMFDerivAt
  have hdΓ' : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 3) (liftedCollar (γ := γ) i) (q.1 + 0, q.2) L := by
    rw [show (q.1 + (0 : ℝ), q.2) = q by simp]
    exact hdΓ.hasMFDerivAt
  have v1 := DFunLike.congr_fun (hdΓ'.comp (0 : ℝ) hline1).mfderiv (1 : ℝ)
  have v2 := DFunLike.congr_fun (hdΓ.hasMFDerivAt.comp q.2 hline2).mfderiv (1 : ℝ)
  have e1 : (fun s : ℝ => γ.collar i (Circle.exp q.1 * Circle.exp s, q.2)) =
      liftedCollar i ∘ fun s : ℝ => (q.1 + s, q.2) := funext fun s => by
    simp [liftedCollar, Circle.exp_add]
  have hw1 : w.1 • L (1, 0) + w.2 • L (0, 1) = 0 := by
    rw [← map_smul, ← map_smul, ← map_add]
    simpa using hL
  have hli := Fintype.linearIndependent_iff.1
    (b.linearIndependent.comp (Fin.cast finrank_euclideanSpace_fin.symm) (Fin.cast_injective _))
    ![0, w.1, w.2]
  have hb' : ∀ j, b (Fin.cast finrank_euclideanSpace_fin.symm j) =
      ![ν, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (Circle.exp q.1 * Circle.exp s, q.2))
        0 (1 : ℝ), mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (Circle.exp q.1, s)) q.2
        (1 : ℝ)] j := fun j => by rw [hb]; rfl
  have hall := hli (by
    simp only [Fin.sum_univ_three, Function.comp_apply, hb', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_smul,
      zero_add]
    rw [e1]
    exact (congrArg₂ (fun a c : EuclideanSpace ℝ (Fin 3) => w.1 • a + w.2 • c) v1 v2).trans hw1)
  exact Prod.ext (by simpa using hall 1) (by simpa using hall 2)

/-- **Every window has an angle.** -/
theorem exists_isAngle : ∃ θ, W.IsAngle θ := by
  set T : Set (ℝ × ℝ) := univ ×ˢ Icc (-1 : ℝ) 1 with hT
  set pt : ℝ × ℝ → M := fun p => W.chart (point 0 p.1 p.2) with hpt
  have hptc : Continuous pt := by
    refine W.isOpenEmbedding.continuous.comp ((𝓡∂ 3).continuous_symm.comp
      ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)))
    fin_cases j <;> simp <;> fun_prop
  have hTc : Convex ℝ T := convex_univ.prod (convex_Icc _ _)
  have hT0 : ((0, 0) : ℝ × ℝ) ∈ T := ⟨trivial, by norm_num⟩
  have hTpre : IsPreconnected T := hTc.isPreconnected
  -- one annulus
  set Ai : Fin γ.numAnnuli → Set M :=
    fun i => γ.collar i '' {p : Circle × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} with hAi
  have hcover : ∀ p ∈ T, ∃ i, pt p ∈ Ai i := fun p hp =>
    mem_iUnion.1 ((W.mem_annuli_iff (point 0 p.1 p.2)).2
      ⟨by simp, by simpa using abs_le.2 hp.2⟩)
  obtain ⟨i, hi0⟩ := hcover _ hT0
  have hclosed : ∀ j, IsClosed (Ai j) := fun j => by
    have : {p : Circle × ℝ | p.2 ∈ Icc (-1 : ℝ) 1} = univ ×ˢ Icc (-1 : ℝ) 1 := by ext; simp
    rw [hAi]
    simp only
    rw [this]
    exact ((isCompact_univ.prod isCompact_Icc).image (γ.collar j).contMDiff.continuous).isClosed
  have hi : ∀ p ∈ T, pt p ∈ Ai i := by
    intro p hp
    by_contra hne
    obtain ⟨y, -, hy1, hy2⟩ := isPreconnected_closed_iff.1 hTpre (pt ⁻¹' Ai i)
      (pt ⁻¹' ⋃ j ∈ ({i}ᶜ : Set (Fin γ.numAnnuli)), Ai j) ((hclosed i).preimage hptc)
      (((Set.toFinite _).isClosed_biUnion fun j _ => hclosed j).preimage hptc)
      (fun y hy => by
        obtain ⟨j, hj⟩ := hcover y hy
        by_cases hji : j = i
        · exact Or.inl (hji ▸ hj)
        · exact Or.inr (mem_iUnion₂.2 ⟨j, hji, hj⟩))
      ⟨_, hT0, hi0⟩
      ⟨p, hp, by
        obtain ⟨j, hj⟩ := hcover p hp
        exact mem_iUnion₂.2 ⟨j, fun hji => hne (hji ▸ hj), hj⟩⟩
    obtain ⟨j, hji, hj⟩ := mem_iUnion₂.1 hy2
    exact disjoint_left.1 (γ.collar_disjoint (i := i) (j := j) fun h => hji h.symm)
      (image_subset_range _ _ hy1) (image_subset_range _ _ hj)
  choose! zt hzt1 hzt2 using hi
  have hztc : ContinuousOn zt T :=
    (γ.collar_isEmbedding i).isInducing.continuousOn_iff.2
      (hptc.continuousOn.congr fun p hp => hzt2 p hp)
  -- the lift
  obtain ⟨Φ, hΦ, hΦa⟩ := exists_angle hTc ⟨_, hT0⟩
    (v := fun p => (((zt p).1 : ℂ).re, ((zt p).1 : ℂ).im))
    (((Complex.continuous_re.comp continuous_subtype_val).prodMk
      (Complex.continuous_im.comp continuous_subtype_val)).comp_continuousOn
        (continuous_fst.comp_continuousOn hztc))
    (fun p _ h => Circle.coe_ne_zero (zt p).1
      (Complex.ext (by simpa using congrArg Prod.fst h) (by simpa using congrArg Prod.snd h)))
  have hexp : ∀ p ∈ T, Circle.exp (Φ p) = (zt p).1 := by
    intro p hp
    obtain ⟨r, hr, h⟩ := hΦa p hp
    simp only [Prod.mk.injEq] at h
    have hn : ((zt p).1 : ℂ).re ^ 2 + ((zt p).1 : ℂ).im ^ 2 = 1 := by
      rw [← Complex.sq_norm_sub_sq_re, Circle.norm_coe]; ring
    rw [h.1, h.2] at hn
    have hr2 : r ^ 2 = 1 := by linear_combination hn - r ^ 2 * Real.sin_sq_add_cos_sq (Φ p)
    have hr1 : r = 1 := by nlinarith
    subst hr1
    refine Circle.ext (Complex.ext ?_ ?_)
    · simp [h.1, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    · simp [h.2, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  set C : ℝ × ℝ → ℝ × ℝ := fun p => (Φ p, (zt p).2) with hC
  have hCc : ContinuousOn C T := hΦ.prodMk (continuous_snd.comp_continuousOn hztc)
  have hΓC : ∀ p ∈ T, liftedCollar i (C p) = pt p := fun p hp => by
    simp [liftedCollar, hC, hexp p hp, hzt2 p hp]
  have hCD : MapsTo C T (W.collarDomain i) := fun p hp => ⟨_, (hΓC p hp).symm⟩
  have hPC : ∀ p ∈ T, W.collarPlane i (C p) = p := fun p hp => by
    simp [collarPlane, collarReading, hΓC p hp, hpt, W.coords_chart]
  -- the differential of the lift along the strip
  set K : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ := fun p => fderiv ℝ (W.collarPlane i) (C p) with hK
  have hKc : ContinuousOn K T :=
    ((W.contDiffOn_collarPlane i).continuousOn_fderiv_of_isOpen (W.isOpen_collarDomain i)
      (by simp)).comp hCc hCD
  set a : ℝ × ℝ → ℝ × ℝ := fun p => K p (1, 0) with ha
  set e : ℝ × ℝ → ℝ × ℝ := fun p => K p (0, 1) with he
  set Δ : ℝ × ℝ → ℝ := fun p => (a p).1 * (e p).2 - (e p).1 * (a p).2 with hΔ
  have hac : ContinuousOn a T := hKc.clm_apply continuousOn_const
  have hec : ContinuousOn e T := hKc.clm_apply continuousOn_const
  have hΔc : ContinuousOn Δ T := ((continuous_fst.comp_continuousOn hac).mul
    (continuous_snd.comp_continuousOn hec)).sub ((continuous_fst.comp_continuousOn hec).mul
      (continuous_snd.comp_continuousOn hac))
  have hKw : ∀ p (x y : ℝ), K p (x, y) = x • a p + y • e p := fun p x y => by
    rw [ha, he]
    simp only
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  have hKinj : ∀ p ∈ T, Injective (K p) := fun p hp => W.injective_fderiv_collarPlane (hCD hp)
  have hene : ∀ p ∈ T, e p ≠ 0 := fun p hp h => by
    simpa using (injective_iff_map_eq_zero _).1 (hKinj p hp) _ h
  have hΔne : ∀ p ∈ T, Δ p ≠ 0 := by
    intro p hp h
    have h1 := (injective_iff_map_eq_zero _).1 (hKinj p hp) (-(e p).1, (a p).1) (by
      rw [hKw]
      ext <;> simp <;> simp only [hΔ] at h <;> linarith)
    simp only [Prod.mk_eq_zero, neg_eq_zero] at h1
    have h2 := (injective_iff_map_eq_zero _).1 (hKinj p hp) ((e p).2, -(a p).2) (by
      rw [hKw]
      ext <;> simp [h1.1, h1.2]
      ring)
    simp only [Prod.mk_eq_zero, neg_eq_zero] at h2
    exact hene p hp (Prod.ext h1.1 h2.1)
  obtain ⟨ε, hε1, hε⟩ : ∃ ε : ℝ, ε * ε = 1 ∧ ∀ p ∈ T, 0 < ε * Δ p := by
    rcases lt_or_gt_of_ne (hΔne _ hT0) with h | h
    · refine ⟨-1, by norm_num, fun p hp => ?_⟩
      by_contra hp'
      obtain ⟨y, hy, hy0⟩ := hTpre.intermediate_value hT0 hp hΔc
        (show (0 : ℝ) ∈ Icc _ _ from ⟨h.le, by linarith⟩)
      exact hΔne y hy hy0
    · refine ⟨1, by norm_num, fun p hp => ?_⟩
      by_contra hp'
      obtain ⟨y, hy, hy0⟩ := hTpre.intermediate_value hp hT0 hΔc
        (show (0 : ℝ) ∈ Icc _ _ from ⟨by linarith, h.le⟩)
      exact hΔne y hy hy0
  set b : ℝ × ℝ → ℝ × ℝ := fun p => (-(e p).1 / Δ p, (a p).1 / Δ p) with hb
  have hKb : ∀ p ∈ T, K p (b p) = (0, 1) := fun p hp => by
    rw [hb]
    simp only
    rw [hKw]
    have := hΔne p hp
    ext <;> simp <;> field_simp <;> simp only [hΔ] <;> ring
  have hder : ∀ u, ∀ v ∈ Icc (-1 : ℝ) 1,
      HasDerivWithinAt (fun v => C (u, v)) (b (u, v)) (Icc (-1) 1) v := by
    intro u v hv
    have hp : (u, v) ∈ T := ⟨trivial, hv⟩
    have hPs := ((W.contDiffOn_collarPlane i).contDiffAt
      ((W.isOpen_collarDomain i).mem_nhds (hCD hp))).hasStrictFDerivAt (by simp)
    let f' : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := (LinearEquiv.ofInjectiveEndo
      (K (u, v) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) (hKinj _ hp)).toContinuousLinearEquiv
    have hf : HasStrictFDerivAt (W.collarPlane i) (f' : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (C (u, v)) := by
      have heq : (f' : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) = K (u, v) := ContinuousLinearMap.ext fun _ => rfl
      rw [heq]
      exact hPs
    have hline : HasDerivWithinAt (fun v => (u, v)) ((0 : ℝ), (1 : ℝ)) (Icc (-1) 1) v :=
      (hasDerivWithinAt_const v _ u).prodMk (hasDerivWithinAt_id v _)
    have hL := hf.to_localInverse.hasFDerivAt
    rw [hPC _ hp] at hL
    have hcomp := hL.comp_hasDerivWithinAt v hline
    have hb' : f'.symm ((0 : ℝ), (1 : ℝ)) = b (u, v) :=
      f'.symm_apply_eq.2 (hKb _ hp).symm
    simp only [ContinuousLinearEquiv.coe_coe, hb'] at hcomp
    refine hcomp.congr_of_eventuallyEq ?_ ?_
    · have hcont : ContinuousWithinAt (fun v => C (u, v)) (Icc (-1) 1) v :=
        (hCc (u, v) hp).comp (by fun_prop) fun w hw => ⟨trivial, hw⟩
      filter_upwards [hcont.eventually hf.eventually_left_inverse, self_mem_nhdsWithin] with w h hw
      rw [hPC (u, w) ⟨trivial, hw⟩] at h
      exact h.symm
    · have h := hf.eventually_left_inverse.self_of_nhds
      rw [hPC (u, v) hp] at h
      exact h.symm
  have hbc : ContinuousOn b T := ((continuous_fst.comp_continuousOn hec).neg.div hΔc hΔne).prodMk
    ((continuous_fst.comp_continuousOn hac).div hΔc hΔne)
  have hside : ∀ p ∈ T, (1 ≤ (C p).2 ↔ 1 ≤ p.2) ∧ ((C p).2 ≤ -1 ↔ p.2 ≤ -1) := fun p hp => by
    have h := W.collarReading_spec (hCD hp)
    have e2 : W.collarReading i (C p) 2 = p.2 := congrArg Prod.snd (hPC p hp)
    rw [e2] at h
    exact h.2
  have hedge : ∀ u v, v = -1 ∨ v = 1 → (e (u, v)).2 * (b (u, v)).2 = 1 := by
    intro u v hv
    have hp : (u, v) ∈ T := ⟨trivial, by rcases hv with rfl | rfl <;> norm_num⟩
    have hτ : (C (u, v)).2 = v := by
      have h := hzt1 (u, v) hp
      rcases hv with rfl | rfl
      · exact le_antisymm ((hside _ hp).2.2 le_rfl) h.1
      · exact le_antisymm h.2 ((hside _ hp).1.2 le_rfl)
    have hq : (a (u, v)).2 = 0 := by
      have hd : HasFDerivAt (W.collarPlane i) (K (u, v)) (C (u, v)) :=
        (((W.contDiffOn_collarPlane i).contDiffAt ((W.isOpen_collarDomain i).mem_nhds
          (hCD hp))).differentiableAt (by simp)).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ => (s, (C (u, v)).2)) ((1 : ℝ), (0 : ℝ)) (C (u, v)).1 :=
        HasDerivAt.prodMk (hasDerivAt_id' _) (hasDerivAt_const _ _)
      have h1 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt (C (u, v)).1
        (hd.comp_hasDerivAt (C (u, v)).1 hline)
      refine h1.unique ((hasDerivAt_const _ v).congr_of_eventuallyEq ?_)
      filter_upwards [hline.continuousAt.preimage_mem_nhds
        ((W.isOpen_collarDomain i).mem_nhds (hCD hp))] with s hs
      have h := W.collarReading_spec hs
      show W.collarReading i (s, (C (u, v)).2) 2 = v
      rcases hv with rfl | rfl
      · refine le_antisymm (h.2.2.1 hτ.le) ?_
        by_contra hlt
        rcases le_or_gt (W.collarReading i (s, (C (u, -1)).2) 2) (-1) with h' | h'
        · have hx := (W.mem_annuli_iff (W.coords (liftedCollar i (s, (C (u, -1)).2)))).1 (by
            rw [W.chart_coords hs]
            exact mem_iUnion.2 ⟨i, (Circle.exp s, (C (u, -1)).2), hzt1 _ hp, rfl⟩)
          exact hlt (abs_le.1 hx.2).1
        · linarith
      · refine le_antisymm ?_ (h.2.1.1 hτ.ge)
        have hx := (W.mem_annuli_iff (W.coords (liftedCollar i (s, (C (u, 1)).2)))).1 (by
          rw [W.chart_coords hs]
          exact mem_iUnion.2 ⟨i, (Circle.exp s, (C (u, 1)).2), hzt1 _ hp, rfl⟩)
        exact (abs_le.1 hx.2).2
    have h := congrArg Prod.snd (hKb _ hp)
    rw [← Prod.mk.eta (p := b (u, v)), hKw] at h
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, hq, mul_zero, zero_add] at h
    rw [mul_comm]
    exact h
  -- the angle of the velocity
  obtain ⟨A, hA, hAa⟩ := exists_angle hTc ⟨_, hT0⟩ hec hene
  have hcols : ∀ u, halfTurns (A (u, -1)) = halfTurns (A (u, 1)) ∧
      0 < Real.sin (A (u, -1)) ∧ 0 < Real.sin (A (u, 1)) := by
    intro u
    let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
      ((-ε) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
    have hline : MapsTo (fun v => (u, v)) (Icc (-1 : ℝ) 1) T := fun v hv => ⟨trivial, hv⟩
    have hlc : Continuous fun v : ℝ => (u, v) := by fun_prop
    refine halfTurns_eq_of_rising (c := fun v => L (C (u, v))) (c' := fun v => L (b (u, v)))
      (A := fun v => e (u, v))
      (fun v hv => L.hasFDerivAt.comp_hasDerivWithinAt v (hder u v hv))
      (L.continuous.comp_continuousOn (hbc.comp hlc.continuousOn hline))
      (fun v hv h => ?_) (fun v hv w hw h => ?_) (fun v hv => ?_) (fun v hv => ?_)
      (hA.comp hlc.continuousOn hline) (fun v hv => hAa _ (hline hv))
      (fun v hv l hl h => ?_) (fun v hv => by simpa [L] using hedge u v hv)
    · simp [L, Prod.ext_iff] at h
      have hε0 : ε ≠ 0 := fun h0 => by simp [h0] at hε1
      have hb0 : b (u, v) = 0 := Prod.ext (h.1.resolve_left hε0) h.2
      simpa [hb0] using congrArg Prod.snd (hKb _ (hline hv))
    · simp [L, Prod.ext_iff] at h
      have hε0 : ε ≠ 0 := fun h0 => by simp [h0] at hε1
      have hC' : C (u, v) = C (u, w) := Prod.ext (h.1.resolve_right hε0) h.2
      simpa [hPC _ (hline hv), hPC _ (hline hw)] using congrArg (W.collarPlane i) hC'
    · show (C (u, -1)).2 < (C (u, v)).2
      have h := hzt1 (u, v) ⟨trivial, hv.1.le, hv.2⟩
      have h1 := (hside (u, -1) (hline (by norm_num))).2.2 le_rfl
      refine lt_of_le_of_lt h1 (lt_of_le_of_ne h.1 fun he' => ?_)
      exact absurd ((hside _ (hline ⟨hv.1.le, hv.2⟩)).2.1 he'.ge) (not_le.2 hv.1)
    · show (C (u, v)).2 < (C (u, 1)).2
      have h := hzt1 (u, v) ⟨trivial, hv.1, hv.2.le⟩
      have h1 := (hside (u, 1) (hline (by norm_num))).1.2 le_rfl
      refine lt_of_lt_of_le (lt_of_le_of_ne h.2 fun he' => ?_) h1
      exact absurd ((hside _ (hline ⟨hv.1, hv.2.le⟩)).1.1 he'.ge) (not_le.2 hv.2)
    · have hK' := hKb _ (hline hv)
      rw [← Prod.mk.eta (p := b (u, v)), hKw] at hK'
      refine ne_neg_smul_of_preimage hε1 hl (hε _ (hline hv))
        (congrArg Prod.fst hK') (congrArg Prod.snd hK') ?_
      simpa [L] using h
  set n := halfTurns (A (0, 1)) with hn
  have hedgeT : ∀ (u : ℝ) {v : ℝ}, v ∈ Icc (-1 : ℝ) 1 → (u, v) ∈ T := fun u v hv => ⟨trivial, hv⟩
  have htop : ∀ u, halfTurns (A (u, 1)) = n := fun u =>
    halfTurns_eq_of_isPreconnected (F := fun u => A (u, 1)) isPreconnected_univ
      (hA.comp (by fun_prop) fun w _ => hedgeT w (by norm_num))
      (fun w _ => (hcols w).2.2.ne') trivial trivial
  have hev : Even n := even_halfTurns (hcols 0).2.2
  refine ⟨fun u v => Real.pi / 2 - A (u, max (-1) (min v 1)) + n * Real.pi,
    ⟨?_, fun u v hv => ?_, fun i' z t ht x hx => ?_⟩⟩
  · refine ((continuous_const.sub (hA.comp_continuous
      (f := fun p : ℝ × ℝ => (p.1, max (-1) (min p.2 1))) (by fun_prop) fun p => ?_)).add
      continuous_const)
    exact hedgeT _ ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  · have key : ∀ w, halfTurns (A (u, w)) = n → 0 < Real.sin (A (u, w)) →
        |Real.pi / 2 - A (u, w) + n * Real.pi| < Real.pi / 2 := by
      intro w hw hs
      obtain ⟨h1, h2⟩ := halfTurns_mem (A (u, w))
      rw [hw] at h1 h2
      have h1' : (n : ℝ) * Real.pi < A (u, w) :=
        h1.lt_of_ne fun h => by rw [← h, Real.sin_int_mul_pi] at hs; exact lt_irrefl _ hs
      rw [abs_lt]
      constructor <;> linarith
    rcases le_abs.1 hv with h | h
    · rw [min_eq_right h, max_eq_right (by norm_num)]
      exact key 1 (htop u) (hcols u).2.2
    · rw [max_eq_left ((min_le_left _ _).trans (by linarith))]
      exact key (-1) ((hcols u).1.trans (htop u)) (hcols u).2.1
  · obtain ⟨hx0, hxv⟩ := (W.mem_annuli_iff x).1
      (hx.symm ▸ mem_iUnion.2 ⟨i', (z, t), ht, rfl⟩)
    have hp : (x.1 1, x.1 2) ∈ T := hedgeT _ (abs_le.1 hxv)
    have hpx : pt (x.1 1, x.1 2) = W.chart x := by
      simp only [hpt]
      rw [← point_coords x, hx0]
      simp
    obtain rfl : i' = i := by
      by_contra hne
      exact disjoint_left.1 (γ.collar_disjoint hne) ⟨(z, t), hx.symm⟩
        ⟨zt (x.1 1, x.1 2), (hzt2 _ hp).trans hpx⟩
    have hzeq : zt (x.1 1, x.1 2) = (z, t) :=
      (γ.collar_isEmbedding i').injective ((hzt2 _ hp).trans (hpx.trans hx))
    have hz : z = Circle.exp (C (x.1 1, x.1 2)).1 := by rw [hC]; simp [hexp _ hp, hzeq]
    have ht' : t = (C (x.1 1, x.1 2)).2 := by simp [hC, hzeq]
    subst hz ht'
    obtain ⟨r, hr, hre⟩ := hAa _ hp
    refine ⟨r, hr, ?_⟩
    rw [hx]
    rw [W.read_velocity (hCD hp)]
    have h1 : max (-1) (min (x.1 2) 1) = x.1 2 := by
      rw [min_eq_left (abs_le.1 hxv).2, max_eq_right (abs_le.1 hxv).1]
    obtain ⟨k, hk⟩ := hev
    have hnk : (n : ℝ) * Real.pi = k * (2 * Real.pi) := by rw [hk]; push_cast; ring
    simp only [h1, hnk, modelField, modelDepth_of_abs_le hxv, Real.sin_add_int_mul_two_pi,
      Real.cos_add_int_mul_two_pi, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
    rw [show fderiv ℝ (W.collarPlane i') (C (x.1 1, x.1 2)) (0, 1) = e (x.1 1, x.1 2) from rfl, hre]
    ext j
    fin_cases j <;> simp

end Window

end Sutured.GoodSurface
