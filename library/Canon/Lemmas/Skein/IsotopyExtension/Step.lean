/-
One step of the isotopy extension for bands: a change of the times inside one flat chart.
-/
import Canon.Lemmas.Skein.IsotopyExtension.Flatten
import Canon.Lemmas.Skein.WideStrip
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# One chart step of the isotopy extension

Let `G u`, `u ∈ ℝ`, be a smooth family of maps of strips into a manifold `M` and `χ : ℝ³ → M` a
chart in which the band `G u₀` of the base time is the plane `z = 0`.  The bands
`x ↦ G (u₀ + v * T (G u₀ x)) x`, in which the time depends on the point through a function `T`
on `M`, are joined for two functions `T₁`, `T₂` which differ only inside the chart by an ambient
isotopy supported in the chart, for all small `v`.

## Main results

* `Skein.exists_contMDiff_extend`: a smooth map of `ℝ³` with compact support, read through an
  injective local diffeomorphism `χ : ℝ³ → M` and extended by zero, is smooth on `M`.
* `Skein.isotopyCarries_step`: the step.
-/

open scoped Manifold ContDiff Topology

open Set Metric

noncomputable section

namespace Skein

open BallStandard Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Extension by zero through a chart.**  Let `χ` be an injective local diffeomorphism of `ℝ³`
into the Hausdorff manifold `M` and `F` a smooth map of `ℝ³` into a normed space which vanishes
outside a compact set `K`.  There is a smooth map `f` on `M` with `f (χ y) = F y` for all `y`
which vanishes outside `χ '' K`. -/
theorem exists_contMDiff_extend [T2Space M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {χ : E3 → M} (hinj : Function.Injective χ) (hloc : IsLocalDiffeomorph 𝓘(ℝ, E3) I ∞ χ)
    {F : E3 → V} (hF : ContDiff ℝ ∞ F) {K : Set E3} (hK : IsCompact K)
    (hFK : ∀ y, y ∉ K → F y = 0) :
    ∃ f : M → V, ContMDiff I 𝓘(ℝ, V) ∞ f ∧ (∀ y, f (χ y) = F y) ∧ ∀ x, x ∉ χ '' K → f x = 0 := by
  classical
  have hg : ∀ q, Function.invFunOn χ univ (χ q) = q := fun q =>
    hinj.injOn.leftInvOn_invFunOn (mem_univ q)
  set f : M → V := fun x => if x ∈ range χ then F (Function.invFunOn χ univ x) else 0 with hf
  have hfχ : ∀ y, f (χ y) = F y := fun y => by
    simp only [hf, mem_range_self, if_true, hg]
  have hf0 : ∀ x, x ∉ χ '' K → f x = 0 := by
    intro x hx
    by_cases hxr : x ∈ range χ
    · obtain ⟨y, rfl⟩ := hxr
      rw [hfχ]
      exact hFK y fun hy => hx ⟨y, hy, rfl⟩
    · simp only [hf, hxr, if_false]
  refine ⟨f, fun x => ?_, hfχ, hf0⟩
  by_cases hxr : x ∈ range χ
  · obtain ⟨q, rfl⟩ := hxr
    have h1 : ContMDiffAt I 𝓘(ℝ, E3) ∞ (Function.invFunOn χ univ) (χ q) := by
      have hl := hloc q
      refine hl.localInverse_contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source] with y hy
      have h2 : χ (hl.localInverse y) = y := hl.localInverse_right_inv hy
      calc Function.invFunOn χ univ y = Function.invFunOn χ univ (χ (hl.localInverse y)) := by
            rw [h2]
        _ = hl.localInverse y := hg _
    have h2 : ContMDiffAt I 𝓘(ℝ, V) ∞ (F ∘ Function.invFunOn χ univ) (χ q) :=
      hF.contMDiff.contMDiffAt.comp _ h1
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hloc.isOpenMap.isOpen_range.mem_nhds (mem_range_self q)] with y hy
    simp only [hf, hy, if_true, Function.comp_apply]
  · have hcl : IsClosed (χ '' K) := (hK.image hloc.contMDiff.continuous).isClosed
    have hx : x ∉ χ '' K := fun ⟨y, _, hy⟩ => hxr ⟨y, hy⟩
    refine (contMDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    filter_upwards [hcl.isOpen_compl.mem_nhds hx] with y hy
    exact hf0 y hy

/-- A smooth bijection of `ℝ³` with invertible derivatives is a local diffeomorphism. -/
theorem isLocalDiffeomorph_of_hasFDerivAt_equiv {P : E3 → E3} (hP : ContDiff ℝ ∞ P)
    (hder : ∀ y, ∃ P' : E3 ≃L[ℝ] E3, HasFDerivAt P (P' : E3 →L[ℝ] E3) y) :
    IsLocalDiffeomorph 𝓘(ℝ, E3) 𝓘(ℝ, E3) ∞ P := by
  intro y
  obtain ⟨P', hP'⟩ := hder y
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun z => hP.contMDiff.contMDiffAt) ?_
  rw [mfderiv_eq_fderiv, hP'.fderiv]
  exact P'.bijective

/-- **One chart step.**  Let `G` be a smooth family of maps of strips into `M` in which every
strip parameter has a normal form valid for all times of `[0, 1]`, `u₀ ∈ [0, 1]` a base time and
`χ` an injective local diffeomorphism of `ℝ³` into `M` such that `χ (ι a) = G u₀ i₀ (κ a)` for
the points `a` of the plane, and such that every strip point which `G u₀` maps into the image of
`χ` is such a point, for all times of `[0, 1]`.  Let `T₁`, `T₂` be smooth functions on `M` with
values in `[0, 1]` which agree outside the image of the ball of radius `2`.  For all small `v`
with `u₀ + v ∈ [0, 1]`, the band `x ↦ G (u₀ + v * T₁ (G u₀ x)) x` is carried to the band
`x ↦ G (u₀ + v * T₂ (G u₀ x)) x` by an ambient isotopy. -/
theorem isotopyCarries_step [T2Space M] [IsManifold I ∞ M] {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M}
    (hG : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun p : ℝ × ℝ × ℝ => G p.1 i p.2)
    (hnf : ∀ (i : Fin n) (q : ℝ × ℝ), |q.2| ≤ 1 → ∃ q₁ : ℝ × ℝ,
      q₁.1 ∈ Ico 0 (2 * Real.pi) ∧ |q₁.2| ≤ 1 ∧ ∀ u ∈ Icc (0 : ℝ) 1, G u i q = G u i q₁)
    {u₀ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) {i₀ : Fin n} {χ : E3 → M} {κ : ℝ × ℝ → ℝ × ℝ}
    (hχinj : Function.Injective χ) (hχloc : IsLocalDiffeomorph 𝓘(ℝ, E3) I ∞ χ)
    (hκ : ContDiff ℝ ∞ κ) (hflat : ∀ a : ℝ × ℝ, χ (planeIncl a) = G u₀ i₀ (κ a))
    (hsep : ∀ (i : Fin n) (q : ℝ × ℝ), |q.2| ≤ 1 → G u₀ i q ∈ range χ →
      ∃ a : ℝ × ℝ, G u₀ i q = χ (planeIncl a) ∧ ∀ u ∈ Icc (0 : ℝ) 1, G u i q = G u i₀ (κ a))
    {T₁ T₂ : M → ℝ} (hT₁ : ContMDiff I 𝓘(ℝ, ℝ) ∞ T₁) (hT₂ : ContMDiff I 𝓘(ℝ, ℝ) ∞ T₂)
    (hT₁01 : ∀ x, T₁ x ∈ Icc (0 : ℝ) 1) (hT₂01 : ∀ x, T₂ x ∈ Icc (0 : ℝ) 1)
    (hT : ∀ x, x ∉ χ '' closedBall 0 2 → T₂ x = T₁ x) :
    ∀ᶠ v in 𝓝 (0 : ℝ), u₀ + v ∈ Icc (0 : ℝ) 1 →
      IsotopyCarries I {x : Fin n × ℝ × ℝ | |x.2.2| ≤ 1}
        (fun x => G (u₀ + v * T₁ (G u₀ x.1 x.2)) x.1 x.2)
        (fun x => G (u₀ + v * T₂ (G u₀ x.1 x.2)) x.1 x.2) := by
  -- a smooth left inverse of the chart on the ball of radius `5`
  let ζ : ContDiffBump (0 : E3) := ⟨5, 6, by norm_num, by norm_num⟩
  obtain ⟨κ', hκ's, hκ'χ, -⟩ := exists_contMDiff_extend (I := I) hχinj hχloc
    (F := fun y => ζ y • y) (ζ.contDiff.smul contDiff_id) (isCompact_closedBall 0 6)
    (fun y hy => by
      have h6 : ζ y = 0 := ζ.zero_of_le_dist (by
        rw [mem_closedBall, not_le] at hy
        exact hy.le)
      rw [h6, zero_smul])
  have hκ'5 : ∀ y : E3, ‖y‖ ≤ 5 → κ' (χ y) = y := fun y hy => by
    rw [hκ'χ, ζ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy), one_smul]
  -- the band read in the chart
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ × ℝ × ℝ → E3, g = fun z => κ' (G (u₀ + z.1) i₀ (κ z.2)) :=
    ⟨_, rfl⟩
  have hgapp : ∀ w a, g (w, a) = κ' (G (u₀ + w) i₀ (κ a)) := fun w a => by rw [hgdef]
  have hg : ContDiff ℝ ∞ g := by
    have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => (u₀ + z.1, κ z.2) :=
      (contDiff_const.add contDiff_fst).prodMk (hκ.comp contDiff_snd)
    have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun z : ℝ × ℝ × ℝ => G (u₀ + z.1) i₀ (κ z.2) :=
      (hG i₀).comp h1.contMDiff
    rw [hgdef]
    exact contMDiff_iff_contDiff.1 (hκ's.comp h2)
  have hg0 : ∀ a : ℝ × ℝ, ‖planeIncl a‖ ≤ 5 → g (0, a) = planeIncl a := by
    intro a ha
    rw [hgapp, add_zero, ← hflat a, hκ'5 _ ha]
  -- the time functions read in the chart
  obtain ⟨τ₁, hτ₁def⟩ : ∃ τ₁ : ℝ × ℝ → ℝ, τ₁ = fun a => T₁ (χ (planeIncl a)) := ⟨_, rfl⟩
  obtain ⟨τ₂, hτ₂def⟩ : ∃ τ₂ : ℝ × ℝ → ℝ, τ₂ = fun a => T₂ (χ (planeIncl a)) := ⟨_, rfl⟩
  have hχι : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun a : ℝ × ℝ => χ (planeIncl a) :=
    hχloc.contMDiff.comp planeIncl.contDiff.contMDiff
  have hτ₁ : ContDiff ℝ ∞ τ₁ := by
    rw [hτ₁def]
    exact contMDiff_iff_contDiff.1 (hT₁.comp hχι)
  have hτ₂ : ContDiff ℝ ∞ τ₂ := by
    rw [hτ₂def]
    exact contMDiff_iff_contDiff.1 (hT₂.comp hχι)
  have hτ₁app : ∀ a, τ₁ a = T₁ (χ (planeIncl a)) := fun a => by rw [hτ₁def]
  have hτ₂app : ∀ a, τ₂ a = T₂ (χ (planeIncl a)) := fun a => by rw [hτ₂def]
  have hτ : ∀ a : ℝ × ℝ, 2 < ‖planeIncl a‖ → τ₂ a = τ₁ a := by
    intro a ha
    rw [hτ₁app, hτ₂app]
    refine hT _ ?_
    rintro ⟨y, hy, hyx⟩
    rw [hχinj hyx] at hy
    exact absurd (mem_closedBall_zero_iff.1 hy) (not_le.2 ha)
  have hpush := exists_flatten_push hg hg0 hτ₁ hτ₂ hτ
  -- continuity of the family in all variables
  have hGc : Continuous fun z : ℝ × Fin n × ℝ × ℝ => G z.1 z.2.1 z.2.2 := by
    have h1 : Continuous fun z : Fin n × ℝ × ℝ × ℝ => G z.2.1 z.1 z.2.2 :=
      continuous_prod_of_discrete_left.2 fun i => (hG i).continuous
    exact h1.comp (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd))
  -- the points of the window stay in the chart
  have hK4 : IsCompact {a : ℝ × ℝ | ‖planeIncl a‖ ≤ 4} := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le planeIncl.continuous.norm continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℝ)) (r := 4)).subset fun a ha => ?_
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    have h0 : ‖planeIncl a 0‖ ≤ ‖planeIncl a‖ := PiLp.norm_apply_le (planeIncl a) 0
    have h1 : ‖planeIncl a 1‖ ≤ ‖planeIncl a‖ := PiLp.norm_apply_le (planeIncl a) 1
    rw [planeIncl_apply_zero] at h0
    rw [planeIncl_apply_one] at h1
    exact ⟨h0.trans ha, h1.trans ha⟩
  have hopen5 : IsOpen (χ '' ball 0 5) := hχloc.isOpenMap _ isOpen_ball
  have hc1 : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ p ∈ {a : ℝ × ℝ | ‖planeIncl a‖ ≤ 4} ×ˢ Icc (0 : ℝ) 1,
      G (u₀ + v * p.2) i₀ (κ p.1) ∈ χ '' ball 0 5 := by
    refine IsCompact.eventually_forall_of_forall_eventually (hK4.prod isCompact_Icc) ?_
    rintro ⟨a, l⟩ ⟨ha, -⟩
    have hcont : Continuous fun z : ℝ × (ℝ × ℝ) × ℝ => G (u₀ + z.1 * z.2.2) i₀ (κ z.2.1) :=
      (hG i₀).continuous.comp ((continuous_const.add (continuous_fst.mul continuous_snd.snd)).prodMk
        (hκ.continuous.comp continuous_snd.fst))
    have hmem : G (u₀ + 0 * l) i₀ (κ a) ∈ χ '' ball 0 5 := by
      rw [zero_mul, add_zero, ← hflat]
      exact ⟨_, mem_ball_zero_iff.2 (lt_of_le_of_lt ha (by norm_num)), rfl⟩
    exact hcont.continuousAt.eventually (hopen5.mem_nhds hmem)
  -- the points outside the window stay outside the support
  obtain ⟨Cfar, hCfardef⟩ : ∃ Cfar : Set (Fin n × ℝ × ℝ), Cfar = {x | x.2.1 ∈ Icc 0 (2 * Real.pi) ∧
      x.2.2 ∈ Icc (-1 : ℝ) 1 ∧ G u₀ x.1 x.2 ∉ χ '' ball 0 4} := ⟨_, rfl⟩
  have hopen4 : IsOpen (χ '' ball 0 4) := hχloc.isOpenMap _ isOpen_ball
  have hG0c : Continuous fun x : Fin n × ℝ × ℝ => G u₀ x.1 x.2 :=
    hGc.comp (continuous_const.prodMk continuous_id)
  have hCfar : IsCompact Cfar := by
    have hC : IsCompact ((univ : Set (Fin n)) ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (-1 : ℝ) 1)) :=
      isCompact_univ.prod (isCompact_Icc.prod isCompact_Icc)
    have hcl : IsClosed {x : Fin n × ℝ × ℝ | G u₀ x.1 x.2 ∉ χ '' ball 0 4} :=
      hopen4.isClosed_compl.preimage hG0c
    have heq : Cfar = ((univ : Set (Fin n)) ×ˢ (Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (-1 : ℝ) 1)) ∩
        {x : Fin n × ℝ × ℝ | G u₀ x.1 x.2 ∉ χ '' ball 0 4} := by
      rw [hCfardef]
      ext x
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨mem_univ _, h1, h2⟩, h3⟩, fun ⟨⟨_, h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
    rw [heq]
    exact hC.inter_right hcl
  have hclosed72 : IsClosed (χ '' closedBall 0 (7 / 2)) :=
    ((isCompact_closedBall 0 (7 / 2)).image hχloc.contMDiff.continuous).isClosed
  have hc2 : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ p ∈ Cfar ×ˢ Icc (0 : ℝ) 1,
      G (u₀ + v * p.2) p.1.1 p.1.2 ∉ χ '' closedBall 0 (7 / 2) := by
    refine IsCompact.eventually_forall_of_forall_eventually (hCfar.prod isCompact_Icc) ?_
    rintro ⟨x, l⟩ ⟨hx, -⟩
    have hcont : Continuous fun z : ℝ × (Fin n × ℝ × ℝ) × ℝ =>
        G (u₀ + z.1 * z.2.2) z.2.1.1 z.2.1.2 :=
      hGc.comp ((continuous_const.add (continuous_fst.mul continuous_snd.snd)).prodMk
        continuous_snd.fst)
    have hmem : G (u₀ + 0 * l) x.1 x.2 ∈ (χ '' closedBall 0 (7 / 2))ᶜ := by
      rw [zero_mul, add_zero]
      rw [hCfardef] at hx
      rintro ⟨y, hy, hyx⟩
      exact hx.2.2 ⟨y, mem_ball_zero_iff.2
        (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hy) (by norm_num)), hyx⟩
    exact hcont.continuousAt.eventually (hclosed72.isOpen_compl.mem_nhds hmem)
  filter_upwards [hpush, hc1, hc2] with v hv h1 h2 huv
  obtain ⟨P, D, hPs, hPbij, hPder, hD, hPbd, hPflat, hPpush⟩ := hv
  have hχP_inj : Function.Injective (χ ∘ P) := hχinj.comp hPbij.1
  have hχP_loc : IsLocalDiffeomorph 𝓘(ℝ, E3) I ∞ (χ ∘ P) := fun y =>
    IsLocalDiffeomorphAt.comp I M (isLocalDiffeomorph_of_hasFDerivAt_equiv hPs hPder y)
      (hχloc (P y))
  -- convexity of the interval of times
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, u₀ + v * t ∈ Icc (0 : ℝ) 1 := by
    intro t ht
    have e : u₀ + v * t = (1 - t) * u₀ + t * (u₀ + v) := by ring
    rw [e]
    constructor
    · have h3 : 0 ≤ (1 - t) * u₀ := mul_nonneg (by linarith [ht.2]) hu₀.1
      have h4 : 0 ≤ t * (u₀ + v) := mul_nonneg ht.1 huv.1
      linarith
    · have h3 : (1 - t) * u₀ ≤ (1 - t) * 1 := mul_le_mul_of_nonneg_left hu₀.2 (by linarith [ht.2])
      have h4 : t * (u₀ + v) ≤ t * 1 := mul_le_mul_of_nonneg_left huv.2 ht.1
      linarith
  refine isotopyCarries_of_isCompactIsotopy hχP_inj hχP_loc hD ?_
  rintro ⟨i, q⟩ hq
  have hq' : |q.2| ≤ 1 := hq
  obtain ⟨q₁, hq₁, hq₁', hnfq⟩ := hnf i q hq'
  by_cases hx : G u₀ i q ∈ χ '' ball 0 4
  · obtain ⟨y, hy, hyx⟩ := hx
    obtain ⟨a, ha, hau⟩ := hsep i q hq' ⟨y, hyx⟩
    have hya : y = planeIncl a := hχinj (hyx.trans ha)
    have ha4 : ‖planeIncl a‖ ≤ 4 := by
      rw [← hya]
      exact (mem_ball_zero_iff.1 hy).le
    -- a point of the band inside the chart is the chart of its reading
    have key : ∀ t ∈ Icc (0 : ℝ) 1, G (u₀ + v * t) i q = χ (g (v * t, a)) := by
      intro t ht
      obtain ⟨y', hy', hy'x⟩ := h1 (a, t) ⟨ha4, ht⟩
      have hy'x' : χ y' = G (u₀ + v * t) i₀ (κ a) := hy'x
      rw [hau _ (hmem t ht), hgapp, ← hy'x', hκ'5 _ (mem_ball_zero_iff.1 hy').le]
    refine Or.inl ⟨planeIncl a, ?_, ?_⟩
    · have ht : T₁ (G u₀ i q) = τ₁ a := by rw [hτ₁app, ha]
      change G (u₀ + v * T₁ (G u₀ i q)) i q = χ (P (planeIncl a))
      rw [hPflat a ha4, ← ht]
      exact key _ (hT₁01 _)
    · have ht : T₂ (G u₀ i q) = τ₂ a := by rw [hτ₂app, ha]
      change G (u₀ + v * T₂ (G u₀ i q)) i q = χ (P (D 1 (planeIncl a)))
      rw [hPpush a ha4, ← ht]
      exact key _ (hT₂01 _)
  · have hT' : T₂ (G u₀ i q) = T₁ (G u₀ i q) := by
      refine hT _ ?_
      rintro ⟨y, hy, hyx⟩
      exact hx ⟨y, mem_ball_zero_iff.2
        (lt_of_le_of_lt (mem_closedBall_zero_iff.1 hy) (by norm_num)), hyx⟩
    refine Or.inr ⟨?_, ?_⟩
    · rintro ⟨y, hy, hyx⟩
      have hyx' : χ (P y) = G (u₀ + v * T₁ (G u₀ i q)) i q := hyx
      have hfar : ((i, q₁) : Fin n × ℝ × ℝ) ∈ Cfar := by
        rw [hCfardef]
        refine ⟨⟨hq₁.1, hq₁.2.le⟩, abs_le.1 hq₁', ?_⟩
        rw [← hnfq u₀ hu₀]
        exact hx
      refine h2 ((i, q₁), T₁ (G u₀ i q)) ⟨hfar, hT₁01 _⟩ ?_
      change G (u₀ + v * T₁ (G u₀ i q)) i q₁ ∈ χ '' closedBall 0 (7 / 2)
      rw [← hnfq _ (hmem _ (hT₁01 _)), ← hyx']
      exact ⟨P y, mem_closedBall_zero_iff.2 (hPbd y (mem_closedBall_zero_iff.1 hy)), rfl⟩
    · change G (u₀ + v * T₂ (G u₀ i q)) i q = G (u₀ + v * T₁ (G u₀ i q)) i q
      rw [hT']

end Skein
