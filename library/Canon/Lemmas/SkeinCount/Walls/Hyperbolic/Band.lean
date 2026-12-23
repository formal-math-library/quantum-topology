/-
Thin bands along a system with one double point, exact near it.
-/
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.Glue
import Canon.Lemmas.SkeinStructure.CrossingWindow.Chart
import Canon.Lemmas.Skein.BandPerturbation
import Canon.Lemmas.Skein.CoverFrame
import Canon.Lemmas.Skein.CoreTube
import Canon.Lemmas.Skein.StripSurgery

/-!
# Thin bands along a system with one double point

The centre lines of a periodic family of maps of the plane into a threefold are immersed and
injective but for one double point, at which, in a chart `C`, two of them are the lines
`x = ± θ` of the plane `h = 0` and the family leaves them vertically.  Thin bands on the same
centre lines are constructed which are near the double point the horizontal strips
`(± θ + e W s, θ, 0)` of the chart, and whose fields are homotopic to that of the family through
fields transverse to the centre lines.

## Main definitions

* `SkeinsOnBranes.Hyperbolic.IsNodalCore`: the families considered.

## Main results

* `SkeinsOnBranes.Hyperbolic.IsNodalCore.exists_exact`: the thin bands.
-/

open Set Filter Topology Skein SkeinStructure.CrossingWindow
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.Hyperbolic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

variable (I) in
/-- The centre lines `u ↦ b i (u, 0)` are immersed and injective but for one double point, where
they are, in the windows and in the chart `C`, the two lines `x = ± θ` at height `0`, left
vertically by the family. -/
structure IsNodalCore (C : EuclideanSpace ℝ (Fin 3) → M) (Wn : Windows n)
    (b : Fin n → ℝ × ℝ → M) : Prop where
  contMDiff : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b i)
  periodic : ∀ i s t, b i (s + 1, t) = b i (s, t)
  immersed : ∀ i u, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (u, 0))
  centre : ∀ w θ, |θ| ≤ Wn.half →
    b (Wn.idx w) (Wn.pos w + Wn.speed w * θ, 0) = C (point (strandSign w * θ) θ 0)
  normal : ∀ w θ, |θ| ≤ Wn.half → ∃ c : ℝ, c ≠ 0 ∧
    HasDerivAt (fun t => Function.invFunOn C univ (b (Wn.idx w) (Wn.pos w + Wn.speed w * θ, t)))
      (point 0 0 c) 0
  eq_centre : ∀ i u, b i (u, 0) = C 0 → ∃ w, Wn.idx w = i ∧ Wn.coord w u = 0
  injective : ∀ i j u u', b i (u, 0) = b j (u', 0) → b i (u, 0) ≠ C 0 →
    i = j ∧ ∃ k : ℤ, u' = u + k

/-- The origin in coordinates. -/
theorem point_zero : point 0 0 0 = 0 := by
  ext k
  fin_cases k <;> simp [point]

/-- The sum of two points in coordinates. -/
theorem point_add (x θ h x' θ' h' : ℝ) :
    point x θ h + point x' θ' h' = point (x + x') (θ + θ') (h + h') := by
  ext k
  fin_cases k <;> simp [point]

/-- A multiple of a point in coordinates. -/
theorem smul_point (a x θ h : ℝ) : a • point x θ h = point (a * x) (a * θ) (a * h) := by
  ext k
  fin_cases k <;> simp [point]

/-- The map to a point in coordinates is smooth. -/
theorem contDiff_point : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => point q.1 q.2.1 q.2.2 := by
  rw [contDiff_euclidean]
  intro k
  fin_cases k <;> simp [point] <;> fun_prop

/-- A cut-off which is `1` on `|θ| ≤ a` and `0` for `2 a ≤ |θ|`. -/
def plateau (a θ : ℝ) : ℝ :=
  Real.smoothTransition ((4 * a * a - θ * θ) / (3 * a * a))

/-- The cut-off is smooth. -/
theorem contDiff_plateau (a : ℝ) : ContDiff ℝ ∞ (plateau a) :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.mul contDiff_id)).div_const _)

/-- The cut-off is `1` in the middle. -/
theorem plateau_eq_one {a θ : ℝ} (ha : 0 < a) (h : |θ| ≤ a) : plateau a θ = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [le_div_iff₀ (by positivity)]
  nlinarith [abs_mul_abs_self θ, abs_nonneg θ]

/-- The cut-off vanishes outside. -/
theorem plateau_eq_zero {a θ : ℝ} (ha : 0 < a) (h : 2 * a ≤ |θ|) : plateau a θ = 0 := by
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ (by positivity))
  nlinarith [abs_mul_abs_self θ, abs_nonneg θ]

/-- The velocity along the centre line is the derivative in the first direction. -/
theorem mfderiv_apply_fst {f : ℝ × ℝ → M} {u : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I f (u, 0)) :
    (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) I f (u, 0) (1, 0)) =
      (show E from mfderiv 𝓘(ℝ, ℝ) I (fun x => f (x, 0)) u (1 : ℝ)) := by
  have hd : HasFDerivAt (fun x : ℝ => ((x, 0) : ℝ × ℝ))
      ((ContinuousLinearMap.id ℝ ℝ).prod 0) u := (hasFDerivAt_id u).prodMk (hasFDerivAt_const 0 u)
  have h : mfderiv 𝓘(ℝ, ℝ) I (fun x => f (x, 0)) u =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (u, 0)).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun x : ℝ => ((x, 0) : ℝ × ℝ)) u) :=
    mfderiv_comp u hf hd.differentiableAt.mdifferentiableAt
  rw [h, mfderiv_eq_fderiv, hd.fderiv]
  rfl

/-- The differential of a map of the plane scaled across. -/
theorem mfderiv_comp_scale {f : ℝ × ℝ → M} {u W s : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I f (u, W * s)) (v : ℝ × ℝ) :
    (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p => f (p.1, W * p.2)) (u, s) v) =
      (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) I f (u, W * s) (v.1, W * v.2)) := by
  have hd : HasFDerivAt (fun p : ℝ × ℝ => ((p.1, W * p.2) : ℝ × ℝ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (W • ContinuousLinearMap.snd ℝ ℝ ℝ)) (u, s) :=
    hasFDerivAt_fst.prodMk (hasFDerivAt_snd.const_mul W)
  have h : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p => f (p.1, W * p.2)) (u, s) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (u, W * s)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun p : ℝ × ℝ => ((p.1, W * p.2) : ℝ × ℝ)) (u, s)) :=
    mfderiv_comp (g := f) (u, s) hf hd.differentiableAt.mdifferentiableAt
  rw [h, mfderiv_eq_fderiv, hd.fderiv]
  rfl

variable [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [FiniteDimensional ℝ E]
  {o : Manifold.Orientation I M} {C : EuclideanSpace ℝ (Fin 3) → M} {Wn : Windows n}
  {b : Fin n → ℝ × ℝ → M}

omit [BoundarylessManifold I M] [T2Space M] [FiniteDimensional ℝ E] in
/-- **A family of maps exact near the double point**, with the centre lines of the given one and
fields homotopic to its field through transverse fields. -/
theorem IsNodalCore.exists_exact_family (h : IsNodalCore I C Wn b) (hC : IsOrientedBall o C)
    (hinj : Function.Injective C) (e : ℝ) (he : e ≠ 0) :
    ∃ (a : ℝ) (G : Fin n → ℝ × ℝ → M), 0 < a ∧ a < Wn.half ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (G i)) ∧ (∀ i s t, G i (s + 1, t) = G i (s, t)) ∧
      (∀ i u, G i (u, 0) = b i (u, 0)) ∧
      (∀ w (m : ℤ) θ t, |θ| ≤ a →
        G (Wn.idx w) (Wn.pos w + Wn.speed w * θ + m, t) =
          C (point (strandSign w * θ + e * t) θ 0)) ∧
      ∀ i u, ∀ l ∈ Icc (0 : ℝ) 1, Function.Injective fun v : ℝ × ℝ =>
        (1 - l) • (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (u, 0) v) +
          l • (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) I (G i) (u, 0) v) := by
  have hopen : IsOpen (range C) := CoreTube.isOpen_range_of_preserves hC.1 hC.2.1
  have hκ := CoreTube.contMDiffOn_invFunOn_of_preserves hC.1 hinj hC.2.1
  set κ : M → EuclideanSpace ℝ (Fin 3) := Function.invFunOn C univ with hκdef
  have hκC : ∀ q, κ (C q) = q := fun q => hinj.injOn.leftInvOn_invFunOn (mem_univ q)
  have hCκ : ∀ x ∈ range C, C (κ x) = x := by rintro _ ⟨q, rfl⟩; rw [hκC]
  let bw : Fin 2 → ℝ × ℝ → M := fun w p => b (Wn.idx w) (Wn.pos w + Wn.speed w * p.1, p.2)
  have hbw : ∀ w, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (bw w) := fun w => (h.contMDiff _).comp
    ((contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd).contMDiff
  -- a width within which the windows stay in the chart
  obtain ⟨δ, hδ, hδC⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ w θ t, |θ| ≤ Wn.half → |t| < δ →
      bw w (θ, t) ∈ range C := by
    have hev : ∀ w, ∀ θ ∈ Icc (-Wn.half) Wn.half,
        ∀ᶠ p : ℝ × ℝ in 𝓝 (0, θ), bw w (p.2, p.1) ∈ range C := fun w θ hθ =>
      (((hbw w).continuous.comp (continuous_snd.prodMk continuous_fst)).continuousAt
        (x := ((0 : ℝ), θ))).preimage_mem_nhds
          (hopen.mem_nhds ⟨_, (h.centre w θ (abs_le.2 hθ)).symm⟩)
    have hev' : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ w, ∀ θ ∈ Icc (-Wn.half) Wn.half, bw w (θ, t) ∈ range C :=
      eventually_all.2 fun w => isCompact_Icc.eventually_forall_of_forall_eventually (hev w)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev'
    exact ⟨δ, hδ, fun w θ t hθ ht => hball (by simpa using ht) w θ (abs_le.1 hθ)⟩
  obtain ⟨τ, hτ, hτb, hτid⟩ := exists_contDiff_retract_ball (P := ℝ) hδ
  simp only [Real.norm_eq_abs] at hτb hτid
  have hτ0 : τ 0 = 0 := hτid 0 (by rw [abs_zero]; positivity)
  set a := Wn.half / 4 with hadef
  have ha : 0 < a := by linarith [Wn.half_pos]
  have ha2 : 2 * a < Wn.half := by linarith [Wn.half_pos]
  let q : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun w p => κ (bw w (p.1, τ p.2))
  let g : Fin 2 → ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun w p => (1 - plateau a p.1) • q w p +
    plateau a p.1 • point (strandSign w * p.1 + e * p.2) p.1 0
  let b' : Fin n → ℝ × ℝ → M := fun i p => b i (p.1, τ p.2)
  let G := Wn.glue b' fun w p => C (g w p)
  have hb's : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (b' i) := fun i =>
    (h.contMDiff i).comp (contDiff_fst.prodMk (hτ.comp contDiff_snd)).contMDiff
  have hq : ∀ w p, |p.1| ≤ Wn.half → ContDiffAt ℝ ∞ (q w) p := fun w p hp => by
    refine contMDiffAt_iff_contDiffAt.1 ?_
    exact (hκ.contMDiffAt (hopen.mem_nhds (hδC w _ _ hp (hτb p.2)))).comp p
      (((hbw w).comp (contDiff_fst.prodMk (hτ.comp contDiff_snd)).contMDiff) p)
  have hpl : ContDiff ℝ ∞ fun p : ℝ × ℝ => plateau a p.1 :=
    (contDiff_plateau a).comp contDiff_fst
  have hlin : ∀ w, ContDiff ℝ ∞ fun p : ℝ × ℝ => point (strandSign w * p.1 + e * p.2) p.1 0 :=
    fun w => contDiff_point.comp (((contDiff_const.mul contDiff_fst).add
      (contDiff_const.mul contDiff_snd)).prodMk (contDiff_fst.prodMk contDiff_const))
  have hg : ∀ w p, |p.1| ≤ Wn.half → ContDiffAt ℝ ∞ (g w) p := fun w p hp =>
    ((contDiffAt_const.sub hpl.contDiffAt).smul (hq w p hp)).add
      (hpl.contDiffAt.smul (hlin w).contDiffAt)
  have hGend : ∀ w θ s, 2 * a ≤ |θ| → |θ| ≤ Wn.half →
      C (g w (θ, s)) = b' (Wn.idx w) (Wn.pos w + Wn.speed w * θ, s) := fun w θ s h1 h2 => by
    simp only [g, q, plateau_eq_zero ha h1, sub_zero, one_smul, zero_smul, add_zero]
    exact hCκ _ (hδC w θ _ h2 (hτb s))
  have hb'per : ∀ i s t, b' i (s + 1, t) = b' i (s, t) := fun i s t => h.periodic i s (τ t)
  have hGs : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (G i) := fun i =>
    Wn.contMDiff_glue ha2 hGend hb'per hb's
      (fun w p hp => (hC.1 _).comp p (hg w p hp.le).contMDiffAt) i
  have hqc : ∀ w θ, |θ| ≤ Wn.half → q w (θ, 0) = point (strandSign w * θ) θ 0 := fun w θ hθ => by
    simp only [q, bw, hτ0, h.centre w θ hθ, hκC]
  have hgc : ∀ w θ, |θ| ≤ Wn.half → g w (θ, 0) = point (strandSign w * θ) θ 0 := fun w θ hθ => by
    simp only [g, hqc w θ hθ, mul_zero, add_zero]
    rw [← add_smul, sub_add_cancel, one_smul]
  have hcentre : ∀ i u, G i (u, 0) = b i (u, 0) := fun i u => by
    by_cases hm : ∃ w, Wn.Mem Wn.half w i u
    · obtain ⟨w, hw⟩ := hm
      obtain ⟨m, hm⟩ := Wn.exists_eq_coord w u
      simp only [G]
      rw [Wn.glue_of_mem hw, hgc w _ hw.2.le, ← h.centre w _ hw.2.le, hw.1]
      conv_rhs => rw [hm]
      exact (apply_add_int_of_periodic (h.periodic i) m _ _).symm
    · push Not at hm
      simp only [G]
      rw [Wn.glue_of_notMem hm]
      simp only [b', hτ0]
  refine ⟨a, G, ha, by linarith, hGs, fun i s t => Wn.glue_add_one hb'per i s t, hcentre,
    fun w m θ t hθ => ?_, fun i u l hl => ?_⟩
  · simp only [G]
    rw [Wn.glue_apply w m (by linarith)]
    simp [g, plateau_eq_one ha hθ]
  rcases Wn.glue_eventually (G := fun w p => C (g w p)) ha2 hGend hb'per i u with
    ⟨w, hw, hev⟩ | hev
  · -- in a window, both families are read in the chart
    obtain ⟨m, hm⟩ := Wn.coord_eventually_eq hw.2.le
    set θ := Wn.coord w u with hθdef
    have hθ : |θ| < Wn.half := hw.2
    obtain ⟨c, hc, hder⟩ := h.normal w θ hθ.le
    have hv : Wn.speed w ≠ 0 := (Wn.speed_pos w).ne'
    set A : ℝ × ℝ → ℝ × ℝ := fun p => ((p.1 - Wn.pos w - (m : ℝ)) / Wn.speed w, p.2) with hA
    have hAu : A (u, 0) = (θ, 0) := by rw [hA, hθdef, hm.self_of_nhds]
    set DA : ℝ × ℝ →L[ℝ] ℝ × ℝ := ((Wn.speed w)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ) with hDA
    have hAd : HasFDerivAt A DA (u, 0) := by
      refine HasFDerivAt.prodMk ?_ hasFDerivAt_snd
      have h1 := (((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (u, (0 : ℝ)))).sub_const
        (Wn.pos w)).sub_const (m : ℝ)).const_mul (Wn.speed w)⁻¹
      simpa [div_eq_inv_mul] using h1
    have htend : Tendsto (fun p : ℝ × ℝ => p.1) (𝓝 (u, 0)) (𝓝 u) := continuous_fst.tendsto _
    -- the derivatives in coordinates
    have hcd : ∀ f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), ContDiffAt ℝ ∞ f (θ, 0) →
        (∀ᶠ x in 𝓝 θ, f (x, 0) = point (strandSign w * x) x 0) →
        ∀ x y : ℝ, fderiv ℝ f (θ, 0) (x, y) =
          x • point (strandSign w) 1 0 + y • fderiv ℝ f (θ, 0) (0, 1) := by
      intro f hf hfc x y
      have h1 : HasDerivAt (fun x => f (x, 0)) (fderiv ℝ f (θ, 0) (1, 0)) θ :=
        (hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt θ
          ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ (0 : ℝ)))
      have h2 : HasDerivAt (fun x : ℝ => point (strandSign w * x) x 0)
          (point (strandSign w) 1 0) θ := by
        have : (fun x : ℝ => point (strandSign w * x) x 0) =
            fun x => x • point (strandSign w) 1 0 := by
          funext x
          rw [smul_point, mul_comm, mul_one, mul_zero]
        rw [this]
        simpa using (hasDerivAt_id θ).smul_const (point (strandSign w) 1 0)
      rw [← h1.unique (h2.congr_of_eventuallyEq hfc), ← map_smul, ← map_smul, ← map_add]
      congr 1
      simp
    have hq01 : fderiv ℝ (q w) (θ, 0) (0, 1) = point 0 0 c := by
      have h1 : HasDerivAt (fun t => q w (θ, t)) (fderiv ℝ (q w) (θ, 0) (0, 1)) 0 :=
        ((hq w (θ, 0) hθ.le).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_const (0 : ℝ) θ).prodMk (hasDerivAt_id 0))
      refine h1.unique (hder.congr_of_eventuallyEq ?_)
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < δ / 3 by positivity)] with t ht
      simp only [q, bw, hκdef, hτid t (le_of_lt (by simpa using ht))]
    have hg01 : fderiv ℝ (g w) (θ, 0) (0, 1) =
        point (plateau a θ * e) 0 ((1 - plateau a θ) * c) := by
      have h1 : HasDerivAt (fun t => g w (θ, t)) (fderiv ℝ (g w) (θ, 0) (0, 1)) 0 :=
        ((hg w (θ, 0) hθ.le).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_const (0 : ℝ) θ).prodMk (hasDerivAt_id 0))
      have h2 : HasDerivAt (fun t => q w (θ, t)) (point 0 0 c) 0 := hq01 ▸
        ((hq w (θ, 0) hθ.le).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0
          ((hasDerivAt_const (0 : ℝ) θ).prodMk (hasDerivAt_id 0))
      have h3 : HasDerivAt (fun t => point (strandSign w * θ + e * t) θ 0) (point e 0 0) 0 := by
        have : (fun t => point (strandSign w * θ + e * t) θ 0) =
            fun t => point (strandSign w * θ) θ 0 + t • point e 0 0 := by
          funext t
          simp [smul_point, point_add, mul_comm]
        rw [this]
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (point e 0 0)).const_add
          (point (strandSign w * θ) θ 0)
      have h4 := (h2.const_smul (1 - plateau a θ)).add (h3.const_smul (plateau a θ))
      rw [h1.unique h4, smul_point, smul_point, point_add]
      simp
    -- the differentials in the manifold
    have hmf : ∀ f : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), ContDiffAt ℝ ∞ f (θ, 0) →
        f (θ, 0) = point (strandSign w * θ) θ 0 →
        ∀ F : ℝ × ℝ → M, (F =ᶠ[𝓝 (u, 0)] fun p => C (f (A p))) → ∀ v : ℝ × ℝ,
          (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) I F (u, 0) v) =
            (show E from mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I C (point (strandSign w * θ) θ 0)
              (fderiv ℝ f (θ, 0) (DA v))) := by
      intro f hf hf0 F hF v
      have hfd : HasFDerivAt (fun p => f (A p)) ((fderiv ℝ f (θ, 0)).comp DA) (u, 0) :=
        HasFDerivAt.comp (u, 0) (by rw [hAu]; exact (hf.differentiableAt (by simp)).hasFDerivAt) hAd
      have h1 : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p => C (f (A p))) (u, 0) =
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I C (f (A (u, 0)))).comp
            (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun p => f (A p)) (u, 0)) :=
        mfderiv_comp (u, 0) (hC.1.mdifferentiableAt (by simp))
          hfd.differentiableAt.mdifferentiableAt
      rw [hF.mfderiv_eq, h1, mfderiv_eq_fderiv, hfd.fderiv, hAu, hf0]
      rfl
    have hbF : b i =ᶠ[𝓝 (u, 0)] fun p => C (q w (A p)) := by
      filter_upwards [htend.eventually hm, htend.eventually
        ((Wn.continuous_abs_coord w).continuousAt.eventually_lt continuousAt_const hw.2),
        (continuous_snd.tendsto ((u, 0) : ℝ × ℝ)).eventually
          (Metric.ball_mem_nhds (0 : ℝ) (show 0 < δ / 3 by positivity))] with p hp hlt hp2
      have ht : τ p.2 = p.2 := hτid _ (le_of_lt (by simpa using hp2))
      simp only [q, bw, A, ← hp, ht]
      rw [hCκ _ (hδC w _ _ hlt.le (by simpa [ht] using hτb p.2))]
      show b i p = b (Wn.idx w) (Wn.pos w + Wn.speed w * Wn.coord w p.1, p.2)
      rw [hw.1]
      refine Eq.trans ?_ (apply_add_int_of_periodic (h.periodic i) m _ _)
      congr 1
      refine Prod.ext ?_ rfl
      show p.1 = Wn.pos w + Wn.speed w * Wn.coord w p.1 + m
      rw [hp, mul_div_cancel₀ _ hv]
      ring
    have hGF : G i =ᶠ[𝓝 (u, 0)] fun p => C (g w (A p)) := by
      filter_upwards [htend.eventually hev, htend.eventually hm] with p hp hp'
      simp only [G, A, ← hp']
      exact hp p.2
    have hb0 := hmf (q w) (hq w (θ, 0) hθ.le) (hqc w θ hθ.le) _ hbF
    have hG0 := hmf (g w) (hg w (θ, 0) hθ.le) (hgc w θ hθ.le) _ hGF
    have hev' : ∀ᶠ x in 𝓝 θ, |x| ≤ Wn.half :=
      (continuous_abs.continuousAt.eventually_lt continuousAt_const hθ).mono fun _ h => h.le
    have hqx := hcd (q w) (hq w (θ, 0) hθ.le) (hev'.mono fun x hx => hqc w x hx)
    have hgx := hcd (g w) (hg w (θ, 0) hθ.le) (hev'.mono fun x hx => hgc w x hx)
    intro v v' hvv
    set dC : EuclideanSpace ℝ (Fin 3) →L[ℝ] E :=
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I C (point (strandSign w * θ) θ 0) with hdC
    have hvv2 : (1 - l) • dC (fderiv ℝ (q w) (θ, 0) (DA v)) +
        l • dC (fderiv ℝ (g w) (θ, 0) (DA v)) = (1 - l) • dC (fderiv ℝ (q w) (θ, 0) (DA v')) +
        l • dC (fderiv ℝ (g w) (θ, 0) (DA v')) :=
      ((congrArg₂ (fun x y : E => (1 - l) • x + l • y) (hb0 v) (hG0 v)).symm.trans hvv).trans
        (congrArg₂ (fun x y : E => (1 - l) • x + l • y) (hb0 v') (hG0 v'))
    have hdA : ∀ x : ℝ × ℝ, DA x = ((Wn.speed w)⁻¹ * x.1, x.2) := fun x => rfl
    rw [hdA v, hdA v', hqx ((Wn.speed w)⁻¹ * v.1) v.2, hqx ((Wn.speed w)⁻¹ * v'.1) v'.2,
      hgx ((Wn.speed w)⁻¹ * v.1) v.2, hgx ((Wn.speed w)⁻¹ * v'.1) v'.2, hq01, hg01] at hvv2
    have hinjd := (StripSurgery.bijective_mfderiv_of_isOrientedBall hC
      (point (strandSign w * θ) θ 0)).1
    rw [← map_smul dC, ← map_smul dC, ← map_add dC, ← map_smul dC, ← map_smul dC,
      ← map_add dC] at hvv2
    have hp := hinjd hvv2
    simp only [smul_point, point_add, mul_one, mul_zero, add_zero, zero_add] at hp
    obtain ⟨h0, h1, h2⟩ := point_inj.1 hp
    have hxv : (Wn.speed w)⁻¹ * v.1 = (Wn.speed w)⁻¹ * v'.1 := by linarith
    have hx : v.1 = v'.1 := mul_left_cancel₀ (inv_ne_zero hv) hxv
    refine Prod.ext hx ?_
    rw [hxv] at h0
    rcases eq_or_ne (l * plateau a θ) 0 with hz | hz
    · have hne : (1 - l * plateau a θ) * c ≠ 0 := by rw [hz, sub_zero, one_mul]; exact hc
      exact mul_left_cancel₀ hne (by linear_combination h2)
    · exact mul_left_cancel₀ (mul_ne_zero hz he) (by linear_combination h0)
  · -- elsewhere the family is the given one near its centre line
    have hF : G i =ᶠ[𝓝 (u, 0)] b i := by
      filter_upwards [(continuous_fst.tendsto ((u, 0) : ℝ × ℝ)).eventually hev,
        (continuous_snd.tendsto ((u, 0) : ℝ × ℝ)).eventually
          (Metric.ball_mem_nhds (0 : ℝ) (show 0 < δ / 3 by positivity))] with p hp hp2
      rw [show G i p = b i (p.1, τ p.2) from hp p.2, hτid _ (le_of_lt (by simpa using hp2))]
    intro v v' hvv
    simp only [hF.mfderiv_eq] at hvv
    have key : ∀ x : E, (1 - l) • x + l • x = x := fun x => by
      rw [← add_smul, sub_add_cancel, one_smul]
    exact h.immersed i u ((key _).symm.trans (hvv.trans (key _)))

/-- **Thin bands exact near the double point.**  For some small width `W`, the family exact near
the double point is a family of immersed strips, meeting only in the windows. -/
theorem IsNodalCore.exists_exact (h : IsNodalCore I C Wn b) (hC : IsOrientedBall o C)
    (hinj : Function.Injective C) (e : ℝ) (he : e ≠ 0) :
    ∃ (a W : ℝ) (B : Fin n → ℝ × ℝ → M), 0 < a ∧ a < Wn.half ∧ 0 < W ∧
      (∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (B i)) ∧ (∀ i s t, B i (s + 1, t) = B i (s, t)) ∧
      (∀ i u, B i (u, 0) = b i (u, 0)) ∧
      (∀ w (m : ℤ) θ s, |θ| ≤ a →
        B (Wn.idx w) (Wn.pos w + Wn.speed w * θ + m, s) =
          C (point (strandSign w * θ + e * W * s) θ 0)) ∧
      (∀ i u s, |s| ≤ 1 → Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (B i) (u, s))) ∧
      (∀ i j u s u' s', |s| ≤ 1 → |s'| ≤ 1 → B i (u, s) = B j (u', s') →
        (i = j ∧ s = s' ∧ ∃ k : ℤ, u' = u + k) ∨
          ((∃ w, Wn.Mem a w i u) ∧ ∃ w, Wn.Mem a w j u')) ∧
      ∀ i u, ∀ l ∈ Icc (0 : ℝ) 1, Function.Injective fun v : ℝ × ℝ =>
        (1 - l) • (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (u, 0) v) +
          l • (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) I (B i) (u, 0) v) := by
  obtain ⟨a, G, ha, hah, hGs, hGper, hGc, hGw, hhom⟩ := h.exists_exact_family hC hinj e he
  have himm : ∀ i u, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (G i) (u, 0)) := by
    intro i u v v' hvv
    have key : ∀ x y : E, (1 - (1 : ℝ)) • x + (1 : ℝ) • y = y := fun x y => by simp
    exact hhom i u 1 ⟨zero_le_one, le_rfl⟩ ((key _ _).trans (hvv.trans (key _ _).symm))
  -- immersed for small heights
  have hW1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i, ∀ u ∈ Icc (0 : ℝ) 1,
      Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (G i) (u, t)) := by
    refine eventually_all.2 fun i => isCompact_Icc.eventually_forall_of_forall_eventually
      fun u _ => ?_
    have h1 : ∀ᶠ p in 𝓝 ((u, 0) : ℝ × ℝ), Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (G i) p) := by
      have hΦ : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun x : ℝ × ℝ × ℝ => G i x.2 :=
        (hGs i).comp contDiff_snd.contMDiff
      exact ((continuous_const.prodMk continuous_id).tendsto ((u, 0) : ℝ × ℝ)).eventually
        (eventually_injective_mfderiv_slice_prod hΦ (x₀ := ((0 : ℝ), (u, (0 : ℝ)))) (himm i u))
    exact (continuous_swap.tendsto ((0 : ℝ), u)).eventually h1
  -- meeting only in the windows for small heights
  have hW2 : ∀ i j, ∀ᶠ tt in 𝓝 ((0, 0) : ℝ × ℝ), ∀ uu ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      G i (uu.1, tt.1) = G j (uu.2, tt.2) → (i = j ∧ tt.1 = tt.2 ∧ ∃ k : ℤ, uu.2 = uu.1 + k) ∨
        ((∃ w, Wn.Mem a w i uu.1) ∧ ∃ w, Wn.Mem a w j uu.2) := by
    intro i j
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun uu _ => ?_
    obtain ⟨u, u'⟩ := uu
    have hc1 : Continuous fun p : (ℝ × ℝ) × ℝ × ℝ => ((p.2.1, p.1.1) : ℝ × ℝ) := by fun_prop
    have hc2 : Continuous fun p : (ℝ × ℝ) × ℝ × ℝ => ((p.2.2, p.1.2) : ℝ × ℝ) := by fun_prop
    by_cases heq : G i (u, 0) = G j (u', 0)
    · rw [hGc, hGc] at heq
      by_cases h0 : b i (u, 0) = C 0
      · obtain ⟨w, hw, hw0⟩ := h.eq_centre i u h0
        obtain ⟨w', hw', hw'0⟩ := h.eq_centre j u' (heq.symm.trans h0)
        have hm : ∀ {w₀ : Fin 2} {v₀ : ℝ}, Wn.coord w₀ v₀ = 0 →
            ∀ᶠ v in 𝓝 v₀, |Wn.coord w₀ v| < a := fun {w₀ v₀} h0 =>
          (Wn.continuous_abs_coord w₀).continuousAt.eventually_lt continuousAt_const
            (by rwa [h0, abs_zero])
        filter_upwards [((continuous_fst.comp continuous_snd).tendsto
            (((0, 0), (u, u')) : (ℝ × ℝ) × ℝ × ℝ)).eventually (hm hw0),
          ((continuous_snd.comp continuous_snd).tendsto
            (((0, 0), (u, u')) : (ℝ × ℝ) × ℝ × ℝ)).eventually (hm hw'0)] with p h1 h2 _
        exact Or.inr ⟨⟨w, hw, h1⟩, w', hw', h2⟩
      · obtain ⟨rfl, k, rfl⟩ := h.injective i j u u' heq h0
        obtain ⟨U, hU, hUinj⟩ := exists_nhds_injOn_of_injective_mfderiv (hGs i) (himm i u)
        have hc3 : Continuous fun p : (ℝ × ℝ) × ℝ × ℝ => ((p.2.2 - (k : ℝ), p.1.2) : ℝ × ℝ) := by
          fun_prop
        filter_upwards [(hc1.tendsto ((0, 0), (u, u + k))).eventually hU,
          (hc3.tendsto ((0, 0), (u, u + k))).eventually
            (show U ∈ 𝓝 ((u + k - (k : ℝ), 0) : ℝ × ℝ) by rwa [add_sub_cancel_right])]
          with p h1 h2 hG
        rw [show G i (p.2.2, p.1.2) = G i (p.2.2 - k, p.1.2) by
          rw [← apply_add_int_of_periodic (hGper i) k (p.2.2 - k), sub_add_cancel]] at hG
        have := hUinj h1 h2 hG
        simp only [Prod.mk.injEq] at this
        exact Or.inl ⟨rfl, this.2, k, by linarith [this.1]⟩
    · have hne : ∀ᶠ p : (ℝ × ℝ) × ℝ × ℝ in 𝓝 ((0, 0), (u, u')),
          G i (p.2.1, p.1.1) ≠ G j (p.2.2, p.1.2) :=
        ((((hGs i).continuous.comp hc1).prodMk ((hGs j).continuous.comp hc2)).continuousAt
          (x := ((0, 0), (u, u')))).preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds heq)
      filter_upwards [hne] with p hp hG
      exact absurd hG hp
  obtain ⟨W₁, hW₁, hb1⟩ := Metric.eventually_nhds_iff.1 hW1
  obtain ⟨W₂, hW₂, hb2⟩ := Metric.eventually_nhds_iff.1
    (eventually_all.2 fun i => eventually_all.2 fun j => hW2 i j)
  set W := min W₁ W₂ / 2 with hWdef
  have hW : 0 < W := by rw [hWdef]; positivity
  have hWs : ∀ s : ℝ, |s| ≤ 1 → |W * s| < min W₁ W₂ := fun s hs => by
    rw [abs_mul, abs_of_pos hW]
    calc W * |s| ≤ W * 1 := by gcongr
      _ < min W₁ W₂ := by rw [mul_one, hWdef]; linarith [lt_min hW₁ hW₂]
  have hfr : ∀ u : ℝ, Int.fract u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩
  have hperK : ∀ (i : Fin n) (u t : ℝ), G i (Int.fract u, t) = G i (u, t) := fun i u t => by
    conv_rhs => rw [← Int.fract_add_floor u]
    rw [apply_add_int_of_periodic (hGper i)]
  refine ⟨a, W, fun i p => G i (p.1, W * p.2), ha, hah, hW,
    fun i => (hGs i).comp (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contMDiff,
    fun i s t => hGper i s _, fun i u => by simp only [mul_zero]; exact hGc i u,
    fun w m θ s hθ => by simp only; rw [hGw w m θ _ hθ, mul_assoc], fun i u s hs => ?_,
    fun i j u s u' s' hs hs' heq => ?_, fun i u l hl => ?_⟩
  · have h1 : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (G i) (u, W * s)) := by
      have h2 := injective_mfderiv_add_int_of_periodic (hGs i) (hGper i) ⌊u⌋
        (hb1 (show dist (W * s) 0 < W₁ by
          rw [Real.dist_0_eq_abs]; exact (hWs s hs).trans_le (min_le_left _ _)) i _ (hfr u))
      rwa [Int.fract_add_floor] at h2
    intro v v' hvv
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (G i) (u, W * s) :=
      (hGs i).mdifferentiableAt (by simp)
    have h2 := ((mfderiv_comp_scale hd v).symm.trans hvv).trans (mfderiv_comp_scale hd v')
    obtain ⟨hx, hy⟩ := Prod.mk.inj (h1 h2)
    exact Prod.ext hx (mul_left_cancel₀ hW.ne' hy)
  · have hd : dist ((W * s, W * s') : ℝ × ℝ) (0, 0) < W₂ := by
      rw [Prod.dist_eq, Real.dist_0_eq_abs, Real.dist_0_eq_abs]
      exact max_lt ((hWs s hs).trans_le (min_le_right _ _))
        ((hWs s' hs').trans_le (min_le_right _ _))
    have hMem : ∀ (k : Fin n) (x : ℝ), (∃ w, Wn.Mem a w k (Int.fract x)) → ∃ w, Wn.Mem a w k x := by
      rintro k x ⟨w, hw, hlt⟩
      have hper : Function.Periodic (Wn.coord w) 1 := fun y => Wn.coord_add_one w y
      have := (hper.int_mul ⌊x⌋) (Int.fract x)
      rw [mul_one, Int.fract_add_floor] at this
      exact ⟨w, hw, by rwa [this]⟩
    rcases hb2 hd i j (Int.fract u, Int.fract u') ⟨hfr u, hfr u'⟩
      (by rw [hperK, hperK]; exact heq) with ⟨hij, hss, k, hk⟩ | ⟨h1, h2⟩
    · refine Or.inl ⟨hij, mul_left_cancel₀ hW.ne' hss, k + ⌊u'⌋ - ⌊u⌋, ?_⟩
      push_cast
      linarith [Int.fract_add_floor u, Int.fract_add_floor u']
    · exact Or.inr ⟨hMem i u h1, hMem j u' h2⟩
  · -- scaling across changes neither the velocity nor the side
    set V₀ : ℝ × ℝ → E := fun v => mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (u, 0) v with hV₀
    set V₁ : ℝ × ℝ → E := fun v => mfderiv 𝓘(ℝ, ℝ × ℝ) I (G i) (u, 0) v with hV₁
    have hT : V₀ (1, 0) = V₁ (1, 0) := by
      rw [hV₀, hV₁]
      refine (mfderiv_apply_fst ((h.contMDiff i).mdifferentiableAt (by simp))).trans
        (Eq.trans ?_ (mfderiv_apply_fst ((hGs i).mdifferentiableAt (by simp))).symm)
      rw [show (fun x => G i (x, 0)) = fun x => b i (x, 0) from funext (hGc i)]
      rfl
    set S := (1 - l) + l * W with hS
    have hS0 : 0 < S := by
      rcases hl.1.eq_or_lt with h0 | h0
      · rw [hS, ← h0]; norm_num
      · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hl.2) (mul_pos h0 hW)
    have hlS : l * W / S ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (mul_nonneg hl.1 hW.le) hS0.le, by
        rw [div_le_one hS0, hS]; linarith [hl.2]⟩
    have key : ∀ v : ℝ × ℝ, (1 - l) • (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (u, 0) v) +
        l • (show E from mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun p => G i (p.1, W * p.2)) (u, 0) v) =
        (1 - l * W / S) • V₀ (v.1, S * v.2) + (l * W / S) • V₁ (v.1, S * v.2) := by
      intro v
      have hd : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (G i) (u, W * 0) :=
        (hGs i).mdifferentiableAt (by simp)
      have hsc := mfderiv_comp_scale hd v
      rw [mul_zero] at hsc
      refine (congrArg (fun y : E => (1 - l) • V₀ v + l • y) hsc).trans ?_
      have hlin : ∀ (L : ℝ × ℝ →L[ℝ] E) (x y : ℝ),
          L (x, y) = x • L (1, 0) + y • L (0, 1) := fun L x y => by
        rw [← map_smul, ← map_smul, ← map_add]
        congr 1
        simp
      have e0 := hlin (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (u, 0))
      have e1 := hlin (mfderiv 𝓘(ℝ, ℝ × ℝ) I (G i) (u, 0))
      show (1 - l) • V₀ v + l • V₁ (v.1, W * v.2) = _
      rw [show V₀ v = v.1 • V₀ (1, 0) + v.2 • V₀ (0, 1) from e0 v.1 v.2,
        show V₁ (v.1, W * v.2) = v.1 • V₁ (1, 0) + (W * v.2) • V₁ (0, 1) from e1 _ _,
        show V₀ (v.1, S * v.2) = v.1 • V₀ (1, 0) + (S * v.2) • V₀ (0, 1) from e0 _ _,
        show V₁ (v.1, S * v.2) = v.1 • V₁ (1, 0) + (S * v.2) • V₁ (0, 1) from e1 _ _, hT]
      match_scalars <;> field_simp <;> rw [hS] <;> ring
    intro v v' hvv
    simp only [key] at hvv
    obtain ⟨hx, hy⟩ := Prod.mk.inj (hhom i u _ hlS hvv)
    exact Prod.ext hx (mul_left_cancel₀ hS0.ne' hy)

end SkeinsOnBranes.Hyperbolic
