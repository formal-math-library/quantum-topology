import Canon.Other.Proofs.Lemmas.Analysis.StarShrink
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Events.Clasp
import Canon.Other.Proofs.Lemmas.FiniteType.SurfaceStringLink.BoxMove.Events.General

/-!
# All tangles are congruent modulo box moves of weight one

The straight-line homotopy between two tangles is made generic. Between the times at which two
points meet it is a motion of tangles, and at such a time a strand passes a component or fixed
line, which is a change of crossing and so a box move of weight at least one.

## Main results

* `Canon.SlabTangle.isCongruent_one`
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Canon.SlabTangle

open PlaneMotion

/-- Three-space. -/
private abbrev V := EuclideanSpace ℝ (Fin 3)

variable {n h : ℕ}

/-! ### A chart at a crossing -/

/-- A point is within its distance from the vertical axis plus its height. -/
private theorem norm_le_shadow_add (x : V) : ‖x‖ ≤ ‖shadow x‖ + |x 2| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
  have : ‖shadow x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [shadow]; ring
  simp [Fin.sum_univ_three]
  nlinarith [norm_nonneg (shadow x), abs_nonneg (x 2), sq_abs (x 2)]

/-- Two curves through a point and a vector independent of their velocities give a chart in which
the curves are the axis and a line across it and the vector is along the third direction. -/
theorem exists_crossing_chart {c d : ℝ → V} (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d)
    {t₀ t₁ : ℝ} (hm : c t₀ = d t₁) {w : V}
    (hind : Injective fun q : ℝ × ℝ × ℝ => q.1 • w + q.2.1 • deriv c t₀ - q.2.2 • deriv d t₁) :
    ∃ (e : V → V) (r s : ℝ), 0 < r ∧ (s = 1 ∨ s = -1) ∧
      Skein.IsPositiveEmbedding (standardOrientation 3) e ∧
      (∀ z : ℝ, |z| ≤ r → c (t₀ + z) = e (point z z) ∧ d (t₁ + z) = e (point 0 z)) ∧
      e 0 = d t₁ ∧ fderiv ℝ e 0 (EuclideanSpace.single 1 1) = s • w := by
  set P : Fin 3 → V →L[ℝ] ℝ := fun i => EuclideanSpace.proj (𝕜 := ℝ) i
  set E : ℝ → V → V := fun s x => d (t₁ + x 2) + c (t₀ + x 0) - d (t₁ + x 0) + x 1 • (s • w)
  have hE : ∀ s, ContDiff ℝ ∞ (E s) := fun s =>
    (((hd.comp (contDiff_const.add (P 2).contDiff)).add
      (hc.comp (contDiff_const.add (P 0).contDiff))).sub
      (hd.comp (contDiff_const.add (P 0).contDiff))).add ((P 1).contDiff.smul contDiff_const)
  set L : ℝ → V →L[ℝ] V := fun s => (P 2).smulRight (deriv d t₁) + (P 0).smulRight (deriv c t₀) -
    (P 0).smulRight (deriv d t₁) + (P 1).smulRight (s • w)
  have hL : ∀ s, HasFDerivAt (E s) (L s) 0 := fun s => by
    have hc' : HasDerivAt c (deriv c t₀) (t₀ + P 0 0) := by
      simpa using (hc.differentiable (by simp) t₀).hasDerivAt
    have hd' : ∀ i, HasDerivAt d (deriv d t₁) (t₁ + P i 0) := fun i => by
      simpa using (hd.differentiable (by simp) t₁).hasDerivAt
    exact ((((hd' 2).hasFDerivAt.comp (0 : V) ((P 2).hasFDerivAt.const_add t₁)).add
      (hc'.hasFDerivAt.comp (0 : V) ((P 0).hasFDerivAt.const_add t₀))).sub
      ((hd' 0).hasFDerivAt.comp (0 : V) ((P 0).hasFDerivAt.const_add t₁))).add
      ((P 1).hasFDerivAt.smul_const (s • w)) |>.congr_fderiv (ContinuousLinearMap.ext fun v => by
        simp [L])
  have hdet : ∀ s, LinearMap.det (L s).toLinearMap = s * LinearMap.det (L 1).toLinearMap := by
    intro s
    set D : V →ₗ[ℝ] V := (Matrix.diagonal ![1, s, 1]).toEuclideanLin
    have hD : ∀ v, D v = !₂[v 0, s * v 1, v 2] := fun v => by
      ext i
      fin_cases i <;> simp [D, Matrix.toEuclideanLin, Matrix.toLpLin, Matrix.mulVec_diagonal]
    have e : (L s).toLinearMap = (L 1).toLinearMap ∘ₗ D := LinearMap.ext fun v => by
      simp [L, hD, P, smul_smul, mul_comm]
    rw [e, LinearMap.det_comp, mul_comm]
    congr 1
    show LinearMap.det (Matrix.toEuclideanLin _) = _
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin, Matrix.det_diagonal]
    simp [Fin.prod_univ_three]
  have hne : LinearMap.det (L 1).toLinearMap ≠ 0 := fun h0 => by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne'
    have h1 : (fun q : ℝ × ℝ × ℝ => q.1 • w + q.2.1 • deriv c t₀ - q.2.2 • deriv d t₁)
        (v 1, v 0, v 0 - v 2) = 0 := by
      have hv' : L 1 v = 0 := hv
      simp [L, P] at hv' ⊢
      rw [← hv']
      module
    have := hind (h1.trans (show (0 : V) = _ by simp) : _ = (fun q : ℝ × ℝ × ℝ =>
      q.1 • w + q.2.1 • deriv c t₀ - q.2.2 • deriv d t₁) (0, 0, 0))
    simp only [Prod.mk.injEq] at this
    refine hv0 (PiLp.ext fun i => ?_)
    fin_cases i <;> simp [this.1, this.2.1]
    linarith [this.2.2, this.2.1]
  obtain ⟨s, hs, hpos⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < LinearMap.det (L s).toLinearMap := by
    rcases hne.lt_or_gt with h | h
    · exact ⟨-1, .inr rfl, by rw [hdet]; linarith⟩
    · exact ⟨1, .inl rfl, h⟩
  have hinj : Injective (fderiv ℝ (E s) 0) := by
    rw [(hL s).fderiv]
    exact (LinearMap.equivOfDetNeZero _ hpos.ne').injective
  obtain ⟨U, hU, hUi⟩ := exists_nhds_injOn_of_fderiv_injective (hE s) hinj
  have hW : ∀ᶠ x in 𝓝 (0 : V), x ∈ U ∧ 0 < LinearMap.det (fderiv ℝ (E s) x).toLinearMap :=
    Eventually.and hU ((ContinuousLinearMap.continuous_det.comp
      ((hE s).continuous_fderiv (by simp))).continuousAt.eventually_const_lt
        (show (0 : ℝ) < _ by rw [comp_apply, (hL s).fderiv]; exact hpos))
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1 hW
  obtain ⟨φ, hφ, hφi, hφV, hφfix, hφd⟩ := exists_starShrink
    (isCompact_closedBall (0 : V) (R / 2))
    ((convex_closedBall (0 : V) (R / 2)).starConvex (Metric.mem_closedBall_self (by positivity)))
    (Metric.mem_closedBall_self (by positivity)) Metric.isOpen_ball
    (Metric.closedBall_subset_ball (half_lt_self hR))
  have hpe : Skein.IsPositiveEmbedding (standardOrientation 3) (E s ∘ φ) := by
    refine Skein.isPositiveEmbedding_of_isOrientationPreserving ((hE s).comp hφ).contMDiff
      (fun x y hxy => hφi (hUi (hball _ (hφV x)).1 (hball _ (hφV y)).1 hxy)) fun x => ?_
    show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
    obtain ⟨D, hD, hDpos⟩ := hφd x
    have hcomp : HasFDerivAt (E s ∘ φ) ((fderiv ℝ (E s) (φ x)).comp D) x :=
      ((hE s).differentiable (by simp) _).hasFDerivAt.comp x hD
    rw [preservesOrientation_self_iff_det_pos, Skein.Closure.differential_eq_fderiv, hcomp.fderiv]
    show 0 < LinearMap.det ((fderiv ℝ (E s) (φ x)).toLinearMap ∘ₗ D.toLinearMap)
    rw [LinearMap.det_comp]
    exact mul_pos (hball _ (hφV x)).2 hDpos
  have hnorm : ∀ z : ℝ, |z| ≤ R / 4 → ‖point (z : ℂ) z‖ ≤ R / 2 ∧ ‖point 0 z‖ ≤ R / 2 :=
    fun z hz => by
    have h2 : z ^ 2 ≤ (R / 4) ^ 2 := sq_le_sq.2 (by rwa [abs_of_pos (by positivity : 0 < R / 4)])
    constructor <;> rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)] <;>
      simp [point, Fin.sum_univ_three] <;> nlinarith
  refine ⟨E s ∘ φ, R / 4, s, by positivity, hs, hpe, fun z hz => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [comp_apply, hφfix _ (mem_closedBall_zero_iff.2 (hnorm z hz).1)]
    simp [E, point]
  · rw [comp_apply, hφfix _ (mem_closedBall_zero_iff.2 (hnorm z hz).2)]
    simp [E, point, hm]
  · rw [comp_apply, hφfix _ (Metric.mem_closedBall_self (by positivity))]
    simp [E, hm]
  · have hev : E s ∘ φ =ᶠ[𝓝 (0 : V)] E s :=
      mem_of_superset (Metric.closedBall_mem_nhds _ (half_pos hR)) fun x hx =>
        congrArg (E s) (hφfix x hx)
    rw [hev.fderiv_eq, (hL s).fderiv]
    simp [L, P]

/-! ### Moving tangles -/

/-- The place in the plane of the vertical end of a component. -/
private theorem withLines_end {δ : ℝ} {f : Fin n → ℝ → V} (hv : IsVertical δ f)
    (a : Fin n ⊕ Fin h) {t : ℝ} (ht : t < δ ∨ 1 - δ < t) :
    withLines h f a t = !₂[(Sum.elim (fun i : Fin n => (i : ℕ)) (fun j : Fin h => n + j) a : ℝ) + 1,
      0, t] := by
  cases a with
  | inl i => simpa [withLines] using hv i t ht
  | inr j => simp [withLines]

private theorem withLines_end_inj {δ : ℝ} {f : Fin n → ℝ → V} (hv : IsVertical δ f)
    {a b : Fin n ⊕ Fin h} {s t : ℝ} (hs : s < δ ∨ 1 - δ < s) (ht : t < δ ∨ 1 - δ < t)
    (e : withLines h f a s = withLines h f b t) : a = b ∧ s = t := by
  rw [withLines_end hv a hs, withLines_end hv b ht] at e
  have h0 := congrArg (fun v : V => v 0) e
  have h2 := congrArg (fun v : V => v 2) e
  simp at h0 h2
  refine ⟨?_, h2⟩
  rcases a with i | j <;> rcases b with i' | j' <;> simp at h0
  · exact congrArg Sum.inl (Fin.ext h0)
  · have h' : (i : ℕ) = n + j' := by exact_mod_cast h0
    have := i.isLt; omega
  · have h' : n + (j : ℕ) = i' := by exact_mod_cast h0
    have := i'.isLt; omega
  · exact congrArg Sum.inr (Fin.ext h0)

/-- A smooth motion of vertical curves in the slab. -/
structure IsMovingCurves (δ : ℝ) (Φ : ℝ → Fin n → ℝ → V) : Prop where
  pos : 0 < δ
  contDiff : ∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => Φ q.1 i q.2
  vertical : ∀ u, IsVertical δ (Φ u)
  mem_slab : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, Φ u i t 2 ∈ Ioo (0 : ℝ) 1

namespace IsMovingCurves

variable {δ : ℝ} {Φ : ℝ → Fin n → ℝ → V} (hΦ : IsMovingCurves δ Φ)

include hΦ

theorem contDiff_withLines (a : Fin n ⊕ Fin h) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => withLines h (Φ q.1) a q.2 := by
  cases a with
  | inl i => exact hΦ.contDiff i
  | inr j =>
    refine contDiff_euclidean.2 fun m => ?_
    fin_cases m <;> simp [withLines] <;> fun_prop

theorem hasDerivAt_curve (a : Fin n ⊕ Fin h) (u t : ℝ) :
    HasDerivAt (withLines h (Φ u) a)
      (fderiv ℝ (fun q : ℝ × ℝ => withLines h (Φ q.1) a q.2) (u, t) (0, 1)) t :=
  ((hΦ.contDiff_withLines a).differentiable (by simp) (u, t)).hasFDerivAt.comp_hasDerivAt t
    (f := fun t : ℝ => ((u, t) : ℝ × ℝ)) ((hasDerivAt_const t u).prodMk (hasDerivAt_id t))

/-- Inside the unit interval a component is inside the slab. -/
theorem withLines_mem_slab {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (a : Fin n ⊕ Fin h) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : withLines h (Φ u) a t 2 ∈ Ioo (0 : ℝ) 1 := by
  cases a with
  | inl i => exact hΦ.mem_slab u hu i t ht
  | inr j => simpa [withLines] using ht

/-- Points at the ends are met by nothing. -/
theorem eq_of_end {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {a b : Fin n ⊕ Fin h} {s t : ℝ}
    (hs : s = 0 ∨ s = 1) (ht : t ∈ Icc (0 : ℝ) 1)
    (e : withLines h (Φ u) a s = withLines h (Φ u) b t) : a = b ∧ s = t := by
  have hδ := hΦ.pos
  have hsv : s < δ ∨ 1 - δ < s := by rcases hs with rfl | rfl <;> [left; right] <;> linarith
  have ht' : t = 0 ∨ t = 1 := by
    by_contra hne
    simp only [not_or] at hne
    have h2 := hΦ.withLines_mem_slab hu b
      ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩
    rw [← e, withLines_end (hΦ.vertical u) a hsv] at h2
    rcases hs with rfl | rfl <;> simp at h2
  refine withLines_end_inj (hΦ.vertical u) hsv ?_ e
  rcases ht' with rfl | rfl <;> [left; right] <;> linarith

/-- At a time without meetings generic curves make a tangle. -/
theorem isTangleCurves_of_noMeeting
    (hG : IsGenericFamily fun (a : Fin n ⊕ Fin h) (q : ℝ × ℝ) => withLines h (Φ q.1) a q.2)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hno : ∀ e ∈ Canon.meetings fun (a : Fin n ⊕ Fin h) (q : ℝ × ℝ) => withLines h (Φ q.1) a q.2,
      e.1 ≠ u) : IsTangleCurves h (Φ u) := by
  refine ⟨fun i => (hΦ.contDiff i).comp (f := fun t : ℝ => (u, t)) (by fun_prop),
    fun i t ht => ?_, hΦ.mem_slab u hu, fun a b s hs t ht e => ?_⟩
  · have h' := (hΦ.hasDerivAt_curve (h := h) (.inl i) u t).deriv
    exact fun e => hG.immersed (.inl i) (u, t) ⟨hu, ht⟩ (h'.symm.trans e)
  · by_contra hne
    exact hno (u, (a, s), b, t) ⟨hu, hs, ht, fun e' => hne
      ⟨congrArg Prod.fst e', congrArg Prod.snd e'⟩, e⟩ rfl

/-- A meeting has a chart in which the curves cross in the middle and the relative velocity is
along the third direction. -/
private theorem exists_isCrossing
    (hG : IsGenericFamily fun (a : Fin n ⊕ Fin h) (q : ℝ × ℝ) => withLines h (Φ q.1) a q.2)
    {u t₀ t₁ : ℝ} {i : Fin n} {l : Fin n ⊕ Fin h}
    (he : (u, (Sum.inl i, t₀), (l, t₁)) ∈
      Canon.meetings fun (a : Fin n ⊕ Fin h) (q : ℝ × ℝ) => withLines h (Φ q.1) a q.2)
    {w : V} (hind : Injective fun q : ℝ × ℝ × ℝ => q.1 • w +
      q.2.1 • deriv (withLines h (Φ u) (.inl i)) t₀ - q.2.2 • deriv (withLines h (Φ u) l) t₁) :
    ∃ (e : V → V) (δ' r s : ℝ), IsCrossing e δ' r (Φ u) i t₀ l t₁ ∧ δ' ≤ δ ∧ (s = 1 ∨ s = -1) ∧
      fderiv ℝ e 0 (EuclideanSpace.single 1 1) = s • w := by
  obtain ⟨hu, ht₀, ht₁, hne, hmeet⟩ := he
  change withLines h (Φ u) (.inl i) t₀ = withLines h (Φ u) l t₁ at hmeet
  have huniq := hG.unique _ ⟨hu, ht₀, ht₁, hne, hmeet⟩
  replace hne : (Sum.inl i : Fin n ⊕ Fin h) ≠ l ∨ t₀ ≠ t₁ := by
    rwa [Ne, Prod.ext_iff, not_and_or] at hne
  have hint : ∀ {a b : Fin n ⊕ Fin h} {s t : ℝ}, (a ≠ b ∨ s ≠ t) → s ∈ Icc (0 : ℝ) 1 →
      t ∈ Icc (0 : ℝ) 1 → withLines h (Φ u) a s = withLines h (Φ u) b t → s ∈ Ioo (0 : ℝ) 1 :=
    fun {a b s t} hne hs ht e => by
      refine ⟨hs.1.lt_of_ne fun e0 => ?_, hs.2.lt_of_ne fun e1 => ?_⟩
      · exact hne.elim (· (hΦ.eq_of_end hu (.inl e0.symm) ht e).1)
          (· (hΦ.eq_of_end hu (.inl e0.symm) ht e).2)
      · exact hne.elim (· (hΦ.eq_of_end hu (.inr e1) ht e).1)
          (· (hΦ.eq_of_end hu (.inr e1) ht e).2)
  have hi₀ := hint hne ht₀ ht₁ hmeet
  have hi₁ := hint (hne.imp Ne.symm Ne.symm) ht₁ ht₀ hmeet.symm
  set f := Φ u
  have hfs : ∀ a, ContDiff ℝ ∞ (withLines h f a) := fun a =>
    (hΦ.contDiff_withLines a).comp (f := fun t : ℝ => (u, t)) (by fun_prop)
  obtain ⟨e, r₀, s, hr₀, hs, he, heq, he0, hew⟩ :=
    exists_crossing_chart (hfs (.inl i)) (hfs l) hmeet hind
  -- a cylinder that meets the curves in the two segments only
  set bad : Fin n ⊕ Fin h → Set ℝ := fun a =>
    {t | t ∈ Icc (0 : ℝ) 1 ∧ ¬(a = .inl i ∧ |t - t₀| < r₀) ∧ ¬(a = l ∧ |t - t₁| < r₀)}
  have hclosed : IsClosed (⋃ a, withLines h f a '' bad a) := by
    refine isClosed_iUnion_of_finite fun a => ((IsCompact.of_isClosed_subset isCompact_Icc ?_
      fun t ht => ht.1).image (hfs a).continuous).isClosed
    have hopen : ∀ (b : Fin n ⊕ Fin h) (x : ℝ), IsOpen {t : ℝ | a = b ∧ |t - x| < r₀} :=
      fun b x => by
      by_cases ha : a = b
      · simp only [ha, true_and]
        exact isOpen_lt (by fun_prop) continuous_const
      · simp [ha]
    exact isClosed_Icc.inter ((hopen _ _).isClosed_compl.inter (hopen _ _).isClosed_compl)
  have hP : e 0 ∉ ⋃ a, withLines h f a '' bad a := by
    simp only [mem_iUnion, mem_image, not_exists, not_and]
    rintro a t ⟨ht, hk, hl⟩ e'
    rw [he0] at e'
    by_cases ha : (a, t) = (l, t₁)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 ha
      exact hl ⟨rfl, by simpa using hr₀⟩
    · rcases huniq (u, (a, t), (l, t₁)) ⟨hu, ht, ht₁, ha, e'⟩ rfl with h' | h' <;>
        simp only [Prod.swap, Prod.ext_iff] at h'
      · exact hk ⟨h'.1.1.symm, by simpa [← h'.1.2] using hr₀⟩
      · exact hl ⟨h'.2.1.symm, by simpa [← h'.2.2] using hr₀⟩
  have q1 : ∀ᶠ x in 𝓝 (0 : V), e x ∈ (⋃ a, withLines h f a '' bad a)ᶜ :=
    he.1.continuous.continuousAt.preimage_mem_nhds (hclosed.isOpen_compl.mem_nhds hP)
  have q2 : ∀ᶠ x in 𝓝 (0 : V), e x 2 ∈ Ioo (0 : ℝ) 1 :=
    ((EuclideanSpace.proj (2 : Fin 3) (𝕜 := ℝ)).continuous.comp
      he.1.continuous).continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by
        show e 0 2 ∈ Ioo (0 : ℝ) 1
        rw [he0]; exact hΦ.withLines_mem_slab hu l hi₁))
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.eventually_nhds_iff_ball.1 (q1.and q2)
  set δ' := min δ (min (min (t₀ / 2) ((1 - t₀) / 2)) (min (t₁ / 2) ((1 - t₁) / 2)))
  have hδ' : 0 < δ' := by
    obtain ⟨a0, a1⟩ := hi₀
    obtain ⟨b0, b1⟩ := hi₁
    simp only [δ', lt_min_iff]
    exact ⟨hΦ.pos, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  set r := min (min r₀ δ') (ρ / 4)
  have hr : 0 < r := lt_min (lt_min hr₀ hδ') (by positivity)
  have hr0 : r ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hv : ∀ v, IsVertical δ' (Φ v) := fun v j t ht => hΦ.vertical v j t <| by
    have : δ' ≤ δ := min_le_left _ _
    rcases ht with ht | ht <;> [left; right] <;> linarith
  have honly : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, withLines h f a t ∈ e '' crossingCylinder r →
      (a = .inl i ∧ |t - t₀| ≤ r) ∨ (a = l ∧ |t - t₁| ≤ r) := by
    rintro a t ht ⟨x, ⟨hx, hx2⟩, hxe⟩
    by_cases hk : a = .inl i ∧ |t - t₀| < r₀
    · obtain ⟨rfl, hk⟩ := hk
      have h' := (heq (t - t₀) hk.le).1
      rw [add_sub_cancel, ← hxe] at h'
      exact .inl ⟨rfl, by simpa [he.1.injective h'] using hx2⟩
    by_cases hl : a = l ∧ |t - t₁| < r₀
    · obtain ⟨rfl, hl⟩ := hl
      have h' := (heq (t - t₁) hl.le).2
      rw [add_sub_cancel, ← hxe] at h'
      exact .inr ⟨rfl, by simpa [he.1.injective h'] using hx2⟩
    refine ((mem_compl_iff _ _).1 (hρsub x (mem_ball_zero_iff.2 ?_)).1).elim
      (mem_iUnion.2 ⟨a, t, ⟨ht, hk, hl⟩, hxe.symm⟩)
    have h1 := norm_le_shadow_add x
    have : r ≤ ρ / 4 := min_le_right _ _
    linarith
  have hdouble : ∀ a b, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      withLines h f a x = withLines h f b y → (a = b ∧ x = y) ∨
        (a = .inl i ∧ x = t₀ ∧ b = l ∧ y = t₁) ∨ (a = l ∧ x = t₁ ∧ b = .inl i ∧ y = t₀) := by
    intro a b x hx y hy e'
    by_cases hab : a = b ∧ x = y
    · exact .inl hab
    rcases huniq (u, (a, x), (b, y)) ⟨hu, hx, hy, fun e'' =>
      hab ⟨congrArg Prod.fst e'', congrArg Prod.snd e''⟩, e'⟩ rfl with h' | h' <;>
      simp only [Prod.swap, Prod.ext_iff] at h'
    · exact .inr (.inl ⟨h'.1.1.symm, h'.1.2.symm, h'.2.1.symm, h'.2.2.symm⟩)
    · exact .inr (.inr ⟨h'.2.1.symm, h'.2.2.symm, h'.1.1.symm, h'.1.2.symm⟩)
  have himm : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, deriv (f j) t ≠ 0 := fun j t ht e' =>
    hG.immersed (.inl j) (u, t) ⟨hu, ht⟩
      ((hΦ.hasDerivAt_curve (h := h) (.inl j) u t).deriv.symm.trans e')
  have hrδ : r ≤ δ' := (min_le_left _ _).trans (min_le_right _ _)
  have hd₀ : δ' ≤ t₀ / 2 ∧ δ' ≤ (1 - t₀) / 2 ∧ δ' ≤ t₁ / 2 ∧ δ' ≤ (1 - t₁) / 2 := by
    have h4 := le_refl δ'
    simp only [δ', le_min_iff] at h4
    exact ⟨h4.2.1.1, h4.2.1.2, h4.2.2.1, h4.2.2.2⟩
  have hcross : IsCrossing e δ' r f i t₀ l t₁ :=
    ⟨hδ', hr, ⟨by linarith [hd₀.1], by linarith [hd₀.2.1]⟩,
      ⟨by linarith [hd₀.2.2.1], by linarith [hd₀.2.2.2]⟩, he, fun j => hfs (.inl j), hv u, himm,
      hΦ.mem_slab u hu, hne,
      fun z hz => (heq z (hz.trans hr0)).1, fun z hz => (heq z (hz.trans hr0)).2,
      fun x hx => by
        refine (hρsub x (mem_ball_zero_iff.2 ?_)).2
        obtain ⟨hx, hx2⟩ := hx
        have h1 := norm_le_shadow_add x
        have : r ≤ ρ / 4 := min_le_right _ _
        linarith,
      honly, hdouble⟩
  exact ⟨e, δ', r, s, hcross, min_le_left _ _, hs, hew⟩

/-- Just before and after a meeting the tangles are congruent. -/
theorem eventually_isCongruent
    (hG : IsGenericFamily fun (a : Fin n ⊕ Fin h) (q : ℝ × ℝ) => withLines h (Φ q.1) a q.2)
    {u t₀ t₁ : ℝ} {i : Fin n} {l : Fin n ⊕ Fin h}
    (he : (u, (Sum.inl i, t₀), (l, t₁)) ∈
      Canon.meetings fun (a : Fin n ⊕ Fin h) (q : ℝ × ℝ) => withLines h (Φ q.1) a q.2) :
    ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ γ γ' : SlabTangle n h,
      γ.toFun = Φ (u - η) → γ'.toFun = Φ (u + η) → IsCongruent 1 γ γ' := by
  have htr := hG.transverse _ he
  obtain ⟨hu, -, -, -, hmeet⟩ := id he
  change withLines h (Φ u) (.inl i) t₀ = withLines h (Φ u) l t₁ at hmeet
  set f := Φ u
  have hfs : ∀ a, ContDiff ℝ ∞ (withLines h f a) := fun a =>
    (hΦ.contDiff_withLines a).comp (f := fun t : ℝ => (u, t)) (by fun_prop)
  -- the relative velocity
  set gk : ℝ → V := fun v => withLines h (Φ v) (.inl i) t₀
  set gl : ℝ → V := fun v => withLines h (Φ v) l t₁
  set w : V := deriv gk u - deriv gl u
  have hgd : ∀ a t, HasDerivAt (fun v => withLines h (Φ v) a t)
      (fderiv ℝ (fun q : ℝ × ℝ => withLines h (Φ q.1) a q.2) (u, t) (1, 0)) u := fun a t =>
    ((hΦ.contDiff_withLines a).differentiable (by simp) (u, t)).hasFDerivAt.comp_hasDerivAt u
      (f := fun v : ℝ => ((v, t) : ℝ × ℝ)) ((hasDerivAt_id u).prodMk (hasDerivAt_const u t))
  have hgap : ∀ q : ℝ × ℝ × ℝ, fderiv ℝ (meetingGap
      (fun (a : Fin n ⊕ Fin h) (q : ℝ × ℝ) => withLines h (Φ q.1) a q.2) (.inl i) l) (u, t₀, t₁) q =
      q.1 • w + q.2.1 • deriv (withLines h f (.inl i)) t₀ - q.2.2 • deriv (withLines h f l) t₁ := by
    rintro ⟨x, y, z⟩
    have hk := ((hΦ.contDiff_withLines (h := h) (.inl i)).differentiable
      (by simp) (u, t₀)).hasFDerivAt
    have hl := ((hΦ.contDiff_withLines (h := h) l).differentiable (by simp) (u, t₁)).hasFDerivAt
    have hd : HasFDerivAt (meetingGap
        (fun (a : Fin n ⊕ Fin h) (q : ℝ × ℝ) => withLines h (Φ q.1) a q.2) (.inl i) l) _
        (u, t₀, t₁) :=
      (hk.comp (f := fun z : ℝ × ℝ × ℝ => (z.1, z.2.1)) (u, t₀, t₁)
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := (u, t₀, t₁))).prodMk
          (hasFDerivAt_snd (𝕜 := ℝ) (p := (u, t₀, t₁))).fst)).sub
      (hl.comp (f := fun z : ℝ × ℝ × ℝ => (z.1, z.2.2)) (u, t₀, t₁)
        ((hasFDerivAt_fst (𝕜 := ℝ) (p := (u, t₀, t₁))).prodMk
          (hasFDerivAt_snd (𝕜 := ℝ) (p := (u, t₀, t₁))).snd))
    rw [hd.fderiv]
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    rw [show ((x, y) : ℝ × ℝ) = x • (1, 0) + y • (0, 1) by simp,
      show ((x, z) : ℝ × ℝ) = x • (1, 0) + z • (0, 1) by simp, map_add, map_add, map_smul, map_smul,
      map_smul, map_smul, (hΦ.hasDerivAt_curve (.inl i) u t₀).deriv,
      (hΦ.hasDerivAt_curve l u t₁).deriv]
    simp only [w, gk, gl, (hgd (.inl i) t₀).deriv, (hgd l t₁).deriv]
    module
  have hind : Injective fun q : ℝ × ℝ × ℝ => q.1 • w + q.2.1 • deriv (withLines h f (.inl i)) t₀ -
      q.2.2 • deriv (withLines h f l) t₁ := by
    simp only [← hgap]
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (meetingGap (fun (a : Fin n ⊕ Fin h) (q : ℝ × ℝ) => withLines h (Φ q.1) a q.2)
        (.inl i) l) (u, t₀, t₁)).toLinearMap) (by simp)).2 htr
  obtain ⟨e, δ', r, s, hcross, hle, hs, hew⟩ := hΦ.exists_isCrossing hG he hind
  have hr := hcross.r_pos
  have hδ' := hcross.δ_pos
  have hv : ∀ v, IsVertical δ' (Φ v) := fun v j t ht =>
    hΦ.vertical v j t (ht.imp (fun h => by linarith) fun h => by linarith)
  -- from the moving curves to the pushed ones
  set B : ℝ → ℝ → ℂ := fun η z => sidePath hr (s * η) z
  have hB : ContDiff ℝ ∞ fun q : ℝ × ℝ => B q.1 q.2 :=
    (Complex.ofRealCLM.contDiff.comp contDiff_snd).add ((Complex.ofRealCLM.contDiff.comp
      ((contDiff_const.mul contDiff_fst).mul ((passingBump hr).contDiff.comp contDiff_snd))).mul
        contDiff_const)
  have hBends : ∀ η z, 3 * r / 4 ≤ |z| → B η z = z := fun η z hz => by
    simp [B, sidePath, passingBump_eq_zero hr hz]
  set F : ℝ → ℝ → Fin n → ℝ → V := fun θ η j t =>
    (1 - θ) • Φ (u + η) j t + θ • pushedCurves e f i t₀ (B η) j t
  have hFv : ∀ θ η, IsVertical δ' (F θ η) := fun θ η j t ht => by
    show (1 - θ) • _ + θ • _ = _
    rw [hv (u + η) j t ht, hcross.isVertical_pushed (hBends η) j t ht, ← add_smul, sub_add_cancel,
      one_smul]
  have hF0 : ∀ θ, F θ 0 = f := fun θ => funext fun j => funext fun t => by
    have : pushedCurves e f i t₀ (B 0) j t = f j t := by
      rcases eq_or_ne j i with rfl | hj
      · simp [pushedCurves_self, B, sidePath]
      · rw [pushedCurves_of_ne _ hj]
    simp only [F, this, add_zero, ← add_smul, sub_add_cancel, one_smul, f]
  have hFs : ∀ j, ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => F q.1 q.2.1 j q.2.2 := fun j => by
    refine ((contDiff_const.sub contDiff_fst).smul ((hΦ.contDiff j).comp
      ((contDiff_const.add contDiff_snd.fst).prodMk contDiff_snd.snd))).add
      (contDiff_fst.smul ?_)
    rcases eq_or_ne j i with rfl | hj
    · simp only [pushedCurves_self]
      have hd : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.2 - t₀ := contDiff_snd.snd.sub contDiff_const
      exact ((hfs (.inl j)).comp contDiff_snd.snd).add ((hcross.contDiff_chart.comp
        (contDiff_point.comp ((hB.comp (contDiff_snd.fst.prodMk hd)).prodMk hd))).sub
        (hcross.contDiff_chart.comp (contDiff_point.comp
          ((Complex.ofRealCLM.contDiff.comp hd).prodMk hd))))
    · simp only [pushedCurves_of_ne _ hj]
      exact (hfs (.inl j)).comp contDiff_snd.snd
  have hFa : ∀ θ a η t, withLines h (F θ η) a t = (1 - θ) • withLines h (Φ (u + η)) a t +
      θ • withLines h (pushedCurves e f i t₀ (B η)) a t := fun θ a η t => by
    cases a with
    | inl j => rfl
    | inr j => simp [withLines, ← add_smul]
  have htrans : ∀ θ, Injective (fderiv ℝ (fun q : ℝ × ℝ × ℝ =>
      withLines h (F θ q.1) (.inl i) q.2.1 - withLines h (F θ q.1) l q.2.2) (0, t₀, t₁)) := by
    intro θ
    have hsm : ∀ a, ContDiff ℝ ∞ fun q : ℝ × ℝ => withLines h (F θ q.1) a q.2 := by
      rintro (j | j)
      · exact (hFs j).comp (f := fun q : ℝ × ℝ => (θ, q.1, q.2)) (by fun_prop)
      · refine contDiff_euclidean.2 fun m => ?_
        fin_cases m <;> simp [withLines] <;> fun_prop
    set g : ℝ × ℝ × ℝ → V := fun q =>
      withLines h (F θ q.1) (.inl i) q.2.1 - withLines h (F θ q.1) l q.2.2
    have hg : ContDiff ℝ ∞ g := ((hsm _).comp (contDiff_fst.prodMk contDiff_snd.fst)).sub
      ((hsm _).comp (contDiff_fst.prodMk contDiff_snd.snd))
    have hgd0 := (hg.differentiable (by simp) (0, t₀, t₁)).hasFDerivAt
    -- along the time
    have e1 : fderiv ℝ g (0, t₀, t₁) (1, 0, 0) = w := by
      have hpush : ∀ η, withLines h (pushedCurves e f i t₀ (B η)) (.inl i) t₀ =
          e ((s * η) • EuclideanSpace.single 1 (1 : ℝ)) := fun η => by
        show pushedCurves e f i t₀ (B η) i t₀ = _
        rw [hcross.pushed_near _ (by simpa using hr.le)]
        congr 1
        ext c
        fin_cases c <;> simp [B, sidePath, point,
          passingBump_eq_one hr (z := 0) (by simp; positivity)]
      have hfix : ∀ η, withLines h (pushedCurves e f i t₀ (B η)) l t₁ = withLines h f l t₁ :=
        fun η => by
          rcases l with j | j
          · rcases eq_or_ne j i with rfl | hj
            · refine hcross.pushed_of_far (hBends η) j (.inr (le_of_not_gt fun hlt => ?_))
              have h' := hcross.fst_eq (t₁ - t₀) (by linarith)
              have h'' := hcross.snd_eq 0 (by simpa using hr.le)
              rw [add_sub_cancel] at h'
              rw [add_zero] at h''
              have := (point_inj.1 (hcross.isPositiveEmbedding.1.injective
                (h'.symm.trans h''))).2
              exact hcross.ne.elim (fun h''' => h''' rfl) fun h''' => h''' (by linarith)
            · exact hcross.pushed_of_far (hBends η) j (.inl hj)
          · rfl
      have hl1 : HasDerivAt (fun η : ℝ => ((η, t₀, t₁) : ℝ × ℝ × ℝ)) (1, 0, 0) 0 :=
        (hasDerivAt_id 0).prodMk (hasDerivAt_const _ _)
      have hd1 := hgd0.comp_hasDerivAt (0 : ℝ) hl1
      have hk : HasDerivAt (fun η => withLines h (Φ (u + η)) (.inl i) t₀) (deriv gk u) 0 :=
        HasDerivAt.comp_const_add u 0 (f := gk)
          (by simpa using (hgd (.inl i) t₀).differentiableAt.hasDerivAt)
      have hl : HasDerivAt (fun η => withLines h (Φ (u + η)) l t₁) (deriv gl u) 0 :=
        HasDerivAt.comp_const_add u 0 (f := gl)
          (by simpa using (hgd l t₁).differentiableAt.hasDerivAt)
      have hp : HasDerivAt (fun η : ℝ => e ((s * η) • EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))
          w 0 := by
        have hlin := ((hasDerivAt_id (0 : ℝ)).const_mul s).smul_const
          (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
        have hp' := (hcross.contDiff_chart.differentiable (by simp) (0 : V)).hasFDerivAt
          |>.comp_hasDerivAt_of_eq
          (0 : ℝ) hlin (by simp)
        simp only [mul_one, map_smul, hew, smul_smul] at hp'
        rcases hs with rfl | rfl <;> simpa [comp_def] using hp'
      have hd2 : HasDerivAt (fun η => g (η, t₀, t₁))
          ((1 - θ) • (deriv gk u - deriv gl u) + θ • (w - 0)) 0 := by
        refine (((hk.sub hl).const_smul (1 - θ)).add
          ((hp.sub (hasDerivAt_const (0 : ℝ) (withLines h f l t₁))).const_smul
            θ)).congr_of_eventuallyEq
            (Eventually.of_forall fun η => ?_)
        simp only [g, hFa, hpush, hfix, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
        module
      rw [hd1.unique hd2, sub_zero, ← add_smul, sub_add_cancel, one_smul]
    have hd3 : ∀ a b t, fderiv ℝ (fun q : ℝ × ℝ => withLines h (F θ q.1) a q.2) (0, t) (0, b) =
        b • deriv (withLines h f a) t := fun a b t => by
      rw [show ((0 : ℝ), b) = b • ((0 : ℝ), (1 : ℝ)) by simp, map_smul]
      congr 1
      have hd := ((hsm a).differentiable (by simp) (0, t)).hasFDerivAt.comp_hasDerivAt t
        (f := fun t : ℝ => ((0, t) : ℝ × ℝ)) ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id t))
      have e := hd.deriv.symm
      simp only [comp_def, hF0] at e
      exact e
    have hgsplit : ∀ q : ℝ × ℝ × ℝ, fderiv ℝ g (0, t₀, t₁) q =
        q.1 • w + q.2.1 • deriv (withLines h f (.inl i)) t₀
          - q.2.2 • deriv (withLines h f l) t₁ := by
      rintro ⟨x, y, z⟩
      have hd : HasFDerivAt g _ (0, t₀, t₁) :=
        (((hsm (.inl i)).differentiable (by simp) (0, t₀)).hasFDerivAt.comp
          (f := fun z : ℝ × ℝ × ℝ => (z.1, z.2.1)) (0, t₀, t₁)
          ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), t₀, t₁))).prodMk
            (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), t₀, t₁))).fst)).sub
        (((hsm l).differentiable (by simp) (0, t₁)).hasFDerivAt.comp
          (f := fun z : ℝ × ℝ × ℝ => (z.1, z.2.2)) (0, t₀, t₁)
          ((hasFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), t₀, t₁))).prodMk
            (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), t₀, t₁))).snd))
      have h2 : fderiv ℝ g (0, t₀, t₁) (0, y, z) =
          y • deriv (withLines h f (.inl i)) t₀ - z • deriv (withLines h f l) t₁ := by
        rw [hd.fderiv]
        simp only [sub_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
          ContinuousLinearMap.coe_snd']
        rw [hd3, hd3]
      rw [show ((x, y, z) : ℝ × ℝ × ℝ) = x • (1, 0, 0) + (0, y, z) by simp, map_add, map_smul, e1,
        h2]
      simp
      module
    intro a b hab
    rw [hgsplit, hgsplit] at hab
    exact hind hab
  have hev := eventually_isTangleCurves (h := h) hFs hδ' hFv (k := .inl i) (l := l)
    (fun θ _ j t ht => by rw [hF0]; exact hcross.deriv_ne_zero j t ht)
    (fun θ _ j t ht => by rw [hF0]; exact hcross.mem_slab j t ht)
    (fun θ _ a b x hx y hy e' => by rw [hF0] at e'; exact hcross.double a b x hx y hy e')
    (fun θ => by rw [hF0]; exact hmeet) (fun θ _ => htrans θ)
  have hpos : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ θ ∈ Icc (0 : ℝ) 1, IsTangleCurves h (F θ η) :=
    hev.filter_mono (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
  have hneg : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ θ ∈ Icc (0 : ℝ) 1, IsTangleCurves h (F θ (-η)) := by
    have ht : Tendsto (fun η : ℝ => -η) (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto' 0 0 (by simp)).mono_left
          nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun x hx => neg_ne_zero.2 (ne_of_gt hx)⟩
    exact ht.eventually hev
  filter_upwards [hpos, hneg, Ioc_mem_nhdsGT hr] with η hp hn hη γ γ' hγ hγ'
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hT : ∀ η', (∀ θ ∈ Icc (0 : ℝ) 1, IsTangleCurves h (F θ η')) → ∀ γ : SlabTangle n h,
      γ.toFun = Φ (u + η') → ∃ δ₁ : SlabTangle n h,
        δ₁.toFun = pushedCurves e f i t₀ (sidePath hr (s * η')) ∧ IsCongruent 1 γ δ₁ :=
    fun η' hF γ hγ => by
      have hT1 : IsTangleCurves h (pushedCurves e f i t₀ (B η')) := by
        have := hF 1 h1
        rwa [show F 1 η' = pushedCurves e f i t₀ (B η') from
          funext fun j => funext fun t => by simp [F]] at this
      refine ⟨ofCurves hδ' (hcross.isVertical_pushed (hBends η')) hT1, rfl,
        .rel _ _ (.inr (joined_of_curves (Φ := fun θ => F θ η') hδ' (fun j =>
          (hFs j).comp (f := fun q : ℝ × ℝ => (q.1, η', q.2)) (by fun_prop))
          (fun θ _ => hFv θ η') hF (fun j t _ => by simp [F, hγ]) fun j t _ => by
            simp [F, f, ofCurves]))⟩
  obtain ⟨γm, hγm, c1⟩ := hT (-η) hn γ (by rw [hγ, sub_eq_add_neg])
  obtain ⟨γp, hγp, c2⟩ := hT η hp γ' hγ'
  refine c1.trans _ _ _ (.trans _ _ _ ?_ (.symm _ _ c2))
  rcases hs with rfl | rfl
  · exact .symm _ _ (hcross.isCongruent (σ := 1 * η) (σ' := 1 * -η)
      ⟨by linarith [hη.1], by linarith [hη.2]⟩ ⟨by linarith [hη.2], by linarith [hη.1]⟩ hγp hγm)
  · exact hcross.isCongruent (σ := -1 * -η) (σ' := -1 * η)
      ⟨by linarith [hη.1], by linarith [hη.2]⟩ ⟨by linarith [hη.2], by linarith [hη.1]⟩ hγm hγp

/-- A generic motion joins congruent tangles. -/
theorem isCongruent_of_isGenericFamily
    (hG : IsGenericFamily fun (a : Fin n ⊕ Fin h) (q : ℝ × ℝ) => withLines h (Φ q.1) a q.2)
    {a b : ℝ} (hab : a ≤ b) (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    {γ γ' : SlabTangle n h} (hγ : γ.toFun = Φ a) (hγ' : γ'.toFun = Φ b) : IsCongruent 1 γ γ' := by
  classical
  set G := fun (a : Fin n ⊕ Fin h) (q : ℝ × ℝ) => withLines h (Φ q.1) a q.2
  set T : Finset ℝ := (hG.finite.image Prod.fst).toFinset
  have hT : ∀ {u}, u ∈ Icc (0 : ℝ) 1 → u ∉ T → IsTangleCurves h (Φ u) := fun {u} hu hn =>
    hΦ.isTangleCurves_of_noMeeting hG hu fun e he e' => hn (by
      exact (Finite.mem_toFinset _).2 ⟨e, he, e'⟩)
  have hTan : ∀ {u} {γ : SlabTangle n h}, u ∈ Icc (0 : ℝ) 1 → γ.toFun = Φ u → u ∉ T :=
    fun {u γ} hu hγ hm => by
      obtain ⟨e, ⟨-, hs, ht, hne, he⟩, rfl⟩ := (Finite.mem_toFinset _).1 hm
      have h' := (isTangleCurves γ).injective e.2.1.1 e.2.2.1 _ hs _ ht (by rw [hγ]; exact he)
      exact hne (Prod.ext h'.1 h'.2)
  suffices key : ∀ m a b, a ≤ b → a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      (T.filter fun x => x ∈ Icc a b).card ≤ m → ∀ γ γ' : SlabTangle n h, γ.toFun = Φ a →
      γ'.toFun = Φ b → IsCongruent 1 γ γ' from key _ a b hab ha hb le_rfl γ γ' hγ hγ'
  intro m
  induction m with
  | zero =>
    intro a b hab ha hb hcard γ γ' hγ hγ'
    have hno : ∀ x ∈ Icc a b, x ∉ T := fun x hx hm =>
      Finset.eq_empty_iff_forall_notMem.1 (Finset.card_eq_zero.1 (Nat.le_zero.1 hcard)) x
        (Finset.mem_filter.2 ⟨hm, hx⟩)
    have hm : ∀ u ∈ Icc (0 : ℝ) 1, a + u * (b - a) ∈ Icc a b := fun u hu =>
      ⟨le_add_of_nonneg_right (mul_nonneg hu.1 (sub_nonneg.2 hab)), by nlinarith [hu.2]⟩
    exact .rel _ _ (.inr (joined_of_curves (Φ := fun u => Φ (a + u * (b - a))) hΦ.pos
      (fun i => (hΦ.contDiff i).comp (f := fun q : ℝ × ℝ => (a + q.1 * (b - a), q.2)) (by fun_prop))
      (fun u _ => hΦ.vertical _)
      (fun u hu => hT ⟨ha.1.trans (hm u hu).1, (hm u hu).2.trans hb.2⟩ (hno _ (hm u hu)))
      (fun i t _ => by simp [hγ]) fun i t _ => by simp [hγ']))
  | succ m ih =>
    intro a b hab ha hb hcard γ γ' hγ hγ'
    by_cases hex : ∃ e ∈ T, e ∈ Icc a b
    swap
    · exact ih a b hab ha hb (by
        rw [Finset.filter_false_of_mem fun x hx hx' => hex ⟨x, hx, hx'⟩]; simp) γ γ' hγ hγ'
    obtain ⟨u, huT, huab⟩ := hex
    have hau : a < u := huab.1.lt_of_ne fun e => hTan ha hγ (e ▸ huT)
    have hub : u < b := huab.2.lt_of_ne fun e => hTan hb hγ' (e ▸ huT)
    obtain ⟨⟨u', ⟨x, s⟩, ⟨y, t⟩⟩, he, rfl⟩ := (Finite.mem_toFinset _).1 huT
    obtain ⟨i, l, t₀, t₁, he'⟩ : ∃ (i : Fin n) (l : Fin n ⊕ Fin h) (t₀ t₁ : ℝ),
        (u', (Sum.inl i, t₀), (l, t₁)) ∈ Canon.meetings G := by
      rcases x with i | j
      · exact ⟨i, y, s, t, he⟩
      rcases y with i | j'
      · obtain ⟨hu, hs, ht, hne, e'⟩ := he
        exact ⟨i, .inr j, t, s, hu, ht, hs, hne.symm, e'.symm⟩
      obtain ⟨hu, hs, ht, hne, e'⟩ := he
      have h0 := congrArg (fun v : V => v 0) e'
      have h2 := congrArg (fun v : V => v 2) e'
      simp [G, withLines] at h0 h2
      exact absurd (by rw [Fin.ext h0, h2] : ((Sum.inr j : Fin n ⊕ Fin h), s) = (Sum.inr j', t)) hne
    have hev := hΦ.eventually_isCongruent hG he'
    have hsmall : ∀ᶠ η in 𝓝[>] (0 : ℝ), a < u' - η ∧ u' + η < b ∧
        ∀ x ∈ T, |x - u'| ≤ η → x = u' := by
      have h3 : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ x ∈ T, |x - u'| ≤ η → x = u' := by
        refine (eventually_all_finset T).2 fun x _ => ?_
        rcases eq_or_ne x u' with rfl | hx
        · exact Eventually.of_forall fun _ _ => rfl
        · filter_upwards [eventually_lt_nhds (abs_pos.2 (sub_ne_zero.2 hx))] with η hη h'
          linarith
      have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), η < u' - a := eventually_lt_nhds (by linarith)
      have h2 : ∀ᶠ η in 𝓝 (0 : ℝ), η < b - u' := eventually_lt_nhds (by linarith)
      filter_upwards [(h1.and (h2.and h3)).filter_mono nhdsWithin_le_nhds] with η ⟨q1, q2, q3⟩
      exact ⟨by linarith, by linarith, q3⟩
    obtain ⟨η, ⟨hcong, h1, h2, h3⟩, (hη : 0 < η)⟩ :=
      ((hev.and hsmall).and self_mem_nhdsWithin).exists
    have hm : u' - η ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [hb.2]⟩
    have hp : u' + η ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith [hb.2]⟩
    have hnm : u' - η ∉ T := fun hm' => by
      have := h3 _ hm' (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hη]); linarith
    have hnp : u' + η ∉ T := fun hp' => by
      have := h3 _ hp' (by rw [add_sub_cancel_left, abs_of_pos hη]); linarith
    set γm := ofCurves hΦ.pos (hΦ.vertical _) (hT hm hnm)
    set γp := ofCurves hΦ.pos (hΦ.vertical _) (hT hp hnp)
    have hlt : ∀ c d, a ≤ c → d ≤ b → u' ∉ Icc c d →
        (T.filter fun x => x ∈ Icc c d).card ≤ m := fun c d hc hd hu' => by
      have hsub : (T.filter fun x => x ∈ Icc c d) ⊂ (T.filter fun x => x ∈ Icc a b) :=
        (Finset.ssubset_iff_of_subset (Finset.monotone_filter_right _ fun x _ hx =>
          ⟨hc.trans hx.1, hx.2.trans hd⟩)).2 ⟨u', Finset.mem_filter.2 ⟨huT, huab⟩,
            fun hm' => hu' (Finset.mem_filter.1 hm').2⟩
      have := Finset.card_lt_card hsub
      omega
    exact .trans _ _ _
      (ih a (u' - η) h1.le ha hm (hlt _ _ le_rfl (by linarith) fun h => by linarith [h.2])
        γ γm hγ rfl)
      (.trans _ _ _ (hcong γm γp rfl rfl)
        (ih (u' + η) b h2.le hp hb (hlt _ _ (by linarith) le_rfl fun h => by linarith [h.1])
          γp γ' rfl hγ'))

end IsMovingCurves

/-- All tangles are congruent modulo box moves of weight one. -/
theorem isCongruent_one (γ γ' : SlabTangle n h) : IsCongruent 1 γ γ' := by
  obtain ⟨δ₁, hδ₁, hv₁⟩ := γ.vertical
  obtain ⟨δ₂, hδ₂, hv₂⟩ := γ'.vertical
  set δ := min (min δ₁ δ₂) (1 / 2)
  have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (by norm_num)
  have hv : IsVertical δ γ.toFun ∧ IsVertical δ γ'.toFun := by
    have e1 : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
    have e2 : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
    exact ⟨fun i t ht => hv₁ i t (ht.imp (fun h => by linarith) fun h => by linarith),
      fun i t ht => hv₂ i t (ht.imp (fun h => by linarith) fun h => by linarith)⟩
  -- the straight-line homotopy
  set S : Fin n ⊕ Fin h → ℝ × ℝ → V := fun a q =>
    (1 - q.1) • γ.component a q.2 + q.1 • γ'.component a q.2
  have hS : ∀ a, ContDiff ℝ ∞ (S a) := fun a =>
    ((contDiff_const.sub contDiff_fst).smul ((γ.contDiff_component a).comp contDiff_snd)).add
      (contDiff_fst.smul ((γ'.contDiff_component a).comp contDiff_snd))
  set φ : ℝ → ℝ := fun t => expNegInvGlue (t - δ / 2) * expNegInvGlue (1 - δ / 2 - t)
  set χ : Fin n ⊕ Fin h → ℝ × ℝ → ℝ :=
    Sum.elim (fun _ q => q.1 * (1 - q.1) * φ q.2) fun _ _ => 0
  have hχ : ∀ a, ContDiff ℝ ∞ (χ a) := by
    rintro (i | j)
    · exact (contDiff_fst.mul (contDiff_const.sub contDiff_fst)).mul
        (((expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).mul
          (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))).comp contDiff_snd)
    · exact contDiff_const
  have hzero : ∀ a q, χ a q = 0 → q.1 = 0 ∨ q.1 = 1 ∨
      (∃ j, a = Sum.inr j) ∨ (q.2 ≤ δ / 2 ∨ 1 - δ / 2 ≤ q.2) := by
    rintro (i | j) q h0
    · simp only [χ, φ, Sum.elim_inl, mul_eq_zero, sub_eq_zero, expNegInvGlue.zero_iff_nonpos] at h0
      rcases h0 with (h0 | h0) | h0 | h0
      · exact .inl h0
      · exact .inr (.inl h0.symm)
      · exact .inr (.inr (.inr (.inl (by linarith))))
      · exact .inr (.inr (.inr (.inr (by linarith))))
    · exact .inr (.inr (.inl ⟨j, rfl⟩))
  have hSend : ∀ a q, (∃ j, a = Sum.inr j) ∨ (q.2 < δ ∨ 1 - δ < q.2) →
      S a q = γ.component a q.2 := by
    rintro a q hq
    have : γ'.component a q.2 = γ.component a q.2 := by
      rcases hq with ⟨j, rfl⟩ | hq
      · rfl
      · cases a with
        | inl i => exact (hv.2 i q.2 hq).trans (hv.1 i q.2 hq).symm
        | inr j => rfl
    simp only [S, this, ← add_smul, sub_add_cancel, one_smul]
  have hderiv : ∀ a (q : ℝ × ℝ), fderiv ℝ (S a) q (0, 1) =
      (1 - q.1) • deriv (γ.component a) q.2 + q.1 • deriv (γ'.component a) q.2 := fun a q => by
    have h1 := ((hS a).differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.2
      (f := fun t : ℝ => ((q.1, t) : ℝ × ℝ)) ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))
    exact h1.unique
      ((((γ.contDiff_component a).differentiable (by simp) _).hasDerivAt.const_smul (1 - q.1)).add
        (((γ'.contDiff_component a).differentiable (by simp) _).hasDerivAt.const_smul q.1))
  have himm : ∀ a, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, χ a q = 0 →
      fderiv ℝ (S a) q (0, 1) ≠ 0 := fun a q hq h0 => by
    rw [hderiv]
    rcases hzero a q h0 with h1 | h1 | h1
    · simpa [h1] using γ.deriv_component_ne_zero a hq.2
    · simpa [h1] using γ'.deriv_component_ne_zero a hq.2
    · have he : γ'.component a =ᶠ[𝓝 q.2] γ.component a := by
        rcases h1 with ⟨j, rfl⟩ | h1
        · exact Eventually.of_forall fun _ => rfl
        have : ∀ᶠ t in 𝓝 q.2, t < δ ∨ 1 - δ < t := by
          rcases h1 with h1 | h1
          · exact (eventually_lt_nhds (show q.2 < δ by linarith)).mono fun t ht => .inl ht
          · exact (eventually_gt_nhds (show 1 - δ < q.2 by linarith)).mono fun t ht => .inr ht
        filter_upwards [this] with t ht
        cases a with
        | inl i => exact (hv.2 i t ht).trans (hv.1 i t ht).symm
        | inr j => rfl
      rw [he.deriv_eq, ← add_smul, sub_add_cancel, one_smul]
      exact γ.deriv_component_ne_zero a hq.2
  have hinj : ∀ a b, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      χ a (u, t) = 0 → χ b (u, t') = 0 → S a (u, t) = S b (u, t') → a = b ∧ t = t' := by
    intro a b u hu t ht t' ht' ha hb e
    rcases hzero a _ ha with h1 | h1 | h1
    · obtain rfl : u = 0 := h1
      exact γ.component_injective ht ht' (by simpa [S] using e)
    · obtain rfl : u = 1 := h1
      exact γ'.component_injective ht ht' (by simpa [S] using e)
    rcases hzero b _ hb with h2 | h2 | h2
    · obtain rfl : u = 0 := h2
      exact γ.component_injective ht ht' (by simpa [S] using e)
    · obtain rfl : u = 1 := h2
      exact γ'.component_injective ht ht' (by simpa [S] using e)
    have e1 : (∃ j, a = Sum.inr j) ∨ (t < δ ∨ 1 - δ < t) :=
      h1.imp_right fun h => h.imp (fun h => by linarith) fun h => by linarith
    have e2 : (∃ j, b = Sum.inr j) ∨ (t' < δ ∨ 1 - δ < t') :=
      h2.imp_right fun h => h.imp (fun h => by linarith) fun h => by linarith
    rw [hSend a (u, t) e1, hSend b (u, t') e2] at e
    exact γ.component_injective ht ht' e
  obtain ⟨ε, hε, hmargin⟩ : ∃ ε > 0, ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (δ / 2) (1 - δ / 2),
      S (.inl i) (u, t) 2 ∈ Icc ε (1 - ε) := by
    have hone : ∀ i, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (δ / 2) (1 - δ / 2),
        S (.inl i) p 2 ∈ Ioo ε (1 - ε) := fun i => by
      refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
        (P := fun ε p => S (.inl i) p 2 ∈ Ioo ε (1 - ε)) fun p hp => ?_
      have hc : Continuous fun z : ℝ × ℝ × ℝ => S (.inl i) z.2 2 :=
        (EuclideanSpace.proj (2 : Fin 3) (𝕜 := ℝ)).continuous.comp
          ((hS _).continuous.comp continuous_snd)
      have hmem : S (.inl i) p 2 ∈ Ioo (0 : ℝ) 1 := by
        have hin : p.2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩
        have := convex_Ioo (0 : ℝ) 1 (γ.mem_slab i p.2 hin) (γ'.mem_slab i p.2 hin)
          (sub_nonneg.2 hp.1.2) hp.1.1 (sub_add_cancel _ _)
        simpa [S, component] using this
      refine (continuous_fst.continuousAt.eventually_lt hc.continuousAt hmem.1).and
        (hc.continuousAt.eventually_lt (continuous_const.sub continuous_fst).continuousAt ?_)
      simpa using hmem.2
    obtain ⟨ε, hε', hε⟩ := (((eventually_all.2 hone).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨ε, hε, fun i u hu t ht => Ioo_subset_Icc_self (hε' i (u, t) ⟨hu, ht⟩)⟩
  obtain ⟨G, hG, hGeq, hGnear, hgen⟩ := exists_isGenericFamily hS hχ himm hinj hε
  set Φ : ℝ → Fin n → ℝ → V := fun u i t => G (.inl i) (u, t)
  have hflat : ∀ q : ℝ × ℝ, q.2 ≤ δ / 2 ∨ 1 - δ / 2 ≤ q.2 → φ q.2 = 0 := fun q hq => by
    rcases hq with hq | hq
    · simp [φ, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 hq)]
    · simp [φ, expNegInvGlue.zero_of_nonpos (show 1 - δ / 2 - q.2 ≤ 0 by linarith)]
  have hΦ : IsMovingCurves (δ / 2) Φ := by
    refine ⟨by positivity, fun i => hG _, fun u i t ht => ?_, fun u hu i t ht => ?_⟩
    · have ht' : t < δ ∨ 1 - δ < t := ht.imp (fun h => by linarith) fun h => by linarith
      show G _ _ = _
      rw [hGeq _ _ (by simp [χ, hflat (u, t) (ht.imp le_of_lt le_of_lt)]), hSend _ _ (.inr ht')]
      exact hv.1 i t ht'
    · by_cases hend : t ≤ δ / 2 ∨ 1 - δ / 2 ≤ t
      · have ht' : t < δ ∨ 1 - δ < t := hend.imp (fun h => by linarith) fun h => by linarith
        show G _ _ 2 ∈ _
        rw [hGeq _ _ (by simp [χ, hflat (u, t) hend]), hSend _ _ (.inr ht'),
          show γ.component (.inl i) t = _ from hv.1 i t ht']
        simpa using ht
      · push Not at hend
        have h1 := hmargin i u hu t ⟨hend.1.le, hend.2.le⟩
        have h2 : |G (.inl i) (u, t) 2 - S (.inl i) (u, t) 2| < ε :=
          (PiLp.norm_apply_le (G (.inl i) (u, t) - S (.inl i) (u, t)) 2).trans_lt
            (hGnear (.inl i) (u, t) ⟨hu, Ioo_subset_Icc_self ht⟩)
        obtain ⟨h3, h4⟩ := abs_lt.1 h2
        exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hfam : (fun (a : Fin n ⊕ Fin h) (q : ℝ × ℝ) => withLines h (Φ q.1) a q.2) = G := by
    funext a q
    cases a with
    | inl i => rfl
    | inr j =>
      rw [hGeq _ _ (by simp [χ]), hSend _ _ (.inl ⟨j, rfl⟩)]
      rfl
  have hends : Φ 0 = γ.toFun ∧ Φ 1 = γ'.toFun := by
    constructor <;> funext i t <;>
      · show G _ _ = _
        rw [hGeq _ _ (by simp [χ])]
        simp [S, component]
  exact hΦ.isCongruent_of_isGenericFamily (hfam ▸ hgen) zero_le_one (by simp) (by simp)
    hends.1.symm hends.2.symm

end Canon.SlabTangle
