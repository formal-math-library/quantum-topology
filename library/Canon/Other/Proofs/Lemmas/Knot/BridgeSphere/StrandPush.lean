import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.OvertakeTools
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.SpherePatch
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.StrandPatch
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.ChartConj

/-!
# A finger along a strand

A displacement along the axis of the chart of a strand moves the sphere to a raised graph and the
knot along itself. Outside the column nothing changes.

## Main definitions

* `Canon.BridgeSphere.fingerFun`: the height on the moved patch.
* `Canon.BridgeSphere.IsStrandPush`: the moved position.

## Main statements

* `Canon.BridgeSphere.IsStrandChart.exists_push`: the finger of a given displacement.
* `Canon.BridgeSphere.IsStrandPush.sphereCritical_eq`, `Canon.BridgeSphere.IsStrandPush.isPosition`.
-/

noncomputable section

open scoped ContDiff Topology RealInnerProductSpace
open Set Filter Function

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

private abbrev pr (i : Fin 3) : E →L[ℝ] ℝ := EuclideanSpace.proj i

private abbrev axisPt (s : ℝ) : E := !₂[0, 0, s]

/-- The directed height on the patch after the displacement `d`. -/
def fingerFun (M : Knot) (φ : AmbientIsotopy) (t ε μ : ℝ) (P d : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ :=
  strandHeight M φ t ε (P y + d y) + μ * y.1

/-- The position `φ'` is `φ` pushed along a strand by `d`: unchanged off the column of radius `r`,
which it maps to itself, with the patch raised by `d` and the strand reparametrised by `Λ`. -/
structure IsStrandPush (M : Knot) (φ : AmbientIsotopy) (t ε m δ ρ r : ℝ) (Φ : E → E)
    (P d : ℝ × ℝ → ℝ) (φ' : AmbientIsotopy) (Λ : ℝ → ℝ) : Prop where
  radius_pos : 0 < r
  radius_lt : r < ρ
  shift_mem : ∀ y : ℝ × ℝ, ‖y‖ ≤ ρ → P y + d y ∈ Icc (-δ) (m + δ)
  eq_off : ∀ x, φ.toFun 1 x ∉ Φ '' strandColumn (-(2 * δ)) (m + 2 * δ) r →
    φ'.toFun 1 x = φ.toFun 1 x
  mapsTo : ∀ p ∈ strandColumn (-(2 * δ)) (m + 2 * δ) r,
    ∃ q ∈ strandColumn (-(2 * δ)) (m + 2 * δ) r, φ'.toFun 1 (φ.invFun 1 (Φ p)) = Φ q
  patch : ∀ y, ‖y‖ ≤ ρ → φ'.toFun 1 (strandPatch φ Φ P y) = Φ !₂[y.1, y.2, P y + d y]
  smooth : ContDiff ℝ ∞ Λ
  deriv_pos : ∀ s, 0 < deriv Λ s
  apply_zero : Λ 0 = d 0
  axis : ∀ s ∈ Icc (-(3 * δ)) (m + 3 * δ),
    φ'.toFun 1 (M.curve (t + ε * s)) = φ.toFun 1 (M.curve (t + ε * Λ s))

variable {M : Knot} {φ φ' : AmbientIsotopy} {c t ε m δ ρ r μ α : ℝ} {Φ : E → E} {W : Set E}
  {P d : ℝ × ℝ → ℝ} {Λ : ℝ → ℝ}

/-- The shift of the coordinates along a strand by the displacement `d`, carried into space. -/
theorem IsStrandChart.exists_push (hs : IsStrandChart M φ c t ε m δ ρ μ α Φ W P) (hr0 : 0 < r)
    (hr : r < ρ) (hd : ContDiff ℝ ∞ d) (hdr : tsupport d ⊆ Metric.closedBall 0 r)
    (hwin : ∀ y, ‖y‖ ≤ r → P y + d y ∈ Icc (-δ) (m + δ)) :
    ∃ φ' Λ, IsStrandPush M φ t ε m δ ρ r Φ P d φ' Λ := by
  have hδ := hs.margin
  have hm := hs.pos
  set S := strandColumn (-(2 * δ)) (m + 2 * δ) r
  have hd0 : ∀ y, r < ‖y‖ → d y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy.not_ge (mem_closedBall_zero_iff.1 (hdr h))
  have hdc : HasCompactSupport d :=
    (isCompact_closedBall (0 : ℝ × ℝ) r).of_isClosed_subset (isClosed_tsupport d) hdr
  have hshift : ∀ y : ℝ × ℝ, ‖y‖ ≤ ρ →
      P y ∈ Icc (-δ) (m + δ) ∧ P y + d y ∈ Icc (-δ) (m + δ) := fun y hy => by
    have hP := abs_lt.1 (hs.graph_lt y hy)
    have h : P y ∈ Icc (-δ) (m + δ) := ⟨by linarith, by linarith⟩
    refine ⟨h, ?_⟩
    rcases le_or_gt ‖y‖ r with hyr | hyr
    · exact hwin y hyr
    · rwa [hd0 y hyr, add_zero]
  obtain ⟨ψ, hψfoot, hψfix, hψmove⟩ := exists_columnShift hd hdc
    (show -(2 * δ) < -δ by linarith) (show m + δ < m + 2 * δ by linarith)
  have hψ : ∀ v p, p ∉ S → ψ.toFun v p = p := fun v p hp => by
    refine hψfix v p ?_
    by_cases hf : ‖foot p‖ ≤ r
    · exact Or.inr fun h => hp ⟨hf, Ioo_subset_Icc_self h⟩
    · exact Or.inl (hd0 _ (not_le.1 hf))
  have hψS : ∀ v, ∀ p ∈ S, ψ.toFun v p ∈ S := fun v p hp => by_contra fun h => by
    rw [show ψ.toFun v p = p from ψ.injective_at v (hψ v _ h)] at h
    exact h hp
  have hψgraph : ∀ y : ℝ × ℝ, ‖y‖ ≤ ρ →
      ψ.toFun 1 (graphLift P y) = !₂[y.1, y.2, P y + d y] := fun y hy => by
    obtain ⟨hP, hPd⟩ := hshift y hy
    rw [hψmove 1 (graphLift P y) fun v hv => ?_]
    · ext i; fin_cases i <;> simp [graphLift]
    · rw [uIcc_of_le zero_le_one] at hv
      simp only [graphLift, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Prod.mk.eta]
      constructor
      · nlinarith [mul_nonneg hv.1 (sub_nonneg.2 hPd.1),
          mul_nonneg (sub_nonneg.2 hv.2) (sub_nonneg.2 hP.1)]
      · nlinarith [mul_nonneg hv.1 (sub_nonneg.2 hPd.2),
          mul_nonneg (sub_nonneg.2 hv.2) (sub_nonneg.2 hP.2)]
  have hψaxis : ∀ v s, ψ.toFun v (axisPt s) = axisPt (ψ.toFun v (axisPt s) 2) := fun v s => by
    obtain ⟨h0, h1⟩ := hψfoot v (axisPt s)
    ext i; fin_cases i <;> simp [h0, h1]
  obtain ⟨Ψ, hΨ, hΨo⟩ := exists_chartConj hs.isOpen hs.smooth hs.injOn hs.injective_fderiv ψ
    (isCompact_strandColumn _ _ r) (fun p hp => hs.column_subset ⟨hp.1.trans hr.le, hp.2⟩) hψ
  have htr : ∀ x, (φ.trans Ψ).toFun 1 x = Ψ.toFun 1 (φ.toFun 1 x) := fun x => rfl
  have haxc : ContDiff ℝ ∞ axisPt :=
    contDiff_euclidean.2 fun i => by fin_cases i <;> simp <;> fun_prop
  set Λ : ℝ → ℝ := fun s => ψ.toFun 1 (axisPt s) 2
  have hΛ : ContDiff ℝ ∞ Λ := (pr 2).contDiff.comp ((ψ.smooth_at 1).comp haxc)
  set Λ' : ℝ → ℝ := fun s => ψ.invFun 1 (axisPt s) 2
  have hΛ' : ContDiff ℝ ∞ Λ' := (pr 2).contDiff.comp ((ψ.smooth_inv_at 1).comp haxc)
  have hΛΛ : ∀ s, Λ' (Λ s) = s := fun s => by
    simp only [Λ, Λ']
    rw [← hψaxis, ψ.left_inv]
    simp
  have hΛne : ∀ s, deriv Λ s ≠ 0 := fun s e => by
    have h1 := ((hΛ'.differentiable (by simp) (Λ s)).hasDerivAt.comp s
      (hΛ.differentiable (by simp) s).hasDerivAt)
    rw [show Λ' ∘ Λ = id from funext hΛΛ, e, mul_zero] at h1
    exact zero_ne_one (h1.unique (hasDerivAt_id s))
  refine ⟨φ.trans Ψ, Λ, ⟨hr0, hr, fun y hy => (hshift y hy).2, fun x hx => by rw [htr, hΨo 1 _ hx],
    fun p hp => ⟨_, hψS 1 p hp, ?_⟩, fun y hy => ?_, hΛ, fun s => ?_, ?_, fun s hsI => ?_⟩⟩
  · rw [htr, φ.right_inv, hΨ 1 p (hs.column_subset ⟨hp.1.trans hr.le, hp.2⟩)]
  · rw [htr, toFun_strandPatch, hΨ 1 _ (hs.column_subset (hs.graphLift_mem hy)), hψgraph y hy]
  · refine pos_of_isPreconnected isPreconnected_univ
      (hΛ.continuous_deriv (by simp)).continuousOn (fun w _ => hΛne w)
      (mem_univ (m + 3 * δ)) (mem_univ s) ?_
    have he : Λ =ᶠ[𝓝 (m + 3 * δ)] id := by
      filter_upwards [Ioi_mem_nhds (show m + 2 * δ < m + 3 * δ by linarith)] with w hw
      simp only [Λ]
      rw [hψ 1 _ fun h => (not_lt.2 h.2.2) (by simpa using hw)]
      simp
    rw [he.deriv_eq, deriv_id]
    exact one_pos
  · have h := hψgraph 0 (by simpa using hs.radius.le)
    rw [show graphLift P 0 = axisPt 0 by simp [graphLift, hs.graph_zero]] at h
    simp [Λ, h, hs.graph_zero]
  · have hΛI : Λ s ∈ Icc (-(3 * δ)) (m + 3 * δ) := by
      by_cases h : axisPt s ∈ S
      · exact Icc_subset_Icc (by linarith) (by linarith) (hψS 1 _ h).2
      · simpa [Λ, hψ 1 _ h] using hsI
    rw [htr, ← (hs.axis s hsI).2, hΨ 1 _ (hs.axis s hsI).1, hψaxis]
    exact (hs.axis (Λ s) hΛI).2

namespace IsStrandPush

variable (hp : IsStrandPush M φ t ε m δ ρ r Φ P d φ' Λ)
  (hs : IsStrandChart M φ c t ε m δ ρ μ α Φ W P)

include hp

lemma column_subset {p : E} (h : p ∈ strandColumn (-(2 * δ)) (m + 2 * δ) r) :
    p ∈ strandColumn (-(2 * δ)) (m + 2 * δ) ρ :=
  ⟨h.1.trans hp.radius_lt.le, h.2⟩

include hs

lemma eventually_eq {x : E} (hx : φ.toFun 1 x ∉ Φ '' strandColumn (-(2 * δ)) (m + 2 * δ) r) :
    radialHeight φ' =ᶠ[𝓝 x] radialHeight φ := by
  filter_upwards [(φ.smooth_at 1).continuous.continuousAt.preimage_mem_nhds
    (((isCompact_strandColumn _ _ r).image_of_continuousOn (hs.smooth.continuousOn.mono
      fun p hpS => hs.column_subset (hp.column_subset hpS))).isClosed.isOpen_compl.mem_nhds hx)]
    with z hz
  simp [radialHeight, hp.eq_off z hz]

/-- In the column both heights are over `c` and negative. -/
lemma bounds {x : E} (hx : φ.toFun 1 x ∈ Φ '' strandColumn (-(2 * δ)) (m + 2 * δ) r) :
    c < directedHeight true φ x ∧ c < directedHeight true φ' x ∧
      directedHeight true φ' x < 0 := by
  obtain ⟨p, hpS, e⟩ := hx
  obtain ⟨q, hq, hpq⟩ := hp.mapsTo p hpS
  rw [show φ.invFun 1 (Φ p) = x by rw [e, φ.left_inv]] at hpq
  have hval : ∀ (ψ : AmbientIsotopy) q, q ∈ strandColumn (-(2 * δ)) (m + 2 * δ) r →
      ψ.toFun 1 x = Φ q → directedHeight true ψ x = strandHeight M φ t ε (q 2) + μ * q 0 :=
    fun ψ q hq e => by
      rw [directedHeight, radialHeight, e, sign, if_pos rfl, neg_one_mul,
        hs.height q (hs.column_subset (hp.column_subset hq))]
  rw [hval φ p hpS e.symm, hval φ' q hq hpq]
  exact ⟨(hs.window p (hp.column_subset hpS)).1, hs.window q (hp.column_subset hq)⟩

lemma eq_below {x : E} (hx : directedHeight true φ x ≤ c) :
    directedHeight true φ' x = directedHeight true φ x := by
  rw [directedHeight, directedHeight,
    (hp.eventually_eq hs fun h => (hp.bounds hs h).1.not_ge hx).eq_of_nhds]

lemma lt_above {x : E} (hx : c < directedHeight true φ x) : c < directedHeight true φ' x := by
  by_cases h : φ.toFun 1 x ∈ Φ '' strandColumn (-(2 * δ)) (m + 2 * δ) r
  · exact (hp.bounds hs h).2.1
  · rwa [directedHeight, (hp.eventually_eq hs h).eq_of_nhds]

lemma ne_zero {x : E} (hx : φ.toFun 1 x ≠ 0) : φ'.toFun 1 x ≠ 0 := fun e => by
  by_cases h : φ.toFun 1 x ∈ Φ '' strandColumn (-(2 * δ)) (m + 2 * δ) r
  · exact (hp.bounds hs h).2.2.ne (by simp [directedHeight, radialHeight, e])
  · exact hx ((hp.eq_off x h).symm.trans e)

lemma directedHeight_patch {y : ℝ × ℝ} (hy : ‖y‖ ≤ ρ) :
    directedHeight true φ' (strandPatch φ Φ P y) = fingerFun M φ t ε μ P d y := by
  have := hp.shift_mem y hy
  have := hs.margin
  have hq : (!₂[y.1, y.2, P y + d y] : E) ∈ W :=
    hs.column_subset ⟨by simpa [foot] using hy,
      ⟨by simp; linarith [(hp.shift_mem y hy).1], by simp; linarith [(hp.shift_mem y hy).2]⟩⟩
  rw [directedHeight, radialHeight, hp.patch y hy, sign, if_pos rfl, neg_one_mul,
    hs.height _ hq]
  simp [fingerFun]

lemma patch_critical {y : ℝ × ℝ} (hy : ‖y‖ ≤ r) :
    (fderiv ℝ (fingerFun M φ t ε μ P d) y = 0 ↔
      strandPatch φ Φ P y ∈ sphereCritical (radialHeight φ')) ∧
      ((∀ u, (∀ w, fderiv ℝ (fderiv ℝ (fingerFun M φ t ε μ P d)) y u w = 0) → u = 0) →
        fderiv ℝ (fingerFun M φ t ε μ P d) y = 0 → ∀ s v, sphereChart s v = strandPatch φ Φ P y →
          ∀ u, (∀ w, fderiv ℝ (fderiv ℝ (radialHeight φ' ∘ sphereChart s)) v u w = 0) → u = 0) := by
  have hball : ∀ᶠ z in 𝓝 y, ‖z‖ ≤ ρ :=
    (continuous_norm.continuousAt.eventually (gt_mem_nhds (hy.trans_lt hp.radius_lt))).mono
      fun z hz => hz.le
  have hj := hs.strandPatch_immersion (hy.trans hp.radius_lt.le)
  obtain ⟨h1, h2⟩ := BridgeSphere.patch_critical (contDiff_directedHeight true φ')
    (hj.1.of_le (by norm_cast)) (hball.mono fun z hz => hs.norm_strandPatch hz) hj.2
    (hball.mono fun z hz => hp.directedHeight_patch hs hz)
  refine ⟨by rw [h1, sphereCritical_directedHeight], fun hn h0 s v hv u hu => h2 hn h0 s v hv u
    fun w => ?_⟩
  rw [show directedHeight true φ' ∘ sphereChart s = -(radialHeight φ' ∘ sphereChart s) by
      funext z; simp [directedHeight, sign],
    show fderiv ℝ (-(radialHeight φ' ∘ sphereChart s)) =
      -fderiv ℝ (radialHeight φ' ∘ sphereChart s) from funext fun z => fderiv_neg, fderiv_neg]
  simp [hu w]

lemma notMem_column_of_critical {x : E} (hx : x ∈ sphereCritical (radialHeight φ)) :
    φ.toFun 1 x ∉ Φ '' strandColumn (-(2 * δ)) (m + 2 * δ) r := by
  rintro ⟨p, hpS, e⟩
  exact hs.regular p (hp.column_subset hpS) (by rw [e, φ.left_inv]; exact hx)

/-- The critical points are the old ones and those of the finger. -/
theorem sphereCritical_eq {y₀ y₁ : ℝ × ℝ} (hy₀ : ‖y₀‖ ≤ r) (hy₁ : ‖y₁‖ ≤ r)
    (hF : ∀ y, ‖y‖ ≤ r → (fderiv ℝ (fingerFun M φ t ε μ P d) y = 0 ↔ y = y₀ ∨ y = y₁)) :
    sphereCritical (radialHeight φ') =
      sphereCritical (radialHeight φ) ∪ {strandPatch φ Φ P y₁, strandPatch φ Φ P y₀} := by
  have hd : ∀ ψ : AmbientIsotopy, Differentiable ℝ (radialHeight ψ) := fun ψ =>
    (contDiff_radialHeight ψ).differentiable (by simp)
  ext x
  constructor
  · intro hx
    have hx1 := norm_of_mem_sphereCritical hx
    by_cases h : φ.toFun 1 x ∈ Φ '' strandColumn (-(2 * δ)) (m + 2 * δ) r
    · obtain ⟨y, hy, rfl⟩ := hs.exists_strandPatch_eq hp.radius_lt.le hx1 h
      rcases (hF y hy).1 ((hp.patch_critical hs hy).1.2 hx) with rfl | rfl <;> simp
    · refine Or.inl ?_
      rw [mem_sphereCritical_iff (hd φ), ← (hp.eventually_eq hs h).fderiv_eq]
      exact (mem_sphereCritical_iff (hd φ')).1 hx
  · rintro (hx | rfl | rfl)
    · rw [mem_sphereCritical_iff (hd φ'),
        (hp.eventually_eq hs (hp.notMem_column_of_critical hs hx)).fderiv_eq]
      exact (mem_sphereCritical_iff (hd φ)).1 hx
    · exact (hp.patch_critical hs hy₁).1.1 ((hF y₁ hy₁).2 (Or.inr rfl))
    · exact (hp.patch_critical hs hy₀).1.1 ((hF y₀ hy₀).2 (Or.inl rfl))

/-- Near every parameter the knot is moved along itself. -/
theorem exists_reparam (u : ℝ) : ∃ θ : ℝ → ℝ, ContDiffAt ℝ ∞ θ u ∧ deriv θ u ≠ 0 ∧
    ∀ᶠ w in 𝓝 u, φ'.toFun 1 (M.curve w) = φ.toFun 1 (M.curve (θ w)) := by
  have hδ := hs.margin
  have hε := hs.sign_sq
  have hε0 : ε ≠ 0 := left_ne_zero_of_mul_eq_one hε
  by_cases hm : φ.toFun 1 (M.curve u) ∈ Φ '' strandColumn (-(2 * δ)) (m + 2 * δ) r
  swap
  · refine ⟨id, contDiffAt_id, by simp, ?_⟩
    filter_upwards [((φ.smooth_at 1).continuous.comp
      M.contDiff_curve.continuous).continuousAt.preimage_mem_nhds
        (((isCompact_strandColumn _ _ r).image_of_continuousOn (hs.smooth.continuousOn.mono
          fun p hpS => hs.column_subset (hp.column_subset hpS))).isClosed.isOpen_compl.mem_nhds hm)]
      with w hw
    exact hp.eq_off _ hw
  obtain ⟨p, hpS, e⟩ := hm
  have hp0 : foot p = 0 :=
    hs.knot p (hp.column_subset hpS) ⟨u, by rw [e, φ.left_inv]⟩
  have hpa : p = axisPt (p 2) := by
    simp [foot] at hp0
    ext i; fin_cases i <;> simp [hp0]
  have hp2 : p 2 ∈ Icc (-(3 * δ)) (m + 3 * δ) :=
    ⟨by linarith [hpS.2.1], by linarith [hpS.2.2]⟩
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq).1
    (M.coe_eq_of_curve_eq (s := t + ε * p 2) (t := u) (φ.injective_at 1 (by
      rw [← (hs.axis _ hp2).2]; exact (congrArg Φ hpa).symm.trans e))))
  simp only [zsmul_eq_mul, mul_one] at hk
  set L : ℝ → ℝ := fun w => ε * (w - k - t) with hL
  have hLu : L u = p 2 := by rw [hL]; simp only; linear_combination -ε * hk + p 2 * hε
  have hLd : HasDerivAt L ε u :=
    ((((hasDerivAt_id' u).sub_const (k : ℝ)).sub_const t).const_mul ε).congr_deriv (by simp)
  have hθd : HasDerivAt (fun w => t + ε * Λ (L w)) (ε * (deriv Λ (L u) * ε)) u :=
    ((((hp.smooth.differentiable (by simp) (L u)).hasDerivAt).comp u hLd).const_mul ε).const_add t
  refine ⟨fun w => t + ε * Λ (L w),
    contDiffAt_const.add (contDiffAt_const.mul (hp.smooth.contDiffAt.comp u
      (by simp only [hL]; fun_prop))), ?_, ?_⟩
  · rw [hθd.deriv]
    exact mul_ne_zero hε0 (mul_ne_zero (hp.deriv_pos _).ne' hε0)
  · filter_upwards [hLd.continuousAt.preimage_mem_nhds (Ioo_mem_nhds
      (show -(3 * δ) < L u by rw [hLu]; linarith [hpS.2.1])
      (show L u < m + 3 * δ by rw [hLu]; linarith [hpS.2.2]))] with w hw
    rw [← hp.axis (L w) (Ioo_subset_Icc_self hw)]
    congr 1
    rw [show t + ε * L w = w + ((-k : ℤ) : ℝ) * 1 by
      rw [hL]; simp only; push_cast; linear_combination (w - k - t) * hε]
    exact ((M.periodic_curve.int_mul _) w).symm

/-- At the puncture the slope of the height is that at its new place, times a positive number. -/
lemma deriv_puncture : deriv (fun u => radialHeight φ' (M.curve u)) t =
    deriv (fun u => radialHeight φ (M.curve u)) (t + ε * d 0) * deriv Λ 0 := by
  set f := fun u => radialHeight φ (M.curve u)
  have hδ := hs.margin
  have := hs.pos
  have hev : (fun u => radialHeight φ' (M.curve u)) =ᶠ[𝓝 t]
      fun u => f (t + ε * Λ (ε * (u - t))) := by
    filter_upwards [(show Continuous fun u : ℝ => ε * (u - t) by fun_prop).continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (show -(3 * δ) < ε * (t - t) by simp; linarith)
        (show ε * (t - t) < m + 3 * δ by simp; linarith))] with u hu
    have := hp.axis _ (Ioo_subset_Icc_self hu)
    rw [show t + ε * (ε * (u - t)) = u by linear_combination (u - t) * hs.sign_sq] at this
    simp [f, radialHeight, this]
  have hin : HasDerivAt (fun u => t + ε * Λ (ε * (u - t))) (deriv Λ 0) t := by
    have h1 : HasDerivAt (fun u => ε * (u - t)) ε t :=
      (((hasDerivAt_id' t).sub_const t).const_mul ε).congr_deriv (by simp)
    have h2 : HasDerivAt Λ (deriv Λ 0) (ε * (t - t)) := by
      rw [sub_self, mul_zero]; exact (hp.smooth.differentiable (by simp) 0).hasDerivAt
    exact ((h2.comp t h1).const_mul ε |>.const_add t).congr_deriv
      (by linear_combination deriv Λ 0 * hs.sign_sq)
  have hf : HasDerivAt f (deriv f (t + ε * d 0)) ((fun u => t + ε * Λ (ε * (u - t))) t) := by
    have hfd : Differentiable ℝ f :=
      ((contDiff_radialHeight φ).comp M.contDiff_curve).differentiable (by simp)
    simpa [hp.apply_zero] using (hfd (t + ε * d 0)).hasDerivAt
  rw [hev.deriv_eq]
  exact (hf.comp t hin).deriv

/-- The pushed position is a position if the new values are new and distinct. -/
theorem isPosition (h : IsPosition M φ) {y₀ y₁ : ℝ × ℝ} (hy₀ : ‖y₀‖ ≤ r) (hy₁ : ‖y₁‖ ≤ r)
    (hF : ∀ y, ‖y‖ ≤ r → (fderiv ℝ (fingerFun M φ t ε μ P d) y = 0 ↔ y = y₀ ∨ y = y₁))
    (hnd : ∀ y ∈ ({y₀, y₁} : Set (ℝ × ℝ)), ∀ u,
      (∀ w, fderiv ℝ (fderiv ℝ (fingerFun M φ t ε μ P d)) y u w = 0) → u = 0)
    (hslope : deriv (fun u => radialHeight φ (M.curve u)) (t + ε * d 0) ≠ 0)
    {V : Set ℝ} (hVC : ∀ x ∈ sphereCritical (radialHeight φ), directedHeight true φ x ∈ V)
    (hVP : ∀ x ∈ range M.curve, ‖x‖ = 1 → x ≠ M.curve t → directedHeight true φ x ∈ V)
    (h₀ : fingerFun M φ t ε μ P d y₀ ∉ V) (h₁ : fingerFun M φ t ε μ P d y₁ ∉ V)
    (hF0 : fingerFun M φ t ε μ P d 0 ∉ V)
    (h01 : fingerFun M φ t ε μ P d y₀ ≠ fingerFun M φ t ε μ P d y₁)
    (h00 : fingerFun M φ t ε μ P d y₀ ≠ fingerFun M φ t ε μ P d 0)
    (h10 : fingerFun M φ t ε μ P d y₁ ≠ fingerFun M φ t ε μ P d 0) :
    IsPosition M φ' ∧ maxima φ' M ≤ maxima φ M := by
  have hneK : ∀ u, φ'.toFun 1 (M.curve u) ≠ 0 := fun u =>
    hp.ne_zero hs (by rw [← Knot.move_curve_apply]; exact h.knot.ne_zero u)
  obtain ⟨hknot, hmax⟩ := h.toIsPrePosition.isRadialMorse_of_reparam hneK (hp.exists_reparam hs)
  refine ⟨?_, hmax⟩
  have hcrit := hp.sphereCritical_eq hs hy₀ hy₁ hF
  set F := fingerFun M φ t ε μ P d
  have hr := hp.radius_lt.le
  have hvj : ∀ y : ℝ × ℝ, ‖y‖ ≤ r → directedHeight true φ' (strandPatch φ Φ P y) = F y :=
    fun y hy => hp.directedHeight_patch hs (hy.trans hr)
  have hvt : directedHeight true φ' (M.curve t) = F 0 := by
    rw [← hvj 0 (by simpa using hp.radius_pos.le), hs.strandPatch_zero]
  have hvC : ∀ x ∈ sphereCritical (radialHeight φ),
      directedHeight true φ' x = directedHeight true φ x := fun x hx => by
    rw [directedHeight, directedHeight,
      (hp.eventually_eq hs (hp.notMem_column_of_critical hs hx)).eq_of_nhds]
  have hvP : ∀ x ∈ range M.curve, ‖x‖ = 1 → x ≠ M.curve t →
      directedHeight true φ' x = directedHeight true φ x := fun x hxr hx hne => by
    rw [directedHeight, directedHeight, (hp.eventually_eq hs fun hm => hne <| by
      obtain ⟨p, hpS, e⟩ := hm
      exact hs.eq_puncture hxr hx ⟨p, hp.column_subset hpS, e⟩).eq_of_nhds]
  have hof : ∀ {ψ : AmbientIsotopy} {x y : E}, radialHeight ψ x = radialHeight ψ y →
      directedHeight true ψ x = directedHeight true ψ y := fun {ψ x y} e => by
    rw [directedHeight, directedHeight, e]
  have hto : ∀ {x y : E}, directedHeight true φ x = directedHeight true φ y →
      radialHeight φ x = radialHeight φ y := fun {x y} e => by
    simpa [directedHeight, sign] using e
  refine ⟨⟨hknot, fun x hx => hp.ne_zero hs (h.ne_zero x hx), fun s v hv => ?_, fun u hu => ?_⟩,
    fun x hx y hy e => ?_, fun u hu x hx e => ?_, fun x hx y hy e => ?_⟩
  · have hv' := (fderiv_comp_sphereChart_eq_zero_iff_mem
      ((contDiff_radialHeight φ').differentiable (by simp)) s v).1 hv
    intro u hu
    rw [hcrit] at hv'
    rcases hv' with hC | hnew
    · have hev : radialHeight φ' ∘ sphereChart s =ᶠ[𝓝 v] radialHeight φ ∘ sphereChart s :=
        (contDiff_sphereChart s).continuous.continuousAt.eventually
          (hp.eventually_eq hs (hp.notMem_column_of_critical hs hC))
      refine h.morse s v ((fderiv_comp_sphereChart_eq_zero_iff_mem
        ((contDiff_radialHeight φ).differentiable (by simp)) s v).2 hC) u fun w => ?_
      rw [← hev.fderiv.fderiv_eq]
      exact hu w
    · rcases hnew with e | e
      · exact (hp.patch_critical hs hy₁).2 (hnd y₁ (Or.inr rfl)) ((hF y₁ hy₁).2 (Or.inr rfl))
          s v e u hu
      · exact (hp.patch_critical hs hy₀).2 (hnd y₀ (Or.inl rfl)) ((hF y₀ hy₀).2 (Or.inl rfl))
          s v e u hu
  · by_cases hut : M.curve u = M.curve t
    · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((QuotientAddGroup.eq).1
        (M.coe_eq_of_curve_eq hut.symm))
      simp only [zsmul_eq_mul, mul_one] at hk
      have hper : (fun w => radialHeight φ' (M.curve (w + k))) =
          fun w => radialHeight φ' (M.curve w) := funext fun w => by
        rw [show w + (k : ℝ) = w + (k : ℝ) * 1 by ring, (M.periodic_curve.int_mul k) w]
      have := deriv_comp_add_const (f := fun w => radialHeight φ' (M.curve w)) (k : ℝ) t
      rw [hper, hp.deriv_puncture hs, show t + (k : ℝ) = u by linarith] at this
      rw [← this]
      exact mul_ne_zero hslope (hp.deriv_pos 0).ne'
    · have hnm : φ.toFun 1 (M.curve u) ∉ Φ '' strandColumn (-(2 * δ)) (m + 2 * δ) r :=
        fun ⟨p, hpS, e⟩ => hut
          (hs.eq_puncture (mem_range_self u) hu ⟨p, hp.column_subset hpS, e⟩)
      have hev : (fun w => radialHeight φ' (M.curve w)) =ᶠ[𝓝 u]
          fun w => radialHeight φ (M.curve w) :=
        M.contDiff_curve.continuous.continuousAt.eventually (hp.eventually_eq hs hnm)
      rw [hev.deriv_eq]
      exact h.deriv_ne_zero u hu
  · rw [hcrit] at hx hy
    have e' := hof e
    rcases hx with hx | rfl | rfl <;> rcases hy with hy | rfl | rfl
    · exact h.injOn hx hy (hto (by rwa [hvC _ hx, hvC _ hy] at e'))
    · exact absurd (hVC _ hx) (by rwa [← hvC _ hx, e', hvj _ hy₁])
    · exact absurd (hVC _ hx) (by rwa [← hvC _ hx, e', hvj _ hy₀])
    · exact absurd (hVC _ hy) (by rwa [← hvC _ hy, ← e', hvj _ hy₁])
    · rfl
    · exact absurd (by rwa [hvj _ hy₁, hvj _ hy₀, eq_comm] at e') h01
    · exact absurd (hVC _ hy) (by rwa [← hvC _ hy, ← e', hvj _ hy₀])
    · exact absurd (by rwa [hvj _ hy₁, hvj _ hy₀] at e') h01
    · rfl
  · rw [hcrit] at hx
    have e' := hof e
    by_cases hut : M.curve u = M.curve t
    · rw [hut, hvt] at e'
      rcases hx with hx | rfl | rfl
      · exact absurd (hVC _ hx) (by rwa [← hvC _ hx, e'])
      · exact h10 (by rwa [hvj _ hy₁] at e')
      · exact h00 (by rwa [hvj _ hy₀] at e')
    · rw [hvP _ (mem_range_self u) hu hut] at e'
      rcases hx with hx | rfl | rfl
      · rw [hvC _ hx] at e'
        exact h.regular u hu x hx (hto e')
      · exact absurd (hVP _ (mem_range_self u) hu hut) (by rwa [← e', hvj _ hy₁])
      · exact absurd (hVP _ (mem_range_self u) hu hut) (by rwa [← e', hvj _ hy₀])
  · have e' := hof e
    by_cases hxt : x = M.curve t <;> by_cases hyt : y = M.curve t
    · rw [hxt, hyt]
    · rw [hxt, hvt, hvP y hy.1 hy.2 hyt] at e'
      exact absurd (hVP y hy.1 hy.2 hyt) (by rwa [← e'])
    · rw [hyt, hvt, hvP x hx.1 hx.2 hxt] at e'
      exact absurd (hVP x hx.1 hx.2 hxt) (by rwa [e'])
    · rw [hvP x hx.1 hx.2 hxt, hvP y hy.1 hy.2 hyt] at e'
      exact h.injOn_punctures hx hy (hto e')

end IsStrandPush

end Canon.BridgeSphere

end
