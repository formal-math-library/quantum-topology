import Canon.Lemmas.Tangle.MorseLevel
import Canon.Lemmas.Tangle.MorseWordBasic
import Canon.Lemmas.Tangle.EventWindows
import Canon.Lemmas.Analysis.PlaneFamily

/-!
# A crossing layer of a tangle diagram persists

Let `G` be a smooth family of tangles and let the level `z₀` of the diagram of `G e` carry, in a
window of the plane, one crossing and regular points on its left and on its right. This file
shows that the picture persists for the times `u` near `e`
(`TangleB.IsLayerAt.exists_eventually_of_box`): the crossing moves to a height `ζ u` that depends
continuously on `u`; the level `ζ u` of `G u` reads as the same slab, the levels just below it
are regular and read as the source of the slab, and the levels just above it as its target.

The two branches of the crossing are graphs `x = X (u, z)` over the height, by the implicit
function theorem (`TangleB.exists_branch`, `TangleB.exists_branch_jet`), and their slopes
`dx / dz` differ. So the difference of the two abscissas has positive derivative in `z`, and its
zero is the height of the crossing (`TangleB.exists_zero_of_hasDerivAt_pos`). No other point of
the tangle comes near the crossing, by compactness (`TangleB.eventually_forall_comp_mem`), and
the level stays regular on both sides of it (`TangleB.IsLevelWord.eventually`).
-/

open Set Filter Autonomous.WordCat
open scoped Topology ContDiff

namespace TangleB

variable {a c : ℕ}

/-- The unit interval lies in the parameter set of every component. -/
private theorem mem_familyDomain_of_mem_Icc01 (κ : Fin a ⊕ Fin c) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : t ∈ familyDomain κ := by
  cases κ with
  | inl i => exact ht
  | inr j => exact mem_univ t

/-- Shifting the parameter of a closed curve by an integer changes neither the point nor the
velocity. -/
theorem comp_sub_int (T : TangleB a c) (κ : Fin a ⊕ Fin c) (t : ℝ) {n : ℤ}
    (hn : κ.isLeft = true → n = 0) :
    T.comp κ (t - n) = T.comp κ t ∧ deriv (T.comp κ) (t - n) = deriv (T.comp κ) t := by
  have h : ∀ s : ℝ, T.comp κ (s - n) = T.comp κ s := by
    intro s
    cases κ with
    | inl i => simp [hn rfl]
    | inr j =>
      have h1 := circle_add_int T j s (-n)
      rw [Int.cast_neg, ← sub_eq_add_neg] at h1
      exact h1
  refine ⟨h t, ?_⟩
  have h2 : (fun s : ℝ => T.comp κ (s - n)) = T.comp κ := funext h
  have h3 := deriv_comp_sub_const (f := T.comp κ) (a := (n : ℝ)) t
  rw [h2] at h3
  exact h3.symm

/-- **No stray points.** Let `K` be a closed set of abscissas and let `P κ` be open sets of
parameters such that every point of `G e` at the height `z₀` with abscissa in `K` has its
parameter in `P`. Then the same holds for the points of `G u` at the height `z`, for all
`(u, z)` near `(e, z₀)`. -/
theorem eventually_forall_comp_mem {G : ℝ → TangleB a c} (hG : IsSmoothFamily G) {e z₀ : ℝ}
    {K : Set ℝ} (hK : IsClosed K) {P : Fin a ⊕ Fin c → Set ℝ} (hP : ∀ κ, IsOpen (P κ))
    (h : ∀ κ, ∀ t ∈ Icc (0 : ℝ) 1, ((G e).comp κ t).2.2 = z₀ → ((G e).comp κ t).1 ∈ K →
      t ∈ P κ) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (e, z₀), ∀ κ, ∀ t ∈ Icc (0 : ℝ) 1,
      ((G p.1).comp κ t).2.2 = p.2 → ((G p.1).comp κ t).1 ∈ K → t ∈ P κ := by
  rw [eventually_all]
  intro κ
  have hc : Continuous fun q : ℝ × ℝ => familyCurve G κ q.1 q.2 :=
    (hG.contDiff_familyCurve κ).continuous
  -- the parameters that are not allowed, over a compact interval of times
  let C : Set (ℝ × ℝ) := (Icc (e - 1) (e + 1) ×ˢ Icc (0 : ℝ) 1) ∩
    ({q : ℝ × ℝ | q.2 ∈ (P κ)ᶜ} ∩ {q : ℝ × ℝ | (familyCurve G κ q.1 q.2).1 ∈ K})
  have hC : IsCompact C := by
    refine (isCompact_Icc.prod isCompact_Icc).inter_right (IsClosed.inter ?_ ?_)
    · exact (hP κ).isClosed_compl.preimage continuous_snd
    · exact hK.preimage (continuous_fst.comp hc)
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, (familyCurve G κ q.1 q.2).2.2)
  have hΨ : Continuous Ψ := continuous_fst.prodMk (continuous_snd.comp (continuous_snd.comp hc))
  have hcl : IsClosed (Ψ '' C) := (hC.image hΨ).isClosed
  have hnot : (e, z₀) ∉ Ψ '' C := by
    rintro ⟨q, ⟨⟨-, hq2⟩, hqP, hqK⟩, hq⟩
    have h1 : q.1 = e := congrArg Prod.fst hq
    have h2 : (familyCurve G κ q.1 q.2).2.2 = z₀ := congrArg Prod.snd hq
    rw [h1, ← comp_eq_familyCurve] at h2
    have h3 : (familyCurve G κ q.1 q.2).1 ∈ K := hqK
    rw [h1, ← comp_eq_familyCurve] at h3
    exact hqP (h κ q.2 hq2 h2 h3)
  have hu : ∀ᶠ p : ℝ × ℝ in 𝓝 (e, z₀), p.1 ∈ Icc (e - 1) (e + 1) :=
    (continuous_fst.tendsto (e, z₀)).eventually (Icc_mem_nhds (by simp) (by simp))
  filter_upwards [hcl.isOpen_compl.mem_nhds hnot, hu] with p hp hpu t ht hz hx
  by_contra hcon
  refine hp ⟨(p.1, t), ⟨⟨hpu, ht⟩, hcon, ?_⟩, ?_⟩
  · change (familyCurve G κ p.1 t).1 ∈ K
    rw [← comp_eq_familyCurve]
    exact hx
  · change (p.1, (familyCurve G κ p.1 t).2.2) = p
    rw [← comp_eq_familyCurve, hz]

/-- **A regular point continues as a graph over the height.** Let the point of parameter `t₀`
on the component `κ` of `G e` lie at the height `z₀`, strictly between the faces of the box,
and let it be a regular point of the height. Then for `(u, z)` near `(e, z₀)` the component
`κ` of `G u` has exactly one point at the height `z` with parameter in a fixed neighbourhood
`U` of `t₀`; its parameter `τ (u, z)` depends smoothly on `(u, z)`. -/
theorem exists_branch {G : ℝ → TangleB a c} (hG : IsSmoothFamily G) {e : ℝ}
    {κ : Fin a ⊕ Fin c} {t₀ z₀ : ℝ} (ht₀ : t₀ ∈ familyDomain κ)
    (hz₀ : ((G e).comp κ t₀).2.2 = z₀) (hz : 0 < z₀ ∧ z₀ < (G e).height)
    (hd : (deriv ((G e).comp κ) t₀).2.2 ≠ 0) :
    ∃ (τ : ℝ × ℝ → ℝ) (U : Set ℝ), IsOpen U ∧ t₀ ∈ U ∧ ContDiffAt ℝ ∞ τ (e, z₀) ∧
      τ (e, z₀) = t₀ ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (e, z₀), τ p ∈ U ∧ τ p ∈ familyDomain κ ∧
        ((G p.1).comp κ (τ p)).2.2 = p.2 ∧
        ∀ t ∈ U, ((G p.1).comp κ t).2.2 = p.2 → t = τ p := by
  let F : (ℝ × ℝ) × ℝ → ℝ := fun v => (familyCurve G κ v.1.1 v.2).2.2 - v.1.2
  have hF : ContDiff ℝ ∞ F := by
    have h1 : ContDiff ℝ ∞ fun v : (ℝ × ℝ) × ℝ => familyCurve G κ v.1.1 v.2 :=
      (hG.contDiff_familyCurve κ).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    exact (contDiff_snd.comp (contDiff_snd.comp h1)).sub (contDiff_snd.comp contDiff_fst)
  -- the derivative of the equation in the direction of the parameter
  have hpar : fderiv ℝ F ((e, z₀), t₀) ((0 : ℝ × ℝ), (1 : ℝ)) =
      (deriv ((G e).comp κ) t₀).2.2 := by
    have h1 : HasDerivAt (fun t : ℝ => F ((e, z₀), t))
        (fderiv ℝ F ((e, z₀), t₀) ((0 : ℝ × ℝ), (1 : ℝ))) t₀ := by
      have h2 : HasDerivAt (fun t : ℝ => (((e, z₀) : ℝ × ℝ), t)) ((0 : ℝ × ℝ), (1 : ℝ)) t₀ :=
        (hasDerivAt_const t₀ ((e, z₀) : ℝ × ℝ)).prodMk (hasDerivAt_id t₀)
      exact ((hF.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t₀ h2
    have h3 : HasDerivAt (fun t : ℝ => F ((e, z₀), t)) ((deriv ((G e).comp κ) t₀).2.2) t₀ := by
      have h4 : HasDerivAt ((G e).comp κ) (deriv ((G e).comp κ) t₀) t₀ :=
        (((G e).comp_contDiff κ).differentiable (by simp) t₀).hasDerivAt
      have h5 := ((heightCLM.hasFDerivAt (x := (G e).comp κ t₀)).comp_hasDerivAt t₀ h4).sub_const
        z₀
      have h6 : (fun t : ℝ => F ((e, z₀), t)) = fun t => (heightCLM ∘ (G e).comp κ) t - z₀ := by
        funext t
        simp [F, ← comp_eq_familyCurve, heightCLM_apply]
      rw [h6]
      exact h5
    exact h1.unique h3
  have hinv : (fderiv ℝ F ((e, z₀), t₀) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd), ?_⟩
    ext
    simp [hpar]
  have hFc : ContDiffAt ℝ ∞ F ((e, z₀), t₀) := hF.contDiffAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let ψ : ℝ × ℝ → ℝ := hFc.implicitFunction hn hinv
  have hψ0 : ψ (e, z₀) = t₀ := hFc.implicitFunction_apply_self hn hinv
  have hψc : ContDiffAt ℝ ∞ ψ (e, z₀) := hFc.contDiffAt_implicitFunction hn hinv
  have hFv : F ((e, z₀), t₀) = 0 := by simp [F, ← comp_eq_familyCurve, hz₀]
  have hψ1 : ∀ᶠ p in 𝓝 (e, z₀), F (p, ψ p) = 0 := by
    have h := hFc.eventually_apply_implicitFunction hn hinv
    rw [hFv] at h
    exact h
  have hψ2 : ∀ᶠ v in 𝓝 ((e, z₀), t₀), F v = 0 ↔ ψ v.1 = v.2 := by
    have h := hFc.eventually_apply_eq_iff_implicitFunction hn hinv
    rw [hFv] at h
    exact h
  obtain ⟨N, hN, U, hU, hNU⟩ := mem_nhds_prod_iff.mp hψ2
  have hψt : Tendsto ψ (𝓝 (e, z₀)) (𝓝 t₀) := by
    have h := hψc.continuousAt.tendsto
    rwa [hψ0] at h
  have hdom : ∀ᶠ p in 𝓝 (e, z₀), ψ p ∈ familyDomain κ := by
    cases κ with
    | inr j => exact Eventually.of_forall fun _ => mem_univ _
    | inl i =>
      have h0 : t₀ ≠ 0 := by
        rintro rfl
        rcases ((G e).arc_zero_mem i).2.2.2 with h | h
        · exact hz.1.ne' (hz₀.symm.trans h)
        · exact hz.2.ne (hz₀.symm.trans h)
      have h1 : t₀ ≠ 1 := by
        rintro rfl
        rcases ((G e).arc_one_mem i).2.2.2 with h | h
        · exact hz.1.ne' (hz₀.symm.trans h)
        · exact hz.2.ne (hz₀.symm.trans h)
      have h2 : t₀ ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne ht₀.1 (Ne.symm h0), lt_of_le_of_ne ht₀.2 h1⟩
      exact (hψt.eventually (Ioo_mem_nhds h2.1 h2.2)).mono fun p hp => Ioo_subset_Icc_self hp
  refine ⟨ψ, interior U, isOpen_interior, mem_interior_iff_mem_nhds.mpr hU, hψc, hψ0, ?_⟩
  filter_upwards [hψ1, hN, hψt.eventually (interior_mem_nhds.mpr hU), hdom] with p h1 hpN hpU hpd
  refine ⟨hpU, hpd, ?_, fun t ht hzt => ?_⟩
  · have h2 : (familyCurve G κ p.1 (ψ p)).2.2 - p.2 = 0 := h1
    rw [← comp_eq_familyCurve] at h2
    linarith
  · have h2 : F (p, t) = 0 := by
      change (familyCurve G κ p.1 t).2.2 - p.2 = 0
      rw [← comp_eq_familyCurve, hzt, sub_self]
    exact ((hNU (mk_mem_prod hpN (interior_subset ht))).mp h2).symm

/-- **The branch through a regular point.** In the situation of `TangleB.exists_branch` the
point of the branch at the height `z` at the time `u`, with its velocity, is a point with
velocity `J (u, z)` of `G u`, continuous at `(e, z₀)`. For `(u, z)` near `(e, z₀)` it is the
only one at the height `z` with parameter in `U`, and its abscissa is a differentiable function
of the height, with derivative the slope `dx / dz` of the branch. -/
theorem exists_branch_jet {G : ℝ → TangleB a c} (hG : IsSmoothFamily G) {e : ℝ}
    {κ : Fin a ⊕ Fin c} {t₀ z₀ : ℝ} (ht₀ : t₀ ∈ familyDomain κ)
    (hz₀ : ((G e).comp κ t₀).2.2 = z₀) (hz : 0 < z₀ ∧ z₀ < (G e).height)
    (hd : (deriv ((G e).comp κ) t₀).2.2 ≠ 0) :
    ∃ (J : ℝ × ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) (U : Set ℝ), IsOpen U ∧ t₀ ∈ U ∧
      J (e, z₀) = ((G e).comp κ t₀, deriv ((G e).comp κ) t₀) ∧ ContinuousAt J (e, z₀) ∧
      ∀ᶠ p : ℝ × ℝ in 𝓝 (e, z₀), J p ∈ (G p.1).jets ∧ (J p).1.2.2 = p.2 ∧
        (∀ t ∈ U, ((G p.1).comp κ t).2.2 = p.2 →
          ((G p.1).comp κ t, deriv ((G p.1).comp κ) t) = J p) ∧
        ContinuousAt (fun q => (J q).1.1) p ∧
        HasDerivAt (fun z => (J (p.1, z)).1.1) ((J p).2.1 / (J p).2.2.2) p.2 := by
  obtain ⟨τ, U, hUo, hU, hτc, hτ0, hτ⟩ := exists_branch hG ht₀ hz₀ hz hd
  have hc : Continuous fun q : ℝ × ℝ => familyCurve G κ q.1 q.2 :=
    (hG.contDiff_familyCurve κ).continuous
  have hv : Continuous fun q : ℝ × ℝ => deriv (familyCurve G κ q.1) q.2 :=
    Knot.continuous_deriv_slice ((hG.contDiff_familyCurve κ).of_le (by simp))
  have hJ : ∀ p : ℝ × ℝ, ((G p.1).comp κ (τ p), deriv ((G p.1).comp κ) (τ p)) =
      (familyCurve G κ p.1 (τ p), deriv (familyCurve G κ p.1) (τ p)) := fun p => by
    rw [comp_eq_familyCurve]
  -- continuity of the jet at a point where the parameter is continuous
  have hJc : ∀ p : ℝ × ℝ, ContinuousAt τ p → ContinuousAt
      (fun p : ℝ × ℝ => ((G p.1).comp κ (τ p), deriv ((G p.1).comp κ) (τ p))) p := by
    intro p hp
    have h1 : ContinuousAt (fun p : ℝ × ℝ => (p.1, τ p)) p := continuousAt_fst.prodMk hp
    have h2 : ContinuousAt (fun p : ℝ × ℝ =>
        (familyCurve G κ p.1 (τ p), deriv (familyCurve G κ p.1) (τ p))) p :=
      (ContinuousAt.comp (g := fun q : ℝ × ℝ => familyCurve G κ q.1 q.2) hc.continuousAt
        h1).prodMk (ContinuousAt.comp (g := fun q : ℝ × ℝ => deriv (familyCurve G κ q.1) q.2)
        hv.continuousAt h1)
    exact h2.congr (Eventually.of_forall fun q => (hJ q).symm)
  have hJ0 := hJc (e, z₀) hτc.continuousAt
  refine ⟨fun p => ((G p.1).comp κ (τ p), deriv ((G p.1).comp κ) (τ p)), U, hUo, hU, ?_, hJ0, ?_⟩
  · simp only [hτ0]
  have hτc1 : ∀ᶠ p in 𝓝 (e, z₀), ContinuousAt τ p :=
    ((hτc.of_le (m := 1) (by simp)).eventually (by simp)).mono fun p hp => hp.continuousAt
  have hne : ∀ᶠ p : ℝ × ℝ in 𝓝 (e, z₀), (deriv ((G p.1).comp κ) (τ p)).2.2 ≠ 0 := by
    have h1 : ContinuousAt (fun p : ℝ × ℝ => (deriv ((G p.1).comp κ) (τ p)).2.2) (e, z₀) :=
      continuousAt_snd.comp (continuousAt_snd.comp (continuousAt_snd.comp hJ0))
    refine h1.eventually_ne ?_
    simp only [hτ0]
    exact hd
  filter_upwards [hτ, hτ.eventually_nhds, hτc1, hne] with p hp hp' hpc hpn
  refine ⟨comp_mem_jets _ κ hp.2.1, hp.2.2.1, fun t ht hzt => ?_, ?_, ?_⟩
  · rw [hp.2.2.2 t ht hzt]
  · exact continuousAt_fst.comp (continuousAt_fst.comp (hJc p hpc))
  · -- the parameter as a function of the height, at the time `p.1`
    have hg : ContinuousAt (fun z : ℝ => τ (p.1, z)) p.2 :=
      ContinuousAt.comp (g := τ) (f := fun z : ℝ => (p.1, z)) hpc
        (continuousAt_const.prodMk continuousAt_id)
    have hcurve : HasDerivAt ((G p.1).comp κ) (deriv ((G p.1).comp κ) (τ p)) (τ p) :=
      (((G p.1).comp_contDiff κ).differentiable (by simp) (τ p)).hasDerivAt
    have hf : HasDerivAt (fun t : ℝ => ((G p.1).comp κ t).2.2)
        ((deriv ((G p.1).comp κ) (τ p)).2.2) (τ p) :=
      (heightCLM.hasFDerivAt (x := (G p.1).comp κ (τ p))).comp_hasDerivAt (τ p) hcurve
    have hfg : ∀ᶠ y in 𝓝 p.2, ((G p.1).comp κ (τ (p.1, y))).2.2 = y := by
      have h1 : Tendsto (fun y : ℝ => (p.1, y)) (𝓝 p.2) (𝓝 p) :=
        (continuous_const.prodMk continuous_id).tendsto p.2
      exact (h1.eventually hp').mono fun y hy => hy.2.2.1
    have hg' : HasDerivAt (fun z : ℝ => τ (p.1, z)) ((deriv ((G p.1).comp κ) (τ p)).2.2)⁻¹ p.2 :=
      HasDerivAt.of_local_left_inverse hg hf hpn hfg
    have hx : HasDerivAt (fun t : ℝ => ((G p.1).comp κ t).1)
        ((deriv ((G p.1).comp κ) (τ p)).1) (τ p) :=
      ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt
        (x := (G p.1).comp κ (τ p))).comp_hasDerivAt (τ p) hcurve
    have h2 := hx.comp p.2 hg'
    rw [div_eq_mul_inv]
    exact h2

/-- **A transversal zero persists and separates the signs.** Let `D (u, z)` vanish at `(e, z₀)`
and let it be, near this point, continuous and differentiable in `z` with positive derivative.
Then the zero continues to a zero `z = ζ u` for `u` near `e`, with `ζ` continuous at `e`, and
near `(e, z₀)` the function `D` is negative below it and positive above it. -/
theorem exists_zero_of_hasDerivAt_pos {D D' : ℝ × ℝ → ℝ} {e z₀ : ℝ} (h0 : D (e, z₀) = 0)
    (hcont : ∀ᶠ p in 𝓝 (e, z₀), ContinuousAt D p)
    (hderiv : ∀ᶠ p : ℝ × ℝ in 𝓝 (e, z₀), HasDerivAt (fun z => D (p.1, z)) (D' p) p.2)
    (hpos : ∀ᶠ p in 𝓝 (e, z₀), 0 < D' p) :
    ∃ ζ : ℝ → ℝ, ContinuousAt ζ e ∧ ζ e = z₀ ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (e, z₀),
      (p.2 = ζ p.1 → D p = 0) ∧ (p.2 < ζ p.1 → D p < 0) ∧ (ζ p.1 < p.2 → 0 < D p) := by
  classical
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hcont.and (hderiv.and hpos))
  have hmem : ∀ {u z : ℝ}, u ∈ Metric.ball e ε → z ∈ Metric.ball z₀ ε →
      ContinuousAt D (u, z) ∧ HasDerivAt (fun z' => D (u, z')) (D' (u, z)) z ∧ 0 < D' (u, z) :=
    fun hu hz => hball (by rw [← ball_prod_same]; exact mk_mem_prod hu hz)
  have hcon : ∀ u ∈ Metric.ball e ε, ContinuousOn (fun z => D (u, z)) (Metric.ball z₀ ε) :=
    fun u hu z hz => (hmem hu hz).2.1.continuousAt.continuousWithinAt
  have hmono : ∀ u ∈ Metric.ball e ε, StrictMonoOn (fun z => D (u, z)) (Metric.ball z₀ ε) := by
    intro u hu
    refine strictMonoOn_of_deriv_pos (convex_ball z₀ ε) (hcon u hu) fun z hz => ?_
    rw [Metric.isOpen_ball.interior_eq] at hz
    rw [(hmem hu hz).2.1.deriv]
    exact (hmem hu hz).2.2
  have he : e ∈ Metric.ball e ε := Metric.mem_ball_self hε
  -- zeros near `z₀` exist for times near `e`
  have key : ∀ η, 0 < η → η < ε → ∀ᶠ u in 𝓝 e, u ∈ Metric.ball e ε ∧
      ∃ z ∈ Icc (z₀ - η) (z₀ + η), D (u, z) = 0 := by
    intro η hη hηε
    have hm : z₀ - η ∈ Metric.ball z₀ ε := by
      rw [Real.ball_eq_Ioo]; constructor <;> linarith
    have hp : z₀ + η ∈ Metric.ball z₀ ε := by
      rw [Real.ball_eq_Ioo]; constructor <;> linarith
    have h1 : D (e, z₀ - η) < 0 := by
      have := hmono e he hm (Metric.mem_ball_self hε) (by linarith)
      simpa [h0] using this
    have h2 : 0 < D (e, z₀ + η) := by
      have := hmono e he (Metric.mem_ball_self hε) hp (by linarith)
      simpa [h0] using this
    have hc1 : ContinuousAt (fun u : ℝ => D (u, z₀ - η)) e :=
      ContinuousAt.comp (g := D) (f := fun u : ℝ => (u, z₀ - η)) (hmem he hm).1
        (continuousAt_id.prodMk continuousAt_const)
    have hc2 : ContinuousAt (fun u : ℝ => D (u, z₀ + η)) e :=
      ContinuousAt.comp (g := D) (f := fun u : ℝ => (u, z₀ + η)) (hmem he hp).1
        (continuousAt_id.prodMk continuousAt_const)
    filter_upwards [hc1.eventually_lt continuousAt_const h1,
      continuousAt_const.eventually_lt hc2 h2, Metric.ball_mem_nhds e hε] with u hu1 hu2 hu
    have hsub : Icc (z₀ - η) (z₀ + η) ⊆ Metric.ball z₀ ε := by
      rw [Real.ball_eq_Ioo]
      exact fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
    obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc (by linarith) ((hcon u hu).mono hsub)
      (show (0 : ℝ) ∈ Icc (D (u, z₀ - η)) (D (u, z₀ + η)) from ⟨hu1.le, hu2.le⟩)
    exact ⟨hu, z, hz, hz0⟩
  let ζ : ℝ → ℝ := fun u =>
    if h : ∃ z ∈ Metric.ball z₀ ε, D (u, z) = 0 then h.choose else z₀
  have hζ : ∀ u ∈ Metric.ball e ε, ∀ z ∈ Metric.ball z₀ ε, D (u, z) = 0 →
      ζ u = z ∧ ζ u ∈ Metric.ball z₀ ε ∧ D (u, ζ u) = 0 := by
    intro u hu z hz hz0
    have h : ∃ z ∈ Metric.ball z₀ ε, D (u, z) = 0 := ⟨z, hz, hz0⟩
    have h1 : ζ u = h.choose := dif_pos h
    have h2 := h.choose_spec
    rw [← h1] at h2
    exact ⟨(hmono u hu).injOn h2.1 hz (h2.2.trans hz0.symm), h2.1, h2.2⟩
  have hζe : ζ e = z₀ := (hζ e he z₀ (Metric.mem_ball_self hε) h0).1
  refine ⟨ζ, ?_, hζe, ?_⟩
  · rw [ContinuousAt, hζe, Metric.tendsto_nhds]
    intro ε' hε'
    have hη : 0 < min (ε' / 2) (ε / 2) := lt_min (by linarith) (by linarith)
    filter_upwards [key _ hη (lt_of_le_of_lt (min_le_right _ _) (by linarith))]
      with u ⟨hu, z, hz, hz0⟩
    have hzb : z ∈ Metric.ball z₀ ε := by
      rw [Real.ball_eq_Ioo]
      have := min_le_right (ε' / 2) (ε / 2)
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    rw [(hζ u hu z hzb hz0).1, Real.dist_eq, abs_lt]
    have := min_le_left (ε' / 2) (ε / 2)
    exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
  · have hk : ∀ᶠ p : ℝ × ℝ in 𝓝 (e, z₀), p.1 ∈ Metric.ball e ε ∧
        ∃ z ∈ Icc (z₀ - ε / 2) (z₀ + ε / 2), D (p.1, z) = 0 :=
      (continuous_fst.tendsto (e, z₀)).eventually (key (ε / 2) (by linarith) (by linarith))
    filter_upwards [hk, Metric.ball_mem_nhds (e, z₀) hε] with p ⟨hu, z, hz, hz0⟩ hp
    have hzb : z ∈ Metric.ball z₀ ε := by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    obtain ⟨-, hζb, hζ0⟩ := hζ p.1 hu z hzb hz0
    have hp2 : p.2 ∈ Metric.ball z₀ ε := by
      rw [← ball_prod_same] at hp
      exact hp.2
    have hm := hmono p.1 hu
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rw [← hζ0, ← h]
    · have := hm hp2 hζb h
      simpa [hζ0] using this
    · have := hm hζb hp2 h
      simpa [hζ0] using this

/-- Two continuous functions with different values at a point keep different values nearby,
in the same order. -/
theorem eventually_ne_and_iff_lt {X : Type*} [TopologicalSpace X] {f g : X → ℝ} {x : X}
    (hf : ContinuousAt f x) (hg : ContinuousAt g x) (hne : f x ≠ g x) {b : Prop}
    (hb : b ↔ f x < g x) : ∀ᶠ y in 𝓝 x, f y ≠ g y ∧ (b ↔ f y < g y) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact (hf.eventually_lt hg h).mono fun y hy => ⟨hy.ne, fun _ => hy, fun _ => hb.mpr h⟩
  · exact (hg.eventually_lt hf h).mono fun y hy =>
      ⟨hy.ne', fun hb' => absurd (hb.mp hb') (not_lt.mpr h.le),
        fun hy' => absurd hy' (not_lt.mpr hy.le)⟩

/-- A positive number below finitely many positive numbers. -/
theorem exists_pos_forall_lt {α : Type*} (l : List α) (f : α → ℝ)
    (h : ∀ x ∈ l, 0 < f x) : ∃ δ > 0, ∀ x ∈ l, δ < f x := by
  induction l with
  | nil => exact ⟨1, one_pos, by simp⟩
  | cons x l ih =>
    obtain ⟨δ, hδ, hl⟩ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    refine ⟨min δ (f x / 2), lt_min hδ (by linarith), fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    · exact lt_of_le_of_lt (min_le_left _ _) (hl y hy)

/-- A Boolean that holds exactly when a proposition does is its truth value. -/
theorem eq_decide_of_iff {b : Bool} {P : Prop} [Decidable P] (h : b = true ↔ P) :
    b = decide P := by
  cases b <;> simp_all

/-- The strand word of a window depends only on the points of the level in the window. -/
theorem isStrandWord_of_levelJets_eq {T : TangleB a c} {x₀ x₁ x₀' x₁' z : ℝ}
    {l : List Bool} (h : T.IsStrandWord x₀ x₁ z l)
    (heq : T.levelJets x₀' x₁' z = T.levelJets x₀ x₁ z) : T.IsStrandWord x₀' x₁' z l := by
  obtain ⟨js, h1, h2, h3, h4⟩ := h
  exact ⟨js, fun j => by rw [heq]; exact h1 j, h2, h3, h4⟩

/-- The strand word of a window whose level points are two regular points. -/
theorem isStrandWord_pair {T : TangleB a c} {x₀ x₁ z : ℝ}
    {j j' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hmem : ∀ jt, jt ∈ T.levelJets x₀ x₁ z ↔ jt = j ∨ jt = j') (hlt : j.1.1 < j'.1.1)
    (hne : j.2.2.2 ≠ 0) (hne' : j'.2.2.2 ≠ 0) :
    T.IsStrandWord x₀ x₁ z [decide (j.2.2.2 < 0), decide (j'.2.2.2 < 0)] := by
  refine ⟨[j, j'], fun jt => ?_, ?_, ?_, rfl⟩
  · rw [hmem]
    simp
  · simp [hlt]
  · intro jt hjt
    rcases List.mem_pair.mp hjt with rfl | rfl
    · exact hne
    · exact hne'

/-- **A crossing layer persists.** Let the level `z₀` of `G e`, strictly between the faces of
the box, carry in the window from `x₀` to `x₁` one crossing and regular points on its left and
on its right, and read as the slab `s`. Then the crossing moves continuously: there is a
height `ζ u`, continuous at `e` with `ζ e = z₀`, such that for `(u, z)` near `(e, z₀)` the level
`z` of `G u` reads as the same slab if `z = ζ u`, is regular and reads as the source of `s` if
`z < ζ u`, and is regular and reads as the target of `s` if `z > ζ u`. -/
theorem IsLayerAt.exists_eventually_of_box {G : ℝ → TangleB a c} (hG : IsSmoothFamily G)
    {e x₀ x₁ z₀ : ℝ} {s : Slab RibbonCat.sig} (h : (G e).IsLayerAt x₀ x₁ z₀ s)
    (hz : 0 < z₀ ∧ z₀ < (G e).height) {g : Bool × Bool × Bool} (hg : s.gen = .box g) :
    ∃ ζ : ℝ → ℝ, ContinuousAt ζ e ∧ ζ e = z₀ ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (e, z₀),
      (p.2 = ζ p.1 → (G p.1).IsLayerAt x₀ x₁ p.2 s) ∧
      (p.2 < ζ p.1 → (G p.1).IsLevelWord x₀ x₁ p.2 s.src) ∧
      (ζ p.1 < p.2 → (G p.1).IsLevelWord x₀ x₁ p.2 s.tgt) := by
  obtain ⟨hclear, x, hx₀, hx₁, hnode, hleft, hright⟩ := h
  rw [hg] at hnode
  obtain ⟨j, hj, j', hj', hpj, hpj', hy, hall, hzj, hzj', hslope, hp, hs, ht⟩ := hnode
  obtain ⟨κA, tA, htA, hjA⟩ := (mem_jets_iff_comp _).mp hj
  obtain ⟨κB, tB, htB, hjB⟩ := (mem_jets_iff_comp _).mp hj'
  have hxA : j.1.1 = x := congrArg Prod.fst hpj
  have hzA : j.1.2.2 = z₀ := congrArg Prod.snd hpj
  have hxB : j'.1.1 = x := congrArg Prod.fst hpj'
  have hzB : j'.1.2.2 = z₀ := congrArg Prod.snd hpj'
  have hdA := mem_familyDomain_of_mem_Icc01 κA htA
  have hdB := mem_familyDomain_of_mem_Icc01 κB htB
  -- the two branches of the crossing, as graphs over the height
  obtain ⟨JA, UA, hUAo, hUA, hJA0, hJAc, hJA⟩ := exists_branch_jet hG hdA
    (z₀ := z₀) (by rw [← hzA, hjA]) hz (by rw [hjA] at hzj; exact hzj)
  obtain ⟨JB, UB, hUBo, hUB, hJB0, hJBc, hJB⟩ := exists_branch_jet hG hdB
    (z₀ := z₀) (by rw [← hzB, hjB]) hz (by rw [hjB] at hzj'; exact hzj')
  rw [← hjA] at hJA0
  rw [← hjB] at hJB0
  -- a window round the crossing without other points of the level
  obtain ⟨jsL, hL1, hL2, hL3, hL4⟩ := hleft
  obtain ⟨jsR, hR1, hR2, hR3, hR4⟩ := hright
  obtain ⟨δ₁, hδ₁, hδL⟩ := exists_pos_forall_lt jsL (fun j => x - j.1.1)
    fun j hj => sub_pos.mpr ((hL1 j).mp hj).2.2.2
  obtain ⟨δ₂, hδ₂, hδR⟩ := exists_pos_forall_lt jsR (fun j => j.1.1 - x)
    fun j hj => sub_pos.mpr ((hR1 j).mp hj).2.2.1
  obtain ⟨δ, hδ, hδ1, hδ2, hδx₀, hδx₁⟩ :
      ∃ δ > 0, δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ x₀ < x - δ ∧ x + δ < x₁ := by
    refine ⟨min (min δ₁ δ₂) (min ((x - x₀) / 2) ((x₁ - x) / 2)),
      lt_min (lt_min hδ₁ hδ₂) (lt_min (by linarith) (by linarith)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_, ?_⟩
    · have := (min_le_right (min δ₁ δ₂) (min ((x - x₀) / 2) ((x₁ - x) / 2))).trans
        (min_le_left _ _)
      linarith
    · have := (min_le_right (min δ₁ δ₂) (min ((x - x₀) / 2) ((x₁ - x) / 2))).trans
        (min_le_right _ _)
      linarith
  have hmid : ∀ jt ∈ (G e).jets, jt.1.2.2 = z₀ → jt.1.1 ∈ Icc (x - δ) (x + δ) → jt.1.1 = x := by
    intro jt hjt hz' hx'
    rcases lt_trichotomy jt.1.1 x with h | h | h
    · have h1 := hδL jt ((hL1 jt).mpr ⟨hjt, hz', by linarith [hx'.1], h⟩)
      have h2 : δ < x - jt.1.1 := lt_of_le_of_lt hδ1 h1
      linarith [hx'.1]
    · exact h
    · have h1 := hδR jt ((hR1 jt).mpr ⟨hjt, hz', h, by linarith [hx'.2]⟩)
      have h2 : δ < jt.1.1 - x := lt_of_le_of_lt hδ2 h1
      linarith [hx'.2]
  -- the level is regular on both sides of this window, and stays so
  have hwL : (G e).IsLevelWord x₀ (x - δ) z₀ s.left := by
    refine ⟨fun jt hjt hz' => ⟨(hclear jt hjt hz').1, fun h => ?_⟩, jsL, fun jt => ?_,
      hL2, hL3, hL4⟩
    · have := hmid jt hjt hz' ⟨h.ge, by linarith⟩
      linarith
    · rw [hL1]
      constructor
      · rintro ⟨hjt, hz', ha, hb⟩
        have h1 := hδL jt ((hL1 jt).mpr ⟨hjt, hz', ha, hb⟩)
        have h2 : δ < x - jt.1.1 := lt_of_le_of_lt hδ1 h1
        exact ⟨hjt, hz', ha, by linarith⟩
      · rintro ⟨hjt, hz', ha, hb⟩
        exact ⟨hjt, hz', ha, by linarith⟩
  have hwR : (G e).IsLevelWord (x + δ) x₁ z₀ s.right := by
    refine ⟨fun jt hjt hz' => ⟨fun h => ?_, (hclear jt hjt hz').2⟩, jsR, fun jt => ?_,
      hR2, hR3, hR4⟩
    · have := hmid jt hjt hz' ⟨by linarith, h.le⟩
      linarith
    · rw [hR1]
      constructor
      · rintro ⟨hjt, hz', ha, hb⟩
        have h1 := hδR jt ((hR1 jt).mpr ⟨hjt, hz', ha, hb⟩)
        have h2 : δ < jt.1.1 - x := lt_of_le_of_lt hδ2 h1
        exact ⟨hjt, hz', by linarith, hb⟩
      · rintro ⟨hjt, hz', ha, hb⟩
        exact ⟨hjt, hz', by linarith, hb⟩
  have hzI : ∀ᶠ p : ℝ × ℝ in 𝓝 (e, z₀), p.2 ∈ Icc 0 (G e).height :=
    (continuous_snd.tendsto (e, z₀)).eventually (Icc_mem_nhds hz.1 hz.2)
  -- no points of the level in the window except those of the two branches
  let P : Fin a ⊕ Fin c → Set ℝ := fun κ => ⋃ (n : ℤ), ⋃ (_ : κ.isLeft = true → n = 0),
    (fun t : ℝ => t - n) ⁻¹' ((⋃ (_ : κ = κA), UA) ∪ ⋃ (_ : κ = κB), UB)
  have hP : ∀ κ, IsOpen (P κ) := fun κ => isOpen_iUnion fun n => isOpen_iUnion fun _ =>
    ((isOpen_iUnion fun _ => hUAo).union (isOpen_iUnion fun _ => hUBo)).preimage
      (continuous_id.sub continuous_const)
  have hPmem : ∀ κ t, t ∈ P κ ↔ ∃ n : ℤ, (κ.isLeft = true → n = 0) ∧
      ((κ = κA ∧ t - n ∈ UA) ∨ (κ = κB ∧ t - n ∈ UB)) := by
    intro κ t
    simp only [P, mem_iUnion, mem_preimage, mem_union, exists_prop]
  have hstray := eventually_forall_comp_mem hG (isClosed_Icc (a := x - δ) (b := x + δ)) hP (by
    intro κ t ht hz' hx'
    have hd := mem_familyDomain_of_mem_Icc01 κ ht
    have hjt := comp_mem_jets (G e) κ hd
    have hxx := hmid _ hjt hz' hx'
    rcases hall _ hjt (Prod.ext hxx hz') with h | h
    · rw [hjA] at h
      obtain ⟨hκ, m, hm, hmt⟩ := familyCurve_eq_imp G e hd hdA
        (by rw [← comp_eq_familyCurve, ← comp_eq_familyCurve]; exact h)
      exact (hPmem _ _).mpr ⟨m, hm, Or.inl ⟨hκ, by rw [hmt, add_sub_cancel_right]; exact hUA⟩⟩
    · rw [hjB] at h
      obtain ⟨hκ, m, hm, hmt⟩ := familyCurve_eq_imp G e hd hdB
        (by rw [← comp_eq_familyCurve, ← comp_eq_familyCurve]; exact h)
      exact (hPmem _ _).mpr ⟨m, hm, Or.inr ⟨hκ, by rw [hmt, add_sub_cancel_right]; exact hUB⟩⟩)
  -- continuity of the coordinates of the two branches
  have hA0x : (JA (e, z₀)).1.1 = x := by rw [hJA0]; exact hxA
  have hB0x : (JB (e, z₀)).1.1 = x := by rw [hJB0]; exact hxB
  have hcAx : ContinuousAt (fun p => (JA p).1.1) (e, z₀) :=
    continuousAt_fst.comp (continuousAt_fst.comp hJAc)
  have hcBx : ContinuousAt (fun p => (JB p).1.1) (e, z₀) :=
    continuousAt_fst.comp (continuousAt_fst.comp hJBc)
  have hcAy : ContinuousAt (fun p => (JA p).1.2.1) (e, z₀) :=
    continuousAt_fst.comp (continuousAt_snd.comp (continuousAt_fst.comp hJAc))
  have hcBy : ContinuousAt (fun p => (JB p).1.2.1) (e, z₀) :=
    continuousAt_fst.comp (continuousAt_snd.comp (continuousAt_fst.comp hJBc))
  have hcAv : ContinuousAt (fun p => (JA p).2.1) (e, z₀) :=
    continuousAt_fst.comp (continuousAt_snd.comp hJAc)
  have hcBv : ContinuousAt (fun p => (JB p).2.1) (e, z₀) :=
    continuousAt_fst.comp (continuousAt_snd.comp hJBc)
  have hcAw : ContinuousAt (fun p => (JA p).2.2.2) (e, z₀) :=
    continuousAt_snd.comp (continuousAt_snd.comp (continuousAt_snd.comp hJAc))
  have hcBw : ContinuousAt (fun p => (JB p).2.2.2) (e, z₀) :=
    continuousAt_snd.comp (continuousAt_snd.comp (continuousAt_snd.comp hJBc))
  rw [← hJA0, ← hJB0] at hy hslope hp
  rw [← hJA0] at hzj hs
  rw [← hJB0] at hzj' ht
  have hAin : ∀ᶠ p in 𝓝 (e, z₀), (JA p).1.1 ∈ Ioo (x - δ) (x + δ) := by
    have h1 : Ioo (x - δ) (x + δ) ∈ 𝓝 ((JA (e, z₀)).1.1) := by
      rw [hA0x]
      exact Ioo_mem_nhds (by linarith) (by linarith)
    exact hcAx.tendsto.eventually h1
  have hBin : ∀ᶠ p in 𝓝 (e, z₀), (JB p).1.1 ∈ Ioo (x - δ) (x + δ) := by
    have h1 : Ioo (x - δ) (x + δ) ∈ 𝓝 ((JB (e, z₀)).1.1) := by
      rw [hB0x]
      exact Ioo_mem_nhds (by linarith) (by linarith)
    exact hcBx.tendsto.eventually h1
  have hEy := eventually_ne_and_iff_lt hcAy hcBy hy hp
  have hEs := eventually_ne_and_iff_lt hcAw continuousAt_const hzj hs
  have hEt := eventually_ne_and_iff_lt hcBw continuousAt_const hzj' ht
  have hEslope : ∀ᶠ p in 𝓝 (e, z₀),
      (JB p).2.1 / (JB p).2.2.2 < (JA p).2.1 / (JA p).2.2.2 :=
    (hcBv.div hcBw hzj').eventually_lt (hcAv.div hcAw hzj) hslope
  -- the height of the crossing: the zero of the difference of the abscissas
  obtain ⟨ζ, hζc, hζe, hζ⟩ := exists_zero_of_hasDerivAt_pos
    (D := fun p => (JA p).1.1 - (JB p).1.1)
    (D' := fun p => (JA p).2.1 / (JA p).2.2.2 - (JB p).2.1 / (JB p).2.2.2)
    (by rw [hA0x, hB0x, sub_self])
    (by filter_upwards [hJA, hJB] with p hA hB using hA.2.2.2.1.sub hB.2.2.2.1)
    (by filter_upwards [hJA, hJB] with p hA hB using hA.2.2.2.2.sub hB.2.2.2.2)
    (hEslope.mono fun p hp => sub_pos.mpr hp)
  refine ⟨ζ, hζc, hζe, ?_⟩
  filter_upwards [hζ, hJA, hJB, hstray, IsLevelWord.eventually hG hwL,
    IsLevelWord.eventually hG hwR, hzI, hAin, hBin, hEy, hEs, hEt, hEslope] with p hζp hA hB
    hstr hWL hWR hzp hAx hBx hpy hps hpt hpslope
  obtain ⟨hclL, hsL⟩ := hWL hzp
  obtain ⟨hclR, hsR⟩ := hWR hzp
  obtain ⟨hAj, hAz, hAu, -, -⟩ := hA
  obtain ⟨hBj, hBz, hBu, -, -⟩ := hB
  have hclear' : (G p.1).IsClearLevel x₀ x₁ p.2 := fun jt hjt hz' =>
    ⟨(hclL jt hjt hz').1, (hclR jt hjt hz').2⟩
  -- the points of the level in the window round the crossing are those of the two branches
  have hmid2 : ∀ jt ∈ (G p.1).jets, jt.1.2.2 = p.2 → jt.1.1 ∈ Icc (x - δ) (x + δ) →
      jt = JA p ∨ jt = JB p := by
    intro jt hjt hz' hx'
    obtain ⟨κ, t, ht, rfl⟩ := (mem_jets_iff_comp _).mp hjt
    obtain ⟨n, hn, hcase⟩ := (hPmem κ t).mp (hstr κ t ht hz' hx')
    obtain ⟨hc1, hc2⟩ := comp_sub_int (G p.1) κ t hn
    rcases hcase with ⟨hκ, hU⟩ | ⟨hκ, hU⟩
    · subst hκ
      have h1 := hAu (t - n) hU (by rw [hc1]; exact hz')
      rw [hc1, hc2] at h1
      exact Or.inl h1
    · subst hκ
      have h1 := hBu (t - n) hU (by rw [hc1]; exact hz')
      rw [hc1, hc2] at h1
      exact Or.inr h1
  have hmidset : ∀ jt, jt ∈ (G p.1).levelJets (x - δ) (x + δ) p.2 ↔ jt = JA p ∨ jt = JB p := by
    intro jt
    constructor
    · rintro ⟨hjt, hz', ha, hb⟩
      exact hmid2 jt hjt hz' ⟨ha.le, hb.le⟩
    · rintro (rfl | rfl)
      · exact ⟨hAj, hAz, hAx.1, hAx.2⟩
      · exact ⟨hBj, hBz, hBx.1, hBx.2⟩
  have hsrc : s.src = s.left ++ ([g.2.1, g.2.2] ++ s.right) := by
    rw [Slab.src, hg]
    rfl
  have htgt : s.tgt = s.left ++ ([g.2.2, g.2.1] ++ s.right) := by
    rw [Slab.tgt, hg]
    rfl
  refine ⟨fun hzζ => ?_, fun hzζ => ?_, fun hzζ => ?_⟩
  · -- at the height of the crossing
    have hxeq : (JA p).1.1 = (JB p).1.1 := sub_eq_zero.mp (hζp.1 hzζ)
    refine ⟨hclear', (JA p).1.1, by linarith [hAx.1], by linarith [hAx.2], ?_, ?_, ?_⟩
    · rw [hg]
      refine ⟨JA p, hAj, JB p, hBj, Prod.ext rfl hAz, Prod.ext hxeq.symm hBz, hpy.1,
        fun jt hjt hq => ?_, hps.1, hpt.1, hpslope, hpy.2, hps.2, hpt.2⟩
      have h1 : jt.1.1 = (JA p).1.1 := (congrArg Prod.fst hq : (proj jt.1).1 = (JA p).1.1)
      have h2 : jt.1.2.2 = p.2 :=
        (congrArg Prod.snd hq : (proj jt.1).2 = ((JA p).1.1, p.2).2)
      exact (hmid2 jt hjt h2 ⟨by rw [h1]; exact hAx.1.le, by rw [h1]; exact hAx.2.le⟩).imp
        (congrArg Prod.fst) (congrArg Prod.fst)
    · refine isStrandWord_of_levelJets_eq hsL (Set.ext fun jt => ⟨?_, ?_⟩)
      · rintro ⟨hjt, hz', ha, hb⟩
        rcases lt_or_ge jt.1.1 (x - δ) with h | h
        · exact ⟨hjt, hz', ha, h⟩
        · rcases hmid2 jt hjt hz' ⟨h, by linarith [hAx.2]⟩ with rfl | rfl
          · exact absurd hb (lt_irrefl _)
          · exact absurd hb (by rw [hxeq]; exact lt_irrefl _)
      · rintro ⟨hjt, hz', ha, hb⟩
        exact ⟨hjt, hz', ha, by linarith [hAx.1]⟩
    · refine isStrandWord_of_levelJets_eq hsR (Set.ext fun jt => ⟨?_, ?_⟩)
      · rintro ⟨hjt, hz', ha, hb⟩
        rcases lt_or_ge (x + δ) jt.1.1 with h | h
        · exact ⟨hjt, hz', h, hb⟩
        · rcases hmid2 jt hjt hz' ⟨by linarith [hAx.1], h⟩ with rfl | rfl
          · exact absurd ha (lt_irrefl _)
          · exact absurd ha (by rw [hxeq]; exact lt_irrefl _)
      · rintro ⟨hjt, hz', ha, hb⟩
        exact ⟨hjt, hz', by linarith [hAx.2], hb⟩
  · -- below the crossing the first branch is on the left
    have hlt : (JA p).1.1 < (JB p).1.1 := sub_neg.mp (hζp.2.1 hzζ)
    refine ⟨hclear', ?_⟩
    rw [hsrc]
    have hpair := isStrandWord_pair hmidset hlt hps.1 hpt.1
    rw [← eq_decide_of_iff hps.2, ← eq_decide_of_iff hpt.2] at hpair
    exact hsL.append
      (hpair.append hsR (by linarith) (by linarith) fun jt hjt hz' => (hclR jt hjt hz').1)
      (by linarith) (by linarith) fun jt hjt hz' => (hclL jt hjt hz').2
  · -- above the crossing the first branch is on the right
    have hlt : (JB p).1.1 < (JA p).1.1 := sub_pos.mp (hζp.2.2 hzζ)
    refine ⟨hclear', ?_⟩
    rw [htgt]
    have hpair := isStrandWord_pair (fun jt => (hmidset jt).trans or_comm) hlt hpt.1 hps.1
    rw [← eq_decide_of_iff hpt.2, ← eq_decide_of_iff hps.2] at hpair
    exact hsL.append
      (hpair.append hsR (by linarith) (by linarith) fun jt hjt hz' => (hclR jt hjt hz').1)
      (by linarith) (by linarith) fun jt hjt hz' => (hclL jt hjt hz').2

end TangleB
