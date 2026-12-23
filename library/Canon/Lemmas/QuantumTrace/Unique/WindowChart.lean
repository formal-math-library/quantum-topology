/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Unique.AngleBand
import Canon.Lemmas.QuantumTrace.Unique.CrossingChart

/-!
# Existence of a chart along a window of a curve of a diagram

Every curve of a diagram of a stated tangle over a triangulated surface, all of whose curves lie
in one face, has a *window with a chart* (`Skein.IsWindowChart`): a short piece of the curve,
about a time which is no time of a crossing, with a chart of the plane of barycentric
coordinates in which the piece is the first axis and which no other piece of the diagram meets.
The chart is the corner map (`Skein.cornerChart`) of the curve with the straight line through
its point in the direction of the quarter turn of its velocity.

## Main results

* `Skein.IsTangleDiagram.exists_mem_Ioo_forall_eq`: a curve of a diagram has a time strictly
  between `0` and `1` which is no time of a crossing.
* `Skein.IsTangleDiagram.exists_forall_dist_lt_imp_sameParam_of_forall_eq`: near a point which
  the diagram passes once there is only the branch through it.
* `Skein.IsTangleDiagram.exists_isWindowChart`: a chart along a window.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Skein

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {n m : ℕ}
  {lam : Surface.IdealTriangulation S F E} {g : Fin n → F} {y : Fin n → ℝ → Fin 3 → ℝ}
  {f : Fin m → F} {x : Fin m → ℝ → Fin 3 → ℝ}

/-- **A time which is no time of a crossing.**  Every curve of a diagram all of whose curves lie
in one face has a time strictly between `0` and `1` whose point is passed by the diagram only
once. -/
theorem IsTangleDiagram.exists_mem_Ioo_forall_eq [Subsingleton F]
    (hd : IsTangleDiagram lam g y f x) (k₀ : Fin n ⊕ Fin m) :
    ∃ s₀ ∈ Ioo (0 : ℝ) 1, ∀ (k : Fin n ⊕ Fin m) (τ : ℝ), τ ∈ diagramDom n m k →
      diagramCurve y x k τ = diagramCurve y x k₀ s₀ → (k, τ) = (k₀, s₀) := by
  by_contra hcon
  push Not at hcon
  have hdom : ∀ s ∈ Ioo (0 : ℝ) 1, s ∈ diagramDom n m k₀ := by
    intro s hs
    cases k₀ with
    | inl i => exact ⟨hs.1.le, hs.2⟩
    | inr j => exact ⟨hs.1.le, hs.2.le⟩
  set φ : ℝ → F × (Fin 3 → ℝ) := fun s => (diagramFace g f k₀, diagramCurve y x k₀ s) with hφ
  -- every time of `(0, 1)` is a time of a crossing
  have hmaps : ∀ s ∈ Ioo (0 : ℝ) 1, φ s ∈ diagramCrossings g y f x := by
    intro s hs
    obtain ⟨k, τ, hτ, heq, hne⟩ := hcon s hs
    exact ⟨k₀, k, s, τ, hdom s hs, hτ, fun h => hne h.symm, rfl,
      Prod.ext (Subsingleton.elim _ _) heq⟩
  -- but the curve passes at most twice through a point
  have hfib : ∀ P, (Ioo (0 : ℝ) 1 ∩ φ ⁻¹' {P}).Finite := by
    intro P
    by_contra hinf
    have hinf : (Ioo (0 : ℝ) 1 ∩ φ ⁻¹' {P}).Infinite := hinf
    obtain ⟨a, ha⟩ := hinf.nonempty
    have h2 := hinf.sdiff (finite_singleton a)
    obtain ⟨b, hb, hba⟩ := h2.nonempty
    have h3 := h2.sdiff (finite_singleton b)
    obtain ⟨c, ⟨hc, hca⟩, hcb⟩ := h3.nonempty
    have ea : diagramCurve y x k₀ a = P.2 := congrArg Prod.snd ha.2
    have eb : diagramCurve y x k₀ b = P.2 := congrArg Prod.snd hb.2
    have ec : diagramCurve y x k₀ c = P.2 := congrArg Prod.snd hc.2
    rcases hd.double k₀ k₀ k₀ a b c (hdom a ha.1) (hdom b hb.1) (hdom c hc.1) rfl rfl
      (ea.trans eb.symm) (eb.trans ec.symm) with h | h | h
    · exact hba (congrArg Prod.snd h).symm
    · exact hcb (congrArg Prod.snd h).symm
    · exact hca (congrArg Prod.snd h).symm
  exact Ioo_infinite zero_lt_one ((hd.finite.biUnion fun P _ => hfib P).subset fun s hs =>
    mem_iUnion₂.2 ⟨φ s, hmaps s hs, hs, rfl⟩)

/-- **The curves of a diagram near a point which is passed once.**  A point of a curve of the
diagram that is close to such a point has its parameter close to the time of the point, up to
the period of a closed curve. -/
theorem IsTangleDiagram.exists_forall_dist_lt_imp_sameParam_of_forall_eq
    (hd : IsTangleDiagram lam g y f x) {k₀ : Fin n ⊕ Fin m} {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hone : ∀ (k : Fin n ⊕ Fin m) (τ : ℝ), τ ∈ diagramDom n m k →
      diagramCurve y x k τ = diagramCurve y x k₀ s₀ → (k, τ) = (k₀, s₀)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (k : Fin n ⊕ Fin m) (τ : ℝ), τ ∈ diagramDom n m k →
      dist (diagramCurve y x k τ) (diagramCurve y x k₀ s₀) < δ →
      ∃ s, |s - s₀| < ε ∧ KRel.SameParam k k₀ τ s := by
  set Near : Fin n ⊕ Fin m → ℝ → Prop := fun k τ => ∃ s, |s - s₀| < ε ∧ KRel.SameParam k k₀ τ s
  -- being near the time is an open condition
  have hopen : ∀ k, IsOpen {τ | Near k τ} := by
    intro k
    rw [Metric.isOpen_iff]
    rintro τ ⟨s, hs, hsp⟩
    refine ⟨ε - |s - s₀|, by linarith, fun σ hσ => ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hσ
    refine ⟨s + (σ - τ), ?_, ?_⟩
    · calc |s + (σ - τ) - s₀| = |(s - s₀) + (σ - τ)| := by ring_nf
        _ ≤ |s - s₀| + |σ - τ| := abs_add_le _ _
        _ < ε := by linarith
    · obtain ⟨hk, h | ⟨hl, z, hz⟩⟩ := hsp
      · exact ⟨hk, Or.inl (by rw [← h]; ring)⟩
      · exact ⟨hk, Or.inr ⟨hl, z, by rw [hz]; ring⟩⟩
  -- a parameter in `[0, 1]` over the point is the time of the point
  have hnear : ∀ k, ∀ τ ∈ Icc (0 : ℝ) 1,
      diagramCurve y x k τ = diagramCurve y x k₀ s₀ → Near k τ := by
    intro k τ hτ hτp
    by_cases hmem : τ ∈ diagramDom n m k
    · obtain ⟨hk, hτs⟩ := Prod.mk.inj (hone k τ hmem hτp)
      exact ⟨s₀, by simpa using hε, hk ▸ hτs ▸ KRel.SameParam.rfl⟩
    · cases k with
      | inr j => exact absurd hτ hmem
      | inl i =>
        have hτ1 : τ = 1 := le_antisymm hτ.2 (not_lt.1 fun h => hmem ⟨hτ.1, h⟩)
        have h0 : diagramCurve y x (Sum.inl i) 0 = diagramCurve y x k₀ s₀ := by
          rw [← hτp, hτ1]
          have h := (hd.isFaceLoop i).periodic 0
          rw [zero_add] at h
          exact h.symm
        have h := congrArg Prod.snd (hone (Sum.inl i) 0 ⟨le_rfl, zero_lt_one⟩ h0)
        exact absurd h hs₀.ne
  -- the bound for one curve, by compactness
  have hbound : ∀ k, ∃ δ > 0, ∀ τ ∈ Icc (0 : ℝ) 1,
      dist (diagramCurve y x k τ) (diagramCurve y x k₀ s₀) < δ → Near k τ := by
    intro k
    have hcomp : IsCompact (Icc (0 : ℝ) 1 ∩ {τ | Near k τ}ᶜ) :=
      isCompact_Icc.inter_right (hopen k).isClosed_compl
    rcases (Icc (0 : ℝ) 1 ∩ {τ | Near k τ}ᶜ).eq_empty_or_nonempty with hemp | hne'
    · refine ⟨1, one_pos, fun τ hτ _ => ?_⟩
      by_contra hn
      have hmem : τ ∈ Icc (0 : ℝ) 1 ∩ {τ | Near k τ}ᶜ := ⟨hτ, hn⟩
      rw [hemp] at hmem
      exact hmem
    · have hcont : ContinuousOn
          (fun τ => dist (diagramCurve y x k τ) (diagramCurve y x k₀ s₀))
          (Icc (0 : ℝ) 1 ∩ {τ | Near k τ}ᶜ) :=
        ((hd.contDiff_diagramCurve k).continuous.dist continuous_const).continuousOn
      obtain ⟨τ₀, hτ₀, hmin⟩ := hcomp.exists_isMinOn hne' hcont
      refine ⟨dist (diagramCurve y x k τ₀) (diagramCurve y x k₀ s₀), ?_, fun τ hτ hlt => ?_⟩
      · exact lt_of_le_of_ne dist_nonneg fun h0 =>
          hτ₀.2 (hnear k τ₀ hτ₀.1 (dist_eq_zero.1 h0.symm))
      · by_contra hn
        exact absurd (hmin ⟨hτ, hn⟩) (not_le.2 hlt)
  choose δ hδ hP using hbound
  refine ⟨Finset.univ.inf' ⟨k₀, Finset.mem_univ _⟩ δ,
    (Finset.lt_inf'_iff _).2 fun k _ => hδ k, fun k τ hτ hlt => ?_⟩
  have hτ' : τ ∈ Icc (0 : ℝ) 1 := by
    cases k with
    | inl i => exact ⟨hτ.1, hτ.2.le⟩
    | inr j => exact hτ
  exact hP k τ hτ' (hlt.trans_le (Finset.inf'_le δ (Finset.mem_univ k)))

/-- **Existence of a chart along a window.**  Every curve of a diagram all of whose curves lie
in one face has a window with a chart (`Skein.IsWindowChart`).  The chart is the map
`(u, v) ↦ γ (s₀ + ℓ u) + (ℓ v) • baryTurn (γ' s₀)` at a time `s₀` of the curve `γ`, strictly
between `0` and `1`, which is no time of a crossing, for a small scale `ℓ`. -/
theorem IsTangleDiagram.exists_isWindowChart [Subsingleton F]
    (hd : IsTangleDiagram lam g y f x) (k₀ : Fin n ⊕ Fin m) :
    ∃ (κ : ℝ × ℝ → Fin 3 → ℝ) (s₀ ℓ : ℝ), IsWindowChart y x κ k₀ s₀ ℓ := by
  obtain ⟨s₀, hs₀, hone⟩ := hd.exists_mem_Ioo_forall_eq k₀
  set γ := diagramCurve y x k₀ with hγ
  have hc : ContDiff ℝ ∞ γ := hd.contDiff_diagramCurve k₀
  -- the velocity at the time `s₀` and its quarter turn
  set w : Fin 3 → ℝ := deriv γ s₀ with hw
  have hwsum : w 0 + w 1 + w 2 = 0 := deriv_sum_eq_zero hc (hd.sum_diagramCurve k₀) s₀
  have hwne : w 1 ≠ 0 ∨ w 2 ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    have h0 : w 0 = 0 := by linarith [hcon.1, hcon.2]
    have hall : ∀ i, deriv (fun s => γ s i) s₀ = 0 := by
      intro i
      have hd' : HasDerivAt γ w s₀ := (hc.differentiable (by simp)).differentiableAt.hasDerivAt
      rw [(hasDerivAt_pi.1 hd' i).deriv]
      fin_cases i
      · exact h0
      · exact hcon.1
      · exact hcon.2
    cases k₀ with
    | inl i =>
      obtain ⟨j, hj⟩ := (hd.isFaceLoop i).deriv_ne s₀
      exact hj (hall j)
    | inr i =>
      obtain ⟨j, hj⟩ := (hd.isFaceStrand i).deriv_ne s₀ ⟨hs₀.1.le, hs₀.2.le⟩
      exact hj (hall j)
  set N : Fin 3 → ℝ := baryTurn w with hN
  have hN0 : N 0 = w 2 - w 1 := rfl
  have hN1 : N 1 = w 0 - w 2 := rfl
  have hN2 : N 2 = w 1 - w 0 := rfl
  have hD0 : 0 < w 1 * N 2 - w 2 * N 1 := by
    have e : w 1 * N 2 - w 2 * N 1 = w 1 ^ 2 + w 2 ^ 2 + (w 1 + w 2) ^ 2 := by
      rw [hN1, hN2]
      have h0 : w 0 = -(w 1 + w 2) := by linarith
      rw [h0]
      ring
    rw [e]
    rcases hwne with h | h
    · have := pow_pos (abs_pos.2 h) 2
      rw [sq_abs] at this
      positivity
    · have := pow_pos (abs_pos.2 h) 2
      rw [sq_abs] at this
      positivity
  -- the straight line through the point along the quarter turn
  set γ₂ : ℝ → Fin 3 → ℝ := fun t => γ s₀ + t • N with hγ₂
  have hc₂ : ContDiff ℝ ∞ γ₂ := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hderiv₂ : ∀ t, deriv γ₂ t = N := by
    intro t
    have h : HasDerivAt γ₂ ((1 : ℝ) • N) t := ((hasDerivAt_id t).smul_const N).const_add (γ s₀)
    rw [h.deriv, one_smul]
  have hγ₂0 : γ₂ 0 = γ s₀ := by
    rw [hγ₂]
    simp
  have hli : LinearIndependent ℝ ![deriv γ s₀, deriv γ₂ 0] := by
    rw [hderiv₂ 0, LinearIndependent.pair_iff]
    intro a b hab
    have h1 := congrFun hab 1
    have h2 := congrFun hab 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2
    have ha : a * (w 1 * N 2 - w 2 * N 1) = 0 := by linear_combination N 2 * h1 - N 1 * h2
    have hb : b * (w 1 * N 2 - w 2 * N 1) = 0 := by linear_combination w 1 * h2 - w 2 * h1
    exact ⟨(mul_eq_zero.1 ha).resolve_right hD0.ne', (mul_eq_zero.1 hb).resolve_right hD0.ne'⟩
  -- the Jacobian, the coordinates and the distance near `(s₀, 0)`
  set D : ℝ × ℝ → ℝ := fun p =>
    deriv γ p.1 1 * deriv γ₂ p.2 2 - deriv γ p.1 2 * deriv γ₂ p.2 1 with hD
  have hDc : Continuous D := by
    have e₁ : Continuous (deriv γ) := hc.continuous_deriv (by simp)
    have e₂ : Continuous (deriv γ₂) := hc₂.continuous_deriv (by simp)
    have a : ∀ i, Continuous fun p : ℝ × ℝ => deriv γ p.1 i := fun i =>
      (continuous_apply i).comp (e₁.comp continuous_fst)
    have b : ∀ i, Continuous fun p : ℝ × ℝ => deriv γ₂ p.2 i := fun i =>
      (continuous_apply i).comp (e₂.comp continuous_snd)
    exact ((a 1).mul (b 2)).sub ((a 2).mul (b 1))
  have hDpos : 0 < D (s₀, 0) := by
    change 0 < deriv γ s₀ 1 * deriv γ₂ 0 2 - deriv γ s₀ 2 * deriv γ₂ 0 1
    rw [hderiv₂ 0]
    exact hD0
  have hev1 : ∀ᶠ p in 𝓝 ((s₀, 0) : ℝ × ℝ), 0 < D p :=
    hDc.continuousAt.eventually (lt_mem_nhds hDpos)
  set K : ℝ × ℝ → Fin 3 → ℝ := fun p => γ p.1 + γ₂ p.2 - γ s₀ with hK
  have hKc : Continuous K :=
    ((hc.continuous.comp continuous_fst).add (hc₂.continuous.comp continuous_snd)).sub
      continuous_const
  have hK0 : K (s₀, 0) = γ s₀ := by
    change γ s₀ + γ₂ 0 - γ s₀ = γ s₀
    rw [hγ₂0, add_sub_cancel_right]
  have hev2 : ∀ᶠ p in 𝓝 ((s₀, 0) : ℝ × ℝ), ∀ i, 0 < K p i := by
    rw [eventually_all]
    intro i
    have hi : ContinuousAt (fun p => K p i) (s₀, 0) :=
      ((continuous_apply i).comp hKc).continuousAt
    have h0 : 0 < K (s₀, 0) i := by
      rw [hK0]
      exact hd.diagramCurve_pos (fun _ => hs₀) i
    exact hi.eventually (lt_mem_nhds h0)
  -- injectivity, and the diagram stays away
  obtain ⟨ε₀, hε₀, hinj⟩ := exists_injOn_add_of_linearIndependent hc hc₂ hli
  obtain ⟨δ, hδ, hiso⟩ := hd.exists_forall_dist_lt_imp_sameParam_of_forall_eq hs₀.1 hone hε₀
  have hev3 : ∀ᶠ p in 𝓝 ((s₀, 0) : ℝ × ℝ), dist (K p) (γ s₀) < δ := by
    have hi : ContinuousAt (fun p => dist (K p) (γ s₀)) (s₀, 0) :=
      (hKc.dist continuous_const).continuousAt
    have h0 : dist (K (s₀, 0)) (γ s₀) < δ := by
      rw [hK0, dist_self]
      exact hδ
    exact hi.eventually (gt_mem_nhds h0)
  obtain ⟨ε₁, hε₁, hbox⟩ := Metric.mem_nhds_iff.1 (hev1.and (hev2.and hev3))
  -- the scale
  set c : ℝ := min (min ε₀ ε₁) (min s₀ (1 - s₀)) / 5 with hcdef
  have hm : 0 < min (min ε₀ ε₁) (min s₀ (1 - s₀)) :=
    lt_min (lt_min hε₀ hε₁) (lt_min hs₀.1 (by linarith [hs₀.2]))
  have hcpos : 0 < c := by positivity
  have h4ε₀ : 4 * c < ε₀ := by
    have := (min_le_left (min ε₀ ε₁) (min s₀ (1 - s₀))).trans (min_le_left ε₀ ε₁)
    rw [hcdef]; linarith
  have h4ε₁ : 4 * c < ε₁ := by
    have := (min_le_left (min ε₀ ε₁) (min s₀ (1 - s₀))).trans (min_le_right ε₀ ε₁)
    rw [hcdef]; linarith
  have h4s : 4 * c < s₀ ∧ 4 * c < 1 - s₀ := by
    have h1 := (min_le_right (min ε₀ ε₁) (min s₀ (1 - s₀))).trans (min_le_left s₀ (1 - s₀))
    have h2 := (min_le_right (min ε₀ ε₁) (min s₀ (1 - s₀))).trans (min_le_right s₀ (1 - s₀))
    rw [hcdef]
    exact ⟨by linarith, by linarith⟩
  have hb₁ : ∀ u ∈ Icc (-4 : ℝ) 4, |s₀ + c * u - s₀| ≤ 4 * c := by
    intro u hu
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hcpos, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.2 hu) hcpos.le
  have hb₂ : ∀ v ∈ Icc (-3 : ℝ) 3, |0 + c * v - 0| ≤ 4 * c := by
    intro v hv
    rw [sub_zero, zero_add, abs_mul, abs_of_pos hcpos, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩) hcpos.le
  have hmem : ∀ u ∈ Icc (-4 : ℝ) 4, ∀ v ∈ Icc (-3 : ℝ) 3,
      ((s₀ + c * u, 0 + c * v) : ℝ × ℝ) ∈ Metric.ball ((s₀, 0) : ℝ × ℝ) ε₁ := by
    intro u hu v hv
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨(hb₁ u hu).trans_lt h4ε₁, (hb₂ v hv).trans_lt h4ε₁⟩
  refine ⟨cornerChart γ γ₂ s₀ 0 c c, s₀, c, ?_⟩
  refine
    { pos_scale := hcpos
      window := ⟨by linarith [h4s.1], by linarith [h4s.2]⟩
      contDiff := contDiff_cornerChart hc hc₂ _ _ _ _
      injOn := ?_
      pos := fun u hu v hv i => (hbox (hmem u hu v hv)).2.1 i
      sum_eq := ?_
      jac_pos := ?_
      axis := ?_
      column := ?_ }
  · rintro ⟨u, v⟩ ⟨hu, hv⟩ ⟨u', v'⟩ ⟨hu', hv'⟩ h
    have h' : γ (s₀ + c * u) + γ₂ (0 + c * v) = γ (s₀ + c * u') + γ₂ (0 + c * v') :=
      sub_left_injective h
    obtain ⟨e₁, e₂⟩ := hinj _ _ _ _ ((hb₁ u hu).trans_lt h4ε₀) ((hb₂ v hv).trans_lt h4ε₀)
      ((hb₁ u' hu').trans_lt h4ε₀) ((hb₂ v' hv').trans_lt h4ε₀) h'
    exact Prod.ext (mul_left_cancel₀ hcpos.ne' (add_left_cancel e₁))
      (mul_left_cancel₀ hcpos.ne' (add_left_cancel e₂))
  · intro u _ v _
    have e₁ := hd.sum_diagramCurve k₀ (s₀ + c * u)
    have e₃ := hd.sum_diagramCurve k₀ s₀
    simp only [cornerChart, hγ₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hN0,
      hN1, hN2]
    linarith
  · intro u hu v hv
    rw [planeJac_cornerChart hc hc₂]
    exact mul_pos (mul_pos hcpos hcpos) (hbox (hmem u hu v hv)).1
  · intro u _
    change γ (s₀ + c * u) + γ₂ (0 + c * 0) - γ s₀ = γ (s₀ + c * u)
    rw [mul_zero, add_zero, hγ₂0, add_sub_cancel_right]
  · intro k τ hτ u hu v hv hκ
    have hκ' : diagramCurve y x k τ = γ (s₀ + c * u) + γ₂ (0 + c * v) - γ s₀ := hκ
    have hdist : dist (diagramCurve y x k τ) (γ s₀) < δ := by
      rw [hκ']
      exact (hbox (hmem u hu v hv)).2.2
    obtain ⟨s, hs, hsp⟩ := hiso k τ hτ hdist
    have e : diagramCurve y x k τ = γ s := hd.diagramCurve_eq_of_sameParam hsp
    have h' : γ s + γ₂ 0 = γ (s₀ + c * u) + γ₂ (0 + c * v) := by
      rw [← e, hκ', hγ₂0, sub_add_cancel]
    obtain ⟨e₁, e₂⟩ := hinj _ _ _ _ hs (by rw [sub_self, abs_zero]; exact hε₀)
      ((hb₁ u hu).trans_lt h4ε₀) ((hb₂ v hv).trans_lt h4ε₀) h'
    refine ⟨?_, e₁ ▸ hsp⟩
    have h0 : c * v = 0 := by linarith
    exact (mul_eq_zero.1 h0).resolve_left hcpos.ne'

end Skein
