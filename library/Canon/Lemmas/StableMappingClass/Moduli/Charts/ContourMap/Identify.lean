/-
The contour parameters of a family member that is a model cover in disguise.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.ContourValues
import Canon.Lemmas.StableMappingClass.Moduli.Charts.ContourMap.Model

/-!
# The contour parameters are the parameters of an isomorphic model cover

If a biholomorphic map from the model curve of `w'`, near the identity on the collars and
respecting marks and kept nodes, carries the model cover to the member at `q` of a family, then
`w'` is the value at `q` of `CoverDiscs.contourParam`: the contour integrals see the critical
values inside each model.

## Main results

* `CoverDiscs.contourParam_eq`.
-/

open Set Metric Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli.CoverDiscs

variable {g n : ℕ} {C : StableNodalCurve g n} {F : CoverDiscs C} {V : Type}
  {f : C.carrier → ℂ} {P : Finset C.carrier} {r : ℂ} {pole : P → V → C.carrier}
  {G : ∀ (q : Param F.crit C.nodes n × V) (hq : ‖q.1‖ < 1 / 8), F.Carrier q.1 hq → ℂ}
  {O : Set (Param F.crit C.nodes n × V)}

/-- Integrals over the circle of radius `3 / 2` do not change when the function is changed away
from it. -/
theorem integral_congr_eventuallyEq {Φ Ψ : ℂ → ℂ} (K : (ℂ → ℂ) → ℂ → ℂ)
    (hK : ∀ u, Φ =ᶠ[𝓝 u] Ψ → K Φ u = K Ψ u) (h : ∀ u : ℂ, ‖u‖ = 3 / 2 → Φ =ᶠ[𝓝 u] Ψ) :
    (∮ u in C(0, 3 / 2), K Φ u) = ∮ u in C(0, 3 / 2), K Ψ u :=
  circleIntegral.integral_congr (by norm_num) fun u hu => hK u (h u (by simpa using hu))

/-- In a neck the circles of radius `3 / 2` and of the opposite side bound a part of the model. -/
theorem mem_pieceDom_of_annulus {w : Param F.crit C.nodes n} (hw : ‖w‖ < 1 / 8)
    {k : Fin C.nodes} {u : ℂ} (h0 : u ≠ 0) (h₁ : ‖(w.2.1 k).2‖ / (3 / 2) ≤ ‖u‖)
    (h₂ : ‖u‖ ≤ 3 / 2) : u ∈ pieceDom w (.inr (k, false) : Cut F.crit C.nodes) := by
  obtain ⟨hd, ht⟩ := Param.norm_node_lt hw k
  refine ⟨Or.inr ⟨h0, rfl⟩, ?_⟩
  have hu : 0 < ‖u‖ := norm_pos_iff.2 h0
  rw [div_le_iff₀ (by norm_num)] at h₁
  have hsum : ‖u‖ + ‖(w.2.1 k).2 / u‖ ≤ 3 / 2 + ‖(w.2.1 k).2‖ * (2 / 3) := by
    rw [norm_div, ← le_sub_iff_add_le', div_le_iff₀ hu]
    nlinarith [mul_nonneg (sub_nonneg.2 h₂) (sub_nonneg.2 h₁)]
  have h3 := norm_add_le (u + (w.2.1 k).2 / u) (w.2.1 k).1
  have h4 := norm_add_le u ((w.2.1 k).2 / u)
  show ‖u + (w.2.1 k).2 / u + (w.2.1 k).1‖ < 2
  linarith

variable [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **The contour parameters of a member are the parameters of the model cover that it is.** -/
theorem contourParam_eq (hF : F.Normalises f P r) (hG : F.IsCoverFamily f P r pole G O)
    {q : Param F.crit C.nodes n × V} (hq : q ∈ O) {hqw : ‖q.1‖ < 1 / 8}
    (hsmall : ‖q.1‖ < 1 / 32) {w' : Param F.crit C.nodes n} {hw' : ‖w'‖ < 1 / 8}
    (hsmall' : ‖w'‖ < 1 / 32) (e : F.Carrier w' hw' ≃ₜ F.Carrier q.1 hqw)
    (hed : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e) (hed' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e.symm)
    (hnear : F.IsNearId e)
    (hcomm : ∀ x, G q hqw (e x) = F.coverFun f r w' hw' x)
    (hmark : ∀ i, e (F.markPoint w' hw' i) = F.markPoint q.1 hqw i)
    (hnode : ∀ k, (w'.2.1 k).2 = 0 → ∀ b, ∃ k' b', (q.1.2.1 k').2 = 0 ∧
      e (F.specialPoint w' hw' (.inr (k, b))) = F.specialPoint q.1 hqw (.inr (k', b'))) :
    F.contourParam f r (F.coreValue G) q = w' := by
  have hr : r ≠ 0 := hF.scale_ne_zero
  have hsame := hnear.sameNodes hsmall' hnode
  -- the images of the special points, their values, and the critical points of the member
  have himg : ∀ s : Cut F.crit C.nodes, ∃ (u : ℂ) (h : u ∈ pieceDom q.1 (pieceSource q.1 s)),
      pieceRadius q.1 (pieceSource q.1 s) u < 11 / 8 ∧
      e (F.specialPoint w' hw' s) = F.ofPiece q.1 hqw ⟨_, shift_add_mem h⟩ ∧
      F.modelValue G q (pieceSource q.1 s) u =
        F.pieceFun f r w' (pieceSource w' s) (F.specialValue w' s) := by
    intro s
    obtain ⟨u, hu, hlt, he⟩ :=
      hnear.exists_mem_model hsmall' s (F.specialPoint_mem_inner w' hw' s)
    refine ⟨u, hu, hlt, he, ?_⟩
    rw [modelValue_eq hqw hu, ← he, hcomm, hF.coverFun_specialPoint hw']
  choose U hU hUr hUe hUv using himg
  have hzero : ∀ (p : Cut F.crit C.nodes) (u : ℂ), u ∈ pieceDom q.1 p →
      deriv (F.modelValue G q p) u = 0 → ∃ s : Cut F.crit C.nodes,
        (∀ k b, s = .inr (k, b) → (w'.2.1 k).2 ≠ 0) ∧ pieceSource q.1 s = p ∧ U s = u := by
    intro p u hu h0
    obtain ⟨s, hs, he⟩ := (F.deriv_modelValue_iff hF hG hq hed hed' hcomm hu).1.1 h0
    have h := congrArg Subtype.val ((F.model q.1 hqw).inr_injective ((hUe s).symm.trans he))
    simp only at h
    have hp : pieceSource q.1 s = p :=
      piece_unique hqw (y := F.shift p + u) (by rw [← h, add_sub_cancel_left]; exact hU s)
        (by rwa [add_sub_cancel_left])
    rw [hp, add_right_inj] at h
    exact ⟨s, hs, hp, h⟩
  have hcrit : ∀ s : Cut F.crit C.nodes, (∀ k b, s = .inr (k, b) → (w'.2.1 k).2 ≠ 0) →
      deriv (F.modelValue G q (pieceSource q.1 s)) (U s) = 0 ∧
        deriv (deriv (F.modelValue G q (pieceSource q.1 s))) (U s) ≠ 0 := by
    intro s hs
    have h := F.deriv_modelValue_iff hF hG hq hed hed' hcomm (hU s)
    have h0 := h.1.2 ⟨s, hs, hUe s⟩
    exact ⟨h0, h.2 h0⟩
  have hd : ∀ p, DifferentiableOn ℂ (F.modelValue G q p) (pieceDom q.1 p) :=
    hG.differentiableOn_modelValue hq
  refine Prod.ext (funext fun j => ?_) (Prod.ext (funext fun k => ?_) (funext fun i => ?_))
  · -- a critical point
    set Φ := F.modelValue G q (.inl j)
    have hdj := Param.norm_crit_lt hsmall j
    have hball : closedBall (0 : ℂ) (3 / 2) ⊆ pieceDom q.1 (.inl j : Cut F.crit C.nodes) :=
      fun u hu => by
        rw [mem_closedBall_zero_iff] at hu
        refine ⟨trivial, ?_⟩
        show Real.sqrt ‖u ^ 2 + q.1.1 j‖ < 2
        rw [Real.sqrt_lt' two_pos]
        have := norm_add_le (u ^ 2) (q.1.1 j)
        rw [norm_pow] at this
        nlinarith [norm_nonneg u]
    have hu0 : ‖U (.inl j)‖ < 3 / 2 := by
      have h : Real.sqrt ‖U (.inl j) ^ 2 + q.1.1 j‖ < 11 / 8 := hUr (.inl j)
      rw [Real.sqrt_lt' (by norm_num)] at h
      have := norm_sub_norm_le (U (.inl j) ^ 2) (-q.1.1 j)
      rw [norm_neg, sub_neg_eq_add, norm_pow] at this
      nlinarith [norm_nonneg (U (.inl j))]
    have hval := circleIntegral_pow_mul_logDeriv_deriv (isOpen_pieceDom _ _) hball (hd _) hu0
      (hcrit (.inl j) (by simp)).1 (hcrit (.inl j) (by simp)).2 (fun z hz h0 => by
        obtain ⟨s, -, hs, rfl⟩ := hzero _ z (hball hz) h0
        rcases s with j' | ⟨k', b'⟩ <;>
          simp only [pieceSource, Sum.inl.injEq, reduceCtorEq] at hs
        rw [hs]) 1
    simp only [pow_one] at hval
    have hint := integral_congr_eventuallyEq (fun Φ u => Φ u * deriv (deriv Φ) u / deriv Φ u)
      (fun u h => by rw [h.self_of_nhds, h.deriv_eq, h.deriv.deriv_eq]) fun u hu =>
        collarValue_eventuallyEq (F := F) (G := G) (q := q) hqw (p := .inl j) (by simp) hu
    show (_ - _) / r ^ 2 = w'.1 j
    rw [hint, hval, show F.modelValue G q (.inl j) (U (.inl j)) = _ from hUv (.inl j)]
    simp only [pieceSource, pieceFun, specialValue]
    field_simp
    ring
  · -- a node
    set R : ℝ := 3 / 2
    obtain ⟨hδ, ht⟩ := Param.norm_node_lt hsmall k
    set a := f (F.center (.inl (.inr (k, false))))
    set t := (q.1.2.1 k).2
    set δ' := (w'.2.1 k).1
    set t' := (w'.2.1 k).2
    suffices hS : ∃ σ : ℂ, σ ^ 2 = t' ∧ ∀ m : ℕ, (2 * Real.pi * Complex.I)⁻¹ *
        ((∮ u in C(0, R), F.collarValue (F.coreValue G) (.inr (k, false)) q u ^ m *
            deriv (fun z => z * deriv (F.collarValue (F.coreValue G) (.inr (k, false)) q) z) u /
              (u * deriv (F.collarValue (F.coreValue G) (.inr (k, false)) q) u)) +
          ∮ u in C(0, R), F.collarValue (F.coreValue G) (.inr (k, true)) q u ^ m *
            deriv (fun z => z * deriv (F.collarValue (F.coreValue G) (.inr (k, true)) q) z) u /
              (u * deriv (F.collarValue (F.coreValue G) (.inr (k, true)) q) u)) =
        (a + r * (2 * σ + δ')) ^ m + (a + r * (-(2 * σ) + δ')) ^ m by
      obtain ⟨σ, hσ, hS⟩ := hS
      refine Prod.ext ?_ ?_
      · show (_ / 2 - a) / r = δ'
        beta_reduce
        rw [hS 1]
        field_simp
        ring
      · show (2 * _ - _ ^ 2) / (16 * r ^ 2) = t'
        beta_reduce
        rw [hS 1, hS 2, ← hσ]
        field_simp
        ring
    have hval : ∀ b, F.modelValue G q (pieceSource q.1 (.inr (k, b))) (U (.inr (k, b))) =
        a + r * (2 * F.specialValue w' (.inr (k, b)) + δ') := by
      intro b
      rw [hUv]
      simp only [pieceSource, pieceFun]
      have hσ := F.specialValue_inr w' k b
      rw [show t' / F.specialValue w' (.inr (k, b)) = F.specialValue w' (.inr (k, b)) from by
        rcases eq_or_ne (F.specialValue w' (.inr (k, b))) 0 with h | h
        · simp [h]
        · rw [show t' = F.specialValue w' (.inr (k, b)) ^ 2 from hσ.symm, sq, mul_div_assoc,
            div_self h, mul_one]]
      ring
    refine ⟨halfPow t', halfPow_sq t', fun m => ?_⟩
    have hF0 := hval false
    have hT0 := hval true
    simp only [specialValue, Bool.false_eq_true, if_false, if_true, mul_neg] at hF0 hT0
    have hK : ∀ {Φ Ψ : ℂ → ℂ} (u : ℂ), Φ =ᶠ[𝓝 u] Ψ →
        Φ u ^ m * deriv (fun z => z * deriv Φ z) u / (u * deriv Φ u) =
          Ψ u ^ m * deriv (fun z => z * deriv Ψ z) u / (u * deriv Ψ u) := fun u h => by
      have h' : (fun z => z * deriv _ z) =ᶠ[𝓝 u] fun z => z * deriv _ z :=
        h.deriv.mono fun z hz => congrArg (z * ·) hz
      rw [h.self_of_nhds, h.deriv_eq, h'.deriv_eq]
    rw [integral_congr_eventuallyEq (fun Φ u => Φ u ^ m * deriv (fun z => z * deriv Φ z) u /
      (u * deriv Φ u)) hK fun u hu => collarValue_eventuallyEq (F := F) (G := G) (q := q) hqw
        (p := .inr (k, false)) (fun _ _ h => Or.inl (by cases h; rfl)) hu]
    by_cases ht0 : t = 0
    · -- two discs
      have hsrc : ∀ b, pieceSource q.1 (.inr (k, b) : Cut F.crit C.nodes) = .inr (k, b) :=
        fun b => by simp [pieceSource, show (q.1.2.1 k).2 = 0 from ht0]
      have ht'0 : t' = 0 := (hsame k).2 ht0
      rw [integral_congr_eventuallyEq (fun Φ u => Φ u ^ m * deriv (fun z => z * deriv Φ z) u /
        (u * deriv Φ u)) hK fun u hu => collarValue_eventuallyEq (F := F) (G := G) (q := q) hqw
          (p := .inr (k, true)) (fun _ _ h => Or.inr (by cases h; exact ht0)) hu]
      have hball : ∀ b, closedBall (0 : ℂ) R ⊆ pieceDom q.1 (.inr (k, b) : Cut F.crit C.nodes) :=
        fun b u hu => by
          rw [mem_closedBall_zero_iff] at hu
          refine ⟨Or.inl ht0, ?_⟩
          show ‖u + t / u + (q.1.2.1 k).1‖ < 2
          rw [ht0, zero_div, add_zero]
          linarith [norm_add_le u (q.1.2.1 k).1, show ‖u‖ ≤ 3 / 2 from hu]
      have hne : ∀ b, ∀ z ∈ closedBall (0 : ℂ) R,
          deriv (F.modelValue G q (.inr (k, b))) z ≠ 0 := fun b z hz h0 => by
        obtain ⟨s, hs, hp, -⟩ := hzero _ z (hball b hz) h0
        rcases s with j' | ⟨k', b'⟩ <;>
          simp only [pieceSource, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at hp
        obtain ⟨rfl, -⟩ := hp
        exact hs k' b' rfl ht'0
      rw [circleIntegral_discs_eq_add (by norm_num [R]) (isOpen_pieceDom _ _) (hball false)
        (hd _) (hne false) (isOpen_pieceDom _ _) (hball true) (hd _) (hne true)]
      have hU0 : ∀ b, U (.inr (k, b)) = 0 := by
        intro b
        obtain ⟨k', b', hk', he⟩ := hnode k ht'0 b
        have h := congrArg Subtype.val ((F.model q.1 hqw).inr_injective ((hUe _).symm.trans he))
        simp only [specialPiece] at h
        have hz : F.specialValue q.1 (.inr (k', b') : Cut F.crit C.nodes) = 0 := by
          have := F.specialValue_inr q.1 k' b'
          rwa [hk', pow_eq_zero_iff two_ne_zero] at this
        rw [hz] at h
        have hp : pieceSource q.1 (.inr (k, b)) = pieceSource q.1 (.inr (k', b')) :=
          piece_unique hqw (y := F.shift (pieceSource q.1 (.inr (k', b'))) + 0)
            (by rw [← h, add_sub_cancel_left]; exact hU _)
            (by rw [add_sub_cancel_left, ← hz]; exact (specialValue_mem hqw (F := F) _).1)
        rw [hp, add_right_inj] at h
        exact h
      rw [hsrc, hU0] at hF0 hT0
      rw [hF0, hT0]
    · -- a neck
      have hps : ∀ b, pieceSource q.1 (.inr (k, b) : Cut F.crit C.nodes) = .inr (k, false) :=
        fun b => by simp [pieceSource, show (q.1.2.1 k).2 ≠ 0 from ht0]
      have ht'0 : t' ≠ 0 := fun h => ht0 ((hsame k).1 h)
      set Φ := F.modelValue G q (.inr (k, false))
      have hbd : ∀ b, ‖t‖ / R < ‖U (.inr (k, b))‖ ∧ ‖U (.inr (k, b))‖ < R := by
        intro b
        have hu := hU (.inr (k, b))
        have hr' := hUr (.inr (k, b))
        rw [hps] at hu hr'
        set u := U (.inr (k, b))
        have h0 : u ≠ 0 := (hu.1.resolve_left ht0).1
        have hlt : ‖u + t / u + (q.1.2.1 k).1‖ < 11 / 8 := hr'
        have hupos : 0 < ‖u‖ := norm_pos_iff.2 h0
        have htu : ‖t / u‖ * ‖u‖ = ‖t‖ := by rw [← norm_mul, div_mul_cancel₀ t h0]
        have h1 := norm_sub_norm_le u (-(t / u + (q.1.2.1 k).1))
        have h2 := norm_sub_norm_le (t / u) (-(u + (q.1.2.1 k).1))
        rw [norm_neg, sub_neg_eq_add, ← add_assoc] at h1
        rw [norm_neg, sub_neg_eq_add, ← add_assoc, add_comm (t / u) u] at h2
        have h3 := norm_add_le (t / u) (q.1.2.1 k).1
        have h4 := norm_add_le u (q.1.2.1 k).1
        refine ⟨?_, ?_⟩
        · by_contra hge
          rw [not_lt, le_div_iff₀ (by norm_num [R])] at hge
          have hb : ‖u‖ ≤ 1 / 32 := by simp only [R] at hge; linarith
          have : (3 / 2 : ℝ) ≤ ‖t / u‖ := by
            simp only [R] at hge
            nlinarith
          linarith
        · by_contra hge
          rw [not_lt] at hge
          have : ‖t / u‖ ≤ 1 / 32 := by
            simp only [R] at hge
            nlinarith [norm_nonneg (t / u)]
          simp only [R] at hge
          linarith
      have hU' : closedBall (0 : ℂ) R \ ball 0 (‖t‖ / R) ⊆
          pieceDom q.1 (.inr (k, false) : Cut F.crit C.nodes) := by
        rintro u ⟨hu, hu'⟩
        rw [mem_closedBall_zero_iff] at hu
        rw [mem_ball_zero_iff, not_lt] at hu'
        refine mem_pieceDom_of_annulus hqw (fun h0 => ?_) hu' hu
        rw [h0, norm_zero] at hu'
        linarith [div_pos (norm_pos_iff.2 ht0) (show 0 < R by norm_num [R])]
      have hside : ∀ v : ℂ, ‖v‖ = R →
          F.collarValue (F.coreValue G) (.inr (k, true)) q =ᶠ[𝓝 v] fun v => Φ (t / v) := by
        intro v hv
        obtain ⟨hb₁, hb₂⟩ := F.norm_fromPiece_bounds hqw (.inr (k, true)) hv
        have hv0 : v ≠ 0 := norm_ne_zero_iff.1 (hv.trans_ne (by norm_num [R]))
        have hc : ContinuousAt (fun x : ℂ => ‖x + t / x + (q.1.2.1 k).1‖) v := by
          fun_prop (disch := exact hv0)
        filter_upwards [hc.preimage_mem_nhds (isOpen_Ioo.mem_nhds (⟨hb₁, hb₂⟩ :
            ‖v + t / v + (q.1.2.1 k).1‖ ∈ Ioo (1 : ℝ) 2)),
          continuous_norm.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds
            (show (1 : ℝ) < ‖v‖ by rw [hv]; norm_num [R]))] with x hx hx1
        have hx1 : 1 < ‖x‖ := hx1
        have hx0 : x ≠ 0 := fun h => by rw [h, norm_zero] at hx1; linarith
        have hrad : pieceRadius q.1 (.inr (k, false) : Cut F.crit C.nodes) (t / x) =
            ‖x + t / x + (q.1.2.1 k).1‖ := by
          show ‖t / x + t / (t / x) + _‖ = _
          rw [div_div_cancel₀ ht0, add_comm (t / x) x]
        have hdom : t / x ∈ pieceDom q.1 (.inr (k, false) : Cut F.crit C.nodes) :=
          ⟨Or.inr ⟨div_ne_zero ht0 hx0, rfl⟩, hrad.trans_lt hx.2⟩
        have h := coreValue_eq_modelValue (G := G) hqw hdom (hx.1.trans_eq hrad.symm)
        have hfs : fromSide q.1 (.inr (k, false) : Cut F.crit C.nodes) (t / x) =
            .inr (k, true) := by
          simp only [fromSide, show (q.1.2.1 k).2 ≠ 0 from ht0, if_false, Sum.inr.injEq,
            Prod.mk.injEq, true_and, decide_eq_true_eq]
          change ‖t / x‖ ^ 2 < ‖t‖
          rw [norm_div, div_pow, div_lt_iff₀ (by positivity)]
          nlinarith [mul_pos (norm_pos_iff.2 ht0)
            (show 0 < ‖x‖ ^ 2 - ‖t‖ by nlinarith)]
        have hfp : fromPiece q.1 (.inr (k, false) : Cut F.crit C.nodes) (t / x) =
            fromPiece q.1 (.inr (k, true) : Cut F.crit C.nodes) x := by
          show t / x + t / (t / x) + _ = x + t / x + _
          rw [div_div_cancel₀ ht0, add_comm (t / x) x]
        rw [hfs, hfp] at h
        exact h
      have hne : U (.inr (k, false)) ≠ U (.inr (k, true)) := by
        intro h
        have h1 : e (F.specialPoint w' hw' (.inr (k, false))) =
            e (F.specialPoint w' hw' (.inr (k, true))) := by
          rw [hUe, hUe]
          exact congrArg (F.ofPiece q.1 hqw) (Subtype.ext (by simp [hps, h]))
        simpa using F.specialPoint_injective w' hw' (e.injective h1)
      have hord : ∀ b, analyticOrderAt (fun u => u * deriv Φ u) (U (.inr (k, b))) = 1 := by
        intro b
        obtain ⟨h0, h1⟩ := hcrit (.inr (k, b)) fun k' b' h => by cases h; exact ht'0
        have hu := hU (.inr (k, b))
        rw [hps] at h0 h1 hu
        have hd' := (hd (.inr (k, false))).deriv (isOpen_pieceDom _ _)
        have hdd := (hd' _ hu).differentiableAt ((isOpen_pieceDom _ _).mem_nhds hu)
        refine ((differentiableOn_id.mul hd').analyticAt ((isOpen_pieceDom _ _).mem_nhds hu)
          ).analyticOrderAt_eq_one_of_zero_deriv_ne_zero (by simp [h0]) ?_
        show deriv (fun u => u * deriv Φ u) _ ≠ 0
        rw [deriv_fun_mul (by fun_prop) hdd]
        simpa [h0] using ⟨(hu.1.resolve_left ht0).1, h1⟩
      rw [circleIntegral_neck_eq_add (by norm_num [R]) ht0 (isOpen_pieceDom _ _) hU' (hd _) hside
        (u₁ := U (.inr (k, false))) (u₂ := U (.inr (k, true)))
        (by rintro x (rfl | rfl) <;> exact hbd _)
        (by rintro x (rfl | rfl) <;> rw [hord, if_neg hne]) (fun z hz h0 => by
          obtain ⟨s, -, hp, rfl⟩ := hzero _ z (hU' hz) h0
          rcases s with j' | ⟨k', b'⟩ <;>
            simp only [pieceSource, Sum.inr.injEq, Prod.mk.injEq, reduceCtorEq] at hp
          obtain ⟨rfl, -⟩ := hp
          rcases b' with _ | _
          exacts [Or.inl rfl, Or.inr rfl])]
      rw [hps] at hF0 hT0
      rw [hF0, hT0]
  · -- a mark
    have hμ := Param.norm_mark_lt hw' i
    have hm := hcomm (F.markPoint w' hw' i)
    rw [hmark i, markPoint, markPoint, coverFun_ofCore] at hm
    have hx : (F.coord (.inr i)).symm (q.1.2.2 i) ∈ F.core :=
      (F.symm_mem_core_iff ((Param.norm_mark_lt hqw i).le.trans (by norm_num))).2 (by simp)
    show (F.coreValue G q _ - _) / r = w'.2.2 i
    rw [coreValue, dif_pos ⟨hqw, hx⟩, hm, hF.mark_eq i _ (hμ.le.trans (by norm_num))]
    field_simp
    ring

end StableMappingClass.Moduli.CoverDiscs
