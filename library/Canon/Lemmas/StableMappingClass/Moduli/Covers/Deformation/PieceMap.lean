/-
Deformations of the models at critical points and at smoothed nodes.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Deformation.Interpolation
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.PieceAnalysis

/-!
# Moving the models

For parameters near `w₀`, the model at a critical point, or at a node smoothed at `w₀`, is carried
to the model of the new parameter by a diffeomorphism of small dilatation that is, near the rim,
the transition from one parameter to the other.

## Main results

* `StableMappingClass.Moduli.eventually_pieceMap`.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {c N n : ℕ} {w₀ : Param c N n}

/-- A bound on the norm of the parameter persists nearby. -/
theorem eventually_norm_lt_of_lt {r : ℝ} (h : ‖w₀‖ < r) : ∀ᶠ w in 𝓝 w₀, ‖w‖ < r :=
  continuous_norm.continuousAt.eventually_lt_const h

/-- The maps to the models are continuous in parameter and point, near a parameter at which the
node of the disc, if it is a second branch, is smoothed. -/
theorem continuousAt_toPiece (hw : ‖w₀‖ < 1 / 8) {s : Cut c N}
    (hs : ∀ k, s = .inr (k, true) → (w₀.2.1 k).2 ≠ 0) {z : ℂ} (hz : 1 < ‖z‖) :
    ContinuousAt (fun q : Param c N n × ℂ => toPiece q.1 s q.2) (w₀, z) := by
  rcases s with j | ⟨k, e⟩
  · exact (analyticAt_critRoot (norm_crit_lt_sq hw j hz)).continuousAt.comp
      (f := fun q : Param c N n × ℂ => (-q.1.1 j, q.2)) (x := (w₀, z)) (by fun_prop)
  · have hr : ContinuousAt (fun q : Param c N n × ℂ =>
        neckRoot (q.2 - (q.1.2.1 k).1) (q.1.2.1 k).2) (w₀, z) :=
      (analyticAt_neckRoot (four_norm_lt_sub_sq hw k hz)).continuousAt.comp
        (f := fun q : Param c N n × ℂ => (q.2 - (q.1.2.1 k).1, (q.1.2.1 k).2)) (x := (w₀, z))
        (by fun_prop)
    cases e
    · exact hr.congr (Eventually.of_forall fun q => by simp [toPiece])
    · have ht := hs k rfl
      have hc : ContinuousAt (fun q : Param c N n × ℂ => (q.1.2.1 k).2) (w₀, z) := by fun_prop
      refine (hc.div hr (neckRoot_ne_zero (four_norm_lt_sub_sq hw k hz))).congr ?_
      filter_upwards [hc.eventually_ne ht] with q hq
      exact (if_pos ⟨rfl, hq⟩).symm

/-- A model at which no node is unsmoothed keeps its room nearby, and its radius is continuous in
parameter and point. -/
theorem continuousAt_pieceRadius_of_smoothed {p : Cut c N}
    (hp : ∀ k b, p = .inr (k, b) → (w₀.2.1 k).2 ≠ 0) {u : ℂ} (hu : u ∈ pieceRoom w₀ p) :
    ContinuousAt (fun q : Param c N n × ℂ => pieceRadius q.1 p q.2) (w₀, u) ∧
      ∀ᶠ q : Param c N n × ℂ in 𝓝 (w₀, u), q.2 ∈ pieceRoom q.1 p := by
  rcases p with j | ⟨k, e⟩
  · exact ⟨Real.continuous_sqrt.continuousAt.comp (by fun_prop),
      Eventually.of_forall fun _ => trivial⟩
  · obtain ⟨hu0, he⟩ := hu.resolve_left (hp k e rfl)
    have h₁ : ContinuousAt (fun q : Param c N n × ℂ => (q.1.2.1 k).2 / q.2) (w₀, u) :=
      ContinuousAt.div (by fun_prop) continuousAt_snd hu0
    have h₂ : ContinuousAt (fun q : Param c N n × ℂ => (q.1.2.1 k).1) (w₀, u) := by fun_prop
    refine ⟨((continuousAt_snd.add h₁).add h₂).norm, ?_⟩
    filter_upwards [continuousAt_snd.eventually_ne hu0] with q hq
    exact Or.inr ⟨hq, he⟩

/-- The part of such a model between two radii is compact. -/
theorem isCompact_pieceBand (hw : ‖w₀‖ < 1 / 8) {p : Cut c N}
    (hp : ∀ k b, p = .inr (k, b) → (w₀.2.1 k).2 ≠ 0) (a : ℝ) {b : ℝ} (hb : b ≤ 4) :
    IsCompact {u | u ∈ pieceRoom w₀ p ∧ a ≤ pieceRadius w₀ p u ∧ pieceRadius w₀ p u ≤ b} := by
  refine isCompact_of_isClosed_isBounded ?_ ((isBounded_ball (x := (0 : ℂ)) (r := 6)).subset ?_)
  · rcases p with j | ⟨k, e⟩
    · simp only [pieceRoom, mem_univ, true_and, pieceRadius]
      exact isClosed_Icc.preimage (f := fun u : ℂ => Real.sqrt ‖u ^ 2 + w₀.1 j‖) (by fun_prop)
    · have ht := hp k e rfl
      cases e
      · have h : {u | u ∈ pieceRoom w₀ (.inr (k, false)) ∧
            a ≤ pieceRadius w₀ (.inr (k, false)) u ∧ pieceRadius w₀ (.inr (k, false)) u ≤ b} =
            {u : ℂ | a * ‖u‖ ≤ ‖u * u + (w₀.2.1 k).2 + (w₀.2.1 k).1 * u‖ ∧
              ‖u * u + (w₀.2.1 k).2 + (w₀.2.1 k).1 * u‖ ≤ b * ‖u‖} := by
          ext u
          rcases eq_or_ne u 0 with rfl | hu
          · simp [pieceRoom, ht]
          · have e : u * u + (w₀.2.1 k).2 + (w₀.2.1 k).1 * u =
                (u + (w₀.2.1 k).2 / u + (w₀.2.1 k).1) * u := by field_simp
            simp only [pieceRoom, pieceRadius, mem_ofPred_eq, hu, ne_eq, not_false_eq_true,
              and_self, or_true, true_and, e, norm_mul, mul_le_mul_iff_of_pos_right
              (norm_pos_iff.2 hu)]
        rw [h]
        exact (isClosed_le (f := fun u : ℂ => a * ‖u‖)
          (g := fun u : ℂ => ‖u * u + (w₀.2.1 k).2 + (w₀.2.1 k).1 * u‖) (by fun_prop)
          (by fun_prop)).inter (isClosed_le (g := fun u : ℂ => b * ‖u‖)
          (f := fun u : ℂ => ‖u * u + (w₀.2.1 k).2 + (w₀.2.1 k).1 * u‖) (by fun_prop)
          (by fun_prop))
      · simp [pieceRoom, ht]
  · rintro u ⟨-, -, hu⟩
    rw [mem_ball_zero_iff]
    by_contra hge
    rw [not_lt] at hge
    rcases p with j | ⟨k, e⟩
    · simp only [pieceRadius] at hu
      have hb0 := (Real.sqrt_nonneg _).trans hu
      rw [Real.sqrt_le_left hb0] at hu
      have h := norm_sub_norm_le (u ^ 2) (-w₀.1 j)
      rw [sub_neg_eq_add, norm_neg, norm_pow] at h
      nlinarith [Param.norm_crit_lt hw j]
    · simp only [pieceRadius] at hu
      obtain ⟨hd, ht⟩ := Param.norm_node_lt hw k
      have h₁ := norm_sub_le (u + (w₀.2.1 k).2 / u + (w₀.2.1 k).1)
        ((w₀.2.1 k).2 / u + (w₀.2.1 k).1)
      rw [show u + (w₀.2.1 k).2 / u + (w₀.2.1 k).1 - ((w₀.2.1 k).2 / u + (w₀.2.1 k).1) = u by
        ring] at h₁
      have h₂ : ‖(w₀.2.1 k).2 / u‖ ≤ 1 / 8 := by
        rw [norm_div, div_le_iff₀ (by linarith)]
        nlinarith
      linarith [norm_add_le ((w₀.2.1 k).2 / u) (w₀.2.1 k).1]

/-- Far out in such a model the radius stays large for parameters nearby. -/
theorem eventually_lt_pieceRadius (hw : ‖w₀‖ < 1 / 8) {p : Cut c N}
    (hp : ∀ k b, p = .inr (k, b) → (w₀.2.1 k).2 ≠ 0) :
    ∀ᶠ w in 𝓝 w₀, ∀ u ∈ pieceRoom w₀ p, 4 < pieceRadius w₀ p u →
      3 / 2 < pieceRadius w p u := by
  rcases p with j | ⟨k, e⟩
  · have hc : Continuous fun w : Param c N n => ‖w.1 j - w₀.1 j‖ := by fun_prop
    filter_upwards [(hc.tendsto w₀).eventually_lt_const (show ‖w₀.1 j - w₀.1 j‖ < 1 by simp)]
      with w hwj u _ hu
    simp only [pieceRadius] at hu ⊢
    rw [Real.lt_sqrt (by norm_num)] at hu ⊢
    have := norm_sub_le (u ^ 2 + w.1 j) (w.1 j - w₀.1 j)
    rw [show u ^ 2 + w.1 j - (w.1 j - w₀.1 j) = u ^ 2 + w₀.1 j by ring] at this
    linarith
  · have ht := hp k e rfl
    have hc : Continuous fun w : Param c N n => ‖(w.2.1 k).2 - (w₀.2.1 k).2‖ := by fun_prop
    filter_upwards [(hc.tendsto w₀).eventually_lt_const
        (show ‖(w₀.2.1 k).2 - (w₀.2.1 k).2‖ < ‖(w₀.2.1 k).2‖ / 20 by simp [norm_pos_iff, ht]),
      eventually_norm_lt_of_lt hw] with w hwt hwn u hu hR
    obtain ⟨hu0, -⟩ := hu.resolve_left ht
    obtain ⟨hd, hd'⟩ := Param.norm_node_lt hw k
    obtain ⟨he, he'⟩ := Param.norm_node_lt hwn k
    simp only [pieceRadius] at hR ⊢
    set a := ‖u‖ with ha
    set B := ‖(w₀.2.1 k).2 / u‖ with hB
    have hpos : 0 < a := norm_pos_iff.2 hu0
    have hBv : B * a = ‖(w₀.2.1 k).2‖ := by
      rw [hB, ha, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hu0)]
    have hCv : ‖(w.2.1 k).2 / u‖ * a = ‖(w.2.1 k).2‖ := by
      rw [ha, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hu0)]
    have hlow : ‖(w₀.2.1 k).2‖ * (19 / 20) ≤ ‖(w.2.1 k).2‖ := by
      have := norm_sub_norm_le (w₀.2.1 k).2 (w.2.1 k).2
      rw [norm_sub_rev] at this
      linarith
    have h4 : 4 < a + B + 1 / 8 := by
      linarith [norm_add₃_le (a := u) (b := (w₀.2.1 k).2 / u) (c := (w₀.2.1 k).1)]
    have h₁ := norm_sub_le (u + (w.2.1 k).2 / u + (w.2.1 k).1) ((w.2.1 k).2 / u + (w.2.1 k).1)
    rw [show u + (w.2.1 k).2 / u + (w.2.1 k).1 - ((w.2.1 k).2 / u + (w.2.1 k).1) = u by
      ring] at h₁
    have h₂ := norm_sub_le (u + (w.2.1 k).2 / u + (w.2.1 k).1) (u + (w.2.1 k).1)
    rw [show u + (w.2.1 k).2 / u + (w.2.1 k).1 - (u + (w.2.1 k).1) = (w.2.1 k).2 / u by
      ring] at h₂
    have h₃ := norm_add_le ((w.2.1 k).2 / u) (w.2.1 k).1
    have h₄ := norm_add_le u (w.2.1 k).1
    rcases lt_or_ge (19375 / 10000 : ℝ) a with h | h
    · have : ‖(w.2.1 k).2 / u‖ < 1 / 8 := by nlinarith [norm_nonneg ((w.2.1 k).2 / u)]
      linarith
    · have hBl : 19375 / 10000 < B := by linarith
      have : a < 7 / 100 := by nlinarith
      have : B * (19 / 20) ≤ ‖(w.2.1 k).2 / u‖ :=
        le_of_mul_le_mul_right (by nlinarith) hpos
      linarith

/-- **Moving a model.**  For parameters near `w₀` there is a diffeomorphism of small dilatation
that is the transition to the new model for radii in `[5/4, 3]`, carries radii below `3/2` into
the new model, and takes into its part below radius `3/2` only points of the old model. -/
theorem eventually_pieceMap (hw : ‖w₀‖ < 1 / 8) {p : Cut c N}
    (hp : ∀ k b, p = .inr (k, b) → (w₀.2.1 k).2 ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w in 𝓝 w₀, ∃ G : ℂ ≃ₜ ℂ, ContDiff ℝ 1 G ∧ HasDilatationLE G univ ε ∧
      (∀ u ∈ pieceRoom w₀ p, 5 / 4 ≤ pieceRadius w₀ p u → pieceRadius w₀ p u ≤ 3 →
        G u = toPiece w (fromSide w₀ p u) (fromPiece w₀ p u)) ∧
      (∀ u ∈ pieceRoom w₀ p, pieceRadius w₀ p u < 3 / 2 → G u ∈ pieceDom w p) ∧
      ∀ u, G u ∈ pieceRoom w p → pieceRadius w p (G u) ≤ 3 / 2 → u ∈ pieceDom w₀ p := by
  classical
  obtain ⟨χ₀, hχ₀, hχ₀1, -, hχ₀s⟩ := exists_annulus_cutoff (a := 9 / 8) (b := 5 / 4) (c := 3)
    (d := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let O : Set ℂ := {u | u ∈ pieceRoom w₀ p ∧ 1 < pieceRadius w₀ p u}
  let g : Param c N n → ℂ → ℂ := fun w u => toPiece w (fromSide w₀ p u) (fromPiece w₀ p u)
  let S := fun a b : ℝ =>
    {u | u ∈ pieceRoom w₀ p ∧ a ≤ pieceRadius w₀ p u ∧ pieceRadius w₀ p u ≤ b}
  let χ : ℂ → ℝ := O.indicator fun u => χ₀ (fromPiece w₀ p u)
  have hnorm : ∀ u ∈ O, ‖fromPiece w₀ p u‖ = pieceRadius w₀ p u := fun u hu =>
    (to_fromPiece hw hu.1 hu.2).2.2
  have hconst : (∀ᶠ b : Param c N n in 𝓝 w₀, SameNodes ((fun _ => w₀) b) w₀) :=
    Eventually.of_forall fun _ _ => Iff.rfl
  have hO : IsOpen O := isOpen_iff_eventually.2 fun u hu => by
    obtain ⟨hc, hr⟩ := continuousAt_pieceRadius_of_smoothed hp hu.1
    have h := (Continuous.prodMk_right w₀).continuousAt (x := u)
    exact (h.eventually hr).and
      ((hc.comp h).eventually_const_lt hu.2)
  have hfrom : ∀ u ∈ O, AnalyticAt ℂ (fromPiece w₀ p) u := fun u hu =>
    (analyticAt_fromPiece (w := fun _ : Param c N n => w₀) (b := w₀) analyticAt_const hw hconst p
      hu.1 hu.2).comp (f := fun v => (w₀, v)) (x := u) (analyticAt_const.prod analyticAt_id)
  have hside : ∀ u ∈ O, fromSide w₀ p =ᶠ[𝓝 u] fun _ => fromSide w₀ p u := fun u hu =>
    (Continuous.prodMk_right w₀).continuousAt.eventually
      (eventually_fromSide_eq (w := fun _ : Param c N n => w₀) (b := w₀) analyticAt_const hw
        hconst p hu.1 hu.2)
  have hbranch : ∀ u ∈ O, ∀ k, fromSide w₀ p u = .inr (k, true) → (w₀.2.1 k).2 ≠ 0 := by
    intro u _ k hk
    rcases p with j | ⟨l, e⟩
    · simp [fromSide] at hk
    · simp only [fromSide, Sum.inr.injEq, Prod.mk.injEq] at hk
      exact hk.1 ▸ hp l e rfl
  have hdiff : ∀ᶠ w in 𝓝 w₀, DifferentiableOn ℂ (g w) O := by
    filter_upwards [eventually_norm_lt_of_lt hw] with w hwn u hu
    have h₁ : AnalyticAt ℂ (toPiece w (fromSide w₀ p u)) (fromPiece w₀ p u) :=
      (analyticAt_toPiece (w := fun _ : Param c N n => w) (b := w) analyticAt_const hwn
        (Eventually.of_forall fun _ _ => Iff.rfl) _ ((hnorm u hu).symm ▸ hu.2)).comp
        (f := fun v => (w, v)) (analyticAt_const.prod analyticAt_id)
    refine ((h₁.comp (hfrom u hu)).congr ?_).differentiableAt.differentiableWithinAt
    filter_upwards [hside u hu] with v hv
    simp [g, hv]
  have hcont : ∀ u ∈ O, ContinuousAt (uncurry g) (w₀, u) := fun u hu => by
    have h := (continuousAt_toPiece hw (hbranch u hu) (z := fromPiece w₀ p u)
      ((hnorm u hu).symm ▸ hu.2)).comp (f := fun q : Param c N n × ℂ => (q.1, fromPiece w₀ p q.2))
      (x := (w₀, u)) (continuousAt_fst.prodMk ((hfrom u hu).continuousAt.comp
        (f := fun q : Param c N n × ℂ => q.2) (x := (w₀, u)) continuousAt_snd))
    refine h.congr ?_
    filter_upwards [continuousAt_snd.eventually (hside u hu)] with q hq
    simp only [comp_apply, uncurry, g, hq]
  have hg₀ : ∀ u ∈ O, g w₀ u = u := fun u hu => (to_fromPiece hw hu.1 hu.2).2.1
  have hsuppB : tsupport χ ⊆ S (9 / 8) 4 := by
    refine closure_minimal (fun u hu => ?_) (isCompact_pieceBand hw hp _ le_rfl).isClosed
    have huO : u ∈ O := by
      by_contra h
      exact hu (indicator_of_notMem h _)
    have := hχ₀s (subset_tsupport _ (fun h =>
      hu (by rw [show χ u = χ₀ (fromPiece w₀ p u) from indicator_of_mem huO _, h])))
    exact ⟨huO.1, (hnorm u huO) ▸ this.1, (hnorm u huO) ▸ this.2⟩
  have hBO : S (9 / 8) 4 ⊆ O := fun u hu => ⟨hu.1, lt_of_lt_of_le (by norm_num) hu.2.1⟩
  have hc : HasCompactSupport χ :=
    (isCompact_pieceBand hw hp _ le_rfl).of_isClosed_subset (isClosed_tsupport χ) hsuppB
  have hχ : ContDiff ℝ 1 χ := contDiff_iff_contDiffAt.2 fun u => by
    by_cases hu : u ∈ O
    · refine (hχ₀.contDiffAt.comp u
        ((hfrom u hu).contDiffAt.restrict_scalars ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hO.mem_nhds hu] with v hv
      simp [χ, indicator_of_mem hv]
    · refine contDiffAt_const.congr_of_eventuallyEq
        (notMem_tsupport_iff_eventuallyEq.1 fun h => hu (hBO (hsuppB h)))
  -- the two compact margins
  have hin : ∀ u ∈ S 0 (3 / 2), ∀ᶠ q : (Param c N n × ℂ) × ℂ in 𝓝 ((w₀, 0), u),
      q.2 + q.1.2 ∈ pieceDom q.1.1 p := fun u hu => by
    obtain ⟨hr, hm⟩ := continuousAt_pieceRadius_of_smoothed hp hu.1
    have h : ContinuousAt (fun q : (Param c N n × ℂ) × ℂ => (q.1.1, q.2 + q.1.2)) ((w₀, 0), u) := by
      fun_prop
    have h₀ : Tendsto (fun q : (Param c N n × ℂ) × ℂ => (q.1.1, q.2 + q.1.2)) (𝓝 ((w₀, 0), u))
        (𝓝 (w₀, u)) := by simpa using h.tendsto
    exact h₀.eventually (hm.and (hr.eventually_lt_const (lt_of_le_of_lt hu.2.2 (by norm_num))))
  have hout : ∀ u ∈ S 3 4, ∀ᶠ q : (Param c N n × ℂ) × ℂ in 𝓝 ((w₀, 0), u),
      3 / 2 < pieceRadius q.1.1 p (q.2 + q.1.2) := fun u hu => by
    obtain ⟨hr, -⟩ := continuousAt_pieceRadius_of_smoothed hp hu.1
    have h : ContinuousAt (fun q : (Param c N n × ℂ) × ℂ => (q.1.1, q.2 + q.1.2)) ((w₀, 0), u) := by
      fun_prop
    have h₀ : Tendsto (fun q : (Param c N n × ℂ) × ℂ => (q.1.1, q.2 + q.1.2)) (𝓝 ((w₀, 0), u))
        (𝓝 (w₀, u)) := by simpa using h.tendsto
    exact h₀.eventually (hr.eventually_const_lt (lt_of_lt_of_le (by norm_num) hu.2.1))
  obtain ⟨P₁, hP₁, P₂, hP₂, hP⟩ := eventually_prod_iff.1 (nhds_prod_eq (x := w₀) (y := (0 : ℂ)) ▸
    (((isCompact_pieceBand hw hp 0
      (show (3 / 2 : ℝ) ≤ 4 by norm_num)).eventually_forall_of_forall_eventually
      (P := fun (q : Param c N n × ℂ) v => v + q.2 ∈ pieceDom q.1 p) hin).and
    ((isCompact_pieceBand hw hp 3 le_rfl).eventually_forall_of_forall_eventually
      (P := fun (q : Param c N n × ℂ) v => 3 / 2 < pieceRadius q.1 p (v + q.2)) hout)))
  obtain ⟨η, hη, hηP⟩ := nhds_basis_closedBall.mem_iff.1 hP₂
  have hroom : ∀ᶠ w in 𝓝 w₀, ∀ u, u ∉ pieceRoom w₀ p → u ∉ pieceRoom w p := by
    rcases p with j | ⟨k, e⟩
    · exact Eventually.of_forall fun w u hu => absurd trivial hu
    · have hc : Continuous fun w : Param c N n => (w.2.1 k).2 := by fun_prop
      filter_upwards [hc.continuousAt.eventually_ne (hp k e rfl)] with w hwt u hu
      rintro (h | h)
      exacts [hwt h, hu (Or.inr h)]
  filter_upwards [eventually_interpolation hO hdiff hcont hg₀ hχ hc (hsuppB.trans hBO) hε hη,
    hP₁, hroom, eventually_lt_pieceRadius hw hp, eventually_norm_lt_of_lt hw]
    with w ⟨G, hG, hG1, hG0, hGη, hdil⟩ hw1 hwroom hfar hwn
  have hclose : ∀ u, P₂ (G u - u) := fun u =>
    hηP (mem_closedBall_zero_iff.2 (hGη u))
  have hband : ∀ u ∈ pieceRoom w₀ p, 5 / 4 ≤ pieceRadius w₀ p u → pieceRadius w₀ p u ≤ 3 →
      G u = g w u := fun u hu h₁ h₂ => by
    have huO : u ∈ O := ⟨hu, lt_of_lt_of_le (by norm_num) h₁⟩
    refine hG1 u ?_
    rw [show χ u = χ₀ (fromPiece w₀ p u) from indicator_of_mem huO _]
    exact hχ₀1 _ ((hnorm u huO).symm ▸ h₁) ((hnorm u huO).symm ▸ h₂)
  refine ⟨G, hG, hdil, hband, fun u hu h => ?_, fun u hu h => ?_⟩
  · have hR : 0 ≤ pieceRadius w₀ p u := by
      rcases p with j | ⟨k, e⟩
      exacts [Real.sqrt_nonneg _, norm_nonneg _]
    simpa using (hP hw1 (hclose u)).1 u ⟨hu, hR, h.le⟩
  · by_cases hu' : u ∈ pieceRoom w₀ p
    · refine ⟨hu', lt_of_not_ge fun h2 => ?_⟩
      rcases le_or_gt (pieceRadius w₀ p u) 3 with h3 | h3
      · have huO : u ∈ O := ⟨hu', lt_of_lt_of_le one_lt_two h2⟩
        rw [hband u hu' (by linarith) h3] at hu h
        obtain ⟨hs, -, hn⟩ := to_fromPiece hw huO.1 huO.2
        have hsrc : pieceSource w (fromSide w₀ p u) = p := by
          rcases p with j | ⟨k, e⟩
          · rfl
          · have ht := hp k e rfl
            obtain ⟨-, rfl⟩ := hu'.resolve_left ht
            have hwt : (w.2.1 k).2 ≠ 0 := by
              rcases hu with h' | h'
              · intro; exact absurd (hwroom 0 (by simp [pieceRoom, ht])) (by simp [pieceRoom, h'])
              · exact fun h0 => (hwroom 0 (by simp [pieceRoom, ht])) (Or.inl h0)
            simp [fromSide, pieceSource, hwt]
        have := pieceRadius_toPiece hwn (fromSide w₀ p u)
          (z := fromPiece w₀ p u) (by rw [hn]; linarith)
        rw [hsrc, hn] at this
        simp only [g] at h
        linarith
      · rcases le_or_gt (pieceRadius w₀ p u) 4 with h4 | h4
        · have := (hP hw1 (hclose u)).2 u ⟨hu', h3.le, h4⟩
          rw [add_sub_cancel] at this
          linarith
        · have hfix : G u = u := hG0 u (image_eq_zero_of_notMem_tsupport fun h' =>
            h4.not_ge (hsuppB h').2.2)
          rw [hfix] at h
          linarith [hfar u hu' h4]
    · have hfix : G u = u := hG0 u (image_eq_zero_of_notMem_tsupport fun h' => hu' (hsuppB h').1)
      rw [hfix] at hu
      exact absurd hu (hwroom u hu')

end StableMappingClass.Moduli
