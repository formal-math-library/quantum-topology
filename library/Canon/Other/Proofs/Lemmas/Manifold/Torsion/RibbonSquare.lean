import Canon.Other.Proofs.Lemmas.Manifold.Torsion.RibbonTurn

/-!
# The square of a ribbon in coordinates

Two staged paths of loops in logarithmic coordinates, one from a horizontal loop through the
outward one and a third to a fourth, the other turned first to the opposite horizontal loop and
through the opposites to a fifth, bound a square without zeros once the half turn through a loop
that all the later loops can be joined to is the horizontal one.

## Main results

* `Canon.LoopOffZero.exists_square_of_homotopic`;
* `Canon.LoopOffZero.exists_ribbonSquare`.
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval Real

namespace Canon.LoopOffZero

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x y z w : LoopOffZero V}

/-- A segment between positive multiples misses zero with the segment. -/
theorem scaled_segment_ne_zero {X Y : V} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • X + s • Y ≠ 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - s) • a • X + s • b • Y ≠ 0 := by
  have hd : 0 < (1 - s) * a + s * b := by
    rcases hs.1.eq_or_lt with rfl | h0
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) ha.le, mul_pos h0 hb]
  have key := smul_ne_zero hd.ne' (h _ ⟨div_nonneg (mul_nonneg hs.1 hb.le) hd.le,
    (div_le_one hd).2 (by nlinarith [mul_nonneg (sub_nonneg.2 hs.2) ha.le])⟩)
  rw [smul_add, smul_smul, smul_smul, mul_sub, mul_one, mul_div_cancel₀ _ hd.ne',
    add_sub_cancel_right, ← smul_smul, ← smul_smul] at key
  exact key

/-- A homotopy from a path with a segment appended to a second path spans a square. -/
theorem exists_square_of_homotopic (γ : Path x y) (γ' : Path x w)
    (h : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • y.1 t + s • w.1 t ≠ 0)
    (hh : (γ.trans (segmentPath y w h)).Homotopic γ') :
    ∃ K : ℝ → ℝ → ℝ → V, Continuous (fun p : ℝ × ℝ × ℝ => K p.1 p.2.1 p.2.2) ∧
      (∀ s a t, K s a (t + 1) = K s a t) ∧
      (∀ s a t, K s a t ≠ 0) ∧
      (∀ (a : I) t, K 0 a t = (γ a).1 t ∧ K 1 a t = (γ' a).1 t) ∧
      (∀ s t, K s 0 t = x.1 t) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
        K s 1 t = (1 - min 1 (2 * s)) • y.1 t + min 1 (2 * s) • w.1 t := by
  obtain ⟨G⟩ := hh
  let pr : ℝ → I := projIcc 0 1 zero_le_one
  let φ : ℝ → ℝ → I × I := fun s a => (pr (a * max 0 (2 * s - 1) + (1 - a) * s),
    pr (a * min 1 (1 / 2 + s)))
  refine ⟨fun s a t => (G (φ s a)).1 t, ?_, fun s a t => ((G _).2 t).1, fun s a t => ((G _).2 t).2,
    fun a t => ⟨?_, ?_⟩, fun s t => ?_, fun s hs t => ?_⟩
  · exact (continuous_subtype_val.comp (G.continuous.comp
      (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => φ p.1 p.2.1))).eval (by fun_prop)
  · have ha := a.2
    have e : φ 0 a = (0, ⟨(a : ℝ) / 2, by constructor <;> linarith [ha.1, ha.2]⟩) := by
      refine Prod.ext ?_ ?_
      · simp [φ, pr]
      · simp only [φ, pr]
        norm_num
        rw [projIcc_of_mem _ ⟨by linarith [ha.1], by linarith [ha.2]⟩]
        simp [div_eq_mul_inv]
    simp only [e, G.apply_zero, Path.trans_apply, Path.coe_toContinuousMap]
    rw [dif_pos (show (a : ℝ) / 2 ≤ 1 / 2 by linarith [ha.2])]
    congr 3
    exact Subtype.ext (by ring)
  · have e : φ 1 a = (1, a) := by
      refine Prod.ext ?_ ?_
      · simp [φ, pr]
        norm_num
      · simp [φ, pr]
    simp only [e, G.apply_one, Path.coe_toContinuousMap]
  · have e : φ s 0 = (pr s, 0) := by simp [φ, pr]
    simp only [e]
    rw [G.source]
  · rcases le_or_gt s (1 / 2) with h2 | h2
    · have e : φ s 1 = (0, ⟨1 / 2 + s, by constructor <;> linarith [hs.1]⟩) := by
        refine Prod.ext ?_ ?_
        · simp [φ, pr, max_eq_left (show 2 * s - 1 ≤ 0 by linarith)]
        · simp only [φ, pr, one_mul, min_eq_right (show 1 / 2 + s ≤ 1 by linarith)]
          rw [projIcc_of_mem _ ⟨by linarith [hs.1], by linarith⟩]
      simp only [e, G.apply_zero]
      rw [min_eq_right (by linarith : 2 * s ≤ 1)]
      simp only [Path.coe_toContinuousMap, Path.trans_apply]
      split_ifs with h3
      · have : s = 0 := by linarith [hs.1]
        subst this
        simp
      · simp only [segmentPath_apply]
        ring_nf
    · have e : φ s 1 = (pr (2 * s - 1), 1) := by
        simp [φ, pr, max_eq_right (show 0 ≤ 2 * s - 1 by linarith),
          show (1 : ℝ) ≤ 2⁻¹ + s by norm_num; linarith]
      simp only [e]
      rw [G.target, min_eq_left (by linarith : 1 ≤ 2 * s)]
      simp


/-- The broken line through opposite vectors is the opposite one. -/
theorem neg_stagedSum (a : ℝ) (x y z w : V) :
    -stagedSum a x y z w = stagedSum a (-x) (-y) (-z) (-w) := by
  simp only [stagedSum]
  module

/-- The vectors of the staged paths, with a parameter that moves the first three to fixed ones. -/
theorem stagedTurn_ne_zero {x y z w : ℝ × ℝ × ℝ} {β ν : ℝ} (hx : x = (β, 0, 0)) (hy : y = (0, 0, ν))
    (hβ : β ≠ 0) (hν : ν ≠ 0) (hyz : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • y + s • z ≠ 0)
    (hzw : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • z + s • w ≠ 0) (u : ℝ) :
    Real.cos (π * projIcc 0 1 zero_le_one (-u)) • -stagedSum (max 0 u) x y z w +
      Real.sin (π * projIcc 0 1 zero_le_one (-u)) • y ≠ 0 := by
  have hxy : ∀ a b : ℝ, a • x + b • y = 0 → a = 0 ∧ b = 0 := fun a b h => by
    simpa [hx, hy, Prod.ext_iff, hβ, hν] using h
  rcases le_total u 0 with hu | hu
  · rw [max_eq_left hu, stagedSum_of_le_zero le_rfl, smul_neg, ← neg_smul]
    intro h
    obtain ⟨h₁, h₂⟩ := hxy _ _ h
    have := Real.sin_sq_add_cos_sq (π * projIcc 0 1 zero_le_one (-u))
    rw [h₂, neg_eq_zero.1 h₁] at this
    norm_num at this
  · rw [max_eq_right hu, projIcc_of_le_left _ (neg_nonpos.2 hu)]
    simpa using stagedSum_ne_zero (fun s hs => by
      rw [hx, hy]
      simp [Prod.ext_iff, hβ, hν]
      intro h₁ h₂
      linarith) hyz hzw u


omit [NormedSpace ℝ V] in
/-- The path that moves the parameters and the one that first moves the level and then the stage
are homotopic. -/
theorem homotopic_stages {Φ : ℝ × ℝ × ℝ → ℝ → V}
    (hΦ : Continuous ↿Φ) (hΦp : ∀ s r l t, Φ (s, r, l) (t + 1) = Φ (s, r, l) t)
    (hΦ0 : ∀ s r, ∀ l ∈ Icc (0 : ℝ) 1, ∀ t, Φ (s, r, l) t ≠ 0)
    (γ : Path x w) (pre : Path x y) (stg : Path y w) {r st : ℝ → ℝ} (hr : Continuous r)
    (hst : Continuous st) {r₀ : ℝ} (hr₀ : r 0 = r₀) (hr₁ : r 1 = 1) (hst₀ : st 0 = 0)
    (hst₁ : st 1 = 3) (hγ : ∀ (a : I) t, (γ a).1 t = Φ (st a, r a, 0) t)
    (hpre : ∀ (a : I) t, (pre a).1 t = Φ (0, r₀ + (a : ℝ) * (1 - r₀), a) t)
    (hstg : ∀ (a : I) t,
      (stg a).1 t = Φ (3 * min 1 (2 * (a : ℝ)), 1, min 1 (max 0 (2 - 2 * (a : ℝ)))) t) :
    γ.Homotopic (pre.trans stg) := by
  refine homotopic_of_params (C := (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ × ℝ)))
    (convex_univ.prod (convex_univ.prod (convex_Icc _ _))) hΦ.continuousOn
    (fun p _ t => hΦp p.1 p.2.1 p.2.2 t) (fun p hp t => hΦ0 p.1 p.2.1 p.2.2 hp.2.2 t) γ _
    (f := fun a _ => (st a, r a, 0))
    (g := fun a _ => (3 * min 1 (max 0 (4 * a - 2)), r₀ + min 1 (2 * a) * (1 - r₀),
      min (min 1 (2 * a)) (max 0 (4 - 4 * a)))) (by fun_prop) (by fun_prop) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun a _ t => ⟨mem_univ _, mem_univ _, le_rfl, zero_le_one⟩)
    (fun a ha t => ⟨mem_univ _, mem_univ _, le_min (le_min zero_le_one (by linarith [ha.1]))
      (le_max_left _ _), (min_le_left _ _).trans (min_le_left _ _)⟩)
    (fun a t => (hγ a t).symm) (fun a t => ?_) (fun t => ?_) fun t => ?_
  · have ha := a.2
    rw [Path.trans_apply]
    split_ifs with h
    · rw [hpre]
      dsimp only
      rw [max_eq_left (show 4 * (a : ℝ) - 2 ≤ 0 by linarith),
        min_eq_right (show 2 * (a : ℝ) ≤ 1 by linarith),
        min_eq_left (show 2 * (a : ℝ) ≤ max 0 (4 - 4 * (a : ℝ)) from
          le_max_of_le_right (by linarith))]
      simp
    · push Not at h
      rw [hstg]
      dsimp only
      rw [min_eq_left (show 1 ≤ 2 * (a : ℝ) by linarith),
        max_eq_right (show 0 ≤ 4 * (a : ℝ) - 2 by linarith),
        show 2 * (2 * (a : ℝ) - 1) = 4 * a - 2 by ring,
        show 2 - (4 * (a : ℝ) - 2) = 4 - 4 * a by ring]
      simp
  · simp [hst₀, hr₀]
  · norm_num [hst₁, hr₁]

omit [NormedSpace ℝ V] in
/-- The same for a turn followed by stages. -/
theorem homotopic_turn_stages {Φ : ℝ × ℝ × ℝ → ℝ → V} {z : LoopOffZero V}
    (hΦ : Continuous ↿Φ) (hΦp : ∀ s r l t, Φ (s, r, l) (t + 1) = Φ (s, r, l) t)
    (hΦ0 : ∀ s r, ∀ l ∈ Icc (0 : ℝ) 1, ∀ t, Φ (s, r, l) t ≠ 0)
    (γ : Path x w) (pre : Path x y) (arc : Path y z) (stg : Path z w) {r : ℝ → ℝ}
    (hr : Continuous r) {u : ℝ → ℝ → ℝ} (hu : Continuous ↿u)
    (hup : ∀ a t, u a (t + 1) = u a t) {r₀ : ℝ} (hr₀ : r 0 = r₀) (hr₁ : r 1 = 1)
    (hu₀ : ∀ t, u 0 t = -1) (hu₁ : ∀ t, u 1 t = 3)
    (hγ : ∀ (a : I) t, (γ a).1 t = Φ (u a t, r a, 0) t)
    (hpre : ∀ (a : I) t, (pre a).1 t = Φ (-1, r₀ + (a : ℝ) * (1 - r₀), a) t)
    (harc : ∀ (a : I) t, (arc a).1 t = Φ ((a : ℝ) - 1, 1, 1) t)
    (hstg : ∀ (a : I) t,
      (stg a).1 t = Φ (3 * min 1 (2 * (a : ℝ)), 1, min 1 (max 0 (2 - 2 * (a : ℝ)))) t) :
    γ.Homotopic (pre.trans (arc.trans stg)) := by
  refine homotopic_of_params (C := (univ ×ˢ univ ×ˢ Icc (0 : ℝ) 1 : Set (ℝ × ℝ × ℝ)))
    (convex_univ.prod (convex_univ.prod (convex_Icc _ _))) hΦ.continuousOn
    (fun p _ t => hΦp p.1 p.2.1 p.2.2 t) (fun p hp t => hΦ0 p.1 p.2.1 p.2.2 hp.2.2 t) γ _
    (f := fun a t => (u a t, r a, 0))
    (g := fun a _ => (min 1 (max 0 (4 * a - 2)) - 1 + 3 * min 1 (max 0 (8 * a - 6)),
      r₀ + min 1 (2 * a) * (1 - r₀), min (min 1 (2 * a)) (max 0 (8 - 8 * a))))
    (hu.prodMk ((hr.comp continuous_fst).prodMk continuous_const)) (by fun_prop)
    (fun a t => by rw [hup]) (fun _ _ => rfl)
    (fun a _ t => ⟨mem_univ _, mem_univ _, le_rfl, zero_le_one⟩)
    (fun a ha t => ⟨mem_univ _, mem_univ _, le_min (le_min zero_le_one (by linarith [ha.1]))
      (le_max_left _ _), (min_le_left _ _).trans (min_le_left _ _)⟩)
    (fun a t => (hγ a t).symm) (fun a t => ?_) (fun t => ?_) fun t => ?_
  · have ha := a.2
    rw [Path.trans_apply]
    split_ifs with h
    · rw [hpre]
      dsimp only
      rw [max_eq_left (show 4 * (a : ℝ) - 2 ≤ 0 by linarith),
        max_eq_left (show 8 * (a : ℝ) - 6 ≤ 0 by linarith),
        min_eq_right (show 2 * (a : ℝ) ≤ 1 by linarith),
        min_eq_left (show 2 * (a : ℝ) ≤ max 0 (8 - 8 * (a : ℝ)) from
          le_max_of_le_right (by linarith))]
      simp
    · push Not at h
      rw [Path.trans_apply]
      split_ifs with h'
      · simp only at h'
        rw [harc]
        dsimp only
        rw [min_eq_left (show 1 ≤ 2 * (a : ℝ) by linarith),
          max_eq_right (show 0 ≤ 4 * (a : ℝ) - 2 by linarith),
          max_eq_left (show 8 * (a : ℝ) - 6 ≤ 0 by linarith),
          min_eq_right (show 4 * (a : ℝ) - 2 ≤ 1 by linarith),
          min_eq_left (show (1 : ℝ) ≤ max 0 (8 - 8 * (a : ℝ)) from
          le_max_of_le_right (by linarith))]
        simp
        ring_nf
      · push Not at h'
        simp only at h'
        rw [hstg]
        dsimp only
        rw [min_eq_left (show 1 ≤ 2 * (a : ℝ) by linarith),
          max_eq_right (show 0 ≤ 4 * (a : ℝ) - 2 by linarith),
          min_eq_left (show 1 ≤ 4 * (a : ℝ) - 2 by linarith),
          max_eq_right (show 0 ≤ 8 * (a : ℝ) - 6 by linarith)]
        ring_nf
  · simp [hu₀, hr₀]
  · norm_num [hu₁, hr₁]

/-- Segments can be reversed. -/
theorem segment_ne_zero_symm {u v : LoopOffZero V}
    (h : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • u.1 t + s • v.1 t ≠ 0) :
    ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • v.1 t + s • u.1 t ≠ 0 := fun t s hs h0 =>
  h t (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩ (Eq.trans (by module) h0)

/-- The path through two loops from a loop to its opposite is the one through a loop that all
combinations of these avoid the opposite of. -/
theorem cone_share {G G' m W W' : LoopOffZero V} (hG' : ∀ t, G'.1 t = -G.1 t)
    (hm : ∀ t (a b b' d : ℝ), 0 ≤ b → 0 ≤ b' → 0 ≤ d → 0 < b + b' + d →
      a • G.1 t + b • W.1 t + b' • W'.1 t + d • m.1 t ≠ 0) (h₁ h₂ h₃ h₄ h₅) :
    ((Path.Homotopic.Quotient.mk (segmentPath G W h₁)).trans
      (Path.Homotopic.Quotient.mk (segmentPath W W' h₂))).trans
        (Path.Homotopic.Quotient.mk (segmentPath G' W' h₃)).symm =
      (Path.Homotopic.Quotient.mk (segmentPath G m h₄)).trans
        (Path.Homotopic.Quotient.mk (segmentPath m G' h₅)) := by
  rw [← Path.Homotopic.Quotient.mk_symm, segmentPath_symm h₃ (segment_ne_zero_symm h₃),
    ← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_trans,
    ← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
  refine homotopic_cone _ (fun a t v hv => ?_) h₄ h₅
  obtain ⟨p, q, q', hq, hq', hne, he⟩ : ∃ p q q' : ℝ, 0 ≤ q ∧ 0 ≤ q' ∧ (q + q' = 0 → p ≠ 0) ∧
      ((((segmentPath G W h₁).trans (segmentPath W W' h₂)).trans
        (segmentPath W' G' (segment_ne_zero_symm h₃))) a).1 t =
          p • G.1 t + q • W.1 t + q' • W'.1 t := by
    simp only [Path.trans_apply]
    split_ifs with h h'
    · simp only [segmentPath_apply]
      exact ⟨1 - 2 * (2 * (a : ℝ)), 2 * (2 * a), 0, by linarith [a.2.1], le_rfl,
        fun h0 => by linarith, by module⟩
    · simp only [segmentPath_apply] at h' ⊢
      exact ⟨0, 1 - (2 * (2 * (a : ℝ)) - 1), 2 * (2 * a) - 1, by linarith, by linarith,
        fun h0 => by linarith, by module⟩
    · simp only [segmentPath_apply, hG']
      refine ⟨-(2 * (a : ℝ) - 1), 0, 1 - (2 * a - 1), le_rfl, by linarith [a.2.2],
        fun h0 => by linarith, by module⟩
  intro h0
  have hv' := sub_nonneg.2 hv.2
  have h0' : ((1 - v) * p) • G.1 t + ((1 - v) * q) • W.1 t + ((1 - v) * q') • W'.1 t +
      v • m.1 t = 0 := by
    refine Eq.trans ?_ h0
    rw [he]; module
  rcases (add_nonneg (add_nonneg (mul_nonneg hv' hq) (mul_nonneg hv' hq')) hv.1).eq_or_lt
    with h1 | h1
  · have hv0 : v = 0 := by nlinarith [mul_nonneg hv' hq, mul_nonneg hv' hq', hv.1]
    subst hv0
    have e1 : q = 0 := by nlinarith
    have e2 : q' = 0 := by nlinarith
    rw [e1, e2] at h0'
    simp only [sub_zero, one_mul, zero_smul, add_zero] at h0'
    exact (G.2 t).2 ((smul_eq_zero.1 h0').resolve_left (hne (by linarith)))
  · exact hm t _ _ _ _ (mul_nonneg hv' hq) (mul_nonneg hv' hq') hv.1 h1 h0'

/-- A half circle in a plane is the two segments through its middle. -/
theorem homotopic_arc {B B' e : LoopOffZero (ℝ × ℝ × ℝ)} {g : ℝ} (hB : ∀ t, B.1 t = (g, 0, 0))
    (hB' : ∀ t, B'.1 t = (-g, 0, 0)) (he : ∀ t, e.1 t = (0, 0, 1)) (arc : Path B B')
    (harc : ∀ (a : I) t, (arc a).1 t =
      (-(Real.cos (π * (1 - (a : ℝ))) * g), 0, Real.sin (π * (1 - (a : ℝ))))) (h₁ h₂) :
    arc.Homotopic ((segmentPath B e h₁).trans (segmentPath e B' h₂)) := by
  refine homotopic_of_segments _ _ fun a t v hv h => ?_
  have hg : g ≠ 0 := fun hg => (B.2 t).2 (by rw [hB, hg]; rfl)
  have ha := a.2
  rw [harc, Path.trans_apply] at h
  have hsin : 0 ≤ Real.sin (π * (1 - (a : ℝ))) := Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le (sub_nonneg.2 ha.2))
    (mul_le_of_le_one_right Real.pi_pos.le (by linarith [ha.1]))
  have hsin' : 0 < (a : ℝ) → (a : ℝ) < 1 → 0 < Real.sin (π * (1 - (a : ℝ))) := fun h0 h1 =>
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (sub_pos.2 h1))
      (mul_lt_of_lt_one_right Real.pi_pos (by linarith))
  split_ifs at h with hh <;>
    simp only [segmentPath_apply, hB, hB', he, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
      Prod.ext_iff, Prod.fst_zero, Prod.snd_zero, mul_zero, mul_one, add_zero, zero_add] at h
  · rcases ha.1.eq_or_lt with h0 | h0
    · rw [← h0] at h
      simp at h
      exact hg (by linarith)
    · nlinarith [h.2.2, mul_nonneg (sub_nonneg.2 hv.2) (hsin' h0 (by linarith)).le,
        mul_nonneg hv.1 h0.le, hsin' h0 (by linarith)]
  · rcases ha.2.eq_or_lt with h1 | h1
    · rw [h1] at h
      norm_num at h
      exact hg (by linarith)
    · nlinarith [h.2.2, mul_nonneg (sub_nonneg.2 hv.2) hsin, mul_nonneg hv.1 (sub_pos.2 h1).le,
        hsin' (by linarith) h1]

/-- A continuous function without zeros has the sign of one of its values. -/
theorem exists_sign_mul_pos {α : Type*} [TopologicalSpace α] [PreconnectedSpace α] [Nonempty α]
    {f : α → ℝ} (hf : Continuous f) (h0 : ∀ x, f x ≠ 0) :
    ∃ g : ℝ, g * g = 1 ∧ ∀ x, 0 < g * f x := by
  obtain ⟨p⟩ := ‹Nonempty α›
  refine ⟨if 0 < f p then 1 else -1, by split_ifs <;> norm_num, fun x => ?_⟩
  split_ifs with h
  · by_contra hle
    obtain ⟨q, hq⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨x, by linarith⟩ ⟨p, h.le⟩
    exact h0 q hq
  · by_contra hle
    obtain ⟨q, hq⟩ := mem_range_of_exists_le_of_exists_ge hf ⟨p, not_lt.1 h⟩
      ⟨x, by linarith [lt_of_le_of_ne (not_lt.1 h) (h0 p)]⟩
    exact h0 q hq

/-- Two staged paths bound a square once the turns agree. -/
theorem homotopic_of_turns {x b b' R R' G G' m W W' : LoopOffZero V} {γ : Path x W}
    {γ' : Path x W'} (pre : Path x b) (stg : Path b W) (arc : Path b b') (stg' : Path b' W')
    (h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀)
    (hγ : γ.Homotopic (pre.trans stg)) (hγ' : γ'.Homotopic (pre.trans (arc.trans stg')))
    (hstg : stg.Homotopic (((segmentPath b R h₁).trans (segmentPath R G h₂)).trans
      (segmentPath G W h₃)))
    (harc : arc.Homotopic ((segmentPath b R h₁).trans (segmentPath R b' h₄)))
    (hstg' : stg'.Homotopic (((segmentPath b' R' h₅).trans (segmentPath R' G' h₆)).trans
      (segmentPath G' W' h₇)))
    (hG' : ∀ t, G'.1 t = -G.1 t)
    (hm : ∀ t (a c c' d : ℝ), 0 ≤ c → 0 ≤ c' → 0 ≤ d → 0 < c + c' + d →
      a • G.1 t + c • W.1 t + c' • W'.1 t + d • m.1 t ≠ 0)
    (hturn : (((Path.Homotopic.Quotient.mk (segmentPath R G h₂)).trans
        ((Path.Homotopic.Quotient.mk (segmentPath G m h₈)).trans
          (Path.Homotopic.Quotient.mk (segmentPath m G' h₉)))).trans
        (Path.Homotopic.Quotient.mk (segmentPath G' R' (segment_ne_zero_symm h₆)))) =
      (Path.Homotopic.Quotient.mk (segmentPath R b' h₄)).trans
        (Path.Homotopic.Quotient.mk (segmentPath b' R' h₅))) :
    (γ.trans (segmentPath W W' h₁₀)).Homotopic γ' := by
  have hx := exchange_turn (Path.Homotopic.Quotient.mk (segmentPath b R h₁))
    (Path.Homotopic.Quotient.mk (segmentPath R G h₂))
    (Path.Homotopic.Quotient.mk (segmentPath G W h₃))
    (Path.Homotopic.Quotient.mk (segmentPath W W' h₁₀))
    (Path.Homotopic.Quotient.mk (segmentPath G' W' h₇))
    (Path.Homotopic.Quotient.mk (segmentPath G m h₈))
    (Path.Homotopic.Quotient.mk (segmentPath m G' h₉))
    (Path.Homotopic.Quotient.mk (segmentPath G' R' (segment_ne_zero_symm h₆)))
    (Path.Homotopic.Quotient.mk (segmentPath R b' h₄))
    (Path.Homotopic.Quotient.mk (segmentPath b' R' h₅))
    (cone_share hG' hm h₃ h₁₀ h₇ h₈ h₉) hturn
  rw [← Path.Homotopic.Quotient.mk_symm, segmentPath_symm _ h₆] at hx
  rw [← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.eq.2 hγ, Path.Homotopic.Quotient.eq.2 hγ']
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq.2 hstg,
    Path.Homotopic.Quotient.eq.2 hstg', Path.Homotopic.Quotient.eq.2 harc]
  simp only [Path.Homotopic.Quotient.trans_assoc] at hx ⊢
  rw [hx]

/-- The two staged paths of a ribbon bound a square without zeros. -/
theorem exists_ribbonSquare {β ν : ℝ × ℝ → ℝ} {sc W W' : ℝ × ℝ → (ℝ × ℝ × ℝ)} (hβ : Continuous β)
    (hν : Continuous ν) (hsc : Continuous sc) (hW : Continuous W) (hW' : Continuous W')
    (hper : ∀ r t, β (r, t + 1) = β (r, t) ∧ ν (r, t + 1) = ν (r, t) ∧
      sc (r, t + 1) = sc (r, t) ∧ W (r, t + 1) = W (r, t) ∧ W' (r, t + 1) = W' (r, t))
    (hβ0 : ∀ p, β p ≠ 0) (hν0 : ∀ p, 0 < ν p)
    (hsc0 : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • ((0, 0, 1) : ℝ × ℝ × ℝ) + s • sc p ≠ 0)
    (hscW : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • sc p + s • W p ≠ 0)
    (hscW' : ∀ p, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • sc p + s • -W' p ≠ 0)
    {c : ℝ} (hc : 0 < c) {G G' m : LoopOffZero (ℝ × ℝ × ℝ)} (hG : ∀ t, G.1 t = c • sc (1, t))
    (hG' : ∀ t, G'.1 t = -G.1 t)
    (hm : ∀ t a b b' d : ℝ, 0 ≤ b → 0 ≤ b' → 0 ≤ d → 0 < b + b' + d →
      a • sc (1, t) + b • W (1, t) + b' • W' (1, t) + d • m.1 t ≠ (0 : ℝ × ℝ × ℝ))
    (hturn : ∀ {e e' B : LoopOffZero (ℝ × ℝ × ℝ)} {b : ℝ × ℝ}, b ≠ 0 → (∀ t, e.1 t = (0, 0, 1)) →
        (∀ t, e'.1 t = (0, 0, -1)) → (∀ t, B.1 t = (b.1, b.2, 0)) →
        ∃ h₁ h₂ h₃ h₄ h₅ h₆,
          (((Path.Homotopic.Quotient.mk (segmentPath e G h₁)).trans
            ((Path.Homotopic.Quotient.mk (segmentPath G m h₂)).trans
              (Path.Homotopic.Quotient.mk (segmentPath m G' h₃)))).trans
            (Path.Homotopic.Quotient.mk (segmentPath G' e' h₄))) =
          (Path.Homotopic.Quotient.mk (segmentPath e B h₅)).trans
            (Path.Homotopic.Quotient.mk (segmentPath B e' h₆)))
    {r₀ : ℝ} {r st : ℝ → ℝ} (hr : Continuous r) (hr₀ : r 0 = r₀) (hr₁ : r 1 = 1)
    (hst : Continuous st) (hst₀ : st 0 = 0) (hst₁ : st 1 = 3) {u : ℝ → ℝ → ℝ}
    (hu : Continuous ↿u) (hup : ∀ a t, u a (t + 1) = u a t) (hu₀ : ∀ t, u 0 t = -1)
    (hu₁ : ∀ t, u 1 t = 3) :
    ∃ K : ℝ → ℝ → ℝ → (ℝ × ℝ × ℝ), Continuous (fun p : ℝ × ℝ × ℝ => K p.1 p.2.1 p.2.2) ∧
      (∀ s a t, K s a (t + 1) = K s a t) ∧ (∀ s a t, K s a t ≠ 0) ∧
      (∀ (a : I) t,
        K 0 a t = stagedSum (st a) (β (r a, t), 0, 0) (0, 0, ν (r a, t)) (sc (r a, t))
          (W (r a, t)) ∧
        K 1 a t = Real.cos (π * projIcc 0 1 zero_le_one (-u a t)) •
          -stagedSum (max 0 (u a t)) (β (r a, t), 0, 0) (0, 0, ν (r a, t)) (sc (r a, t))
            (-W' (r a, t)) +
          Real.sin (π * projIcc 0 1 zero_le_one (-u a t)) • (0, 0, ν (r a, t))) ∧
      (∀ s t, K s 0 t = (β (r₀, t), 0, 0)) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t,
        K s 1 t = (1 - min 1 (2 * s)) • W (1, t) + min 1 (2 * s) • W' (1, t) := by
  obtain ⟨sg, hsg2, hsgβ⟩ := exists_sign_mul_pos hβ hβ0
  have hsg0 : sg ≠ 0 := fun h => by norm_num [h] at hsg2
  obtain ⟨X, hX⟩ : ∃ X : ℝ → ℝ → ℝ → (ℝ × ℝ × ℝ), ∀ r l t, X r l t =
      ((1 - l) * β (r, t) + l * sg, 0, 0) :=
    ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ → ℝ → ℝ → (ℝ × ℝ × ℝ), ∀ r l t, Y r l t = (0, 0, (1 - l) * ν (r, t) + l)
      :=
    ⟨_, fun _ _ _ => rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ → ℝ → ℝ → (ℝ × ℝ × ℝ), ∀ r l t, Z r l t = ((1 - l) + l * c) • sc (r, t)
      :=
    ⟨_, fun _ _ _ => rfl⟩
  have hXne : ∀ r, ∀ l ∈ Icc (0 : ℝ) 1, ∀ t, (1 - l) * β (r, t) + l * sg ≠ 0 := by
    intro r l hl t h0
    have h : (1 - l) * (sg * β (r, t)) + l * (sg * sg) = 0 := by linear_combination sg * h0
    rw [hsg2] at h
    rcases hl.1.eq_or_lt with rfl | hl0
    · linarith [hsgβ (r, t)]
    · linarith [mul_nonneg (sub_nonneg.2 hl.2) (hsgβ (r, t)).le]
  have hYpos : ∀ r, ∀ l ∈ Icc (0 : ℝ) 1, ∀ t, 0 < (1 - l) * ν (r, t) + l := by
    intro r l hl t
    rcases hl.1.eq_or_lt with rfl | hl0
    · simpa using hν0 (r, t)
    · linarith [mul_nonneg (sub_nonneg.2 hl.2) (hν0 (r, t)).le]
  have hZpos : ∀ l ∈ Icc (0 : ℝ) 1, 0 < (1 - l) + l * c := by
    intro l hl
    rcases hl.1.eq_or_lt with rfl | hl0
    · norm_num
    · nlinarith [mul_pos hl0 hc, hl.2]
  have hXY : ∀ r, ∀ l ∈ Icc (0 : ℝ) 1, ∀ t, ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • X r l t + s • Y r l t ≠ 0 := by
    intro r l hl t s _ h
    simp [hX, hY, Prod.ext_iff, hXne r l hl t, (hYpos r l hl t).ne'] at h
    linarith [h.1, h.2]
  have hYZ : ∀ r, ∀ l ∈ Icc (0 : ℝ) 1, ∀ t, ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • Y r l t + s • Z r l t ≠ 0 := fun r l hl t s hs => by
    have e : Y r l t = ((1 - l) * ν (r, t) + l) • ((0, 0, 1) : ℝ × ℝ × ℝ) := by simp [hY]
    rw [e, hZ]
    exact scaled_segment_ne_zero (hYpos r l hl t) (hZpos l hl) (hsc0 (r, t)) hs
  have hZW : ∀ r, ∀ l ∈ Icc (0 : ℝ) 1, ∀ t, ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • Z r l t + s • W (r, t) ≠ 0 := fun r l hl t s hs => by
    simpa [hZ] using scaled_segment_ne_zero (hZpos l hl) one_pos (hscW (r, t)) hs
  have hZW' : ∀ r, ∀ l ∈ Icc (0 : ℝ) 1, ∀ t, ∀ s ∈ Icc (0 : ℝ) 1,
      (1 - s) • Z r l t + s • -W' (r, t) ≠ 0 := fun r l hl t s hs => by
    simpa [hZ] using scaled_segment_ne_zero (hZpos l hl) one_pos (hscW' (r, t)) hs
  -- the two families
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ × ℝ × ℝ → ℝ → (ℝ × ℝ × ℝ), ∀ p t, Φ p t = stagedSum p.1 (X p.2.1 p.2.2 t)
      (Y p.2.1 p.2.2 t) (Z p.2.1 p.2.2 t) (W (p.2.1, t)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ × ℝ × ℝ → ℝ → (ℝ × ℝ × ℝ), ∀ p t, Ψ p t =
      Real.cos (π * projIcc 0 1 zero_le_one (-p.1)) • -stagedSum (max 0 p.1) (X p.2.1 p.2.2 t)
        (Y p.2.1 p.2.2 t) (Z p.2.1 p.2.2 t) (-W' (p.2.1, t)) +
      Real.sin (π * projIcc 0 1 zero_le_one (-p.1)) • Y p.2.1 p.2.2 t := ⟨_, fun _ _ => rfl⟩
  have hXc : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => X q.1.2.1 q.1.2.2 q.2 := by
    simp only [hX]; fun_prop
  have hYc : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => Y q.1.2.1 q.1.2.2 q.2 := by
    simp only [hY]; fun_prop
  have hZc : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => Z q.1.2.1 q.1.2.2 q.2 := by
    simp only [hZ]; fun_prop
  have hq : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => (q.1.2.1, q.2) := by fun_prop
  have hΦc : Continuous ↿Φ := by
    show Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => Φ q.1 q.2
    simp only [hΦ]
    exact continuous_stagedSum (by fun_prop) hXc hYc hZc (hW.comp hq)
  have hΨc : Continuous ↿Ψ := by
    show Continuous fun q : (ℝ × ℝ × ℝ) × ℝ => Ψ q.1 q.2
    simp only [hΨ]
    have hs := continuous_stagedSum (V := (ℝ × ℝ × ℝ)) (s := fun q : (ℝ × ℝ × ℝ) × ℝ => max 0 q.1.1)
      (by fun_prop) hXc hYc hZc (hW'.comp hq).neg
    have hp : Continuous fun q : (ℝ × ℝ × ℝ) × ℝ =>
        π * (projIcc 0 1 zero_le_one (-q.1.1) : ℝ) := by fun_prop
    exact ((Real.continuous_cos.comp hp).smul hs.neg).add ((Real.continuous_sin.comp hp).smul hYc)
  have hXp : ∀ r l t, X r l (t + 1) = X r l t := fun r l t => by simp [hX, (hper r t).1]
  have hYp : ∀ r l t, Y r l (t + 1) = Y r l t := fun r l t => by simp [hY, (hper r t).2.1]
  have hZp : ∀ r l t, Z r l (t + 1) = Z r l t := fun r l t => by simp [hZ, (hper r t).2.2.1]
  have hΦp : ∀ a r l t, Φ (a, r, l) (t + 1) = Φ (a, r, l) t := fun a r l t => by
    simp only [hΦ, hXp, hYp, hZp, (hper r t).2.2.2.1]
  have hΨp : ∀ a r l t, Ψ (a, r, l) (t + 1) = Ψ (a, r, l) t := fun a r l t => by
    simp only [hΨ, hXp, hYp, hZp, (hper r t).2.2.2.2]
  have hΦ0 : ∀ a r, ∀ l ∈ Icc (0 : ℝ) 1, ∀ t, Φ (a, r, l) t ≠ 0 := fun a r l hl t => by
    rw [hΦ]; exact stagedSum_ne_zero (hXY r l hl t) (hYZ r l hl t) (hZW r l hl t) _
  have hΨ0 : ∀ a r, ∀ l ∈ Icc (0 : ℝ) 1, ∀ t, Ψ (a, r, l) t ≠ 0 := fun a r l hl t => by
    rw [hΨ]
    exact stagedTurn_ne_zero (hX r l t) (hY r l t) (hXne r l hl t) (hYpos r l hl t).ne'
      (hYZ r l hl t) (hZW' r l hl t) _
  have hΨneg : ∀ r l t, Ψ (-1, r, l) t = X r l t ∧ Φ (0, r, l) t = X r l t := fun r l t => by
    constructor
    · simp [hΨ, stagedSum_of_le_zero]
    · simp [hΦ, stagedSum_of_le_zero]
  have hΨpos : ∀ a r l t, 0 ≤ a → Ψ (a, r, l) t =
      stagedSum a (-X r l t) (-Y r l t) (-Z r l t) (W' (r, t)) := fun a r l t ha => by
    rw [← neg_neg (W' (r, t)), ← neg_stagedSum]
    simp [hΨ, projIcc_of_le_left, ha]
  -- the loops
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hzero : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  let B : LoopOffZero (ℝ × ℝ × ℝ) := constLoop ((sg, 0, 0) : ℝ × ℝ × ℝ)
      (by simp [Prod.ext_iff, hsg0])
  let B' : LoopOffZero (ℝ × ℝ × ℝ) := constLoop ((-sg, 0, 0) : ℝ × ℝ × ℝ)
      (by simp [Prod.ext_iff, hsg0])
  let e : LoopOffZero (ℝ × ℝ × ℝ) := constLoop ((0, 0, 1) : ℝ × ℝ × ℝ) (by simp [Prod.ext_iff])
  let e' : LoopOffZero (ℝ × ℝ × ℝ) := constLoop ((0, 0, -1) : ℝ × ℝ × ℝ) (by simp [Prod.ext_iff])
  let x₀ : LoopOffZero (ℝ × ℝ × ℝ) := ⟨⟨fun t => (β (r₀, t), 0, 0), by fun_prop⟩, fun t =>
    ⟨by show (β (r₀, t + 1), (0 : ℝ), (0 : ℝ)) = (β (r₀, t), 0, 0); rw [(hper _ t).1],
      fun h => hβ0 _ (congrArg Prod.fst h :)⟩⟩
  let W₁ : LoopOffZero (ℝ × ℝ × ℝ) := ⟨⟨fun t => W (1, t), by fun_prop⟩, fun t =>
    ⟨(hper _ t).2.2.2.1, fun h => hm t 0 1 0 0 zero_le_one le_rfl le_rfl (by norm_num)
      (by rw [show W (1, t) = 0 from h]; simp)⟩⟩
  let W₂ : LoopOffZero (ℝ × ℝ × ℝ) := ⟨⟨fun t => W' (1, t), by fun_prop⟩, fun t =>
    ⟨(hper _ t).2.2.2.2, fun h => hm t 0 0 1 0 le_rfl zero_le_one le_rfl (by norm_num)
      (by rw [show W' (1, t) = 0 from h]; simp)⟩⟩
  let lm : ℝ → ℝ := fun a => min 1 (max 0 (2 - 2 * a))
  have hlm : ∀ a, lm a ∈ Icc (0 : ℝ) 1 := fun a =>
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  let γ₁ : Path x₀ W₁ := path (fun a t => Φ (st a, r a, 0) t)
    (hΦc.comp (by fun_prop : Continuous fun p : ℝ × ℝ => ((st p.1, r p.1, (0 : ℝ)), p.2)))
    (fun a t => hΦp _ _ _ t) (fun a _ t => hΦ0 _ _ _ hzero t)
    (fun t => by simp [hΦ, x₀, hX, hst₀, hr₀, stagedSum_of_le_zero])
    fun t => by simp [hΦ, W₁, hst₁, hr₁, stagedSum_of_three_le]
  let γ₂ : Path x₀ W₂ := path (fun a t => Ψ (u a t, r a, 0) t)
    (hΨc.comp (by fun_prop : Continuous fun p : ℝ × ℝ => ((u p.1 p.2, r p.1, (0 : ℝ)), p.2)))
    (fun a t => by rw [hup]; exact hΨp _ _ _ t) (fun a _ t => hΨ0 _ _ _ hzero t)
    (fun t => by rw [hu₀, (hΨneg _ _ t).1]; simp [x₀, hX, hr₀])
    fun t => by rw [hu₁, hΨpos _ _ _ _ (by norm_num)]; simp [W₂, hr₁, stagedSum_of_three_le]
  let pre : Path x₀ B := path (fun a t => Φ (0, r₀ + a * (1 - r₀), a) t)
    (hΦc.comp (by fun_prop : Continuous fun p : ℝ × ℝ =>
      (((0 : ℝ), r₀ + p.1 * (1 - r₀), p.1), p.2)))
    (fun a t => hΦp _ _ _ t) (fun a ha t => hΦ0 _ _ _ ha t)
    (fun t => by simp [hΦ, x₀, hX, stagedSum_of_le_zero])
    fun t => by simp [hΦ, B, hX, stagedSum_of_le_zero]
  let stg₁ : Path B W₁ := path (fun a t => Φ (3 * min 1 (2 * a), 1, lm a) t)
    (hΦc.comp (by fun_prop : Continuous fun p : ℝ × ℝ =>
      ((3 * min 1 (2 * p.1), (1 : ℝ), lm p.1), p.2)))
    (fun a t => hΦp _ _ _ t) (fun a _ t => hΦ0 _ _ _ (hlm a) t)
    (fun t => by simp [hΦ, B, hX, lm, stagedSum_of_le_zero])
    fun t => by simp [hΦ, W₁, stagedSum_of_three_le]
  let arc : Path B B' := path (fun a t => Ψ (a - 1, 1, 1) t)
    (hΨc.comp (by fun_prop : Continuous fun p : ℝ × ℝ => ((p.1 - 1, (1 : ℝ), (1 : ℝ)), p.2)))
    (fun a t => hΨp _ _ _ t) (fun a _ t => hΨ0 _ _ _ hone t)
    (fun t => by rw [zero_sub, (hΨneg _ _ t).1]; simp [B, hX])
    fun t => by simp [hΨpos, B', hX, stagedSum_of_le_zero]
  let stg₂ : Path B' W₂ := path (fun a t => Ψ (3 * min 1 (2 * a), 1, lm a) t)
    (hΨc.comp (by fun_prop : Continuous fun p : ℝ × ℝ =>
      ((3 * min 1 (2 * p.1), (1 : ℝ), lm p.1), p.2)))
    (fun a t => hΨp _ _ _ t) (fun a _ t => hΨ0 _ _ _ (hlm a) t)
    (fun t => by simp [hΨpos, B', hX, lm, stagedSum_of_le_zero])
    fun t => by simp [hΨpos, W₂, stagedSum_of_three_le]
  obtain ⟨heG, hGm, hmG', hG'e', heB', hB'e', hturn'⟩ := hturn (e := e) (e' := e') (B := B')
    (b := (-sg, 0)) (by simp [Prod.ext_iff, hsg0]) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hZG : ∀ t, Z 1 1 t = G.1 t := fun t => by simp [hZ, hG]
  have hBe : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • B.1 t + s • e.1 t ≠ 0 := fun t s hs => by
    simpa [hX, hY, B, e] using hXY 1 1 hone t s hs
  have hGW : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • G.1 t + s • W₁.1 t ≠ 0 := fun t s hs => by
    rw [← hZG]; exact hZW 1 1 hone t s hs
  have hG'W : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • G'.1 t + s • W₂.1 t ≠ 0 := fun t s hs h => by
    refine hZW' 1 1 hone t s hs ?_
    rw [hG', ← hZG] at h
    rw [← neg_eq_zero, ← h]
    simp [W₂]
    abel
  have hm' : ∀ t (a b b' d : ℝ), 0 ≤ b → 0 ≤ b' → 0 ≤ d → 0 < b + b' + d →
      a • G.1 t + b • W₁.1 t + b' • W₂.1 t + d • m.1 t ≠ 0 := fun t a b b' d hb hb' hd h0 => by
    rw [hG, smul_smul]; exact hm t _ _ _ _ hb hb' hd h0
  have hWW : ∀ t, ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • W₁.1 t + s • W₂.1 t ≠ 0 := fun t s hs => by
    simpa using hm' t 0 (1 - s) s 0 (sub_nonneg.2 hs.2) hs.1 le_rfl (by linarith)
  have hstg₁ : stg₁.Homotopic (((segmentPath B e hBe).trans (segmentPath e G heG)).trans
      (segmentPath G W₁ hGW)) := by
    refine homotopic_staged hBe heG hGW stg₁ (s := fun a _ => 3 * min 1 (2 * a)) (by fun_prop)
      (fun _ _ => rfl) (fun t => by norm_num) (fun t => by norm_num) fun a t => ?_
    rcases le_total (2 * (a : ℝ)) 1 with h | h
    · simp [stg₁, hΦ, lm, B, e, W₁, hX, hY, hZ, hG, show (1 : ℝ) ≤ 2 - 2 * a by linarith]
    · simp [stg₁, hΦ, min_eq_left h, stagedSum_of_three_le, W₁]
  have hstg₂ : stg₂.Homotopic (((segmentPath B' e' hB'e').trans
      (segmentPath e' G' (segment_ne_zero_symm hG'e'))).trans (segmentPath G' W₂ hG'W)) := by
    refine homotopic_staged hB'e' (segment_ne_zero_symm hG'e') hG'W stg₂
      (s := fun a _ => 3 * min 1 (2 * a)) (by fun_prop) (fun _ _ => rfl) (fun t => by norm_num)
      (fun t => by norm_num) fun a t => ?_
    have h0 : 0 ≤ 3 * min 1 (2 * (a : ℝ)) :=
      mul_nonneg (by norm_num) (le_min zero_le_one (by linarith [a.2.1]))
    show Ψ (3 * min 1 (2 * (a : ℝ)), 1, lm a) t = _
    rw [hΨpos _ _ _ _ h0]
    rcases le_total (2 * (a : ℝ)) 1 with h | h
    · simp [lm, B', e', W₂, hX, hY, hZ, hG, hG', show (1 : ℝ) ≤ 2 - 2 * a by linarith]
    · simp [min_eq_left h, stagedSum_of_three_le, W₂]
  have harc : arc.Homotopic ((segmentPath B e hBe).trans (segmentPath e B' heB')) :=
    homotopic_arc (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) arc (fun a t => by
      simp [arc, hΨ, hX, hY, max_eq_left (show (a : ℝ) - 1 ≤ 0 by linarith [a.2.2]),
        stagedSum_of_le_zero, projIcc_of_mem _
          (⟨by linarith [a.2.2], by linarith [a.2.1]⟩ : (1 : ℝ) - a ∈ Icc (0 : ℝ) 1)]) hBe heB'
  have hend : (γ₁.trans (segmentPath W₁ W₂ hWW)).Homotopic γ₂ :=
    homotopic_of_turns pre stg₁ arc stg₂ hBe heG hGW heB' hB'e'
      (segment_ne_zero_symm hG'e') hG'W hGm hmG' hWW
      (homotopic_stages hΦc hΦp hΦ0 γ₁ pre stg₁ hr hst hr₀ hr₁ hst₀ hst₁ (fun _ _ => rfl)
        (fun _ _ => rfl) fun _ _ => rfl)
      (homotopic_turn_stages hΨc hΨp hΨ0 γ₂ pre arc stg₂ hr hu hup hr₀ hr₁ hu₀ hu₁
        (fun _ _ => rfl) (fun a t => ((hΨneg _ _ t).2.trans (hΨneg _ _ t).1.symm : _))
        (fun _ _ => rfl) fun _ _ => rfl)
      hstg₁ harc hstg₂ hG' hm' hturn'
  obtain ⟨K, hKc, hKp, hK0, hKγ, hKx, hKy⟩ := exists_square_of_homotopic γ₁ γ₂ hWW hend
  refine ⟨K, hKc, hKp, hK0, fun a t => ⟨?_, ?_⟩, hKx, hKy⟩
  · rw [(hKγ a t).1]
    simp [γ₁, hΦ, hX, hY, hZ]
  · rw [(hKγ a t).2]
    simp [γ₂, hΨ, hX, hY, hZ]

end Canon.LoopOffZero

end
