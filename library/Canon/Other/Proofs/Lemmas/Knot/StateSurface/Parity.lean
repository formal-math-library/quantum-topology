import Canon.Other.Proofs.Lemmas.Knot.StateSurface.Ribbon
import Canon.Other.Proofs.Lemmas.Knot.StateSurface.SurfacePieces
import Canon.Other.Proofs.Lemmas.Topology.GateParity
import Mathlib.Data.ZMod.Basic

/-!
# A curve of the surface along the knot is even

A loop of the open surface of the all-`A` state that runs once along the knot in a thin ribbon tube
passes through the middle of every band twice, once along each strand of its crossing. Between two
visits it stays in the piece of one circle. So every homomorphism to `ℤ / 2` kills it.

## Main results

* `Canon.StateSurface.Crossings.eventually_map_loop_eq_one`
-/

noncomputable section

open Set Filter Topology
open scoped Real

namespace Canon.StateSurface

/-- The negative side has the opposite sign. -/
lemma side_not (σ : Bool) : side (!σ) = -side σ := by cases σ <;> simp [side]

/-- Near a strand a point of the surface of a crossing lies on the side of its coordinate along
the strand, and far from the diagonal when that coordinate is large. -/
lemma diagonal_of_near_strand {h : Bool → ℝ} {w : (ℝ × ℝ) × ℝ} (hw : w ∈ cornerSurface h) {p : ℝ}
    (hp : p = w.1.1 ∧ |w.1.2| < 1 / 10 ∧ 1 / 2 < w.2 ∨
      p = w.1.2 ∧ |w.1.1| < 1 / 10 ∧ w.2 < -(1 / 2)) :
    (0 ≤ p → 0 ≤ w.1.1 + w.1.2) ∧ (p ≤ 0 → w.1.1 + w.1.2 ≤ 0) ∧
      (1 / 2 ≤ |p| → 1 / 2 ≤ |w.1.1 + w.1.2|) := by
  set s := w.1.1 + w.1.2 with hs
  have key : (∃ a : ℝ, 1 ≤ a ∧ s = a * p) ∨ 1 ≤ |s| ∧ 0 < s * p := by
    rcases hw with (⟨-, hz, he⟩ | hw) | hw
    · obtain ⟨z1, z2⟩ := abs_le.1 hz
      rcases hp with ⟨rfl, -, hz'⟩ | ⟨rfl, -, hz'⟩
      · refine Or.inl ⟨2 / (1 + w.2), (le_div_iff₀ (by linarith)).2 (by linarith), ?_⟩
        rw [div_mul_eq_mul_div, eq_div_iff (by linarith : (1 + w.2) ≠ 0)]
        linear_combination -he
      · refine Or.inl ⟨2 / (1 - w.2), (le_div_iff₀ (by linarith)).2 (by linarith), ?_⟩
        rw [div_mul_eq_mul_div, eq_div_iff (by linarith : (1 - w.2) ≠ 0)]
        linear_combination he
    all_goals
      obtain ⟨h1, h2, h3, -⟩ := bounds_of_mem_cornerArc hw.1
      simp only [side, if_true, Bool.false_eq_true, if_false, one_mul, neg_one_mul] at h1 h2 h3
      rcases hp with ⟨rfl, hv, -⟩ | ⟨rfl, hv, -⟩ <;> obtain ⟨v1, v2⟩ := abs_lt.1 hv <;>
        refine Or.inr ⟨le_abs.2 ?_, ?_⟩
      all_goals first
        | exact Or.inl (by linarith)
        | exact Or.inr (by linarith)
        | nlinarith
  rcases key with ⟨a, ha, e⟩ | ⟨h1, h2⟩
  · rw [e]
    refine ⟨fun h => mul_nonneg (by linarith) h, fun h => mul_nonpos_of_nonneg_of_nonpos
      (by linarith) h, fun h => h.trans ?_⟩
    rw [abs_mul, abs_of_pos (by linarith : 0 < a)]
    exact le_mul_of_one_le_left (abs_nonneg _) ha
  · refine ⟨fun h => ?_, fun h => ?_, fun _ => by linarith⟩ <;> nlinarith

namespace Crossings

variable {D : LinkDiagram} {L : Link}

/-- A point of the surface over a square is in the piece of the circle on its side of the
diagonal. -/
theorem bandPoint_mem_pieceSet (X : Crossings D L) {c : Fin D.numCrossings} {w : (ℝ × ℝ) × ℝ}
    (hu : w.1 ∈ Ioo (-3 : ℝ) 3 ×ˢ Ioo (-3 : ℝ) 3) (hz : -2 < w.2)
    (hw : X.bandPoint c w ∈ X.stateSurface) {σ : Bool} (hs : 0 ≤ side σ * (w.1.1 + w.1.2)) :
    X.bandPoint c w ∈ X.pieceSet (cornerSlot c σ) := by
  have hu' : w.1 ∈ outerSquare := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hu
  have hwall : ∀ τ, w ∈ cornerWall τ (X.depth (cornerSlot c τ)) →
      X.bandPoint c w ∈ X.pieceSet (cornerSlot c σ) := by
    rintro τ ⟨ha, hd, ht⟩
    obtain rfl : τ = σ := by
      have := (bounds_of_mem_cornerArc ha).2.2.1
      cases τ <;> cases σ <;> simp [side] at this hs ⊢ <;> linarith
    exact Or.inl (Or.inl ⟨(X.square_mem_stateCircle_iff c hu _).2 (by
      cases τ
      exacts [Or.inr ⟨ha, rfl⟩, Or.inl ⟨ha, rfl⟩]), hd, (X.isBelowEdge_square_iff hu' ha).2 ht⟩)
  rcases (X.mem_stateSurface_square_iff hu hz).1 hw with (h | h) | h
  exacts [Or.inr ⟨c, σ, rfl, w, ⟨h, by linarith⟩, rfl⟩, hwall true h, hwall false h]

/-- Over a square the middle of a band is near the diagonal. -/
theorem abs_lt_half_of_mem_gateSet (X : Crossings D L) {c d : Fin D.numCrossings}
    {w : (ℝ × ℝ) × ℝ} (hu : w.1 ∈ outerSquare) (h : X.bandPoint c w ∈ X.gateSet d) :
    |w.1.1 + w.1.2| < 1 / 2 := by
  obtain ⟨v, ⟨hv, hs, -⟩, e⟩ := h
  obtain ⟨-, e'⟩ := X.square_eq_square hu
    (mem_outerSquare_of_norm_le (abs_add_abs_le_of_mem_band hv)) (congrArg Prod.fst e)
  rwa [e'] at hs

/-- The side of the diagonal that the knot enters at a visit. -/
def forwardSide (x : Fin D.numCrossings × Bool) : Bool := x.2 && D.isPositive x.1

variable {K : Knot} (X : Crossings D K.1)

/-- The coordinates of a point of the surface near a visit. -/
theorem exists_bandPoint_of_visit (x : Fin D.numCrossings × Bool) {d a b : ℝ} (k : ℤ)
    (hd : |d| ≤ 2 * X.radius) (ha : |a| < 1 / 10) (hb : |b| < 1 / 10)
    (hq : (X.ribbon (X.time x + d + k, a), K.curve (X.time x + d + k) 2 + b) ∈ X.stateSurface) :
    ∃ w, X.bandPoint x.1 w = (X.ribbon (X.time x + d + k, a), K.curve (X.time x + d + k) 2 + b) ∧
      w.1 ∈ Ioo (-3 : ℝ) 3 ×ˢ Ioo (-3 : ℝ) 3 ∧ -2 < w.2 ∧
      (0 ≤ d → 0 ≤ side (forwardSide x) * (w.1.1 + w.1.2)) ∧
      (d ≤ 0 → 0 ≤ side (!forwardSide x) * (w.1.1 + w.1.2)) ∧
      (X.radius / 2 ≤ |d| → 1 / 2 ≤ |w.1.1 + w.1.2|) := by
  have hr := X.radius_pos
  obtain ⟨c, β⟩ := x
  obtain ⟨b1, b2⟩ := abs_lt.1 hb
  obtain ⟨a1, a2⟩ := abs_lt.1 ha
  have hz := X.curve_two_eq (c, β) (hd.trans (by linarith)) k
  have hd' : |d / X.radius| ≤ 2 := by
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]; linarith
  have hhalf : X.radius / 2 ≤ |d| → 1 / 2 ≤ |d / X.radius| := fun h => by
    rw [abs_div, abs_of_pos hr, le_div_iff₀ hr]; linarith
  cases β
  · have e := X.ribbon_lower c (v := -(d / X.radius)) (by rw [abs_neg]; linarith) k a
    rw [show X.time (c, false) - X.radius * -(d / X.radius) + k = X.time (c, false) + d + k by
      field_simp; ring] at e
    have hu : ((-a, -(d / X.radius)) : ℝ × ℝ) ∈ Ioo (-3 : ℝ) 3 ×ˢ Ioo (-3 : ℝ) 3 :=
      ⟨⟨by linarith, by linarith⟩, by linarith [abs_le.1 hd'], by linarith [abs_le.1 hd']⟩
    simp only [Bool.false_eq_true, if_false] at hz
    rw [e, hz] at hq ⊢
    obtain ⟨h1, h2, h3⟩ := diagonal_of_near_strand
      ((X.mem_stateSurface_square_iff hu (by linarith)).1 hq) (p := -(d / X.radius))
      (Or.inr ⟨rfl, by simpa using ha, by simp only; linarith⟩)
    refine ⟨((-a, -(d / X.radius)), -1 + b), rfl, hu, by simp only; linarith, fun h => ?_,
      fun h => ?_, fun h => h3 (by rw [abs_neg]; exact hhalf h)⟩
    · have := h2 (neg_nonpos.2 (div_nonneg h hr.le))
      simp only [forwardSide, Bool.false_and, side, Bool.false_eq_true, if_false] at this ⊢
      linarith
    · have := h1 (neg_nonneg.2 (div_nonpos_of_nonpos_of_nonneg h hr.le))
      rw [side_not]
      simp only [forwardSide, Bool.false_and, side, Bool.false_eq_true, if_false]
      linarith
  · have hs : (D.sign c : ℝ) = side (D.isPositive c) := by
      cases h : D.isPositive c <;> simp [LinkDiagram.sign, side, h]
    have hsa : |(D.sign c : ℝ)| = 1 := by
      cases h : D.isPositive c <;> simp [LinkDiagram.sign, h]
    have e := X.ribbon_upper c (u := D.sign c * (d / X.radius))
      (by rw [abs_mul, hsa, one_mul]; linarith) k a
    rw [show X.time (c, true) + D.sign c * (X.radius * (D.sign c * (d / X.radius))) + k =
        X.time (c, true) + d + k by
      rw [show (D.sign c : ℝ) * (X.radius * (D.sign c * (d / X.radius))) =
        (D.sign c * D.sign c) * (X.radius * (d / X.radius)) by ring, sign_mul_self, one_mul,
        mul_div_cancel₀ _ hr.ne']] at e
    have hsq : ∀ q : ℝ, (D.sign c : ℝ) * (D.sign c * q) = q := fun q => by
      rw [← mul_assoc, sign_mul_self, one_mul]
    have hu : (((D.sign c : ℝ) * (d / X.radius), -((D.sign c : ℝ) * a)) : ℝ × ℝ) ∈
        Ioo (-3 : ℝ) 3 ×ˢ Ioo (-3 : ℝ) 3 := by
      have h1 : |(D.sign c : ℝ) * (d / X.radius)| < 3 := by rw [abs_mul, hsa, one_mul]; linarith
      have h2 : |-((D.sign c : ℝ) * a)| < 3 := by rw [abs_neg, abs_mul, hsa, one_mul]; linarith
      exact ⟨abs_lt.1 h1, abs_lt.1 h2⟩
    simp only [if_true] at hz
    rw [e, hz] at hq ⊢
    obtain ⟨h1, h2, h3⟩ := diagonal_of_near_strand
      ((X.mem_stateSurface_square_iff hu (by linarith)).1 hq) (p := D.sign c * (d / X.radius))
      (Or.inl ⟨rfl, by simp only [abs_neg, abs_mul, hsa, one_mul]; exact ha,
        by simp only; linarith⟩)
    refine ⟨(((D.sign c : ℝ) * (d / X.radius), -((D.sign c : ℝ) * a)), 1 + b), rfl, hu,
      by simp only; linarith, fun h => ?_, fun h => ?_,
      fun h => h3 (by rw [abs_mul, hsa, one_mul]; exact hhalf h)⟩
    · have hq0 : 0 ≤ d / X.radius := div_nonneg h hr.le
      cases hb : D.isPositive c <;>
        simp only [forwardSide, Bool.true_and, hb, LinkDiagram.sign, side, Bool.false_eq_true,
          if_true, if_false, Int.cast_one, Int.cast_neg] at h1 h2 ⊢
      · linarith [h2 (by linarith)]
      · linarith [h1 (by linarith)]
    · have hq0 : d / X.radius ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hr.le
      cases hb : D.isPositive c <;>
        simp only [forwardSide, Bool.true_and, hb, LinkDiagram.sign, side, Bool.not_false,
          Bool.not_true, Bool.false_eq_true, if_true, if_false, Int.cast_one, Int.cast_neg]
          at h1 h2 ⊢
      · linarith [h1 (by linarith)]
      · linarith [h2 (by linarith)]

/-- A loop of the open surface once along the knot in a thin tube is killed by every homomorphism
to `ℤ / 2`. -/
theorem eventually_map_loop_eq_one (hfree : ∀ i, ∃ x, X.comp x = i)
    (hne : ∀ c, X.stateCircle (cornerSlot c true) ≠ X.stateCircle (cornerSlot c false))
    (hconn : IsPathConnected X.openStateSurface) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ (z : X.openStateSurface) (ℓ : Path z z),
      (∀ t : unitInterval, ∃ w : ℂ, ‖w‖ < δ ∧
        planeHeightHomeomorph (ℓ t) = X.ribbonMap (Circle.exp (2 * π * t), w)) →
      ∀ φ : FundamentalGroup X.openStateSurface z →* Multiplicative (ZMod 2),
        φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)) = 1 := by
  classical
  filter_upwards [X.eventually_ribbon_far, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 10)] with
    δ hfar hδ z ℓ hℓ φ
  have := isPathConnected_iff_pathConnectedSpace.1 hconn
  have hr := X.radius_pos
  have hlt : ∀ x : Fin D.numCrossings × Bool, 6 * X.radius < 1 := fun x =>
    have : Nonempty (Fin D.numCrossings) := ⟨x.1⟩
    X.six_mul_radius_lt_one
  let γ : C(ℝ, X.openStateSurface) := ⟨fun t => ℓ.extend (Int.fract t),
    ℓ.continuous_extend.continuousOn.comp_fract'' (by simp)⟩
  have hγ : ∀ t, ∃ a b : ℝ, |a| < δ ∧ |b| < δ ∧
      (γ t : (ℝ × ℝ) × ℝ) = (X.ribbon (t, a), K.curve t 2 + b) := fun t => by
    obtain ⟨w, hw, e⟩ := hℓ ⟨Int.fract t, Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    refine ⟨w.re, w.im, (Complex.abs_re_le_norm w).trans_lt hw,
      (Complex.abs_im_le_norm w).trans_lt hw, planeHeightHomeomorph.injective ?_⟩
    rw [← X.ribbonMap_exp, show Circle.exp (2 * π * t) = Circle.exp (2 * π * Int.fract t) from
      Circle.exp_eq_exp.2 ⟨⌊t⌋, by rw [Int.fract]; ring⟩, ← e]
    exact congrArg (fun q => planeHeightHomeomorph (Subtype.val q))
      (ℓ.extend_apply ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩)
  -- coordinates near a visit
  have hvisit : ∀ x (k : ℤ) t, |t - X.time x - k| ≤ 2 * X.radius →
      ∃ w, (γ t : (ℝ × ℝ) × ℝ) = X.bandPoint x.1 w ∧
        w.1 ∈ Ioo (-3 : ℝ) 3 ×ˢ Ioo (-3 : ℝ) 3 ∧ -2 < w.2 ∧
        (0 ≤ t - X.time x - k → 0 ≤ side (forwardSide x) * (w.1.1 + w.1.2)) ∧
        (t - X.time x - k ≤ 0 → 0 ≤ side (!forwardSide x) * (w.1.1 + w.1.2)) ∧
        (X.radius / 2 ≤ |t - X.time x - k| → 1 / 2 ≤ |w.1.1 + w.1.2|) := by
    intro x k t ht
    obtain ⟨a, b, ha, hb, e⟩ := hγ t
    have e' : X.time x + (t - X.time x - k) + k = t := by ring
    obtain ⟨w, hw, h⟩ := X.exists_bandPoint_of_visit x k ht (ha.trans hδ.2) (hb.trans hδ.2)
      (by rw [e', ← e]; exact (γ t).2.1)
    exact ⟨w, by rw [hw, e', e], h⟩
  -- pieces and gates in the open surface
  let P : Fin D.numCrossings × Fin 4 → Set X.openStateSurface := fun y =>
    Subtype.val ⁻¹' X.pieceSet y
  let M : Fin D.numCrossings → Set X.openStateSurface := fun c => Subtype.val ⁻¹' X.gateSet c
  have huniq : ∀ (q : X.openStateSurface), (∀ c, q ∉ M c) → ∀ {y y'}, q ∈ P y → q ∈ P y' →
      P y = P y' := fun q hq y y' h h' => by
    by_cases he : X.stateCircle y = X.stateCircle y'
    · simp only [P, X.pieceSet_congr he]
    · obtain ⟨c, σ, hc, -⟩ := X.exists_gateSet_of_mem_pieceSet hfree he q.2 h h'
      exact absurd hc (hq c)
  have hnogate : ∀ t, (∀ x (k : ℤ), X.radius / 2 ≤ |t - X.time x - k|) → ∀ c, γ t ∉ M c := by
    intro t ht c hc
    by_cases hf : t ∈ X.farParams
    · obtain ⟨a, b, ha, -, e⟩ := hγ t
      obtain ⟨v, ⟨hv, -⟩, ev⟩ := hc
      refine (hfar t hf a ha).1 c ⟨v.1, ?_, (congrArg Prod.fst (ev.trans e))⟩
      have := abs_add_abs_le_of_mem_band hv
      exact ⟨abs_le.1 (by linarith [abs_nonneg v.1.2]), abs_le.1 (by linarith [abs_nonneg v.1.1])⟩
    · simp only [farParams, mem_ofPred_eq, not_forall, not_le] at hf
      obtain ⟨x, k, hk⟩ := hf
      obtain ⟨w, ew, hu, -, -, -, h3⟩ := hvisit x k t hk.le
      have := X.abs_lt_half_of_mem_gateSet (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hu)
        (c := x.1) (d := c) (by rw [← ew]; exact hc)
      linarith [h3 (ht x k)]
  have hnear : ∀ {x y : Fin D.numCrossings × Bool} {k l : ℤ} {t : ℝ},
      |t - X.time x - k| < X.radius → |t - X.time y - l| < X.radius → x = y ∧ k = l := by
    intro x y k l t hx hy
    obtain rfl := X.eq_of_near (hx.le.trans (by linarith)) (hy.le.trans (by linarith))
    refine ⟨rfl, ?_⟩
    have h6 := hlt x
    have : |((k - l : ℤ) : ℝ)| < 1 := by
      push_cast
      rw [show (k : ℝ) - l = (t - X.time x - l) - (t - X.time x - k) by ring]
      exact (abs_sub _ _).trans_lt (by linarith)
    have : k - l = 0 := by simpa using (show |k - l| < 1 by exact_mod_cast this)
    omega
  -- the piece at each time
  let v : ℝ → Set X.openStateSurface := fun t =>
    if h : ∃ p : (Fin D.numCrossings × Bool) × ℤ, |t - X.time p.1 - p.2| < X.radius then
      P (cornerSlot h.choose.1.1
        (if 0 ≤ t - X.time h.choose.1 - h.choose.2 then forwardSide h.choose.1
          else !forwardSide h.choose.1))
    else P (X.exists_mem_pieceSet (γ t).2.1).choose
  have hwin : ∀ x (k : ℤ) t, |t - X.time x - k| < X.radius → v t = P (cornerSlot x.1
      (if 0 ≤ t - X.time x - k then forwardSide x else !forwardSide x)) := by
    intro x k t ht
    have h : ∃ p : (Fin D.numCrossings × Bool) × ℤ, |t - X.time p.1 - p.2| < X.radius :=
      ⟨(x, k), ht⟩
    obtain ⟨e1, e2⟩ := hnear h.choose_spec ht
    simp only [v, dif_pos h, e1, e2]
  have hvP : ∀ t, ∃ y, v t = P y := fun t => by
    simp only [v]; split_ifs <;> exact ⟨_, rfl⟩
  have hmem : ∀ t, γ t ∈ v t := fun t => by
    by_cases h : ∃ p : (Fin D.numCrossings × Bool) × ℤ, |t - X.time p.1 - p.2| < X.radius
    · obtain ⟨⟨x, k⟩, hk⟩ := h
      rw [hwin x k t hk]
      obtain ⟨w, ew, hu, hz, h1, h2, -⟩ := hvisit x k t (hk.le.trans (by linarith))
      show (γ t : (ℝ × ℝ) × ℝ) ∈ X.pieceSet _
      rw [ew]
      refine X.bandPoint_mem_pieceSet hu hz (ew ▸ (γ t).2.1) ?_
      split_ifs with hd
      exacts [h1 hd, h2 (not_le.1 hd).le]
    · simp only [v, dif_neg h]
      exact (X.exists_mem_pieceSet (γ t).2.1).choose_spec
  refine map_loop_eq_one_of_twice (γ := γ) (τ := X.time) (v := v) (gate := M)
    (side := fun c σ => P (cornerSlot c σ)) ?_ (fun t => ?_) hmem ?_
    (fun c σ => X.isSimplyConnected_pieceSet hfree hne _) X.isPathConnected_gateSet
    (fun c σ q hq => (X.gateSet_subset c σ hq).2) ?_ ?_ ℓ (fun t => ?_) (by decide) φ
  · intro x y k l h
    refine (hnear (t := X.time x + k) (k := k) (l := l) ?_ ?_).1
    · simpa using hr
    · rw [h]; simpa using hr
  · obtain ⟨y, hy⟩ := hvP t
    exact hy ▸ X.isSimplyConnected_pieceSet hfree hne y
  · intro t
    by_cases h : ∃ p : (Fin D.numCrossings × Bool) × ℤ, |t - X.time p.1 - p.2| < X.radius
    · obtain ⟨⟨x, k⟩, hk⟩ := h
      have e : t + 1 - X.time x - ((k + 1 : ℤ) : ℝ) = t - X.time x - k := by push_cast; ring
      rw [hwin x k t hk, hwin x (k + 1) (t + 1) (by rw [e]; exact hk), e]
    · have h' : ¬∃ p : (Fin D.numCrossings × Bool) × ℤ,
          |t + 1 - X.time p.1 - p.2| < X.radius := fun ⟨⟨x, k⟩, hk⟩ => h ⟨(x, k - 1), by
        rwa [show t - X.time x - ((k - 1 : ℤ) : ℝ) = t + 1 - X.time x - k by push_cast; ring]⟩
      have e : γ (t + 1) = γ t := congrArg ℓ.extend (Int.fract_add_one t)
      simp only [v, dif_neg h, dif_neg h']
      congr 2
      simp only [e]
  · intro t ht
    by_cases h : ∃ p : (Fin D.numCrossings × Bool) × ℤ, |t - X.time p.1 - p.2| < X.radius
    · obtain ⟨⟨x, k⟩, hk⟩ := h
      have hc : Continuous fun s : ℝ => s - X.time x - k := by fun_prop
      have hd : t - X.time x - k ≠ 0 := fun e => ht x k (by linarith)
      rcases hd.lt_or_gt with hd | hd
      · filter_upwards [(hc.abs).continuousAt.eventually (eventually_lt_nhds hk),
          hc.continuousAt.eventually (eventually_lt_nhds hd)] with s hs hs'
        rw [hwin x k s hs, hwin x k t hk, if_neg hs'.not_ge, if_neg hd.not_ge]
      · filter_upwards [(hc.abs).continuousAt.eventually (eventually_lt_nhds hk),
          hc.continuousAt.eventually (eventually_gt_nhds hd)] with s hs hs'
        rw [hwin x k s hs, hwin x k t hk, if_pos hs'.le, if_pos hd.le]
    · obtain ⟨y, hy⟩ := hvP t
      filter_upwards [Metric.ball_mem_nhds t (half_pos hr),
        γ.continuous.continuousAt.eventually
          ((X.isOpen_pieceSet hfree y).mem_nhds (show γ t ∈ P y from hy ▸ hmem t))] with s hs hs'
      rw [Metric.mem_ball, Real.dist_eq] at hs
      obtain ⟨y', hy'⟩ := hvP s
      rw [hy, hy']
      refine huniq (γ s) (hnogate s fun x k => ?_) (hy' ▸ hmem s) hs'
      have h1 : X.radius ≤ |t - X.time x - k| := not_lt.1 fun h' => h ⟨(x, k), h'⟩
      have h2 := abs_sub_abs_le_abs_sub (t - X.time x - k) (s - X.time x - k)
      rw [show t - X.time x - k - (s - X.time x - k) = -(s - t) by ring, abs_neg] at h2
      linarith
  · intro x k
    have e0 : X.time x + k - X.time x - k = 0 := by ring
    refine ⟨?_, !forwardSide x, ?_, ?_⟩
    · obtain ⟨w, ew, hu, hz, h1, h2, -⟩ :=
        hvisit x k (X.time x + k) (by rw [e0, abs_zero]; linarith)
      have hs : w.1.1 + w.1.2 = 0 := by
        have a1 := h1 e0.ge
        have a2 := h2 e0.le
        rw [side_not] at a2
        rcases hf : forwardSide x <;> simp only [hf, side, if_true, Bool.false_eq_true,
          if_false] at a1 a2 <;> linarith
      rcases (X.mem_stateSurface_square_iff hu hz).1 (ew ▸ (γ (X.time x + k)).2.1) with
          (hb | hb) | hb
      · show (γ (X.time x + k) : (ℝ × ℝ) × ℝ) ∈ X.gateSet x.1
        rw [ew]
        exact ⟨w, ⟨hb, by rw [hs]; norm_num,
          X.abs_lt_one_of_bandPoint hb (ew ▸ (γ (X.time x + k)).2)⟩, rfl⟩
      all_goals
        have := (bounds_of_mem_cornerArc hb.1).2.2.1
        rw [hs, mul_zero] at this
        linarith
    · have hc : Continuous fun s : ℝ => |s - X.time x - k| := by fun_prop
      filter_upwards [(hc.continuousAt.eventually (eventually_lt_nhds
        (show |X.time x + k - X.time x - k| < X.radius by rw [e0, abs_zero]; exact hr))).filter_mono
          nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs (hs' : s < X.time x + k)
      rw [hwin x k s hs, if_neg (by linarith)]
    · have hc : Continuous fun s : ℝ => |s - X.time x - k| := by fun_prop
      filter_upwards [(hc.continuousAt.eventually (eventually_lt_nhds
        (show |X.time x + k - X.time x - k| < X.radius by rw [e0, abs_zero]; exact hr))).filter_mono
          nhdsWithin_le_nhds, self_mem_nhdsWithin] with s hs (hs' : X.time x + k ≤ s)
      rw [hwin x k s hs, if_pos (by linarith), Bool.not_not]
  · rcases t.2.2.lt_or_eq with h | h
    · show ℓ t = ℓ.extend (Int.fract (t : ℝ))
      rw [Int.fract_eq_self.2 ⟨t.2.1, h⟩, ℓ.extend_apply t.2]
    · show ℓ t = ℓ.extend (Int.fract (t : ℝ))
      rw [show t = 1 from Subtype.ext h]
      simp

end Crossings

end Canon.StateSurface

end
