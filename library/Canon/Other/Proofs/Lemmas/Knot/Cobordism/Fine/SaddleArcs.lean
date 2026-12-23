import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.GenericSlices
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.HandleWindow
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.LinkRuns

/-!
# The slices at the two ends of a saddle window

Over the disc of a handle window of a saddle the first slice is an upper and a lower arc, the last
a right and a left one, with the same four ends on the rim.

## Main definitions

* `LinkCobordism.IsHandleWindow.corner`.

## Main results

* `LinkCobordism.IsHandleWindow.exists_arcs_before`,
  `LinkCobordism.IsHandleWindow.exists_arcs_after`.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon.LinkCobordism.IsHandleWindow

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- The corners of the saddle: the points of the height `h` on the rim of radius `r` over the
ends of the two arcs. -/
def corner (ε r : ℝ) (h : ℝ × ℝ → ℝ) (a b : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[a * Real.sqrt ((r ^ 2 - ε) / 2), b * Real.sqrt ((r ^ 2 + ε) / 2),
    h (a * Real.sqrt ((r ^ 2 - ε) / 2), b * Real.sqrt ((r ^ 2 + ε) / 2))]

variable {L₀ L₁ L : Link} {T : LinkCobordism L₀ L₁} {t ε r : ℝ} {w : ℝ → ℝ} {h : ℝ × ℝ → ℝ}

/-- No two points of a slice over the disc are one above the other. -/
theorem not_isDoublePoint_of_disc (hwin : T.IsHandleWindow t ε r 1 (-1) w h) {τ : ℝ}
    (hτ : |τ - t| ≤ ε) (hL : T.IsSliceAt τ L) {i : Fin L.numComponents} {u : ℝ}
    (hu : L.curve i u ∈ cylinderOver (roundDisc (0, 0) r)) : ¬ L.IsDoublePoint (i, u) := by
  rw [Link.isDoublePoint_iff_mem]
  rintro ⟨y, hy, hne, he⟩
  set x := L.curve i u with hx
  obtain ⟨e0, e1⟩ := Prod.ext_iff.1 he
  change y 0 = x 0 at e0
  change y 1 = x 1 at e1
  have hx' : x 0 ^ 2 + x 1 ^ 2 ≤ r ^ 2 := by simpa [cylinderOver, roundDisc] using hu
  have h₁ := ((hwin.mem_iff τ hτ x hx').1 (hL.1.ge (mem_iUnion.2 ⟨i, u, rfl⟩))).1
  have h₂ := ((hwin.mem_iff τ hτ y (by rw [e0, e1]; exact hx')).1 (hL.1.ge hy)).1
  refine hne (PiLp.ext fun k => ?_)
  fin_cases k
  exacts [e0, e1, by show y 2 = x 2; rw [h₁, h₂, e0, e1]]

/-- A path over the disc in the slice at `τ` that is injective, seen in the plane in the open disc
but for its ends, is an arc of the slice, one way or the other. -/
private theorem exists_arc (hwin : T.IsHandleWindow t ε r 1 (-1) w h) {τ : ℝ} (hτ : |τ - t| ≤ ε)
    (hL : T.IsSliceAt τ L) {γ : ℝ → R3} {a b : ℝ} (hab : a < b) (hγ : Continuous γ)
    (hinj : InjOn γ (Icc a b)) (hz : ∀ s ∈ Icc a b, γ s 2 = h (γ s 0, γ s 1))
    (hdisc : ∀ s ∈ Icc a b, γ s 0 ^ 2 + γ s 1 ^ 2 ≤ r ^ 2)
    (hopen : ∀ s ∈ Ioo a b, γ s 0 ^ 2 + γ s 1 ^ 2 < r ^ 2)
    (heq : ∀ s ∈ Icc a b,
      w (γ s 0 ^ 2 + γ s 1 ^ 2) * (τ - t + ε) = γ s 0 ^ 2 - γ s 1 ^ 2 + ε) :
    (L.IsArc (γ a) (γ b) (γ '' Icc a b) ∨ L.IsArc (γ b) (γ a) (γ '' Icc a b)) ∧
      γ '' Icc a b ⊆ L.image ∩ cylinderOver (roundDisc (0, 0) r) ∧
      ∀ y ∈ γ '' Icc a b, y ∈ cylinderOver (openRoundDisc (0, 0) r) ∨ y = γ a ∨ y = γ b := by
  have hmem : ∀ s ∈ Icc a b, γ s ∈ L.image := fun s hs => hL.1.le
    ((hwin.mem_iff τ hτ _ (hdisc s hs)).2 ⟨hz s hs, by linear_combination heq s hs⟩)
  have hcyl : ∀ s ∈ Icc a b, γ s ∈ cylinderOver (roundDisc (0, 0) r) := fun s hs => by
    simpa [cylinderOver, roundDisc] using hdisc s hs
  refine ⟨Link.exists_arc_of_injOn hab hγ.continuousOn hinj hmem fun s hs i u e =>
    hwin.not_isDoublePoint_of_disc hτ hL (e ▸ hcyl s hs), ?_, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact ⟨hmem s hs, hcyl s hs⟩
  · rintro _ ⟨s, hs, rfl⟩
    rcases eq_or_lt_of_le hs.1 with rfl | h₁
    · exact .inr (.inl rfl)
    rcases eq_or_lt_of_le hs.2 with rfl | h₂
    · exact .inr (.inr rfl)
    exact .inl (by simpa [cylinderOver, openRoundDisc] using hopen s ⟨h₁, h₂⟩)

/-- The first slice over the disc is an upper and a lower arc. -/
theorem exists_arcs_before (hwin : T.IsHandleWindow t ε r 1 (-1) w h)
    (hL : T.IsSliceAt (t - ε) L) :
    ∃ A A' : Set (EuclideanSpace ℝ (Fin 3)),
      (L.IsArc (corner ε r h (-1) 1) (corner ε r h 1 1) A ∨
        L.IsArc (corner ε r h 1 1) (corner ε r h (-1) 1) A) ∧
      (L.IsArc (corner ε r h (-1) (-1)) (corner ε r h 1 (-1)) A' ∨
        L.IsArc (corner ε r h 1 (-1)) (corner ε r h (-1) (-1)) A') ∧
      L.image ∩ cylinderOver (roundDisc (0, 0) r) = A ∪ A' ∧ Disjoint A A' ∧
      (∀ y ∈ A, y ∈ cylinderOver (openRoundDisc (0, 0) r) ∨
        y = corner ε r h (-1) 1 ∨ y = corner ε r h 1 1) ∧
      ∀ y ∈ A', y ∈ cylinderOver (openRoundDisc (0, 0) r) ∨
        y = corner ε r h (-1) (-1) ∨ y = corner ε r h 1 (-1) := by
  have hε := hwin.eps_pos
  have hεr := hwin.eps_le
  set c := Real.sqrt ((r ^ 2 - ε) / 2) with hc
  have hc2 : c ^ 2 = (r ^ 2 - ε) / 2 := Real.sq_sqrt (by linarith)
  have hc0 : 0 < c := Real.sqrt_pos.2 (by linarith)
  have hτ : |t - ε - t| ≤ ε := by simp [abs_of_pos hε]
  have he : ∀ s, s ^ 2 = c ^ 2 → Real.sqrt (s ^ 2 + ε) = Real.sqrt ((r ^ 2 + ε) / 2) :=
    fun s hs => by rw [hs, hc2]; ring_nf
  let γ : ℝ → ℝ → R3 := fun σ s =>
    !₂[s, σ * Real.sqrt (s ^ 2 + ε), h (s, σ * Real.sqrt (s ^ 2 + ε))]
  have h0 : ∀ σ s, γ σ s 0 = s := fun σ s => by simp [γ]
  have h1 : ∀ σ s, γ σ s 1 = σ * Real.sqrt (s ^ 2 + ε) := fun σ s => by simp [γ]
  have hsq : ∀ σ, σ ^ 2 = 1 → ∀ s, γ σ s 1 ^ 2 = s ^ 2 + ε := fun σ hσ s => by
    rw [h1, mul_pow, hσ, one_mul, Real.sq_sqrt (by positivity)]
  have harc : ∀ σ, σ ^ 2 = 1 →
      (L.IsArc (γ σ (-c)) (γ σ c) (γ σ '' Icc (-c) c) ∨
        L.IsArc (γ σ c) (γ σ (-c)) (γ σ '' Icc (-c) c)) ∧
      γ σ '' Icc (-c) c ⊆ L.image ∩ cylinderOver (roundDisc (0, 0) r) ∧
      ∀ y ∈ γ σ '' Icc (-c) c,
        y ∈ cylinderOver (openRoundDisc (0, 0) r) ∨ y = γ σ (-c) ∨ y = γ σ c := by
    intro σ hσ
    refine exists_arc hwin hτ hL (by linarith) ?_ (fun x _ y _ e => ?_)
      (fun s _ => by simp [γ]) (fun s hs => ?_) (fun s hs => ?_) fun s _ => ?_
    · have := hwin.contDiff.continuous
      fun_prop
    · rw [← h0 σ x, ← h0 σ y, e]
    · rw [h0, hsq σ hσ]
      nlinarith [hs.1, hs.2]
    · rw [h0, hsq σ hσ]
      nlinarith [hs.1, hs.2]
    · rw [h0, hsq σ hσ]
      ring
  have hcor : ∀ σ, γ σ (-c) = corner ε r h (-1) σ ∧ γ σ c = corner ε r h 1 σ := fun σ => by
    simp only [γ, corner, ← hc, he c rfl, he (-c) (neg_sq c), one_mul, neg_mul]
    exact ⟨trivial, trivial⟩
  obtain ⟨hT, hTsub, hTin⟩ := harc 1 (one_pow 2)
  obtain ⟨hB, hBsub, hBin⟩ := harc (-1) (by norm_num)
  rw [(hcor 1).1, (hcor 1).2] at hT hTin
  rw [(hcor (-1)).1, (hcor (-1)).2] at hB hBin
  refine ⟨γ 1 '' Icc (-c) c, γ (-1) '' Icc (-c) c, hT, hB,
    subset_antisymm ?_ (union_subset hTsub hBsub), Set.disjoint_left.2 ?_, hTin, hBin⟩
  · rintro y ⟨hy, hyd⟩
    have hy' : y 0 ^ 2 + y 1 ^ 2 ≤ r ^ 2 := by simpa [cylinderOver, roundDisc] using hyd
    obtain ⟨h2, h3⟩ := (hwin.mem_iff _ hτ y hy').1 (hL.1.ge hy)
    have hy1 : y 1 ^ 2 = y 0 ^ 2 + ε := by linear_combination h3
    have hs : y 0 ∈ Icc (-c) c := by
      constructor <;> nlinarith
    have habs : |y 1| = Real.sqrt (y 0 ^ 2 + ε) := by rw [← hy1, Real.sqrt_sq_eq_abs]
    rcases le_or_gt 0 (y 1) with hpos | hneg
    · refine .inl ⟨y 0, hs, PiLp.ext fun k => ?_⟩
      rw [abs_of_nonneg hpos] at habs
      fin_cases k <;> simp [γ, ← habs, h2]
    · refine .inr ⟨y 0, hs, PiLp.ext fun k => ?_⟩
      rw [abs_of_neg hneg] at habs
      fin_cases k <;> simp [γ, ← habs, h2]
  · rintro _ ⟨x, -, rfl⟩ ⟨y, -, e⟩
    have e1 := congrArg (fun z : R3 => z 1) e
    simp [γ] at e1
    nlinarith [Real.sqrt_pos.2 (show 0 < x ^ 2 + ε by positivity),
      Real.sqrt_pos.2 (show 0 < y ^ 2 + ε by positivity)]

/-- The last slice over the disc is a right and a left arc. -/
theorem exists_arcs_after (hwin : T.IsHandleWindow t ε r 1 (-1) w h)
    (hL : T.IsSliceAt (t + ε) L) :
    ∃ A A' : Set (EuclideanSpace ℝ (Fin 3)),
      (L.IsArc (corner ε r h 1 (-1)) (corner ε r h 1 1) A ∨
        L.IsArc (corner ε r h 1 1) (corner ε r h 1 (-1)) A) ∧
      (L.IsArc (corner ε r h (-1) (-1)) (corner ε r h (-1) 1) A' ∨
        L.IsArc (corner ε r h (-1) 1) (corner ε r h (-1) (-1)) A') ∧
      L.image ∩ cylinderOver (roundDisc (0, 0) r) = A ∪ A' ∧ Disjoint A A' ∧
      (∀ y ∈ A, y ∈ cylinderOver (openRoundDisc (0, 0) r) ∨
        y = corner ε r h 1 (-1) ∨ y = corner ε r h 1 1) ∧
      ∀ y ∈ A', y ∈ cylinderOver (openRoundDisc (0, 0) r) ∨
        y = corner ε r h (-1) (-1) ∨ y = corner ε r h (-1) 1 := by
  have hε := hwin.eps_pos
  have hεr := hwin.eps_le
  have hwc := hwin.continuous_weight
  obtain ⟨ℓ, hℓ, hwL⟩ := hwin.weight_lipschitz
  have hτ : |t + ε - t| ≤ ε := by simp [abs_of_pos hε]
  -- the squares of the coordinates as functions of the squared radius
  let X : ℝ → ℝ := fun q => (q + 2 * ε * w q - ε) / 2
  let Y : ℝ → ℝ := fun q => (q - 2 * ε * w q + ε) / 2
  have hY : ∀ q q', q < q' → Y q < Y q' := fun q q' hlt => by
    have := (abs_le.1 ((hwL q' q).trans_eq (by rw [abs_of_pos (sub_pos.2 hlt)]))).2
    simp only [Y]
    nlinarith
  have hwε : w ε = 1 := hwin.weight_one ε hε.le (by linarith)
  have hYε : Y ε = 0 := by simp only [Y, hwε]; ring
  have hXpos : ∀ q, ε ≤ q → 0 < X q := fun q hq => by
    rcases eq_or_lt_of_le hq with rfl | hlt
    · simp only [X, hwε]; linarith
    · simp only [X]; nlinarith [(hwin.weight_mem q).1]
  set d := r ^ 2 - ε with hd
  let u : ℝ → ℝ := fun s => Real.sqrt (Y (ε + s))
  let f : ℝ → ℝ := fun s => u (max s 0) - u (max (-s) 0)
  have hu : ∀ {s s'}, 0 ≤ s → s < s' → u s < u s' := fun {s s'} hs hlt => by
    refine Real.sqrt_lt_sqrt ?_ (hY _ _ (by linarith))
    rcases eq_or_lt_of_le hs with rfl | hpos
    · rw [add_zero, hYε]
    · exact hYε ▸ (hY ε _ (by linarith)).le
  have hu0 : u 0 = 0 := by simp [u, hYε]
  have hf : StrictMono f := fun s s' hlt => by
    have hmono : ∀ {a b}, 0 ≤ a → a ≤ b → u a ≤ u b := fun ha hab =>
      (eq_or_lt_of_le hab).elim (fun e => e ▸ le_rfl) fun e => (hu ha e).le
    simp only [f]
    rcases le_or_gt s' 0 with e | e
    · rw [max_eq_right e, max_eq_right (by linarith : s ≤ 0), max_eq_left (by linarith : 0 ≤ -s'),
        max_eq_left (by linarith : 0 ≤ -s)]
      linarith [hu (by linarith : 0 ≤ -s') (by linarith : -s' < -s)]
    · rw [max_eq_left e.le, max_eq_right (by linarith : -s' ≤ 0), hu0, sub_zero]
      have hneg : 0 ≤ u (max (-s) 0) := Real.sqrt_nonneg _
      rcases le_or_gt s 0 with e' | e'
      · rw [max_eq_right e', hu0]
        linarith [hu le_rfl e]
      · rw [max_eq_left e'.le]
        linarith [hu e'.le hlt]
  have hf2 : ∀ s, f s ^ 2 = Y (ε + |s|) := fun s => by
    have hY0 : 0 ≤ Y (ε + |s|) := by
      rcases eq_or_lt_of_le (abs_nonneg s) with e | e
      · rw [← e, add_zero, hYε]
      · exact hYε ▸ (hY ε _ (by linarith)).le
    rcases le_or_gt 0 s with e | e
    · simp only [f, max_eq_left e, max_eq_right (neg_nonpos.2 e), hu0, sub_zero]
      rw [abs_of_nonneg e] at hY0 ⊢
      exact Real.sq_sqrt hY0
    · simp only [f, max_eq_right e.le, max_eq_left (neg_nonneg.2 e.le), hu0, zero_sub, neg_sq]
      rw [abs_of_neg e] at hY0 ⊢
      exact Real.sq_sqrt hY0
  let γ : ℝ → ℝ → R3 := fun σ s => !₂[σ * Real.sqrt (X (ε + |s|)), f s,
    h (σ * Real.sqrt (X (ε + |s|)), f s)]
  have hsum : ∀ σ, σ ^ 2 = 1 → ∀ s,
      γ σ s 0 ^ 2 + γ σ s 1 ^ 2 = ε + |s| ∧ γ σ s 0 ^ 2 = X (ε + |s|) := fun σ hσ s => by
    have e0 : γ σ s 0 ^ 2 = X (ε + |s|) := by
      simp only [γ, Matrix.cons_val_zero]
      rw [mul_pow, hσ, one_mul, Real.sq_sqrt (hXpos _ (by linarith [abs_nonneg s])).le]
    refine ⟨?_, e0⟩
    rw [e0, show γ σ s 1 = f s by simp [γ], hf2]
    simp only [X, Y]; ring
  have harc : ∀ σ, σ ^ 2 = 1 →
      (L.IsArc (γ σ (-d)) (γ σ d) (γ σ '' Icc (-d) d) ∨
        L.IsArc (γ σ d) (γ σ (-d)) (γ σ '' Icc (-d) d)) ∧
      γ σ '' Icc (-d) d ⊆ L.image ∩ cylinderOver (roundDisc (0, 0) r) ∧
      ∀ y ∈ γ σ '' Icc (-d) d,
        y ∈ cylinderOver (openRoundDisc (0, 0) r) ∨ y = γ σ (-d) ∨ y = γ σ d := by
    intro σ hσ
    refine exists_arc hwin hτ hL (by linarith) ?_
      (fun x _ y _ e => hf.injective ?_) (fun s _ => by simp [γ]) (fun s hs => ?_)
      (fun s hs => ?_) fun s _ => ?_
    · have := hwin.contDiff.continuous
      simp only [γ, f, u, X, Y]
      fun_prop
    · simpa [γ] using congrArg (fun z : R3 => z 1) e
    · rw [(hsum σ hσ s).1]
      linarith [abs_le.2 (show -d ≤ s ∧ s ≤ d from hs)]
    · rw [(hsum σ hσ s).1]
      linarith [abs_lt.2 (show -d < s ∧ s < d from hs)]
    · obtain ⟨e, e0⟩ := hsum σ hσ s
      rw [e]
      simp only [X] at e0
      linarith
  have hcor : ∀ σ, γ σ (-d) = corner ε r h σ (-1) ∧ γ σ d = corner ε r h σ 1 := fun σ => by
    have hd0 : 0 < d := by linarith
    have hw0 : w (r ^ 2) = 0 := hwin.weight_zero _ (by linarith [sq_nonneg r])
    have hXd : X (ε + d) = (r ^ 2 - ε) / 2 := by
      rw [show ε + d = r ^ 2 by ring]; simp only [X, hw0]; ring
    have hud : u d = Real.sqrt ((r ^ 2 + ε) / 2) := by
      simp only [u, show ε + d = r ^ 2 by ring, Y, hw0]; ring_nf
    simp only [γ, corner, f, abs_neg, abs_of_pos hd0, hXd, neg_neg, max_eq_left hd0.le,
      max_eq_right (by linarith : -d ≤ 0), hu0, hud, zero_sub, sub_zero, one_mul, neg_mul]
    exact ⟨trivial, trivial⟩
  obtain ⟨hR, hRsub, hRin⟩ := harc 1 (one_pow 2)
  obtain ⟨hS, hSsub, hSin⟩ := harc (-1) (by norm_num)
  rw [(hcor 1).1, (hcor 1).2] at hR hRin
  rw [(hcor (-1)).1, (hcor (-1)).2] at hS hSin
  refine ⟨γ 1 '' Icc (-d) d, γ (-1) '' Icc (-d) d, hR, hS,
    subset_antisymm ?_ (union_subset hRsub hSsub), Set.disjoint_left.2 ?_, hRin, hSin⟩
  · rintro y ⟨hy, hyd⟩
    have hy' : y 0 ^ 2 + y 1 ^ 2 ≤ r ^ 2 := by simpa [cylinderOver, roundDisc] using hyd
    obtain ⟨h2, h3⟩ := (hwin.mem_iff _ hτ y hy').1 (hL.1.ge hy)
    set q := y 0 ^ 2 + y 1 ^ 2 with hq
    have hy1 : y 1 ^ 2 = Y q := by simp only [Y, hq] at h3 ⊢; linarith
    have hy0 : y 0 ^ 2 = X q := by simp only [X, Y] at hy1 ⊢; linarith
    have hqε : ε ≤ q := by
      by_contra hlt
      have := hY q ε (not_le.1 hlt)
      linarith [sq_nonneg (y 1)]
    obtain ⟨s, hs, hsq⟩ : ∃ s, f s = y 1 ∧ |s| = q - ε := by
      have hroot : u (q - ε) = |y 1| := by
        simp only [u, add_sub_cancel, ← hy1, Real.sqrt_sq_eq_abs]
      rcases le_or_gt 0 (y 1) with e | e
      · refine ⟨q - ε, ?_, abs_of_nonneg (by linarith)⟩
        simp only [f, max_eq_left (by linarith : 0 ≤ q - ε),
          max_eq_right (by linarith : -(q - ε) ≤ 0), hu0, sub_zero, hroot, abs_of_nonneg e]
      · refine ⟨-(q - ε), ?_, by rw [abs_neg, abs_of_nonneg (by linarith)]⟩
        simp only [f, max_eq_right (by linarith : -(q - ε) ≤ 0), neg_neg,
          max_eq_left (by linarith : 0 ≤ q - ε), hu0, zero_sub, hroot, abs_of_neg e]
    have hsI : s ∈ Icc (-d) d := abs_le.1 (by rw [hsq]; linarith)
    have hx : |y 0| = Real.sqrt (X (ε + |s|)) := by
      rw [hsq, add_sub_cancel, ← hy0, Real.sqrt_sq_eq_abs]
    rcases le_or_gt 0 (y 0) with e | e
    · refine .inl ⟨s, hsI, PiLp.ext fun k => ?_⟩
      rw [abs_of_nonneg e] at hx
      fin_cases k <;> simp [γ, hs, ← hx, h2]
    · refine .inr ⟨s, hsI, PiLp.ext fun k => ?_⟩
      rw [abs_of_neg e] at hx
      fin_cases k <;> simp [γ, hs, ← hx, h2]
  · rintro _ ⟨x, -, rfl⟩ ⟨y, -, e⟩
    have e0 := congrArg (fun z : R3 => z 0) e
    simp [γ] at e0
    linarith [Real.sqrt_pos.2 (hXpos (ε + |x|) (by linarith [abs_nonneg x])),
      Real.sqrt_pos.2 (hXpos (ε + |y|) (by linarith [abs_nonneg y]))]

end Canon.LinkCobordism.IsHandleWindow
