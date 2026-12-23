/-
The passages of a circle through a periodic strip.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.LevelIn
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.NullSegment
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.PartPieces
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.PartTorus
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.StripLevels
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Strips

/-!
# Passages of a circle through a strip

A simple circle of the level lifts, between its crossings with the dividing circle and the bottom
circle, to passages through the open strips of a frame, each from a point of a side, or a spot
there, to another. Two passages that meet are one passage run at times that differ by a period.
So a passage across the strip separates, and the heights of the ends of the passages across are
the ends of disjoint chords of a periodic strip.

## Main definitions

* `Manifold3.SeifertIsotopy.LevelFrame.IsPassage`: a lifted stretch through an open strip.
* `Manifold3.SeifertIsotopy.LevelFrame.crossingEnds`: the heights of the ends of those across.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsPassage.eq_of_meet`
* `Manifold3.SeifertIsotopy.LevelFrame.IsPassage.not_separated`
* `Manifold3.SeifertIsotopy.LevelFrame.isStripRel_crossingEnds`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  (F : LevelFrame L A A' D D' α β)

/-- A stretch of a circle with a lift through an open strip from one point of its sides, or spot
there, to another. -/
structure IsPassage (γ : C(ℝ, L)) (k : ℤ) (u w : ℝ) (c : ℝ → ℂ) : Prop where
  lt : u < w
  continuousOn : ContinuousOn c (Icc u w)
  re_mem : ∀ t ∈ Ioo u w, (c t).re ∈ Ioo ((k : ℝ) / 2) ((k + 1) / 2)
  lift : ∀ t ∈ Ioo u w, F.chart (c t) = γ t
  left_mem : c u ∈ stripSides k
  right_mem : c w ∈ stripSides k

/-- The heights on the left and on the right of the ends of the passages across a strip. -/
def crossingEnds (γ : C(ℝ, L)) (k : ℤ) : Set (ℝ × ℝ) :=
  {p | ∃ (u w : ℝ) (c : ℝ → ℂ), F.IsPassage γ k u w c ∧
    (c u = ⟨k / 2, p.1⟩ ∧ c w = ⟨(k + 1) / 2, p.2⟩ ∨
      c u = ⟨(k + 1) / 2, p.2⟩ ∧ c w = ⟨k / 2, p.1⟩)}

variable {F} {γ : C(ℝ, L)} {k : ℤ} {u w u' w' : ℝ} {c c' : ℝ → ℂ}

namespace IsPassage

theorem notMem_spots (h : F.IsPassage γ k u w c) {t : ℝ} (ht : t ∈ Ioo u w) : c t ∉ spots := by
  rintro ⟨m, n, hm, -⟩
  obtain ⟨h1, h2⟩ := h.re_mem t ht
  rw [hm] at h1 h2
  have e1 : k < m := by exact_mod_cast (show (k : ℝ) < m by linarith)
  have e2 : m < k + 1 := by exact_mod_cast (show (m : ℝ) < k + 1 by linarith)
  omega

theorem notMem_sides (h : F.IsPassage γ k u w c) {t : ℝ} (ht : t ∈ Ioo u w) :
    c t ∉ stripSides k := fun hs => by
  obtain ⟨h1, h2⟩ := h.re_mem t ht
  rcases hs with hs | hs <;> linarith

/-- The vertical translates of a passage. -/
theorem add_height (h : F.IsPassage γ k u w c) (n : ℤ) :
    F.IsPassage γ k u w fun t => c t + n * Complex.I := by
  refine ⟨h.lt, h.continuousOn.add continuousOn_const, fun t ht => ?_, fun t ht => ?_, ?_, ?_⟩
  · simpa using h.re_mem t ht
  · have hn : c t + n * Complex.I ∉ spots := by
      rintro ⟨m, l, hm, -⟩
      obtain ⟨h1, h2⟩ := h.re_mem t ht
      simp at hm
      rw [hm] at h1 h2
      have e1 : k < m := by exact_mod_cast (show (k : ℝ) < m by linarith)
      have e2 : m < k + 1 := by exact_mod_cast (show (m : ℝ) < k + 1 by linarith)
      omega
    rw [← h.lift t ht, (F.chart_eq_iff _ (h.notMem_spots ht) _ hn).2 ⟨0, n, by simp⟩]
  · simpa [stripSides] using h.left_mem
  · simpa [stripSides] using h.right_mem

/-- Two lifts of one stretch of the circle through the strip agree on it if they do at one of
its points or ends. -/
theorem eq_of_overlap (hγ : IsCrossingCircle (D := D) γ) (h : F.IsPassage γ k u w c)
    (h' : F.IsPassage γ k u' w' c') {j : ℤ} {p q x : ℝ} (hpq : p < q)
    (hsub : ∀ t ∈ Ioo p q, t ∈ Ioo u w ∧ t + j ∈ Ioo u' w') (hx : x ∈ Icc p q)
    (hxy : c' (x + j) = c x) : EqOn (fun t => c' (t + j)) c (Icc p q) := by
  have hI : Icc p q ⊆ Icc u w ∧ MapsTo (fun t => t + (j : ℝ)) (Icc p q) (Icc u' w') := by
    have h1 : u ≤ p ∧ q ≤ w := (Ioo_subset_Ioo_iff hpq).1 fun t ht => (hsub t ht).1
    have h2 : u' - j ≤ p ∧ q ≤ w' - j := (Ioo_subset_Ioo_iff hpq).1 fun t ht =>
      ⟨by linarith [(hsub t ht).2.1], by linarith [(hsub t ht).2.2]⟩
    exact ⟨Icc_subset_Icc h1.1 h1.2, fun t ht =>
      ⟨by linarith [ht.1, h2.1], by linarith [ht.2, h2.2]⟩⟩
  set g : ℝ → ℂ := fun t => c' (t + j) - c t
  have hgc : ContinuousOn g (Icc p q) :=
    (h'.continuousOn.comp (continuous_id.add continuous_const).continuousOn hI.2).sub
      (h.continuousOn.mono hI.1)
  have hgint : ∀ t ∈ Ioo p q, ∃ m n : ℤ, g t = m + n * Complex.I := fun t ht => by
    obtain ⟨m, n, hmn⟩ := (F.chart_eq_iff _ (h.notMem_spots (hsub t ht).1) _
      (h'.notMem_spots (hsub t ht).2)).1 (by
        rw [h.lift _ (hsub t ht).1, h'.lift _ (hsub t ht).2, hγ.apply_add_int])
    exact ⟨m, n, by simp [g, hmn]⟩
  obtain ⟨z, hz⟩ := nonempty_Ioo.2 hpq
  have hconst : EqOn g (fun _ => g z) (Icc p q) := by
    refine EqOn.of_subset_closure (fun t ht => Complex.ext
      (eq_of_intValued isPreconnected_Ioo
        (Complex.continuous_re.comp_continuousOn (hgc.mono Ioo_subset_Icc_self))
        (fun s hs => by obtain ⟨m, n, hs⟩ := hgint s hs; exact ⟨m, by simp [hs]⟩) ht hz)
      (eq_of_intValued isPreconnected_Ioo
        (Complex.continuous_im.comp_continuousOn (hgc.mono Ioo_subset_Icc_self))
        (fun s hs => by obtain ⟨m, n, hs⟩ := hgint s hs; exact ⟨n, by simp [hs]⟩) ht hz))
      hgc continuousOn_const Ioo_subset_Icc_self (closure_Ioo hpq.ne).ge
  intro t ht
  have h0 : g t = g x := (hconst ht).trans (hconst hx).symm
  simpa [g, hxy, sub_eq_zero] using h0

/-- **Two passages that meet are one**, run at times that differ by a period. -/
theorem eq_of_meet (hγ : IsCrossingCircle (D := D) γ) (h : F.IsPassage γ k u w c)
    (h' : F.IsPassage γ k u' w' c') {x y : ℝ} (hx : x ∈ Ioo u w) (hy : y ∈ Ioo u' w')
    (hxy : c x = c' y) :
    ∃ j : ℤ, u' = u + j ∧ w' = w + j ∧ y = x + j ∧ ∀ t ∈ Icc u w, c' (t + j) = c t := by
  obtain ⟨j, rfl⟩ := hγ.exists_int_of_eq (s := x) (t := y) (Subtype.ext (by
    rw [← h.lift x hx, ← h'.lift y hy, hxy]))
  set p := max u (u' - j) with hp
  set q := min w (w' - j) with hq
  have hxpq : x ∈ Ioo p q := ⟨max_lt hx.1 (by linarith [hy.1]), lt_min hx.2 (by linarith [hy.2])⟩
  have heq := h.eq_of_overlap hγ h' (hxpq.1.trans hxpq.2) (fun t ht => by
    obtain ⟨h1, h2⟩ := max_lt_iff.1 ht.1
    obtain ⟨h3, h4⟩ := lt_min_iff.1 ht.2
    exact ⟨⟨h1, h3⟩, by linarith, by linarith⟩) (Ioo_subset_Icc_self hxpq) hxy.symm
  have hp' := heq ⟨le_rfl, (hxpq.1.trans hxpq.2).le⟩
  have hq' := heq ⟨(hxpq.1.trans hxpq.2).le, le_rfl⟩
  simp only at hp' hq'
  have hu : u' = u + j := by
    rcases lt_trichotomy (u' - j) u with hlt | he | hgt
    · rw [show p = u from max_eq_left hlt.le] at hp'
      have hs := h.left_mem
      rw [← hp'] at hs
      exact absurd hs (h'.notMem_sides ⟨by linarith, by linarith [hy.2, hx.1]⟩)
    · linarith
    · rw [show p = u' - j from max_eq_right hgt.le, sub_add_cancel] at hp'
      have hs := h'.left_mem
      rw [hp'] at hs
      exact absurd hs (h.notMem_sides ⟨hgt, by linarith [hy.1, hx.2]⟩)
  have hw : w' = w + j := by
    rcases lt_trichotomy (w' - j) w with hlt | he | hgt
    · rw [show q = w' - j from min_eq_right hlt.le, sub_add_cancel] at hq'
      have hs := h'.right_mem
      rw [hq'] at hs
      exact absurd hs (h.notMem_sides ⟨by linarith [hy.2, hx.1], hlt⟩)
    · linarith
    · rw [show q = w from min_eq_left hgt.le] at hq'
      have hs := h.right_mem
      rw [← hq'] at hs
      exact absurd hs (h'.notMem_sides ⟨by linarith [hy.1, hx.2], by linarith⟩)
  refine ⟨j, hu, hw, rfl, fun t ht => heq ?_⟩
  rw [show p = u by simp [hp, hu], show q = w by simp [hq, hw]]
  exact ht

/-- The value of the circle at an end off the spots. -/
theorem eq_chart_end [T2Space M] (h : F.IsPassage γ k u w c) {τ : ℝ} (hτ : τ = u ∨ τ = w)
    (hne : c τ ∉ spots) : (γ τ : M) = F.chart (c τ) := by
  have hτI : τ ∈ Icc u w := by
    rcases hτ with rfl | rfl
    exacts [left_mem_Icc.2 h.lt.le, right_mem_Icc.2 h.lt.le]
  have hc := (F.continuousAt_chart hne).comp_continuousWithinAt
    ((h.continuousOn τ hτI).mono Ioo_subset_Icc_self)
  have : (𝓝[Ioo u w] τ).NeBot := mem_closure_iff_nhdsWithin_neBot.1
    (by rw [closure_Ioo h.lt.ne]; exact hτI)
  exact tendsto_nhds_unique ((continuous_subtype_val.comp γ.continuous).continuousWithinAt
    (s := Ioo u w) (x := τ)) (hc.congr' (eventually_of_mem self_mem_nhdsWithin h.lift))

/-- A passage lies in the part of its strip. -/
theorem mem_part (h : F.IsPassage γ k u w c) {t : ℝ} (ht : t ∈ Ioo u w) :
    (γ t : M) ∈ F.part (stripPart k) := by
  rw [← h.lift t ht]
  exact F.image_strip k
    (mem_image_of_mem _ ⟨Ioo_subset_Icc_self (h.re_mem t ht), h.notMem_spots ht⟩)

/-- **Two passages from one point of a side are one**, as the circle changes parts there. -/
theorem eq_of_shared_end [T2Space M] (hγ : IsCrossingCircle (D := D) γ)
    (hcross : ∀ t, (γ t : M) ∈ D' → ∃ d : OpenPartialHomeomorph L ℂ, γ t ∈ d.source ∧
      d (γ t) = 0 ∧ d '' (range γ ∩ d.source) = {z | z.im = 0} ∩ d.target ∧
      d '' ((Subtype.val ⁻¹' D') ∩ d.source) = {z | z.re = 0} ∩ d.target)
    (h : F.IsPassage γ k u w c) (h' : F.IsPassage γ k u' w' c') {τ τ' : ℝ} (hτ : τ = u ∨ τ = w)
    (hτ' : τ' = u' ∨ τ' = w') (he : c' τ' = c τ) (hne : c τ ∉ spots) :
    ∃ j : ℤ, u' = u + j ∧ w' = w + j ∧ ∀ t ∈ Icc u w, c' (t + j) = c t := by
  obtain ⟨j, rfl⟩ := hγ.exists_int_of_eq (s := τ) (t := τ') (Subtype.ext (by
    rw [h.eq_chart_end hτ hne, h'.eq_chart_end hτ' (he ▸ hne), he]))
  have hD' : (γ τ : M) ∈ D' := by
    rw [h.eq_chart_end hτ hne, F.chart_mem_dividing _ hne]
    have hs : c τ ∈ stripSides k := by
      rcases hτ with rfl | rfl
      exacts [h.left_mem, h.right_mem]
    rcases hs with g | g
    exacts [⟨k, g⟩, ⟨k + 1, by rw [g]; push_cast; ring⟩]
  have hi : stripPart k ≠ 0 := by unfold stripPart; split_ifs <;> decide
  have hinj : InjOn γ (Icc (τ - 1 / 4) (τ + 1 / 4)) := fun x hx y hy e =>
    hγ.eq_of_abs_lt e (abs_lt.2 ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩)
  have hE : (Subtype.val ⁻¹' (Subtype.val '' range γ) : Set L) = range γ :=
    preimage_image_eq _ Subtype.val_injective
  -- not in the same part on both sides
  have hboth : ¬((∀ᶠ t in 𝓝[<] τ, (γ t : M) ∈ F.part (stripPart k)) ∧
      ∀ᶠ t in 𝓝[>] τ, (γ t : M) ∈ F.part (stripPart k)) := fun hb =>
    F.part_ne_of_crossing γ.continuous (by norm_num : (0 : ℝ) < 1 / 4) hinj
      (E := Subtype.val '' range γ) (fun s => mem_image_of_mem _ (mem_range_self s)) hD'
      (by rw [hE]; exact hcross τ hD') hi hi hb.1 hb.2 rfl
  have hfw : ∀ {a b : ℝ} {d : ℝ → ℂ}, F.IsPassage γ k a b d → τ + j = a →
      ∀ᶠ t in 𝓝[>] τ, (γ t : M) ∈ F.part (stripPart k) := fun {a b} _ hd ha => by
    filter_upwards [Ioo_mem_nhdsGT (show τ < b - (j : ℝ) by linarith [hd.lt])] with t ht
    rw [← hγ.apply_add_int t j]
    exact hd.mem_part ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hbw : ∀ {a b : ℝ} {d : ℝ → ℂ}, F.IsPassage γ k a b d → τ + j = b →
      ∀ᶠ t in 𝓝[<] τ, (γ t : M) ∈ F.part (stripPart k) := fun {a b} _ hd hb => by
    filter_upwards [Ioo_mem_nhdsLT (show a - (j : ℝ) < τ by linarith [hd.lt])] with t ht
    rw [← hγ.apply_add_int t j]
    exact hd.mem_part ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨p, q, hpq, hτpq, hsub⟩ : ∃ p q, p < q ∧ τ ∈ Icc p q ∧
      ∀ t ∈ Ioo p q, t ∈ Ioo u w ∧ t + j ∈ Ioo u' w' := by
    have := h.lt
    have := h'.lt
    rcases hτ with rfl | rfl <;> rcases hτ' with g | g
    · refine ⟨τ, τ + min (w - τ) (w' - u'), by simp [h.lt, h'.lt],
        ⟨le_rfl, by simp [h.lt.le, h'.lt.le]⟩, fun t ht => ?_⟩
      have := min_le_left (w - τ) (w' - u')
      have := min_le_right (w - τ) (w' - u')
      exact ⟨⟨ht.1, by linarith [ht.2]⟩, by linarith [ht.1], by linarith [ht.2]⟩
    · exact absurd ⟨hbw h' g, eventually_of_mem (Ioo_mem_nhdsGT h.lt) fun t ht => h.mem_part ht⟩
        hboth
    · exact absurd ⟨eventually_of_mem (Ioo_mem_nhdsLT h.lt) fun t ht => h.mem_part ht, hfw h' g⟩
        hboth
    · refine ⟨τ - min (τ - u) (w' - u'), τ, by simp [h.lt, h'.lt],
        ⟨by simp [h.lt.le, h'.lt.le], le_rfl⟩, fun t ht => ?_⟩
      have := min_le_left (τ - u) (w' - u')
      have := min_le_right (τ - u) (w' - u')
      exact ⟨⟨by linarith [ht.1], ht.2⟩, by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨x, hx⟩ := nonempty_Ioo.2 hpq
  obtain ⟨i, hu, hw, -, hall⟩ := h.eq_of_meet hγ h' (hsub x hx).1 (hsub x hx).2
    (h.eq_of_overlap hγ h' hpq hsub hτpq he (Ioo_subset_Icc_self hx)).symm
  exact ⟨i, hu, hw, hall⟩

end IsPassage

/-- The coordinates that make the strip `0 ≤ re ≤ 1`. -/
private def unitCoord (k : ℤ) (z : ℂ) : ℂ :=
  ⟨2 * z.re - k, z.im⟩

private theorem continuous_unitCoord (k : ℤ) : Continuous (unitCoord k) := by
  have : unitCoord k = fun z : ℂ => ((2 * z.re - k : ℝ) : ℂ) + (z.im : ℝ) * Complex.I :=
    funext fun z => Complex.ext (by simp [unitCoord]) (by simp [unitCoord])
  rw [this]
  fun_prop

private theorem unitCoord_injective (k : ℤ) : Injective (unitCoord k) := fun z z' h => by
  simp only [unitCoord, Complex.mk.injEq] at h
  exact Complex.ext (by linarith [h.1]) h.2

/-- **A passage across separates**: no passage has one end strictly below its ends and one strictly
above. -/
theorem IsPassage.not_separated (hγ : IsCrossingCircle (D := D) γ) {y z : ℝ}
    (hp : (y, z) ∈ F.crossingEnds γ k) (h' : F.IsPassage γ k u' w' c') {e e' : ℂ}
    (he : e = c' u' ∨ e = c' w') (he' : e' = c' u' ∨ e' = c' w')
    (hlo : e.re = k / 2 ∧ e.im < y ∨ e.re = (k + 1) / 2 ∧ e.im < z)
    (hhi : e'.re = k / 2 ∧ y < e'.im ∨ e'.re = (k + 1) / 2 ∧ z < e'.im) : False := by
  obtain ⟨u, w, c, h, hends⟩ := hp
  -- the arc from left to right
  obtain ⟨φ, hφc, hφ, hφi, hc0, hc1⟩ : ∃ φ : ℝ → ℝ, Continuous φ ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, φ t ∈ Ioo u w) ∧ Injective φ ∧
      c (φ 0) = ⟨k / 2, y⟩ ∧ c (φ 1) = ⟨(k + 1) / 2, z⟩ ∧
      MapsTo φ (Icc 0 1) (Icc u w) := by
    have := h.lt
    rcases hends with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · refine ⟨fun t => u + (w - u) * t, by fun_prop, fun t ht => ?_, fun s t e => ?_,
        by simpa using h0, by simpa using h1, fun t ht => ?_⟩
      · constructor <;> nlinarith [ht.1, ht.2]
      · exact mul_left_cancel₀ (sub_ne_zero.2 h.lt.ne') (add_left_cancel e)
      · constructor <;> nlinarith [ht.1, ht.2]
    · refine ⟨fun t => w - (w - u) * t, by fun_prop, fun t ht => ?_, fun s t e => ?_,
        by simpa using h1, by simpa using h0, fun t ht => ?_⟩
      · constructor <;> nlinarith [ht.1, ht.2]
      · exact mul_left_cancel₀ (sub_ne_zero.2 h.lt.ne') (sub_right_inj.1 e)
      · constructor <;> nlinarith [ht.1, ht.2]
  obtain ⟨hc1, hφI⟩ := hc1
  set a : ℝ → ℂ := fun t => unitCoord k (c (φ t))
  have hend : ∀ t ∈ Icc (0 : ℝ) 1, c (φ t) ∈ stripSides k → t = 0 ∨ t = 1 := fun t ht hs => by
    rcases ht.1.eq_or_lt with h0 | h0
    · exact .inl h0.symm
    · exact .inr (le_antisymm ht.2 (not_lt.1 fun h1 => h.notMem_sides (hφ t ⟨h0, h1⟩) hs))
  have hsides : ∀ t, t = 0 ∨ t = 1 → c (φ t) ∈ stripSides k := by
    rintro t (rfl | rfl)
    exacts [.inl (by rw [hc0]), .inr (by rw [hc1])]
  have ha : IsStripArc a := by
    refine ⟨(continuous_unitCoord k).comp_continuousOn (h.continuousOn.comp hφc.continuousOn hφI),
      ?_, by simp [a, unitCoord, hc0]; ring, by simp [a, unitCoord, hc1]; ring, fun t ht => ?_⟩
    · intro s hs t ht e
      have e' := unitCoord_injective k e
      by_cases hs' : c (φ s) ∈ stripSides k
      · rcases hend s hs hs' with rfl | rfl <;> rcases hend t ht (e' ▸ hs') with rfl | rfl <;>
          first
          | rfl
          | (exfalso; rw [hc0, hc1] at e'; simp only [Complex.mk.injEq] at e'; linarith [e'.1])
      · have hIoo : ∀ x ∈ Icc (0 : ℝ) 1, c (φ x) ∉ stripSides k → x ∈ Ioo (0 : ℝ) 1 :=
          fun x hx hx' => ⟨lt_of_le_of_ne hx.1 fun g => hx' (hsides x (.inl g.symm)),
            lt_of_le_of_ne hx.2 fun g => hx' (hsides x (.inr g))⟩
        obtain ⟨j, hj, -, hj', -⟩ := h.eq_of_meet hγ h (hφ s (hIoo s hs hs'))
          (hφ t (hIoo t ht (e' ▸ hs'))) e'
        exact hφi (by linarith)
    · obtain ⟨h1, h2⟩ := h.re_mem _ (hφ t ht)
      constructor <;> simp only [a, unitCoord] <;> linarith
  have hP : ∀ {p : ℂ}, p = c' u' ∨ p = c' w' →
      unitCoord k p ∈ (fun t => unitCoord k (c' t)) '' Icc u' w' := by
    rintro p (rfl | rfl)
    exacts [⟨u', left_mem_Icc.2 h'.lt.le, rfl⟩, ⟨w', right_mem_Icc.2 h'.lt.le, rfl⟩]
  obtain ⟨_, ⟨t, ht, rfl⟩, ⟨s, hs, hts⟩⟩ := ha.inter_nonempty
    (isCompact_Icc.image_of_continuousOn
      ((continuous_unitCoord k).comp_continuousOn h'.continuousOn))
    (isPreconnected_Icc.image _ ((continuous_unitCoord k).comp_continuousOn h'.continuousOn))
    (fun x hx => by
      obtain ⟨s, hs, rfl⟩ := hx
      rcases hs.1.eq_or_lt with rfl | hs1
      · rcases h'.left_mem with e | e <;>
          exact ⟨show 0 ≤ 2 * _ - _ by linarith, show 2 * _ - _ ≤ (1 : ℝ) by linarith⟩
      rcases hs.2.eq_or_lt with rfl | hs2
      · rcases h'.right_mem with e | e <;>
          exact ⟨show 0 ≤ 2 * _ - _ by linarith, show 2 * _ - _ ≤ (1 : ℝ) by linarith⟩
      obtain ⟨h1, h2⟩ := h'.re_mem s ⟨hs1, hs2⟩
      exact ⟨show 0 ≤ 2 * _ - _ by linarith, show 2 * _ - _ ≤ (1 : ℝ) by linarith⟩)
    (hP he) (hP he')
    (hlo.imp (fun g => ⟨by simp [unitCoord, g.1]; ring, by simp [a, unitCoord, hc0]; linarith [g.2]⟩)
      fun g => ⟨by simp [unitCoord, g.1]; ring, by simp [a, unitCoord, hc1]; linarith [g.2]⟩)
    (hhi.imp (fun g => ⟨by simp [unitCoord, g.1]; ring, by simp [a, unitCoord, hc0]; linarith [g.2]⟩)
      fun g => ⟨by simp [unitCoord, g.1]; ring, by simp [a, unitCoord, hc1]; linarith [g.2]⟩)
  have hts' : c' s = c (φ t) := unitCoord_injective k hts
  -- the ends of the passage are apart from those of the arc
  have hbad : ∀ p, p = e ∨ p = e' → p ≠ (⟨k / 2, y⟩ : ℂ) ∧ p ≠ ⟨(k + 1) / 2, z⟩ := by
    intro p hp
    constructor <;> intro g <;> subst g <;> rcases hp with rfl | rfl <;>
      first
      | (rcases hlo with ⟨g, g'⟩ | ⟨g, g'⟩ <;> simp at g g')
      | (rcases hhi with ⟨g, g'⟩ | ⟨g, g'⟩ <;> simp at g g')
  have hne : e ≠ e' := by
    rintro rfl
    rcases hlo with g | g <;> rcases hhi with g' | g' <;> linarith [g.1, g.2, g'.1, g'.2]
  have hends' : ∀ p, p = c' u' ∨ p = c' w' → p = e ∨ p = e' := by
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;>
      first | exact absurd rfl hne | exact fun p hp => hp | exact fun p hp => hp.symm
  by_cases hside : c' s ∈ stripSides k
  · have hse : c' s = c' u' ∨ c' s = c' w' := by
      rcases hs.1.eq_or_lt with h0 | h0
      · exact .inl (by rw [h0])
      · exact .inr (congrArg c' (le_antisymm hs.2
          (not_lt.1 fun h1 => h'.notMem_sides ⟨h0, h1⟩ hside)))
    rcases hend t ht (hts' ▸ hside) with rfl | rfl
    · exact (hbad _ (hends' _ hse)).1 (hts'.trans hc0)
    · exact (hbad _ (hends' _ hse)).2 (hts'.trans hc1)
  have hs' : s ∈ Ioo u' w' :=
    ⟨lt_of_le_of_ne hs.1 fun g => hside (g ▸ h'.left_mem),
      lt_of_le_of_ne hs.2 fun g => hside (g ▸ h'.right_mem)⟩
  have ht' : t ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne ht.1 fun g => hside (hts' ▸ hsides t (.inl g.symm)),
      lt_of_le_of_ne ht.2 fun g => hside (hts' ▸ hsides t (.inr g))⟩
  obtain ⟨j, hj, -, -, heq⟩ := h.eq_of_meet hγ h' (hφ t ht') hs' hts'.symm
  have e0 : c' u' = c u := by rw [hj]; exact heq u (left_mem_Icc.2 h.lt.le)
  rcases hends with ⟨g0, -⟩ | ⟨g0, -⟩ <;> rw [g0] at e0
  · exact (hbad _ (hends' _ (.inl rfl))).1 e0
  · exact (hbad _ (hends' _ (.inl rfl))).2 e0

/-- **Passages across a strip are disjoint chords.** -/
theorem isStripRel_crossingEnds [T2Space M] (hγ : IsCrossingCircle (D := D) γ)
    (hcross : ∀ t, (γ t : M) ∈ D' → ∃ d : OpenPartialHomeomorph L ℂ, γ t ∈ d.source ∧
      d (γ t) = 0 ∧ d '' (range γ ∩ d.source) = {z | z.im = 0} ∩ d.target ∧
      d '' ((Subtype.val ⁻¹' D') ∩ d.source) = {z | z.re = 0} ∩ d.target) :
    IsStripRel (F.crossingEnds γ k) := by
  refine ⟨fun p hp n => ?_, fun p hp q hq hlt => ?_, ?_, ?_⟩
  · obtain ⟨u, w, c, h, hends⟩ := hp
    refine ⟨u, w, _, h.add_height n, hends.imp ?_ ?_⟩ <;>
      exact fun g => ⟨by rw [g.1]; apply Complex.ext <;> simp,
        by rw [g.2]; apply Complex.ext <;> simp⟩
  · by_contra hgt
    obtain ⟨u, w, c, h, hends⟩ := hp
    refine IsPassage.not_separated hγ hq h (e := ⟨k / 2, p.1⟩) (e' := ⟨(k + 1) / 2, p.2⟩) ?_ ?_
      (.inl ⟨rfl, hlt⟩) (.inr ⟨rfl, not_le.1 hgt⟩)
    · rcases hends with g | g
      exacts [.inl g.1.symm, .inr g.2.symm]
    · rcases hends with g | g
      exacts [.inr g.2.symm, .inl g.1.symm]
  -- at a point of a side the passage is one
  all_goals
    rintro ⟨y, z⟩ ⟨u, w, c, h, hends⟩ ⟨y', z'⟩ ⟨u', w', c', h', hends'⟩ hgap heq
    simp only at hgap heq hends hends' ⊢
    subst heq
    obtain ⟨p, hp, ⟨τ, hτ, hcτ⟩, τ', hτ', hcτ'⟩ : ∃ p : ℂ, IsGap p.im ∧
        (∃ τ, (τ = u ∨ τ = w) ∧ c τ = p) ∧ ∃ τ', (τ' = u' ∨ τ' = w') ∧ c' τ' = p := by
      first
      | exact ⟨⟨k / 2, y⟩, hgap,
          hends.elim (fun g => ⟨u, .inl rfl, g.1⟩) (fun g => ⟨w, .inr rfl, g.2⟩),
          hends'.elim (fun g => ⟨u', .inl rfl, g.1⟩) (fun g => ⟨w', .inr rfl, g.2⟩)⟩
      | exact ⟨⟨(k + 1) / 2, z⟩, hgap,
          hends.elim (fun g => ⟨w, .inr rfl, g.2⟩) (fun g => ⟨u, .inl rfl, g.1⟩),
          hends'.elim (fun g => ⟨w', .inr rfl, g.2⟩) (fun g => ⟨u', .inl rfl, g.1⟩)⟩
    have hne : c τ ∉ spots := fun ⟨m, n, _, hn⟩ => by
      rw [hcτ] at hn
      simp [IsGap, hn] at hp
    obtain ⟨j, hu, hw, hall⟩ :=
      h.eq_of_shared_end hγ hcross h' hτ hτ' (hcτ'.trans hcτ.symm) hne
    have e0 : c' u' = c u := by rw [hu]; exact hall u (left_mem_Icc.2 h.lt.le)
    have e1 : c' w' = c w := by rw [hw]; exact hall w (right_mem_Icc.2 h.lt.le)
    rcases hends with ⟨g, g'⟩ | ⟨g, g'⟩ <;> rcases hends' with ⟨f, f'⟩ | ⟨f, f'⟩ <;>
      rw [g, f] at e0 <;> rw [g', f'] at e1 <;>
        simp [Complex.ext_iff] at e0 e1 <;> linarith

end LevelFrame

end Manifold3.SeifertIsotopy
