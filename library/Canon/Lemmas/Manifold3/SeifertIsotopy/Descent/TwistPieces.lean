/-
The values of the pieces under the twist.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.CutTurns

/-!
# The twisted values of pieces

Read from the gauges at the points of the dividing circle, the piece of winding zero is trivial,
every other piece of the part of multiplicity two is one letter of its factor.

## Main definitions

* `Manifold3.SeifertIsotopy.LevelFrame.IsPointGauge`: the gauge at the points of the sides.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.exists_pointGauge`
* `Manifold3.SeifertIsotopy.LevelFrame.IsCutPair.value_zero`
* `Manifold3.SeifertIsotopy.LevelFrame.IsCutPair.exists_qPiece`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

open Blowup

theorem edgePoint_floor (r : Bool) (hg hs ψ : ℝ) :
    (edgePoint r hg hs ψ).floor = ⌊ψ - 1 / 4⌋ :=
  rfl

theorem edgePoint_right (r : Bool) (hg hs ψ : ℝ) : (edgePoint r hg hs ψ).right = r :=
  rfl

namespace LevelFrame

variable {M : Type*} [TopologicalSpace M] [T2Space M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {H : Type*} [Group H] {Ψ : ∀ a b : L, Path a b → H}
  {Q R : Subgroup H} {T : TwistTable Q R} {γ : C(ℝ, L)} {k d : ℤ} {h₀ h₁ hs a t b : ℝ}

omit [T2Space M] in
/-- A passage of the part of a strip moved into that strip, as an arc. -/
theorem IsPassage.exists_arc_in [T2Space M] {j k' : ℤ} (hk : stripPart k' = stripPart j)
    {u w : ℝ} {c : ℝ → ℂ} (h : F.IsPassage γ k' u w c) :
    ∃ c' e, F.IsBandArc γ j u w c' e ∧ ∀ x, (c' x ∈ spots ↔ c x ∈ spots) := by
  obtain ⟨m, rfl⟩ := exists_eq_add_two_mul hk
  have h' := h.add_lattice (-m) 0
  rw [show j + 2 * m + 2 * -m = j by ring] at h'
  obtain ⟨e, he⟩ := h'.exists_bandArc
  refine ⟨_, e, he, fun x => ⟨?_, ?_⟩⟩ <;> rintro ⟨p, q, hp, hq⟩
  · refine ⟨p + 2 * m, q, ?_, by simpa using hq⟩
    simp at hp
    push_cast
    linarith
  · exact ⟨p - 2 * m, q, by simp [hp]; ring, by simpa using hq⟩

omit [T2Space M] in
/-- Where a crossing with the bottom circle has its two sides in one strip, they are at its two
edges. -/
theorem IsPassage.side_ne (hγ : IsCrossingCircle (D := D) γ) {u τ w : ℝ} {c c' : ℝ → ℂ}
    (h : F.IsPassage γ k u τ c) (h' : F.IsPassage γ k τ w c') (hs : c τ ∈ spots)
    (hs' : c' τ ∈ spots) : (c τ).re ≠ (c' τ).re := fun hre => by
  have hcl : latticeClass (c' τ) = latticeClass (c τ) := by
    obtain ⟨-, l, -, hl⟩ := id hs
    obtain ⟨-, l', -, hl'⟩ := id hs'
    exact latticeClass_eq_iff.2 ⟨0, l - l', Complex.ext (by simp [hre]) (by simp [hl, hl'])⟩
  have hl : Tendsto (fun x => F.torusPoint (γ x)) (𝓝[<] τ) (𝓝 (latticeClass (c τ))) :=
    F.tendsto_torusPoint_of_lift ((h.continuousOn τ (right_mem_Icc.2 h.lt.le)).tendsto.mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsLT h.lt))) (eventually_of_mem (Ioo_mem_nhdsLT h.lt)
        fun x hx => ⟨h.notMem_spots hx, h.lift x hx⟩)
  have hr : Tendsto (fun x => F.torusPoint (γ x)) (𝓝[>] τ) (𝓝 (latticeClass (c τ))) :=
    hcl ▸ F.tendsto_torusPoint_of_lift
      ((h'.continuousOn τ (left_mem_Icc.2 h'.lt.le)).tendsto.mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsGT h'.lt))) (eventually_of_mem (Ioo_mem_nhdsGT h'.lt)
        fun x hx => ⟨h'.notMem_spots hx, h'.lift x hx⟩)
  obtain ⟨-, -, -, -, ⟨-, -, g⟩ | ⟨-, -, g⟩⟩ :=
    hγ.exists_sides_cases F hs (h.mem_disc_of_spot (.inr rfl) hs)
  exacts [latticeClass_half_ne _ (tendsto_nhds_unique g hl),
    latticeClass_half_ne _ (tendsto_nhds_unique g hr)]

omit [T2Space M] in
/-- The ends of an arc at a crossing seen from its two sides are at one place of the slit. -/
theorem IsBandArc.fract_eq {u w u' w' τ τ' : ℝ} {c c' : ℝ → ℂ} {e e' : ℝ → ℝ × ℝ}
    (h : F.IsBandArc γ k u w c e) (h' : F.IsBandArc γ k u' w' c' e') (hτ : τ ∈ Icc u w)
    (hτ' : τ' ∈ Icc u' w') (hs : c τ ∈ spots) (hs' : c' τ' ∈ spots) (hγ : γ τ = γ τ') :
    Int.fract (e τ).2 = Int.fract (e' τ').2 := by
  refine eq_of_bandMap_eq (F := F) (j := k) (j' := k) (m := 0) (by ring) ?_ ?_ (by
    rw [h.lift_band τ hτ, h'.lift_band τ' hτ', hγ])
  · rw [show e τ = ((c τ).re, (e τ).2) from Prod.ext (h.fst_eq τ hτ) rfl,
      ← collapse_mem_spots_iff, h.collapse_eq τ hτ]
    exact hs
  · rw [show e' τ' = ((c' τ').re, (e' τ').2) from Prod.ext (h'.fst_eq τ' hτ') rfl,
      ← collapse_mem_spots_iff, h'.collapse_eq τ' hτ']
    exact hs'

omit [T2Space M] in
/-- The end of an arc at a spot as a point of an edge. -/
theorem IsBandArc.exists_slitPoint (htri : ∀ x, (γ x : M) ∈ D → (γ x : M) ∉ D') {u w τ : ℝ}
    {c : ℝ → ℂ} {e : ℝ → ℝ × ℝ} (h : F.IsBandArc γ k u w c e) (hτ : τ = u ∨ τ = w)
    (hs : c τ ∈ spots) {r : Bool} (hr : (c τ).re = edgeX k r) (hg hv : ℝ) :
    ∃ n : ℤ, c τ = ⟨edgeX k r, n⟩ ∧ Int.fract (e τ).2 ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧
      ⌊(e τ).2 - 1 / 4⌋ = n ∧ (e τ).2 - n = Int.fract (e τ).2 ∧
      edgePoint r hg hv (e τ).2 = ⟨r, true, n, decide (hv < Int.fract (e τ).2)⟩ := by
  have hτI : τ ∈ Icc u w := by
    rcases hτ with rfl | rfl
    exacts [left_mem_Icc.2 h.lt.le, right_mem_Icc.2 h.lt.le]
  have hsub := h.sub_mem hτI hs (htri τ (h.toIsPassage.mem_disc_of_spot hτ hs))
  obtain ⟨-, n, -, hn⟩ := id hs
  rw [hn] at hsub
  have hf : (e τ).2 - n = Int.fract (e τ).2 := by
    rw [Int.fract, Int.floor_eq_iff.2 (⟨by linarith [hsub.1], by linarith [hsub.2]⟩ :
      (n : ℝ) ≤ (e τ).2 ∧ (e τ).2 < n + 1)]
  refine ⟨n, Complex.ext hr hn, hf ▸ Ioo_subset_Icc_self hsub, Int.floor_eq_iff.2
    ⟨by linarith [hsub.1], by linarith [hsub.2]⟩, hf, ?_⟩
  exact edgePoint_of_slit (Ioo_subset_Icc_self hsub) (by rw [← hf]; simp)

omit [T2Space M] in
/-- The end of an arc in a gap as a point of an edge. -/
theorem IsBandArc.exists_gapPoint {u w τ : ℝ} {c : ℝ → ℂ} {e : ℝ → ℝ × ℝ}
    (h : F.IsBandArc γ k u w c e) (hτ : τ ∈ Icc u w) (hs : c τ ∉ spots) {r : Bool}
    (hr : (c τ).re = edgeX k r) (hg hv : ℝ) :
    IsGap (c τ).im ∧ c τ = ⟨edgeX k r, (c τ).im⟩ ∧ ⌊(e τ).2 - 1 / 4⌋ = ⌊(c τ).im⌋ ∧
      (e τ).2 - ⌊(c τ).im⌋ = gapPlace (c τ).im ∧
      edgePoint r hg hv (e τ).2 =
        ⟨r, false, ⌊(c τ).im⌋, decide (hg < gapPlace (c τ).im)⟩ := by
  have hgap : IsGap (c τ).im := isGap_of_notMem_spots (hr.trans (edgeX_eq k r)) hs
  have hv' : (e τ).2 - ⌊(c τ).im⌋ = gapPlace (c τ).im := by
    rw [h.eq_liftPoint hτ hs, gapPlace_eq (hr.trans (edgeX_eq k r)) hgap]
  have hmem := gapPlace_mem hgap
  rw [← hv'] at hmem
  refine ⟨hgap, Complex.ext hr rfl, Int.floor_eq_iff.2 ⟨by linarith [hmem.1],
    by linarith [hmem.2]⟩, hv', ?_⟩
  exact edgePoint_of_gap hmem (by rw [hv']; simp)

omit [T2Space M] in
variable (F) in
/-- Points of the two edges with one image are on one edge, a period apart. -/
theorem eq_of_chart_edge {r r' : Bool} {y y' : ℝ} (hy : IsGap y) (hy' : IsGap y')
    (h : F.chart ⟨edgeX k r, y⟩ = F.chart ⟨edgeX k r', y'⟩) : r = r' ∧ ∃ n : ℤ, y' = y + n := by
  obtain ⟨m, n, hmn⟩ := (F.chart_eq_iff _ (notMem_spots_of_isGap hy) _
    (notMem_spots_of_isGap hy')).1 h
  have hre : edgeX k r' = edgeX k r + m := by simpa using congrArg Complex.re hmn
  refine ⟨?_, n, by simpa using congrArg Complex.im hmn⟩
  rw [edgeX_eq, edgeX_eq] at hre
  have key : k + (if r' then 1 else 0 : ℤ) = k + (if r then 1 else 0 : ℤ) + 2 * m := by
    exact_mod_cast (show ((k + (if r' then 1 else 0 : ℤ) : ℤ) : ℝ) =
      ((k + (if r then 1 else 0 : ℤ) + 2 * m : ℤ) : ℝ) by push_cast at hre ⊢; linarith)
  cases r <;> cases r' <;> simp at key ⊢ <;> omega

variable (F) in
/-- The gauge at a place of a gap on an edge of the strip `k`. -/
def gapGauge (Ψ : ∀ a b : L, Path a b → H) (T : TwistTable Q R) (k : ℤ) (h₀ h₁ : ℝ) (r : Bool)
    (φ : ℝ) : H :=
  ((if r then T.e⁻¹ else 1) * if (if r then h₁ else h₀) < φ then T.w else 1)⁻¹ *
    F.edgeValue Ψ k r φ

/-- A function on the level with the gauges at the points of the sides. -/
def IsPointGauge (F : LevelFrame L A A' D D' α β) (Ψ : ∀ a b : L, Path a b → H)
    (T : TwistTable Q R) (k : ℤ) (h₀ h₁ : ℝ) (Γ : L → H) : Prop :=
  ∀ (x : L) (r : Bool) (y : ℝ), IsGap y → F.chart ⟨edgeX k r, y⟩ = x →
    Γ x = F.gapGauge Ψ T k h₀ h₁ r (gapPlace y)

/-- **The gauge exists.** -/
theorem exists_pointGauge (Ψ : ∀ a b : L, Path a b → H) (T : TwistTable Q R) (k : ℤ)
    (h₀ h₁ : ℝ) : ∃ Γ, F.IsPointGauge Ψ T k h₀ h₁ Γ := by
  classical
  let P : L → Bool × ℝ → Prop := fun x p => IsGap p.2 ∧ F.chart ⟨edgeX k p.1, p.2⟩ = x
  refine ⟨fun x => if h : ∃ p, P x p then
    F.gapGauge Ψ T k h₀ h₁ h.choose.1 (gapPlace h.choose.2) else 1, fun x r y hy hx => ?_⟩
  have h : ∃ p, P x p := ⟨(r, y), hy, hx⟩
  simp only [dif_pos h]
  obtain ⟨hy', hx'⟩ : IsGap h.choose.2 ∧ F.chart ⟨edgeX k h.choose.1, h.choose.2⟩ = x :=
    h.choose_spec
  obtain ⟨hr, n, him⟩ := F.eq_of_chart_edge hy hy' (hx.trans hx'.symm)
  rw [← hr, him, gapPlace_add_intCast hy]

omit [T2Space M] in
/-- The values of segments of a circle add. -/
theorem cocycle_segment_mul (hΨ : VanKampen.IsCocycleOn univ Ψ) (x y z : ℝ) :
    Ψ _ _ ((Path.segment x y).map γ.continuous) * Ψ _ _ ((Path.segment y z).map γ.continuous) =
      Ψ _ _ ((Path.segment x z).map γ.continuous) :=
  (hΨ.map_trans γ (fun _ => mem_univ _) _ _).symm.trans
    (hΨ.map_eq γ (fun _ => mem_univ _) _ _)

/-- The gauge at an end of an arc of the strip `k`. -/
theorem IsPointGauge.qEnd {Γ : L → H} (hΓ : F.IsPointGauge Ψ T k h₀ h₁ Γ)
    (htri : ∀ x, (γ x : M) ∈ D → (γ x : M) ∉ D') {u w τ : ℝ} {c : ℝ → ℂ} {e : ℝ → ℝ × ℝ}
    (h : F.IsBandArc γ k u w c e) (hτ : τ = u ∨ τ = w) {r : Bool} (hr : (c τ).re = edgeX k r) :
    let p := edgePoint r (if r then h₁ else h₀) hs (e τ).2
    (c τ ∉ spots → (T.qGauge p)⁻¹ * F.edgeValue Ψ k r ((e τ).2 - p.floor) = Γ (γ τ)) ∧
      (c τ ∈ spots → (T.qGauge p)⁻¹ * F.edgeValue Ψ k r ((e τ).2 - p.floor) =
        (if hs < Int.fract (e τ).2 then 1 else T.K⁻¹ * T.w⁻¹)⁻¹ *
          F.edgeValue Ψ k false (Int.fract (e τ).2)) := by
  intro p
  have hτI : τ ∈ Icc u w := by
    rcases hτ with rfl | rfl
    exacts [left_mem_Icc.2 h.lt.le, right_mem_Icc.2 h.lt.le]
  refine ⟨fun hns => ?_, fun hsp => ?_⟩
  · obtain ⟨hg, hz, -, hv, hp⟩ := h.exists_gapPoint hτI hns hr (if r then h₁ else h₀) hs
    rw [hΓ (γ τ) r _ hg (by rw [← hz, h.toIsPassage.eq_chart_end hτ hns]),
      show p = _ from hp, hv, gapGauge]
    simp [TwistTable.qGauge]
  · obtain ⟨n, -, hfr, -, hv, hp⟩ :=
      h.exists_slitPoint htri hτ hsp hr (if r then h₁ else h₀) hs
    rw [show p = _ from hp, hv, edgeValue_slit (r' := false) hfr]
    simp [TwistTable.qGauge]

/-- The gauge at an end of an arc of the strip before `k`. -/
theorem IsPointGauge.rEnd {Γ : L → H} (hΓ : F.IsPointGauge Ψ T k h₀ h₁ Γ)
    (htri : ∀ x, (γ x : M) ∈ D → (γ x : M) ∉ D') {u w τ : ℝ} {c : ℝ → ℂ} {e : ℝ → ℝ × ℝ}
    (h : F.IsBandArc γ (k - 1) u w c e) (hτ : τ = u ∨ τ = w) {r : Bool}
    (hr : (c τ).re = edgeX (k - 1) r) :
    let p := edgePoint r (if r then h₀ else h₁) hs (e τ).2
    (c τ ∉ spots → (T.rGauge p)⁻¹ * F.edgeValue Ψ (k - 1) r ((e τ).2 - p.floor) = Γ (γ τ)) ∧
      (c τ ∈ spots → (T.rGauge p)⁻¹ * F.edgeValue Ψ (k - 1) r ((e τ).2 - p.floor) =
        F.edgeValue Ψ (k - 1) false (Int.fract (e τ).2)) := by
  intro p
  have hτI : τ ∈ Icc u w := by
    rcases hτ with rfl | rfl
    exacts [left_mem_Icc.2 h.lt.le, right_mem_Icc.2 h.lt.le]
  refine ⟨fun hns => ?_, fun hsp => ?_⟩
  · obtain ⟨hg, hz, -, hv, hp⟩ := h.exists_gapPoint hτI hns hr (if r then h₀ else h₁) hs
    rw [hΓ (γ τ) (!r) _ hg (by rw [← chart_before r hg, ← hz,
      h.toIsPassage.eq_chart_end hτ hns]), show p = _ from hp, hv, gapGauge,
      edgeValue_gap (j := k - 1) (j' := k) (r := r) (r' := !r) (if r then 0 else 1)
        (edgeX_before k r) (Ioo_subset_Ico_self (gapPlace_mem hg))]
    cases r <;> simp [TwistTable.rGauge]
  · obtain ⟨n, -, hfr, -, hv, hp⟩ :=
      h.exists_slitPoint htri hτ hsp hr (if r then h₀ else h₁) hs
    rw [show p = _ from hp, hv, edgeValue_slit (r' := false) hfr]
    simp [TwistTable.rGauge]

/-- The value of an arc of the strip of `q` from the gauges at its ends. -/
theorem IsTwistReading.value_qArc (hR : F.IsTwistReading T k d Ψ) {u w : ℝ} {c : ℝ → ℂ}
    {e : ℝ → ℝ × ℝ} (h : F.IsBandArc γ k u w c e) {r r' : Bool} (hr : (c u).re = edgeX k r)
    (hr' : (c w).re = edgeX k r') (p p' : EdgePoint) (hp : p.right = r) (hp' : p'.right = r') :
    Ψ _ _ ((Path.segment u w).map γ.continuous) =
      ((T.qGauge p)⁻¹ * F.edgeValue Ψ k r ((e u).2 - p.floor))⁻¹ * T.qStep d p p' *
        ((T.qGauge p')⁻¹ * F.edgeValue Ψ k r' ((e w).2 - p'.floor)) := by
  subst hp hp'
  rw [h.cocycle_segment hR.isCocycleOn, ← hR.value_q p p']
  rw [← h.fst_eq u (left_mem_Icc.2 h.lt.le)] at hr
  rw [← h.fst_eq w (right_mem_Icc.2 h.lt.le)] at hr'
  congr 2 <;> exact Prod.ext (by assumption) (by simp)

/-- The value of an arc of the other strip from the gauges at its ends. -/
theorem IsTwistReading.value_rArc (hR : F.IsTwistReading T k d Ψ) {u w : ℝ} {c : ℝ → ℂ}
    {e : ℝ → ℝ × ℝ} (h : F.IsBandArc γ (k - 1) u w c e) {r r' : Bool}
    (hr : (c u).re = edgeX (k - 1) r) (hr' : (c w).re = edgeX (k - 1) r') (p p' : EdgePoint)
    (hp : p.right = r) (hp' : p'.right = r') :
    Ψ _ _ ((Path.segment u w).map γ.continuous) =
      ((T.rGauge p)⁻¹ * F.edgeValue Ψ (k - 1) r ((e u).2 - p.floor))⁻¹ * T.rStep p p' *
        ((T.rGauge p')⁻¹ * F.edgeValue Ψ (k - 1) r' ((e w).2 - p'.floor)) := by
  subst hp hp'
  rw [h.cocycle_segment hR.isCocycleOn, ← hR.value_r p p']
  rw [← h.fst_eq u (left_mem_Icc.2 h.lt.le)] at hr
  rw [← h.fst_eq w (right_mem_Icc.2 h.lt.le)] at hr'
  congr 2 <;> exact Prod.ext (by assumption) (by simp)

namespace IsCutPair

variable (hP : F.IsCutPair γ k d h₀ h₁ hs a t b) {Γ : L → H}
  (hΓ : F.IsPointGauge Ψ T k h₀ h₁ Γ) (hR : F.IsTwistReading T k d Ψ)
include hP hΓ hR

/-- **The piece of winding zero is trivial.** -/
theorem value_zero :
    Ψ _ _ ((Path.segment a b).map γ.continuous) = (Γ (γ a))⁻¹ * Γ (γ b) := by
  have hD := hP.mem_disc
  -- the gap ends are away from the crossing
  have horient : ∀ {u w ψ : ℝ} {c : ℝ → ℂ} {e : ℝ → ℝ × ℝ} {r : Bool} {n : ℤ}, t ∈ Icc u w →
      (t = u ∨ t = w) → F.IsBandArc γ k u w c e → ψ - n ∈ Ioo (3 / 4 : ℝ) (5 / 4) →
      e t ≠ (edgeX k r, ψ) := fun {u w ψ c e r n} ht ht' he hψ g => by
    obtain ⟨hns, -⟩ := he.end_of_gap ht g hψ
    exact (F.chart_mem hns).2 (he.toIsPassage.eq_chart_end ht' hns ▸ hD)
  set pA : EdgePoint := ⟨false, false, 0, false⟩
  set pAs : EdgePoint := ⟨true, true, d, true⟩
  set pBs : EdgePoint := ⟨false, true, 0, true⟩
  set pB : EdgePoint := ⟨true, false, d - 1, false⟩
  have hgap : ∀ r : Bool, ∀ τ : ℝ, ∀ {u w : ℝ} {c : ℝ → ℂ} {e : ℝ → ℝ × ℝ},
      F.IsBandArc γ k u w c e → (τ = u ∨ τ = w) →
      e τ = (edgeX k r, (if r then h₁ else h₀) + ((if r then d - 1 else 0 : ℤ) : ℝ)) →
      Γ (γ τ) = (T.qGauge (if r then pB else pA))⁻¹ *
        F.edgeValue Ψ k r (if r then h₁ else h₀) := by
    intro r τ u w c e he hτ hval
    have hτI : τ ∈ Icc u w := by
      rcases hτ with rfl | rfl
      exacts [left_mem_Icc.2 he.lt.le, right_mem_Icc.2 he.lt.le]
    have hh : (if r then h₁ else h₀) ∈ Ioo (3 / 4 : ℝ) (5 / 4) := by
      cases r
      exacts [hP.left_mem, hP.right_mem]
    obtain ⟨hns, hre, hfl, hlift⟩ :=
      he.end_of_gap hτI hval (n := if r then d - 1 else 0) (by simpa using hh)
    have hg : IsGap (c τ).im := isGap_of_notMem_spots (hre.trans (edgeX_eq k r)) hns
    have hφ : gapPlace (c τ).im = if r then h₁ else h₀ := by
      rw [← gapPlace_eq (hre.trans (edgeX_eq k r)) hg, hlift, hfl]
      ring
    rw [hΓ (γ τ) r (c τ).im hg (by
      rw [show (⟨edgeX k r, (c τ).im⟩ : ℂ) = c τ from Complex.ext hre.symm rfl,
        he.toIsPassage.eq_chart_end hτ hns]), hφ, gapGauge]
    cases r <;> simp [TwistTable.qGauge, pA, pB]
  have hv : F.edgeValue Ψ k true hs = F.edgeValue Ψ k false hs :=
    edgeValue_slit (Ioo_subset_Icc_self hP.slit_mem)
  have hg0 : T.qGauge pAs = 1 ∧ T.qGauge pBs = 1 := by simp [TwistTable.qGauge, pAs, pBs]
  rw [← cocycle_segment_mul hR.isCocycleOn a t b]
  rcases hP.arcs with ⟨⟨cA, eA, hA, gA⟩, ⟨cB, eB, hB, gB⟩⟩ | ⟨⟨cA, eA, hA, gA⟩, ⟨cB, eB, hB, gB⟩⟩
  · rcases gA with ⟨a0, a1⟩ | ⟨-, a1⟩
    swap
    · exact absurd a1 (horient (right_mem_Icc.2 hA.lt.le) (.inr rfl) hA (n := 0)
        (by simpa using hP.left_mem))
    rcases gB with ⟨b0, b1⟩ | ⟨b0, -⟩
    swap
    · exact absurd b0 (horient (left_mem_Icc.2 hB.lt.le) (.inl rfl) hB (n := d - 1)
        (by simpa using hP.right_mem))
    rw [hgap false a hA (.inl rfl) (by simpa using a0),
      hgap true b hB (.inr rfl) (by simpa using b1),
      hR.value_qArc hA (r := false) (r' := true) (by rw [← hA.fst_eq a (left_mem_Icc.2 hA.lt.le), a0])
        (by rw [← hA.fst_eq t (right_mem_Icc.2 hA.lt.le), a1]) pA pAs rfl rfl,
      hR.value_qArc hB (r := false) (r' := true) (by rw [← hB.fst_eq t (left_mem_Icc.2 hB.lt.le), b0])
        (by rw [← hB.fst_eq b (right_mem_Icc.2 hB.lt.le), b1]) pBs pB rfl rfl, a0, a1, b0, b1]
    simp only [pA, pAs, pBs, pB, Int.cast_zero, sub_zero, Int.cast_sub, Int.cast_one,
      add_sub_cancel_right, if_true, Bool.false_eq_true, if_false] at hg0 ⊢
    rw [hg0.1, hg0.2, hv]
    have hpair := T.qStep_pair d
    rw [← eq_inv_iff_mul_eq_one] at hpair
    rw [hpair]
    group
  · rcases gA with ⟨a1, -⟩ | ⟨a1, a0⟩
    · exact absurd a1 (horient (left_mem_Icc.2 hA.lt.le) (.inl rfl) hA (n := 0)
        (by simpa using hP.left_mem))
    rcases gB with ⟨-, b1⟩ | ⟨b0, b1⟩
    · exact absurd b1 (horient (right_mem_Icc.2 hB.lt.le) (.inr rfl) hB (n := d - 1)
        (by simpa using hP.right_mem))
    rw [hgap true a hB (.inl rfl) (by simpa using b0),
      hgap false b hA (.inr rfl) (by simpa using a0),
      hR.value_qArc hB (r := true) (r' := false) (by rw [← hB.fst_eq a (left_mem_Icc.2 hB.lt.le), b0])
        (by rw [← hB.fst_eq t (right_mem_Icc.2 hB.lt.le), b1]) pB pBs rfl rfl,
      hR.value_qArc hA (r := true) (r' := false) (by rw [← hA.fst_eq t (left_mem_Icc.2 hA.lt.le), a1])
        (by rw [← hA.fst_eq b (right_mem_Icc.2 hA.lt.le), a0]) pAs pA rfl rfl, a0, a1, b0, b1]
    simp only [pA, pAs, pBs, pB, Int.cast_zero, sub_zero, Int.cast_sub, Int.cast_one,
      add_sub_cancel_right, if_true, Bool.false_eq_true, if_false] at hg0 ⊢
    rw [hg0.1, hg0.2, hv]
    have hpair := T.qStep_pair d
    rw [← eq_inv_iff_mul_eq_one] at hpair
    have hswap : ∀ e₁ e₂, T.qStep d e₁ e₂ = (T.qStep d e₂ e₁)⁻¹ := fun e₁ e₂ => by
      simp [TwistTable.qStep]
    rw [hswap ⟨true, false, d - 1, false⟩, hswap ⟨true, true, d, true⟩, hpair]
    group

variable (hT : F.IsTautCircle γ)
include hT

/-- **Another piece of the part is one letter.** -/
theorem exists_qPiece {i : Fin 3} (hi : stripPart k = i) {j : ℤ}
    (hj : HasLevel (F.crossingEnds γ k) j) (hj' : HasLevel (F.crossingEnds γ k) (j + 1))
    (hpair : F.IsPiece (fun x => (γ x : M)) i a b) {p q : ℝ}
    (hpiece : F.IsPiece (fun x => (γ x : M)) i p q) (hlen : q ≤ p + 1)
    (hne : ∀ l : ℤ, p ≠ a + l) :
    ∃ x ∈ Q, Ψ _ _ ((Path.segment p q).map γ.continuous) = (Γ (γ p))⁻¹ * x * Γ (γ q) := by
  have hi0 : i ≠ 0 := by rw [← hi]; unfold stripPart; split_ifs <;> decide
  have hγ := hT.isCrossingCircle
  have hcell : ∀ {u w : ℝ} {c : ℝ → ℂ} {e : ℝ → ℝ × ℝ}, F.IsBandArc γ k u w c e →
      (∀ l : ℤ, u ≠ a + l ∧ u ≠ t + l) → ∀ {r r' : Bool}, (c u).re = edgeX k r →
      (c w).re = edgeX k r' → T.qStep d (edgePoint r (if r then h₁ else h₀) hs (e u).2)
        (edgePoint r' (if r' then h₁ else h₀) hs (e w).2) ∈ Q := by
    intro u w c e h hn r r' hr hr'
    obtain ⟨⟨high, m, hc⟩, -⟩ := hP.exists_inCell hT h hn
    exact T.qStep_mem d (hc u (.inl rfl) r (by rw [h.fst_eq u (left_mem_Icc.2 h.lt.le), hr]))
      (hc w (.inr rfl) r' (by rw [h.fst_eq w (right_mem_Icc.2 h.lt.le), hr']))
  have hpD : (γ p : M) ∉ D := fun g => hT.triple p g hpiece.start_mem
  have hfirst : ∀ l : ℤ, p ≠ a + l ∧ p ≠ t + l := fun l =>
    ⟨hne l, fun g => hpD (by rw [g, hγ.apply_add_int]; exact hP.mem_disc)⟩
  rcases hT.exists_passages_of_levels hi0 hi hj hj' hpiece hlen with
    ⟨k', c, hc, hk', h0, h1⟩ | ⟨t', ht', k₁, c, k₂, c', hc, hc', hk₁, hk₂, h0, h1, h2, h3⟩
  · obtain ⟨c₁, e, he, hsp⟩ := hc.exists_arc_in (hk'.trans hi.symm)
    obtain ⟨r, hr⟩ := exists_edgeX_of_mem he.left_mem
    obtain ⟨r', hr'⟩ := exists_edgeX_of_mem he.right_mem
    refine ⟨_, hcell he hfirst hr hr', ?_⟩
    rw [hR.value_qArc he hr hr' _ _ (edgePoint_right ..) (edgePoint_right ..),
      (hΓ.qEnd (hs := hs) hT.triple he (.inl rfl) hr).1 (mt (hsp p).1 h0),
      (hΓ.qEnd (hs := hs) hT.triple he (.inr rfl) hr').1 (mt (hsp q).1 h1)]
  · obtain ⟨c₁, e, he, hsp⟩ := hc.exists_arc_in (hk₁.trans hi.symm)
    obtain ⟨c₂, e', he', hsp'⟩ := hc'.exists_arc_in (hk₂.trans hi.symm)
    obtain ⟨r, hr⟩ := exists_edgeX_of_mem he.left_mem
    obtain ⟨r₁, hr₁⟩ := exists_edgeX_of_mem he.right_mem
    obtain ⟨r₂, hr₂⟩ := exists_edgeX_of_mem he'.left_mem
    obtain ⟨r', hr'⟩ := exists_edgeX_of_mem he'.right_mem
    have ht'D := hc.mem_disc_of_spot (.inr rfl) h1
    have hsecond : ∀ l : ℤ, t' ≠ a + l ∧ t' ≠ t + l := fun l => by
      refine ⟨fun g => hT.triple t' ht'D (by rw [g, hγ.apply_add_int]; exact hpair.start_mem),
        fun g => ?_⟩
      -- the pieces would be one
      rcases lt_trichotomy p (a + l) with f | f | f
      · refine hpiece.notMem (a + l) ⟨f, by linarith [ht'.2, hP.lt_left]⟩ ?_
        rw [hγ.apply_add_int]
        exact hpair.start_mem
      · exact hne l f
      · refine hpair.notMem (p - l) ⟨by linarith, by linarith [ht'.1, hP.lt_right]⟩ ?_
        rw [← hγ.apply_add_int (p - l) l, sub_add_cancel]
        exact hpiece.start_mem
    refine ⟨_, mul_mem (hcell he hfirst hr hr₁) (hcell he' hsecond hr₂ hr'), ?_⟩
    rw [← cocycle_segment_mul hR.isCocycleOn p t' q,
      hR.value_qArc he hr hr₁ _ _ (edgePoint_right ..) (edgePoint_right ..),
      hR.value_qArc he' hr₂ hr' _ _ (edgePoint_right ..) (edgePoint_right ..),
      (hΓ.qEnd (hs := hs) hT.triple he (.inl rfl) hr).1 (mt (hsp p).1 h0),
      (hΓ.qEnd (hs := hs) hT.triple he (.inr rfl) hr₁).2 ((hsp t').2 h1),
      (hΓ.qEnd (hs := hs) hT.triple he' (.inl rfl) hr₂).2 ((hsp' t').2 h2),
      (hΓ.qEnd (hs := hs) hT.triple he' (.inr rfl) hr').1 (mt (hsp' q).1 h3),
      he.fract_eq he' (right_mem_Icc.2 he.lt.le) (left_mem_Icc.2 he'.lt.le) ((hsp t').2 h1)
        ((hsp' t').2 h2) rfl]
    group

end IsCutPair

end LevelFrame

end Manifold3.SeifertIsotopy

end
