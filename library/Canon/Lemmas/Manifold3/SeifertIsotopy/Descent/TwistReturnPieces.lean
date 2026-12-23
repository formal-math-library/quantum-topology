/-
The values of the pieces through the strip of a return under the twist.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.TwistPieces

/-!
# The twisted values of the pieces beside a return

On the side of a return every passage from a spot is a turn, so a piece through that strip meets
the bottom circle at most twice, each time next to one of its ends. Its value is a letter of its
factor between two from the other, each trivial unless the piece has a turn at that end. The piece
of winding zero goes on by no turn.

## Main definitions

* `Manifold3.SeifertIsotopy.LevelFrame.HasTurnAt`: a turn at a time of the circle.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsCutPair.not_hasTurnAt`
* `Manifold3.SeifertIsotopy.LevelFrame.IsCutPair.exists_rPiece`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelFrame

open Blowup

variable {M : Type*} [TopologicalSpace M] [T2Space M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {H : Type*} [Group H] {Ψ : ∀ a b : L, Path a b → H}
  {Q R : Subgroup H} {T : TwistTable Q R} {γ : C(ℝ, L)} {k d : ℤ} {σ : Bool}
  {h₀ h₁ hs a t b : ℝ}

/-- A turn on the side `σ` of the strip before `k` from the point of the circle at the time `τ`. -/
def HasTurnAt (F : LevelFrame L A A' D D' α β) (γ : C(ℝ, L)) (k : ℤ) (σ : Bool) (τ : ℝ) : Prop :=
  ∃ y N, F.IsTurn γ (k - 1) σ y N ∧ F.chart ⟨edgeX (k - 1) σ, y⟩ = γ τ

/-- The gauge at an end of an arc of the strip before `k` that is in a gap, or at a spot off the
side of a return. -/
def sideGauge (F : LevelFrame L A A' D D' α β) (Ψ : ∀ a b : L, Path a b → H) (T : TwistTable Q R)
    (γ : C(ℝ, L)) (k : ℤ) (σ : Bool) (Γ : L → H) (c : ℝ → ℂ) (e : ℝ → ℝ × ℝ) (τ : ℝ) : H :=
  open Classical in
  if c τ ∈ spots then (if σ then T.e else 1) * F.edgeValue Ψ (k - 1) false (Int.fract (e τ).2)
  else Γ (γ τ)

namespace IsCutPair

variable (hP : F.IsCutPair γ k d h₀ h₁ hs a t b) (hT : F.IsTautCircle γ) {n : ℕ} {ν : ℕ → ℝ}
  (hν : F.IsCutTimes γ n ν) (hret : F.HasSideReturn γ (k - 1) σ)
  (hfree : ∀ high : Bool, F.HasFreeLevel γ k σ (if high then d else d - 1))
include hP hT hν hret hfree

/-- **No turn at the ends of the piece of winding zero.** -/
theorem not_hasTurnAt {τ : ℝ} (hτ : τ = a ∨ τ = b) : ¬F.HasTurnAt γ k σ τ := by
  rintro ⟨y, N, ht, hy⟩
  rw [chart_before σ ht.1] at hy
  obtain ⟨τ₁, y₁, hτ₁, g₁, h₁', c₁⟩ := hP.exists_pairEnd (!σ)
  by_cases hsame : τ₁ = τ
  · obtain ⟨-, l, rfl⟩ := F.eq_of_chart_edge g₁ ht.1 (c₁.trans ((congrArg (fun x => (γ x : M))
      hsame).trans hy.symm))
    refine hP.not_isTurn hT hν hret hfree ?_ N ht
    rw [gapPlace_add_intCast g₁, h₁']
    cases σ <;> rfl
  · obtain ⟨τ₂, y₂, hτ₂, g₂, -, c₂⟩ := hP.exists_pairEnd σ
    obtain rfl | rfl : τ₂ = τ ∨ τ₂ = τ₁ := by
      rcases hτ with rfl | rfl <;> rcases hτ₁ with g | g <;> rcases hτ₂ with g' | g' <;>
        first | exact .inl g' | exact .inr (g'.trans g.symm) | exact absurd g hsame
    · exact Bool.not_ne_self σ (F.eq_of_chart_edge ht.1 g₂ (hy.trans c₂.symm)).1
    · exact Bool.not_ne_self σ (F.eq_of_chart_edge g₁ g₂ (c₁.trans c₂.symm)).1

variable {Γ : L → H} (hΓ : F.IsPointGauge Ψ T k h₀ h₁ Γ) (hR : F.IsTwistReading T k d Ψ)
include hΓ hR

omit hP hν hret hfree in
include hT in
/-- An arc with no end at a spot of the side of a return is a letter of `R`. -/
theorem exists_rArc {u w : ℝ} {c : ℝ → ℂ} {e : ℝ → ℝ × ℝ}
    (he : F.IsBandArc γ (k - 1) u w c e)
    (hoff : ∀ τ, τ = u ∨ τ = w → c τ ∈ spots → (c τ).re = edgeX (k - 1) (!σ)) :
    ∃ x ∈ R, Ψ _ _ ((Path.segment u w).map γ.continuous) =
      (F.sideGauge Ψ T γ k σ Γ c e u)⁻¹ * x * F.sideGauge Ψ T γ k σ Γ c e w := by
  have hend : ∀ τ, τ = u ∨ τ = w → ∀ r, (c τ).re = edgeX (k - 1) r →
      ∃ x ∈ R, T.rPot (edgePoint r (if r then h₀ else h₁) 0 (e τ).2) *
        ((T.rGauge (edgePoint r (if r then h₀ else h₁) 0 (e τ).2))⁻¹ *
          F.edgeValue Ψ (k - 1) r
            ((e τ).2 - (edgePoint r (if r then h₀ else h₁) 0 (e τ).2).floor)) =
        T.e⁻¹ * x * F.sideGauge Ψ T γ k σ Γ c e τ := by
    intro τ hτ r hr
    have hτI : τ ∈ Icc u w := by
      rcases hτ with rfl | rfl
      exacts [left_mem_Icc.2 he.lt.le, right_mem_Icc.2 he.lt.le]
    by_cases hsp : c τ ∈ spots
    · rw [(hΓ.rEnd (hs := (0 : ℝ)) hT.triple he hτ hr).2 hsp, sideGauge, if_pos hsp]
      obtain ⟨N, -, -, -, -, hp⟩ :=
        he.exists_slitPoint hT.triple hτ hsp hr (if r then h₀ else h₁) 0
      obtain rfl := edgeX_ne (k - 1) (hr.symm.trans (hoff τ hτ hsp))
      rw [hp]
      cases σ
      · obtain ⟨x, hx, hpot⟩ := T.exists_rPot
          (p := ⟨true, true, N, decide ((0 : ℝ) < Int.fract (e τ).2)⟩) (.inr rfl)
        exact ⟨x, hx, by simp [hpot, mul_assoc]⟩
      · refine ⟨T.w ^ N, zpow_mem T.w_mem N, ?_⟩
        simp [TwistTable.rPot, TwistTable.rGauge, mul_assoc]
    · rw [(hΓ.rEnd (hs := (0 : ℝ)) hT.triple he hτ hr).1 hsp, sideGauge, if_neg hsp]
      obtain ⟨x, hx, hpot⟩ := T.exists_rPot (p := edgePoint r (if r then h₀ else h₁) 0 (e τ).2)
        (.inl (by
          obtain ⟨-, -, -, -, hp⟩ := he.exists_gapPoint hτI hsp hr (if r then h₀ else h₁) 0
          rw [hp]))
      exact ⟨x, hx, by rw [hpot]⟩
  obtain ⟨r, hr⟩ := exists_edgeX_of_mem he.left_mem
  obtain ⟨r', hr'⟩ := exists_edgeX_of_mem he.right_mem
  obtain ⟨x, hx, ex⟩ := hend u (.inl rfl) r hr
  obtain ⟨x', hx', ex'⟩ := hend w (.inr rfl) r' hr'
  refine ⟨x⁻¹ * x', mul_mem (inv_mem hx) hx', ?_⟩
  rw [hR.value_rArc he hr hr' _ _ (edgePoint_right r (if r then h₀ else h₁) 0 (e u).2)
    (edgePoint_right r' (if r' then h₀ else h₁) 0 (e w).2), TwistTable.rStep,
    show ∀ A B P P' : H, A⁻¹ * (P⁻¹ * P') * B = (P * A)⁻¹ * (P' * B) from fun A B P P' => by group,
    ex, ex']
  group

/-- **An arc from a spot of the side of a return** is a turn, and goes to its spot without
passing a threshold. -/
theorem exists_turnArc {u w τ τ' : ℝ} {c : ℝ → ℂ} {e : ℝ → ℝ × ℝ}
    (he : F.IsBandArc γ (k - 1) u w c e) (hττ' : τ = w ∧ τ' = u ∨ τ = u ∧ τ' = w)
    (hsp : c τ ∈ spots) (hre : (c τ).re = edgeX (k - 1) σ) :
    c τ' ∉ spots ∧ F.HasTurnAt γ k σ τ' ∧
      Ψ _ _ ((Path.segment u w).map γ.continuous) =
        if τ = w then (Γ (γ u))⁻¹ * (if σ then 1 else T.e) *
          F.edgeValue Ψ (k - 1) false (Int.fract (e w).2)
        else (F.edgeValue Ψ (k - 1) false (Int.fract (e u).2))⁻¹ * (if σ then 1 else T.e⁻¹) *
          Γ (γ w) := by
  obtain ⟨u₀, w₀, c₀, p, q, hc₀, hp, hq, hpq, hends⟩ := id hret
  have hτ : τ = u ∨ τ = w := hττ'.symm.imp (·.1) (·.1)
  have hτ' : τ' = u ∨ τ' = w := hττ'.imp (·.2) (·.2)
  obtain ⟨N, hcN, -, -, -, hpN⟩ :=
    he.exists_slitPoint hT.triple hτ hsp hre (if σ then h₀ else h₁) hs
  obtain ⟨hre', hturn, -⟩ := hT.exists_turn_of_spot hc₀ hends hp hq hpq he.toIsPassage (N := N)
    (z := c τ') (by
      rcases hττ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inr ⟨rfl, hcN⟩, .inl ⟨hcN, rfl⟩])
  have hns' : c τ' ∉ spots := notMem_spots_of_isGap hturn.1
  have hτI : τ' ∈ Icc u w := by
    rcases hτ' with rfl | rfl
    exacts [left_mem_Icc.2 he.lt.le, right_mem_Icc.2 he.lt.le]
  obtain ⟨-, hz, -, -, hpg⟩ :=
    he.exists_gapPoint hτI hns' hre' (if σ then h₀ else h₁) hs
  refine ⟨hns', ⟨_, N, hturn, by
    rw [show (⟨edgeX (k - 1) σ, (c τ').im⟩ : ℂ) = c τ' from hz.symm,
      he.toIsPassage.eq_chart_end hτ' hns']⟩, ?_⟩
  have hrule := hP.turn_rule hT hν hret hfree hturn
  have hstep : T.rStep (edgePoint σ (if σ then h₀ else h₁) hs (e τ).2)
      (edgePoint σ (if σ then h₀ else h₁) hs (e τ').2) = if σ then 1 else T.e⁻¹ := by
    rw [hpN, hpg]
    refine T.rStep_turn ?_
    simpa using hrule
  have hval := hΓ.rEnd (hs := hs) hT.triple he hτ hre
  have hval' := hΓ.rEnd (hs := hs) hT.triple he hτ' hre'
  rcases hττ' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [if_pos rfl, hR.value_rArc he hre' hre _ _
      (edgePoint_right σ (if σ then h₀ else h₁) hs (e τ').2)
      (edgePoint_right σ (if σ then h₀ else h₁) hs (e τ).2), hval'.1 hns', hval.2 hsp]
    have : T.rStep (edgePoint σ (if σ then h₀ else h₁) hs (e τ').2)
        (edgePoint σ (if σ then h₀ else h₁) hs (e τ).2) = if σ then 1 else T.e := by
      rw [show ∀ p p' : EdgePoint, T.rStep p p' = (T.rStep p' p)⁻¹ from fun p p' => by
        simp [TwistTable.rStep], hstep]
      cases σ <;> simp
    rw [this]
  · rw [if_neg he.lt.ne, hR.value_rArc he hre hre' _ _
      (edgePoint_right σ (if σ then h₀ else h₁) hs (e τ).2)
      (edgePoint_right σ (if σ then h₀ else h₁) hs (e τ').2), hval'.1 hns', hval.2 hsp, hstep]

/-- **A piece through the strip of a return** is a letter of `R` between two of `Q`, trivial at an
end with no turn. -/
theorem exists_rPiece {i : Fin 3} (hi : stripPart (k - 1) = i) {p q : ℝ}
    (hpiece : F.IsPiece (fun x => (γ x : M)) i p q) (hlen : q ≤ p + 1) :
    ∃ al ∈ Q, ∃ x ∈ R, ∃ bl ∈ Q,
      Ψ _ _ ((Path.segment p q).map γ.continuous) = (Γ (γ p))⁻¹ * (al * x * bl) * Γ (γ q) ∧
        (al = 1 ∨ F.HasTurnAt γ k σ p) ∧ (bl = 1 ∨ F.HasTurnAt γ k σ q) := by
  have hγ := hT.isCrossingCircle
  obtain ⟨z, hz⟩ := hT.meets
  have hi0 : i ≠ 0 := by rw [← hi]; unfold stripPart; split_ifs <;> decide
  have hpD : (γ p : M) ∉ D := fun g => hT.triple p g hpiece.start_mem
  have hqD : (γ q : M) ∉ D := fun g => hT.triple q g hpiece.end_mem
  have hfin : {x | x ∈ Ioo p q ∧ (γ x : M) ∈ D}.Finite := hγ.finite_times hlen
  -- the arcs between crossings
  have harc : ∀ u w, p ≤ u → u < w → w ≤ q → (∀ x ∈ Ioo u w, (γ x : M) ∉ D) →
      (u = p ∨ (γ u : M) ∈ D) → (w = q ∨ (γ w : M) ∈ D) → ∃ c e,
        F.IsBandArc γ (k - 1) u w c e ∧ (c u ∈ spots ↔ (γ u : M) ∈ D) ∧
          (c w ∈ spots ↔ (γ w : M) ∈ D) := by
    intro u w hu huw hw hoff hue hwe
    obtain ⟨k', c, hc, hk', hcu, hcw⟩ :=
      hpiece.exists_passage_between hγ hz hi0 hu huw hw hoff hue hwe
    obtain ⟨c', e, he, hsp⟩ := hc.exists_arc_in (hk'.trans hi.symm)
    exact ⟨c', e, he, (hsp u).trans hcu, (hsp w).trans hcw⟩
  -- at a crossing one of the two arcs is a turn
  have hsides : ∀ {u s w : ℝ} {c c' : ℝ → ℂ} {e e' : ℝ → ℝ × ℝ},
      F.IsBandArc γ (k - 1) u s c e → F.IsBandArc γ (k - 1) s w c' e' → c s ∈ spots →
        c' s ∈ spots → (c s).re = edgeX (k - 1) σ ∧ (c' s).re = edgeX (k - 1) (!σ) ∨
          (c s).re = edgeX (k - 1) (!σ) ∧ (c' s).re = edgeX (k - 1) σ := by
    intro u s w c c' e e' he he' g g'
    obtain ⟨r, hr⟩ := exists_edgeX_of_mem he.right_mem
    obtain ⟨r', hr'⟩ := exists_edgeX_of_mem he'.left_mem
    have hne : r ≠ r' := fun g₀ => he.toIsPassage.side_ne hγ he'.toIsPassage g g'
      (hr.trans (g₀ ▸ hr'.symm))
    cases σ <;> cases r <;> cases r' <;> simp_all
  -- the turn at a crossing leaves nothing between it and one end
  have hends : ∀ s ∈ Ioo p q, (γ s : M) ∈ D →
      (∀ x ∈ Ioo p s, (γ x : M) ∉ D) ∨ ∀ x ∈ Ioo s q, (γ x : M) ∉ D := by
    intro s hs hsD
    by_contra hboth
    push Not at hboth
    obtain ⟨⟨x, hx, hxD⟩, ⟨x', hx', hx'D⟩⟩ := hboth
    obtain ⟨u, ⟨hu, huD⟩, humax⟩ := exists_max_image {x | x ∈ Ioo p s ∧ (γ x : M) ∈ D} id
      (hfin.subset fun y hy => ⟨⟨hy.1.1, hy.1.2.trans hs.2⟩, hy.2⟩) ⟨x, hx, hxD⟩
    obtain ⟨w, ⟨hw, hwD⟩, hwmin⟩ := exists_min_image {x | x ∈ Ioo s q ∧ (γ x : M) ∈ D} id
      (hfin.subset fun y hy => ⟨⟨hs.1.trans hy.1.1, hy.1.2⟩, hy.2⟩) ⟨x', hx', hx'D⟩
    obtain ⟨c, e, he, hcu, hcs⟩ := harc u s hu.1.le hu.2 hs.2.le
      (fun y hy hyD => (humax y ⟨⟨hu.1.trans hy.1, hy.2⟩, hyD⟩).not_gt hy.1) (.inr huD) (.inr hsD)
    obtain ⟨c', e', he', hcs', hcw⟩ := harc s w hs.1.le hw.1 hw.2.le
      (fun y hy hyD => (hwmin y ⟨⟨hy.1, hy.2.trans hw.2⟩, hyD⟩).not_gt hy.2) (.inr hsD) (.inr hwD)
    rcases hsides he he' (hcs.2 hsD) (hcs'.2 hsD) with ⟨g, -⟩ | ⟨-, g⟩
    · exact (hP.exists_turnArc hT hν hret hfree hΓ hR he (.inl ⟨rfl, rfl⟩) (hcs.2 hsD) g).1
        (hcu.2 huD)
    · exact (hP.exists_turnArc hT hν hret hfree hΓ hR he' (.inr ⟨rfl, rfl⟩) (hcs'.2 hsD) g).1
        (hcw.2 hwD)
  have hQ : (if σ then 1 else T.e) ∈ Q ∧ (if σ then T.e⁻¹ else 1) ∈ Q ∧
      (if σ then T.e else 1) ∈ Q ∧ (if σ then 1 else T.e⁻¹) ∈ Q := by
    cases σ <;> simp [T.e_mem, one_mem]
  rcases eq_empty_or_nonempty {x | x ∈ Ioo p q ∧ (γ x : M) ∈ D} with he0 | hne
  · obtain ⟨c, e, he, hcp, hcq⟩ := harc p q le_rfl hpiece.lt le_rfl
      (fun x hx hxD => eq_empty_iff_forall_notMem.1 he0 x ⟨hx, hxD⟩) (.inl rfl) (.inl rfl)
    obtain ⟨x, hx, hv⟩ := exists_rArc (σ := σ) hT hΓ hR he (by
      rintro τ (rfl | rfl) g
      exacts [absurd (hcp.1 g) hpD, absurd (hcq.1 g) hqD])
    refine ⟨1, one_mem _, x, hx, 1, one_mem _, ?_, .inl rfl, .inl rfl⟩
    simpa [sideGauge, hcp, hcq, hpD, hqD] using hv
  obtain ⟨t₁, ⟨ht₁, ht₁D⟩, hmin⟩ := exists_min_image _ id hfin hne
  obtain ⟨t₂, ⟨ht₂, ht₂D⟩, hmax⟩ := exists_max_image _ id hfin hne
  have hleft : ∀ x ∈ Ioo p t₁, (γ x : M) ∉ D := fun x hx hxD =>
    (hmin x ⟨⟨hx.1, hx.2.trans ht₁.2⟩, hxD⟩).not_gt hx.2
  have hright : ∀ x ∈ Ioo t₂ q, (γ x : M) ∉ D := fun x hx hxD =>
    (hmax x ⟨⟨ht₂.1.trans hx.1, hx.2⟩, hxD⟩).not_gt hx.1
  obtain ⟨c, e, he, hcp, hct⟩ :=
    harc p t₁ le_rfl ht₁.1 ht₁.2.le hleft (.inl rfl) (.inr ht₁D)
  obtain ⟨c', e', he', hct', hcq⟩ :=
    harc t₂ q ht₂.1.le ht₂.2 le_rfl hright (.inr ht₂D) (.inl rfl)
  rcases (show t₁ ≤ t₂ from hmin t₂ ⟨ht₂, ht₂D⟩).eq_or_lt with rfl | hlt
  · have hfr := he.fract_eq he' (right_mem_Icc.2 he.lt.le) (left_mem_Icc.2 he'.lt.le)
      (hct.2 ht₁D) (hct'.2 ht₁D) rfl
    rw [← cocycle_segment_mul hR.isCocycleOn p t₁ q]
    rcases hsides he he' (hct.2 ht₁D) (hct'.2 ht₁D) with ⟨g, g'⟩ | ⟨g, g'⟩
    · obtain ⟨-, hturn, hv⟩ :=
        hP.exists_turnArc hT hν hret hfree hΓ hR he (.inl ⟨rfl, rfl⟩) (hct.2 ht₁D) g
      obtain ⟨x, hx, hv'⟩ := exists_rArc (σ := σ) hT hΓ hR he' (by
        rintro τ (rfl | rfl) h
        exacts [g', absurd (hcq.1 h) hqD])
      refine ⟨(if σ then 1 else T.e) * (if σ then T.e⁻¹ else 1), mul_mem hQ.1 hQ.2.1, x, hx, 1,
        one_mem _, ?_, .inr hturn, .inl rfl⟩
      rw [hv, if_pos rfl, hv', sideGauge, sideGauge, if_pos (hct'.2 ht₁D),
        if_neg (mt hcq.1 hqD), hfr]
      cases σ <;> simp <;> group
    · obtain ⟨x, hx, hv⟩ := exists_rArc (σ := σ) hT hΓ hR he (by
        rintro τ (rfl | rfl) h
        exacts [absurd (hcp.1 h) hpD, g])
      obtain ⟨-, hturn, hv'⟩ :=
        hP.exists_turnArc hT hν hret hfree hΓ hR he' (.inr ⟨rfl, rfl⟩) (hct'.2 ht₁D) g'
      refine ⟨1, one_mem _, x, hx, (if σ then T.e else 1) * (if σ then 1 else T.e⁻¹),
        mul_mem hQ.2.2.1 hQ.2.2.2, ?_, .inl rfl, .inr hturn⟩
      rw [hv, hv', if_neg he'.lt.ne, sideGauge, sideGauge, if_pos (hct.2 ht₁D),
        if_neg (mt hcp.1 hpD), hfr]
      cases σ <;> simp <;> group
  · have hmid : ∀ x ∈ Ioo t₁ t₂, (γ x : M) ∉ D := fun x hx hxD => by
      rcases hends x ⟨ht₁.1.trans hx.1, hx.2.trans ht₂.2⟩ hxD with h | h
      exacts [h t₁ ⟨ht₁.1, hx.1⟩ ht₁D, h t₂ ⟨hx.2, ht₂.2⟩ ht₂D]
    obtain ⟨c₀, e₀, he₀, h01, h02⟩ :=
      harc t₁ t₂ ht₁.1.le hlt ht₂.2.le hmid (.inr ht₁D) (.inr ht₂D)
    have g₁ : (c t₁).re = edgeX (k - 1) σ ∧ (c₀ t₁).re = edgeX (k - 1) (!σ) := by
      rcases hsides he he₀ (hct.2 ht₁D) (h01.2 ht₁D) with g | ⟨-, g⟩
      · exact g
      · exact absurd (h02.2 ht₂D)
          (hP.exists_turnArc hT hν hret hfree hΓ hR he₀ (.inr ⟨rfl, rfl⟩) (h01.2 ht₁D) g).1
    have g₂ : (c₀ t₂).re = edgeX (k - 1) (!σ) ∧ (c' t₂).re = edgeX (k - 1) σ := by
      rcases hsides he₀ he' (h02.2 ht₂D) (hct'.2 ht₂D) with ⟨g, -⟩ | g
      · exact absurd (h01.2 ht₁D)
          (hP.exists_turnArc hT hν hret hfree hΓ hR he₀ (.inl ⟨rfl, rfl⟩) (h02.2 ht₂D) g).1
      · exact g
    obtain ⟨x, hx, hv₀⟩ := exists_rArc (σ := σ) hT hΓ hR he₀ (by
      rintro τ (rfl | rfl) -
      exacts [g₁.2, g₂.1])
    obtain ⟨-, hturn, hv⟩ :=
      hP.exists_turnArc hT hν hret hfree hΓ hR he (.inl ⟨rfl, rfl⟩) (hct.2 ht₁D) g₁.1
    obtain ⟨-, hturn', hv'⟩ :=
      hP.exists_turnArc hT hν hret hfree hΓ hR he' (.inr ⟨rfl, rfl⟩) (hct'.2 ht₂D) g₂.2
    refine ⟨(if σ then 1 else T.e) * (if σ then T.e⁻¹ else 1), mul_mem hQ.1 hQ.2.1, x, hx,
      (if σ then T.e else 1) * (if σ then 1 else T.e⁻¹), mul_mem hQ.2.2.1 hQ.2.2.2, ?_,
      .inr hturn, .inr hturn'⟩
    rw [← cocycle_segment_mul hR.isCocycleOn p t₁ q, ← cocycle_segment_mul hR.isCocycleOn t₁ t₂ q,
      hv, hv₀, hv', if_pos rfl, if_neg he'.lt.ne, sideGauge, sideGauge, if_pos (h01.2 ht₁D),
      if_pos (h02.2 ht₂D),
      he.fract_eq he₀ (right_mem_Icc.2 he.lt.le) (left_mem_Icc.2 he₀.lt.le) (hct.2 ht₁D)
        (h01.2 ht₁D) rfl,
      ← he₀.fract_eq he' (right_mem_Icc.2 he₀.lt.le) (left_mem_Icc.2 he'.lt.le) (h02.2 ht₂D)
        (hct'.2 ht₂D) rfl]
    cases σ <;> simp <;> group

end IsCutPair

end Manifold3.SeifertIsotopy.LevelFrame

end
