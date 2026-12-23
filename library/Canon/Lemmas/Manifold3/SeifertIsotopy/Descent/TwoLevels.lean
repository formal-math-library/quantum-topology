/-
The pieces in a part where a circle has two levels.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.PieceWinding
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Pieces

/-!
# Pieces beside two levels

Where passages across the strips of a part have two levels none joins two spots, so a piece of
the part is one passage or two that meet at the bottom circle. It then crosses two strips at
most: in a part of multiplicity three or more its winding is not zero, and in one of
multiplicity two a piece of winding zero crosses twice in one direction, at the bottom circle
between. Beside one level that does not turn once no piece has winding zero.

## Main definitions

* `Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle`: the standing hypotheses on the circle.
* `Manifold3.SeifertIsotopy.LevelFrame.IsPartMap`: the coordinates of a part and its winding.

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle.winding_ne_zero`
* `Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle.exists_crossings_of_winding_zero`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelFrame

variable {M : Type*} [TopologicalSpace M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}

/-- A circle of the level in general position whose passages and pieces are essential. -/
structure IsTautCircle (F : LevelFrame L A A' D D' α β) (γ : C(ℝ, L)) : Prop where
  /-- It is a circle that crosses the bottom circle. -/
  isCrossingCircle : IsCrossingCircle (D := D) γ
  /-- It crosses the dividing circle. -/
  cross_dividing : ∀ t, (γ t : M) ∈ D' → ∃ d : OpenPartialHomeomorph L ℂ, γ t ∈ d.source ∧
    d (γ t) = 0 ∧ d '' (range γ ∩ d.source) = {z | z.im = 0} ∩ d.target ∧
    d '' ((Subtype.val ⁻¹' D') ∩ d.source) = {z | z.re = 0} ∩ d.target
  /-- It misses the meeting points of the two circles. -/
  triple : ∀ t, (γ t : M) ∈ D → (γ t : M) ∉ D'
  /-- It meets the bottom circle. -/
  meets : ∃ p, (γ p : M) ∈ D
  /-- No passage is a loop. -/
  notNull : ∀ k u w c, F.IsPassage γ k u w c → c u ≠ c w
  /-- The pieces are essential in the tori of their parts. -/
  essential : ∀ i, i ≠ 0 → ∀ G : M → Circle × Circle, ContinuousOn G (F.part i ∩ L) →
    (∀ x ∈ F.part i ∩ L, G x = 1 ↔ x ∈ D') → InjOn G ((F.part i ∩ L) \ D') →
    G '' (F.part i ∩ L) = univ → (∀ x ∈ F.part i ∩ D ∩ L, (G x).1 = 1) →
    ∀ a b, F.IsPiece (fun t => (γ t : M)) i a b → b ≤ a + 1 → ∀ θ : ℝ → ℂ,
      ContinuousOn θ (Icc a b) → (∀ t ∈ Icc a b, G (γ t) =
        (Circle.exp (2 * π * (θ t).re), Circle.exp (2 * π * (θ t).im))) → θ a ≠ θ b

/-- Coordinates of the torus of a part with the winding `W` of the part and its defect `R`. -/
structure IsPartMap (F : LevelFrame L A A' D D' α β) (i : Fin 3) (W : M → Circle)
    (G : M → Circle × Circle) (R : M → ℝ) : Prop where
  /-- The winding is one of the part. -/
  isPartTurn : F.IsPartTurn i W
  /-- The coordinates are continuous. -/
  continuousOn : ContinuousOn G (F.part i ∩ L)
  /-- They vanish on the dividing circle alone. -/
  eq_one_iff : ∀ x ∈ F.part i ∩ L, G x = 1 ↔ x ∈ D'
  /-- They are injective off it. -/
  injOn : InjOn G ((F.part i ∩ L) \ D')
  /-- They are onto. -/
  image_eq : G '' (F.part i ∩ L) = univ
  /-- The first vanishes on the bottom circle. -/
  fst_eq_one : ∀ x ∈ F.part i ∩ D ∩ L, (G x).1 = 1
  /-- The defect is continuous. -/
  continuousOn_defect : ContinuousOn R (F.part i ∩ L)
  /-- It vanishes on the dividing circle. -/
  defect_eq_zero : ∀ x ∈ F.part i ∩ D' ∩ L, R x = 0
  /-- The winding in the coordinates. -/
  turn_eq : ∀ x ∈ F.part i ∩ L,
    W x = Circle.exp (2 * π * R x) * (G x).1 ^ α i * (G x).2 ^ β i
  /-- The coordinates in the chart. -/
  chart_eq : ∀ k, stripPart k = i → ∀ z ∈ spotStrip k \ spots,
    G (F.chart z) = (Circle.exp (2 * π * (2 * z.re)), Circle.exp (2 * π * partHeight z))

variable {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)} {i : Fin 3} {W : M → Circle}
  {G : M → Circle × Circle} {R : M → ℝ} {k₀ : ℤ}

theorem exists_isPartMap [T2Space M] (F : LevelFrame L A A' D D' α β) (hi : i ≠ 0) :
    ∃ W G R, F.IsPartMap i W G R := by
  obtain ⟨W, G, R, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    F.exists_partMap_chart hi
  exact ⟨W, G, R, ⟨h1, h2, h11⟩, h3, h4, h5, h6, h7, h8, h9, h10, h12⟩

/-- Across a strip or back to the same side. -/
theorem IsPassage.re_cases {k : ℤ} {u w : ℝ} {c : ℝ → ℂ} (h : F.IsPassage γ k u w c) :
    ∃ x : ℤ, |x| ≤ 1 ∧ 2 * ((c w).re - (c u).re) = x := by
  rcases h.left_mem with g | g <;> rcases h.right_mem with g' | g' <;> rw [g, g']
  exacts [⟨0, by simp, by simp⟩, ⟨1, by simp, by push_cast; ring⟩,
    ⟨-1, by simp, by push_cast; ring⟩, ⟨0, by simp, by simp⟩]

namespace IsTautCircle

variable [T2Space M] (hT : F.IsTautCircle γ)
include hT

/-- The passages across a strip are disjoint chords. -/
theorem isStripRel (k : ℤ) : IsStripRel (F.crossingEnds γ k) :=
  F.isStripRel_crossingEnds hT.isCrossingCircle hT.cross_dividing

/-- **Beside two levels no passage joins two spots.** -/
theorem notMem_spots_of_levels {k : ℤ} {j : ℤ} (hj : HasLevel (F.crossingEnds γ k) j)
    (hj' : HasLevel (F.crossingEnds γ k) (j + 1)) {u w : ℝ} {c : ℝ → ℂ}
    (h : F.IsPassage γ k u w c) (hu : c u ∈ spots) : c w ∉ spots := fun hw => by
  have e := fun l hl => (h.step_of_spot hT.isCrossingCircle hT.cross_dividing (j := l) hl
    (hT.notNull _ _ _ _ h) (.inl ⟨rfl, rfl⟩) hu 0 0).1 hw
  have e0 := e j hj
  have e1 := e (j + 1) hj'
  simp only [endHeight_of_mem _ hu, endHeight_of_mem _ hw] at e0 e1
  push_cast at e1
  have hre : (c w).re = (c u).re := by linarith
  refine hT.notNull _ _ _ _ h (Complex.ext hre.symm ?_)
  rw [hre] at e0
  linarith

omit [T2Space M] in
/-- The step of a passage of a piece in the torus of its part. -/
theorem lift_step (hM : F.IsPartMap i W G R) {a b : ℝ}
    (hpiece : F.IsPiece (fun t => (γ t : M)) i a b) {θ : ℝ → ℂ} (hθ : ContinuousOn θ (Icc a b))
    (hθG : ∀ t ∈ Icc a b, G (γ t) =
      (Circle.exp (2 * π * (θ t).re), Circle.exp (2 * π * (θ t).im)))
    {k : ℤ} {u w : ℝ} {c : ℝ → ℂ} (h : F.IsPassage γ k u w c) (hk : stripPart k = i)
    (hau : a ≤ u) (hwb : w ≤ b) :
    (θ w).re - (θ u).re = 2 * ((c w).re - (c u).re) ∧
      (θ w).im - (θ u).im =
        endHeight (c w) (Int.fract (θ w).im) - endHeight (c u) (Int.fract (θ u).im) :=
  h.lift_step (hM.chart_eq k hk) (hθ.mono (Icc_subset_Icc hau hwb))
    (fun t ht => hθG t ⟨hau.trans ht.1, ht.2.trans hwb⟩) fun τ hτ hs => by
      have hτI : τ ∈ Icc a b := by
        rcases hτ with rfl | rfl
        exacts [⟨hau, h.lt.le.trans hwb⟩, ⟨hau.trans h.lt.le, hwb⟩]
      have hD := h.mem_disc_of_spot hτ hs
      exact fract_ne_zero_of_disc hM.eq_one_iff hM.fst_eq_one (hpiece.mapsTo hτI) hD
        (hT.triple τ hD) (hθG τ hτI)

/-- **A piece of a part where no passage joins two spots** is one passage, or two that meet at
the bottom circle. -/
theorem exists_passages (hi : i ≠ 0)
    (hno : ∀ {k u w c}, stripPart k = i → F.IsPassage γ k u w c → c u ∈ spots → c w ∉ spots)
    {a b : ℝ} (hpiece : F.IsPiece (fun t => (γ t : M)) i a b) (hlen : b ≤ a + 1) :
    (∃ k c, F.IsPassage γ k a b c ∧ stripPart k = i ∧ c a ∉ spots ∧ c b ∉ spots) ∨
      ∃ t ∈ Ioo a b, ∃ k c k' c', F.IsPassage γ k a t c ∧ F.IsPassage γ k' t b c' ∧
        stripPart k = i ∧ stripPart k' = i ∧
        c a ∉ spots ∧ c t ∈ spots ∧ c' t ∈ spots ∧ c' b ∉ spots := by
  obtain ⟨p, hp⟩ := hT.meets
  have hγ := hT.isCrossingCircle
  have hstart : (γ a : M) ∉ D := fun h => hT.triple a h hpiece.start_mem
  have hend : (γ b : M) ∉ D := fun h => hT.triple b h hpiece.end_mem
  by_cases hno : ∀ t ∈ Ioo a b, (γ t : M) ∉ D
  · obtain ⟨k, c, hc, hk, hca, hcb⟩ := hpiece.exists_passage_between hγ hp hi le_rfl hpiece.lt
      le_rfl hno (.inl rfl) (.inl rfl)
    exact .inl ⟨k, c, hc, hk, hca.not.2 hstart, hcb.not.2 hend⟩
  push Not at hno
  obtain ⟨t, ht, htD⟩ := hno
  -- the crossing is the only one
  have huniq : ∀ s ∈ Ioo a b, (γ s : M) ∈ D → s = t := by
    suffices key : ∀ u w, a < u → w < b → u < w → (γ u : M) ∈ D → (γ w : M) ∈ D → False by
      intro s hs hsD
      rcases lt_trichotomy s t with h | h | h
      exacts [(key s t hs.1 ht.2 h hsD htD).elim, h, (key t s ht.1 hs.2 h htD hsD).elim]
    intro u w hu hw huw hD hD'
    -- the next crossing after `u`
    have hfin : {s | s ∈ Ioc u w ∧ (γ s : M) ∈ D}.Finite := (hγ.finite_times hlen).subset
      fun s hs => ⟨⟨hu.trans hs.1.1, hs.1.2.trans_lt hw⟩, hs.2⟩
    obtain ⟨s, ⟨hs, hsD⟩, hmin⟩ :=
      exists_min_image _ id hfin ⟨w, right_mem_Ioc.2 huw, hD'⟩
    obtain ⟨k, c, hc, hk, hcu, hcs⟩ := hpiece.exists_passage_between hγ hp hi hu.le hs.1
      (hs.2.trans hw.le) (fun x hx hxD => (hmin x ⟨⟨hx.1, hx.2.le.trans hs.2⟩, hxD⟩).not_gt hx.2)
      (.inr hD) (.inr hsD)
    exact hno hk hc (hcu.2 hD) (hcs.2 hsD)
  obtain ⟨k, c, hc, hk, hca, hct⟩ := hpiece.exists_passage_between hγ hp hi le_rfl ht.1 ht.2.le
    (fun x hx hxD => (huniq x ⟨hx.1, hx.2.trans ht.2⟩ hxD ▸ hx.2).false) (.inl rfl) (.inr htD)
  obtain ⟨k', c', hc', hk', hct', hcb⟩ := hpiece.exists_passage_between hγ hp hi ht.1.le ht.2
    le_rfl (fun x hx hxD => (huniq x ⟨ht.1.trans hx.1, hx.2⟩ hxD ▸ hx.1).false) (.inr htD)
    (.inl rfl)
  exact .inr ⟨t, ht, k, c, k', c', hc, hc', hk, hk', hca.not.2 hstart, hct.2 htD, hct'.2 htD,
    hcb.not.2 hend⟩

/-- **A piece beside two levels** is one passage, or two that meet at the bottom circle. -/
theorem exists_passages_of_levels (hi : i ≠ 0) (hk₀ : stripPart k₀ = i) {j : ℤ}
    (hj : HasLevel (F.crossingEnds γ k₀) j) (hj' : HasLevel (F.crossingEnds γ k₀) (j + 1))
    {a b : ℝ} (hpiece : F.IsPiece (fun t => (γ t : M)) i a b) (hlen : b ≤ a + 1) :
    (∃ k c, F.IsPassage γ k a b c ∧ stripPart k = i ∧ c a ∉ spots ∧ c b ∉ spots) ∨
      ∃ t ∈ Ioo a b, ∃ k c k' c', F.IsPassage γ k a t c ∧ F.IsPassage γ k' t b c' ∧
        stripPart k = i ∧ stripPart k' = i ∧
        c a ∉ spots ∧ c t ∈ spots ∧ c' t ∈ spots ∧ c' b ∉ spots := by
  refine hT.exists_passages hi (fun hk h => ?_) hpiece hlen
  have he := F.crossingEnds_eq_of_stripPart (γ := γ) (hk.trans hk₀.symm)
  exact hT.notMem_spots_of_levels (he ▸ hj) (he ▸ hj') h

/-- The winding of a piece beside a level, with the strips it crosses. -/
theorem exists_winding (hi : i ≠ 0) (hM : F.IsPartMap i W G R) (hk₀ : stripPart k₀ = i) {j : ℤ}
    (hj : HasLevel (F.crossingEnds γ k₀) j) {a b : ℝ}
    (hpiece : F.IsPiece (fun t => (γ t : M)) i a b) (hlen : b ≤ a + 1) :
    ∃ x d : ℤ, |d| ≤ 1 ∧ (x = 0 → d ≠ 0) ∧
      HasWinding W (fun t => (γ t : M)) a b ((α i + β i * j) * x + β i * d) ∧
      ∃ θ : ℝ → ℂ, ContinuousOn θ (Icc a b) ∧ (∀ t ∈ Icc a b, G (γ t) =
        (Circle.exp (2 * π * (θ t).re), Circle.exp (2 * π * (θ t).im))) ∧
        (θ b).re - (θ a).re = x := by
  obtain ⟨p, hp⟩ := hT.meets
  exact exists_winding_of_level hT.isCrossingCircle hT.cross_dividing hT.triple hp hT.notNull hi
    hM.continuousOn hM.eq_one_iff hM.fst_eq_one hM.continuousOn_defect hM.defect_eq_zero
    hM.turn_eq hM.chart_eq hk₀ hj hpiece hlen
    (hT.essential i hi G hM.continuousOn hM.eq_one_iff hM.injOn hM.image_eq hM.fst_eq_one a b
      hpiece hlen)

/-- Beside two levels a piece crosses two strips at most. -/
theorem abs_crossed_le_two (hi : i ≠ 0) (hM : F.IsPartMap i W G R) (hk₀ : stripPart k₀ = i)
    {j : ℤ} (hj : HasLevel (F.crossingEnds γ k₀) j)
    (hj' : HasLevel (F.crossingEnds γ k₀) (j + 1)) {a b : ℝ}
    (hpiece : F.IsPiece (fun t => (γ t : M)) i a b) {θ : ℝ → ℂ} (hθ : ContinuousOn θ (Icc a b))
    (hθG : ∀ t ∈ Icc a b, G (γ t) =
      (Circle.exp (2 * π * (θ t).re), Circle.exp (2 * π * (θ t).im))) {x : ℤ}
    (hx : (θ b).re - (θ a).re = x) (hlen : b ≤ a + 1) : |x| ≤ 2 := by
  rcases hT.exists_passages_of_levels hi hk₀ hj hj' hpiece hlen with
    ⟨k, c, hc, hk, -⟩ | ⟨t, ht, k, c, k', c', hc, hc', hk, hk', -⟩
  · obtain ⟨x₁, hx₁, e⟩ := hc.re_cases
    rw [(hT.lift_step hM hpiece hθ hθG hc hk le_rfl le_rfl).1, e] at hx
    obtain rfl : x₁ = x := by exact_mod_cast hx
    linarith
  · obtain ⟨x₁, hx₁, e⟩ := hc.re_cases
    obtain ⟨x₂, hx₂, e'⟩ := hc'.re_cases
    have h₁ := (hT.lift_step hM hpiece hθ hθG hc hk le_rfl ht.2.le).1
    have h₂ := (hT.lift_step hM hpiece hθ hθG hc' hk' ht.1.le le_rfl).1
    have : x = x₁ + x₂ := by
      exact_mod_cast (show (x : ℝ) = x₁ + x₂ by linarith)
    subst this
    linarith [abs_add_le x₁ x₂]

/-- **No piece of winding zero**, if there are two levels and the multiplicity is three or more,
or a level that does not turn once. -/
theorem winding_ne_zero (hi : i ≠ 0) (hM : F.IsPartMap i W G R) (hk₀ : stripPart k₀ = i) {j : ℤ}
    (hj : HasLevel (F.crossingEnds γ k₀) j) (hβ : 2 ≤ β i) (hcop : IsCoprime (α i) (β i))
    (hcase : HasLevel (F.crossingEnds γ k₀) (j + 1) ∧ 3 ≤ β i ∨ (α i + β i * j).natAbs ≠ 1)
    {a b : ℝ} (hpiece : F.IsPiece (fun t => (γ t : M)) i a b) (hlen : b ≤ a + 1) {n : ℤ}
    (hn : HasWinding W (fun t => (γ t : M)) a b n) : n ≠ 0 := by
  obtain ⟨x, d, hd, hxd, hw, θ, hθ, hθG, hx⟩ := hT.exists_winding hi hM hk₀ hj hpiece hlen
  rintro rfl
  obtain ⟨h1, h2⟩ := natAbs_of_winding_eq_zero hβ
    (by simpa [mul_comm] using hcop.add_mul_right_left j) hd hxd (hw.unique hpiece.lt.le hn)
  rcases hcase with ⟨hj', h3⟩ | h
  · have := abs_le.1 (hT.abs_crossed_le_two hi hM hk₀ hj hj' hpiece hθ hθG hx hlen)
    omega
  · exact h h1

/-- **A piece of winding zero in a part of multiplicity two** crosses a strip to the bottom circle
and from there the next one in the same direction. -/
theorem exists_crossings_of_winding_zero (hi : i ≠ 0) (hM : F.IsPartMap i W G R)
    (hk₀ : stripPart k₀ = i) {j : ℤ} (hj : HasLevel (F.crossingEnds γ k₀) j)
    (hj' : HasLevel (F.crossingEnds γ k₀) (j + 1)) (hβ : β i = 2)
    (hcop : IsCoprime (α i) (β i)) {a b : ℝ} (hpiece : F.IsPiece (fun t => (γ t : M)) i a b)
    (hlen : b ≤ a + 1) (hn : HasWinding W (fun t => (γ t : M)) a b 0) :
    ∃ σ : ℤ, (σ = 1 ∨ σ = -1) ∧ ∃ t k c k' c', F.IsPassage γ k a t c ∧ F.IsPassage γ k' t b c' ∧
      stripPart k = i ∧ stripPart k' = i ∧
      c a ∉ spots ∧ c t ∈ spots ∧ c' t ∈ spots ∧ c' b ∉ spots ∧
      2 * ((c t).re - (c a).re) = σ ∧ 2 * ((c' b).re - (c' t).re) = σ := by
  obtain ⟨x, d, hd, hxd, hw, θ, hθ, hθG, hx⟩ := hT.exists_winding hi hM hk₀ hj hpiece hlen
  obtain ⟨-, h2⟩ := natAbs_of_winding_eq_zero (le_of_eq hβ.symm)
    (by simpa [mul_comm] using hcop.add_mul_right_left j) hd hxd (hw.unique hpiece.lt.le hn)
  rw [hβ] at h2
  rcases hT.exists_passages_of_levels hi hk₀ hj hj' hpiece hlen with
    ⟨k, c, hc, hk, -⟩ | ⟨t, ht, k, c, k', c', hc, hc', hk, hk', h₀, h₁, h₁', h₀'⟩
  · obtain ⟨x₁, hx₁, e⟩ := hc.re_cases
    rw [(hT.lift_step hM hpiece hθ hθG hc hk le_rfl le_rfl).1, e] at hx
    have : x₁ = x := by exact_mod_cast hx
    rw [abs_le] at hx₁
    omega
  obtain ⟨x₁, hx₁, e⟩ := hc.re_cases
  obtain ⟨x₂, hx₂, e'⟩ := hc'.re_cases
  have e₁ := (hT.lift_step hM hpiece hθ hθG hc hk le_rfl ht.2.le).1
  have e₂ := (hT.lift_step hM hpiece hθ hθG hc' hk' ht.1.le le_rfl).1
  have : x = x₁ + x₂ := by exact_mod_cast (show (x : ℝ) = x₁ + x₂ by linarith)
  rw [abs_le] at hx₁ hx₂
  have h12 : x₂ = x₁ ∧ (x₁ = 1 ∨ x₁ = -1) := by omega
  exact ⟨x₁, h12.2, t, k, c, k', c', hc, hc', hk, hk', h₀, h₁, h₁', h₀', e,
    by rw [e', h12.1]⟩

end IsTautCircle

end Manifold3.SeifertIsotopy.LevelFrame
