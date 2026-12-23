/-
The crossings beside a piece that crosses to a spot.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.TwoLevels

/-!
# Beside a crossing to a spot

Where the two levels of a part meet one level `L` of the other part on one side, a passage from a
point of that side whose chord in the first part goes to a spot crosses at the level `L`, or goes
back to its gap. A piece of the other part there is then one crossing, as pieces are essential,
so its winding is that of the level in the direction of the chord.

## Main definitions

* `Manifold3.SeifertIsotopy.LevelFrame.IsMiddleLevel`

## Main results

* `Manifold3.SeifertIsotopy.LevelFrame.IsPassage.isGap_of_between`
* `Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle.other_end_of_junction`
* `Manifold3.SeifertIsotopy.LevelFrame.IsTautCircle.hasWinding_of_junction`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy.LevelFrame

variable {M : Type*} [TopologicalSpace M] [T2Space M] {L A A' D D' : Set M} {α β : Fin 3 → ℤ}
  {F : LevelFrame L A A' D D' α β} {γ : C(ℝ, L)}

/-- The level `L` beside the two levels `e`, `e + 1` of the strip with index `k`: on either side
both go on with it. -/
structure IsMiddleLevel (F : LevelFrame L A A' D D' α β) (γ : C(ℝ, L)) (k e l : ℤ) : Prop where
  /-- The lower level after it. -/
  low_before : ∃ x y z, (x, y) ∈ F.crossingEnds γ (k - 1) ∧ (y, z) ∈ F.crossingEnds γ k ∧ IsGap x ∧
    IsGap y ∧ IsGap z ∧ ⌊y⌋ = ⌊x⌋ + l ∧ ⌊z⌋ = ⌊y⌋ + e
  /-- The higher level after it. -/
  high_before : ∃ x y z, (x, y) ∈ F.crossingEnds γ (k - 1) ∧ (y, z) ∈ F.crossingEnds γ k ∧
    IsGap x ∧ IsGap y ∧ IsGap z ∧ ⌊y⌋ = ⌊x⌋ + l ∧ ⌊z⌋ = ⌊y⌋ + (e + 1)
  /-- The lower level before it. -/
  low_after : ∃ x y z, (x, y) ∈ F.crossingEnds γ k ∧ (y, z) ∈ F.crossingEnds γ (k + 1) ∧ IsGap x ∧
    IsGap y ∧ IsGap z ∧ ⌊y⌋ = ⌊x⌋ + e ∧ ⌊z⌋ = ⌊y⌋ + l
  /-- The higher level before it. -/
  high_after : ∃ x y z, (x, y) ∈ F.crossingEnds γ k ∧ (y, z) ∈ F.crossingEnds γ (k + 1) ∧
    IsGap x ∧ IsGap y ∧ IsGap z ∧ ⌊y⌋ = ⌊x⌋ + (e + 1) ∧ ⌊z⌋ = ⌊y⌋ + l

/-- A point in a gap is no spot. -/
theorem notMem_spots_of_isGap {z : ℂ} (hg : IsGap z.im) : z ∉ spots := fun ⟨_, n, _, hn⟩ => by
  simp [IsGap, hn] at hg

/-- **Back to the side it came from.** A passage back to its side from a point between the ends
of two passages across, all in one gap, ends in that gap. -/
theorem IsPassage.isGap_of_between (hγ : IsCrossingCircle (D := D) γ)
    (hcross : ∀ t, (γ t : M) ∈ D' → ∃ d : OpenPartialHomeomorph L ℂ, γ t ∈ d.source ∧
      d (γ t) = 0 ∧ d '' (range γ ∩ d.source) = {z | z.im = 0} ∩ d.target ∧
      d '' ((Subtype.val ⁻¹' D') ∩ d.source) = {z | z.re = 0} ∩ d.target)
    {k : ℤ} {u w : ℝ} {c : ℝ → ℂ} (h : F.IsPassage γ k u w c) {τ τ' : ℝ}
    (hends : τ = u ∧ τ' = w ∨ τ = w ∧ τ' = u) (right : Bool)
    (hre : (c τ).re = ((k : ℝ) + bif right then 1 else 0) / 2) (hre' : (c τ').re = (c τ).re)
    {p q : ℝ × ℝ} (hp : p ∈ F.crossingEnds γ k) (hq : q ∈ F.crossingEnds γ k)
    (hy : IsGap (c τ).im)
    (hlo : (bif right then p.2 else p.1) ≤ (c τ).im)
    (hhi : (c τ).im ≤ (bif right then q.2 else q.1))
    (hlog : IsGap (bif right then p.2 else p.1))
    (hlof : ⌊(bif right then p.2 else p.1)⌋ = ⌊(c τ).im⌋)
    (hhif : ⌊(bif right then q.2 else q.1)⌋ = ⌊(c τ).im⌋) :
    IsGap (c τ').im ∧ ⌊(c τ').im⌋ = ⌊(c τ).im⌋ := by
  have hboth : (c τ = c u ∨ c τ = c w) ∧ (c τ' = c u ∨ c τ' = c w) := by
    rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  -- the ends of a passage across are not those of this one
  have hne : ∀ r ∈ F.crossingEnds γ k, (bif right then r.2 else r.1) ≠ (c τ).im := by
    rintro ⟨y, z⟩ ⟨u', w', c', h', hends'⟩ e
    obtain ⟨τ₀, hτ₀, hc₀⟩ : ∃ τ₀, (τ₀ = u' ∨ τ₀ = w') ∧ c' τ₀ = c τ := by
      have key : c τ = bif right then (⟨(k + 1) / 2, z⟩ : ℂ) else ⟨k / 2, y⟩ := by
        cases right <;> simp at hre e <;> exact Complex.ext (by simpa using hre) e.symm
      rw [key]
      cases right <;> rcases hends' with ⟨g, g'⟩ | ⟨g, g'⟩
      exacts [⟨u', .inl rfl, g⟩, ⟨w', .inr rfl, g'⟩, ⟨w', .inr rfl, g'⟩, ⟨u', .inl rfl, g⟩]
    obtain ⟨j, hu, hw, hall⟩ := h.eq_of_shared_end hγ hcross h'
      (by rcases hends with ⟨g, -⟩ | ⟨g, -⟩ <;> simp [g]) hτ₀ hc₀ (notMem_spots_of_isGap hy)
    have e0 : c' u' = c u := by rw [hu]; exact hall u (left_mem_Icc.2 h.lt.le)
    have e1 : c' w' = c w := by rw [hw]; exact hall w (right_mem_Icc.2 h.lt.le)
    have hside : (c' u').re = (c' w').re := by
      rw [e0, e1]
      rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hre'.symm, hre']
    rcases hends' with ⟨g, g'⟩ | ⟨g, g'⟩ <;> rw [g, g'] at hside <;> simp at hside
  have hlo' := lt_of_le_of_ne hlo (hne p hp)
  have hhi' := lt_of_le_of_ne hhi (Ne.symm (hne q hq))
  have hbelow : (bif right then p.2 else p.1) ≤ (c τ').im := by
    by_contra hlt
    cases right <;> simp at hlo' hre hlt
    · exact IsPassage.not_separated hγ hp h hboth.2 hboth.1 (.inl ⟨hre'.trans hre, hlt⟩)
        (.inl ⟨hre, hlo'⟩)
    · exact IsPassage.not_separated hγ hp h hboth.2 hboth.1 (.inr ⟨hre'.trans hre, hlt⟩)
        (.inr ⟨hre, hlo'⟩)
  have habove : (c τ').im ≤ (bif right then q.2 else q.1) := by
    by_contra hlt
    cases right <;> simp at hhi' hre hlt
    · exact IsPassage.not_separated hγ hq h hboth.1 hboth.2 (.inl ⟨hre, hhi'⟩)
        (.inl ⟨hre'.trans hre, hlt⟩)
    · exact IsPassage.not_separated hγ hq h hboth.1 hboth.2 (.inr ⟨hre, hhi'⟩)
        (.inr ⟨hre'.trans hre, hlt⟩)
  obtain ⟨hg, hf⟩ := isGap_of_floor_eq hlog hbelow
    (habove.trans_lt (by rw [hlof, ← hhif]; exact Int.lt_floor_add_one _))
  exact ⟨hg, hf.trans hlof⟩

namespace IsTautCircle

variable (hT : F.IsTautCircle γ)
include hT

/-- The other end of a passage from a point beside a chord to a spot. -/
theorem other_end_of_junction {k e l : ℤ} (hmid : F.IsMiddleLevel γ k e l) {k' : ℤ} {u w : ℝ}
    {c : ℝ → ℂ} {τ τs : ℝ} (h : F.IsPassage γ k u w c) (hends : τ = u ∧ τs = w ∨ τ = w ∧ τs = u)
    (hτ : c τ ∉ spots) (hs : c τs ∈ spots) {ρ : ℤ} (hρ : ρ = 1 ∨ ρ = -1)
    (hdir : 2 * ((c τs).re - (c τ).re) = ρ) {u' w' : ℝ} {c' : ℝ → ℂ}
    (h' : F.IsPassage γ k' u' w' c') (hk' : k' ≠ k) {τ₀ τ' : ℝ}
    (hends' : τ₀ = u' ∧ τ' = w' ∨ τ₀ = w' ∧ τ' = u') (heq : c' τ₀ = c τ) :
    IsGap (c' τ').im ∧ ∃ x : ℤ, (x = 0 ∨ x = -ρ) ∧ 2 * ((c' τ').re - (c τ).re) = x ∧
      ⌊(c' τ').im⌋ = ⌊(c τ).im⌋ + l * x := by
  have hγ := hT.isCrossingCircle
  obtain ⟨hτm, hsm⟩ : c τ ∈ stripSides k ∧ c τs ∈ stripSides k := by
    rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨h.left_mem, h.right_mem⟩, ⟨h.right_mem, h.left_mem⟩]
  obtain ⟨hτm', hsm'⟩ : c τ ∈ stripSides k' ∧ c' τ' ∈ stripSides k' := by
    rw [← heq]
    rcases hends' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨h'.left_mem, h'.right_mem⟩, ⟨h'.right_mem, h'.left_mem⟩]
  have hgy : IsGap (c τ).im := by
    rcases hτm with g | g
    · exact isGap_of_notMem_spots (m := k) g hτ
    · exact isGap_of_notMem_spots (m := k + 1) (by simpa using g) hτ
  obtain ⟨-, n, -, hn⟩ := id hs
  have hgz : ¬IsGap (c τs).im := by simp [IsGap, hn]
  have hint : ∀ {x y : ℤ}, ((x : ℤ) : ℝ) / 2 = (y : ℤ) / 2 → x = y := fun h => by
    exact_mod_cast (show ((_ : ℤ) : ℝ) = (_ : ℤ) by linarith)
  have hrev : ∀ {y z : ℝ} {a b : ℝ}, (a = u' ∧ b = w' ∨ a = w' ∧ b = u') →
      c' a = (⟨(k' : ℝ) / 2, y⟩ : ℂ) → c' b = (⟨((k' : ℝ) + 1) / 2, z⟩ : ℂ) →
      (y, z) ∈ F.crossingEnds γ k' := fun hab ha hb => by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨_, _, _, h', .inl ⟨ha, hb⟩⟩, ⟨_, _, _, h', .inr ⟨hb, ha⟩⟩]
  have hswap : τ' = u' ∧ τ₀ = w' ∨ τ' = w' ∧ τ₀ = u' := hends'.symm.imp And.symm And.symm
  rcases hρ with rfl | rfl <;> rcases hτm with g | g <;> rcases hsm with g' | g' <;>
    rw [g, g'] at hdir <;> simp only [Int.cast_one, Int.cast_neg] at hdir <;> try linarith
  · -- the point is on the left of the strip
    obtain rfl : k' = k - 1 := by
      rcases hτm' with f | f <;> rw [g] at f
      · exact absurd (hint f).symm hk'
      · have := hint (x := k) (y := k' + 1) (by push_cast; linarith)
        omega
    have hpT : ((c τ).im, (c τs).im) ∈ F.crossingEnds γ k := by
      rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨_, _, _, h, .inl ⟨Complex.ext g rfl, Complex.ext g' rfl⟩⟩,
        ⟨_, _, _, h, .inr ⟨Complex.ext g' rfl, Complex.ext g rfl⟩⟩]
    obtain ⟨x₀, y₀, z₀, hx₀, hz₀, gx₀, gy₀, gz₀, hL₀, hf₀⟩ := hmid.low_before
    obtain ⟨x₁, y₁, z₁, hx₁, hz₁, gx₁, gy₁, gz₁, hL₁, hf₁⟩ := hmid.high_before
    rcases hsm' with f | f
    · obtain ⟨hg, hl⟩ := (hT.isStripRel _).level_before_spot (hT.isStripRel _)
        (hrev hswap (Complex.ext f rfl)
          (Complex.ext (show (c' τ₀).re = _ by rw [heq, g]; push_cast; ring) (by rw [heq])))
        hpT hgy hgz hmid.low_before hmid.high_before
      exact ⟨hg, -1, .inr rfl, by rw [f, g]; push_cast; ring, by
        linarith [show ⌊(c τ).im⌋ = ⌊(c' τ').im⌋ + l from hl]⟩
    · obtain ⟨lo, hi⟩ := (hT.isStripRel _).between_of_spot hpT hgz hz₀ hz₁ gy₀ gz₀ gy₁ gz₁ hf₀ hf₁
      obtain ⟨hg, hl⟩ := h'.isGap_of_between hγ hT.cross_dividing hends' true
        (by rw [heq, g]; push_cast; simp) (by rw [heq, f, g]; push_cast; ring)
        ((hT.isStripRel _).add_mem _ hx₀ (⌊(c τ).im⌋ - ⌊y₀⌋))
        ((hT.isStripRel _).add_mem _ hx₁ (⌊(c τ).im⌋ - ⌊y₁⌋)) (by rwa [heq])
        (by simpa [heq] using lo) (by simpa [heq] using hi)
        ((isGap_add_intCast _).2 gy₀) (by simp only [cond_true, Int.floor_add_intCast, heq]; ring)
        (by simp only [cond_true, Int.floor_add_intCast, heq]; ring)
      exact ⟨hg, 0, .inl rfl, by rw [f, g]; push_cast; ring, by rw [hl, heq]; ring⟩
  · -- the point is on the right of the strip
    obtain rfl : k' = k + 1 := by
      rcases hτm' with f | f <;> rw [g] at f
      · have := hint (x := k + 1) (y := k') (by push_cast; linarith)
        omega
      · have := hint (x := k + 1) (y := k' + 1) (by push_cast; linarith)
        omega
    have hpS : ((c τs).im, (c τ).im) ∈ F.crossingEnds γ k := by
      rcases hends with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨_, _, _, h, .inr ⟨Complex.ext g rfl, Complex.ext g' rfl⟩⟩,
        ⟨_, _, _, h, .inl ⟨Complex.ext g' rfl, Complex.ext g rfl⟩⟩]
    obtain ⟨x₀, y₀, z₀, hx₀, hz₀, gx₀, gy₀, gz₀, hf₀, hL₀⟩ := hmid.low_after
    obtain ⟨x₁, y₁, z₁, hx₁, hz₁, gx₁, gy₁, gz₁, hf₁, hL₁⟩ := hmid.high_after
    rcases hsm' with f | f
    · obtain ⟨lo, hi⟩ := (hT.isStripRel k).swap.between_of_spot (f := -(e + 1))
        (show ((c τ).im, (c τs).im) ∈ Prod.swap ⁻¹' F.crossingEnds γ k from hpS) hgz
        (show (y₁, x₁) ∈ Prod.swap ⁻¹' F.crossingEnds γ k from hx₁)
        (show (y₀, x₀) ∈ Prod.swap ⁻¹' F.crossingEnds γ k from hx₀) gy₁ gx₁ gy₀ gx₀
        (by dsimp only; omega) (by dsimp only; omega)
      obtain ⟨hg, hl⟩ := h'.isGap_of_between hγ hT.cross_dividing hends' false
        (by rw [heq, g]; push_cast; simp) (by rw [heq, f, g]; push_cast; ring)
        ((hT.isStripRel _).add_mem _ hz₁ (⌊(c τ).im⌋ - ⌊y₁⌋))
        ((hT.isStripRel _).add_mem _ hz₀ (⌊(c τ).im⌋ - ⌊y₀⌋)) (by rwa [heq])
        (by simpa [heq] using lo) (by simpa [heq] using hi)
        ((isGap_add_intCast _).2 gy₁) (by simp only [cond_false, Int.floor_add_intCast, heq]; ring)
        (by simp only [cond_false, Int.floor_add_intCast, heq]; ring)
      exact ⟨hg, 0, .inl rfl, by rw [f, g]; push_cast; ring, by rw [hl, heq]; ring⟩
    · obtain ⟨hg, hl⟩ := (hT.isStripRel k).level_after_spot (hT.isStripRel _) hpS
        (hrev hends' (Complex.ext (show (c' τ₀).re = _ by rw [heq, g]; push_cast; ring) (by rw [heq]))
          (Complex.ext f rfl))
        hgy hgz hmid.low_after hmid.high_after
      exact ⟨hg, 1, .inr (by norm_num), by rw [f, g]; push_cast; ring, by
        linarith [show ⌊(c' τ').im⌋ = ⌊(c τ).im⌋ + l from hl]⟩

/-- **The piece beside a crossing to a spot** crosses once at the level `l`, in the direction of
that crossing. -/
theorem hasWinding_of_junction {k₀ e l : ℤ} (hmid : F.IsMiddleLevel γ k₀ e l) {i : Fin 3}
    (hi : i ≠ 0) {W : M → Circle} {G : M → Circle × Circle} {R : M → ℝ}
    (hM : F.IsPartMap i W G R) (hiq : stripPart k₀ ≠ i) {k : ℤ} {u w : ℝ} {c : ℝ → ℂ} {τ τs : ℝ}
    (hk : stripPart k = stripPart k₀) (h : F.IsPassage γ k u w c)
    (hends : τ = u ∧ τs = w ∨ τ = w ∧ τs = u) (hτ : c τ ∉ spots) (hs : c τs ∈ spots) {ρ : ℤ}
    (hρ : ρ = 1 ∨ ρ = -1) (hdir : 2 * ((c τs).re - (c τ).re) = ρ) {a b : ℝ}
    (hpiece : F.IsPiece (fun t => (γ t : M)) i a b) (hlen : b ≤ a + 1) (hab : τ = a ∨ τ = b) :
    (τ = b → HasWinding W (fun t => (γ t : M)) a b (ρ * (α i + β i * l))) ∧
      (τ = a → HasWinding W (fun t => (γ t : M)) a b (-ρ * (α i + β i * l))) := by
  obtain ⟨p, hp⟩ := hT.meets
  have hγ := hT.isCrossingCircle
  -- the middle level at the strip `k`
  obtain ⟨m₀, rfl⟩ := exists_eq_add_two_mul hk
  have hmid' : F.IsMiddleLevel γ (k₀ + 2 * m₀) e l := by
    have e1 : k₀ + 2 * m₀ - 1 = k₀ - 1 + 2 * m₀ := by ring
    have e2 : k₀ + 2 * m₀ + 1 = k₀ + 1 + 2 * m₀ := by ring
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [e1, e2, crossingEnds_add_two_mul]
    exacts [hmid.low_before, hmid.high_before, hmid.low_after, hmid.high_after]
  -- the passage of the piece at the point
  obtain ⟨k', u', w', c', τ₁, hau, hwb, hc', hk', hends', hspot, hτ₁⟩ : ∃ k' u' w' c' τ₁,
      a ≤ u' ∧ w' ≤ b ∧ F.IsPassage γ k' u' w' c' ∧ stripPart k' = i ∧
      (τ = u' ∧ τ₁ = w' ∨ τ = w' ∧ τ₁ = u') ∧ (c' τ₁ ∈ spots ↔ (γ τ₁ : M) ∈ D) ∧
      ((γ τ₁ : M) ∉ D → τ₁ = a ∧ τ = b ∨ τ₁ = b ∧ τ = a) := by
    set T : Set ℝ := {t | t ∈ Ioo a b ∧ (γ t : M) ∈ D}
    have hT' : T.Finite := hγ.finite_times hlen
    rcases hab with rfl | rfl
    · obtain ⟨t, ht, hmin⟩ := exists_min_image (insert b T) id (hT'.insert b) ⟨b, mem_insert _ _⟩
      have hat : τ < t := by
        rcases ht with rfl | ht
        exacts [hpiece.lt, ht.1.1]
      have htb : t ≤ b := hmin b (mem_insert _ _)
      obtain ⟨k', c', hc', hk', -, hct⟩ := hpiece.exists_passage_between hγ hp hi le_rfl hat htb
        (fun x hx hxD => (hmin x (mem_insert_of_mem _ ⟨⟨hx.1, hx.2.trans_le htb⟩, hxD⟩)).not_gt
          hx.2) (.inl rfl) (ht.imp id And.right)
      exact ⟨k', τ, t, c', t, le_rfl, htb, hc', hk', .inl ⟨rfl, rfl⟩, hct, fun hD =>
        .inr ⟨ht.resolve_right fun g => hD g.2, rfl⟩⟩
    · obtain ⟨t, ht, hmax⟩ := exists_max_image (insert a T) id (hT'.insert a) ⟨a, mem_insert _ _⟩
      have htb : t < τ := by
        rcases ht with rfl | ht
        exacts [hpiece.lt, ht.1.2]
      have hat : a ≤ t := hmax a (mem_insert _ _)
      obtain ⟨k', c', hc', hk', hct, -⟩ := hpiece.exists_passage_between hγ hp hi hat htb le_rfl
        (fun x hx hxD => (hmax x (mem_insert_of_mem _ ⟨⟨hat.trans_lt hx.1, hx.2⟩, hxD⟩)).not_gt
          hx.1) (ht.imp id And.right) (.inl rfl)
      exact ⟨k', t, τ, c', t, hat, le_rfl, hc', hk', .inr ⟨rfl, rfl⟩, hct, fun hD =>
        .inl ⟨ht.resolve_right fun g => hD g.2, rfl⟩⟩
  -- moved to start at the point
  have hτuw : τ = u ∨ τ = w := hends.imp And.left And.left
  have hτuw' : τ = u' ∨ τ = w' := hends'.imp And.left And.left
  have hτ₁uw : τ₁ = u' ∨ τ₁ = w' := hends'.symm.imp And.right And.right
  have hτD' : (γ τ : M) ∈ D' := by
    rcases hab with rfl | rfl
    exacts [hpiece.start_mem, hpiece.end_mem]
  have hτs' : c' τ ∉ spots := fun g => hT.triple τ (hc'.mem_disc_of_spot hτuw' g) hτD'
  obtain ⟨m, n, hmn⟩ := (F.chart_eq_iff _ hτs' _ hτ).1
    ((hc'.eq_chart_end hτuw' hτs').symm.trans (h.eq_chart_end hτuw hτ))
  set c'' : ℝ → ℂ := fun t => c' t + (m + n * Complex.I) with hc''
  have hd : F.IsPassage γ (k' + 2 * m) u' w' c'' := hc'.add_lattice m n
  have hk'' : stripPart (k' + 2 * m) = i := by
    rw [← hk']
    simp [stripPart, Int.even_add]
  obtain ⟨hg, x, hx, hxre, hxim⟩ := hT.other_end_of_junction hmid' h hends hτ hs hρ hdir hd
    (fun g => hiq (hk.symm.trans (g ▸ hk''))) hends' hmn.symm
  have hoff : c'' τ₁ ∉ spots := notMem_spots_of_isGap hg
  have hτ₁D : (γ τ₁ : M) ∉ D := by
    rw [hd.eq_chart_end hτ₁uw hoff]
    exact (F.chart_mem hoff).2
  -- so the piece is this passage
  obtain ⟨θ₁, hθ₁, he₁⟩ := exists_real_lift hpiece.lt.le
    (f := fun t => (G (γ t)).1) (hM.continuousOn.comp hpiece.continuousOn hpiece.mapsTo).fst
  obtain ⟨θ₂, hθ₂, he₂⟩ := exists_real_lift hpiece.lt.le
    (f := fun t => (G (γ t)).2) (hM.continuousOn.comp hpiece.continuousOn hpiece.mapsTo).snd
  set θ : ℝ → ℂ := fun t => θ₁ t + θ₂ t * Complex.I
  have hθ : ContinuousOn θ (Icc a b) := by fun_prop
  have hθG : ∀ t ∈ Icc a b, G (γ t) = (Circle.exp (2 * π * (θ t).re),
      Circle.exp (2 * π * (θ t).im)) := fun t ht =>
    Prod.ext (by simpa [θ] using he₁ t ht) (by simpa [θ] using he₂ t ht)
  obtain ⟨hre, him⟩ := hT.lift_step hM hpiece hθ hθG hd hk'' hau hwb
  have hdiff : (θ τ₁).re - (θ τ).re = x ∧ (θ τ₁).im - (θ τ).im = (l * x : ℤ) := by
    have e1 : c'' τ = c τ := hmn.symm
    have e2 : (⌊(c'' τ₁).im⌋ : ℝ) = ⌊(c τ).im⌋ + (l * x : ℤ) := by rw [hxim]; push_cast; ring
    have e3 := endHeight_of_notMem (Int.fract (θ τ₁).im) hoff
    have e4 : endHeight (c'' τ) (Int.fract (θ τ).im) = ⌊(c τ).im⌋ := by
      rw [e1, endHeight_of_notMem _ hτ]
    rcases hends' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rw [e3, e4] at him <;> rw [e1] at hre <;> constructor <;> linarith
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp only [mul_zero, Int.cast_zero] at hdiff
    refine hT.essential i hi G hM.continuousOn hM.eq_one_iff hM.injOn hM.image_eq hM.fst_eq_one
      a b hpiece hlen θ hθ hθG ?_
    rcases hτ₁ hτ₁D with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact Complex.ext (by linarith [hdiff.1]) (by linarith [hdiff.2])
  obtain rfl := hx.resolve_left hx0
  push_cast at hdiff
  rcases hτ₁ hτ₁D with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨fun _ => hasWinding_of_torusLift hM.continuousOn_defect hM.defect_eq_zero hM.turn_eq
      hpiece hθ hθG ?_, fun e => absurd e hpiece.lt.ne'⟩
    push_cast
    linear_combination (α i : ℝ) * hdiff.1 + (β i : ℝ) * hdiff.2
  · refine ⟨fun e => absurd e hpiece.lt.ne, fun _ => hasWinding_of_torusLift
      hM.continuousOn_defect hM.defect_eq_zero hM.turn_eq hpiece hθ hθG ?_⟩
    push_cast
    linear_combination -(α i : ℝ) * hdiff.1 - (β i : ℝ) * hdiff.2

end IsTautCircle

end Manifold3.SeifertIsotopy.LevelFrame
