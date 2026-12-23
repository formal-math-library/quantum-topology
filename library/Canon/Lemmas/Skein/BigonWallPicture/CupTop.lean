/-
The trivial arc at the top of the box: legs and a cup are a tangle with a cup on top.
-/
import Canon.Lemmas.Skein.BigonPictureCarry
import Canon.Lemmas.Skein.BigonWallCut
import Canon.Lemmas.Skein.BigonWallPicture.LegLevels
import Canon.Lemmas.Skein.BigonWallPicture.Reframe
import Canon.Lemmas.Skein.BigonWallPicture.TurnLevels

/-!
# The trivial arc at the top of the box

A tangle of the strip in normal form near the right wall is, in the unit box, a picture of legs
above a level `ζ`; its union with a trivial arc at the wall is the same legs and a cup
`Skein.Bigon.turn e₀ e₁ z₀ m`, `0 < m`, whose two legs go up to the top.  This file reads the
second picture and cuts both at a level between `ζ` and the turning level of the cup:

* `Skein.Bigon.IsPictureAbove.eventually_mem_carrier_iff`: a picture describes the tangle at
  all the levels near a level strictly inside it;
* `Skein.Bigon.IsPictureAbove.exists_isCleanTopSlab_cup`: the picture of legs and a cup has a
  clean top slab which reads one slab, the cup (below the cup and between its branches the
  levels are regular, the turning level carries one node, and above the zone of the turn the
  picture is legs in order up to the top);
* `Skein.Bigon.exists_isTopInsertion_cup`: up to fixed-end isotopy the first tangle is a tangle
  `L` and the second is `L` with a cup on top.
-/

open scoped Topology
open Set Filter Skein Skein.KRel Autonomous.WordCat

noncomputable section

namespace Skein.Bigon

variable {a c a' c' : ℕ}

/-- A picture above the level `ζ` describes the tangle at all the levels near a level strictly
between `ζ` and the top. -/
theorem IsPictureAbove.eventually_mem_carrier_iff {B : FramedTangleB a c}
    {P : Set (ℝ × ℝ × ℝ)} {ζ z : ℝ} (hB : IsPictureAbove ζ P B) (h0 : ζ < z) (h1 : z < 1) :
    ∀ᶠ z' in 𝓝 z, ∀ p : ℝ × ℝ × ℝ, p.2.2 = z' → (p ∈ B.toTangleB.carrier ↔ p ∈ P) := by
  filter_upwards [Ioo_mem_nhds h0 h1] with z' hz' p hp
  exact hB.2.2.1 p (by rw [hp]; exact hz'.1.le) (by rw [hp]; exact hz'.2.le)

/-- A picture of legs in order and a cup has a clean top slab which reads one slab: a cup with
the legs of the first list on its left. -/
theorem IsPictureAbove.exists_isCleanTopSlab_cup {B : FramedTangleB a c} {E₀ E₁ : List (ℝ × ℝ)}
    {e₀ e₁ : ℝ × ℝ} {ζ z₀ m p : ℝ}
    (hB : IsPictureAbove ζ (legs (E₀ ++ E₁) ∪ turn e₀ e₁ z₀ m) B)
    (hE : IsOrdered (E₀ ++ e₀ :: e₁ :: E₁)) (hζ : 1 / 9 ≤ ζ) (hz : ζ < z₀) (hm : 0 < m)
    (hzm : z₀ + m ≤ 8 / 9) (h0 : ζ < p) (h1 : p < z₀)
    (hfr : ∀ x ∈ B.framing, p ≤ x.1.2.2 → x.2 = (0, -1, 0)) :
    ∃ (s : Bool) (L R : List Bool), L.length = E₀.length ∧
      IsCleanTopSlab B p [⟨L, .cup s, R⟩] := by
  have hh : B.height = 1 := hB.2.1
  obtain ⟨hE', he, hl, hr⟩ := hE.of_append_cons_cons
  have hz₀ : z₀ ∈ Icc (1 / 9 : ℝ) (8 / 9) := ⟨by linarith, by linarith⟩
  have hz1 : z₀ < 1 := by linarith
  -- the turning level
  obtain ⟨L, R, s, hL, -, hlay⟩ := exists_isLayerAt_of_legs_turn (T := B.toTangleB) hm.ne' he.ne
    hE' hl hr hz₀ (by rw [hh]; exact hz1) (hB.eventually_mem_carrier_iff hz hz1)
  rw [if_neg (not_lt.2 hm.le)] at hlay
  -- the top
  have hv : B.toTangleB.IsVerticalAt B.height :=
    hB.isVerticalAt (E := E₀ ++ e₀ :: e₁ :: E₁) (by linarith) fun q hq =>
      mem_legs_union_turn_iff_of_one_le E₀ E₁ e₀ e₁ hm.ne' ((one_le_div hm).2 (by linarith))
  -- the other levels
  have hlev : ∀ z, p ≤ z → z ≤ B.height → z ≠ z₀ →
      ∃ l, B.toTangleB.IsLevelWord 0 B.width z l := by
    intro z hz0 hz1' hne
    rcases eq_or_lt_of_le hz1' with rfl | hz1'
    · exact hv.exists_isLevelWord
    rw [hh] at hz1'
    have hcar := hB.eventually_mem_carrier_iff (h0.trans_le hz0) hz1'
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- below the cup
      obtain ⟨l, -, h⟩ := exists_isLevelWord_of_legs_turn_of_neg hm.ne' hE'
        (div_neg_of_neg_of_pos (sub_neg.2 hlt) hm) hcar
      exact ⟨l, h⟩
    rcases le_or_gt z (8 / 9) with hle | hgt'
    · -- the two branches of the cup stand between the legs
      obtain ⟨l, -, h⟩ := exists_isLevelWord_of_legs_turn hm.ne' he.ne hE' hl hr
        ⟨by linarith, hle⟩ (div_pos (sub_pos.2 hgt) hm) hcar
      exact ⟨l, h⟩
    · -- above the feet of the cup the picture is legs in order
      obtain ⟨l, -, h⟩ := exists_isLevelWord_of_legs (T := B.toTangleB) hE (z := z) (by
        filter_upwards [hcar, lt_mem_nhds hgt'] with z' hz' hz'' q hq
        rw [hz' q hq]
        exact mem_legs_union_turn_iff_of_one_le E₀ E₁ e₀ e₁ hm.ne'
          ((one_le_div hm).2 (by rw [hq]; linarith)))
      exact ⟨l, h⟩
  refine ⟨s, L, R, hL, by linarith, by rw [hh]; linarith,
    hlev p le_rfl (by rw [hh]; linarith) h1.ne, hfr, hv, [z₀], [[⟨L, .cup s, R⟩]],
    List.pairwise_singleton _ _, ?_, ?_, rfl, fun z hz hzn => ⟨?_, by simp⟩⟩
  · intro z hz'
    rw [List.mem_singleton] at hz'
    rw [hz', hh]
    exact ⟨h1, hz1⟩
  · exact List.Forall₂.cons (Or.inl ⟨by simp, _, hlay, rfl⟩) List.Forall₂.nil
  · exact hlev z hz.1 hz.2 (by simpa using hzn)

/-- **The trivial arc at the right wall, in the box.**  `B` is legs above the level `ζ`, and
`B'` is the same legs and a cup, with its two legs up to the top, between the places
`E₀.length` and `E₀.length + 1`; off the cup with its legs the two are the same framed set.
Then, up to fixed-end isotopy, `B` is a tangle `L` and `B'` is `L` with a cup on top. -/
theorem exists_isTopInsertion_cup {B : FramedTangleB a c} {B' : FramedTangleB a' c'}
    {E₀ E₁ : List (ℝ × ℝ)} {e₀ e₁ : ℝ × ℝ} {ζ z₀ m : ℝ}
    (hE : IsOrdered (E₀ ++ e₀ :: e₁ :: E₁)) (hζ : 1 / 9 ≤ ζ) (hz : ζ < z₀) (hm : 0 < m)
    (hzm : z₀ + m ≤ 8 / 9) (hB : IsPictureAbove ζ (legs (E₀ ++ E₁)) B)
    (hB' : IsPictureAbove ζ (legs (E₀ ++ E₁) ∪ turn e₀ e₁ z₀ m) B')
    (heq : EqOff B B' (turn e₀ e₁ z₀ m)) :
    ∃ (aL cL : ℕ) (L : FramedTangleB aL cL) (B₁ : FramedTangleB a c)
      (B₁' : FramedTangleB a' c'),
      B.FixedEndIsotopic B₁ ∧ B'.FixedEndIsotopic B₁' ∧
      L.topWord.length = E₀.length + E₁.length ∧ IsTopInsertion false L [] B₁ ∧
      IsTopInsertion false L [⟨E₀.length, .returnRight⟩] B₁' := by
  have hE' := hE.of_append_cons_cons.1
  have hp0 : ζ < (ζ + z₀) / 2 := by linarith
  have hp1 : (ζ + z₀) / 2 < z₀ := by linarith
  -- one rule makes both framings flat from the level `(ζ + z₀) / 2`
  obtain ⟨B₁, B₁', hiso, hiso', -, -, heq₁, hP, hP', hfr, hfr'⟩ :=
    exists_reframe_above hB hB' heq hp0
  have h₀ : IsCleanTopSlab B₁ ((ζ + z₀) / 2) [] :=
    hP.isCleanTopSlab_nil hE' (by linarith) hp0 (by linarith) hfr
  obtain ⟨s, L, R, hL, h₁⟩ := hP'.exists_isCleanTopSlab_cup hE hζ hz hm hzm hp0 hp1 hfr'
  obtain ⟨l, hl, hlw⟩ := hP.exists_isLevelWord hE' ⟨hp0, by linarith⟩
  -- the cut at this level
  have hK : turn e₀ e₁ z₀ m ⊆ {x : ℝ × ℝ × ℝ | z₀ ≤ x.2.2} := by
    rintro _ ⟨τ, rfl⟩
    show z₀ ≤ (turnPt e₀ e₁ z₀ m τ).2.2
    rw [turnPt_height]
    nlinarith [sq_nonneg τ]
  obtain ⟨aL, cL, Lw, T₀, T₁, i₀, i₁, hlen, ins₀, ins₁⟩ :=
    exists_isTopInsertion_of_isCleanTopSlab false h₀ h₁ hp1 (heq₁.mono hK) hlw
  refine ⟨aL, cL, Lw, T₀, T₁, hiso.trans i₀, hiso'.trans i₁,
    hlen.trans (hl.trans List.length_append), ins₀, ?_⟩
  have e : Biangle.ofSlabs false [(⟨L, .cup s, R⟩ : Slab TangleB.RibbonCat.sig)] =
      [⟨E₀.length, .returnRight⟩] := by
    simp [Biangle.ofSlabs, Biangle.ofSlab, Biangle.ofGen, hL]
  rwa [e] at ins₁

end Skein.Bigon
