/-
The exchange of states at the right wall, in the box: legs against legs and a cap.
-/
import Canon.Lemmas.Skein.BigonWallPicture.TurnLevels
import Canon.Lemmas.Skein.BigonWallPicture.LegLevels
import Canon.Lemmas.Skein.BigonWallPicture.Reframe
import Canon.Lemmas.Skein.BigonPictureCarry
import Canon.Lemmas.Skein.BigonWallCut

/-!
# The picture of an exchange at the top of the box

At the right wall of the strip, which is the top of the box, the first two members of an
exchange of states are legs in order above a level, and the third one is the legs without two
neighbours and a cap between the lower parts of these two.  After one reframing both have a
clean top slab from one level: the first reads the empty word, the second one cap with as many
strands on its left as there are legs before the two neighbours
(`Skein.Bigon.exists_isCleanTopSlab_cap`).  The parallel cut at the top then makes the first a
tangle `L` and the second `L` with a cap on top (`Skein.Bigon.exists_isTopInsertion_cap`).
-/

open Set Filter Autonomous.WordCat TangleB
open scoped Topology ContDiff

noncomputable section

namespace Skein.Bigon

variable {a c a' c' : ℕ}

/-- **The clean top slabs of an exchange at the right wall.**  `B` is legs in order above the
level `ζ`, `B'` is the legs without the two at the places `E₀.length`, `E₀.length + 1` and a cap
between the lower parts of these two, and off the two legs and the cap, above the feet of the
cap, the two are the same framed set.  Then, up to fixed-end isotopy, both have a clean top slab
from one level `p`, below the feet of the cap: the first reads the empty word, the second one
cap after `E₀.length` strands; they are the same framed set below a level `p' > p`, and the
level `p` of the first has one strand for each leg. -/
theorem exists_isCleanTopSlab_cap {B : FramedTangleB a c} {B' : FramedTangleB a' c'}
    {E₀ E₁ : List (ℝ × ℝ)} {e₀ e₁ : ℝ × ℝ} {ζ z₀ m : ℝ}
    (hE : IsOrdered (E₀ ++ e₀ :: e₁ :: E₁)) (hζ : 1 / 9 ≤ ζ) (hm : m < 0) (hz : ζ < z₀ + m)
    (hz₀ : z₀ ≤ 8 / 9) (hB : IsPictureAbove ζ (legs (E₀ ++ e₀ :: e₁ :: E₁)) B)
    (hB' : IsPictureAbove ζ (legs (E₀ ++ E₁) ∪ turn e₀ e₁ z₀ m) B')
    (heq : EqOff B B' {p | z₀ + m ≤ p.2.2 ∧ (p ∈ legs [e₀, e₁] ∨ p ∈ turn e₀ e₁ z₀ m)}) :
    ∃ (B₁ : FramedTangleB a c) (B₁' : FramedTangleB a' c') (p p' : ℝ)
      (W : List (Slab TangleB.RibbonCat.sig)) (l : List Bool),
      B.FixedEndIsotopic B₁ ∧ B'.FixedEndIsotopic B₁' ∧ p < p' ∧
      IsCleanTopSlab B₁ p [] ∧ IsCleanTopSlab B₁' p W ∧ EqOff B₁ B₁' {x | p' ≤ x.2.2} ∧
      B₁.toTangleB.IsLevelWord 0 B₁.width p l ∧ l.length = E₀.length + 2 + E₁.length ∧
      Biangle.ofSlabs false W = [⟨E₀.length, .returnLeft⟩] := by
  obtain ⟨hE', he, hleft, hright⟩ := hE.of_append_cons_cons
  have hm0 : m ≠ 0 := hm.ne
  obtain ⟨p, hζp, hpz⟩ : ∃ p, ζ < p ∧ p < z₀ + m := exists_between hz
  obtain ⟨p', hpp', hp'z⟩ : ∃ p', p < p' ∧ p' < z₀ + m := exists_between hpz
  obtain ⟨B₁, B₁', hiso, hiso', -, -, heq₁, hP, hP', hflat, hflat'⟩ :=
    exists_reframe_above hB hB' heq hζp
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by linarith
  have hζ1 : ζ < 1 := hζp.trans hp1
  -- the first tangle: legs
  obtain ⟨l, hlen, hl⟩ := hP.exists_isLevelWord hE ⟨hζp, hp1⟩
  have hclean : IsCleanTopSlab B₁ p [] :=
    hP.isCleanTopSlab_nil hE (by linarith) hζp hp1 hflat
  -- the second tangle: legs and a cap
  have hh' : B₁'.height = 1 := hP'.2.1
  have hcar : ∀ z ∈ Ioo ζ 1, ∀ᶠ z' in 𝓝 z, ∀ q : ℝ × ℝ × ℝ, q.2.2 = z' →
      (q ∈ B₁'.toTangleB.carrier ↔ q ∈ legs (E₀ ++ E₁) ∪ turn e₀ e₁ z₀ m) := fun z hz' => by
    filter_upwards [Ioo_mem_nhds hz'.1 hz'.2] with z' hz'' q hq
    exact hP'.2.2.1 q (by rw [hq]; exact hz''.1.le) (by rw [hq]; exact hz''.2.le)
  have hvert : B₁'.toTangleB.IsVerticalAt B₁'.height :=
    hP'.isVerticalAt (E := E₀ ++ E₁) hζ1 fun q hq =>
      mem_legs_union_turn_iff_of_neg _ e₀ e₁ hm0 (div_neg_of_pos_of_neg (by linarith) hm)
  have hbelow : ∀ z ∈ Icc p 1, z < z₀ → ∃ l', B₁'.toTangleB.IsLevelWord 0 B₁'.width z l' :=
    fun z hz' hzz₀ => by
      obtain ⟨l', -, hl'⟩ := exists_isLevelWord_of_legs_turn hm0 he.ne hE' hleft hright
        ⟨by linarith [hz'.1], by linarith⟩ (div_pos_of_neg_of_neg (by linarith) hm)
        (hcar z ⟨by linarith [hz'.1], by linarith⟩)
      exact ⟨l', hl'⟩
  have habove : ∀ z ∈ Icc p 1, z₀ < z → ∃ l', B₁'.toTangleB.IsLevelWord 0 B₁'.width z l' :=
    fun z hz' hzz₀ => by
      rcases eq_or_lt_of_le hz'.2 with h1 | h1
      · rw [h1, ← hh']
        exact hvert.exists_isLevelWord
      · obtain ⟨l', -, hl'⟩ := exists_isLevelWord_of_legs_turn_of_neg hm0 hE'
          (div_neg_of_pos_of_neg (by linarith) hm) (hcar z ⟨by linarith [hz'.1], h1⟩)
        exact ⟨l', hl'⟩
  obtain ⟨l₀, l₁, s, hl₀, -, hlayer⟩ := exists_isLayerAt_of_legs_turn hm0 he.ne hE' hleft hright
    ⟨by linarith, hz₀⟩ (by rw [hh']; linarith) (hcar z₀ ⟨by linarith, by linarith⟩)
  rw [if_pos hm] at hlayer
  have hclean' : IsCleanTopSlab B₁' p [⟨l₀, Gen.cap s, l₁⟩] := by
    refine ⟨hp0, by rw [hh']; exact hp1, hbelow p ⟨le_rfl, hp1.le⟩ (by linarith), hflat', hvert,
      [z₀], [[⟨l₀, Gen.cap s, l₁⟩]], List.pairwise_singleton _ _, ?_,
      List.Forall₂.cons (Or.inl ⟨by simp, _, hlayer, rfl⟩) List.Forall₂.nil, by simp,
      fun z hz' hzn => ⟨?_, by simp⟩⟩
    · intro z hz'
      rw [List.mem_singleton] at hz'
      rw [hz', hh']
      exact ⟨by linarith, by linarith⟩
    · rw [hh'] at hz'
      rw [List.mem_singleton] at hzn
      rcases lt_or_gt_of_ne hzn with h | h
      · exact hbelow z hz' h
      · exact habove z hz' h
  refine ⟨B₁, B₁', p, p', [⟨l₀, Gen.cap s, l₁⟩], l, hiso, hiso', hpp', hclean, hclean',
    heq₁.mono fun x hx => ?_, hl, ?_, ?_⟩
  · exact hp'z.le.trans hx.1
  · rw [hlen, List.length_append, List.length_cons, List.length_cons]
    ring
  · simp [Biangle.ofSlab, Biangle.ofGen, hl₀]

/-- **An exchange at the right wall, which is the top of the box.**  `B` is legs above the
level `ζ`, `B'` is the legs without the two at the places `E₀.length`, `E₀.length + 1` and a
cap between the lower parts of these two; off the two legs and the cap, above the feet of the
cap, the two are the same framed set.  Then, up to fixed-end isotopy, `B` is a tangle `L` and
`B'` is `L` with a cap on top. -/
theorem exists_isTopInsertion_cap {B : FramedTangleB a c} {B' : FramedTangleB a' c'}
    {E₀ E₁ : List (ℝ × ℝ)} {e₀ e₁ : ℝ × ℝ} {ζ z₀ m : ℝ}
    (hE : IsOrdered (E₀ ++ e₀ :: e₁ :: E₁)) (hζ : 1 / 9 ≤ ζ) (hm : m < 0) (hz : ζ < z₀ + m)
    (hz₀ : z₀ ≤ 8 / 9) (hB : IsPictureAbove ζ (legs (E₀ ++ e₀ :: e₁ :: E₁)) B)
    (hB' : IsPictureAbove ζ (legs (E₀ ++ E₁) ∪ turn e₀ e₁ z₀ m) B')
    (heq : EqOff B B' {p | z₀ + m ≤ p.2.2 ∧ (p ∈ legs [e₀, e₁] ∨ p ∈ turn e₀ e₁ z₀ m)}) :
    ∃ (aL cL : ℕ) (L : FramedTangleB aL cL) (B₁ : FramedTangleB a c)
      (B₁' : FramedTangleB a' c'),
      B.FixedEndIsotopic B₁ ∧ B'.FixedEndIsotopic B₁' ∧
      L.topWord.length = E₀.length + 2 + E₁.length ∧ IsTopInsertion false L [] B₁ ∧
      IsTopInsertion false L [⟨E₀.length, .returnLeft⟩] B₁' := by
  obtain ⟨B₁, B₁', p, p', W, l, hiso, hiso', hpp', hclean, hclean', heq₁, hl, hlen, hW⟩ :=
    exists_isCleanTopSlab_cap hE hζ hm hz hz₀ hB hB' heq
  obtain ⟨aL, cL, L, B₂, B₂', hiso₂, hiso₂', hL, hins, hins'⟩ :=
    exists_isTopInsertion_of_isCleanTopSlab false hclean hclean' hpp' heq₁ hl
  rw [hW] at hins'
  exact ⟨aL, cL, L, B₂, B₂', hiso.trans hiso₂, hiso'.trans hiso₂', hL.trans hlen, hins, hins'⟩

end Skein.Bigon
