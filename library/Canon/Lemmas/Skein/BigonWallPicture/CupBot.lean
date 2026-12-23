/-
The picture of an exchange of states at the left wall: a crossing and a cup under one tangle.
-/
import Canon.Lemmas.Skein.BigonWallCut
import Canon.Lemmas.Skein.BigonWallPicture.CrossLayer
import Canon.Lemmas.Skein.BigonWallPicture.LegLevels
import Canon.Lemmas.Skein.BigonWallPicture.Reframe
import Canon.Lemmas.Skein.BigonWallPicture.TurnLevels

/-!
# The exchange at the left wall in the box: a crossing and a cup at the bottom

At the left wall of the strip, which is the bottom of the box, the two legs of an exchange of
states cross once on their way to the bottom.  The picture `B` of the first two members of the
exchange is legs, of which these two cross; the picture `B'` of the third member is the other
legs and a cup between the upper parts of the two.  The main result,
`Skein.Bigon.exists_isBotInsertion_cup`, says that, up to fixed-end isotopy, `B` is a tangle `U`
on top of a crossing and `B'` is the same `U` on top of a cup.

Both pictures are reframed below a level `q` between the feet of the cup and the level of the
pictures; below `q` the first one reads one crossing and the second one reads one cup, and the
two are cut at this level.
-/

open Set Filter Skein Skein.KRel Autonomous.WordCat TangleB
open scoped Topology ContDiff

noncomputable section

namespace Skein.Bigon

variable {a c a' c' : ℕ}

/-! ### Reading a picture below a level -/

/-- Near a level strictly between the bottom and the level of a picture, the points of the
tangle are the points of the picture. -/
private theorem IsPictureBelow.eventually_mem_carrier_iff {B : FramedTangleB a c} {ζ : ℝ}
    {P : Set (ℝ × ℝ × ℝ)} (hB : IsPictureBelow ζ P B) {z : ℝ} (h0 : 0 < z) (hz : z < ζ) :
    ∀ᶠ z' in 𝓝 z, ∀ p : ℝ × ℝ × ℝ, p.2.2 = z' → (p ∈ B.toTangleB.carrier ↔ p ∈ P) := by
  filter_upwards [Ioo_mem_nhds h0 hz] with z' hz' p hp
  exact hB.2.2.1 p (hp ▸ hz'.1.le) (hp ▸ hz'.2.le)

/-- A framed tangle which reads one slab below a level `q`, with a flat framing up to `q` and
vertical near the bottom, has a clean bottom slab up to `q`. -/
theorem isCleanBotSlab_singleton {B : FramedTangleB a c} {q z₁ : ℝ}
    {s : Slab TangleB.RibbonCat.sig} (h0 : 0 < z₁) (hq : z₁ < q) (hqh : q < B.height)
    (hf : ∀ x ∈ B.framing, x.1.2.2 ≤ q → x.2 = (0, -1, 0))
    (hv : B.toTangleB.IsVerticalAt 0) (hs : B.toTangleB.IsLayerAt 0 B.width z₁ s)
    (hl : ∀ z ∈ Ioc (0 : ℝ) q, z ≠ z₁ → ∃ l, B.toTangleB.IsLevelWord 0 B.width z l) :
    IsCleanBotSlab B q [s] := by
  refine ⟨h0.trans hq, hqh, hl q ⟨h0.trans hq, le_rfl⟩ hq.ne', hf, hv, [z₁], [[s]],
    List.pairwise_singleton _ _, ?_, ?_, by simp, ?_⟩
  · intro z hz
    rw [List.mem_singleton] at hz
    exact hz ▸ ⟨h0, hq⟩
  · exact List.Forall₂.cons (Or.inl ⟨fun m hm => absurd hm (List.not_mem_nil), s, hs, rfl⟩)
      List.Forall₂.nil
  · intro z hz hne
    rw [List.mem_singleton] at hne
    refine ⟨?_, fun m hm => absurd hm (List.not_mem_nil)⟩
    rcases hz.1.eq_or_lt with h | h
    · exact h ▸ hv.exists_isLevelWord
    · exact hl z ⟨h, hz.2⟩ hne

/-! ### Legs and two more curves -/

/-- The legs over a list with two neighbours inserted are the legs over the list and the legs
over the two. -/
theorem legs_append_cons_cons (E₀ E₁ : List (ℝ × ℝ)) (e₀ e₁ : ℝ × ℝ) :
    legs (E₀ ++ e₀ :: e₁ :: E₁) = legs (E₀ ++ E₁) ∪ legs [e₀, e₁] := by
  rw [show e₀ :: e₁ :: E₁ = [e₀, e₁] ++ E₁ from rfl, legs_append E₀, legs_append [e₀, e₁],
    legs_append E₀ E₁, union_assoc, union_comm (legs E₁)]

/-- **A level of legs and two more curves.**  If near the level `z` the tangle is legs and a
set `K`, whose points at the level `z` are the points of two curves over the height, over
different points of the plane, on the right of the legs over `E₀` and on the left of the legs
over `E₁`, then the level is regular and reads a word with two more letters than legs. -/
theorem exists_isLevelWord_of_legs_pair {T : TangleB a c} {E₀ E₁ : List (ℝ × ℝ)}
    {K : Set (ℝ × ℝ × ℝ)} {γ γ' : ℝ → ℝ × ℝ × ℝ} {z : ℝ} (hE : IsOrdered (E₀ ++ E₁))
    (hcar : ∀ᶠ z' in 𝓝 z, ∀ p : ℝ × ℝ × ℝ, p.2.2 = z' →
      (p ∈ T.carrier ↔ p ∈ legs (E₀ ++ E₁) ∪ K))
    (hd : DifferentiableAt ℝ γ z) (hd' : DifferentiableAt ℝ γ' z)
    (hγz : ∀ᶠ z' in 𝓝 z, (γ z').2.2 = z') (hγz' : ∀ᶠ z' in 𝓝 z, (γ' z').2.2 = z')
    (hK : ∀ᶠ z' in 𝓝 z, γ z' ∈ K) (hK' : ∀ᶠ z' in 𝓝 z, γ' z' ∈ K)
    (hKz : ∀ p ∈ K, p.2.2 = z → p = γ z ∨ p = γ' z) (hne : (γ z).1 ≠ (γ' z).1)
    (hl : ∀ e ∈ E₀, (legPt e z).1 < (γ z).1 ∧ (legPt e z).1 < (γ' z).1)
    (hr : ∀ e ∈ E₁, (γ z).1 < (legPt e z).1 ∧ (γ' z).1 < (legPt e z).1) :
    ∃ l, l.length = E₀.length + 2 + E₁.length ∧ T.IsLevelWord 0 T.width z l := by
  rcases hne.lt_or_gt with h | h
  · refine exists_isLevelWord_of_legs_mid (mid := [γ, γ']) hE hcar ?_ ?_ ?_ ?_
      (List.pairwise_pair.2 h) ?_ ?_
    · intro γ₀ hγ₀
      rcases List.mem_pair.1 hγ₀ with rfl | rfl <;> assumption
    · intro γ₀ hγ₀
      rcases List.mem_pair.1 hγ₀ with rfl | rfl <;> assumption
    · intro γ₀ hγ₀
      rcases List.mem_pair.1 hγ₀ with rfl | rfl <;> assumption
    · intro p hp hpz
      rcases hKz p hp hpz with h' | h'
      · exact ⟨γ, List.mem_pair.2 (Or.inl rfl), h'⟩
      · exact ⟨γ', List.mem_pair.2 (Or.inr rfl), h'⟩
    · intro e he γ₀ hγ₀
      rcases List.mem_pair.1 hγ₀ with rfl | rfl
      · exact (hl e he).1
      · exact (hl e he).2
    · intro e he γ₀ hγ₀
      rcases List.mem_pair.1 hγ₀ with rfl | rfl
      · exact (hr e he).1
      · exact (hr e he).2
  · refine exists_isLevelWord_of_legs_mid (mid := [γ', γ]) hE hcar ?_ ?_ ?_ ?_
      (List.pairwise_pair.2 h) ?_ ?_
    · intro γ₀ hγ₀
      rcases List.mem_pair.1 hγ₀ with rfl | rfl <;> assumption
    · intro γ₀ hγ₀
      rcases List.mem_pair.1 hγ₀ with rfl | rfl <;> assumption
    · intro γ₀ hγ₀
      rcases List.mem_pair.1 hγ₀ with rfl | rfl <;> assumption
    · intro p hp hpz
      rcases hKz p hp hpz with h' | h'
      · exact ⟨γ, List.mem_pair.2 (Or.inr rfl), h'⟩
      · exact ⟨γ', List.mem_pair.2 (Or.inl rfl), h'⟩
    · intro e he γ₀ hγ₀
      rcases List.mem_pair.1 hγ₀ with rfl | rfl
      · exact (hl e he).2
      · exact (hl e he).1
    · intro e he γ₀ hγ₀
      rcases List.mem_pair.1 hγ₀ with rfl | rfl
      · exact (hr e he).2
      · exact (hr e he).1

/-! ### The picture with the two crossed legs -/

section Crossed

variable {B : FramedTangleB a c} {E₀ E₁ : List (ℝ × ℝ)} {e₀ e₁ : ℝ × ℝ} {ζ : ℝ}

/-- **The regular levels of the crossed legs.**  A level of the picture of legs with two crossed
neighbours at which the two crossed legs lie over different points of the plane is regular, and
reads a word with one letter for each leg. -/
theorem exists_isLevelWord_of_crossed
    (hE : IsOrdered (E₀ ++ (e₁.1, e₀.2) :: (e₀.1, e₁.2) :: E₁))
    (hB : IsPictureBelow ζ (legs (E₀ ++ e₀ :: e₁ :: E₁)) B) {z : ℝ} (h0 : 0 < z) (hz : z < ζ)
    (hne : (legPt e₀ z).1 ≠ (legPt e₁ z).1) :
    ∃ l, l.length = E₀.length + 2 + E₁.length ∧ B.toTangleB.IsLevelWord 0 B.width z l := by
  have hcar := hB.eventually_mem_carrier_iff h0 hz
  rw [legs_append_cons_cons] at hcar
  obtain ⟨hl, hr⟩ := hE.legPt_fst_lt_crossed z
  refine exists_isLevelWord_of_legs_pair (γ := legPt e₀) (γ' := legPt e₁) hE.of_crossed.1 hcar
    (hasDerivAt_legPt e₀ z).differentiableAt (hasDerivAt_legPt e₁ z).differentiableAt
    (Eventually.of_forall (legPt_snd_snd e₀)) (Eventually.of_forall (legPt_snd_snd e₁))
    (Eventually.of_forall fun z' => legPt_mem_legs (List.mem_pair.2 (Or.inl rfl)) z')
    (Eventually.of_forall fun z' => legPt_mem_legs (List.mem_pair.2 (Or.inr rfl)) z')
    ?_ hne hl hr
  intro p hp hpz
  obtain ⟨e, he, rfl⟩ := (mem_legs_iff_of_level hpz).1 hp
  rcases List.mem_pair.1 he with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

end Crossed

/-! ### The exchange at the bottom of the box -/

/-- **The exchange at the left wall, the bottom of the box.**  `B` is legs below the
level `ζ`, the two at the places `E₀.length`, `E₀.length + 1` crossing once; `B'` is the legs
without these two and a cup between their upper parts.  Then, up to fixed-end isotopy, `B` is a
tangle `U` on top of a crossing and `B'` is `U` on top of a cup. -/
theorem exists_isBotInsertion_cup {B : FramedTangleB a c} {B' : FramedTangleB a' c'}
    {E₀ E₁ : List (ℝ × ℝ)} {e₀ e₁ : ℝ × ℝ} {ζ z₀ m : ℝ}
    (hE : IsOrdered (E₀ ++ (e₁.1, e₀.2) :: (e₀.1, e₁.2) :: E₁)) (he : e₁.1 < e₀.1)
    (hζ : ζ ≤ 8 / 9) (hm : 0 < m) (hz : z₀ + m < ζ) (hz₀ : 1 / 9 ≤ z₀)
    (hB : IsPictureBelow ζ (legs (E₀ ++ e₀ :: e₁ :: E₁)) B)
    (hB' : IsPictureBelow ζ (legs (E₀ ++ E₁) ∪ turn e₀ e₁ z₀ m) B')
    (heq : EqOff B B' {p | p.2.2 ≤ z₀ + m ∧ (p ∈ legs [e₀, e₁] ∨ p ∈ turn e₀ e₁ z₀ m)}) :
    ∃ (aU cU : ℕ) (U : FramedTangleB aU cU) (B₁ : FramedTangleB a c)
      (B₁' : FramedTangleB a' c'),
      B.FixedEndIsotopic B₁ ∧ B'.FixedEndIsotopic B₁' ∧
      U.botWord.length = E₀.length + 2 + E₁.length ∧
      IsBotInsertion false U [⟨E₀.length, .cross⟩] B₁ ∧
      IsBotInsertion false U [⟨E₀.length, .returnRight⟩] B₁' := by
  obtain ⟨hE', -, he₂, hE₀, hE₁⟩ := hE.of_crossed
  obtain ⟨zc, hzc, hx, hbelow, habove, hy, hs⟩ := exists_crossLevel he he₂
  -- the level of the cut and the level above which the pictures agree
  obtain ⟨q', q, h1, h2, h3⟩ : ∃ q' q : ℝ, z₀ + m < q' ∧ q' < q ∧ q < ζ :=
    ⟨z₀ + m + (ζ - (z₀ + m)) / 3, z₀ + m + 2 * (ζ - (z₀ + m)) / 3, by linarith, by linarith,
      by linarith⟩
  have hζ0 : 0 < ζ := by linarith
  have hzcq : zc < q := by linarith [hzc.2]
  obtain ⟨B₁, B₁', hi, hi', -, -, heq₁, hP, hP', hf, hf'⟩ := exists_reframe_below hB hB' heq h3
  -- the picture with the crossing
  have hlev : ∀ z ∈ Ioc (0 : ℝ) q, z ≠ zc → ∃ l, l.length = E₀.length + 2 + E₁.length ∧
      B₁.toTangleB.IsLevelWord 0 B₁.width z l := by
    intro z hz hne
    refine exists_isLevelWord_of_crossed hE hP hz.1 (hz.2.trans_lt h3) ?_
    rcases hne.lt_or_gt with h | h
    · exact (hbelow z h).ne
    · exact (habove z h (by linarith [hz.2])).ne'
  have hcar := hP.eventually_mem_carrier_iff (lt_trans (by norm_num) hzc.1) (hzcq.trans h3)
  rw [legs_append_cons_cons] at hcar
  obtain ⟨L, R, s, t, hL, -, hlayer⟩ := exists_isLayerAt_cross (T := B₁.toTangleB)
    (K := legs [e₀, e₁]) hE hP.1 hcar
    (Eventually.of_forall fun z' p hp => by rw [mem_legs_iff_of_level hp]; simp) hx hy hs
  have hh : B₁.height = 1 := hP.2.1
  have hh' : B₁'.height = 1 := hP'.2.1
  have hclean : IsCleanBotSlab B₁ q [⟨L, .box (false, s, t), R⟩] :=
    isCleanBotSlab_singleton (lt_trans (by norm_num) hzc.1) hzcq (by rw [hh]; linarith) hf
      (hP.isVerticalAt hζ0 fun p _ => Iff.rfl) hlayer
      fun z hz hne => (hlev z hz hne).imp fun l h => h.2
  -- the picture with the cup
  have hzI : z₀ ∈ Icc (1 / 9 : ℝ) (8 / 9) := ⟨hz₀, by linarith⟩
  have hleft : ∀ e ∈ E₀, e.1 < min e₀.1 e₁.1 := fun e h => by
    rw [min_eq_right he.le]
    exact (hE₀ e h).1
  have hright : ∀ e ∈ E₁, max e₀.1 e₁.1 < e.1 := fun e h => by
    rw [max_eq_left he.le]
    exact (hE₁ e h).1
  obtain ⟨L', R', s', hL', -, hlayer'⟩ := exists_isLayerAt_of_legs_turn (T := B₁'.toTangleB)
    hm.ne' he.ne' hE' hleft hright hzI (by rw [show B₁'.toTangleB.height = 1 from hh']; linarith)
    (hP'.eventually_mem_carrier_iff (by linarith) (by linarith))
  rw [if_neg (not_lt.2 hm.le)] at hlayer'
  have hclean' : IsCleanBotSlab B₁' q [⟨L', .cup s', R'⟩] := by
    refine isCleanBotSlab_singleton (by linarith) (by linarith) (by rw [hh']; linarith) hf'
      (hP'.isVerticalAt (E := E₀ ++ E₁) hζ0 fun p hp =>
        mem_legs_union_turn_iff_of_neg (E₀ ++ E₁) e₀ e₁ hm.ne'
          (div_neg_of_neg_of_pos (by linarith) hm)) hlayer' fun z hz hne => ?_
    have hcar := hP'.eventually_mem_carrier_iff hz.1 (hz.2.trans_lt h3)
    rcases hne.lt_or_gt with h | h
    · obtain ⟨l, -, hl⟩ := exists_isLevelWord_of_legs_turn_of_neg hm.ne' hE'
        (div_neg_of_neg_of_pos (sub_neg.2 h) hm) hcar
      exact ⟨l, hl⟩
    · obtain ⟨l, -, hl⟩ := exists_isLevelWord_of_legs_turn hm.ne' he.ne' hE' hleft hright
        ⟨hz₀.trans h.le, by linarith [hz.2]⟩ (div_pos (sub_pos.2 h) hm) hcar
      exact ⟨l, hl⟩
  -- the cut at the level `q`
  obtain ⟨l, hl, hlw⟩ := hlev q ⟨by linarith, le_rfl⟩ hzcq.ne'
  obtain ⟨aU, cU, U, T₀, T₁, hj, hj', hU, hins, hins'⟩ :=
    exists_isBotInsertion_of_isCleanBotSlab false hclean hclean' h2
      ⟨heq₁.1, heq₁.2.1, fun x hx => heq₁.2.2 x fun hK => hx (hK.1.trans h1.le)⟩ hlw
  refine ⟨aU, cU, U, T₀, T₁, hi.trans hj, hi'.trans hj', hU.trans hl, ?_, ?_⟩
  · have hw : Biangle.ofSlabs false [(⟨L, .box (false, s, t), R⟩ : Slab TangleB.RibbonCat.sig)] =
        [⟨E₀.length, .cross⟩] := by
      simp [Biangle.ofSlabs, Biangle.ofSlab, Biangle.ofGen, hL]
    rwa [hw] at hins
  · have hw : Biangle.ofSlabs false [(⟨L', .cup s', R'⟩ : Slab TangleB.RibbonCat.sig)] =
        [⟨E₀.length, .returnRight⟩] := by
      simp [Biangle.ofSlabs, Biangle.ofSlab, Biangle.ofGen, hL']
    rwa [hw] at hins'

end Skein.Bigon
