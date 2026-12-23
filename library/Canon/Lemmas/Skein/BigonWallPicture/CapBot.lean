/-
The picture of a trivial arc at the bottom of the box: a cap whose two legs cross once.
-/
import Canon.Lemmas.Skein.BigonWallCut
import Canon.Lemmas.Skein.BigonWallPicture.CrossLayer
import Canon.Lemmas.Skein.BigonWallPicture.LegLevels
import Canon.Lemmas.Skein.BigonWallPicture.Reframe
import Canon.Lemmas.Skein.BigonWallPicture.TurnLevels

/-!
# A cap with crossed legs at the bottom of the box

At the left wall of the strip, which goes to the bottom of the box, the lower end `e₀` of a
trivial arc has the larger second coordinate.  In the box the arc is a cap
(`Skein.Bigon.turn e₀ e₁ z₀ m` with `m < 0`) whose two legs, down to the bottom, cross once in
the zone `1/18 < z < 1/9`.  This file reads the picture: after one reframing, the framed tangle
with the cap and the framed tangle without it have clean bottom slabs which read a crossing
below a cap, and nothing (`Skein.Bigon.exists_isCleanBotSlab_cap`).  The parallel cut at the
bottom then makes the tangle without the cap a tangle `U`, and the one with the cap `U` on top
of a crossing below a cap (`Skein.Bigon.exists_isBotInsertion_cap`).

The levels of the picture with the cap, from the bottom: the bottom level, where the tangle is
vertical; regular levels with the leg over `e₀` on the left of the leg over `e₁`; the crossing
level; regular levels with the two branches of the turn in the other order; the level of the
tip of the cap; regular levels of the other legs.
-/

open Set Filter Skein Autonomous.WordCat TangleB
open scoped Topology

noncomputable section

namespace Skein.Bigon

variable {a c a' c' : ℕ}

/-- Near a level strictly inside the zone of a picture below a level, the tangle is the
picture. -/
theorem IsPictureBelow.eventually_mem_carrier_iff {B : FramedTangleB a c} {ζ : ℝ}
    {P : Set (ℝ × ℝ × ℝ)} (hB : IsPictureBelow ζ P B) {z : ℝ} (h0 : 0 < z) (hz : z < ζ) :
    ∀ᶠ z' in 𝓝 z, ∀ p : ℝ × ℝ × ℝ, p.2.2 = z' → (p ∈ B.toTangleB.carrier ↔ p ∈ P) := by
  filter_upwards [Ioo_mem_nhds h0 hz] with z' hz' p hp
  exact hB.2.2.1 p (by rw [hp]; exact hz'.1.le) (by rw [hp]; exact hz'.2.le)

/-- Beyond its feet a turn is its two legs. -/
theorem mem_turn_iff_of_one_le (e₀ e₁ : ℝ × ℝ) {z₀ m : ℝ} (hm : m ≠ 0) {p : ℝ × ℝ × ℝ}
    (h : 1 ≤ (p.2.2 - z₀) / m) :
    p ∈ turn e₀ e₁ z₀ m ↔ p = legPt e₀ p.2.2 ∨ p = legPt e₁ p.2.2 := by
  rw [mem_turn_iff_turnBranch e₀ e₁ hm]
  constructor
  · rintro ⟨-, b, hb⟩
    cases b
    · rw [turnBranch_false_of_one_le e₀ e₁ hm h] at hb
      exact Or.inl hb
    · rw [turnBranch_true_of_one_le e₀ e₁ hm h] at hb
      exact Or.inr hb
  · rintro (hp | hp)
    · exact ⟨zero_le_one.trans h, false, by rwa [turnBranch_false_of_one_le e₀ e₁ hm h]⟩
    · exact ⟨zero_le_one.trans h, true, by rwa [turnBranch_true_of_one_le e₀ e₁ hm h]⟩

/-- The points of a cap are not above its tip. -/
theorem snd_snd_le_of_mem_turn {e₀ e₁ : ℝ × ℝ} {z₀ m : ℝ} (hm : m < 0) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ turn e₀ e₁ z₀ m) : p.2.2 ≤ z₀ := by
  obtain ⟨τ, rfl⟩ := hp
  rw [turnPt_height]
  nlinarith [sq_nonneg τ]

/-- **A regular level of legs and a turn, where the turn has two points.**  Near the level
`z`, on the side of the tip of the turn where it has two branches, the tangle is the legs over
`E₀ ++ E₁` and the turn; at the level `z` the branch `b` is on the left of the other one, and
both are on the right of the legs over `E₀` and on the left of those over `E₁`.  Then the level
is regular, with two more strands than legs.  (No condition on the zone of the level: the two
branches may be legs which have crossed.) -/
theorem exists_isLevelWord_turnBranch {T : TangleB a c} {E₀ E₁ : List (ℝ × ℝ)} {e₀ e₁ : ℝ × ℝ}
    {z₀ m z : ℝ} (b : Bool) (hE : IsOrdered (E₀ ++ E₁)) (hm : m ≠ 0) (hz : 0 < (z - z₀) / m)
    (hcar : ∀ᶠ z' in 𝓝 z, ∀ p : ℝ × ℝ × ℝ, p.2.2 = z' →
      (p ∈ T.carrier ↔ p ∈ legs (E₀ ++ E₁) ∪ turn e₀ e₁ z₀ m))
    (hord : (turnBranch e₀ e₁ z₀ m b z).1 < (turnBranch e₀ e₁ z₀ m (!b) z).1)
    (hl : ∀ e ∈ E₀, ∀ b', (legPt e z).1 < (turnBranch e₀ e₁ z₀ m b' z).1)
    (hr : ∀ e ∈ E₁, ∀ b', (turnBranch e₀ e₁ z₀ m b' z).1 < (legPt e z).1) :
    ∃ l, l.length = E₀.length + 2 + E₁.length ∧ T.IsLevelWord 0 T.width z l := by
  have hev : ∀ᶠ z' in 𝓝 z, 0 ≤ (z' - z₀) / m := by
    have hc : ContinuousAt (fun z' : ℝ => (z' - z₀) / m) z := by fun_prop
    exact (hc.eventually (lt_mem_nhds hz)).mono fun z' h => h.le
  have hmid : ∀ γ ∈ [turnBranch e₀ e₁ z₀ m b, turnBranch e₀ e₁ z₀ m (!b)],
      ∃ b', γ = turnBranch e₀ e₁ z₀ m b' := by
    intro γ hγ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
    rcases hγ with rfl | rfl
    · exact ⟨b, rfl⟩
    · exact ⟨!b, rfl⟩
  refine exists_isLevelWord_of_legs_mid
    (mid := [turnBranch e₀ e₁ z₀ m b, turnBranch e₀ e₁ z₀ m (!b)]) hE hcar ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro γ hγ
    obtain ⟨b', rfl⟩ := hmid γ hγ
    exact differentiableAt_turnBranch e₀ e₁ b' hz
  · intro γ hγ
    obtain ⟨b', rfl⟩ := hmid γ hγ
    exact hev.mono fun z' h => turnBranch_height e₀ e₁ b' hm h
  · intro γ hγ
    obtain ⟨b', rfl⟩ := hmid γ hγ
    exact Eventually.of_forall fun z' => turnBranch_mem_turn e₀ e₁ z₀ m b' z'
  · intro p hp hpz
    obtain ⟨-, b', hb'⟩ := (mem_turn_iff_turnBranch e₀ e₁ hm).1 hp
    rw [hpz] at hb'
    by_cases hbb : b' = b
    · exact ⟨_, List.mem_cons_self, hbb ▸ hb'⟩
    · have hb'' : b' = !b := by
        cases b <;> cases b' <;> simp_all
      exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hb'' ▸ hb'⟩
  · exact List.pairwise_pair.2 hord
  · intro e he γ hγ
    obtain ⟨b', rfl⟩ := hmid γ hγ
    exact hl e he b'
  · intro e he γ hγ
    obtain ⟨b', rfl⟩ := hmid γ hγ
    exact hr e he b'

/-- At the levels below the tip of a cap between two crossed legs, its two branches are on the
right of the legs over the points before the two, and on the left of the legs over the points
after them. -/
theorem turnBranch_fst_crossed {E₀ E₁ : List (ℝ × ℝ)} {e₀ e₁ : ℝ × ℝ} {z₀ m : ℝ}
    (hE : IsOrdered (E₀ ++ (e₁.1, e₀.2) :: (e₀.1, e₁.2) :: E₁)) (hm : m < 0)
    (hzm : 1 / 9 ≤ z₀ + m) (hz₀ : z₀ ≤ 8 / 9) {z : ℝ} (hz : z < z₀) (b : Bool) :
    (∀ e ∈ E₀, (legPt e z).1 < (turnBranch e₀ e₁ z₀ m b z).1) ∧
      ∀ e ∈ E₁, (turnBranch e₀ e₁ z₀ m b z).1 < (legPt e z).1 := by
  obtain ⟨-, h₁, h₂, hl, hr⟩ := hE.of_crossed
  by_cases hz' : z ≤ z₀ + m
  · have h1 : 1 ≤ (z - z₀) / m := (le_div_iff_of_neg hm).2 (by linarith)
    obtain ⟨hl', hr'⟩ := hE.legPt_fst_lt_crossed z
    cases b
    · rw [turnBranch_false_of_one_le e₀ e₁ hm.ne h1]
      exact ⟨fun e he => (hl' e he).1, fun e he => (hr' e he).1⟩
    · rw [turnBranch_true_of_one_le e₀ e₁ hm.ne h1]
      exact ⟨fun e he => (hl' e he).2, fun e he => (hr' e he).2⟩
  · have hzI : z ∈ Icc (1 / 9 : ℝ) (8 / 9) := ⟨by linarith, by linarith⟩
    have hu := turnBranch_fst_mem_uIcc e₀ e₁ b hm.ne
      (div_nonneg_of_nonpos (show z - z₀ ≤ 0 by linarith) hm.le) (boxCut_of_mem hzI)
    rw [uIcc_of_ge (strictMono_boxSigmoid h₁).le] at hu
    refine ⟨fun e he => ?_, fun e he => ?_⟩
    · rw [legPt_of_mem hzI]
      exact (strictMono_boxSigmoid (hl e he).1).trans_le hu.1
    · rw [legPt_of_mem hzI]
      exact hu.2.trans_lt (strictMono_boxSigmoid (hr e he).1)

/-- **The reading of a trivial arc at the left wall, the bottom of the box.**  At
the left wall the lower end `e₀` of the arc has the larger second coordinate: the list is in
order after the exchange of the second coordinates of `e₀` and `e₁`.  `B` is legs below the
level `ζ`, `B'` is the same legs and a cap whose two legs, down to the bottom, cross once on
their way.  After one reframing the two tangles have clean bottom slabs up to a level `q`
above the tip of the cap, which read nothing, and a crossing below a cap at the place
`E₀.length`; above a level `q' < q` they are the same framed set.  (The crossing is
`TangleB.IsCross` with `p = false`: its first branch, the leg over `e₀`, is the farther
one.) -/
theorem exists_isCleanBotSlab_cap {B : FramedTangleB a c} {B' : FramedTangleB a' c'}
    {E₀ E₁ : List (ℝ × ℝ)} {e₀ e₁ : ℝ × ℝ} {ζ z₀ m : ℝ}
    (hE : IsOrdered (E₀ ++ (e₁.1, e₀.2) :: (e₀.1, e₁.2) :: E₁))
    (hζ : ζ ≤ 8 / 9) (hz : z₀ < ζ) (hm : m < 0) (hzm : 1 / 9 ≤ z₀ + m)
    (hB : IsPictureBelow ζ (legs (E₀ ++ E₁)) B)
    (hB' : IsPictureBelow ζ (legs (E₀ ++ E₁) ∪ turn e₀ e₁ z₀ m) B')
    (heq : EqOff B B' (turn e₀ e₁ z₀ m)) :
    ∃ (B₁ : FramedTangleB a c) (B₁' : FramedTangleB a' c') (q q' : ℝ)
      (W₁ : List (Slab TangleB.RibbonCat.sig)) (l : List Bool),
      B.FixedEndIsotopic B₁ ∧ B'.FixedEndIsotopic B₁' ∧ q' < q ∧
      IsCleanBotSlab B₁ q [] ∧ IsCleanBotSlab B₁' q W₁ ∧ EqOff B₁ B₁' {x | x.2.2 ≤ q'} ∧
      B₁.toTangleB.IsLevelWord 0 B₁.width q l ∧ l.length = E₀.length + E₁.length ∧
      Biangle.ofSlabs false W₁ = [⟨E₀.length, .cross⟩, ⟨E₀.length, .returnLeft⟩] := by
  obtain ⟨hE', h₁, h₂, hlE, hrE⟩ := hE.of_crossed
  obtain ⟨zc, hzc, hx, hlo, hhi, hy, hs⟩ := exists_crossLevel h₁ h₂
  obtain ⟨q, hq0, hqζ⟩ := exists_between hz
  obtain ⟨B₁, B₁', hiso, hiso', -, -, heq₁, hP, hP', hfl, hfl'⟩ :=
    exists_reframe_below hB hB' heq hqζ
  have hz₀ : z₀ ≤ 8 / 9 := hz.le.trans hζ
  -- the side of `B`
  obtain ⟨l, hl_len, hl⟩ := hP.exists_isLevelWord hE' (z := q) ⟨by linarith, hqζ⟩
  have hclean : IsCleanBotSlab B₁ q [] :=
    hP.isCleanBotSlab_nil hE' (by linarith) (by linarith) hqζ hfl
  -- the side of `B'`
  have hcar : ∀ z, 0 < z → z < ζ → ∀ᶠ z' in 𝓝 z, ∀ p : ℝ × ℝ × ℝ, p.2.2 = z' →
      (p ∈ B₁'.toTangleB.carrier ↔ p ∈ legs (E₀ ++ E₁) ∪ turn e₀ e₁ z₀ m) :=
    fun z h0 hz => hP'.eventually_mem_carrier_iff h0 hz
  have hv' : B₁'.toTangleB.IsVerticalAt 0 :=
    hP'.isVerticalAt (E := E₀ ++ e₀ :: e₁ :: E₁) (by linarith) fun p hp =>
      mem_legs_union_turn_iff_of_one_le E₀ E₁ e₀ e₁ hm.ne
        ((le_div_iff_of_neg hm).2 (by linarith))
  -- the regular levels below the tip, off the crossing
  have hreg : ∀ z, 0 < z → z < z₀ → z ≠ zc →
      ∃ l, B₁'.toTangleB.IsLevelWord 0 B₁'.toTangleB.width z l := by
    intro z h0 hzz hne
    have hpos : 0 < (z - z₀) / m := div_pos_of_neg_of_neg (by linarith) hm
    have hlr := turnBranch_fst_crossed hE hm hzm hz₀ hzz
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : 1 ≤ (z - z₀) / m := (le_div_iff_of_neg hm).2 (by linarith [hzc.2])
      obtain ⟨l, -, hl⟩ := exists_isLevelWord_turnBranch (T := B₁'.toTangleB) false hE' hm.ne
        hpos (hcar z h0 (hzz.trans hz))
        (by
          rw [turnBranch_false_of_one_le e₀ e₁ hm.ne h1, Bool.not_false,
            turnBranch_true_of_one_le e₀ e₁ hm.ne h1]
          exact hlo z hlt)
        (fun e he b' => (hlr b').1 e he) (fun e he b' => (hlr b').2 e he)
      exact ⟨l, hl⟩
    · have hord : (turnBranch e₀ e₁ z₀ m true z).1 < (turnBranch e₀ e₁ z₀ m (!true) z).1 := by
        rw [Bool.not_true]
        by_cases hz' : z ≤ z₀ + m
        · have h1 : 1 ≤ (z - z₀) / m := (le_div_iff_of_neg hm).2 (by linarith)
          rw [turnBranch_false_of_one_le e₀ e₁ hm.ne h1,
            turnBranch_true_of_one_le e₀ e₁ hm.ne h1]
          exact hhi z hgt (by linarith)
        · exact turnBranch_fst_lt_of_gt hm.ne h₁ hpos
            (boxCut_of_mem ⟨by linarith, by linarith⟩)
      obtain ⟨l, -, hl⟩ := exists_isLevelWord_turnBranch (T := B₁'.toTangleB) true hE' hm.ne
        hpos (hcar z h0 (hzz.trans hz)) hord
        (fun e he b' => (hlr b').1 e he) (fun e he b' => (hlr b').2 e he)
      exact ⟨l, hl⟩
  -- the levels above the tip
  have habove : ∀ z, z₀ < z → z < ζ →
      ∃ l, B₁'.toTangleB.IsLevelWord 0 B₁'.toTangleB.width z l := by
    intro z hz1 hz2
    obtain ⟨l, -, hl⟩ := exists_isLevelWord_of_legs_turn_of_neg (T := B₁'.toTangleB) hm.ne hE'
      (div_neg_of_pos_of_neg (sub_pos.2 hz1) hm) (hcar z (by linarith) hz2)
    exact ⟨l, hl⟩
  -- the layer of the crossing
  obtain ⟨Lc, Rc, sc, tc, hLc, -, hlayc⟩ := exists_isLayerAt_cross (T := B₁'.toTangleB)
    (K := turn e₀ e₁ z₀ m) hE hP'.1 (hcar zc (by linarith [hzc.1]) (by linarith [hzc.2]))
    (by
      filter_upwards [Iio_mem_nhds (show zc < z₀ + m by linarith [hzc.2])] with z' hz' p hp
      have h1 : 1 ≤ (p.2.2 - z₀) / m :=
        (le_div_iff_of_neg hm).2 (by rw [hp]; linarith [mem_Iio.1 hz'])
      rw [mem_turn_iff_of_one_le e₀ e₁ hm.ne h1, hp]) hx hy hs
  -- the layer of the tip
  obtain ⟨Lt, Rt, st, hLt, -, hlayt⟩ := exists_isLayerAt_of_legs_turn (T := B₁'.toTangleB)
    hm.ne h₁.ne' hE' (fun e he => lt_min ((hlE e he).1.trans h₁) (hlE e he).1)
    (fun e he => max_lt (hrE e he).1 (h₁.trans (hrE e he).1))
    (show z₀ ∈ Icc (1 / 9 : ℝ) (8 / 9) from ⟨by linarith, hz₀⟩)
    (by rw [show B₁'.toTangleB.height = 1 from hP'.2.1]; linarith)
    (hcar z₀ (by linarith) hz)
  rw [if_pos hm] at hlayt
  refine ⟨B₁, B₁', q, z₀, [⟨Lc, .box (false, sc, tc), Rc⟩, ⟨Lt, .cap st, Rt⟩], l, hiso, hiso',
    hq0, hclean, ?_, ?_, hl, by rw [hl_len, List.length_append], ?_⟩
  · refine ⟨by linarith, by rw [show B₁'.height = 1 from hP'.2.1]; linarith,
      habove q hq0 hqζ, hfl', hv', ?_⟩
    refine ⟨[zc, z₀], [[_], [_]], List.pairwise_pair.2 (by linarith [hzc.2]), ?_,
      List.Forall₂.cons (Or.inl ⟨by simp, _, hlayc, rfl⟩)
        (List.Forall₂.cons (Or.inl ⟨by simp, _, hlayt, rfl⟩) List.Forall₂.nil), rfl,
      fun z hz hzs => ⟨?_, by simp⟩⟩
    · intro z hz
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact ⟨by linarith [hzc.1], by linarith [hzc.2]⟩
      · exact ⟨by linarith, hq0⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hzs
      rcases eq_or_lt_of_le hz.1 with h0 | h0
      · rw [← h0]
        exact hv'.exists_isLevelWord
      · rcases lt_or_gt_of_ne hzs.2 with h | h
        · exact hreg z h0 h hzs.1
        · exact habove z h (hz.2.trans_lt hqζ)
  · exact ⟨heq₁.1, heq₁.2.1, fun x hx => heq₁.2.2 x fun hx' =>
      hx (snd_snd_le_of_mem_turn hm hx')⟩
  · simp [Biangle.ofSlabs, Biangle.ofSlab, Biangle.ofGen, hLc, hLt]

/-- **A trivial arc at the left wall, which is the bottom of the box.**  At the left wall the
lower end `e₀` of the arc has the larger second coordinate: the list is in order after the
exchange of the second coordinates of `e₀` and `e₁`.  `B` is legs below the level `ζ`, `B'` is
the same legs and a cap whose two legs, down to the bottom, cross once on their way.  Then, up
to fixed-end isotopy, `B` is a tangle `U` and `B'` is `U` on top of a crossing below a cap. -/
theorem exists_isBotInsertion_cap {B : FramedTangleB a c} {B' : FramedTangleB a' c'}
    {E₀ E₁ : List (ℝ × ℝ)} {e₀ e₁ : ℝ × ℝ} {ζ z₀ m : ℝ}
    (hE : IsOrdered (E₀ ++ (e₁.1, e₀.2) :: (e₀.1, e₁.2) :: E₁))
    (hζ : ζ ≤ 8 / 9) (hz : z₀ < ζ) (hm : m < 0) (hzm : 1 / 9 ≤ z₀ + m)
    (hB : IsPictureBelow ζ (legs (E₀ ++ E₁)) B)
    (hB' : IsPictureBelow ζ (legs (E₀ ++ E₁) ∪ turn e₀ e₁ z₀ m) B')
    (heq : EqOff B B' (turn e₀ e₁ z₀ m)) :
    ∃ (aU cU : ℕ) (U : FramedTangleB aU cU) (B₁ : FramedTangleB a c)
      (B₁' : FramedTangleB a' c'),
      B.FixedEndIsotopic B₁ ∧ B'.FixedEndIsotopic B₁' ∧
      U.botWord.length = E₀.length + E₁.length ∧ IsBotInsertion false U [] B₁ ∧
      IsBotInsertion false U [⟨E₀.length, .cross⟩, ⟨E₀.length, .returnLeft⟩] B₁' := by
  obtain ⟨B₁, B₁', q, q', W₁, l, hiso, hiso', hq, h₀, h₁, e, hl, hlen, hW⟩ :=
    exists_isCleanBotSlab_cap hE hζ hz hm hzm hB hB' heq
  obtain ⟨aU, cU, U, B₂, B₂', hi₀, hi₁, hU, hins₀, hins₁⟩ :=
    exists_isBotInsertion_of_isCleanBotSlab false h₀ h₁ hq e hl
  rw [hW] at hins₁
  exact ⟨aU, cU, U, B₂, B₂', hiso.trans hi₀, hiso'.trans hi₁, hU.trans hlen, hins₀, hins₁⟩

end Skein.Bigon
