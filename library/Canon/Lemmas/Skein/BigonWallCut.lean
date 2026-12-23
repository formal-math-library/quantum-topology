/-
The parallel cut at one level: framed tangles of the box with clean top (or bottom) slabs which
are the same framed set on the other side are insertions over one tangle.
-/
import Canon.Lemmas.Skein.BigonWallPicture
import Canon.Lemmas.Skein.BigonPictureStraight
import Canon.Lemmas.Tangle.SlabOfFace
import Canon.Lemmas.Tangle.MarkMove
import Canon.Lemmas.Tangle.MorseWordStandard

/-!
# The parallel cut at one level

Two framed tangles of the box which have clean top slabs from the same level `p`
(`Skein.Bigon.IsCleanTopSlab`) and are the same framed set below a level `p' > p` are, up to
fixed-end isotopy, the pictures of their words on top of ONE framed tangle
(`Skein.Bigon.exists_isTopInsertion_of_isCleanTopSlab`); the same holds at the bottom
(`Skein.Bigon.exists_isBotInsertion_of_isCleanBotSlab`).

The two tangles are cut at a level `p₀` between `p` and `p'` which is close to `p`, so that the
window between `p` and `p₀` has no node.  Near `p₀` both tangles are the same bundle of strands
with the framing `(0, -1, 0)`, and they are straightened there by one rule
(`Skein.Bigon.exists_isMoveOf_straightenRule_of_flat`): the straightening keeps the framing
`(0, -1, 0)` and the words of the windows.  The parts of the straightened tangles above and
below `p₀` exist although nothing is known at the faces of the box
(`FramedTangleB.exists_isSlabOf_of_face`); the parts above are pictures
(`Skein.Bigon.isPictureOf_of_isSlabOf`), the parts below are the same framed set.
-/

open Set Skein Skein.KRel Autonomous.WordCat

namespace TangleB

variable {a c : ℕ}

/-- Every level of a band of regular levels of a tangle is a regular level. -/
theorem IsLevelBand.exists_isLevelWord {S : TangleB a c} {ζ δ : ℝ} {ξ : ℝ → ℝ}
    (hB : S.IsLevelBand ζ δ ξ) {z : ℝ} (hz : |z - ζ| < δ) : ∃ l, S.IsLevelWord 0 S.width z l := by
  refine S.exists_isLevelWord_of_alone fun j hj hjz =>
    ⟨hB.vert_ne_zero j hj (by rw [hjz]; exact hz), fun j' hj' hp => ?_⟩
  by_contra hne
  have hc : j.1 ∈ S.carrier := by
    rw [carrier_eq_image_jets]
    exact ⟨j, hj, rfl⟩
  have hc' : j'.1 ∈ S.carrier := by
    rw [carrier_eq_image_jets]
    exact ⟨j', hj', rfl⟩
  have h1 : j'.1.2.2 = j.1.2.2 := (Prod.ext_iff.1 hp).2
  have h2 : j'.1.1 = j.1.1 := (Prod.ext_iff.1 hp).1
  exact hB.fst_ne j.1 hc j'.1 hc' (by rw [hjz]; exact hz) h1 (fun e => hne e.symm) h2.symm

end TangleB

noncomputable section

namespace Skein.Bigon

variable {a c a' c' : ℕ}

/-! ### Straightening in a flat band -/

/-- The images under a rule which keeps the heights of two sets of points with vectors which
agree at the heights of a set agree at these heights. -/
theorem mem_image_iff_of_heights {J : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)}
    (hJ : ∀ x, (J x).1.2.2 = x.1.2.2) {A A' : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))} {s : Set ℝ}
    (h : ∀ x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), x.1.2.2 ∈ s → (x ∈ A ↔ x ∈ A'))
    {x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hx : x.1.2.2 ∈ s) : x ∈ J '' A ↔ x ∈ J '' A' := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, (h y (by rw [← hJ y]; exact hx)).1 hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, (h y (by rw [← hJ y]; exact hx)).2 hy, rfl⟩

/-- **Straightening in a flat band.**  Let the heights within `δ` of `ζ` be a band of regular
levels of `B₀`, and let the framed tangle `B`, in a box of the same size, have at these heights
the points and the framing vectors of `B₀`, all these vectors being `(0, -1, 0)`.  Then the
straightening rule of `B₀` moves `B` to a framed tangle which is vertical and flat near `ζ`;
its framing vectors are those of `B` at the same heights where these are horizontal, it is
vertical near the heights outside the band near which `B` is, and the levels of the band and
all the windows of the full width read in it as they do in `B`. -/
theorem exists_isMoveOf_straightenRule_of_flat {B₀ : FramedTangleB a c} {ζ δ : ℝ} {ξ : ℝ → ℝ}
    (hB : B₀.toTangleB.IsLevelBand ζ δ ξ) (B : FramedTangleB a' c') (hw : B.width = B₀.width)
    (hh : B.height = B₀.height)
    (hfr : ∀ x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), |x.1.2.2 - ζ| < δ → (x ∈ B.framing ↔ x ∈ B₀.framing))
    (hflat : ∀ x ∈ B.framing, |x.1.2.2 - ζ| < δ → x.2 = (0, -1, 0)) :
    ∃ B' : FramedTangleB a' c', IsMoveOf (TangleB.straightenRule B₀.toTangleB ζ δ ξ) B B' ∧
      B'.toTangleB.IsVerticalAt ζ ∧ B'.IsFlatAt ζ ∧
      (∀ x ∈ B'.framing, ∃ y ∈ B.framing, x.1.2.2 = y.1.2.2 ∧ (y.2.2.2 = 0 → x.2 = y.2)) ∧
      (∀ z₀ : ℝ, δ < |z₀ - ζ| → B.toTangleB.IsVerticalAt z₀ → B'.toTangleB.IsVerticalAt z₀) ∧
      (∀ (z : ℝ) (l : List Bool), |z - ζ| < δ → B.toTangleB.IsLevelWord 0 B.width z l →
        B'.toTangleB.IsLevelWord 0 B.width z l) ∧
      ∀ (a₁ b₁ : ℝ) (w : List (Slab TangleB.RibbonCat.sig)),
        B.toTangleB.IsWordIn 0 B.width a₁ b₁ [] w →
        B'.toTangleB.IsWordIn 0 B.width a₁ b₁ [] w := by
  have hc : ∀ p : ℝ × ℝ × ℝ, |p.2.2 - ζ| < δ → (p ∈ B.carrier ↔ p ∈ B₀.carrier) := fun p hp =>
    FramedTangleB.mem_carrier_iff_of_framing (s := {z | |z - ζ| < δ}) hfr hp
  have hB' : B.toTangleB.IsLevelBand ζ δ ξ := hB.of_carrier hw hh hc
  have hI : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
  have hfrm : ∀ x ∈ (B.levelStraighten hB' 1 hI).framing,
      ∃ y ∈ B.framing, x.1.2.2 = y.1.2.2 ∧ (y.2.2.2 = 0 → x.2 = y.2) := fun x hx =>
    B.exists_mem_framing_of_mem_framing_levelStraighten hB' hI hx
  refine ⟨B.levelStraighten hB' 1 hI, ⟨B.fixedEndIsotopic_levelStraighten hB',
    FramedTangleB.framing_levelStraighten hB hB' hc⟩, TangleB.isVerticalAt_levelStraighten hB',
    ⟨δ, hB.pos, fun q hq hz => ?_⟩, hfrm, ?_, fun z l hz hl => ?_, fun a₁ b₁ w hw' => ?_⟩
  · obtain ⟨y, hy, e1, e2⟩ := hfrm q hq
    have hy0 := hflat y hy (by rw [← e1]; exact hz)
    rw [e2 (by rw [hy0]), hy0]
  · rintro z₀ hz₀ ⟨δ₀, hδ₀, hv⟩
    refine ⟨min δ₀ (|z₀ - ζ| - δ), lt_min hδ₀ (sub_pos.2 hz₀), fun j' hj' hz => ?_⟩
    obtain ⟨j, hj, rfl⟩ := (TangleB.mem_jets_levelStraighten hB' hI).1 hj'
    rw [(TangleB.levelJet_snd_snd ζ δ ξ 1 j).1] at hz
    have hnot : ¬ |j.1.2.2 - ζ| < δ := by
      intro hlt
      have h1 : |z₀ - ζ| ≤ |z₀ - j.1.2.2| + |j.1.2.2 - ζ| := abs_sub_le _ _ _
      have h2 := lt_of_lt_of_le hz (min_le_right _ _)
      rw [abs_sub_comm] at h2
      linarith
    rw [TangleB.levelJet_of_not_lt hB.pos 1 hnot]
    exact hv j hj (lt_of_lt_of_le hz (min_le_left _ _))
  · exact TangleB.IsLevelWord.of_band (S := B.toTangleB)
      (S' := (B.levelStraighten hB' 1 hI).toTangleB) (Ψ := TangleB.levelJet ζ δ ξ 1)
      (fun κ t => TangleB.levelStraighten_jet hB' hI κ t) (TangleB.levelJet_snd_snd ζ δ ξ 1)
      (fun j hj j' hj' hz hzz hlt => hB'.levelJet_fst_lt hI hj hj' hz hzz hlt) hz hl
  · exact TangleB.isWordIn_of_bandMove (S := B.toTangleB)
      (S' := (B.levelStraighten hB' 1 hI).toTangleB) (Ψ := TangleB.levelJet ζ δ ξ 1) rfl
      (fun κ t => TangleB.levelStraighten_jet hB' hI κ t) (TangleB.levelJet_snd_snd ζ δ ξ 1)
      (fun j h => TangleB.levelJet_of_not_lt hB'.pos 1 h)
      (fun j hj j' hj' hz hzz hlt => hB'.levelJet_fst_lt hI hj hj' hz hzz hlt)
      (fun z hz => hB'.exists_isLevelWord hz) hw'

/-! ### Parts which are pictures -/

/-- The part of a framed tangle between two heights near which it is vertical, with the
framing `(0, -1, 0)` between them, is a picture of the word of its window. -/
theorem isPictureOf_of_isSlabOf (b : Bool) {T : FramedTangleB a c} {M : FramedTangleB a' c'}
    {z₀ z₁ : ℝ} {W : List (Slab TangleB.RibbonCat.sig)} (hM : M.IsSlabOf T z₀ z₁) (h0 : 0 ≤ z₀)
    (h1 : z₁ ≤ T.height) (hv₀ : T.toTangleB.IsVerticalAt z₀) (hv₁ : T.toTangleB.IsVerticalAt z₁)
    (hfl : ∀ q ∈ T.framing, q.1.2.2 ∈ Icc z₀ z₁ → q.2 = (0, -1, 0))
    (hW : T.toTangleB.IsWordIn 0 T.width z₀ z₁ [] W) :
    IsPictureOf b M (Biangle.ofSlabs b W) := by
  refine ⟨hM.isBlackboard hfl, TangleB.hasVerticalEnds_of_isVerticalAt ?_ ?_, W,
    hM.isMorseWord h0 h1 hW, rfl⟩
  · exact TangleB.isVerticalAt_of_forall_mem_orientedCarrier (d := z₀)
      (fun p v hq => ((hM.2.2.1 p v).1 hq).1) (by rw [zero_add]; exact hv₀)
  · exact TangleB.isVerticalAt_of_forall_mem_orientedCarrier (d := z₀)
      (fun p v hq => ((hM.2.2.1 p v).1 hq).1) (by rw [hM.2.1, sub_add_cancel]; exact hv₁)

/-! ### The parallel cut -/

/-- **The parallel cut at the top.**  Two framed tangles with clean top slabs from the same
level `p`, which are the same framed set below a level `p' > p`, are fixed-end isotopic to top
insertions of the pictures of their words over ONE tangle `L`; the word on top of `L` has the
length of the level word at `p`. -/
theorem exists_isTopInsertion_of_isCleanTopSlab (b : Bool) {a₀ c₀ a₁ c₁ : ℕ}
    {T₀ : FramedTangleB a₀ c₀} {T₁ : FramedTangleB a₁ c₁} {p p' : ℝ}
    {W₀ W₁ : List (Slab TangleB.RibbonCat.sig)} {l : List Bool}
    (h₀ : IsCleanTopSlab T₀ p W₀) (h₁ : IsCleanTopSlab T₁ p W₁) (hp : p < p')
    (e : EqOff T₀ T₁ {x | p' ≤ x.2.2}) (hl : T₀.toTangleB.IsLevelWord 0 T₀.width p l) :
    ∃ (aL cL : ℕ) (L : FramedTangleB aL cL) (T₀' : FramedTangleB a₀ c₀)
      (T₁' : FramedTangleB a₁ c₁),
      T₀.FixedEndIsotopic T₀' ∧ T₁.FixedEndIsotopic T₁' ∧ L.topWord.length = l.length ∧
      IsTopInsertion b L (Biangle.ofSlabs b W₀) T₀' ∧
      IsTopInsertion b L (Biangle.ofSlabs b W₁) T₁' := by
  obtain ⟨hp0, hpH, -, hfl₀, hv₀, hW₀⟩ := h₀
  obtain ⟨-, hpH₁, -, hfl₁, hv₁, hW₁⟩ := h₁
  obtain ⟨hw, hh, hoff⟩ := e
  -- a band of regular levels around `p`, below `p'`, in which the two tangles agree
  obtain ⟨δ₁, ξ₁, hδ₁, hB₁, hreg₁, -⟩ := hl.exists_isLevelBand_lt ⟨hp0, hpH⟩ (sub_pos.2 hp)
  have hδ₁0 := hB₁.pos
  have hfr₁ : ∀ x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), |x.1.2.2 - p| < δ₁ →
      (x ∈ T₁.framing ↔ x ∈ T₀.framing) := fun x hx =>
    (hoff x (by
      show ¬ p' ≤ x.1.2.2
      have := abs_lt.1 hx
      linarith)).symm
  have hB₁' : T₁.toTangleB.IsLevelBand p δ₁ ξ₁ := hB₁.of_carrier hw.symm hh.symm fun q hq =>
    FramedTangleB.mem_carrier_iff_of_framing (s := {z | |z - p| < δ₁}) hfr₁ hq
  -- the level of the cut
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : ℝ, p₀ = p + δ₁ / 2 := ⟨_, rfl⟩
  have hpp₀ : p < p₀ := by linarith
  have hp₀p' : p₀ < p' := by linarith
  have hp₀H : p₀ < T₀.height := by linarith [hB₁.level_add_lt]
  have hp₀0 : 0 < p₀ := by linarith
  have hband : ∀ z ∈ uIcc p p₀, |z - p| < δ₁ := by
    intro z hz
    rw [uIcc_of_le hpp₀.le] at hz
    rw [abs_of_nonneg (by linarith [hz.1])]
    linarith [hz.2]
  have hl₀ : T₀.toTangleB.IsLevelWord 0 T₀.width p₀ l := hreg₁ p₀ (hband p₀ right_mem_uIcc)
  -- the windows above the level of the cut read the two words
  have hW₀' : T₀.toTangleB.IsWordIn 0 T₀.width p₀ T₀.height [] W₀ :=
    hW₀.move_bot hpH.le hp₀H.le fun z hz =>
      ⟨hB₁.exists_isLevelWord (hband z hz), fun m hm => absurd hm List.not_mem_nil⟩
  have hW₁' : T₁.toTangleB.IsWordIn 0 T₁.width p₀ T₁.height [] W₁ :=
    hW₁.move_bot hpH₁.le (by rw [← hh]; exact hp₀H.le) fun z hz =>
      ⟨hB₁'.exists_isLevelWord (hband z hz), fun m hm => absurd hm List.not_mem_nil⟩
  -- a band around the level of the cut, between `p` and `p'`
  obtain ⟨δ, ξ, hδ, hB, -, -⟩ := hl₀.exists_isLevelBand_lt ⟨hp₀0, hp₀H⟩
    (lt_min (sub_pos.2 hpp₀) (sub_pos.2 hp₀p'))
  have hδp : δ < p₀ - p := lt_of_lt_of_le hδ (min_le_left _ _)
  have hδp' : δ < p' - p₀ := lt_of_lt_of_le hδ (min_le_right _ _)
  have hδ0 := hB.pos
  have hfr : ∀ x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), |x.1.2.2 - p₀| < δ →
      (x ∈ T₁.framing ↔ x ∈ T₀.framing) := fun x hx =>
    (hoff x (by
      show ¬ p' ≤ x.1.2.2
      have := abs_lt.1 hx
      linarith)).symm
  have hflat₀ : ∀ x ∈ T₀.framing, |x.1.2.2 - p₀| < δ → x.2 = (0, -1, 0) := fun x hx hz =>
    hfl₀ x hx (by
      have := abs_lt.1 hz
      linarith)
  have hflat₁ : ∀ x ∈ T₁.framing, |x.1.2.2 - p₀| < δ → x.2 = (0, -1, 0) := fun x hx hz =>
    hfl₁ x hx (by
      have := abs_lt.1 hz
      linarith)
  -- the two tangles straightened at the level of the cut by one rule
  obtain ⟨T₀', ⟨hiso₀, hfr₀'⟩, hvert₀, hflt₀, hfrm₀, hvt₀, hlev₀, hwin₀⟩ :=
    exists_isMoveOf_straightenRule_of_flat hB T₀ rfl rfl (fun _ _ => Iff.rfl) hflat₀
  obtain ⟨T₁', ⟨hiso₁, hfr₁'⟩, hvert₁, hflt₁, hfrm₁, hvt₁, -, hwin₁⟩ :=
    exists_isMoveOf_straightenRule_of_flat hB T₁ hw.symm hh.symm hfr hflat₁
  have hw₀' : T₀'.width = T₀.width := hiso₀.toTangleB.width_eq.symm
  have hh₀' : T₀'.height = T₀.height := hiso₀.toTangleB.height_eq.symm
  have hw₁' : T₁'.width = T₁.width := hiso₁.toTangleB.width_eq.symm
  have hh₁' : T₁'.height = T₁.height := hiso₁.toTangleB.height_eq.symm
  have hp₀H₀ : p₀ < T₀'.height := by rw [hh₀']; exact hp₀H
  have hp₀H₁ : p₀ < T₁'.height := by rw [hh₁', ← hh]; exact hp₀H
  have htop : δ < |T₀.height - p₀| := by
    rw [abs_of_pos (by linarith)]
    linarith [hB.level_add_lt]
  -- the parts below and above the level of the cut
  obtain ⟨aL, cL, L, hL⟩ := FramedTangleB.exists_isSlabOf_of_face (T := T₀') le_rfl hp₀0
    hp₀H₀.le (Or.inl rfl) (Or.inr ⟨hvert₀, hflt₀⟩)
  obtain ⟨aM₀, cM₀, M₀, hM₀⟩ := FramedTangleB.exists_isSlabOf_of_face (T := T₀') hp₀0.le hp₀H₀
    le_rfl (Or.inr ⟨hvert₀, hflt₀⟩) (Or.inl rfl)
  obtain ⟨aL₁, cL₁, L₁, hL₁⟩ := FramedTangleB.exists_isSlabOf_of_face (T := T₁') le_rfl hp₀0
    hp₀H₁.le (Or.inl rfl) (Or.inr ⟨hvert₁, hflt₁⟩)
  obtain ⟨aM₁, cM₁, M₁, hM₁⟩ := FramedTangleB.exists_isSlabOf_of_face (T := T₁') hp₀0.le hp₀H₁
    le_rfl (Or.inr ⟨hvert₁, hflt₁⟩) (Or.inl rfl)
  -- the parts above are pictures of the two words
  have hpic₀ : IsPictureOf b M₀ (Biangle.ofSlabs b W₀) := by
    refine isPictureOf_of_isSlabOf b hM₀ hp₀0.le le_rfl hvert₀ ?_ (fun q hq hz => ?_) ?_
    · rw [hh₀']
      exact hvt₀ _ htop hv₀
    · obtain ⟨y, hy, e1, e2⟩ := hfrm₀ q hq
      have hy0 := hfl₀ y hy (by rw [← e1]; linarith [hz.1])
      rw [e2 (by rw [hy0]), hy0]
    · rw [hw₀', hh₀']
      exact hwin₀ _ _ _ hW₀'
  have hpic₁ : IsPictureOf b M₁ (Biangle.ofSlabs b W₁) := by
    refine isPictureOf_of_isSlabOf b hM₁ hp₀0.le le_rfl hvert₁ ?_ (fun q hq hz => ?_) ?_
    · rw [hh₁']
      exact hvt₁ _ (by rw [← hh]; exact htop) hv₁
    · obtain ⟨y, hy, e1, e2⟩ := hfrm₁ q hq
      have hy0 := hfl₁ y hy (by rw [← e1]; linarith [hz.1])
      rw [e2 (by rw [hy0]), hy0]
    · rw [hw₁', hh₁']
      exact hwin₁ _ _ _ hW₁'
  -- the parts below are the same framed set
  have hsame : SameFraming L₁ L := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hL₁.1, hL.1, hw₁', hw₀', hw]
    · rw [hL₁.2.1, hL.2.1]
    · ext ⟨q, ν⟩
      rw [hL₁.2.2.2, hL.2.2.2, hfr₁', hfr₀']
      refine and_congr_left fun hz => ?_
      refine mem_image_iff_of_heights (s := {z | z < p'})
        (TangleB.straightenRule_fst_snd_snd T₀.toTangleB p₀ δ ξ)
        (fun x hx => (hoff x (by
          show ¬ p' ≤ x.1.2.2
          exact not_le.2 hx)).symm) ?_
      show q.2.2 + 0 < p'
      linarith [hz.2]
  -- the word on top of the lower part
  have hword : L.topWord = l := by
    have h1 : L.toTangleB.IsStrandWord 0 T₀.width (p₀ - 0) l :=
      hL.isStrandWord ⟨hp₀0.le, le_rfl⟩
        (hlev₀ p₀ l (by rw [sub_self, abs_zero]; exact hδ0) hl₀).2
    have h2 : L.toTangleB.IsLevelWord 0 L.width L.height l := by
      have h3 := L.toTangleB.isClearLevel_zero_width L.height
      rw [hL.1, hw₀'] at h3 ⊢
      rw [hL.2.1] at h3 ⊢
      exact ⟨h3, h1⟩
    exact h2.eq_topWord.symm
  exact ⟨aL, cL, L, T₀', T₁', hiso₀, hiso₁, by rw [hword],
    ⟨_, _, _, _, M₀, L, hL.isProduct hM₀ T₀'.isSlabOf_self hp₀0.le hp₀H₀.le, ⟨rfl, rfl, rfl⟩,
      hpic₀⟩,
    ⟨_, _, _, _, M₁, L₁, hL₁.isProduct hM₁ T₁'.isSlabOf_self hp₀0.le hp₀H₁.le, hsame, hpic₁⟩⟩

/-- **The parallel cut at the bottom.**  Two framed tangles with clean bottom slabs up to the
same level `q`, which are the same framed set above a level `q' < q`, are fixed-end isotopic to
bottom insertions of the pictures of their words under ONE tangle `U`; the word on the bottom
of `U` has the length of the level word at `q`. -/
theorem exists_isBotInsertion_of_isCleanBotSlab (b : Bool) {a₀ c₀ a₁ c₁ : ℕ}
    {T₀ : FramedTangleB a₀ c₀} {T₁ : FramedTangleB a₁ c₁} {q q' : ℝ}
    {W₀ W₁ : List (Slab TangleB.RibbonCat.sig)} {l : List Bool}
    (h₀ : IsCleanBotSlab T₀ q W₀) (h₁ : IsCleanBotSlab T₁ q W₁) (hq : q' < q)
    (e : EqOff T₀ T₁ {x | x.2.2 ≤ q'}) (hl : T₀.toTangleB.IsLevelWord 0 T₀.width q l) :
    ∃ (aU cU : ℕ) (U : FramedTangleB aU cU) (T₀' : FramedTangleB a₀ c₀)
      (T₁' : FramedTangleB a₁ c₁),
      T₀.FixedEndIsotopic T₀' ∧ T₁.FixedEndIsotopic T₁' ∧ U.botWord.length = l.length ∧
      IsBotInsertion b U (Biangle.ofSlabs b W₀) T₀' ∧
      IsBotInsertion b U (Biangle.ofSlabs b W₁) T₁' := by
  obtain ⟨hq0, hqH, -, hfl₀, hv₀, hW₀⟩ := h₀
  obtain ⟨-, -, -, hfl₁, hv₁, hW₁⟩ := h₁
  obtain ⟨hw, hh, hoff⟩ := e
  -- a band of regular levels around `q`, above `q'`, in which the two tangles agree
  obtain ⟨δ₁, ξ₁, hδ₁, hB₁, hreg₁, -⟩ := hl.exists_isLevelBand_lt ⟨hq0, hqH⟩ (sub_pos.2 hq)
  have hδ₁0 := hB₁.pos
  have hfr₁ : ∀ x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), |x.1.2.2 - q| < δ₁ →
      (x ∈ T₁.framing ↔ x ∈ T₀.framing) := fun x hx =>
    (hoff x (by
      show ¬ x.1.2.2 ≤ q'
      have := abs_lt.1 hx
      linarith)).symm
  have hB₁' : T₁.toTangleB.IsLevelBand q δ₁ ξ₁ := hB₁.of_carrier hw.symm hh.symm fun x hx =>
    FramedTangleB.mem_carrier_iff_of_framing (s := {z | |z - q| < δ₁}) hfr₁ hx
  -- the level of the cut
  obtain ⟨q₀, hq₀⟩ : ∃ q₀ : ℝ, q₀ = q - δ₁ / 2 := ⟨_, rfl⟩
  have hq₀q : q₀ < q := by linarith
  have hq'q₀ : q' < q₀ := by linarith
  have hq₀0 : 0 < q₀ := by linarith [hB₁.lt_level]
  have hq₀H : q₀ < T₀.height := by linarith
  have hband : ∀ z ∈ uIcc q q₀, |z - q| < δ₁ := by
    intro z hz
    rw [uIcc_of_ge hq₀q.le] at hz
    rw [abs_of_nonpos (by linarith [hz.2])]
    linarith [hz.1]
  have hl₀ : T₀.toTangleB.IsLevelWord 0 T₀.width q₀ l := hreg₁ q₀ (hband q₀ right_mem_uIcc)
  -- the windows below the level of the cut read the two words
  have hW₀' : T₀.toTangleB.IsWordIn 0 T₀.width 0 q₀ [] W₀ :=
    hW₀.move_top hq0.le hq₀0.le fun z hz =>
      ⟨hB₁.exists_isLevelWord (hband z hz), fun m hm => absurd hm List.not_mem_nil⟩
  have hW₁' : T₁.toTangleB.IsWordIn 0 T₁.width 0 q₀ [] W₁ :=
    hW₁.move_top hq0.le hq₀0.le fun z hz =>
      ⟨hB₁'.exists_isLevelWord (hband z hz), fun m hm => absurd hm List.not_mem_nil⟩
  -- a band around the level of the cut, between `q'` and `q`
  obtain ⟨δ, ξ, hδ, hB, -, -⟩ := hl₀.exists_isLevelBand_lt ⟨hq₀0, hq₀H⟩
    (lt_min (sub_pos.2 hq₀q) (sub_pos.2 hq'q₀))
  have hδq : δ < q - q₀ := lt_of_lt_of_le hδ (min_le_left _ _)
  have hδq' : δ < q₀ - q' := lt_of_lt_of_le hδ (min_le_right _ _)
  have hδ0 := hB.pos
  have hfr : ∀ x : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), |x.1.2.2 - q₀| < δ →
      (x ∈ T₁.framing ↔ x ∈ T₀.framing) := fun x hx =>
    (hoff x (by
      show ¬ x.1.2.2 ≤ q'
      have := abs_lt.1 hx
      linarith)).symm
  have hflat₀ : ∀ x ∈ T₀.framing, |x.1.2.2 - q₀| < δ → x.2 = (0, -1, 0) := fun x hx hz =>
    hfl₀ x hx (by
      have := abs_lt.1 hz
      linarith)
  have hflat₁ : ∀ x ∈ T₁.framing, |x.1.2.2 - q₀| < δ → x.2 = (0, -1, 0) := fun x hx hz =>
    hfl₁ x hx (by
      have := abs_lt.1 hz
      linarith)
  -- the two tangles straightened at the level of the cut by one rule
  obtain ⟨T₀', ⟨hiso₀, hfr₀'⟩, hvert₀, hflt₀, hfrm₀, hvt₀, hlev₀, hwin₀⟩ :=
    exists_isMoveOf_straightenRule_of_flat hB T₀ rfl rfl (fun _ _ => Iff.rfl) hflat₀
  obtain ⟨T₁', ⟨hiso₁, hfr₁'⟩, hvert₁, hflt₁, hfrm₁, hvt₁, -, hwin₁⟩ :=
    exists_isMoveOf_straightenRule_of_flat hB T₁ hw.symm hh.symm hfr hflat₁
  have hw₀' : T₀'.width = T₀.width := hiso₀.toTangleB.width_eq.symm
  have hh₀' : T₀'.height = T₀.height := hiso₀.toTangleB.height_eq.symm
  have hw₁' : T₁'.width = T₁.width := hiso₁.toTangleB.width_eq.symm
  have hh₁' : T₁'.height = T₁.height := hiso₁.toTangleB.height_eq.symm
  have hq₀H₀ : q₀ < T₀'.height := by rw [hh₀']; exact hq₀H
  have hq₀H₁ : q₀ < T₁'.height := by rw [hh₁', ← hh]; exact hq₀H
  have hH : T₁'.height = T₀'.height := by rw [hh₁', hh₀', hh]
  have hbot : δ < |0 - q₀| := by
    rw [zero_sub, abs_neg, abs_of_pos hq₀0]
    exact hB.lt_level
  -- the parts below and above the level of the cut
  obtain ⟨aM₀, cM₀, M₀, hM₀⟩ := FramedTangleB.exists_isSlabOf_of_face (T := T₀') le_rfl hq₀0
    hq₀H₀.le (Or.inl rfl) (Or.inr ⟨hvert₀, hflt₀⟩)
  obtain ⟨aU, cU, U, hU⟩ := FramedTangleB.exists_isSlabOf_of_face (T := T₀') hq₀0.le hq₀H₀
    le_rfl (Or.inr ⟨hvert₀, hflt₀⟩) (Or.inl rfl)
  obtain ⟨aM₁, cM₁, M₁, hM₁⟩ := FramedTangleB.exists_isSlabOf_of_face (T := T₁') le_rfl hq₀0
    hq₀H₁.le (Or.inl rfl) (Or.inr ⟨hvert₁, hflt₁⟩)
  obtain ⟨aU₁, cU₁, U₁, hU₁⟩ := FramedTangleB.exists_isSlabOf_of_face (T := T₁') hq₀0.le hq₀H₁
    le_rfl (Or.inr ⟨hvert₁, hflt₁⟩) (Or.inl rfl)
  -- the parts below are pictures of the two words
  have hpic₀ : IsPictureOf b M₀ (Biangle.ofSlabs b W₀) := by
    refine isPictureOf_of_isSlabOf b hM₀ le_rfl hq₀H₀.le (hvt₀ _ hbot hv₀) hvert₀
      (fun x hx hz => ?_) ?_
    · obtain ⟨y, hy, e1, e2⟩ := hfrm₀ x hx
      have hy0 := hfl₀ y hy (by rw [← e1]; linarith [hz.2])
      rw [e2 (by rw [hy0]), hy0]
    · rw [hw₀']
      exact hwin₀ _ _ _ hW₀'
  have hpic₁ : IsPictureOf b M₁ (Biangle.ofSlabs b W₁) := by
    refine isPictureOf_of_isSlabOf b hM₁ le_rfl hq₀H₁.le (hvt₁ _ hbot hv₁) hvert₁
      (fun x hx hz => ?_) ?_
    · obtain ⟨y, hy, e1, e2⟩ := hfrm₁ x hx
      have hy0 := hfl₁ y hy (by rw [← e1]; linarith [hz.2])
      rw [e2 (by rw [hy0]), hy0]
    · rw [hw₁']
      exact hwin₁ _ _ _ hW₁'
  -- the parts above are the same framed set
  have hsame : SameFraming U₁ U := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hU₁.1, hU.1, hw₁', hw₀', hw]
    · rw [hU₁.2.1, hU.2.1, hH]
    · ext ⟨x, ν⟩
      rw [hU₁.2.2.2, hU.2.2.2, hfr₁', hfr₀', hH]
      refine and_congr_left fun hz => ?_
      refine mem_image_iff_of_heights (s := {z | q' < z})
        (TangleB.straightenRule_fst_snd_snd T₀.toTangleB q₀ δ ξ)
        (fun y hy => (hoff y (by
          show ¬ y.1.2.2 ≤ q'
          exact not_le.2 hy)).symm) ?_
      show q' < x.2.2 + q₀
      linarith [hz.1]
  -- the word on the bottom of the upper part
  have hword : U.botWord = l := by
    have h1 : U.toTangleB.IsStrandWord 0 T₀.width (q₀ - q₀) l :=
      hU.isStrandWord ⟨le_rfl, hq₀H₀.le⟩
        (hlev₀ q₀ l (by rw [sub_self, abs_zero]; exact hδ0) hl₀).2
    have h2 : U.toTangleB.IsLevelWord 0 U.width 0 l := by
      have h3 := U.toTangleB.isClearLevel_zero_width 0
      rw [hU.1, hw₀'] at h3 ⊢
      rw [sub_self] at h1
      exact ⟨h3, h1⟩
    exact h2.eq_botWord.symm
  exact ⟨aU, cU, U, T₀', T₁', hiso₀, hiso₁, by rw [hword],
    ⟨_, _, _, _, U, M₀, hM₀.isProduct hU T₀'.isSlabOf_self hq₀0.le hq₀H₀.le, ⟨rfl, rfl, rfl⟩,
      hpic₀⟩,
    ⟨_, _, _, _, U₁, M₁, hM₁.isProduct hU₁ T₁'.isSlabOf_self hq₀0.le hq₀H₁.le, hsame, hpic₁⟩⟩

end Skein.Bigon
