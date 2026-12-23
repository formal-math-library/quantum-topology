/-
The levels of a picture of legs in order: every level is regular, with one strand for each leg.
-/
import Canon.Lemmas.Skein.BigonWallPicture.Legs
import Canon.Lemmas.Tangle.CurveLevels

/-!
# The levels of a picture of legs

A framed tangle of the unit box which is, above a level `ζ` (or below it), the legs over an
ordered list `E` of points of a wall has only regular levels there: the legs are curves over the
height which stand from left to right in the order of the list.

* `Skein.Bigon.exists_isLevelWord_of_legs`, `Skein.Bigon.IsPictureAbove.exists_isLevelWord`,
  `Skein.Bigon.IsPictureBelow.exists_isLevelWord`: a level strictly inside the picture is
  regular, and its word has one letter for each leg.
* `Skein.Bigon.IsPictureAbove.isVerticalAt`, `Skein.Bigon.IsPictureBelow.isVerticalAt`: a picture
  which is legs near the face is vertical near the face.
* `Skein.Bigon.IsPictureAbove.isWordIn_nil`, `Skein.Bigon.IsPictureBelow.isWordIn_nil`: the
  diagram of a picture of legs reads the empty word.
* `Skein.Bigon.IsPictureAbove.isCleanTopSlab_nil`, `Skein.Bigon.IsPictureBelow.isCleanBotSlab_nil`:
  a picture of legs with the framing `(0, -1, 0)` has a clean slab which reads the empty word.
-/

open scoped Topology
open Set Filter

noncomputable section

namespace Skein.Bigon

variable {a c : ℕ} {B : FramedTangleB a c} {E : List (ℝ × ℝ)} {P : Set (ℝ × ℝ × ℝ)} {ζ z : ℝ}

/-- A level near which a tangle is the legs over an ordered list is regular, with one strand for
each leg. -/
theorem exists_isLevelWord_of_legs {T : TangleB a c} (hE : IsOrdered E)
    (h : ∀ᶠ z' in 𝓝 z, ∀ p : ℝ × ℝ × ℝ, p.2.2 = z' → (p ∈ T.carrier ↔ p ∈ legs E)) :
    ∃ l : List Bool, l.length = E.length ∧ T.IsLevelWord 0 T.width z l := by
  refine T.exists_isLevelWord_of_curves (fun k : Fin E.length => legPt (E.get k))
    (fun k => ((contDiff_legPt _).differentiable (by simp)).differentiableAt)
    (fun k => Eventually.of_forall fun z' => rfl) (fun k => ?_) (fun q hq hqz => ?_)
    (hE.strictMono_legPt z)
  · filter_upwards [h] with z' hz'
    exact (hz' _ rfl).2 (legPt_mem_legs (List.get_mem E k) z')
  · obtain ⟨e, he, hqe⟩ := (h.self_of_nhds q hqz).1 hq
    obtain ⟨k, rfl⟩ := List.mem_iff_get.1 he
    exact ⟨k, by rw [hqe, hqz]⟩

/-- A level strictly above `ζ` and below the top of a picture of legs in order is regular, with
one strand for each leg. -/
theorem IsPictureAbove.exists_isLevelWord (hB : IsPictureAbove ζ (legs E) B) (hE : IsOrdered E)
    (hz : z ∈ Ioo ζ 1) :
    ∃ l : List Bool, l.length = E.length ∧ B.toTangleB.IsLevelWord 0 B.width z l := by
  refine exists_isLevelWord_of_legs hE ?_
  filter_upwards [Ioo_mem_nhds hz.1 hz.2] with z' hz' p hp
  exact hB.2.2.1 p (by rw [hp]; exact hz'.1.le) (by rw [hp]; exact hz'.2.le)

/-- A level strictly below `ζ` and above the bottom of a picture of legs in order is regular,
with one strand for each leg. -/
theorem IsPictureBelow.exists_isLevelWord (hB : IsPictureBelow ζ (legs E) B) (hE : IsOrdered E)
    (hz : z ∈ Ioo 0 ζ) :
    ∃ l : List Bool, l.length = E.length ∧ B.toTangleB.IsLevelWord 0 B.width z l := by
  refine exists_isLevelWord_of_legs hE ?_
  filter_upwards [Ioo_mem_nhds hz.1 hz.2] with z' hz' p hp
  exact hB.2.2.1 p (by rw [hp]; exact hz'.1.le) (by rw [hp]; exact hz'.2.le)

/-- A picture above `ζ` which is legs near the top is vertical near the top. -/
theorem IsPictureAbove.isVerticalAt (hB : IsPictureAbove ζ P B) (hζ : ζ < 1)
    (hP : ∀ p : ℝ × ℝ × ℝ, 17 / 18 ≤ p.2.2 → (p ∈ P ↔ p ∈ legs E)) :
    B.toTangleB.IsVerticalAt B.height := by
  have hh : B.toTangleB.height = 1 := hB.2.1
  have hm : max ζ (17 / 18) < B.toTangleB.height := by
    rw [hh]
    exact max_lt hζ (by norm_num)
  refine B.toTangleB.isVerticalAt_height_of_lines hm fun q hq hqz => ?_
  have hqζ : ζ ≤ q.2.2 := (le_max_left _ _).trans hqz.le
  have hq18 : (17 / 18 : ℝ) ≤ q.2.2 := (le_max_right _ _).trans hqz.le
  have hq1 : q.2.2 ≤ 1 := hh ▸ (B.toTangleB.snd_snd_mem_Icc_of_mem_carrier hq).2
  obtain ⟨e, he, hqe⟩ := (hP q hq18).1 ((hB.2.2.1 q hqζ hq1).1 hq)
  rw [legPt_of_ge hq18] at hqe
  refine ⟨by rw [hqe], fun z hz hz1 => ?_⟩
  have hzζ : ζ ≤ z := (le_max_left _ _).trans hz.le
  have hz18 : (17 / 18 : ℝ) ≤ z := (le_max_right _ _).trans hz.le
  rw [hh] at hz1
  refine (hB.2.2.1 _ hzζ hz1.le).2 ((hP _ hz18).2 ⟨e, he, ?_⟩)
  rw [legPt_of_ge hz18, hqe]

/-- A picture below `ζ` which is legs near the bottom is vertical near the bottom. -/
theorem IsPictureBelow.isVerticalAt (hB : IsPictureBelow ζ P B) (hζ : 0 < ζ)
    (hP : ∀ p : ℝ × ℝ × ℝ, p.2.2 ≤ 1 / 18 → (p ∈ P ↔ p ∈ legs E)) :
    B.toTangleB.IsVerticalAt 0 := by
  have hm : 0 < min ζ (1 / 18) := lt_min hζ (by norm_num)
  refine B.toTangleB.isVerticalAt_zero_of_lines hm fun q hq hqz => ?_
  have hqζ : q.2.2 ≤ ζ := hqz.le.trans (min_le_left _ _)
  have hq18 : q.2.2 ≤ 1 / 18 := hqz.le.trans (min_le_right _ _)
  have hq0 : 0 ≤ q.2.2 := (B.toTangleB.snd_snd_mem_Icc_of_mem_carrier hq).1
  obtain ⟨e, he, hqe⟩ := (hP q hq18).1 ((hB.2.2.1 q hq0 hqζ).1 hq)
  rw [legPt_of_le hq18] at hqe
  refine ⟨by rw [hqe], fun z hz0 hz => ?_⟩
  have hzζ : z ≤ ζ := hz.le.trans (min_le_left _ _)
  have hz18 : z ≤ 1 / 18 := hz.le.trans (min_le_right _ _)
  refine (hB.2.2.1 _ hz0.le hzζ).2 ((hP _ hz18).2 ⟨e, he, ?_⟩)
  rw [legPt_of_le hz18, hqe]

/-- The diagram of a picture of legs in order reads the empty word from a level above `ζ` up to
the top. -/
theorem IsPictureAbove.isWordIn_nil (hB : IsPictureAbove ζ (legs E) B) (hE : IsOrdered E)
    {p : ℝ} (hp : ζ < p) :
    B.toTangleB.IsWordIn 0 B.width p B.height [] [] := by
  have hh : B.height = 1 := hB.2.1
  refine ⟨[], [], List.Pairwise.nil, fun z hz => absurd hz List.not_mem_nil, List.Forall₂.nil,
    rfl, fun z hz _ => ⟨?_, fun m hm => absurd hm List.not_mem_nil⟩⟩
  rw [hh] at hz
  rcases eq_or_lt_of_le hz.2 with h1 | h1
  · have hv := hB.isVerticalAt (E := E) (lt_of_lt_of_le hp (h1 ▸ hz.1)) fun _ _ => Iff.rfl
    rw [hh] at hv
    rw [h1]
    exact hv.exists_isLevelWord
  · obtain ⟨l, -, hl⟩ := hB.exists_isLevelWord hE ⟨lt_of_lt_of_le hp hz.1, h1⟩
    exact ⟨l, hl⟩

/-- The diagram of a picture of legs in order reads the empty word from the bottom up to a
level below `ζ`. -/
theorem IsPictureBelow.isWordIn_nil (hB : IsPictureBelow ζ (legs E) B) (hE : IsOrdered E)
    {q : ℝ} (hq : q < ζ) :
    B.toTangleB.IsWordIn 0 B.width 0 q [] [] := by
  refine ⟨[], [], List.Pairwise.nil, fun z hz => absurd hz List.not_mem_nil, List.Forall₂.nil,
    rfl, fun z hz _ => ⟨?_, fun m hm => absurd hm List.not_mem_nil⟩⟩
  rcases eq_or_lt_of_le hz.1 with h0 | h0
  · have hv := hB.isVerticalAt (E := E) (lt_of_le_of_lt (h0 ▸ hz.2) hq) fun _ _ => Iff.rfl
    rw [← h0]
    exact hv.exists_isLevelWord
  · obtain ⟨l, -, hl⟩ := hB.exists_isLevelWord hE ⟨h0, lt_of_le_of_lt hz.2 hq⟩
    exact ⟨l, hl⟩

/-- A picture of legs in order above `ζ` whose framing is `(0, -1, 0)` from the level `p` on
has a clean top slab from `p` which reads the empty word. -/
theorem IsPictureAbove.isCleanTopSlab_nil (hB : IsPictureAbove ζ (legs E) B) (hE : IsOrdered E)
    {p : ℝ} (h0 : 0 ≤ ζ) (hζp : ζ < p) (hp : p < 1)
    (hfr : ∀ x ∈ B.framing, p ≤ x.1.2.2 → x.2 = (0, -1, 0)) : IsCleanTopSlab B p [] := by
  obtain ⟨l, -, hl⟩ := hB.exists_isLevelWord hE ⟨hζp, hp⟩
  exact ⟨lt_of_le_of_lt h0 hζp, by rw [hB.2.1]; exact hp, ⟨l, hl⟩, hfr,
    hB.isVerticalAt (E := E) (hζp.trans hp) fun _ _ => Iff.rfl, hB.isWordIn_nil hE hζp⟩

/-- A picture of legs in order below `ζ` whose framing is `(0, -1, 0)` up to the level `q` has
a clean bottom slab up to `q` which reads the empty word. -/
theorem IsPictureBelow.isCleanBotSlab_nil (hB : IsPictureBelow ζ (legs E) B) (hE : IsOrdered E)
    {q : ℝ} (h1 : ζ ≤ 1) (h0 : 0 < q) (hqζ : q < ζ)
    (hfr : ∀ x ∈ B.framing, x.1.2.2 ≤ q → x.2 = (0, -1, 0)) : IsCleanBotSlab B q [] := by
  obtain ⟨l, -, hl⟩ := hB.exists_isLevelWord hE ⟨h0, hqζ⟩
  exact ⟨h0, by rw [hB.2.1]; exact lt_of_lt_of_le hqζ h1, ⟨l, hl⟩, hfr,
    hB.isVerticalAt (E := E) (h0.trans hqζ) fun _ _ => Iff.rfl, hB.isWordIn_nil hE hqζ⟩

end Skein.Bigon
