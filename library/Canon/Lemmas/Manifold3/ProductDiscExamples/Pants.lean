/-
The rectangle less two diamonds, times an interval.
-/
import Canon.Lemmas.HomotopyGroup.SphereGroup
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.FlatModels
import Canon.Lemmas.Topology.HomotopicPointwise
import Canon.Lemmas.Manifold3.ProductDiscExamples.Square
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# A pair of pants times an interval

`F` is the rectangle `[0, 5] × [0, 3]` less two open diamonds about `(3/2, 3/2)` and
`(7/2, 3/2)`.  The four vertical slits from the diamonds to the two long sides, times the interval,
are product discs of `F × [0, 1]`; cutting along them leaves three prisms.  The space is neither a
ball nor a solid torus: it has two independent loops.

## Main definitions

* `Manifold3.ProductDiscWitness.Pants`, `slitSet`, `collar`, `piece`.
-/

namespace Manifold3.ProductDiscWitness

open Set TopManifold

/-! ### The space -/

/-- The rectangle less the two open diamonds. -/
def rectangleLessDiamonds : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ 5 ∧ 0 ≤ p.2 ∧ p.2 ≤ 3 ∧ 1 / 2 ≤ |p.1 - 3 / 2| + |p.2 - 3 / 2| ∧
    1 / 2 ≤ |p.1 - 7 / 2| + |p.2 - 3 / 2|}

/-- The rectangle less two diamonds, times an interval. -/
abbrev Pants : Type := ↥rectangleLessDiamonds × unitInterval

/-- The first coordinate. -/
def xco (q : Pants) : ℝ := q.1.1.1

/-- The second coordinate. -/
def yco (q : Pants) : ℝ := q.1.1.2

theorem continuous_xco : Continuous xco := by unfold xco; fun_prop

theorem continuous_yco : Continuous yco := by unfold yco; fun_prop

theorem isClosed_rectangleLessDiamonds : IsClosed rectangleLessDiamonds :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_fst continuous_const).inter
      ((isClosed_le continuous_const continuous_snd).inter
        ((isClosed_le continuous_snd continuous_const).inter
          ((isClosed_le continuous_const
              ((continuous_fst.sub continuous_const).abs.add
                (continuous_snd.sub continuous_const).abs)).inter
            (isClosed_le continuous_const
              ((continuous_fst.sub continuous_const).abs.add
                (continuous_snd.sub continuous_const).abs))))))

/-- A value clamped to `[0, 1]`. -/
noncomputable def clamp (r : ℝ) : ℝ := max 0 (min 1 r)

theorem clamp_of_nonpos {r : ℝ} (h : r ≤ 0) : clamp r = 0 :=
  max_eq_left ((min_le_right _ _).trans h)

theorem clamp_of_one_le {r : ℝ} (h : 1 ≤ r) : clamp r = 1 := by
  unfold clamp
  rw [min_eq_left h, max_eq_right zero_le_one]

theorem continuous_clamp : Continuous clamp := by unfold clamp; fun_prop

/-- The centre nearest to a first coordinate. -/
noncomputable def centre (x : ℝ) : ℝ := 3 / 2 + 2 * clamp (x - 2)

theorem centre_of_le {x : ℝ} (h : x ≤ 2) : centre x = 3 / 2 := by
  rw [centre, clamp_of_nonpos (by linarith)]; ring

theorem centre_of_ge {x : ℝ} (h : 3 ≤ x) : centre x = 7 / 2 := by
  rw [centre, clamp_of_one_le (by linarith)]; ring

/-! ### The slits and their common collar -/

/-- The four slits, times the interval. -/
def slitSet : Set Pants := {q | xco q = 3 / 2 ∨ xco q = 7 / 2}

/-- The two columns about the slits. -/
def band : Set Pants := {q | |xco q - 3 / 2| < 1 / 2 ∨ |xco q - 7 / 2| < 1 / 2}

theorem isOpen_band : IsOpen band :=
  (isOpen_lt (continuous_xco.sub continuous_const).abs continuous_const).union
    (isOpen_lt (continuous_xco.sub continuous_const).abs continuous_const)

theorem slit_y {q : Pants} (hq : q ∈ slitSet) :
    (0 ≤ yco q ∧ yco q ≤ 1) ∨ (2 ≤ yco q ∧ yco q ≤ 3) := by
  obtain ⟨-, -, h0, h3, ha, hb⟩ := q.1.2
  have key : 1 / 2 ≤ |yco q - 3 / 2| := by
    rcases hq with h | h
    · have h' : q.1.1.1 = 3 / 2 := h
      rw [h', sub_self, abs_zero, zero_add] at ha
      exact ha
    · have h' : q.1.1.1 = 7 / 2 := h
      rw [h', sub_self, abs_zero, zero_add] at hb
      exact hb
  rcases le_abs.1 key with h | h
  · exact Or.inr ⟨by linarith, h3⟩
  · exact Or.inl ⟨h0, by linarith⟩

/-- The line squeezed into `(-1/2, 1/2)`. -/
noncomputable def squeeze (s : ℝ) : ℝ := s / (2 * (1 + |s|))

/-- The inverse of `squeeze`. -/
noncomputable def stretch (r : ℝ) : ℝ := 2 * r / (1 - 2 * |r|)

theorem abs_squeeze (s : ℝ) : |squeeze s| = |s| / (2 * (1 + |s|)) := by
  rw [squeeze, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (1 + |s|))]

theorem abs_squeeze_lt (s : ℝ) : |squeeze s| < 1 / 2 := by
  rw [abs_squeeze, div_lt_iff₀ (by positivity)]
  linarith [abs_nonneg s]

theorem abs_squeeze_lt_quarter (s : ℝ) : |squeeze s| < 1 / 4 ↔ |s| < 1 := by
  rw [abs_squeeze, div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith

theorem stretch_squeeze (s : ℝ) : stretch (squeeze s) = s := by
  have h : (0 : ℝ) < 1 + |s| := by positivity
  rw [stretch, abs_squeeze, squeeze]
  field_simp
  ring

theorem squeeze_stretch {r : ℝ} (hr : |r| < 1 / 2) : squeeze (stretch r) = r := by
  have h : (0 : ℝ) < 1 - 2 * |r| := by linarith
  have e : |stretch r| = 2 * |r| / (1 - 2 * |r|) := by
    rw [stretch, abs_div, abs_mul, abs_of_pos h, abs_two]
  rw [squeeze, e, stretch]
  field_simp
  ring

theorem continuous_squeeze : Continuous squeeze := by
  unfold squeeze
  exact Continuous.div continuous_id (by fun_prop) fun s => by positivity

/-- The height moved away from the middle line by the factor `1 + r`. -/
noncomputable def lift (y r : ℝ) : ℝ := y + r * (y - 3 * clamp (y - 1))

/-- The height brought back. -/
noncomputable def unlift (y r : ℝ) : ℝ :=
  (y + r * (3 * clamp ((y - 1 - r) / (1 - 2 * r)))) / (1 + r)

/-- A point of a slit, pushed sideways. -/
noncomputable def push (p : ↥slitSet × ℝ) : ℝ × ℝ :=
  (xco p.1 + squeeze p.2, lift (yco p.1) |squeeze p.2|)

theorem push_mem (p : ↥slitSet × ℝ) : push p ∈ rectangleLessDiamonds := by
  obtain ⟨⟨q, hq⟩, s⟩ := p
  have hs := abs_squeeze_lt s
  have hs' := abs_lt.1 hs
  have hn := abs_nonneg (squeeze s)
  have hx : 1 ≤ xco q + squeeze s ∧ xco q + squeeze s ≤ 4 := by
    rcases hq with h | h <;> rw [h] <;> constructor <;> linarith [hs'.1, hs'.2]
  refine ⟨by show 0 ≤ xco q + squeeze s; linarith, by show xco q + squeeze s ≤ 5; linarith,
    ?_, ?_, ?_, ?_⟩
  all_goals simp only [push, lift]
  all_goals rcases slit_y hq with ⟨h0, h1⟩ | ⟨h0, h1⟩
  all_goals
    first
      | rw [clamp_of_nonpos (by linarith : yco q - 1 ≤ 0)]
      | rw [clamp_of_one_le (by linarith : (1 : ℝ) ≤ yco q - 1)]
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · rcases hq with h | h <;> rw [h]
    · rw [show (3 / 2 + squeeze s - 3 / 2 : ℝ) = squeeze s by ring]
      nlinarith [neg_abs_le (yco q + |squeeze s| * (yco q - 3 * 0) - 3 / 2)]
    · nlinarith [abs_nonneg (yco q + |squeeze s| * (yco q - 3 * 0) - 3 / 2),
        le_abs_self (7 / 2 + squeeze s - 3 / 2)]
  · rcases hq with h | h <;> rw [h]
    · rw [show (3 / 2 + squeeze s - 3 / 2 : ℝ) = squeeze s by ring]
      nlinarith [le_abs_self (yco q + |squeeze s| * (yco q - 3 * 1) - 3 / 2)]
    · nlinarith [abs_nonneg (yco q + |squeeze s| * (yco q - 3 * 1) - 3 / 2),
        le_abs_self (7 / 2 + squeeze s - 3 / 2)]
  · rcases hq with h | h <;> rw [h]
    · nlinarith [abs_nonneg (yco q + |squeeze s| * (yco q - 3 * 0) - 3 / 2),
        neg_abs_le (3 / 2 + squeeze s - 7 / 2)]
    · rw [show (7 / 2 + squeeze s - 7 / 2 : ℝ) = squeeze s by ring]
      nlinarith [neg_abs_le (yco q + |squeeze s| * (yco q - 3 * 0) - 3 / 2)]
  · rcases hq with h | h <;> rw [h]
    · nlinarith [abs_nonneg (yco q + |squeeze s| * (yco q - 3 * 1) - 3 / 2),
        neg_abs_le (3 / 2 + squeeze s - 7 / 2)]
    · rw [show (7 / 2 + squeeze s - 7 / 2 : ℝ) = squeeze s by ring]
      nlinarith [le_abs_self (yco q + |squeeze s| * (yco q - 3 * 1) - 3 / 2)]

/-- In the columns the height stays off the middle band. -/
theorem band_y {q : Pants} (hq : q ∈ band) :
    |xco q - centre (xco q)| < 1 / 2 ∧
      (yco q ≤ 1 + |xco q - centre (xco q)| ∨ 2 - |xco q - centre (xco q)| ≤ yco q) := by
  obtain ⟨-, -, -, -, ha, hb⟩ := q.1.2
  rcases hq with h | h
  · have := abs_lt.1 h
    rw [centre_of_le (by linarith)]
    refine ⟨h, ?_⟩
    have ha' : 1 / 2 - |xco q - 3 / 2| ≤ |yco q - 3 / 2| := by
      have : 1 / 2 ≤ |xco q - 3 / 2| + |yco q - 3 / 2| := ha
      linarith
    rcases le_abs.1 ha' with h' | h'
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)
  · have := abs_lt.1 h
    rw [centre_of_ge (by linarith)]
    refine ⟨h, ?_⟩
    have hb' : 1 / 2 - |xco q - 7 / 2| ≤ |yco q - 3 / 2| := by
      have : 1 / 2 ≤ |xco q - 7 / 2| + |yco q - 3 / 2| := hb
      linarith
    rcases le_abs.1 hb' with h' | h'
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

/-- A point of a column, pulled back onto its slit. -/
noncomputable def pull (q : ↥band) : ℝ × ℝ :=
  (centre (xco q), unlift (yco q) |xco q - centre (xco q)|)

theorem unlift_facts {q : Pants} (hq : q ∈ band) :
    let r := |xco q - centre (xco q)|
    let y := unlift (yco q) r
    ((0 ≤ y ∧ y ≤ 1) ∨ (2 ≤ y ∧ y ≤ 3)) ∧ lift y r = yco q := by
  intro r y
  obtain ⟨-, -, h0, h3, -, -⟩ := q.1.2
  have h0' : 0 ≤ yco q := h0
  have h3' : yco q ≤ 3 := h3
  obtain ⟨hr, hy⟩ := band_y hq
  have hr0 : 0 ≤ r := abs_nonneg _
  have hd : 0 < 1 - 2 * r := by
    have : r < 1 / 2 := hr
    linarith
  have hp : 0 < 1 + r := by linarith
  rcases hy with h | h
  · have h' : yco q ≤ 1 + r := h
    have hm : clamp ((yco q - 1 - r) / (1 - 2 * r)) = 0 :=
      clamp_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
    have ey : y = yco q / (1 + r) := by simp [y, unlift, hm]
    have hy1 : y ≤ 1 := by rw [ey, div_le_one hp]; linarith
    have hy0 : 0 ≤ y := by rw [ey]; positivity
    refine ⟨Or.inl ⟨hy0, hy1⟩, ?_⟩
    rw [lift, clamp_of_nonpos (by linarith), ey]
    field_simp
    ring
  · have h' : 2 - r ≤ yco q := h
    have hm : clamp ((yco q - 1 - r) / (1 - 2 * r)) = 1 :=
      clamp_of_one_le (by rw [le_div_iff₀ hd]; linarith)
    have ey : y = (yco q + r * 3) / (1 + r) := by simp [y, unlift, hm]
    have hy1 : 2 ≤ y := by rw [ey, le_div_iff₀ hp]; linarith
    have hy3 : y ≤ 3 := by rw [ey, div_le_iff₀ hp]; linarith
    refine ⟨Or.inr ⟨hy1, hy3⟩, ?_⟩
    rw [lift, clamp_of_one_le (by linarith), ey]
    field_simp
    ring

theorem pull_mem (q : ↥band) : pull q ∈ rectangleLessDiamonds := by
  obtain ⟨hy, -⟩ := unlift_facts q.2
  have hc : centre (xco q) = 3 / 2 ∨ centre (xco q) = 7 / 2 := by
    rcases q.2 with h | h
    · exact Or.inl (centre_of_le (by have := abs_lt.1 h; linarith))
    · exact Or.inr (centre_of_ge (by have := abs_lt.1 h; linarith))
  unfold pull rectangleLessDiamonds
  simp only [mem_ofPred_eq]
  set y := unlift (yco q) |xco q - centre (xco q)|
  have habs : 1 / 2 ≤ |y - 3 / 2| := by
    rcases hy with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact le_abs.2 (Or.inr (by linarith))
    · exact le_abs.2 (Or.inl (by linarith))
  have hy0 : 0 ≤ y ∧ y ≤ 3 := by
    rcases hy with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> constructor <;> linarith
  rcases hc with h | h <;> rw [h] <;>
    refine ⟨by norm_num, by norm_num, hy0.1, hy0.2, ?_, ?_⟩ <;>
    linarith [abs_nonneg ((3 : ℝ) / 2 - 3 / 2), abs_nonneg ((3 : ℝ) / 2 - 7 / 2),
      abs_nonneg ((7 : ℝ) / 2 - 3 / 2), abs_nonneg ((7 : ℝ) / 2 - 7 / 2)]

/-- The slits times a line are the two columns. -/
noncomputable def collarHomeomorph : ↥slitSet × ℝ ≃ₜ ↥band where
  toFun p := ⟨(⟨push p, push_mem p⟩, p.1.1.2), by
    have h := abs_squeeze_lt p.2
    rcases p.1.2 with e | e
    · exact Or.inl (show |xco p.1 + squeeze p.2 - 3 / 2| < 1 / 2 by
        rw [e, show (3 / 2 + squeeze p.2 - 3 / 2 : ℝ) = squeeze p.2 by ring]; exact h)
    · exact Or.inr (show |xco p.1 + squeeze p.2 - 7 / 2| < 1 / 2 by
        rw [e, show (7 / 2 + squeeze p.2 - 7 / 2 : ℝ) = squeeze p.2 by ring]; exact h)⟩
  invFun q := (⟨(⟨pull q, pull_mem q⟩, q.1.2), by
    rcases q.2 with h | h
    · exact Or.inl (centre_of_le (by have := abs_lt.1 h; linarith))
    · exact Or.inr (centre_of_ge (by have := abs_lt.1 h; linarith))⟩,
    stretch (xco q - centre (xco q)))
  left_inv p := by
    obtain ⟨⟨q, hq⟩, s⟩ := p
    have hs := abs_squeeze_lt s
    have hs' := abs_lt.1 hs
    have hn := abs_nonneg (squeeze s)
    have hc : centre (xco q + squeeze s) = xco q := by
      rcases hq with h | h <;> rw [h]
      · exact centre_of_le (by linarith)
      · exact centre_of_ge (by linarith)
    have hy : unlift (lift (yco q) |squeeze s|) |squeeze s| = yco q := by
      rcases slit_y hq with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [lift, clamp_of_nonpos (by linarith), unlift,
          clamp_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith))]
        field_simp
        ring
      · rw [lift, clamp_of_one_le (by linarith), unlift,
          clamp_of_one_le (by rw [le_div_iff₀ (by linarith)]; nlinarith)]
        field_simp
        ring
    refine Prod.ext (Subtype.ext (Prod.ext (Subtype.ext (Prod.ext hc ?_)) rfl)) ?_
    · show unlift (lift (yco q) |squeeze s|)
        |xco q + squeeze s - centre (xco q + squeeze s)| = yco q
      rw [hc, add_sub_cancel_left, hy]
    · show stretch (xco q + squeeze s - centre (xco q + squeeze s)) = s
      rw [hc, add_sub_cancel_left, stretch_squeeze]
  right_inv q := by
    have e := squeeze_stretch (band_y q.2).1
    refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) rfl)
    · show centre (xco q) + squeeze (stretch (xco q - centre (xco q))) = xco q
      rw [e]; ring
    · show lift (unlift (yco q) |xco q - centre (xco q)|)
        |squeeze (stretch (xco q - centre (xco q)))| = yco q
      rw [e]
      exact (unlift_facts q.2).2
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)) _
    have hx : Continuous fun p : ↥slitSet × ℝ => xco p.1 :=
      continuous_xco.comp (continuous_subtype_val.comp continuous_fst)
    have hy : Continuous fun p : ↥slitSet × ℝ => yco p.1 :=
      continuous_yco.comp (continuous_subtype_val.comp continuous_fst)
    have hs : Continuous fun p : ↥slitSet × ℝ => squeeze p.2 :=
      continuous_squeeze.comp continuous_snd
    exact (hx.add hs).prodMk (hy.add (hs.abs.mul
      (hy.sub (continuous_const.mul (continuous_clamp.comp (hy.sub continuous_const))))))
  continuous_invFun := by
    have hx : Continuous fun q : ↥band => xco q := continuous_xco.comp continuous_subtype_val
    have hy : Continuous fun q : ↥band => yco q := continuous_yco.comp continuous_subtype_val
    have hc : Continuous fun q : ↥band => centre (xco q) :=
      continuous_const.add (continuous_const.mul (continuous_clamp.comp (hx.sub continuous_const)))
    have hr : Continuous fun q : ↥band => |xco q - centre (xco q)| := (hx.sub hc).abs
    have h1 : ∀ q : ↥band, 1 - 2 * |xco q - centre (xco q)| ≠ 0 := fun q => by
      have := (band_y q.2).1
      exact ne_of_gt (by linarith)
    refine Continuous.prodMk (Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _)
      (by fun_prop)) _) ((continuous_const.mul (hx.sub hc)).div
        (continuous_const.sub (continuous_const.mul hr)) h1)
    refine hc.prodMk ((hy.add (hr.mul (continuous_const.mul (continuous_clamp.comp
      (((hy.sub continuous_const).sub hr).div (continuous_const.sub (continuous_const.mul hr))
        h1))))).div (continuous_const.add hr) fun q => ?_)
    positivity

/-- The collar of the slits. -/
noncomputable def collar (p : ↥slitSet × ℝ) : Pants := collarHomeomorph p

theorem isOpenEmbedding_collar : Topology.IsOpenEmbedding collar :=
  isOpen_band.isOpenEmbedding_subtypeVal.comp collarHomeomorph.isOpenEmbedding

theorem collar_zero (q : ↥slitSet) : collar (q, 0) = q := by
  refine Prod.ext (Subtype.ext (Prod.ext ?_ ?_)) rfl
  · show xco q + squeeze 0 = q.1.1.1.1
    simp [squeeze, xco]
  · show lift (yco q) |squeeze 0| = q.1.1.1.2
    simp [squeeze, lift, yco]

theorem collar_snd (p : ↥slitSet × ℝ) : (collar p).2 = p.1.1.2 := rfl

/-- The middle of the collar is the set `|x - 3/2| < 1/4` or `|x - 7/2| < 1/4`. -/
theorem collar_image_middle :
    collar '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} =
      {q | |xco q - 3 / 2| < 1 / 4 ∨ |xco q - 7 / 2| < 1 / 4} := by
  ext q
  constructor
  · rintro ⟨⟨⟨x, hx⟩, s⟩, hs, rfl⟩
    have h := (abs_squeeze_lt_quarter s).2 (abs_lt.2 hs)
    rcases hx with e | e
    · refine Or.inl (show |xco x + squeeze s - 3 / 2| < 1 / 4 from ?_)
      rw [e, show (3 / 2 + squeeze s - 3 / 2 : ℝ) = squeeze s by ring]; exact h
    · refine Or.inr (show |xco x + squeeze s - 7 / 2| < 1 / 4 from ?_)
      rw [e, show (7 / 2 + squeeze s - 7 / 2 : ℝ) = squeeze s by ring]; exact h
  · intro h
    have hb : q ∈ band := h.imp (fun h => lt_trans h (by norm_num)) fun h => lt_trans h (by norm_num)
    refine ⟨collarHomeomorph.symm ⟨q, hb⟩, ?_,
      congrArg Subtype.val (collarHomeomorph.apply_symm_apply _)⟩
    have e : |xco q - centre (xco q)| < 1 / 4 := by
      rcases h with h | h
      · rw [centre_of_le (by have := abs_lt.1 h; linarith)]; exact h
      · rw [centre_of_ge (by have := abs_lt.1 h; linarith)]; exact h
    have hs : squeeze (stretch (xco q - centre (xco q))) = xco q - centre (xco q) :=
      squeeze_stretch (lt_trans e (by norm_num))
    exact abs_lt.1 ((abs_squeeze_lt_quarter _).1
      (show |squeeze (stretch (xco q - centre (xco q)))| < 1 / 4 by rw [hs]; exact e))

/-! ### One slit -/

/-- The centre of the slit `i`. -/
noncomputable def slitX (i : Bool × Bool) : ℝ := if i.1 then 7 / 2 else 3 / 2

/-- The height of the point `u` of the slit `i`, from the long side to the diamond. -/
noncomputable def slitY (i : Bool × Bool) (u : unitInterval) : ℝ :=
  if i.2 then 3 - u else u

theorem slitPoint_mem (i : Bool × Bool) (u : unitInterval) :
    (slitX i, slitY i u) ∈ rectangleLessDiamonds := by
  have := u.2.1; have := u.2.2
  have hy : 1 / 2 ≤ |slitY i u - 3 / 2| := by
    unfold slitY
    split
    · exact le_abs.2 (Or.inl (by linarith))
    · exact le_abs.2 (Or.inr (by linarith))
  obtain ⟨a, b⟩ := i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases a <;> simp [slitX] <;> norm_num
  · cases a <;> simp [slitX] <;> norm_num
  · cases b <;> simp [slitY] <;> linarith
  · cases b <;> simp [slitY] <;> linarith
  · linarith [abs_nonneg (slitX (a, b) - 3 / 2)]
  · linarith [abs_nonneg (slitX (a, b) - 7 / 2)]

/-- The square of the slit `i`, in the union of the slits. -/
noncomputable def slitSquare (i : Bool × Bool) (p : unitInterval × unitInterval) : ↥slitSet :=
  ⟨(⟨_, slitPoint_mem i p.1⟩, p.2), by
    obtain ⟨a, b⟩ := i
    cases a
    · exact Or.inl rfl
    · exact Or.inr rfl⟩

theorem continuous_slitSquare (i : Bool × Bool) : Continuous (slitSquare i) := by
  refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk
    (continuous_const.prodMk ?_) _) continuous_snd) _
  obtain ⟨a, b⟩ := i
  cases b <;> simp [slitY] <;> fun_prop

theorem injective_slitSquare (i : Bool × Bool) : Function.Injective (slitSquare i) := by
  intro p q h
  have h1 : slitY i p.1 = slitY i q.1 := congrArg (fun z : ↥slitSet => yco z.1) h
  have h2 : p.2 = q.2 := congrArg (fun z : ↥slitSet => z.1.2) h
  refine Prod.ext (Subtype.ext ?_) h2
  obtain ⟨a, b⟩ := i
  cases b <;> simp [slitY] at h1 <;> linarith

/-- Where the slit `i` lies. -/
def IsAt (i : Bool × Bool) (q : Pants) : Prop :=
  (if i.1 then 5 / 2 < xco q else xco q < 5 / 2) ∧
    (if i.2 then 3 / 2 < yco q else yco q < 3 / 2)

theorem range_slitSquare (i : Bool × Bool) :
    range (slitSquare i) = {q | IsAt i q.1} := by
  ext ⟨q, hq⟩
  constructor
  · rintro ⟨⟨u, t⟩, e⟩
    rw [← e]
    have := u.2.1; have := u.2.2
    obtain ⟨a, b⟩ := i
    cases a <;> cases b <;>
      simp [slitSquare, IsAt, slitX, slitY, xco, yco] <;> constructor <;> linarith
  · rintro ⟨hx, hy⟩
    have hxx : xco q = slitX i := by
      obtain ⟨a, b⟩ := i
      cases a <;> simp [slitX] at hx ⊢ <;> rcases hq with h | h <;> linarith
    have hyy : ∃ u : unitInterval, yco q = slitY i u := by
      obtain ⟨a, b⟩ := i
      cases b <;> simp [slitY] at hy ⊢ <;> rcases slit_y hq with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · exact ⟨h0, h1⟩
      · exfalso; linarith
      · exfalso; linarith
      · exact ⟨3 - yco q, ⟨by linarith, by linarith⟩, by ring⟩
    obtain ⟨u, hu⟩ := hyy
    exact ⟨(u, q.2), Subtype.ext (Prod.ext (Subtype.ext (Prod.ext hxx.symm hu.symm)) rfl)⟩

theorem isOpenEmbedding_slitSquare (i : Bool × Bool) :
    Topology.IsOpenEmbedding (slitSquare i) := by
  have : CompactSpace (unitInterval × unitInterval) := inferInstance
  refine ⟨((continuous_slitSquare i).isClosedEmbedding (injective_slitSquare i)).isEmbedding, ?_⟩
  rw [range_slitSquare]
  have hx : Continuous fun q : ↥slitSet => xco q.1 := continuous_xco.comp continuous_subtype_val
  have hy : Continuous fun q : ↥slitSet => yco q.1 := continuous_yco.comp continuous_subtype_val
  obtain ⟨a, b⟩ := i
  cases a <;> cases b <;> simp only [IsAt, Bool.false_eq_true, if_false, if_true] <;>
    exact IsOpen.inter (by first
      | exact isOpen_lt hx continuous_const
      | exact isOpen_lt continuous_const hx) (by first
      | exact isOpen_lt hy continuous_const
      | exact isOpen_lt continuous_const hy)

/-- The collar of the slit `i`. -/
noncomputable def slitCollar (i : Bool × Bool) (p : (unitInterval × unitInterval) × ℝ) : Pants :=
  collar (slitSquare i p.1, p.2)

theorem isOpenEmbedding_slitCollar (i : Bool × Bool) : Topology.IsOpenEmbedding (slitCollar i) :=
  isOpenEmbedding_collar.comp ((isOpenEmbedding_slitSquare i).prodMap .id)

/-- The slit `i`. -/
def slit (i : Bool × Bool) : Set Pants := {q | q ∈ slitSet ∧ IsAt i q}

theorem range_slitCollar_zero (i : Bool × Bool) :
    range (fun p => slitCollar i (p, 0)) = slit i := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    show collar (slitSquare i p, 0) ∈ slit i
    rw [collar_zero]
    exact ⟨(slitSquare i p).2, (range_slitSquare i).le ⟨p, rfl⟩⟩
  · rintro ⟨hq, hi⟩
    obtain ⟨p, hp⟩ := (range_slitSquare i).ge (show (⟨q, hq⟩ : ↥slitSet) ∈ {z | IsAt i z.1} from hi)
    exact ⟨p, by show collar (slitSquare i p, 0) = q; rw [hp, collar_zero]⟩

theorem iUnion_slit : (⋃ i, slit i) = slitSet := by
  refine Subset.antisymm (iUnion_subset fun i q h => h.1) fun q hq => ?_
  refine mem_iUnion.2 ⟨(decide (5 / 2 < xco q), decide (3 / 2 < yco q)), hq, ?_, ?_⟩
  · by_cases h : 5 / 2 < xco q <;> simp [h]
    rcases hq with e | e <;> linarith
  · by_cases h : 3 / 2 < yco q <;> simp [h]
    rcases slit_y hq with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> linarith

theorem disjoint_slit {i j : Bool × Bool} (h : i ≠ j) : Disjoint (slit i) (slit j) := by
  refine Set.disjoint_left.2 fun q hi hj => h ?_
  obtain ⟨a, b⟩ := i
  obtain ⟨a', b'⟩ := j
  obtain ⟨-, h1, h2⟩ := hi
  obtain ⟨-, h1', h2'⟩ := hj
  refine Prod.ext ?_ ?_
  · cases a <;> cases a' <;> simp at h1 h1' ⊢ <;> linarith
  · cases b <;> cases b' <;> simp at h2 h2' ⊢ <;> linarith

/-! ### The three pieces -/

/-- The half width of the part taken away at a height. -/
noncomputable def gap (y : ℝ) : ℝ := max (1 / 4) (1 / 2 - |y - 3 / 2|)

/-- The left ends of the pieces. -/
noncomputable def left : Fin 3 → ℝ → ℝ
  | 0, _ => 0
  | 1, y => 3 / 2 + gap y
  | 2, y => 7 / 2 + gap y

/-- The right ends of the pieces. -/
noncomputable def right : Fin 3 → ℝ → ℝ
  | 0, y => 3 / 2 - gap y
  | 1, y => 7 / 2 - gap y
  | 2, _ => 5

theorem gap_bounds (y : ℝ) : 1 / 4 ≤ gap y ∧ gap y ≤ 1 / 2 :=
  ⟨le_max_left _ _, max_le (by norm_num) (by linarith [abs_nonneg (y - 3 / 2)])⟩

theorem left_lt_right (j : Fin 3) (y : ℝ) : left j y < right j y := by
  have := gap_bounds y
  fin_cases j <;> simp [left, right] <;> linarith

/-- The piece `j`. -/
def piece (j : Fin 3) : Set Pants :=
  {q | left j (yco q) ≤ xco q ∧ xco q ≤ right j (yco q)}

/-- The point of the piece `j` with given coordinates. -/
noncomputable def piecePoint (j : Fin 3) (p : unitInterval × unitInterval) : ℝ × ℝ :=
  (left j (3 * p.2) + p.1 * (right j (3 * p.2) - left j (3 * p.2)), 3 * p.2)

theorem piecePoint_between (j : Fin 3) (p : unitInterval × unitInterval) :
    left j (3 * p.2) ≤ (piecePoint j p).1 ∧ (piecePoint j p).1 ≤ right j (3 * p.2) := by
  have := p.1.2.1; have := p.1.2.2
  have := left_lt_right j (3 * p.2)
  constructor <;> simp only [piecePoint] <;> nlinarith

theorem mem_of_between {j : Fin 3} {x y : ℝ} (h0 : 0 ≤ y) (h3 : y ≤ 3)
    (hl : left j y ≤ x) (hr : x ≤ right j y) : (x, y) ∈ rectangleLessDiamonds := by
  have hg := gap_bounds y
  have hg' : 1 / 2 - |y - 3 / 2| ≤ gap y := le_max_right _ _
  have := abs_nonneg (y - 3 / 2)
  refine ⟨?_, ?_, h0, h3, ?_, ?_⟩ <;> fin_cases j <;> simp [left, right] at hl hr ⊢ <;>
    linarith [le_abs_self (x - 3 / 2), neg_abs_le (x - 3 / 2), le_abs_self (x - 7 / 2),
      neg_abs_le (x - 7 / 2)]

/-- A piece is a product over a square. -/
noncomputable def pieceMap (j : Fin 3) (p : (unitInterval × unitInterval) × unitInterval) :
    Pants :=
  (⟨piecePoint j p.1, mem_of_between (by linarith [p.1.2.2.1] : (0 : ℝ) ≤ 3 * p.1.2)
    (by linarith [p.1.2.2.2]) (piecePoint_between j p.1).1 (piecePoint_between j p.1).2⟩, p.2)

theorem continuous_pieceMap (j : Fin 3) : Continuous (pieceMap j) := by
  refine Continuous.prodMk (Continuous.subtype_mk ?_ _) continuous_snd
  have hg : Continuous gap := by unfold gap; fun_prop
  have hl : Continuous (left j) :=
    match j with
    | 0 => continuous_const
    | 1 => continuous_const.add hg
    | 2 => continuous_const.add hg
  have hr : Continuous (right j) :=
    match j with
    | 0 => continuous_const.sub hg
    | 1 => continuous_const.sub hg
    | 2 => continuous_const
  unfold piecePoint
  fun_prop

theorem injective_pieceMap (j : Fin 3) : Function.Injective (pieceMap j) := by
  rintro ⟨⟨u, v⟩, t⟩ ⟨⟨u', v'⟩, t'⟩ h
  have hy : (3 : ℝ) * v = 3 * v' := congrArg yco h
  obtain rfl : v = v' := Subtype.ext (by linarith)
  have hx : left j (3 * v) + u * (right j (3 * v) - left j (3 * v)) =
      left j (3 * v) + u' * (right j (3 * v) - left j (3 * v)) := congrArg xco h
  obtain rfl : u = u' := Subtype.ext
    (mul_right_cancel₀ (sub_pos.2 (left_lt_right j _)).ne' (add_left_cancel hx))
  obtain rfl : t = t' := congrArg Prod.snd h
  rfl

theorem range_pieceMap (j : Fin 3) : range (pieceMap j) = piece j := by
  ext q
  constructor
  · rintro ⟨p, rfl⟩
    exact piecePoint_between j p.1
  · rintro ⟨hl, hr⟩
    obtain ⟨-, -, h0, h3, -, -⟩ := q.1.2
    let v : unitInterval := ⟨yco q / 3, by unfold yco; linarith, by unfold yco; linarith⟩
    have hv : 3 * (v : ℝ) = yco q := by simp [v]; ring
    have hd := sub_pos.2 (left_lt_right j (yco q))
    let u : unitInterval := ⟨(xco q - left j (yco q)) / (right j (yco q) - left j (yco q)),
      div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
    refine ⟨((u, v), q.2), Prod.ext (Subtype.ext (Prod.ext ?_ hv)) rfl⟩
    show left j (3 * v) + u * (right j (3 * v) - left j (3 * v)) = xco q
    simp only [hv, u]
    field_simp
    ring

theorem exists_piece {q : Pants} (h : q ∉ {q | |xco q - 3 / 2| < 1 / 4 ∨ |xco q - 7 / 2| < 1 / 4}) :
    ∃ j, q ∈ piece j := by
  simp only [mem_ofPred_eq, not_or, not_lt] at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨hx0, hx5, -, -, ha, hb⟩ := q.1.2
  have hg : ∀ c, (1 : ℝ) / 4 ≤ |xco q - c| → 1 / 2 ≤ |xco q - c| + |yco q - 3 / 2| →
      gap (yco q) ≤ |xco q - c| := fun c e e' => max_le e (by linarith)
  have g1 := hg _ h1 ha
  have g2 := hg _ h2 hb
  have := gap_bounds (yco q)
  have hx0' : 0 ≤ xco q := hx0
  have hx5' : xco q ≤ 5 := hx5
  rcases le_abs.1 g1 with a | a
  · rcases le_abs.1 g2 with b | b
    · exact ⟨2, show 7 / 2 + gap (yco q) ≤ _ by linarith, hx5'⟩
    · exact ⟨1, show 3 / 2 + gap (yco q) ≤ _ by linarith, show _ ≤ 7 / 2 - gap (yco q) by linarith⟩
  · exact ⟨0, hx0', show _ ≤ 3 / 2 - gap (yco q) by linarith⟩

/-- A piece is a component of what the middle of the collar leaves. -/
theorem connectedComponentIn_eq_piece {q : Pants} {j : Fin 3} (hq : q ∈ piece j) :
    connectedComponentIn {q | |xco q - 3 / 2| < 1 / 4 ∨ |xco q - 7 / 2| < 1 / 4}ᶜ q =
      piece j := by
  set R : Set Pants := {q | |xco q - 3 / 2| < 1 / 4 ∨ |xco q - 7 / 2| < 1 / 4}ᶜ
  have hsub : ∀ k, piece k ⊆ R := by
    intro k z ⟨hl, hr⟩
    have := gap_bounds (yco z)
    intro hz
    rcases hz with hz | hz <;> have := abs_lt.1 hz <;> fin_cases k <;>
      simp [left, right] at hl hr <;> linarith
  have hconn : IsPreconnected (piece j) :=
    range_pieceMap j ▸ (isPreconnected_range (continuous_pieceMap j))
  refine Subset.antisymm ?_ (hconn.subset_connectedComponentIn hq (hsub j))
  intro z hz
  have hzR : z ∈ R := connectedComponentIn_subset _ _ hz
  obtain ⟨k, hk⟩ := exists_piece hzR
  have hq' : q ∈ connectedComponentIn R q := mem_connectedComponentIn (hsub j hq)
  have side : ∀ c : ℝ, c = 3 / 2 ∨ c = 7 / 2 → ¬ (xco q ≤ c ∧ c ≤ xco z) ∧
      ¬ (xco z ≤ c ∧ c ≤ xco q) := by
    intro c hc
    have no : ∀ w ∈ connectedComponentIn R q, xco w ≠ c := fun w hw e => by
      refine connectedComponentIn_subset _ _ hw ?_
      rcases hc with rfl | rfl
      · exact Or.inl (by rw [e, sub_self, abs_zero]; norm_num)
      · exact Or.inr (by rw [e, sub_self, abs_zero]; norm_num)
    constructor <;> rintro ⟨h1, h2⟩
    · obtain ⟨w, hw, e⟩ := isPreconnected_connectedComponentIn.intermediate_value hq' hz
        continuous_xco.continuousOn ⟨h1, h2⟩
      exact no w hw e
    · obtain ⟨w, hw, e⟩ := isPreconnected_connectedComponentIn.intermediate_value hz hq'
        continuous_xco.continuousOn ⟨h1, h2⟩
      exact no w hw e
  obtain ⟨a1, a2⟩ := side _ (Or.inl rfl)
  obtain ⟨b1, b2⟩ := side _ (Or.inr rfl)
  obtain ⟨hl, hr⟩ := hq
  obtain ⟨hl', hr'⟩ := hk
  have := gap_bounds (yco q)
  have := gap_bounds (yco z)
  suffices k = j from this ▸ ⟨hl', hr'⟩
  fin_cases j <;> fin_cases k <;> simp [left, right] at hl hr hl' hr' ⊢
  all_goals first
    | exact a1 ⟨by linarith, by linarith⟩ | exact a2 ⟨by linarith, by linarith⟩
    | exact b1 ⟨by linarith, by linarith⟩ | exact b2 ⟨by linarith, by linarith⟩

/-! ### The boundary -/

/-- The sides of the rectangle and of the diamonds, and the two ends. -/
def rim : Set Pants :=
  {q | q.2 = 0 ∨ q.2 = 1 ∨ xco q = 0 ∨ xco q = 5 ∨ yco q = 0 ∨ yco q = 3 ∨
    |xco q - 3 / 2| + |yco q - 3 / 2| = 1 / 2 ∨ |xco q - 7 / 2| + |yco q - 3 / 2| = 1 / 2}

theorem isClosed_rim : IsClosed rim := by
  have hx := continuous_xco
  have hy := continuous_yco
  exact (isClosed_eq continuous_snd continuous_const).union <|
    (isClosed_eq continuous_snd continuous_const).union <|
    (isClosed_eq hx continuous_const).union <| (isClosed_eq hx continuous_const).union <|
    (isClosed_eq hy continuous_const).union <| (isClosed_eq hy continuous_const).union <|
    (isClosed_eq ((hx.sub continuous_const).abs.add (hy.sub continuous_const).abs)
      continuous_const).union
    (isClosed_eq ((hx.sub continuous_const).abs.add (hy.sub continuous_const).abs)
      continuous_const)

/-- The space of the points `(x, y, t)` with `(x, y, t)` off the rim. -/
def interiorPoints : Set ((ℝ × ℝ) × ℝ) :=
  {p | 0 < p.1.1 ∧ p.1.1 < 5 ∧ 0 < p.1.2 ∧ p.1.2 < 3 ∧
    1 / 2 < |p.1.1 - 3 / 2| + |p.1.2 - 3 / 2| ∧ 1 / 2 < |p.1.1 - 7 / 2| + |p.1.2 - 3 / 2| ∧
    0 < p.2 ∧ p.2 < 1}

/-- The boundary of the pants times an interval lies in the rim. -/
theorem boundary_subset_rim : boundary 3 Pants ⊆ rim := by
  intro q hq
  by_contra hr
  let f : Pants → (ℝ × ℝ) × ℝ := fun z => (z.1.1, (z.2 : ℝ))
  have hf : Topology.IsEmbedding f :=
    Topology.IsEmbedding.subtypeVal.prodMap Topology.IsEmbedding.subtypeVal
  have cx : Continuous fun p : (ℝ × ℝ) × ℝ => p.1.1 := by fun_prop
  have cy : Continuous fun p : (ℝ × ℝ) × ℝ => p.1.2 := by fun_prop
  have cd : ∀ c, Continuous fun p : (ℝ × ℝ) × ℝ => |p.1.1 - c| + |p.1.2 - 3 / 2| := fun c =>
    (cx.sub continuous_const).abs.add (cy.sub continuous_const).abs
  have hO : IsOpen interiorPoints :=
    (isOpen_lt continuous_const cx).inter <| (isOpen_lt cx continuous_const).inter <|
    (isOpen_lt continuous_const cy).inter <| (isOpen_lt cy continuous_const).inter <|
    (isOpen_lt continuous_const (cd _)).inter <| (isOpen_lt continuous_const (cd _)).inter <|
    (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)
  let U : TopologicalSpace.Opens Pants := ⟨f ⁻¹' interiorPoints, hO.preimage hf.continuous⟩
  have hqU : q ∈ U := by
    obtain ⟨a, b, c, d, e, g⟩ := q.1.2
    simp only [rim, mem_ofPred_eq, not_or] at hr
    obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7⟩ := hr
    exact ⟨lt_of_le_of_ne a (Ne.symm r2), lt_of_le_of_ne b r3, lt_of_le_of_ne c (Ne.symm r4),
      lt_of_le_of_ne d r5, lt_of_le_of_ne e (Ne.symm r6), lt_of_le_of_ne g (Ne.symm r7),
      lt_of_le_of_ne q.2.2.1 (fun h => r0 (Subtype.ext h.symm)),
      lt_of_le_of_ne q.2.2.2 (fun h => r1 (Subtype.ext h))⟩
  let e3 : (ℝ × ℝ) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (by simp)).toHomeomorph
  have hr' : Topology.IsOpenEmbedding fun z : U => e3 (f z) := by
    refine e3.isOpenEmbedding.comp ⟨hf.comp Topology.IsEmbedding.subtypeVal, ?_⟩
    convert hO using 1
    refine Subset.antisymm (range_subset_iff.2 fun z => z.2) fun p hp => ?_
    obtain ⟨a, b, c, d, e, g, t0, t1⟩ := hp
    exact ⟨⟨(⟨p.1, a.le, b.le, c.le, d.le, e.le, g.le⟩, ⟨p.2, t0.le, t1.le⟩),
      show _ ∈ interiorPoints from ⟨a, b, c, d, e, g, t0, t1⟩⟩, rfl⟩
  have : Nonempty U := ⟨⟨q, hqU⟩⟩
  refine notMem_boundary_of_mem_source ((U.openPartialHomeomorphSubtypeCoe this).symm.trans
    (hr'.toOpenPartialHomeomorph _)) ?_ hq
  simp [hqU]

/-- The coordinate that is `0` on the outer side of the rectangle and `1` on the diamonds. -/
noncomputable def depth (q : Pants) : ℝ :=
  min 1 (min (yco q) (min (3 - yco q) (min (xco q) (5 - xco q))))

/-- The map to the plane in which the squares of the slits go once around `0`. -/
noncomputable def depthMap : C(Pants, ℂ) where
  toFun q := (((2 * depth q - 1 : ℝ)) : ℂ) + ((2 * (q.2 : ℝ) - 1 : ℝ) : ℂ) * Complex.I
  continuous_toFun := by
    have hx := continuous_xco
    have hy := continuous_yco
    unfold depth
    fun_prop

theorem depthMap_ne_zero {q : Pants} (hq : q ∈ rim) : depthMap q ≠ 0 := by
  intro h
  have h1 : 2 * depth q - 1 = 0 := by
    have := congrArg Complex.re h
    simpa [depthMap] using this
  have h2 : 2 * (q.2 : ℝ) - 1 = 0 := by
    have := congrArg Complex.im h
    simpa [depthMap] using this
  obtain ⟨a, b, c, d, -, -⟩ := q.1.2
  have a' : 0 ≤ xco q := a
  have b' : xco q ≤ 5 := b
  have c' : 0 ≤ yco q := c
  have d' : yco q ≤ 3 := d
  have m1 : depth q ≤ yco q := (min_le_right _ _).trans (min_le_left _ _)
  have m2 : depth q ≤ 3 - yco q :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have m3 : depth q ≤ xco q := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have m4 : depth q ≤ 5 - xco q := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  have hole : ∀ e : ℝ, e = 3 / 2 ∨ e = 7 / 2 → |xco q - e| + |yco q - 3 / 2| = 1 / 2 → False := by
    intro e he h
    have := abs_nonneg (xco q - e); have := abs_nonneg (yco q - 3 / 2)
    have := abs_le.1 (show |xco q - e| ≤ 1 / 2 by linarith)
    have := abs_le.1 (show |yco q - 3 / 2| ≤ 1 / 2 by linarith)
    have : depth q = 1 := by
      refine min_eq_left (le_min (by linarith) (le_min (by linarith) (le_min ?_ ?_))) <;>
        rcases he with rfl | rfl <;> linarith
    linarith
  rcases hq with e | e | e | e | e | e | e | e
  · rw [e] at h2; norm_num at h2
  · rw [e] at h2; norm_num at h2
  · linarith
  · linarith
  · linarith
  · linarith
  · exact hole _ (Or.inl rfl) e
  · exact hole _ (Or.inr rfl) e

theorem depthMap_slitCollar (i : Bool × Bool) (p : unitInterval × unitInterval) :
    depthMap (slitCollar i (p, 0)) = centred p := by
  show depthMap (collar (slitSquare i p, 0)) = _
  rw [collar_zero]
  have := p.1.2.1; have := p.1.2.2
  have hd : depth (slitSquare i p).1 = p.1 := by
    show min 1 (min (slitY i p.1) (min (3 - slitY i p.1) (min (slitX i) (5 - slitX i)))) = p.1
    have hx : 3 / 2 ≤ min (slitX i) (5 - slitX i) := by
      obtain ⟨a, b⟩ := i
      cases a <;> simp [slitX] <;> norm_num
    obtain ⟨a, b⟩ := i
    cases b <;> simp only [slitY, Bool.false_eq_true, if_false, if_true]
    · exact le_antisymm ((min_le_right _ _).trans (min_le_left _ _))
        (le_min (by linarith) (le_min le_rfl (le_min (by linarith) (by linarith))))
    · exact le_antisymm ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_left _ _).trans (by linarith))))
        (le_min (by linarith) (le_min (by linarith) (le_min (by linarith) (by linarith))))
  refine Complex.ext ?_ ?_
  · simp [depthMap, centred, hd]
  · simp [depthMap, centred, slitSquare]

/-- The squares of the slits are not parallel into the boundary. -/
theorem not_parallel_slit (i : Bool × Bool) {P : Set Pants} (hP : P ⊆ rim)
    (g : (unitInterval × unitInterval) × unitInterval → Pants) (hg : Continuous g)
    (h0 : ∀ p, g (p, 0) = slitCollar i (p, 0))
    (hh : ∀ p s, (p.2 = 0 ∨ p.2 = 1) → g (p, s) ∈ P)
    (hv : ∀ p s, (p.1 = 0 ∨ p.1 = 1) → g (p, s) ∈ closure (boundary 3 Pants \ P))
    (ht : ∀ p, g (p, 1) ∈ boundary 3 Pants) : False :=
  not_parallel depthMap (fun _ h => depthMap_ne_zero h) g hg
    (fun p => by rw [h0, depthMap_slitCollar]) (fun p s h => hP (hh p s h))
    (fun p s h => closure_minimal (sdiff_subset.trans boundary_subset_rim) isClosed_rim (hv p s h))
    fun p => boundary_subset_rim (ht p)

/-! ### Two independent loops -/

/-- The centre of the diamond `b`. -/
noncomputable def holeX (b : Bool) : ℝ := if b then 7 / 2 else 3 / 2

/-- The loop around the diamond `b`, on the bottom. -/
noncomputable def loop (b : Bool) : C(Circle, Pants) where
  toFun z := (⟨(holeX b + 3 / 5 * (z : ℂ).re, 3 / 2 + 3 / 5 * (z : ℂ).im), by
    have hr := (Complex.abs_re_le_norm (z : ℂ)).trans (Circle.norm_coe z).le
    have hi := (Complex.abs_im_le_norm (z : ℂ)).trans (Circle.norm_coe z).le
    have h1 : 1 ≤ |(z : ℂ).re| + |(z : ℂ).im| := by
      calc (1 : ℝ) = ‖(z : ℂ)‖ := (Circle.norm_coe z).symm
        _ ≤ _ := Complex.norm_le_abs_re_add_abs_im _
    have key : ∀ r : ℝ, |3 / 5 * r| = 3 / 5 * |r| := fun r => by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 5)]
    have hr' := abs_le.1 hr
    have hi' := abs_le.1 hi
    cases b <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [holeX, Bool.false_eq_true, if_false, if_true,
        add_sub_cancel_left, key] <;>
      linarith [le_abs_self (7 / 2 + 3 / 5 * (z : ℂ).re - 3 / 2),
        neg_abs_le (3 / 2 + 3 / 5 * (z : ℂ).re - 7 / 2), abs_nonneg (z : ℂ).im]⟩, 0)
  continuous_toFun := by fun_prop

/-- The position seen from the diamond `b`. -/
noncomputable def fromHole (b : Bool) (q : Pants) : ℂ := ⟨xco q - holeX b, yco q - 3 / 2⟩

theorem fromHole_ne_zero (b : Bool) (q : Pants) : fromHole b q ≠ 0 := by
  intro h
  obtain ⟨-, -, -, -, ha, hb⟩ := q.1.2
  have h1 : xco q - holeX b = 0 := congrArg Complex.re h
  have h2 : yco q - 3 / 2 = 0 := congrArg Complex.im h
  have h2' : |q.1.1.2 - 3 / 2| = 0 := by rw [show q.1.1.2 - 3 / 2 = 0 from h2, abs_zero]
  cases b
  · rw [show |q.1.1.1 - 3 / 2| = 0 by rw [show q.1.1.1 - 3 / 2 = 0 from h1, abs_zero]] at ha
    linarith
  · rw [show |q.1.1.1 - 7 / 2| = 0 by rw [show q.1.1.1 - 7 / 2 = 0 from h1, abs_zero]] at hb
    linarith

theorem continuous_fromHole (b : Bool) : Continuous (fromHole b) :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_xco.sub continuous_const).prodMk (continuous_yco.sub continuous_const))

/-- The direction from the diamond `b`. -/
noncomputable def winding (b : Bool) : C(Pants, Circle) :=
  Circle.ofNonzero.comp ⟨fun q => ⟨fromHole b q, fromHole_ne_zero b q⟩,
    (continuous_fromHole b).subtype_mk _⟩

theorem winding_comp_loop (b : Bool) : (winding b).comp (loop b) = ContinuousMap.id Circle := by
  ext z
  show fromHole b (loop b z) / ‖fromHole b (loop b z)‖ = (z : ℂ)
  have e : fromHole b (loop b z) = ((3 / 5 : ℝ) : ℂ) * (z : ℂ) := by
    refine Complex.ext ?_ ?_
    · simp [fromHole, loop, xco]
    · simp [fromHole, loop, yco]
  rw [e, norm_mul, Circle.norm_coe, Complex.norm_real]
  norm_num

theorem winding_comp_other :
    ((winding true).comp (loop false)).Homotopic (1 : C(Circle, Circle)) := by
  have hneg : ∀ z : Circle, (fromHole true (loop false z)).re < 0 := fun z => by
    have := abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans (Circle.norm_coe z).le)
    simp [fromHole, loop, xco, holeX]
    linarith
  let h : unitInterval × Circle → ℂ := fun p =>
    (1 - (p.1 : ℂ)) * fromHole true (loop false p.2) + (p.1 : ℂ) * (-1)
  have hh : ∀ p, h p ≠ 0 := fun p e => by
    have e' := congrArg Complex.re e
    have := hneg p.2; have := p.1.2.1; have := p.1.2.2
    simp [h] at e'
    rcases (show (0 : ℝ) ≤ p.1 by assumption).eq_or_lt with h0 | h0
    · rw [← h0] at e'
      linarith
    · nlinarith
  have hc : Continuous h := by
    have := continuous_fromHole true
    fun_prop
  let m1 : {z : ℂ // z ≠ 0} := ⟨-1, by norm_num⟩
  have H : ((winding true).comp (loop false)).Homotopic
      (ContinuousMap.const Circle (Circle.ofNonzero m1)) := ⟨{
    toContinuousMap := Circle.ofNonzero.comp ⟨fun p => ⟨h p, hh p⟩, hc.subtype_mk _⟩
    map_zero_left := fun z => Circle.ext (by
      show h (0, z) / ‖h (0, z)‖ = fromHole true (loop false z) / ‖fromHole true (loop false z)‖
      simp [h])
    map_one_left := fun z => Circle.ext (by
      show h (1, z) / ‖h (1, z)‖ = ((-1 : ℂ) / ‖(-1 : ℂ)‖)
      simp [h]) }⟩
  exact H.trans (ContinuousMap.homotopic_const_one (X := Circle) (Circle.ofNonzero m1))

/-- Equal maps are homotopic. -/
theorem homotopic_of_eq {f g : C(Circle, Circle)} (h : f = g) : f.Homotopic g :=
  h ▸ ContinuousMap.Homotopic.refl f

/-- The identity does not factor through the circle up to homotopy: there are two independent
loops. -/
theorem not_factor_through_circle (p : C(Pants, Circle)) (j : C(Circle, Pants)) :
    ¬ (ContinuousMap.id Pants).Homotopic (j.comp p) := by
  intro H
  have e₀ := Circle.homeomorphEuclideanSphere.symm
  let ι : C(Circle, Circle) := (Homeomorph.refl Circle : C(Circle, Circle))
  have deg : ∀ f : C(Circle, Circle), ∃ n : ℤ, f.Homotopic (ι ^ n) :=
    fun f => SphereCollapse.exists_homotopic_zpow one_pos e₀ (Homeomorph.refl Circle) f
  have uniq : ∀ {m n : ℤ}, (ι ^ m).Homotopic (ι ^ n) → m = n :=
    fun {m n} h => SphereCollapse.eq_of_homotopic_zpow one_pos e₀ (Homeomorph.refl Circle) h
  obtain ⟨n₀, hn₀⟩ := deg ((winding false).comp j)
  obtain ⟨n₁, hn₁⟩ := deg ((winding true).comp j)
  obtain ⟨a₀, ha₀⟩ := deg (p.comp (loop false))
  obtain ⟨a₁, ha₁⟩ := deg (p.comp (loop true))
  have key : ∀ (b b' : Bool) (n a : ℤ), ((winding b).comp j).Homotopic (ι ^ n) →
      (p.comp (loop b')).Homotopic (ι ^ a) →
      ((winding b).comp (loop b')).Homotopic (ι ^ (a * n)) := by
    intro b b' n a hn ha
    have h1 := ((ContinuousMap.Homotopic.refl (winding b)).comp H).comp
      (ContinuousMap.Homotopic.refl (loop b'))
    have e : (ι ^ n).comp (ι ^ a) = ι ^ (a * n) := by
      ext z
      simp [ι, ← zpow_mul]
    rw [← e]
    exact h1.trans (hn.comp ha)
  have hι : ContinuousMap.id Circle = ι ^ (1 : ℤ) := by ext z; simp [ι]
  have hc : (1 : C(Circle, Circle)) = ι ^ (0 : ℤ) := by ext z; simp [ι]
  have h00 : a₀ * n₀ = 1 := uniq ((key false false n₀ a₀ hn₀ ha₀).symm.trans
    (homotopic_of_eq ((winding_comp_loop false).trans hι)))
  have h11 : a₁ * n₁ = 1 := uniq ((key true true n₁ a₁ hn₁ ha₁).symm.trans
    (homotopic_of_eq ((winding_comp_loop true).trans hι)))
  have h10 : a₀ * n₁ = 0 := uniq ((key true false n₁ a₀ hn₁ ha₀).symm.trans
    (winding_comp_other.trans (homotopic_of_eq hc)))
  rcases mul_eq_zero.1 h10 with h | h
  · rw [h, zero_mul] at h00; exact zero_ne_one h00
  · rw [h, mul_zero] at h11; exact zero_ne_one h11

end Manifold3.ProductDiscWitness
