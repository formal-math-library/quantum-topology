import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarRegion
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Crossing
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Mathlib.Topology.Separation.Hausdorff

/-!
# Pinched products at a crossing

In a crossing of `S` and `T` a part `Q` of the first set is paired with a part of the second along
circles of the common part, their rim, so that in the tube the coordinate along the one goes to the
coordinate along the other. The depth of `Q` is the signed distance from the rim, kept bounded. A
neighbourhood of the two graphs `0` and depth over `Q` in `S × ℝ` then goes into the space by an
open embedding which is the identity on the lower graph and the pairing on the upper one and
carries the vertical lines near the rim into the tube.

## Main definitions

* `Canon.Crossing.Rim`, `Canon.Crossing.Rim.shift`
* `Canon.Crossing.Pinch`
* `Canon.Crossing.Pinch.depth`, `Canon.Crossing.Pinch.model`
-/

noncomputable section

open Set Function Topology Filter

namespace Canon

/-- A number read in the open interval: clamped to `[-1/2, 1/2]`. -/
def halfClamp (t : ℝ) : Ioo (-1 : ℝ) 1 :=
  ⟨max (-(1 / 2)) (min (1 / 2) t), lt_max_of_lt_left (by norm_num),
    max_lt (by norm_num) (min_lt_of_left_lt (by norm_num))⟩

theorem halfClamp_of_abs_le {t : ℝ} (ht : |t| ≤ 1 / 2) : (halfClamp t : ℝ) = t := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  show max (-(1 / 2)) (min (1 / 2) t) = t
  rw [min_eq_right h2, max_eq_right h1]

theorem halfClamp_zero : halfClamp 0 = ⟨0, by simp⟩ :=
  Subtype.ext (halfClamp_of_abs_le (by norm_num))

theorem continuous_halfClamp : Continuous halfClamp :=
  (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

variable {X : Type*} [TopologicalSpace X] {S T O : Set X}

namespace Crossing

variable (C : Crossing S T O)

/-- The tube over the middle of its first coordinate, as part of the first set. -/
def crossLeft (q : (S ∩ T ∩ O : Set X) × Ioo (-1 : ℝ) 1) : (S ∩ O : Set X) :=
  ⟨C.tube (q.1, ⟨0, by simp⟩, q.2), (C.tube_mem_left ..).2 rfl, C.tube_mem _⟩

/-- The tube over the middle of its second coordinate, as part of the second set. -/
def crossRight (q : (S ∩ T ∩ O : Set X) × Ioo (-1 : ℝ) 1) : (T ∩ O : Set X) :=
  ⟨C.tube (q.1, q.2, ⟨0, by simp⟩), (C.tube_mem_right ..).2 rfl, C.tube_mem _⟩

theorem continuous_crossLeft : Continuous C.crossLeft :=
  (C.isOpenEmbedding_tube.continuous.comp (by fun_prop)).subtype_mk _

theorem continuous_crossRight : Continuous C.crossRight :=
  (C.isOpenEmbedding_tube.continuous.comp (by fun_prop)).subtype_mk _

theorem injective_crossLeft : Injective C.crossLeft := fun q q' h => by
  have := C.isOpenEmbedding_tube.injective (congrArg Subtype.val h)
  simpa [Prod.ext_iff] using this

theorem injective_crossRight : Injective C.crossRight := fun q q' h => by
  have := C.isOpenEmbedding_tube.injective (congrArg Subtype.val h)
  simpa [Prod.ext_iff] using this

theorem isOpenEmbedding_crossLeft : IsOpenEmbedding C.crossLeft := by
  refine .of_continuous_injective_isOpenMap C.continuous_crossLeft C.injective_crossLeft
    fun U hU => ?_
  refine isOpen_induced_iff.2 ⟨C.tube '' {q | (q.1, q.2.2) ∈ U},
    C.isOpenEmbedding_tube.isOpenMap _ (hU.preimage (by fun_prop)), ?_⟩
  ext y
  constructor
  · rintro ⟨⟨p, a, b⟩, hq, he⟩
    refine ⟨(p, b), hq, Subtype.ext ?_⟩
    show C.tube (p, ⟨0, by simp⟩, b) = _
    rw [← he, show a = ⟨0, by simp⟩ from
      Subtype.ext ((C.tube_mem_left p a b).1 (he ▸ y.2.1))]
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(q.1, ⟨0, by simp⟩, q.2), hq, rfl⟩

theorem crossLeft_zero (p) : (C.crossLeft (p, ⟨0, by simp⟩) : X) = p := C.tube_zero p

theorem left_crossLeft (q) (a) : C.left (C.crossLeft q, a) = C.tube (q.1, a, q.2) := by
  obtain ⟨_, he⟩ := C.left_tube q.1 a q.2
  exact he

theorem right_crossRight (q) (b) : C.right (C.crossRight q, b) = C.tube (q.1, q.2, b) := by
  obtain ⟨_, he⟩ := C.right_tube q.1 q.2 b
  exact he

/-- A clopen part of the common part and the width of a band round it in the first set. -/
structure Rim (C : Crossing S T O) where
  /-- The rim, a clopen part of the common part. -/
  rim : Set (S ∩ T ∩ O : Set X)
  /-- The rim is clopen in the common part. -/
  isClopen_rim : IsClopen rim
  /-- The width of the band round the rim. -/
  width : ℝ
  width_pos : 0 < width
  width_le : width ≤ 1 / 2

namespace Rim

variable {C} (P : C.Rim)

/-- The band round the rim. -/
def band : Set (S ∩ O : Set X) := C.crossLeft '' (P.rim ×ˢ
    {b : Ioo (-1 : ℝ) 1 | |(b : ℝ)| < P.width})

/-- The closed band of half the width. -/
def halfBand : Set (S ∩ O : Set X) := C.crossLeft ''
    (P.rim ×ˢ {b : Ioo (-1 : ℝ) 1 | |(b : ℝ)| ≤ P.width / 2})

theorem isOpen_band : IsOpen P.band :=
  C.isOpenEmbedding_crossLeft.isOpenMap _
    (P.isClopen_rim.isOpen.prod (isOpen_lt (by fun_prop) continuous_const))

theorem isCompact_rim : IsCompact P.rim := by
  have : CompactSpace (S ∩ T ∩ O : Set X) := isCompact_iff_compactSpace.1 C.isCompact_inter
  exact P.isClopen_rim.isClosed.isCompact

theorem isCompact_bandCoords {r : ℝ} (hr : r < 1) :
    IsCompact (P.rim ×ˢ {b : Ioo (-1 : ℝ) 1 | |(b : ℝ)| ≤ r}) := by
  refine P.isCompact_rim.prod (Subtype.isCompact_iff.2 ?_)
  convert isCompact_Icc (a := -r) (b := r) using 1
  ext x
  exact ⟨fun ⟨b, hb, e⟩ => e ▸ abs_le.1 hb, fun hx =>
    ⟨⟨x, by linarith [hx.1], by linarith [hx.2]⟩, abs_le.2 hx, rfl⟩⟩

theorem isCompact_halfBand : IsCompact P.halfBand :=
  (P.isCompact_bandCoords (by linarith [P.width_le, P.width_pos])).image C.continuous_crossLeft

theorem halfBand_subset : P.halfBand ⊆ P.band :=
  image_mono (prod_mono_right fun b (hb : |(b : ℝ)| ≤ _) =>
    show |(b : ℝ)| < _ by linarith [P.width_pos])

/-- The slope in the band: one near the rim, zero from an eighth of the width on. -/
def slope (b : ℝ) : ℝ := max 0 (min 1 (2 - |b| / (P.width / 16)))

theorem slope_of_le {b : ℝ} (hb : |b| ≤ P.width / 16) : P.slope b = 1 := by
  have := P.width_pos
  have h : |b| / (P.width / 16) ≤ 1 := (div_le_one (by positivity)).2 hb
  rw [slope, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem slope_of_ge {b : ℝ} (hb : P.width / 8 ≤ |b|) : P.slope b = 0 := by
  have := P.width_pos
  have h : 2 ≤ |b| / (P.width / 16) := (le_div_iff₀ (by positivity)).2 (by linarith)
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem slope_mem_Icc (b : ℝ) : P.slope b ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The clamp of a height for the shift. -/
def smallClamp (t : ℝ) : ℝ := max (-(P.width / 32)) (min (P.width / 32) t)

theorem abs_smallClamp_le (t : ℝ) : |P.smallClamp t| ≤ P.width / 32 := by
  have := P.width_pos
  exact abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem smallClamp_of_le {t : ℝ} (ht : |t| ≤ P.width / 32) : P.smallClamp t = t := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  rw [smallClamp, min_eq_right h2, max_eq_right h1]

theorem strictMono_shift (t : ℝ) : StrictMono fun b => b - P.slope b * P.smallClamp t := by
  intro b c hbc
  have hw := P.width_pos
  have h1 : |P.slope c - P.slope b| ≤ (c - b) / (P.width / 16) := by
    refine (abs_max_sub_max_le_max 0 _ 0 _).trans (max_le (by simp; positivity) ?_)
    refine (abs_min_sub_min_le_max 1 _ 1 _).trans (max_le (by simp; positivity) ?_)
    rw [sub_sub_sub_cancel_left, ← sub_div, abs_div,
      abs_of_pos (show 0 < P.width / 16 by positivity)]
    gcongr
    exact (abs_abs_sub_abs_le_abs_sub b c).trans (by rw [abs_sub_comm, abs_of_pos (sub_pos.2 hbc)])
  have h2 : |(P.slope c - P.slope b) * P.smallClamp t| ≤ (c - b) / 2 := by
    rw [abs_mul]
    refine (mul_le_mul h1 (P.abs_smallClamp_le t) (abs_nonneg _) (by positivity)).trans ?_
    apply le_of_eq
    field_simp
    ring
  have := (abs_le.1 h2).2
  show b - _ < c - _
  nlinarith

open scoped Classical in
/-- The points of the band moved along it by the height where the slope is one. -/
def shift (q : (S ∩ O : Set X) × ℝ) : (S ∩ O : Set X) :=
  if h : q.1 ∈ P.band then
    C.crossLeft (h.choose.1, halfClamp ((h.choose.2 : ℝ) -
      P.slope (h.choose.2 : ℝ) * P.smallClamp q.2))
  else q.1

theorem shift_crossLeft {p} {b : Ioo (-1 : ℝ) 1} (hp : p ∈ P.rim) (hb : |(b : ℝ)| < P.width)
    (t : ℝ) :
    P.shift (C.crossLeft (p, b), t) =
      C.crossLeft (p, halfClamp ((b : ℝ) - P.slope (b : ℝ) * P.smallClamp t)) := by
  have h : C.crossLeft (p, b) ∈ P.band := ⟨(p, b), ⟨hp, hb⟩, rfl⟩
  simp only [shift, dif_pos h, C.injective_crossLeft h.choose_spec.2]

theorem shift_of_notMem {y} (hy : y ∉ P.band) (t : ℝ) : P.shift (y, t) = y := dif_neg hy

theorem abs_shifted_lt {b : ℝ} (hb : |b| < P.width) (t : ℝ) :
    |b - P.slope b * P.smallClamp t| < P.width := by
  have hw := P.width_pos
  by_cases h : P.width / 8 ≤ |b|
  · simpa [P.slope_of_ge h] using hb
  · have h1 : |P.slope b * P.smallClamp t| ≤ P.width / 32 := by
      rw [abs_mul, abs_of_nonneg (P.slope_mem_Icc b).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (P.slope_mem_Icc b).2).trans
        (P.abs_smallClamp_le t)
    exact (abs_sub _ _).trans_lt (by linarith [not_le.1 h])

theorem shift_zero (y) : P.shift (y, 0) = y := by
  by_cases hy : y ∈ P.band
  · obtain ⟨⟨p, b⟩, ⟨hp, hb⟩, rfl⟩ := hy
    have hw := P.width_pos
    rw [P.shift_crossLeft hp hb, P.smallClamp_of_le (by simp; positivity), mul_zero, sub_zero]
    exact congrArg (fun b => C.crossLeft (p, b))
      (Subtype.ext (halfClamp_of_abs_le ((le_of_lt hb).trans P.width_le)))
  · exact P.shift_of_notMem hy 0

theorem shift_injective (t : ℝ) : Injective fun y => P.shift (y, t) := by
  have hband : ∀ y ∈ P.band, P.shift (y, t) ∈ P.band := by
    rintro _ ⟨⟨p, b⟩, ⟨hp, hb⟩, rfl⟩
    have h := P.abs_shifted_lt hb t
    rw [P.shift_crossLeft hp hb]
    refine mem_image_of_mem _ (show (p, _) ∈ P.rim ×ˢ _ from ⟨hp, ?_⟩)
    show |(halfClamp _ : ℝ)| < _
    rwa [halfClamp_of_abs_le (h.le.trans P.width_le)]
  intro y y' h
  by_cases hy : y ∈ P.band <;> by_cases hy' : y' ∈ P.band
  · obtain ⟨⟨p, b⟩, ⟨hp, hb⟩, rfl⟩ := hy
    obtain ⟨⟨p', b'⟩, ⟨hp', hb'⟩, rfl⟩ := hy'
    simp only [P.shift_crossLeft hp hb, P.shift_crossLeft hp' hb'] at h
    obtain ⟨rfl, h⟩ := Prod.ext_iff.1 (C.injective_crossLeft h)
    have h' := congrArg Subtype.val h
    simp only [halfClamp_of_abs_le ((P.abs_shifted_lt hb t).le.trans P.width_le),
      halfClamp_of_abs_le ((P.abs_shifted_lt hb' t).le.trans P.width_le)] at h'
    rw [show b = b' from Subtype.ext ((P.strictMono_shift t).injective h')]
  · simp only [P.shift_of_notMem hy'] at h
    exact absurd (h ▸ hband y hy) hy'
  · simp only [P.shift_of_notMem hy] at h
    exact absurd (h ▸ hband y' hy') hy
  · simpa [P.shift_of_notMem hy, P.shift_of_notMem hy'] using h

theorem continuous_shift [T2Space X] : Continuous P.shift := by
  refine continuous_iff_continuousAt.2 fun ⟨y, t⟩ => ?_
  by_cases hy : y ∈ P.band
  · obtain ⟨⟨p, b⟩, ⟨hp, hb⟩, rfl⟩ := hy
    rw [show (C.crossLeft (p, b), t) = Prod.map C.crossLeft id ((p, b), t) from rfl,
      ← (C.isOpenEmbedding_crossLeft.prodMap IsOpenEmbedding.id).continuousAt_iff]
    refine ContinuousAt.congr (f := fun q : ((S ∩ T ∩ O : Set X) × Ioo (-1 : ℝ) 1) × ℝ =>
      C.crossLeft (q.1.1, halfClamp ((q.1.2 : ℝ) - P.slope (q.1.2 : ℝ) * P.smallClamp q.2))) ?_ ?_
    · refine (C.continuous_crossLeft.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_halfClamp.comp ?_))).continuousAt
      unfold slope smallClamp
      fun_prop
    · filter_upwards
        [((P.isClopen_rim.isOpen.prod (isOpen_lt (by fun_prop) continuous_const)).preimage
        continuous_fst).mem_nhds (show ((p, b), t).1 ∈
          P.rim ×ˢ {b : Ioo (-1 : ℝ) 1 | |(b : ℝ)| < P.width} from ⟨hp, hb⟩)] with q hq
      exact (P.shift_crossLeft hq.1 hq.2 q.2).symm
  · have hn : y ∉ P.halfBand := fun h => hy (P.halfBand_subset h)
    refine continuous_fst.continuousAt.congr ?_
    filter_upwards [(P.isCompact_halfBand.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds
      (show (y, t).1 ∈ P.halfBandᶜ from hn)] with q hq
    by_cases hq' : q.1 ∈ P.band
    · obtain ⟨z, u⟩ := q
      obtain ⟨⟨p, b⟩, ⟨hp, hb⟩, rfl⟩ := hq'
      have hb2 : P.width / 2 < |(b : ℝ)| := not_le.1 fun h => hq ⟨_, ⟨hp, h⟩, rfl⟩
      rw [P.shift_crossLeft hp hb, P.slope_of_ge (by linarith [P.width_pos]), zero_mul, sub_zero]
      exact congrArg (fun b => C.crossLeft (p, b))
        (Subtype.ext (halfClamp_of_abs_le (hb.le.trans P.width_le)).symm)
    · exact (P.shift_of_notMem hq' q.2).symm

end Rim

/-- A part of `S` with rim in the common part, paired with a part of `T` so that in the tube the
coordinate along the one goes to that along the other. -/
structure Pinch extends C.Rim where
  /-- The part of `S`. -/
  part : Set (S ∩ O : Set X)
  isCompact_part : IsCompact part
  /-- The pairing. -/
  pair : (S ∩ O : Set X) → (T ∩ O : Set X)
  continuousOn_pair : ContinuousOn pair
    (part ∪ C.crossLeft '' (rim ×ˢ {b : Ioo (-1 : ℝ) 1 | |(b : ℝ)| < width}))
  injOn_pair : InjOn pair (part ∪ C.crossLeft '' (rim ×ˢ {b : Ioo (-1 : ℝ) 1 | |(b : ℝ)| < width}))
  pair_crossLeft : ∀ p ∈ rim, ∀ b : Ioo (-1 : ℝ) 1, |(b : ℝ)| < width →
    pair (C.crossLeft (p, b)) = C.crossRight (p, b)
  mem_part_iff : ∀ p ∈ rim, ∀ b : Ioo (-1 : ℝ) 1, |(b : ℝ)| < width →
    (C.crossLeft (p, b) ∈ part ↔ 0 ≤ (b : ℝ))
  frontier_part : frontier part ⊆ C.crossLeft '' (rim ×ˢ ({⟨0, by simp⟩} : Set (Ioo (-1 : ℝ) 1)))
  /-- The part and its image meet in the rim alone. -/
  pair_mem : ∀ y ∈ part, ∀ y' ∈ part, (pair y : X) = y' →
    y ∈ C.crossLeft '' (rim ×ˢ ({⟨0, by simp⟩} : Set (Ioo (-1 : ℝ) 1)))

namespace Pinch

variable {C} (P : C.Pinch)

open scoped Classical in
/-- The coordinates of the band, extended by the middle. -/
def depth (y : (S ∩ O : Set X)) : ℝ :=
  if h : y ∈ P.band then max (-(P.width / 2)) (min (P.width / 2) (h.choose.2 : ℝ))
  else if y ∈ P.part then P.width / 2 else -(P.width / 2)

theorem depth_crossLeft {p} {b : Ioo (-1 : ℝ) 1} (hp : p ∈ P.rim) (hb : |(b : ℝ)| < P.width) :
    P.depth (C.crossLeft (p, b)) = max (-(P.width / 2)) (min (P.width / 2) (b : ℝ)) := by
  have h : C.crossLeft (p, b) ∈ P.band := ⟨(p, b), ⟨hp, hb⟩, rfl⟩
  simp only [depth, dif_pos h, C.injective_crossLeft h.choose_spec.2]

theorem depth_mem_Icc (y) : P.depth y ∈ Icc (-(P.width / 2)) (P.width / 2) := by
  have := P.width_pos
  unfold depth
  split_ifs
  · exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · exact ⟨by linarith, le_rfl⟩
  · exact ⟨le_rfl, by linarith⟩

theorem depth_nonneg_iff (y) : 0 ≤ P.depth y ↔ y ∈ P.part := by
  have := P.width_pos
  by_cases h : y ∈ P.band
  · obtain ⟨⟨p, b⟩, ⟨hp, hb⟩, rfl⟩ := h
    rw [P.depth_crossLeft hp hb, P.mem_part_iff p hp b hb, le_max_iff,
      or_iff_right (by linarith), le_min_iff, and_iff_right (by linarith)]
  · by_cases hy : y ∈ P.part
    · simp [depth, dif_neg h, hy]
      linarith
    · simp [depth, dif_neg h, hy]
      linarith

theorem eq_of_depth_eq_zero {y} (h : P.depth y = 0) :
    ∃ p ∈ P.rim, y = C.crossLeft (p, ⟨0, by simp⟩) := by
  have := P.width_pos
  by_cases hy : y ∈ P.band
  · obtain ⟨⟨p, b⟩, ⟨hp, hb⟩, rfl⟩ := hy
    rw [P.depth_crossLeft hp hb] at h
    refine ⟨p, hp, congrArg (fun b => C.crossLeft (p, b)) (Subtype.ext ?_)⟩
    rcases max_cases (-(P.width / 2)) (min (P.width / 2) (b : ℝ)) with ⟨e, -⟩ | ⟨e, -⟩ <;>
      rw [e] at h
    · linarith
    rcases min_cases (P.width / 2) (b : ℝ) with ⟨e', -⟩ | ⟨e', -⟩ <;> rw [e'] at h
    · linarith
    · exact h
  · simp only [depth, dif_neg hy] at h
    split_ifs at h <;> linarith

theorem continuous_depth [T2Space X] : Continuous P.depth := by
  refine continuous_iff_continuousAt.2 fun y => ?_
  by_cases hy : y ∈ P.band
  · obtain ⟨⟨p, b⟩, ⟨hp, hb⟩, rfl⟩ := hy
    rw [← C.isOpenEmbedding_crossLeft.continuousAt_iff]
    refine ContinuousAt.congr (f := fun q : (S ∩ T ∩ O : Set X) × Ioo (-1 : ℝ) 1 =>
      max (-(P.width / 2)) (min (P.width / 2) (q.2 : ℝ))) (by fun_prop) ?_
    filter_upwards [(P.isClopen_rim.isOpen.prod (isOpen_lt (by fun_prop) continuous_const)).mem_nhds
      (show (p, b) ∈ P.rim ×ˢ {b : Ioo (-1 : ℝ) 1 | |(b : ℝ)| < P.width} from ⟨hp, hb⟩)] with q hq
    exact (P.depth_crossLeft hq.1 hq.2).symm
  · have hn : y ∉ P.halfBand := fun h => hy (P.halfBand_subset h)
    have hfr : y ∉ frontier P.part := fun h => hy <| by
      obtain ⟨q, ⟨hq, (hq0 : q.2 = _)⟩, rfl⟩ := P.frontier_part h
      exact ⟨q, ⟨hq, by simp [hq0, P.width_pos]⟩, rfl⟩
    obtain ⟨c, W, hW, hyW, hc⟩ : ∃ c W, IsOpen W ∧ y ∈ W ∧
        ∀ z ∈ W, z ∉ P.halfBand → P.depth z = c := by
      have key : ∀ z, z ∉ P.halfBand →
          P.depth z = P.width / 2 ∧ z ∈ P.part ∨ P.depth z = -(P.width / 2) ∧ z ∉ P.part := by
        intro z hz
        by_cases hzb : z ∈ P.band
        · obtain ⟨⟨p, b⟩, ⟨hp, hb⟩, rfl⟩ := hzb
          have hb' : P.width / 2 < |(b : ℝ)| := not_le.1 fun h => hz ⟨_, ⟨hp, h⟩, rfl⟩
          rw [P.depth_crossLeft hp hb, P.mem_part_iff p hp b hb]
          have := P.width_pos
          rcases abs_cases (b : ℝ) with ⟨e, h⟩ | ⟨e, h⟩
          · exact .inl ⟨by rw [min_eq_left (by linarith), max_eq_right (by linarith)], h⟩
          · exact .inr ⟨by rw [min_eq_right (by linarith), max_eq_left (by linarith)],
              not_le.2 h⟩
        · by_cases hzp : z ∈ P.part
          · exact .inl ⟨by simp [depth, dif_neg hzb, hzp], hzp⟩
          · exact .inr ⟨by simp [depth, dif_neg hzb, hzp], hzp⟩
      by_cases hyp : y ∈ P.part
      · refine ⟨P.width / 2, interior P.part, isOpen_interior, ?_, fun z hz hzh => ?_⟩
        · exact by_contra fun h => hfr ⟨subset_closure hyp, h⟩
        · exact ((key z hzh).resolve_right fun h => h.2 (interior_subset hz)).1
      · refine ⟨-(P.width / 2), P.partᶜ, P.isCompact_part.isClosed.isOpen_compl, hyp,
          fun z hz hzh => ((key z hzh).resolve_left fun h => hz h.2).1⟩
    refine (continuousAt_const (y := c)).congr ?_
    filter_upwards [hW.mem_nhds hyW, P.isCompact_halfBand.isClosed.isOpen_compl.mem_nhds hn]
      with z hz hz' using (hc z hz hz').symm

/-- The map of the neighbourhood of the two graphs: below the middle height along the first band,
above it along the second. -/
def model (q : (S ∩ O : Set X) × ℝ) : X :=
  if q.2 ≤ P.depth q.1 / 2 then C.left (P.shift q, halfClamp q.2)
  else C.right (P.pair (P.shift (q.1, P.depth q.1 - q.2)), halfClamp (P.depth q.1 - q.2))

/-- The neighbourhood of the two graphs on which the model is used. -/
def modelDomain : Set ((S ∩ O : Set X) × ℝ) :=
  {q | -(P.width / 64) < P.depth q.1 ∧
    (|q.2| < P.width / 64 ∨ |q.2 - P.depth q.1| < P.width / 64)}

theorem isOpen_modelDomain [T2Space X] : IsOpen P.modelDomain := by
  have hd : Continuous fun q : (S ∩ O : Set X) × ℝ => P.depth q.1 :=
    P.continuous_depth.comp continuous_fst
  exact (isOpen_lt continuous_const hd).inter
    ((isOpen_lt continuous_snd.abs continuous_const).union
      (isOpen_lt (continuous_snd.sub hd).abs continuous_const))

theorem graphs_subset_modelDomain {y : (S ∩ O : Set X)} (hy : y ∈ P.part) :
    (y, (0 : ℝ)) ∈ P.modelDomain ∧ (y, P.depth y) ∈ P.modelDomain := by
  have hw := P.width_pos
  have := (P.depth_nonneg_iff y).2 hy
  exact ⟨⟨by linarith, .inl (by simpa using by linarith)⟩,
    ⟨by linarith, .inr (by simpa using by linarith)⟩⟩

theorem mem_of_mem_modelDomain {q} (hq : q ∈ P.modelDomain) :
    q.1 ∈ P.part ∨ q.1 ∈ P.band := by
  by_contra h
  push Not at h
  have hd : P.depth q.1 = -(P.width / 2) := by simp [depth, dif_neg h.2, h.1]
  linarith [hq.1, P.width_pos]

theorem shift_mem {q} (hq : q ∈ P.modelDomain) (t : ℝ) : P.shift (q.1, t) ∈ P.part ∪ P.band := by
  by_cases h : q.1 ∈ P.band
  · refine .inr ?_
    obtain ⟨⟨p, b⟩, ⟨hp, hb⟩, e⟩ := h
    rw [← e, P.shift_crossLeft hp hb]
    refine mem_image_of_mem _ (show (p, _) ∈ P.rim ×ˢ _ from ⟨hp, ?_⟩)
    show |(halfClamp _ : ℝ)| < _
    have h' := P.abs_shifted_lt hb t
    rwa [halfClamp_of_abs_le (h'.le.trans P.width_le)]
  · exact .inl (by
      rw [P.shift_of_notMem h]
      exact (P.mem_of_mem_modelDomain hq).resolve_right h)

/-- Near the middle height the model is the tube read diagonally. -/
theorem model_of_abs_depth_le {q} (hd : |P.depth q.1| ≤ P.width / 16)
    (h1 : |q.2| ≤ P.width / 32 ∨ P.depth q.1 / 2 < q.2)
    (h2 : |P.depth q.1 - q.2| ≤ P.width / 32 ∨ q.2 ≤ P.depth q.1 / 2) :
    ∃ p ∈ P.rim, q.1 = C.crossLeft (p, halfClamp (P.depth q.1)) ∧
      P.model q = C.tube (p, halfClamp q.2, halfClamp (P.depth q.1 - q.2)) := by
  obtain ⟨y, z⟩ := q
  have hw := P.width_pos
  have hw' := P.width_le
  have hy : y ∈ P.band := by
    by_contra h
    have : |P.depth y| = P.width / 2 := by
      simp only [depth, dif_neg h]
      split_ifs <;> simp [abs_of_pos hw, abs_div]
    simp only at hd
    linarith
  obtain ⟨⟨p, b⟩, ⟨hp, hb⟩, rfl⟩ := hy
  have hdb : P.depth (C.crossLeft (p, b)) = (b : ℝ) := by
    rw [P.depth_crossLeft hp hb] at hd ⊢
    rcases max_cases (-(P.width / 2)) (min (P.width / 2) (b : ℝ)) with ⟨e, -⟩ | ⟨e, -⟩
    · rw [e, abs_neg, abs_of_pos (by positivity)] at hd
      linarith
    rcases min_cases (P.width / 2) (b : ℝ) with ⟨e', -⟩ | ⟨e', -⟩
    · rw [e, e', abs_of_pos (by positivity)] at hd
      linarith
    · rw [e, e']
  simp only at hd h1 h2 ⊢
  rw [hdb] at hd h1 h2 ⊢
  have hbb : halfClamp (b : ℝ) = b := Subtype.ext (halfClamp_of_abs_le (by linarith))
  refine ⟨p, hp, by rw [hbb], ?_⟩
  unfold model
  split_ifs with hz
  · have hz' : |z| ≤ P.width / 32 := h1.resolve_right (not_lt.2 (by simpa [hdb] using hz))
    rw [P.shift_crossLeft hp hb, P.slope_of_le hd, one_mul, P.smallClamp_of_le hz',
      C.left_crossLeft]
  · have hz' : |(b : ℝ) - z| ≤ P.width / 32 :=
      h2.resolve_right (by simpa [hdb] using hz)
    simp only [hdb]
    rw [P.shift_crossLeft hp hb, P.slope_of_le hd, one_mul, P.smallClamp_of_le hz']
    have hz2 : (b : ℝ) - ((b : ℝ) - z) = z := by ring
    rw [hz2, P.pair_crossLeft p hp, C.right_crossRight]
    rw [halfClamp_of_abs_le]
    · calc |z| = |(b : ℝ) - ((b : ℝ) - z)| := by rw [hz2]
        _ ≤ |(b : ℝ)| + |(b : ℝ) - z| := abs_sub _ _
        _ < P.width := by linarith
    · calc |z| = |(b : ℝ) - ((b : ℝ) - z)| := by rw [hz2]
        _ ≤ |(b : ℝ)| + |(b : ℝ) - z| := abs_sub _ _
        _ ≤ 1 / 2 := by linarith

theorem abs_depth_le_of_middle {q : (S ∩ O : Set X) × ℝ} (hq : q ∈ P.modelDomain)
    (hm : q.2 = P.depth q.1 / 2) :
    |P.depth q.1| < P.width / 16 ∧ |q.2| < P.width / 32 ∧
      |P.depth q.1 - q.2| < P.width / 32 := by
  have e : P.depth q.1 - q.2 = q.2 := by linarith
  have h : |q.2| < P.width / 64 := by
    rcases hq.2 with h | h
    · exact h
    · rwa [abs_sub_comm, e] at h
  have := P.width_pos
  refine ⟨?_, by linarith, by rw [e]; linarith⟩
  rw [show P.depth q.1 = 2 * q.2 by linarith, abs_mul, abs_two]
  linarith

theorem continuousOn_model [T2Space X] : ContinuousOn P.model P.modelDomain := by
  have hd := P.continuous_depth
  have hs := P.continuous_shift
  refine ContinuousOn.if (fun q hq => ?_) ?_ ?_
  · obtain ⟨hqN, hqf⟩ := hq
    have hm : q.2 = P.depth q.1 / 2 :=
      frontier_le_subset_eq continuous_snd (hd.comp continuous_fst |>.div_const 2) hqf
    obtain ⟨h0, h1, h2⟩ := P.abs_depth_le_of_middle hqN hm
    obtain ⟨p, hp, hy, -⟩ := P.model_of_abs_depth_le h0.le (.inl h1.le) (.inl h2.le)
    have hw := P.width_le
    have hb : |(halfClamp (P.depth q.1) : ℝ)| < P.width := by
      rw [halfClamp_of_abs_le (by linarith)]
      linarith [P.width_pos]
    have e0 : (halfClamp (P.depth q.1) : ℝ) = P.depth q.1 := halfClamp_of_abs_le (by linarith)
    have hzz : P.depth q.1 - q.2 = q.2 := by linarith
    rw [hzz, show q = (q.1, q.2) from rfl]
    generalize hdd : P.depth q.1 = d at *
    simp only [hy, P.shift_crossLeft hp hb, e0, P.slope_of_le h0.le, one_mul,
      P.smallClamp_of_le h1.le, hzz]
    rw [P.pair_crossLeft p hp _ (by rw [halfClamp_of_abs_le (by linarith)]; linarith [P.width_pos]),
      C.left_crossLeft, C.right_crossRight]
  · exact (C.isOpenEmbedding_left.continuous.comp (hs.prodMk
      (continuous_halfClamp.comp continuous_snd))).continuousOn
  · refine C.isOpenEmbedding_right.continuous.comp_continuousOn ((P.continuousOn_pair.comp
      (hs.comp (continuous_fst.prodMk ((hd.comp continuous_fst).sub continuous_snd))).continuousOn
      fun q hq => P.shift_mem hq.1 _).prodMk
      (continuous_halfClamp.comp ((hd.comp continuous_fst).sub continuous_snd)).continuousOn)

/-- The model is injective near each of its points. -/
theorem exists_injOn_model [T2Space X] {q} (hq : q ∈ P.modelDomain) :
    ∃ u ∈ 𝓝 q, InjOn P.model u := by
  have hd := P.continuous_depth
  have hN := P.isOpen_modelDomain.mem_nhds hq
  have hw' := P.width_le
  have hclamp : ∀ {a b : ℝ}, |a| < P.width / 32 → |b| < P.width / 32 → halfClamp a = halfClamp b →
      a = b := fun {a b} ha hb h => by
    have := congrArg Subtype.val h
    rwa [halfClamp_of_abs_le (by linarith), halfClamp_of_abs_le (by linarith)] at this
  rcases lt_trichotomy q.2 (P.depth q.1 / 2) with h | h | h
  · refine ⟨_, Filter.inter_mem hN
      ((isOpen_lt continuous_snd ((hd.comp continuous_fst).div_const 2)).mem_nhds h),
      fun a ha b hb e => ?_⟩
    simp only [model, if_pos (le_of_lt (show a.2 < P.depth a.1 / 2 from ha.2)),
      if_pos (le_of_lt (show b.2 < P.depth b.1 / 2 from hb.2))] at e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (C.isOpenEmbedding_left.injective e)
    have small : ∀ c ∈ P.modelDomain, c.2 < P.depth c.1 / 2 → |c.2| < P.width / 32 := by
      intro c hc hlt
      have := P.width_pos
      have := hc.1
      rcases hc.2 with h | h <;> rw [abs_lt] at h ⊢ <;> constructor <;> linarith
    have e3 : a.2 = b.2 := hclamp (small a ha.1 ha.2) (small b hb.1 hb.2) e2
    rw [show a = (a.1, a.2) from rfl, show b = (b.1, b.2) from rfl, ← e3] at e1 ⊢
    rw [P.shift_injective a.2 e1]
  · obtain ⟨h0, h1, h2⟩ := P.abs_depth_le_of_middle hq h
    refine ⟨{c | |P.depth c.1| < P.width / 16 ∧ |c.2| < P.width / 32 ∧
        |P.depth c.1 - c.2| < P.width / 32}, ?_, fun a ha b hb e => ?_⟩
    · have hdq : Continuous fun c : (S ∩ O : Set X) × ℝ => P.depth c.1 := hd.comp continuous_fst
      exact ((isOpen_lt hdq.abs continuous_const).inter
        ((isOpen_lt continuous_snd.abs continuous_const).inter
          (isOpen_lt (hdq.sub continuous_snd).abs continuous_const))).mem_nhds ⟨h0, h1, h2⟩
    · obtain ⟨p, -, hpa, ea⟩ := P.model_of_abs_depth_le ha.1.le (.inl ha.2.1.le) (.inl ha.2.2.le)
      obtain ⟨p', -, hpb, eb⟩ := P.model_of_abs_depth_le hb.1.le (.inl hb.2.1.le) (.inl hb.2.2.le)
      rw [ea, eb] at e
      obtain ⟨rfl, e2⟩ := Prod.ext_iff.1 (C.isOpenEmbedding_tube.injective e)
      obtain ⟨e3, e4⟩ := Prod.ext_iff.1 e2
      have hz := hclamp ha.2.1 hb.2.1 e3
      have hdz := hclamp ha.2.2 hb.2.2 e4
      refine Prod.ext ?_ hz
      rw [hpa, hpb, show P.depth a.1 = P.depth b.1 by linarith]
  · refine ⟨_, Filter.inter_mem hN
      ((isOpen_lt ((hd.comp continuous_fst).div_const 2) continuous_snd).mem_nhds h),
      fun a ha b hb e => ?_⟩
    simp only [model, if_neg (not_le.2 (show P.depth a.1 / 2 < a.2 from ha.2)),
      if_neg (not_le.2 (show P.depth b.1 / 2 < b.2 from hb.2))] at e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (C.isOpenEmbedding_right.injective e)
    have small : ∀ c ∈ P.modelDomain, P.depth c.1 / 2 < c.2 →
        |P.depth c.1 - c.2| < P.width / 32 := by
      intro c hc hlt
      have := P.width_pos
      have := hc.1
      rcases hc.2 with h | h <;> rw [abs_lt] at h ⊢ <;> constructor <;> linarith
    have e3 := hclamp (small a ha.1 ha.2) (small b hb.1 hb.2) e2
    have e4 := P.injOn_pair (P.shift_mem ha.1 _) (P.shift_mem hb.1 _) e1
    rw [← e3] at e4
    have e5 := P.shift_injective _ e4
    exact Prod.ext e5 (by rw [e5] at e3; linarith)

theorem model_zero {y} (hy : y ∈ P.part) : P.model (y, 0) = y := by
  have := (P.depth_nonneg_iff y).2 hy
  simp only [model, if_pos (show (0 : ℝ) ≤ P.depth y / 2 by linarith), P.shift_zero,
    halfClamp_zero, C.left_zero]

theorem model_depth {y} (hy : y ∈ P.part) : P.model (y, P.depth y) = P.pair y := by
  rcases ((P.depth_nonneg_iff y).2 hy).lt_or_eq with h | h
  · simp only [model, if_neg (show ¬ P.depth y ≤ P.depth y / 2 by linarith), sub_self,
      P.shift_zero, halfClamp_zero, C.right_zero]
  · obtain ⟨p, hp, rfl⟩ := P.eq_of_depth_eq_zero h.symm
    rw [← h, P.model_zero hy, P.pair_crossLeft p hp _ (by simp [P.width_pos])]
    exact ((C.crossLeft_zero p).trans (C.tube_zero p).symm)

/-- The model is injective on a neighbourhood of the two graphs. -/
theorem exists_isOpen_injOn_model [T2Space X] :
    ∃ N, IsOpen N ∧ N ⊆ P.modelDomain ∧ InjOn P.model N ∧
      ∀ y ∈ P.part, (y, (0 : ℝ)) ∈ N ∧ (y, P.depth y) ∈ N := by
  set B := (fun y => (y, (0 : ℝ))) '' P.part ∪ (fun y => (y, P.depth y)) '' P.part
  have hB : IsCompact B := (P.isCompact_part.image (by fun_prop)).union
    (P.isCompact_part.image (continuous_id.prodMk P.continuous_depth))
  have hBN : B ⊆ P.modelDomain := by
    rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩)
    exacts [(P.graphs_subset_modelDomain hy).1, (P.graphs_subset_modelDomain hy).2]
  have hrim : ∀ y ∈ P.part, ∀ y' ∈ P.part, (P.pair y : X) = y' → y = y' ∧ P.depth y = 0 := by
    intro y hy y' hy' e
    obtain ⟨⟨p, b⟩, ⟨hp, hb⟩, rfl⟩ := P.pair_mem y hy y' hy' e
    obtain rfl : b = ⟨0, by simp⟩ := hb
    have hb0 : |((⟨0, by simp⟩ : Ioo (-1 : ℝ) 1) : ℝ)| < P.width := by simp [P.width_pos]
    rw [P.pair_crossLeft p hp _ hb0] at e
    refine ⟨Subtype.ext (((C.crossLeft_zero p).trans (C.tube_zero p).symm).trans e), ?_⟩
    rw [P.depth_crossLeft hp hb0, min_eq_right (by simp; linarith [P.width_pos]),
      max_eq_right (by simp; linarith [P.width_pos])]
  have hinj : InjOn P.model B := by
    rintro _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) _ (⟨y', hy', rfl⟩ | ⟨y', hy', rfl⟩) e <;>
      simp only [P.model_zero, P.model_depth, hy, hy'] at e ⊢
    · rw [Subtype.ext e]
    · obtain ⟨rfl, h⟩ := hrim y' hy' y hy e.symm
      rw [h]
    · obtain ⟨rfl, h⟩ := hrim y hy y' hy' e
      rw [h]
    · rw [P.injOn_pair (.inl hy) (.inl hy') (Subtype.ext e)]
  obtain ⟨N, hN, hBN', hNi⟩ := hinj.exists_isOpen_superset hB
    (fun q hq => (P.continuousOn_model.continuousAt (P.isOpen_modelDomain.mem_nhds (hBN hq))))
    fun q hq => P.exists_injOn_model (hBN hq)
  exact ⟨N ∩ P.modelDomain, hN.inter P.isOpen_modelDomain, inter_subset_right,
    hNi.mono inter_subset_left, fun y hy =>
      ⟨⟨hBN' (.inl ⟨y, hy, rfl⟩), (P.graphs_subset_modelDomain hy).1⟩,
        ⟨hBN' (.inr ⟨y, hy, rfl⟩), (P.graphs_subset_modelDomain hy).2⟩⟩⟩

end Pinch

end Crossing

end Canon

end
