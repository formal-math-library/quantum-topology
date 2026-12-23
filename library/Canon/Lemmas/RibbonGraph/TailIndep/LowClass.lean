/-
The class of a framed tangle with a dip in its bottom collar: the class of the word of the dip
followed by the class of the part above, which is the same for the dip in front of the cable and
for the dip behind it.
-/
import Canon.Lemmas.RibbonGraph.TailIndep.LowWord
import Canon.Lemmas.Tangle.SlabOf
import Canon.Lemmas.Tangle.Ribbon.WordClassBlackboard

/-!
# The class of a dip in the bottom collar

Two framed tangles that have the same dip in their bottom collars, in front of the cable in the
first and behind it in the second, and that agree above the level
`dipHeight c₀ r (13 * r / 32)`, are composites of the words
`TangleB.RibbonCat.dipSlabs true` and `TangleB.RibbonCat.dipSlabs false` with one and the same
class (`FramedTangleB.IsLowDip.exists_comp_wordClass`).

Both tangles are straightened at the level `dipHeight c₀ r (7 * r / 16)` by the same
straightening of a band of regular levels, and cut there: the parts above the level have the
same oriented image and the same framing, and the parts below read as the words of the dips.
-/

open Set Autonomous.WordCat
open scoped ContDiff

namespace TangleB

variable {a c a' c' : ℕ}

/-- A band of regular levels may be narrowed. -/
private theorem IsLevelBand.mono {S : TangleB a c} {ζ δ δ' : ℝ} {ξ : ℝ → ℝ}
    (hB : S.IsLevelBand ζ δ ξ) (hδ' : 0 < δ') (hle : δ' ≤ δ) : S.IsLevelBand ζ δ' ξ :=
  ⟨hδ', by linarith [hB.lt_level], by linarith [hB.level_add_lt], hB.contDiff,
    fun j hj hz => hB.vert_ne_zero j hj (lt_of_lt_of_le hz hle),
    fun p hp hz => hB.deriv_eq_zero p hp (lt_of_lt_of_le hz hle),
    fun p hp hz => hB.apply_mem p hp (lt_of_lt_of_le hz hle),
    fun p hp q hq hz hqz hne => hB.fst_ne p hp q hq (lt_of_lt_of_le hz hle) hqz hne,
    fun p hp q hq hz hqz hlt => hB.apply_lt p hp q hq (lt_of_lt_of_le hz hle) hqz hlt⟩

/-- A band of regular levels of a tangle is a band of regular levels of every tangle in a box
of the same size whose oriented image in the band lies in that of the tangle. -/
theorem IsLevelBand.of_orientedCarrier {S : TangleB a c} {S' : TangleB a' c'} {ζ δ : ℝ}
    {ξ : ℝ → ℝ} (hB : S.IsLevelBand ζ δ ξ) (hw : S'.width = S.width)
    (hh : S'.height = S.height)
    (hoc : ∀ q ∈ S'.orientedCarrier, |q.1.2.2 - ζ| < δ → q ∈ S.orientedCarrier) :
    S'.IsLevelBand ζ δ ξ := by
  have hcar : ∀ p ∈ S'.carrier, |p.2.2 - ζ| < δ → p ∈ S.carrier := by
    intro p hp hz
    rw [← S'.image_fst_orientedCarrier] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rw [← S.image_fst_orientedCarrier]
    exact ⟨q, hoc q hq hz, rfl⟩
  refine ⟨hB.pos, hB.lt_level, hh ▸ hB.level_add_lt, hB.contDiff, fun j hj hz => ?_,
    fun p hp hz => hB.deriv_eq_zero p (hcar p hp hz) hz,
    fun p hp hz => hw ▸ hB.apply_mem p (hcar p hp hz) hz,
    fun p hp q hq hz hqz hne => hB.fst_ne p (hcar p hp hz) q (hcar q hq (hqz ▸ hz)) hz hqz hne,
    fun p hp q hq hz hqz hlt => hB.apply_lt p (hcar p hp hz) q (hcar q hq (hqz ▸ hz)) hz hqz hlt⟩
  obtain ⟨u, hu, k, hk, rfl⟩ := S.exists_mem_jets_of_mem_orientedCarrier
    (hoc j (S'.jets_subset_orientedCarrier hj) hz)
  have h1 := hB.vert_ne_zero _ hu hz
  intro h0
  apply h1
  show k * j.2.2.2 = 0
  rw [h0, mul_zero]

/-- The differential of the straightening displacement is linear in the vector. -/
theorem levelShiftVec_smul (ζ δ : ℝ) (ξ : ℝ → ℝ) (p v : ℝ × ℝ × ℝ) (k : ℝ) :
    levelShiftVec ζ δ ξ p (k • v) = k • levelShiftVec ζ δ ξ p v := by
  simp only [levelShiftVec, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.smul_mk, mul_zero]
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · show _ = _
    ring
  · show _ = _
    ring

/-- The straightening map of points with velocities commutes with the positive multiples of the
velocities. -/
theorem levelJet_smul (ζ δ : ℝ) (ξ : ℝ → ℝ) (s : ℝ) (p v : ℝ × ℝ × ℝ) (k : ℝ) :
    levelJet ζ δ ξ s (p, k • v) = ((levelJet ζ δ ξ s (p, v)).1, k • (levelJet ζ δ ξ s (p, v)).2) := by
  simp only [levelJet, levelShiftVec_smul, smul_add, smul_comm k s]

/-- The oriented image of a straightened tangle is the image of the oriented image of the tangle
under the straightening map. -/
theorem mem_orientedCarrier_levelStraighten {S : TangleB a c} {ζ δ : ℝ} {ξ : ℝ → ℝ}
    (hB : S.IsLevelBand ζ δ ξ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {q' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    q' ∈ (S.levelStraighten hB s hs).orientedCarrier ↔
      ∃ q ∈ S.orientedCarrier, levelJet ζ δ ξ s q = q' := by
  rw [mem_orientedCarrier_iff_comp]
  constructor
  · rintro ⟨κ, t, ht, k, hk, rfl⟩
    refine ⟨(S.comp κ t, k • deriv (S.comp κ) t),
      S.mem_orientedCarrier_iff_comp.2 ⟨κ, t, ht, k, hk, rfl⟩, ?_⟩
    rw [levelJet_smul, ← levelStraighten_jet hB hs κ t]
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨κ, t, ht, k, hk, rfl⟩ := S.mem_orientedCarrier_iff_comp.1 hq
    refine ⟨κ, t, ht, k, hk, ?_⟩
    rw [levelJet_smul, ← levelStraighten_jet hB hs κ t]

end TangleB

namespace FramedTangleB

open TangleB

variable {a c a' c' : ℕ}

/-- The framing of a straightened framed tangle whose framing vectors in the band are
horizontal: the points are moved, the framing vectors are kept. -/
theorem mem_framing_levelStraighten {T : FramedTangleB a c} {ζ δ : ℝ} {ξ : ℝ → ℝ}
    (hB : T.toTangleB.IsLevelBand ζ δ ξ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hhor : ∀ q ∈ T.framing, |q.1.2.2 - ζ| < δ → q.2.2.2 = 0)
    {q' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    q' ∈ (T.levelStraighten hB s hs).framing ↔
      ∃ q ∈ T.framing, q' = (q.1 + s • levelShift ζ δ ξ q.1, q.2) := by
  have key : ∀ (k : ℝ) (p v ν : ℝ × ℝ × ℝ), (p, ν) ∈ T.framing →
      levelFrameShift ζ δ ξ k p v ν = 0 := by
    intro k p v ν hq
    by_cases hz : |p.2.2 - ζ| < δ
    · exact levelFrameShift_of_snd_snd_eq_zero (hhor (p, ν) hq hz) k p v
    · exact levelFrameShift_of_levelBump_eq_zero
        (levelBump_eq_zero hB.pos (by linarith [not_lt.1 hz, hB.pos])) k v ν
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    · refine ⟨(T.arc i t, T.arcFrame i t), Or.inl ⟨i, t, ht, rfl⟩, ?_⟩
      show (T.arc i t + s • levelShift ζ δ ξ (T.arc i t),
        T.arcFrame i t + s • levelFrameShift ζ δ ξ _ (T.arc i t) (deriv (T.arc i) t)
          (T.arcFrame i t)) = _
      rw [key _ _ _ _ (Or.inl ⟨i, t, ht, rfl⟩), smul_zero, add_zero]
    · refine ⟨(T.circle j t, T.circleFrame j t), Or.inr ⟨j, t, rfl⟩, ?_⟩
      show (T.circle j t + s • levelShift ζ δ ξ (T.circle j t),
        T.circleFrame j t + s • levelFrameShift ζ δ ξ _ (T.circle j t) (deriv (T.circle j) t)
          (T.circleFrame j t)) = _
      rw [key _ _ _ _ (Or.inr ⟨j, t, rfl⟩), smul_zero, add_zero]
  · rintro ⟨q, hq, rfl⟩
    rcases hq with ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩
    · refine Or.inl ⟨i, t, ht, ?_⟩
      show _ = (T.arc i t + s • levelShift ζ δ ξ (T.arc i t),
        T.arcFrame i t + s • levelFrameShift ζ δ ξ _ (T.arc i t) (deriv (T.arc i) t)
          (T.arcFrame i t))
      rw [key _ _ _ _ (Or.inl ⟨i, t, ht, rfl⟩), smul_zero, add_zero]
    · refine Or.inr ⟨j, t, ?_⟩
      show _ = (T.circle j t + s • levelShift ζ δ ξ (T.circle j t),
        T.circleFrame j t + s • levelFrameShift ζ δ ξ _ (T.circle j t) (deriv (T.circle j) t)
          (T.circleFrame j t))
      rw [key _ _ _ _ (Or.inr ⟨j, t, rfl⟩), smul_zero, add_zero]

end FramedTangleB

namespace FramedTangleB

open TangleB

namespace IsLowDip

variable {a c : ℕ} {T : FramedTangleB a c} {Lc cable Rc : List (ℝ × Bool)}
  {x₀ r ρ c₀ e σ : ℝ}

/-- The levels of the collar above the crossings of the dip with the cable are regular. -/
theorem exists_isLevelWord_of_mem (h : T.IsLowDip Lc cable Rc x₀ r ρ c₀ e σ) {z : ℝ}
    (hz : z ∈ Icc (dipHeight c₀ r (13 * r / 32)) (dipHeight c₀ r (15 * r / 32))) :
    ∃ l, T.toTangleB.IsLevelWord 0 T.width z l := by
  have hr := h.r_pos
  obtain ⟨τ, hτ, rfl⟩ : ∃ τ ∈ Icc (13 * r / 32) (15 * r / 32), dipHeight c₀ r τ = z :=
    intermediate_value_Icc (by linarith) (contDiff_dipHeight hr).continuous.continuousOn hz
  refine h.exists_isLevelWord_of_pos (by linarith [hτ.1]) hτ.2 fun q hq => ?_
  have h1 := abs_le.1 (h.cable_mem q hq)
  intro h2
  linarith [h1.2, hτ.1]

/-- A framed tangle with a dip in its bottom collar is vertical near its bottom face. -/
theorem isVerticalAt_zero (h : T.IsLowDip Lc cable Rc x₀ r ρ c₀ e σ) :
    T.toTangleB.IsVerticalAt 0 := by
  have hr := h.r_pos
  have hc := h.c₀_pos
  refine ⟨c₀ / 4, by positivity, fun j hj hz => ?_⟩
  rw [sub_zero] at hz
  have hz' : j.1.2.2 < c₀ / 4 := (le_abs_self _).trans_lt hz
  have hoc : (j.1, j.2) ∈ T.toTangleB.orientedCarrier :=
    T.toTangleB.jets_subset_orientedCarrier hj
  rcases (h.mem_iff j.1 j.2 (hz'.le.trans h.quarter_lt.le)).1 hoc with
    ⟨q, -, -, hy, -, hv1, hv2, -⟩ | ⟨s, -, k, -, hp, -⟩
  · exact ⟨hy, hv1, hv2⟩
  · have e2 : j.1.2.2 = dipHeight c₀ r (s - (x₀ - r / 4)) := by
      rw [hp]
      rfl
    linarith [le_dipHeight hc hr (s - (x₀ - r / 4))]

/-- A framed tangle with a dip in its bottom collar has the framing `(0, -1, 0)` near its
bottom face. -/
theorem isFlatAt_zero (h : T.IsLowDip Lc cable Rc x₀ r ρ c₀ e σ) : T.IsFlatAt 0 := by
  have hc := h.c₀_pos
  refine ⟨c₀ / 4, by positivity, fun q hq hz => h.flat q hq ?_⟩
  rw [sub_zero] at hz
  exact ((le_abs_self _).trans_lt hz).le.trans h.quarter_lt.le

/-- **Cutting a dip off.** A framed tangle with a dip in its bottom collar, straightened over a
band of regular levels around the height `dipHeight c₀ r (7 * r / 16)` inside the collar and
above the crossings, has a part below that height and a part above it; the part below has the
blackboard framing and vertical ends and reads as the word of the dip. -/
theorem exists_isSlabOf_levelStraighten (h : T.IsLowDip Lc cable Rc x₀ r ρ c₀ e σ) {δ : ℝ}
    {ξ : ℝ → ℝ} (hB : T.toTangleB.IsLevelBand (dipHeight c₀ r (7 * r / 16)) δ ξ)
    (hδ₁ : dipHeight c₀ r (13 * r / 32) ≤ dipHeight c₀ r (7 * r / 16) - δ)
    (hδ₂ : dipHeight c₀ r (7 * r / 16) + δ ≤ dipHeight c₀ r (15 * r / 32))
    (hvtop : T.toTangleB.IsVerticalAt T.height) (hftop : T.IsFlatAt T.height) :
    ∃ (a₁ c₁ a₂ c₂ : ℕ) (X₁ : FramedTangleB a₁ c₁) (X₂ : FramedTangleB a₂ c₂),
      X₁.IsSlabOf (T.levelStraighten hB 1 ⟨zero_le_one, le_refl 1⟩) 0
        (dipHeight c₀ r (7 * r / 16)) ∧
      X₂.IsSlabOf (T.levelStraighten hB 1 ⟨zero_le_one, le_refl 1⟩)
        (dipHeight c₀ r (7 * r / 16)) T.height ∧
      X₁.IsBlackboard ∧ X₁.toTangleB.HasVerticalEnds ∧
      X₁.toTangleB.IsMorseWord (RibbonCat.dipSlabs (decide (σ < 0)) (decide (0 < e))
        (Lc.map Prod.snd) (cable.map Prod.snd) (Rc.map Prod.snd)) := by
  have hr := h.r_pos
  have hI : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
  have hδ := hB.pos
  have hζ0 : 0 < dipHeight c₀ r (7 * r / 16) :=
    (h.level_bounds (τ := 7 * r / 16) (by positivity) (by linarith)).1
  have hζH : dipHeight c₀ r (7 * r / 16) < T.height := by linarith [h.top_lt]
  -- the straightened tangle at the bottom, at the top and at the cut level
  have hv : T.toTangleB.HasVerticalEnds :=
    TangleB.hasVerticalEnds_of_isVerticalAt h.isVerticalAt_zero hvtop
  have hv' : (T.levelStraighten hB 1 hI).toTangleB.HasVerticalEnds := hv.levelStraighten hB hI
  have hvζ : (T.levelStraighten hB 1 hI).toTangleB.IsVerticalAt (dipHeight c₀ r (7 * r / 16)) :=
    TangleB.isVerticalAt_levelStraighten hB
  have hflat : ∀ q' ∈ (T.levelStraighten hB 1 hI).framing,
      q'.1.2.2 ≤ dipHeight c₀ r (15 * r / 32) → q'.2 = (0, -1, 0) := by
    intro q' hq' hz
    obtain ⟨q, hq, e1, e2⟩ := T.exists_mem_framing_of_mem_framing_levelStraighten hB hI hq'
    have e3 := h.flat q hq (by rwa [← e1])
    rw [e2 (by rw [e3]), e3]
  have hfζ : (T.levelStraighten hB 1 hI).IsFlatAt (dipHeight c₀ r (7 * r / 16)) :=
    ⟨δ, hδ, fun q' hq' hz => hflat q' hq' (by linarith [(abs_lt.1 hz).2])⟩
  obtain ⟨a₁, c₁, X₁, hX₁⟩ := exists_isSlabOf (T := T.levelStraighten hB 1 hI) le_rfl hζ0
    hζH.le (hv'.isVerticalAt (Or.inl rfl)) hvζ (h.isFlatAt_zero.levelStraighten hB hI) hfζ
  obtain ⟨a₂, c₂, X₂, hX₂⟩ := exists_isSlabOf (T := T.levelStraighten hB 1 hI) hζ0.le hζH
    le_rfl hvζ (hv'.isVerticalAt (Or.inr rfl)) hfζ (hftop.levelStraighten hB hI)
  refine ⟨a₁, c₁, a₂, c₂, X₁, X₂, hX₁, hX₂,
    hX₁.isBlackboard fun q hq hz => hflat q hq (by linarith [hz.2]), ?_, ?_⟩
  · have hoc : ∀ p v, (p, v) ∈ X₁.toTangleB.orientedCarrier →
        (p + (0, 0, (0 : ℝ)), v) ∈ (T.levelStraighten hB 1 hI).toTangleB.orientedCarrier :=
      fun p v hpv => ((hX₁.2.2.1 p v).1 hpv).1
    refine TangleB.hasVerticalEnds_of_isVerticalAt
      (TangleB.isVerticalAt_of_forall_mem_orientedCarrier hoc ?_)
      (TangleB.isVerticalAt_of_forall_mem_orientedCarrier hoc ?_)
    · rw [add_zero]
      exact hv'.isVerticalAt (Or.inl rfl)
    · rw [add_zero, hX₁.2.1, sub_zero]
      exact hvζ
  · refine hX₁.isMorseWord le_rfl hζH.le ?_
    exact TangleB.isWordIn_of_bandMove (S := T.toTangleB)
      (S' := (T.levelStraighten hB 1 hI).toTangleB)
      (Ψ := TangleB.levelJet (dipHeight c₀ r (7 * r / 16)) δ ξ 1) rfl
      (fun κ t => TangleB.levelStraighten_jet hB hI κ t)
      (TangleB.levelJet_snd_snd (dipHeight c₀ r (7 * r / 16)) δ ξ 1)
      (fun j hj => TangleB.levelJet_of_not_lt hB.pos 1 hj)
      (fun j hj j' hj' hz hzz hlt => hB.levelJet_fst_lt hI hj hj' hz hzz hlt)
      (fun z hz => h.exists_isLevelWord_of_mem
        ⟨by linarith [(abs_lt.1 hz).1], by linarith [(abs_lt.1 hz).2]⟩)
      h.isWordIn

/-- The word on the bottom line of a framed tangle with a dip in its bottom collar, whose top is
vertical with the framing `(0, -1, 0)`: the signs of the strands of the collar. -/
theorem botWord_eq (h : T.IsLowDip Lc cable Rc x₀ r ρ c₀ e σ)
    (hvtop : T.toTangleB.IsVerticalAt T.height) (hftop : T.IsFlatAt T.height) :
    T.botWord = Lc.map Prod.snd ++ (cable.map Prod.snd ++ Rc.map Prod.snd) := by
  have hr := h.r_pos
  have hc := h.c₀_pos
  have h1 : dipHeight c₀ r (13 * r / 32) < dipHeight c₀ r (7 * r / 16) := by
    rw [dipHeight_lt_iff hc hr, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    linarith
  have h2 : dipHeight c₀ r (7 * r / 16) < dipHeight c₀ r (15 * r / 32) := by
    rw [dipHeight_lt_iff hc hr, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    linarith
  have hζ0 : 0 < dipHeight c₀ r (7 * r / 16) :=
    (h.level_bounds (τ := 7 * r / 16) (by positivity) (by linarith)).1
  obtain ⟨l, hl⟩ := h.exists_isLevelWord_of_mem (z := dipHeight c₀ r (7 * r / 16)) ⟨h1.le, h2.le⟩
  obtain ⟨δ₀, ξ, hB₀, -⟩ := hl.exists_isLevelBand ⟨hζ0, h2.trans h.top_lt⟩
  have hB := hB₀.mono (δ' := min δ₀ (min (dipHeight c₀ r (7 * r / 16) -
    dipHeight c₀ r (13 * r / 32)) (dipHeight c₀ r (15 * r / 32) - dipHeight c₀ r (7 * r / 16))))
    (lt_min hB₀.pos (lt_min (sub_pos.2 h1) (sub_pos.2 h2))) (min_le_left _ _)
  have hm₁ := (min_le_right δ₀ (min (dipHeight c₀ r (7 * r / 16) -
    dipHeight c₀ r (13 * r / 32)) (dipHeight c₀ r (15 * r / 32) -
    dipHeight c₀ r (7 * r / 16)))).trans (min_le_left _ _)
  have hm₂ := (min_le_right δ₀ (min (dipHeight c₀ r (7 * r / 16) -
    dipHeight c₀ r (13 * r / 32)) (dipHeight c₀ r (15 * r / 32) -
    dipHeight c₀ r (7 * r / 16)))).trans (min_le_right _ _)
  obtain ⟨a₁, c₁, a₂, c₂, X₁, X₂, hX₁, hX₂, -, -, hW⟩ :=
    h.exists_isSlabOf_levelStraighten hB (by linarith) (by linarith) hvtop hftop
  have hprod := hX₁.isProduct hX₂ (isSlabOf_self _) hζ0.le (h2.trans h.top_lt).le
  rw [(T.fixedEndIsotopic_levelStraighten hB).isotopic.freeEndIsotopic.botWord_eq,
    hprod.1.botWord_eq]
  exact hW.isPath.1

/-- **The class of a dip in the bottom collar.** Let `T₁` and `T₂` be framed tangles in boxes of
the same size with dips in their bottom collars, over the same strands, with the same profile
and run in the same direction, that have the same oriented image and the same framing above the
height `dipHeight c₀ r (13 * r / 32)`, above the crossings of the dips with the cable; let `T₁`
be vertical with the framing `(0, -1, 0)` near its top face. Then there is one class `up` such
that the class of each of the two tangles is the class of the word of its dip followed by
`up`. -/
theorem exists_comp_wordClass (G : TangleB.FramedHom.Stacking) {a' c' : ℕ}
    {T' : FramedTangleB a' c'} {x₀' ρ' σ' : ℝ}
    (h : T.IsLowDip Lc cable Rc x₀ r ρ c₀ e σ) (h' : T'.IsLowDip Lc cable Rc x₀' r ρ' c₀ e σ')
    (hw : T'.width = T.width) (hh : T'.height = T.height)
    (hoc : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), dipHeight c₀ r (13 * r / 32) ≤ q.1.2.2 →
      (q ∈ T.toTangleB.orientedCarrier ↔ q ∈ T'.toTangleB.orientedCarrier))
    (hfr : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ), dipHeight c₀ r (13 * r / 32) ≤ q.1.2.2 →
      (q ∈ T.framing ↔ q ∈ T'.framing))
    (hvtop : T.toTangleB.IsVerticalAt T.height) (hftop : T.IsFlatAt T.height) {w : List Bool}
    {f f' : TangleB.FramedHom
      (Lc.map Prod.snd ++ (cable.map Prod.snd ++ Rc.map Prod.snd)) w}
    (hf : f.IsClassOf T) (hf' : f'.IsClassOf T') :
    ∃ up : TangleB.FramedHom (Lc.map Prod.snd ++ decide (0 < e) ::
        (cable.map Prod.snd ++ (!decide (0 < e)) :: Rc.map Prod.snd)) w,
      f = G.comp (G.wordClass _ (RibbonCat.isPath_dipSlabs (decide (σ < 0)) (decide (0 < e))
        (Lc.map Prod.snd) (cable.map Prod.snd) (Rc.map Prod.snd))) up ∧
      f' = G.comp (G.wordClass _ (RibbonCat.isPath_dipSlabs (decide (σ' < 0)) (decide (0 < e))
        (Lc.map Prod.snd) (cable.map Prod.snd) (Rc.map Prod.snd))) up := by
  have hr := h.r_pos
  have hc := h.c₀_pos
  have hI : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_refl 1⟩
  have h1 : dipHeight c₀ r (13 * r / 32) < dipHeight c₀ r (7 * r / 16) := by
    rw [dipHeight_lt_iff hc hr, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    linarith
  have h2 : dipHeight c₀ r (7 * r / 16) < dipHeight c₀ r (15 * r / 32) := by
    rw [dipHeight_lt_iff hc hr, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    linarith
  have hζ0 : 0 < dipHeight c₀ r (7 * r / 16) :=
    (h.level_bounds (τ := 7 * r / 16) (by positivity) (by linarith)).1
  have hζH : dipHeight c₀ r (7 * r / 16) < T.height := h2.trans h.top_lt
  -- one band of regular levels around the cut level for both tangles
  obtain ⟨l, hl⟩ := h.exists_isLevelWord_of_mem (z := dipHeight c₀ r (7 * r / 16)) ⟨h1.le, h2.le⟩
  obtain ⟨δ₀, ξ, hB₀, -⟩ := hl.exists_isLevelBand ⟨hζ0, hζH⟩
  obtain ⟨δ, hδ, hδ₀, hδ₁, hδ₂⟩ : ∃ δ, 0 < δ ∧ δ ≤ δ₀ ∧
      dipHeight c₀ r (13 * r / 32) ≤ dipHeight c₀ r (7 * r / 16) - δ ∧
      dipHeight c₀ r (7 * r / 16) + δ ≤ dipHeight c₀ r (15 * r / 32) := by
    refine ⟨min δ₀ (min (dipHeight c₀ r (7 * r / 16) - dipHeight c₀ r (13 * r / 32))
      (dipHeight c₀ r (15 * r / 32) - dipHeight c₀ r (7 * r / 16))),
      lt_min hB₀.pos (lt_min (sub_pos.2 h1) (sub_pos.2 h2)), min_le_left _ _, ?_, ?_⟩
    · have := (min_le_right δ₀ (min (dipHeight c₀ r (7 * r / 16) -
        dipHeight c₀ r (13 * r / 32)) (dipHeight c₀ r (15 * r / 32) -
        dipHeight c₀ r (7 * r / 16)))).trans (min_le_left _ _)
      linarith
    · have := (min_le_right δ₀ (min (dipHeight c₀ r (7 * r / 16) -
        dipHeight c₀ r (13 * r / 32)) (dipHeight c₀ r (15 * r / 32) -
        dipHeight c₀ r (7 * r / 16)))).trans (min_le_right _ _)
      linarith
  have hB : T.toTangleB.IsLevelBand (dipHeight c₀ r (7 * r / 16)) δ ξ := hB₀.mono hδ hδ₀
  have hB' : T'.toTangleB.IsLevelBand (dipHeight c₀ r (7 * r / 16)) δ ξ :=
    hB.of_orientedCarrier hw hh fun q hq hz =>
      (hoc q (by linarith [(abs_lt.1 hz).1])).2 hq
  -- the top of the second tangle
  have hvtop' : T'.toTangleB.IsVerticalAt T'.height := by
    obtain ⟨η, hη, H⟩ := hvtop.exists_forall_orientedCarrier
    refine ⟨min η (T.height - dipHeight c₀ r (13 * r / 32)), lt_min hη (by linarith),
      fun j hj hz => ?_⟩
    rw [hh] at hz
    have hz1 := lt_of_lt_of_le hz (min_le_left _ _)
    have hz2 := lt_of_lt_of_le hz (min_le_right _ _)
    exact H j ((hoc j (by linarith [(abs_lt.1 hz2).1])).2
      (T'.toTangleB.jets_subset_orientedCarrier hj)) hz1
  have hftop' : T'.IsFlatAt T'.height := by
    obtain ⟨η, hη, H⟩ := hftop
    refine ⟨min η (T.height - dipHeight c₀ r (13 * r / 32)), lt_min hη (by linarith),
      fun q hq hz => ?_⟩
    rw [hh] at hz
    have hz1 := lt_of_lt_of_le hz (min_le_left _ _)
    have hz2 := lt_of_lt_of_le hz (min_le_right _ _)
    exact H q ((hfr q (by linarith [(abs_lt.1 hz2).1])).2 hq) hz1
  -- both tangles are cut at the level
  obtain ⟨a₁, c₁, a₂, c₂, X₁, X₂, hX₁, hX₂, hbb, hve, hW⟩ :=
    h.exists_isSlabOf_levelStraighten hB hδ₁ hδ₂ hvtop hftop
  obtain ⟨b₁, d₁, b₂, d₂, Y₁, Y₂, hY₁, -, hbb', hve', hW'⟩ :=
    h'.exists_isSlabOf_levelStraighten hB' hδ₁ hδ₂ hvtop' hftop'
  -- the part above of the first tangle is also the part above of the second
  have hX₂' : X₂.IsSlabOf (T'.levelStraighten hB' 1 hI) (dipHeight c₀ r (7 * r / 16))
      T'.height := by
    refine ⟨hX₂.1.trans hw.symm, by rw [hX₂.2.1, hh], fun p v => ?_, fun p ν => ?_⟩
    · rw [hX₂.2.2.1 p v, hh]
      refine Iff.symm (and_congr_left fun hp => ?_)
      have hp0 : dipHeight c₀ r (7 * r / 16) ≤ (p + (0, 0, dipHeight c₀ r (7 * r / 16))).2.2 := by
        show _ ≤ p.2.2 + _
        linarith [hp.1]
      have k := TangleB.mem_orientedCarrier_levelStraighten hB hI
        (q' := (p + (0, 0, dipHeight c₀ r (7 * r / 16)), v))
      have k' := TangleB.mem_orientedCarrier_levelStraighten hB' hI
        (q' := (p + (0, 0, dipHeight c₀ r (7 * r / 16)), v))
      constructor
      · intro hq'
        obtain ⟨q, hq, e1⟩ := k'.1 hq'
        refine k.2 ⟨q, (hoc q ?_).2 hq, e1⟩
        rw [← (TangleB.levelJet_snd_snd (dipHeight c₀ r (7 * r / 16)) δ ξ 1 q).1, e1]
        linarith
      · intro hq'
        obtain ⟨q, hq, e1⟩ := k.1 hq'
        refine k'.2 ⟨q, (hoc q ?_).1 hq, e1⟩
        rw [← (TangleB.levelJet_snd_snd (dipHeight c₀ r (7 * r / 16)) δ ξ 1 q).1, e1]
        linarith
    · have hhor : ∀ q ∈ T.framing, |q.1.2.2 - dipHeight c₀ r (7 * r / 16)| < δ →
          q.2.2.2 = 0 := fun q hq hz => by
        rw [h.flat q hq (by linarith [(abs_lt.1 hz).2])]
      have hhor' : ∀ q ∈ T'.framing, |q.1.2.2 - dipHeight c₀ r (7 * r / 16)| < δ →
          q.2.2.2 = 0 := fun q hq hz => by
        rw [h'.flat q hq (by linarith [(abs_lt.1 hz).2])]
      have hz : ∀ q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ),
          (q.1 + (1 : ℝ) • TangleB.levelShift (dipHeight c₀ r (7 * r / 16)) δ ξ q.1).2.2 =
            q.1.2.2 := fun q => by
        simp [TangleB.levelShift]
      rw [hX₂.2.2.2 p ν, hh]
      refine Iff.symm (and_congr_left fun hp => ?_)
      have hp0 : dipHeight c₀ r (7 * r / 16) ≤ (p + (0, 0, dipHeight c₀ r (7 * r / 16))).2.2 := by
        show _ ≤ p.2.2 + _
        linarith [hp.1]
      rw [mem_framing_levelStraighten hB' hI hhor', mem_framing_levelStraighten hB hI hhor]
      constructor
      · rintro ⟨q, hq, e1⟩
        refine ⟨q, (hfr q ?_).2 hq, e1⟩
        rw [← hz q, ← congrArg (fun x => x.1.2.2) e1]
        linarith
      · rintro ⟨q, hq, e1⟩
        refine ⟨q, (hfr q ?_).1 hq, e1⟩
        rw [← hz q, ← congrArg (fun x => x.1.2.2) e1]
        linarith
  -- the parts below have the classes of the words of the dips
  have hc₁ : (G.wordClass _ (RibbonCat.isPath_dipSlabs (decide (σ < 0)) (decide (0 < e))
      (Lc.map Prod.snd) (cable.map Prod.snd) (Rc.map Prod.snd))).IsClassOf X₁ :=
    G.isClassOf_wordClass_of_botWord_eq _ X₁ hbb hve hW _ hW.isPath.1
  have hc₁' : (G.wordClass _ (RibbonCat.isPath_dipSlabs (decide (σ' < 0)) (decide (0 < e))
      (Lc.map Prod.snd) (cable.map Prod.snd) (Rc.map Prod.snd))).IsClassOf Y₁ :=
    G.isClassOf_wordClass_of_botWord_eq _ Y₁ hbb' hve' hW' _ hW'.isPath.1
  -- the straightened tangles are the products of their parts
  have hprod : X₂.IsProduct X₁ (T.levelStraighten hB 1 hI) :=
    hX₁.isProduct hX₂ (isSlabOf_self _) hζ0.le hζH.le
  have hprod' : X₂.IsProduct Y₁ (T'.levelStraighten hB' 1 hI) :=
    hY₁.isProduct hX₂' (isSlabOf_self _) hζ0.le (hh ▸ hζH).le
  have hfs : f.IsClassOf (T.levelStraighten hB 1 hI) :=
    hf.of_freeEndIsotopic (T.fixedEndIsotopic_levelStraighten hB).isotopic.freeEndIsotopic
  have hfs' : f'.IsClassOf (T'.levelStraighten hB' 1 hI) :=
    hf'.of_freeEndIsotopic (T'.fixedEndIsotopic_levelStraighten hB').isotopic.freeEndIsotopic
  have hX₂e : X₂.HasEnds (Lc.map Prod.snd ++ decide (0 < e) ::
      (cable.map Prod.snd ++ (!decide (0 < e)) :: Rc.map Prod.snd)) w :=
    ⟨hprod.1.botWord_eq_topWord.trans hc₁.1.2, hprod.1.topWord_eq.symm.trans hfs.1.2⟩
  refine ⟨TangleB.FramedHom.mk X₂ hX₂e, ?_, ?_⟩
  · exact (G.isComp_iff _ _ _).1 ⟨_, _, _, _, _, _, X₁, X₂, _, hc₁,
      TangleB.FramedHom.isClassOf_mk _ _, hfs, hprod⟩
  · exact (G.isComp_iff _ _ _).1 ⟨_, _, _, _, _, _, Y₁, X₂, _, hc₁',
      TangleB.FramedHom.isClassOf_mk _ _, hfs', hprod'⟩

end IsLowDip

end FramedTangleB
