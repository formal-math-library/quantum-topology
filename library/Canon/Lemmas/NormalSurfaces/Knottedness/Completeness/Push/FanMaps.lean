/-
The gaps of a surface among those of its fan, and back.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.FanSide

/-!
# The gaps of a surface and of its fan

The gaps of a surface are found among those of its fan. The others are nested at free corners.
Both maps are given, with their values and their being inverse on faces.

## Main definitions

* `PatternedComplex.fanLake`: the chosen end in a lake at a vertex.
* `PatternedComplex.IsFanEnds.fanGap`, `PatternedComplex.IsFanEnds.unfanGap`: a gap among the new
  ones, and a new gap among the old ones.
* `PatternedComplex.IsFanEnds.IsNestedGap`: the new gaps nested at free corners.

## Main results

* `PatternedComplex.IsFanEnds.faceSetoid_unfanGap_fanGap`, `faceSetoid_fanGap_unfanGap`: the two
  maps are inverse on faces.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function

variable {C : PatternedComplex} {U : Finset (Fin C.size)}

open Classical in
/-- The chosen end in a lake at the vertex of a tail. -/
noncomputable def fanLake (U : Finset (Fin C.size)) (d : Fin C.size) : Fin C.size :=
  if hex : ∃ u, (u ∈ U ∧ C.kind u = .lake) ∧ C.vertexSetoid d u then hex.choose else d

namespace IsFanEnds

variable (h : IsFanEnds U) (Q : C.Pattern)
include h

/-- A boundary dart with a chosen tail has a mate with a chosen head. -/
theorem flip_boundaryMate_mem {d : Fin C.size} (hd : C.kind d ≠ .glued) (hU : d ∈ U) :
    C.flip (C.boundaryMate d) ∈ U := by
  obtain ⟨x, hx, hxe⟩ := exists_apply_eq_chainEnd C.flip_flip C.flip_ne C.glue_glue
    (glue_eq_self_iff.2 hd) (P := fun x => x ∈ U) hU
    fun x hx hne => (h.glue_mem_iff ((C.glue_ne_iff _).1 hne)).2 (by rwa [C.flip_flip])
  rw [show C.boundaryMate d = C.flip x from hxe.symm, C.flip_flip]
  exact hx

/-- A boundary dart with a chosen head has a mate with a chosen tail. -/
theorem boundaryMate_mem {d : Fin C.size} (hd : C.kind d ≠ .glued) (hU : C.flip d ∈ U) :
    C.boundaryMate d ∈ U := by
  obtain ⟨x, hx, hxe⟩ := exists_apply_eq_chainEnd C.flip_flip C.flip_ne C.glue_glue
    (glue_eq_self_iff.2 hd) (P := fun x => C.flip x ∈ U) hU
    fun x hx hne => (h.glue_mem _ ((C.glue_ne_iff _).1 hne)).2 hx
  rw [show C.boundaryMate d = C.flip x from hxe.symm]
  exact hx

/-- The chosen end of a vertex in a lake is one dart. -/
theorem fanLake_eq {d u : Fin C.size} (hu : u ∈ U) (hk : C.kind u = .lake)
    (hdu : C.vertexSetoid d u) : fanLake U d = u := by
  have hex : ∃ u, (u ∈ U ∧ C.kind u = .lake) ∧ C.vertexSetoid d u :=
    ⟨u, ⟨hu, hk⟩, hdu⟩
  rw [fanLake, dif_pos hex]
  obtain ⟨⟨hU, hl⟩, hv⟩ := hex.choose_spec
  have hend := h.unique u hu _ hU (Setoid.trans' _ (Setoid.symm' _ hdu) hv)
  have hle : C.endSetoid ≤ StateCircles.circleSetoid C.flip C.glue := by
    refine Setoid.eqvGen_le ?_
    rintro a _ ⟨-, rfl⟩
    exact Setoid.trans' _ (StateCircles.circleSetoid_right C.flip C.glue a)
      (StateCircles.circleSetoid_left C.flip C.glue (C.glue a))
  rcases eq_or_eq_boundaryMate (by rw [hk]; decide) (by rw [hl]; decide) (hle hend) with e | e
  · exact e
  · exact absurd (h.flip_boundaryMate_mem (by rw [hk]; decide) hu)
      (h.flip_notMem (by rwa [← e]))

/-- Where points come there is a chosen end in a lake. -/
theorem fanLake_spec (hlake : ∀ d ∈ U, ∃ u ∈ U, C.endSetoid d u ∧ C.kind u = .lake)
    {d : Fin C.size} (hd : fanLevel U Q.count d ≠ 0) :
    fanLake U d ∈ U ∧ C.kind (fanLake U d) = .lake ∧ C.vertexSetoid d (fanLake U d) ∧
      Q.count (fanLake U d) = fanLevel U Q.count d := by
  obtain ⟨u₀, hu₀, hdu₀⟩ : ∃ u ∈ U, C.vertexSetoid d u := by
    by_contra hno
    exact hd (fanLevel_eq_zero Q fun u hu hdu => hno ⟨u, hu, hdu⟩)
  obtain ⟨u, hu, hend, hk⟩ := hlake u₀ hu₀
  have hdu : C.vertexSetoid d u := Setoid.trans' _ hdu₀ (endSetoid_le_vertexSetoid hend)
  rw [h.fanLake_eq hu hk hdu]
  exact ⟨hu, hk, hdu, (h.fanLevel_eq Q hu hdu).symm⟩

omit h in
/-- One vertex has one chosen end. -/
theorem fanLake_congr (hlake : ∀ d ∈ U, ∃ u ∈ U, C.endSetoid d u ∧ C.kind u = .lake)
    (h : IsFanEnds U) {d e : Fin C.size} (hde : C.vertexSetoid d e)
    (he : fanLevel U Q.count e ≠ 0) : fanLake U d = fanLake U e := by
  obtain ⟨hU, hk, hv, -⟩ := h.fanLake_spec Q hlake he
  exact h.fanLake_eq hU hk (Setoid.trans' _ hde hv)

open Classical in
/-- An old gap among the new ones. -/
noncomputable def fanGap (x : Place Q.count) : Place (h.fan Q).count :=
  if h₁ : x.1 ∈ U then
    ⟨C.next⁻¹ x.1, ⟨fanCount U Q.count (C.next⁻¹ x.1) - Q.count x.1 + x.2.1, by
      show _ < fanCount U Q.count (C.next⁻¹ x.1) + 1
      have := x.2.2
      have := (h.fanLevel_mem Q h₁).2
      have := fanCount_of_free Q (h.prev_free h₁)
      omega⟩⟩
  else if h₂ : C.flip x.1 ∈ U then
    ⟨C.next x.1, ⟨x.2.1, by
      show _ < fanCount U Q.count (C.next x.1) + 1
      have := x.2.2
      have := h.fanLevel_next_of_mem Q h₂
      have := fanCount_of_free Q (h.next_free h₂)
      omega⟩⟩
  else
    ⟨x.1, ⟨fanLevel U Q.count x.1 + x.2.1, by
      show _ < fanCount U Q.count x.1 + 1
      have := x.2.2
      have := fanCount_of_free Q (d := x.1) (not_or.2 ⟨h₁, h₂⟩)
      omega⟩⟩

open Classical in
/-- A new gap among the old ones: the nested ones go to the emptied edge at their vertex. -/
noncomputable def unfanGap (y : Place (h.fan Q).count) : Place Q.count :=
  if y.2.1 < fanLevel U Q.count y.1 then
    if hp : C.flip (C.next⁻¹ y.1) ∈ U then
      ⟨C.next⁻¹ y.1, ⟨min y.2.1 (Q.count (C.next⁻¹ y.1)), by omega⟩⟩
    else ⟨fanLake U y.1, ⟨Q.count (fanLake U y.1) - y.2.1, by omega⟩⟩
  else if hm : y.2.1 ≤ fanLevel U Q.count y.1 + Q.count y.1 then
    ⟨y.1, ⟨y.2.1 - fanLevel U Q.count y.1, by omega⟩⟩
  else ⟨fanLake U (C.next y.1), ⟨Q.count (fanLake U (C.next y.1)) -
    (fanCount U Q.count y.1 - y.2.1), by omega⟩⟩

/-- A new gap nested at a free corner. -/
def IsNestedGap (y : Place (h.fan Q).count) : Prop :=
  y.2.1 < fanLevel U Q.count y.1 ∧ y.1 ∉ U ∧ C.flip (C.next⁻¹ y.1) ∉ U ∨
    fanLevel U Q.count y.1 + Q.count y.1 < y.2.1 ∧ C.next y.1 ∉ U

/-- An old gap at a chosen end. -/
theorem fanGap_of_mem {x : Place Q.count} (h₁ : x.1 ∈ U) :
    (h.fanGap Q x).1 = C.next⁻¹ x.1 ∧
      (h.fanGap Q x).2.1 = fanCount U Q.count (C.next⁻¹ x.1) - Q.count x.1 + x.2.1 := by
  rw [fanGap, dif_pos h₁]
  exact ⟨rfl, rfl⟩

/-- An old gap at a chosen head. -/
theorem fanGap_of_flip_mem {x : Place Q.count} (h₂ : C.flip x.1 ∈ U) :
    (h.fanGap Q x).1 = C.next x.1 ∧ (h.fanGap Q x).2.1 = x.2.1 := by
  rw [fanGap, dif_neg fun hm => h.flip_notMem hm h₂, dif_pos h₂]
  exact ⟨rfl, rfl⟩

/-- An old gap on a free edge. -/
theorem fanGap_of_free {x : Place Q.count} (hx : ¬ IsFanLost U x.1) :
    (h.fanGap Q x).1 = x.1 ∧ (h.fanGap Q x).2.1 = fanLevel U Q.count x.1 + x.2.1 := by
  rw [fanGap, dif_neg fun hm => hx (Or.inl hm), dif_neg fun hm => hx (Or.inr hm)]
  exact ⟨rfl, rfl⟩

/-- A new gap near its tail after a chosen head. -/
theorem unfanGap_of_tail_mem {y : Place (h.fan Q).count} (hj : y.2.1 < fanLevel U Q.count y.1)
    (hp : C.flip (C.next⁻¹ y.1) ∈ U) :
    (h.unfanGap Q y).1 = C.next⁻¹ y.1 ∧ (h.unfanGap Q y).2.1 = y.2.1 := by
  rw [unfanGap, if_pos hj, dif_pos hp]
  refine ⟨rfl, min_eq_left ?_⟩
  have := h.fanLevel_next_of_mem Q hp
  rw [next_flip_prev] at this
  omega

/-- A new gap near its tail after a free corner. -/
theorem unfanGap_of_tail {y : Place (h.fan Q).count} (hj : y.2.1 < fanLevel U Q.count y.1)
    (hp : C.flip (C.next⁻¹ y.1) ∉ U) :
    (h.unfanGap Q y).1 = fanLake U y.1 ∧
      (h.unfanGap Q y).2.1 = Q.count (fanLake U y.1) - y.2.1 := by
  rw [unfanGap, if_pos hj, dif_neg hp]
  exact ⟨rfl, rfl⟩

/-- A new gap between old points. -/
theorem unfanGap_of_middle {y : Place (h.fan Q).count} (hj : ¬ y.2.1 < fanLevel U Q.count y.1)
    (hm : y.2.1 ≤ fanLevel U Q.count y.1 + Q.count y.1) :
    (h.unfanGap Q y).1 = y.1 ∧ (h.unfanGap Q y).2.1 = y.2.1 - fanLevel U Q.count y.1 := by
  rw [unfanGap, if_neg hj, dif_pos hm]
  exact ⟨rfl, rfl⟩

/-- A new gap near its head. -/
theorem unfanGap_of_head {y : Place (h.fan Q).count} (hj : ¬ y.2.1 < fanLevel U Q.count y.1)
    (hm : ¬ y.2.1 ≤ fanLevel U Q.count y.1 + Q.count y.1) :
    (h.unfanGap Q y).1 = fanLake U (C.next y.1) ∧ (h.unfanGap Q y).2.1 =
      Q.count (fanLake U (C.next y.1)) - (fanCount U Q.count y.1 - y.2.1) := by
  rw [unfanGap, if_neg hj, dif_neg hm]
  exact ⟨rfl, rfl⟩

/-- A gap beyond the old points is on a free edge. -/
theorem free_of_head {y : Place (h.fan Q).count}
    (hm : ¬ y.2.1 ≤ fanLevel U Q.count y.1 + Q.count y.1) : ¬ IsFanLost U y.1 := fun hl => by
  have := y.2.2
  change _ < fanCount U Q.count y.1 + 1 at this
  rw [show fanCount U Q.count y.1 = 0 from if_pos hl] at this
  omega

/-- Old gaps are not nested. -/
theorem not_isNestedGap_fanGap (x : Place Q.count) : ¬ h.IsNestedGap Q (h.fanGap Q x) := by
  have hi := x.2.2
  by_cases h₁ : x.1 ∈ U
  · obtain ⟨e₁, e₂⟩ := h.fanGap_of_mem Q h₁
    have := (h.fanLevel_mem Q h₁).2
    have := fanCount_of_free Q (h.prev_free h₁)
    rintro (⟨hlt, -⟩ | ⟨-, hn⟩)
    · have := congrArg (fanLevel U Q.count) e₁
      omega
    · exact hn (by rwa [e₁, next_flip_prev])
  by_cases h₂ : C.flip x.1 ∈ U
  · obtain ⟨e₁, e₂⟩ := h.fanGap_of_flip_mem Q h₂
    rintro (⟨-, -, hn⟩ | ⟨hlt, -⟩)
    · exact hn (by rw [e₁, Perm.inv_def, Equiv.symm_apply_apply]; exact h₂)
    · have := congrArg (fanLevel U Q.count) e₁
      have := h.fanLevel_next_of_mem Q h₂
      omega
  · obtain ⟨e₁, e₂⟩ := h.fanGap_of_free Q (not_or.2 ⟨h₁, h₂⟩)
    have := congrArg (fanLevel U Q.count) e₁
    have := congrArg Q.count e₁
    rintro (⟨hlt, -⟩ | ⟨hlt, -⟩) <;> omega

omit h in
/-- One step along the rim of a region stays on one face. -/
theorem faceSetoid_last {P : C.Pattern} {x y : Place P.count} (hx : x.2.1 = P.count x.1)
    (hy : y.1 = C.next x.1) (hy0 : y.2.1 = 0) : P.faceSetoid x y := by
  refine Relation.EqvGen.rel _ _ ?_
  rw [Pattern.nextGap, dif_neg (by omega)]
  exact Place.ext_val hy hy0

/-- A gap before the end of an edge meets the one round the free corner. -/
theorem nextGap_fan_corner {y z : Place (h.fan Q).count} (hn : C.next y.1 ∉ U)
    (hk : fanCount U Q.count y.1 ≤ y.2.1 + fanLevel U Q.count (C.flip y.1))
    (hz : z.1 = C.next y.1) (hz' : z.2.1 + y.2.1 = fanCount U Q.count y.1) :
    (h.fan Q).nextGap y = z := by
  rw [Pattern.nextGap]
  have := y.2.2
  change _ < fanCount U Q.count y.1 + 1 at this
  by_cases hlt : y.2.1 < fanCount U Q.count y.1
  · rw [dif_pos (show y.2.1 < (h.fan Q).count y.1 from hlt)]
    obtain ⟨e₁, e₂⟩ := h.cornerMate_of_head Q (q := ⟨y.1, ⟨y.2.1, hlt⟩⟩) hk hn
    have e := h.fan_arc_of_isCornerPoint Q
      (Or.inr ⟨hk, hn⟩ : IsCornerPoint Q
        (⟨y.1, ⟨y.2.1, hlt⟩⟩ : Point (fanCount U Q.count)))
    refine Place.ext_val ((congrArg Sigma.fst e).trans (e₁.trans hz.symm)) ?_
    refine (congrArg (· + 1) ((congrArg (fun q : Point (fanCount U Q.count) => q.2.1) e).trans
      e₂)).trans ?_
    dsimp only
    omega
  · rw [dif_neg (show ¬ y.2.1 < (h.fan Q).count y.1 from hlt)]
    exact Place.ext_val hz.symm (by
      simp only [Fin.val_zero]
      omega)

/-- Nested gaps at a tail lead to those at the head before. -/
theorem nextGap_nested_tail {y : Place (h.fan Q).count} (hj : y.2.1 < fanLevel U Q.count y.1)
    (hU : y.1 ∉ U) (hp : C.flip (C.next⁻¹ y.1) ∉ U) :
    ((h.fan Q).nextGap y).1 = C.next⁻¹ y.1 ∧
      ((h.fan Q).nextGap y).2.1 + y.2.1 = fanCount U Q.count (C.next⁻¹ y.1) ∧
      fanLevel U Q.count (C.next⁻¹ y.1) + Q.count (C.next⁻¹ y.1) + y.2.1 <
        fanCount U Q.count (C.next⁻¹ y.1) := by
  have hf : C.flip y.1 ∉ U := fun hm => by
    have := h.fanLevel_eq_zero_of_flip_mem Q hm
    omega
  have hfree := fanCount_of_free Q (not_or.2 ⟨hU, hf⟩)
  have hprev := fanCount_of_free Q (h.prev_free_of_level Q (by omega) hp)
  have hlevel := h.fanLevel_prev Q y.1
  have hlt : y.2.1 < fanCount U Q.count y.1 := by omega
  rw [Pattern.nextGap, dif_pos (show y.2.1 < (h.fan Q).count y.1 from hlt)]
  obtain ⟨e₁, e₂⟩ := h.cornerMate_of_tail Q (q := ⟨y.1, ⟨y.2.1, hlt⟩⟩) hj hp
  have e := h.fan_arc_of_isCornerPoint Q
    (Or.inl ⟨hj, hp⟩ : IsCornerPoint Q
      (⟨y.1, ⟨y.2.1, hlt⟩⟩ : Point (fanCount U Q.count)))
  refine ⟨(congrArg Sigma.fst e).trans e₁, (congrArg (fun k => k + 1 + y.2.1)
    ((congrArg (fun q : Point (fanCount U Q.count) => q.2.1) e).trans e₂)).trans ?_, by omega⟩
  dsimp only
  omega

/-- Nested gaps make faces by themselves. -/
theorem isNestedGap_nextGap {y : Place (h.fan Q).count} (hy : h.IsNestedGap Q y) :
    h.IsNestedGap Q ((h.fan Q).nextGap y) := by
  rcases hy with ⟨hj, hU, hp⟩ | ⟨hlt, hn⟩
  · obtain ⟨e₁, e₂, e₃⟩ := h.nextGap_nested_tail Q hj hU hp
    have := congrArg (fanLevel U Q.count) e₁
    have := congrArg Q.count e₁
    exact Or.inr ⟨by omega, by rwa [e₁, next_flip_prev]⟩
  · have hfree := h.free_of_head Q (not_le.2 hlt)
    have := fanCount_of_free Q hfree
    have := h.fanLevel_next Q y.1
    have := y.2.2
    change _ < fanCount U Q.count y.1 + 1 at this
    have hz : fanCount U Q.count y.1 - y.2.1 < fanCount U Q.count (C.next y.1) + 1 := by
      have := fanCount_of_free Q (h.next_free_of_level Q (by omega) hn)
      omega
    rw [h.nextGap_fan_corner Q (z := ⟨C.next y.1, ⟨_, hz⟩⟩) hn (by omega) rfl
      (by dsimp only; omega)]
    exact Or.inl ⟨by dsimp only; omega, hn,
      by rw [Perm.inv_def, Equiv.symm_apply_apply]; exact fun hm => hfree (Or.inr hm)⟩

/-- The gaps off nested faces stay off them. -/
theorem isNestedGap_nextGap_iff (y : Place (h.fan Q).count) :
    h.IsNestedGap Q ((h.fan Q).nextGap y) ↔ h.IsNestedGap Q y := by
  refine ⟨fun hy => ?_, h.isNestedGap_nextGap Q⟩
  have hback : (h.fan Q).nextPerm.SameCycle ((h.fan Q).nextGap y) y :=
    Perm.SameCycle.symm ⟨1, by simp⟩
  obtain ⟨n, hn⟩ := hback.exists_nat_pow_eq
  rw [← hn]
  clear hn hback
  induction n with
  | zero => exact hy
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, Pattern.nextPerm_apply]
    exact h.isNestedGap_nextGap Q ih

/-- Back from the new gaps an old one stays on its face. -/
theorem faceSetoid_unfanGap_fanGap {x : Place Q.count} (hk : C.kind x.1 = .lake) :
    Q.faceSetoid (h.unfanGap Q (h.fanGap Q x)) x := by
  have hi := x.2.2
  by_cases h₁ : x.1 ∈ U
  · obtain ⟨e₁, e₂⟩ := h.fanGap_of_mem Q h₁
    have := (h.fanLevel_mem Q h₁).2
    have := fanCount_of_free Q (h.prev_free h₁)
    have := congrArg (fanLevel U Q.count) e₁
    have := congrArg Q.count e₁
    have := congrArg (fanCount U Q.count) e₁
    rcases Nat.eq_zero_or_pos x.2.1 with h0 | h0
    · obtain ⟨f₁, f₂⟩ := h.unfanGap_of_middle Q (y := h.fanGap Q x) (by omega) (by omega)
      refine faceSetoid_last ?_ (by rw [f₁, e₁, next_flip_prev]) h0
      have := congrArg Q.count f₁
      omega
    · obtain ⟨f₁, f₂⟩ := h.unfanGap_of_head Q (y := h.fanGap Q x) (by omega) (by omega)
      have hu : fanLake U (C.next (h.fanGap Q x).1) = x.1 :=
        h.fanLake_eq h₁ hk (by rw [e₁, next_flip_prev])
      have := congrArg Q.count hu
      rw [show h.unfanGap Q (h.fanGap Q x) = x from
        Place.ext_val (f₁.trans hu) (by omega)]
  by_cases h₂ : C.flip x.1 ∈ U
  · obtain ⟨e₁, e₂⟩ := h.fanGap_of_flip_mem Q h₂
    have := h.fanLevel_next_of_mem Q h₂
    have := congrArg (fanLevel U Q.count) e₁
    have hp : C.next⁻¹ (h.fanGap Q x).1 = x.1 := by
      rw [e₁, Perm.inv_def, Equiv.symm_apply_apply]
    rcases lt_or_ge x.2.1 (Q.count x.1) with hlt | hlt
    · obtain ⟨f₁, f₂⟩ := h.unfanGap_of_tail_mem Q (y := h.fanGap Q x)
        (by omega) (by rwa [hp])
      rw [show h.unfanGap Q (h.fanGap Q x) = x from
        Place.ext_val (f₁.trans hp) (by omega)]
    · obtain ⟨f₁, f₂⟩ := h.unfanGap_of_middle Q (y := h.fanGap Q x) (by omega) (by omega)
      exact Setoid.symm' _ (faceSetoid_last (by omega) (f₁.trans e₁) (by omega))
  · obtain ⟨e₁, e₂⟩ := h.fanGap_of_free Q (not_or.2 ⟨h₁, h₂⟩)
    have := congrArg (fanLevel U Q.count) e₁
    have := congrArg Q.count e₁
    obtain ⟨f₁, f₂⟩ := h.unfanGap_of_middle Q (y := h.fanGap Q x) (by omega) (by omega)
    rw [show h.unfanGap Q (h.fanGap Q x) = x from Place.ext_val (f₁.trans e₁) (by omega)]

/-- Among the old ones and back a new gap off nested faces stays on its face. -/
theorem faceSetoid_fanGap_unfanGap {y : Place (h.fan Q).count} (hk : C.kind y.1 = .lake)
    (hy : ¬ h.IsNestedGap Q y) : (h.fan Q).faceSetoid (h.fanGap Q (h.unfanGap Q y)) y := by
  have hi := y.2.2
  change _ < fanCount U Q.count y.1 + 1 at hi
  by_cases hj : y.2.1 < fanLevel U Q.count y.1
  · by_cases hp : C.flip (C.next⁻¹ y.1) ∈ U
    · obtain ⟨f₁, f₂⟩ := h.unfanGap_of_tail_mem Q hj hp
      obtain ⟨e₁, e₂⟩ := h.fanGap_of_flip_mem Q (x := h.unfanGap Q y) (by rwa [f₁])
      rw [show h.fanGap Q (h.unfanGap Q y) = y from
        Place.ext_val (e₁.trans (by rw [f₁, next_flip_prev])) (e₂.trans f₂)]
    · have hU : y.1 ∈ U := by_contra fun hm => hy (Or.inl ⟨hj, hm, hp⟩)
      obtain ⟨f₁, f₂⟩ := h.unfanGap_of_tail Q hj hp
      have hu : fanLake U y.1 = y.1 := h.fanLake_eq hU hk (Setoid.refl' _ _)
      obtain ⟨e₁, e₂⟩ := h.fanGap_of_mem Q (x := h.unfanGap Q y) (by rwa [f₁, hu])
      have h0 : fanCount U Q.count y.1 = 0 := if_pos (Or.inl hU)
      have := (h.fanLevel_mem Q hU).2
      have := fanCount_of_free Q (h.prev_free hU)
      have := congrArg (fun d => fanCount U Q.count (C.next⁻¹ d)) (f₁.trans hu)
      have := congrArg Q.count (f₁.trans hu)
      have := congrArg Q.count hu
      have := congrArg (fanCount U Q.count) e₁
      refine faceSetoid_last (P := h.fan Q) (x := h.fanGap Q (h.unfanGap Q y)) ?_ ?_ (by omega)
      · change _ = fanCount U Q.count _
        omega
      · rw [e₁, f₁, hu, next_flip_prev]
  by_cases hm : y.2.1 ≤ fanLevel U Q.count y.1 + Q.count y.1
  · obtain ⟨f₁, f₂⟩ := h.unfanGap_of_middle Q hj hm
    by_cases h₁ : y.1 ∈ U
    · obtain ⟨e₁, e₂⟩ := h.fanGap_of_mem Q (x := h.unfanGap Q y) (by rwa [f₁])
      have h0 : fanCount U Q.count y.1 = 0 := if_pos (Or.inl h₁)
      have := (h.fanLevel_mem Q h₁).1
      have := (h.fanLevel_mem Q h₁).2
      have := fanCount_of_free Q (h.prev_free h₁)
      have := congrArg (fun d => fanCount U Q.count (C.next⁻¹ d)) f₁
      have := congrArg Q.count f₁
      have := congrArg (fanCount U Q.count) e₁
      refine faceSetoid_last (P := h.fan Q) (x := h.fanGap Q (h.unfanGap Q y)) ?_ ?_ (by omega)
      · change _ = fanCount U Q.count _
        omega
      · rw [e₁, f₁, next_flip_prev]
    by_cases h₂ : C.flip y.1 ∈ U
    · obtain ⟨e₁, e₂⟩ := h.fanGap_of_flip_mem Q (x := h.unfanGap Q y) (by rwa [f₁])
      have h0 : fanCount U Q.count y.1 = 0 := if_pos (Or.inr h₂)
      refine Setoid.symm' _ (faceSetoid_last (P := h.fan Q) (x := y) ?_ (by rw [e₁, f₁]) ?_)
      · change _ = fanCount U Q.count y.1
        omega
      · omega
    · obtain ⟨e₁, e₂⟩ := h.fanGap_of_free Q (x := h.unfanGap Q y)
        (by rw [f₁]; exact not_or.2 ⟨h₁, h₂⟩)
      have := congrArg (fanLevel U Q.count) f₁
      rw [show h.fanGap Q (h.unfanGap Q y) = y from
        Place.ext_val (e₁.trans f₁) (by omega)]
  · have hU : C.next y.1 ∈ U := by_contra fun hn => hy (Or.inr ⟨not_le.1 hm, hn⟩)
    obtain ⟨f₁, f₂⟩ := h.unfanGap_of_head Q hj hm
    have hu : fanLake U (C.next y.1) = C.next y.1 :=
      h.fanLake_eq hU ((C.kind_next y.1).trans hk) (Setoid.refl' _ _)
    obtain ⟨e₁, e₂⟩ := h.fanGap_of_mem Q (x := h.unfanGap Q y) (by rwa [f₁, hu])
    have hp : C.next⁻¹ (h.unfanGap Q y).1 = y.1 := by
      rw [f₁, hu, Perm.inv_def, Equiv.symm_apply_apply]
    have := fanCount_of_free Q (h.free_of_head Q hm)
    have := (h.fanLevel_mem Q hU).1
    have := h.fanLevel_next Q y.1
    have := congrArg (fanCount U Q.count) hp
    have := congrArg Q.count (f₁.trans hu)
    have := congrArg Q.count hu
    rw [show h.fanGap Q (h.unfanGap Q y) = y from
      Place.ext_val (e₁.trans hp) (by omega)]

end IsFanEnds

end NormalSurfaces.Knottedness.PatternedComplex
