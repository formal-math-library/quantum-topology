/-
The gaps and faces of a side of a fan.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.FanGaps
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Moves.SideTools
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.CellSurface
import Canon.Lemmas.NormalSurfaces.Knottedness.OneCrossing

/-!
# Gaps and faces of a side of a fan

A colour of a fan carried back to the surface has the pieces of the fan but for the nested faces,
two gaps each, and its gaps differ by these and by those at the corners of the chosen ends.

## Main results

* `PatternedComplex.IsFanEnds.card_faces_fan`, `card_sideGaps_fan`: the faces and gaps of a side.
-/

namespace NormalSurfaces.Knottedness

open Equiv Function

namespace PatternedComplex

variable {C : PatternedComplex} {U : Finset (Fin C.size)}

/-- A gap at the corner of a chosen end, seen from either side of its edge. -/
def IsChosenCorner (U : Finset (Fin C.size)) (P : C.Pattern) (x : Place P.count) : Prop :=
  x.1 ∈ U ∧ x.2.1 = 0 ∨ C.flip x.1 ∈ U ∧ x.2.1 = P.count x.1

namespace IsFanEnds

variable (h : IsFanEnds U) (Q : C.Pattern)
include h

/-- A nested gap near the tail. -/
def IsNestedTail (y : Place (h.fan Q).count) : Prop :=
  y.2.1 < fanLevel U Q.count y.1 ∧ y.1 ∉ U ∧ C.flip (C.next⁻¹ y.1) ∉ U

variable {colT : Place (h.fan Q).count → Bool}

/-- Gaps keep their regions. -/
theorem kind_fanGap (x : Place Q.count) : C.kind (h.fanGap Q x).1 = C.kind x.1 := by
  by_cases h₁ : x.1 ∈ U
  · rw [(h.fanGap_of_mem Q h₁).1, ← C.kind_next (C.next⁻¹ x.1), ← C.next_apply, next_flip_prev]
  by_cases h₂ : C.flip x.1 ∈ U
  · rw [(h.fanGap_of_flip_mem Q h₂).1]
    exact C.kind_next _
  · rw [(h.fanGap_of_free Q (not_or.2 ⟨h₁, h₂⟩)).1]

/-- The colour carried back is that of the gap among the new ones. -/
theorem apply_fanGap (hc : (h.fan Q).IsColouring colT) {x : Place Q.count}
    (hx : C.kind x.1 = .lake) : colT (h.fanGap Q x) = h.fanColour Q colT x := by
  refine eq_of_toNat_mod_two
    ((hc.toNat_apply_mod_two ((h.kind_fanGap Q x).trans hx) (h.fanGap Q x).2).trans ?_)
  rw [show h.fanColour Q colT x = h.fanColour Q colT ⟨x.1, x.2⟩ from rfl,
    h.toNat_fanColour_mod_two Q hc hx x.2]
  by_cases h₁ : x.1 ∈ U
  · obtain ⟨e₁, e₂⟩ := h.fanGap_of_mem Q h₁
    have hk : C.kind (C.next⁻¹ x.1) = .lake := by rw [← e₁, h.kind_fanGap Q x, hx]
    have hlast := hc.toNat_apply_mod_two hk (Fin.last _)
    rw [← hc.corner _ hk, congrArg (fun d => colT ⟨d, 0⟩) (next_flip_prev x.1)] at hlast
    simp only [Fin.val_last] at hlast
    change _ = (_ + fanCount U Q.count (C.next⁻¹ x.1)) % 2 at hlast
    have := (h.fanLevel_mem Q h₁).1
    have := (h.fanLevel_mem Q h₁).2
    have := fanCount_of_free Q (h.prev_free h₁)
    have : (colT ⟨(h.fanGap Q x).1, 0⟩).toNat = (colT ⟨C.next⁻¹ x.1, 0⟩).toNat :=
      congrArg (fun d => (colT ⟨d, 0⟩).toNat) e₁
    omega
  by_cases h₂ : C.flip x.1 ∈ U
  · obtain ⟨e₁, e₂⟩ := h.fanGap_of_flip_mem Q h₂
    have hlast := hc.toNat_apply_mod_two hx (Fin.last _)
    rw [← hc.corner _ hx] at hlast
    simp only [Fin.val_last] at hlast
    change _ = (_ + fanCount U Q.count x.1) % 2 at hlast
    rw [show fanCount U Q.count x.1 = 0 from if_pos (Or.inr h₂)] at hlast
    have := h.fanLevel_eq_zero_of_flip_mem Q h₂
    have : (colT ⟨(h.fanGap Q x).1, 0⟩).toNat = (colT ⟨C.next x.1, 0⟩).toNat :=
      congrArg (fun d => (colT ⟨d, 0⟩).toNat) e₁
    omega
  · obtain ⟨e₁, e₂⟩ := h.fanGap_of_free Q (not_or.2 ⟨h₁, h₂⟩)
    have : (colT ⟨(h.fanGap Q x).1, 0⟩).toNat = (colT ⟨x.1, 0⟩).toNat :=
      congrArg (fun d => (colT ⟨d, 0⟩).toNat) e₁
    omega

omit h in
/-- One vertex has one colour in the lakes. -/
theorem apply_zero_congr {P : C.Pattern} {col : Place P.count → Bool} (hcol : P.IsColouring col)
    (hsep : C.HasSeparateCaps) (hreg : C.HasRegularVertices) {d e : Fin C.size}
    (hd : C.kind d = .lake) (he : C.kind e = .lake) (hv : C.vertexSetoid d e) :
    col ⟨e, 0⟩ = col ⟨d, 0⟩ :=
  (hcol.colour_eq_of_sameCycle hsep hd
    ((vertexSetoid_iff_sameCycle hreg (by rw [hd]; decide) (by rw [he]; decide)).1 hv :)).2.1

/-- A new gap in a lake has its region and colour among the old ones. -/
theorem fanColour_unfanGap (hc : (h.fan Q).IsColouring colT) (hsep : C.HasSeparateCaps)
    (hreg : C.HasRegularVertices) (hlake : ∀ d ∈ U, ∃ u ∈ U, C.endSetoid d u ∧ C.kind u = .lake)
    {y : Place (h.fan Q).count} (hy : C.kind y.1 = .lake) :
    C.kind (h.unfanGap Q y).1 = .lake ∧ h.fanColour Q colT (h.unfanGap Q y) = colT y := by
  obtain ⟨⟨a, i⟩, hx⟩ : ∃ x, x = h.unfanGap Q y := ⟨_, rfl⟩
  rw [← hx]
  have ha : a = (h.unfanGap Q y).1 := congrArg Sigma.fst hx
  have hi : i.1 = (h.unfanGap Q y).2.1 := congrArg (fun w : Place Q.count => w.2.1) hx
  have hY := hc.toNat_apply_mod_two hy y.2
  suffices hs : C.kind a = .lake ∧ ((colT ⟨a, 0⟩).toNat + fanLevel U Q.count a + i.1) % 2 =
      ((colT ⟨y.1, 0⟩).toNat + y.2.1) % 2 from
    ⟨hs.1, eq_of_toNat_mod_two
      ((h.toNat_fanColour_mod_two Q hc hs.1 i).trans (hs.2.trans hY.symm))⟩
  by_cases hj : y.2.1 < fanLevel U Q.count y.1
  · by_cases hp : C.flip (C.next⁻¹ y.1) ∈ U
    · obtain ⟨f₁, f₂⟩ := h.unfanGap_of_tail_mem Q hj hp
      have ha' : a = C.next⁻¹ y.1 := ha.trans f₁
      have hk : C.kind a = .lake := by
        rw [ha', ← C.kind_next (C.next⁻¹ y.1), ← C.next_apply, next_flip_prev, hy]
      have hlast := hc.toNat_apply_mod_two hk (Fin.last _)
      rw [← hc.corner _ hk] at hlast
      simp only [Fin.val_last] at hlast
      change _ = (_ + fanCount U Q.count a) % 2 at hlast
      have : fanCount U Q.count a = 0 := if_pos (Or.inr (by rwa [ha']))
      have := h.fanLevel_eq_zero_of_flip_mem Q (show C.flip a ∈ U by rwa [ha'])
      have : (colT ⟨C.next a, 0⟩).toNat = (colT ⟨y.1, 0⟩).toNat :=
        congrArg (fun d => (colT ⟨d, 0⟩).toNat) (by rw [ha', next_flip_prev])
      exact ⟨hk, by omega⟩
    · obtain ⟨f₁, f₂⟩ := h.unfanGap_of_tail Q hj hp
      obtain ⟨hu, huk, huv, hun⟩ := h.fanLake_spec Q hlake (d := y.1) (by omega)
      have ha' : a = fanLake U y.1 := ha.trans f₁
      have := congrArg Q.count ha'
      have := (h.fanLevel_mem Q hu).1
      have := congrArg (fanLevel U Q.count) ha'
      have := congrArg Bool.toNat (apply_zero_congr hc hsep hreg hy (e := a) (by rwa [ha'])
        (by rwa [ha']))
      exact ⟨by rwa [ha'], by omega⟩
  by_cases hm : y.2.1 ≤ fanLevel U Q.count y.1 + Q.count y.1
  · obtain ⟨f₁, f₂⟩ := h.unfanGap_of_middle Q hj hm
    have ha' : a = y.1 := ha.trans f₁
    subst ha'
    exact ⟨hy, by omega⟩
  · obtain ⟨f₁, f₂⟩ := h.unfanGap_of_head Q hj hm
    have := fanCount_of_free Q (h.free_of_head Q hm)
    have := h.fanLevel_next Q y.1
    have := y.2.2
    change _ < fanCount U Q.count y.1 + 1 at this
    obtain ⟨hu, huk, huv, hun⟩ := h.fanLake_spec Q hlake (d := C.next y.1) (by omega)
    have ha' : a = fanLake U (C.next y.1) := ha.trans f₁
    have := congrArg Q.count ha'
    have := (h.fanLevel_mem Q hu).1
    have := congrArg (fanLevel U Q.count) ha'
    have := congrArg Bool.toNat (apply_zero_congr hc hsep hreg (d := C.next y.1) (e := a)
      ((C.kind_next y.1).trans hy) (by rwa [ha']) (by rwa [ha']))
    have hlast := hc.toNat_apply_mod_two hy (Fin.last _)
    rw [← hc.corner _ hy] at hlast
    simp only [Fin.val_last] at hlast
    change _ = (_ + fanCount U Q.count y.1) % 2 at hlast
    exact ⟨by rwa [ha'], by omega⟩

/-- The gap among the old ones of a gap in a side. -/
theorem mem_side_unfanGap (hc : (h.fan Q).IsColouring colT) (hsep : C.HasSeparateCaps)
    (hreg : C.HasRegularVertices) (hlake : ∀ d ∈ U, ∃ u ∈ U, C.endSetoid d u ∧ C.kind u = .lake)
    {y : Place (h.fan Q).count} (hy : C.kind y.1 = .lake ∧ colT y = true) :
    C.kind (h.unfanGap Q y).1 = .lake ∧ h.fanColour Q colT (h.unfanGap Q y) = true :=
  ⟨(h.fanColour_unfanGap Q hc hsep hreg hlake hy.1).1,
    (h.fanColour_unfanGap Q hc hsep hreg hlake hy.1).2.trans hy.2⟩

/-- The gap among the new ones of a gap in a side. -/
theorem mem_side_fanGap (hc : (h.fan Q).IsColouring colT) {x : Place Q.count}
    (hx : C.kind x.1 = .lake ∧ h.fanColour Q colT x = true) :
    C.kind (h.fanGap Q x).1 = .lake ∧ colT (h.fanGap Q x) = true :=
  ⟨(h.kind_fanGap Q x).trans hx.1, (h.apply_fanGap Q hc hx.1).trans hx.2⟩

/-- One face of the fan gives one of the surface. -/
theorem faceSetoid_unfanGap_congr {y z : Place (h.fan Q).count} (hy : C.kind y.1 = .lake)
    (hyz : (h.fan Q).faceSetoid y z) : Q.faceSetoid (h.unfanGap Q y) (h.unfanGap Q z) := by
  rw [(h.fan Q).faceSetoid_eq] at hyz
  obtain ⟨n, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq hyz
  clear hyz
  suffices C.kind (((h.fan Q).nextPerm ^ n) y).1 = .lake ∧
      Q.faceSetoid (h.unfanGap Q y) (h.unfanGap Q (((h.fan Q).nextPerm ^ n) y)) from this.2
  induction n with
  | zero => exact ⟨hy, Setoid.refl' _ _⟩
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply, Pattern.nextPerm_apply, Pattern.kind_nextGap]
    refine ⟨ih.1, Setoid.trans' _ ih.2 ?_⟩
    by_cases hn : h.IsNestedGap Q (((h.fan Q).nextPerm ^ n) y)
    · rw [h.unfanGap_nextGap_of_isNestedGap Q hn]
    · exact h.faceSetoid_unfanGap Q ih.1 hn

/-- One face of the surface gives one of the fan. -/
theorem faceSetoid_fanGap_congr {x x' : Place Q.count} (hx : Q.faceSetoid x x') :
    (h.fan Q).faceSetoid (h.fanGap Q x) (h.fanGap Q x') := by
  refine Setoid.eqvGen_le (s := (h.fan Q).faceSetoid.comap (h.fanGap Q)) ?_ hx
  rintro x _ rfl
  exact h.faceSetoid_fanGap Q x

/-- A face is nested throughout or nowhere. -/
theorem isNestedGap_congr {y z : Place (h.fan Q).count} (hyz : (h.fan Q).faceSetoid y z) :
    h.IsNestedGap Q y ↔ h.IsNestedGap Q z := by
  refine Iff.of_eq (Setoid.eqvGen_le (s := Setoid.ker (h.IsNestedGap Q)) ?_ hyz)
  rintro y _ rfl
  exact propext (h.isNestedGap_nextGap_iff Q y).symm

/-- The gap after a nested one near a tail is nested near a head and leads back. -/
theorem nextGap_nextGap_nested_tail {y : Place (h.fan Q).count} (hy : h.IsNestedTail Q y) :
    (h.fan Q).nextGap ((h.fan Q).nextGap y) = y ∧ ¬ h.IsNestedTail Q ((h.fan Q).nextGap y) := by
  obtain ⟨hj, hU, hp⟩ := hy
  obtain ⟨e₁, e₂, e₃⟩ := h.nextGap_nested_tail Q hj hU hp
  have := congrArg (fanCount U Q.count) e₁
  have := congrArg (fun d => fanLevel U Q.count (C.flip d)) e₁
  have := congrArg (fanLevel U Q.count) e₁
  have := congrArg Q.count e₁
  have := h.fanLevel_prev Q y.1
  have := fanCount_of_free Q (h.prev_free_of_level Q (by omega) hp)
  refine ⟨h.nextGap_fan_corner Q (by rwa [e₁, next_flip_prev]) (by omega)
    (by rw [e₁, next_flip_prev]) (by omega), fun ht => ?_⟩
  have := ht.1
  omega

/-- The gap after a nested one near a head is nested near a tail. -/
theorem isNestedTail_nextGap {y : Place (h.fan Q).count}
    (hy : fanLevel U Q.count y.1 + Q.count y.1 < y.2.1 ∧ C.next y.1 ∉ U) :
    h.IsNestedTail Q ((h.fan Q).nextGap y) := by
  have hnested : h.IsNestedGap Q ((h.fan Q).nextGap y) :=
    h.isNestedGap_nextGap Q (Or.inr hy)
  refine hnested.resolve_right fun hh => ?_
  have hfree := h.free_of_head Q (not_le.2 hy.1)
  have := fanCount_of_free Q hfree
  have := h.fanLevel_next Q y.1
  have hb := y.2.2
  change _ < fanCount U Q.count y.1 + 1 at hb
  have hz : fanCount U Q.count y.1 - y.2.1 < fanCount U Q.count (C.next y.1) + 1 := by
    have := fanCount_of_free Q (h.next_free_of_level Q (d := y.1) (by omega) hy.2)
    omega
  rw [h.nextGap_fan_corner Q (z := ⟨C.next y.1, ⟨_, hz⟩⟩) hy.2 (by omega) rfl
    (by dsimp only; omega)] at hh
  dsimp only at hh
  omega

/-- **The pieces of a side**: those of the surface and the nested ones. -/
theorem card_faces_fan (hc : (h.fan Q).IsColouring colT) (hsep : C.HasSeparateCaps)
    (hreg : C.HasRegularVertices)
    (hlake : ∀ d ∈ U, ∃ u ∈ U, C.endSetoid d u ∧ C.kind u = .lake) :
    Nat.card (Quotient ((h.fan Q).faceSetoid.comap
        (Subtype.val : (h.fan Q).sideGaps colT → _))) =
      Nat.card (Quotient (Q.faceSetoid.comap
          (Subtype.val : Q.sideGaps (h.fanColour Q colT) → _))) +
        Nat.card {y // (C.kind y.1 = .lake ∧ colT y = true) ∧ h.IsNestedTail Q y} := by
  refine (card_quotient_comap_split (h.fan Q).faceSetoid
    (fun y => C.kind y.1 = .lake ∧ colT y = true) (fun y => ¬ h.IsNestedGap Q y)
    (h.IsNestedGap Q) (fun y _ => not_not.symm)
    fun y z _ _ hyz hy => fun hz => hy ((h.isNestedGap_congr Q hyz).2 hz)).trans
    (congrArg₂ (· + ·) ?_ ?_)
  · exact card_quotient_eq_of_maps
      (fun y => ⟨h.unfanGap Q y.1, h.mem_side_unfanGap Q hc hsep hreg hlake y.2.1⟩)
      (fun x => ⟨h.fanGap Q x.1, h.mem_side_fanGap Q hc x.2, h.not_isNestedGap_fanGap Q x.1⟩)
      (fun y _ e => h.faceSetoid_unfanGap_congr Q y.2.1.1 e)
      (fun _ _ e => h.faceSetoid_fanGap_congr Q e)
      (fun x => h.faceSetoid_unfanGap_fanGap Q x.2.1)
      fun y => h.faceSetoid_fanGap_unfanGap Q y.2.1.1 y.2.2
  refine (Nat.card_eq_of_bijective (fun y => Quotient.mk _ ⟨y.1, y.2.1, Or.inl y.2.2⟩)
    ⟨?_, ?_⟩).symm
  · intro y z e
    have e' : (h.fan Q).faceSetoid y.1 z.1 := (Quotient.exact e :)
    rw [(h.fan Q).faceSetoid_eq] at e'
    obtain ⟨n, hn⟩ := Perm.SameCycle.exists_nat_pow_eq e'
    obtain ⟨hback, hnot⟩ := h.nextGap_nextGap_nested_tail Q y.2.2
    have hor : ∀ n : ℕ, ((h.fan Q).nextPerm ^ n) y.1 = y.1 ∨
        ((h.fan Q).nextPerm ^ n) y.1 = (h.fan Q).nextGap y.1 := by
      intro n
      induction n with
      | zero => exact Or.inl rfl
      | succ n ih =>
        rw [pow_succ', Perm.mul_apply, Pattern.nextPerm_apply]
        exact ih.elim (fun e => Or.inr (by rw [e])) fun e => Or.inl (by rw [e, hback])
    rcases hor n with e₁ | e₁
    · exact Subtype.ext (e₁.symm.trans hn)
    · exact absurd z.2.2 (by rwa [← hn, e₁])
  · intro q
    induction q using Quotient.inductionOn with
    | _ y =>
      obtain ⟨y, hy, hn⟩ := y
      rcases hn with hn | hn
      · exact ⟨⟨y, hy, hn⟩, rfl⟩
      · refine ⟨⟨(h.fan Q).nextGap y, (hc.mem_side_nextGap_iff y).2 hy, ?_⟩,
          Quotient.sound (Setoid.symm' (h.fan Q).faceSetoid (Relation.EqvGen.rel _ _ rfl))⟩
        exact h.isNestedTail_nextGap Q hn

omit h in
/-- The gaps at the corners of chosen ends are twice the chosen ends in the lakes. -/
theorem card_chosenCorners (h : IsFanEnds U) {P : C.Pattern} {col : Place P.count → Bool}
    (hcol : P.IsColouring col) (hsep : C.HasSeparateCaps) :
    Nat.card {x // (C.kind x.1 = .lake ∧ col x = true) ∧ IsChosenCorner U P x} =
      2 * Nat.card {d // (C.kind d = .lake ∧ d ∈ U) ∧ col ⟨d, 0⟩ = true} := by
  have hhalf : ∀ x : Place P.count, C.kind x.1 = .lake →
      (P.mateGap x).1 = C.boundaryMate x.1 ∧ (C.flip x.1 ∈ U ∧ x.2.1 = P.count x.1 ↔
        (P.mateGap x).1 ∈ U ∧ (P.mateGap x).2.1 = 0) := fun x hx => by
    have hk : C.kind x.1 ≠ .glued := by rw [hx]; decide
    have := x.2.2
    refine ⟨rfl, ⟨fun e => ⟨h.boundaryMate_mem hk e.1, ?_⟩, fun e => ⟨?_, ?_⟩⟩⟩
    · rw [Pattern.val_mateGap]
      omega
    · have := h.flip_boundaryMate_mem (kind_boundaryMate_ne hk) e.1
      rwa [boundaryMate_boundaryMate] at this
    · have := e.2
      rw [Pattern.val_mateGap] at this
      omega
  have hzero : ∀ x : {x : Place P.count // (C.kind x.1 = .lake ∧ col x = true) ∧
      x.1 ∈ U ∧ x.2.1 = 0}, col ⟨x.1.1, 0⟩ = true := fun x =>
    (congrArg col (Place.ext_val rfl x.2.2.2.symm : (⟨x.1.1, 0⟩ : Place P.count) = x.1)).trans
      x.2.1.2
  have e₁ : Nat.card {x : Place P.count // (C.kind x.1 = .lake ∧ col x = true) ∧
      x.1 ∈ U ∧ x.2.1 = 0} = Nat.card {d // (C.kind d = .lake ∧ d ∈ U) ∧ col ⟨d, 0⟩ = true} :=
    Nat.card_eq_of_bijective (fun x => ⟨x.1.1, ⟨x.2.1.1, x.2.2.1⟩, hzero x⟩)
      ⟨fun x y e => Subtype.ext (Place.ext_val (congrArg Subtype.val e)
        (x.2.2.2.trans y.2.2.2.symm)),
      fun d => ⟨⟨⟨d.1, 0⟩, ⟨d.2.1.1, d.2.2⟩, d.2.1.2, rfl⟩, rfl⟩⟩
  have e₂ : Nat.card {x : Place P.count // (C.kind x.1 = .lake ∧ col x = true) ∧
      C.flip x.1 ∈ U ∧ x.2.1 = P.count x.1} = Nat.card {x : Place P.count //
        (C.kind x.1 = .lake ∧ col x = true) ∧ x.1 ∈ U ∧ x.2.1 = 0} := by
    refine Nat.card_eq_of_bijective (fun x => ⟨P.mateGap x.1,
      hcol.mem_side_mateGap hsep ⟨x.1, x.2.1⟩, (hhalf x.1 x.2.1.1).2.1 x.2.2⟩)
      ⟨fun x y e => Subtype.ext (P.mateGap.injective (congrArg Subtype.val e)), fun y => ?_⟩
    have hm := hcol.mem_side_mateGap hsep ⟨y.1, y.2.1⟩
    refine ⟨⟨P.mateGap y.1, hm, (hhalf _ hm.1).2.2 ?_⟩, Subtype.ext (P.mateGap_mateGap y.1)⟩
    rw [P.mateGap_mateGap]
    exact y.2.2
  rw [card_subtype_split _ fun x => x.1 ∈ U ∧ x.2.1 = 0, two_mul]
  refine congrArg₂ (· + ·) (Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)) e₁)
    (Eq.trans (Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)) (e₂.trans e₁))
  · exact ⟨fun e => ⟨e.1.1, e.2⟩, fun e => ⟨⟨e.1, Or.inl e.2⟩, e.2⟩⟩
  · exact ⟨fun e => ⟨e.1.1, e.1.2.resolve_left e.2⟩,
      fun e => ⟨⟨e.1, Or.inr e.2⟩, fun e' => h.flip_notMem e'.1 e.2.1⟩⟩

/-- Off the corners of chosen ends a gap of the fan is at a free dart. -/
private theorem not_isFanLost_of_not_chosen {y : Place (h.fan Q).count}
    (hy : ¬ IsChosenCorner U (h.fan Q) y) : ¬ IsFanLost U y.1 := by
  have hb := y.2.2
  change _ < fanCount U Q.count y.1 + 1 at hb
  exact fun e => hy <| e.imp
    (fun e => ⟨e, by rw [show fanCount U Q.count y.1 = 0 from if_pos (Or.inl e)] at hb; omega⟩)
    fun e => ⟨e, by
      change _ = fanCount U Q.count y.1
      rw [show fanCount U Q.count y.1 = 0 from if_pos (Or.inr e)] at hb ⊢
      omega⟩

/-- Off the corners and nested faces a gap of the fan is carried back and forth to itself. -/
private theorem fanGap_unfanGap_of_rest {y : Place (h.fan Q).count} (hk : C.kind y.1 = .lake)
    (hy : ¬ IsChosenCorner U (h.fan Q) y) (hn : ¬ h.IsNestedGap Q y) :
    h.fanGap Q (h.unfanGap Q y) = y := by
  have hb := y.2.2
  change _ < fanCount U Q.count y.1 + 1 at hb
  have hfree := h.not_isFanLost_of_not_chosen Q hy
  by_cases hj : y.2.1 < fanLevel U Q.count y.1
  · have hp : C.flip (C.next⁻¹ y.1) ∈ U := by_contra fun hp =>
      hn (Or.inl ⟨hj, fun e => hfree (Or.inl e), hp⟩)
    obtain ⟨f₁, f₂⟩ := h.unfanGap_of_tail_mem Q hj hp
    obtain ⟨e₁, e₂⟩ := h.fanGap_of_flip_mem Q (x := h.unfanGap Q y) (by rwa [f₁])
    exact Place.ext_val (e₁.trans (by rw [f₁, next_flip_prev])) (e₂.trans f₂)
  by_cases hm : y.2.1 ≤ fanLevel U Q.count y.1 + Q.count y.1
  · obtain ⟨f₁, f₂⟩ := h.unfanGap_of_middle Q hj hm
    obtain ⟨e₁, e₂⟩ := h.fanGap_of_free Q (x := h.unfanGap Q y) (by rwa [f₁])
    have := congrArg (fanLevel U Q.count) f₁
    exact Place.ext_val (e₁.trans f₁) (by omega)
  · have hU : C.next y.1 ∈ U := by_contra fun e => hn (Or.inr ⟨not_le.1 hm, e⟩)
    obtain ⟨f₁, f₂⟩ := h.unfanGap_of_head Q hj hm
    have hu : fanLake U (C.next y.1) = C.next y.1 :=
      h.fanLake_eq hU ((C.kind_next y.1).trans hk) (Setoid.refl' _ _)
    obtain ⟨e₁, e₂⟩ := h.fanGap_of_mem Q (x := h.unfanGap Q y) (by rwa [f₁, hu])
    have hp : C.next⁻¹ (h.unfanGap Q y).1 = y.1 := by
      rw [f₁, hu, Perm.inv_def, Equiv.symm_apply_apply]
    have := fanCount_of_free Q hfree
    have := (h.fanLevel_mem Q hU).1
    have := h.fanLevel_next Q y.1
    have := congrArg (fanCount U Q.count) hp
    have := congrArg Q.count (f₁.trans hu)
    have := congrArg Q.count hu
    exact Place.ext_val (e₁.trans hp) (by omega)

/-- Off the corners of chosen ends the gaps off nested faces correspond. -/
theorem card_gaps_fan_rest (hc : (h.fan Q).IsColouring colT) (hsep : C.HasSeparateCaps)
    (hreg : C.HasRegularVertices)
    (hlake : ∀ d ∈ U, ∃ u ∈ U, C.endSetoid d u ∧ C.kind u = .lake) :
    Nat.card {x // (C.kind x.1 = .lake ∧ h.fanColour Q colT x = true) ∧
        ¬ IsChosenCorner U Q x} =
      Nat.card {y // ((C.kind y.1 = .lake ∧ colT y = true) ∧ ¬ IsChosenCorner U (h.fan Q) y) ∧
        ¬ h.IsNestedGap Q y} := by
  refine Nat.card_congr
    { toFun := fun x => ⟨h.fanGap Q x.1, ⟨h.mem_side_fanGap Q hc x.2.1, ?_⟩,
        h.not_isNestedGap_fanGap Q x.1⟩
      invFun := fun y => ⟨h.unfanGap Q y.1, h.mem_side_unfanGap Q hc hsep hreg hlake y.2.1.1, ?_⟩
      left_inv := fun x => Subtype.ext ?_
      right_inv := fun y => Subtype.ext ?_ }
  · obtain ⟨x, -, hx⟩ := x
    have hfree : ¬ IsFanLost U (h.fanGap Q x).1 := by
      by_cases h₁ : x.1 ∈ U
      · rw [(h.fanGap_of_mem Q h₁).1]
        exact h.prev_free h₁
      by_cases h₂ : C.flip x.1 ∈ U
      · rw [(h.fanGap_of_flip_mem Q h₂).1]
        exact h.next_free h₂
      · rw [(h.fanGap_of_free Q (not_or.2 ⟨h₁, h₂⟩)).1]
        exact not_or.2 ⟨h₁, h₂⟩
    exact fun e => hfree (e.imp And.left And.left)
  · obtain ⟨y, ⟨⟨hk, -⟩, hy⟩, hn⟩ := y
    dsimp only
    have hb := y.2.2
    change _ < fanCount U Q.count y.1 + 1 at hb
    have hfree := h.not_isFanLost_of_not_chosen Q hy
    by_cases hj : y.2.1 < fanLevel U Q.count y.1
    · have hp : C.flip (C.next⁻¹ y.1) ∈ U := by_contra fun hp =>
        hn (Or.inl ⟨hj, fun e => hfree (Or.inl e), hp⟩)
      obtain ⟨f₁, f₂⟩ := h.unfanGap_of_tail_mem Q hj hp
      have := h.fanLevel_next_of_mem Q hp
      have := congrArg Q.count f₁
      have := congrArg (fanLevel U Q.count) (next_flip_prev y.1)
      rintro (⟨e, -⟩ | ⟨-, e⟩)
      · exact h.flip_notMem e (by rwa [f₁])
      · omega
    by_cases hm : y.2.1 ≤ fanLevel U Q.count y.1 + Q.count y.1
    · obtain ⟨f₁, f₂⟩ := h.unfanGap_of_middle Q hj hm
      exact fun e => hfree (by rw [← f₁]; exact e.imp And.left And.left)
    · have hU : C.next y.1 ∈ U := by_contra fun e => hn (Or.inr ⟨not_le.1 hm, e⟩)
      obtain ⟨f₁, f₂⟩ := h.unfanGap_of_head Q hj hm
      have hu : fanLake U (C.next y.1) = C.next y.1 :=
        h.fanLake_eq hU ((C.kind_next y.1).trans hk) (Setoid.refl' _ _)
      have := congrArg Q.count hu
      have := fanCount_of_free Q hfree
      have := (h.fanLevel_mem Q hU).1
      have := h.fanLevel_next Q y.1
      rintro (⟨-, e⟩ | ⟨e, -⟩)
      · omega
      · exact h.flip_notMem hU (by rwa [f₁, hu] at e)
  · obtain ⟨x, ⟨hk, -⟩, hx⟩ := x
    dsimp only
    have hi := x.2.2
    by_cases h₁ : x.1 ∈ U
    · obtain ⟨e₁, e₂⟩ := h.fanGap_of_mem Q h₁
      have := (h.fanLevel_mem Q h₁).2
      have := fanCount_of_free Q (h.prev_free h₁)
      have := congrArg (fanLevel U Q.count) e₁
      have := congrArg Q.count e₁
      have := congrArg (fanCount U Q.count) e₁
      have h0 : x.2.1 ≠ 0 := fun e => hx (Or.inl ⟨h₁, e⟩)
      obtain ⟨f₁, f₂⟩ := h.unfanGap_of_head Q (y := h.fanGap Q x) (by omega) (by omega)
      have hu : fanLake U (C.next (h.fanGap Q x).1) = x.1 :=
        h.fanLake_eq h₁ hk (by rw [e₁, next_flip_prev])
      have := congrArg Q.count hu
      exact Place.ext_val (f₁.trans hu) (by omega)
    by_cases h₂ : C.flip x.1 ∈ U
    · obtain ⟨e₁, e₂⟩ := h.fanGap_of_flip_mem Q h₂
      have := h.fanLevel_next_of_mem Q h₂
      have := congrArg (fanLevel U Q.count) e₁
      have hp : C.next⁻¹ (h.fanGap Q x).1 = x.1 := by
        rw [e₁, Perm.inv_def, Equiv.symm_apply_apply]
      have hne : x.2.1 ≠ Q.count x.1 := fun e => hx (Or.inr ⟨h₂, e⟩)
      obtain ⟨f₁, f₂⟩ := h.unfanGap_of_tail_mem Q (y := h.fanGap Q x) (by omega) (by rwa [hp])
      exact Place.ext_val (f₁.trans hp) (by omega)
    · obtain ⟨e₁, e₂⟩ := h.fanGap_of_free Q (not_or.2 ⟨h₁, h₂⟩)
      have := congrArg (fanLevel U Q.count) e₁
      have := congrArg Q.count e₁
      obtain ⟨f₁, f₂⟩ := h.unfanGap_of_middle Q (y := h.fanGap Q x) (by omega) (by omega)
      exact Place.ext_val (f₁.trans e₁) (by omega)
  · obtain ⟨y, ⟨⟨hk, -⟩, hy⟩, hn⟩ := y
    exact h.fanGap_unfanGap_of_rest Q hk hy hn

/-- **The gaps of a side**: the corners of chosen ends change sides and nested gaps come in
pairs. -/
theorem card_sideGaps_fan (hc : (h.fan Q).IsColouring colT) (hsep : C.HasSeparateCaps)
    (hreg : C.HasRegularVertices)
    (hlake : ∀ d ∈ U, ∃ u ∈ U, C.endSetoid d u ∧ C.kind u = .lake) :
    Nat.card ((h.fan Q).sideGaps colT) +
        2 * Nat.card {d // (C.kind d = .lake ∧ d ∈ U) ∧ h.fanColour Q colT ⟨d, 0⟩ = true} =
      Nat.card (Q.sideGaps (h.fanColour Q colT)) +
        2 * Nat.card {y // (C.kind y.1 = .lake ∧ colT y = true) ∧ h.IsNestedTail Q y} +
        2 * Nat.card {d // (C.kind d = .lake ∧ d ∈ U) ∧ colT ⟨d, 0⟩ = true} := by
  have hnested : Nat.card {y // ((C.kind y.1 = .lake ∧ colT y = true) ∧
      ¬ IsChosenCorner U (h.fan Q) y) ∧ h.IsNestedGap Q y} =
      2 * Nat.card {y // (C.kind y.1 = .lake ∧ colT y = true) ∧ h.IsNestedTail Q y} := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight (q := fun y =>
      (C.kind y.1 = .lake ∧ colT y = true) ∧ h.IsNestedGap Q y) fun y => ?_),
      card_subtype_split _ (h.IsNestedTail Q), two_mul]
    · refine congrArg₂ (· + ·) (Nat.card_congr (Equiv.subtypeEquivRight fun y =>
        ⟨fun e => ⟨e.1.1, e.2⟩, fun e => ⟨⟨e.1, Or.inl e.2⟩, e.2⟩⟩)) ?_
      refine Nat.card_congr
        { toFun := fun y => ⟨(h.fan Q).nextGap y.1, (hc.mem_side_nextGap_iff _).2 y.2.1.1,
            h.isNestedTail_nextGap Q (y.2.1.2.resolve_left y.2.2)⟩
          invFun := fun y => ⟨(h.fan Q).nextGap y.1, ⟨(hc.mem_side_nextGap_iff _).2 y.2.1,
            h.isNestedGap_nextGap Q (Or.inl y.2.2)⟩,
            (h.nextGap_nextGap_nested_tail Q y.2.2).2⟩
          left_inv := fun y => ?_
          right_inv := fun y => Subtype.ext (h.nextGap_nextGap_nested_tail Q y.2.2).1 }
      have ht := h.isNestedTail_nextGap Q (y.2.1.2.resolve_left y.2.2)
      refine Subtype.ext ((h.fan Q).nextPerm.injective ?_)
      rw [Pattern.nextPerm_apply, Pattern.nextPerm_apply]
      exact (h.nextGap_nextGap_nested_tail Q ht).1
    · refine ⟨fun e => ⟨e.1.1, e.2⟩, fun e => ⟨⟨e.1, fun hk => ?_⟩, e.2⟩⟩
      rcases e.2 with ⟨hj, hU, -⟩ | ⟨hgt, -⟩
      · rcases hk with hk | hk
        · exact hU hk.1
        · have := h.fanLevel_eq_zero_of_flip_mem Q hk.1
          omega
      · exact h.free_of_head Q (not_le.2 hgt) (hk.imp And.left And.left)
  have eT := card_subtype_split (fun y => C.kind y.1 = .lake ∧ colT y = true)
    (IsChosenCorner U (h.fan Q))
  have eQ := card_subtype_split
    (fun x => C.kind x.1 = .lake ∧ h.fanColour Q colT x = true) (IsChosenCorner U Q)
  have eN := card_subtype_split
    (fun y => (C.kind y.1 = .lake ∧ colT y = true) ∧ ¬ IsChosenCorner U (h.fan Q) y)
    (h.IsNestedGap Q)
  rw [h.card_chosenCorners hc hsep] at eT
  rw [h.card_chosenCorners (h.isColouring_fanColour Q hc) hsep,
    h.card_gaps_fan_rest Q hc hsep hreg hlake] at eQ
  change Nat.card {y : Place (h.fan Q).count // C.kind y.1 = .lake ∧ colT y = true} + _ =
    Nat.card {x : Place Q.count // C.kind x.1 = .lake ∧ h.fanColour Q colT x = true} + _ + _
  omega

end IsFanEnds

end PatternedComplex

end NormalSurfaces.Knottedness
