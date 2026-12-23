/-
A band between neighbours in a lake, seen on the sides of the boundary.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Moves.SideTools
import Canon.Lemmas.NormalSurfaces.Knottedness.DeletePair
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeColouring

/-!
# Bands between neighbours and the sides of the boundary

Whether colours make a colouring does not depend on the arcs, only on the numbers of points. A
band between two neighbouring points of an edge of a lake therefore keeps the colourings. It
exchanges the next gap at two pairs of gaps: the gaps before the pair and before the far end of
the upper arc bound different pieces, the gap between the pair and the one before the far end of
the lower arc bound one piece. So on a side the band changes the pieces by one, down when the gap
before the pair is in it and up otherwise.

## Main results

* `PatternedComplex.Pattern.isColouring_of_steps`: colourings need no condition at the arcs.
* `PatternedComplex.Pattern.sideEuler_band`: the Euler characteristic of a side under the band.
* `PatternedComplex.Pattern.sideJoined_band_le`: sides of the band inside those of the surface.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv Function StateCircles FlagMove

variable {C : PatternedComplex}

/-- **Colours that are constant on segments and round corners and change at points are a
colouring**, however the arcs run. -/
theorem isColouring_of_steps {P : C.Pattern} {col : Place P.count → Bool}
    (hseg : ∀ x y, P.gapSetoid x y → col x = col y)
    (hcorner : ∀ d, C.kind d = .lake → col ⟨C.next d, 0⟩ = col ⟨d, Fin.last _⟩)
    (hpoint : ∀ p : Point P.count, C.kind p.1 = .lake → col p.place = !col (P.gapBefore p)) :
    P.IsColouring col := by
  refine ⟨hseg, hcorner, hpoint, fun p hp => ?_⟩
  let val : Place P.count → ZMod 2 := fun x => if col x then 1 else 0
  have hinj : ∀ x y, val x = val y → col x = col y := fun x y e => by
    simp only [val] at e
    cases hx : col x <;> cases hy : col y <;> simp_all
  refine hinj _ _ (P.apply_arc_of_steps p fun x hx => ?_)
  have hk : C.kind x.1 = .lake := (C.kind_eq_of_sameRegion hx).trans hp
  by_cases h : x.2.1 < P.count x.1
  · have e : succPlace P.count x = ⟨x.1, ⟨x.2.1 + 1, by omega⟩⟩ := dif_pos h
    have hxg : x = P.gapBefore ⟨x.1, ⟨x.2.1, h⟩⟩ := Place.ext_val rfl rfl
    have hpt := hpoint ⟨x.1, ⟨x.2.1, h⟩⟩ hk
    rw [← hxg] at hpt
    simp only [val]
    rw [e, show (⟨x.1, ⟨x.2.1 + 1, by omega⟩⟩ : Place P.count) =
      Point.place ⟨x.1, ⟨x.2.1, h⟩⟩ from rfl, hpt,
      if_neg (show (Point.place (⟨x.1, ⟨x.2.1, h⟩⟩ : Point P.count)).2.1 ≠ 0 from
        Nat.succ_ne_zero _)]
    cases col x <;> decide
  · have e : succPlace P.count x = ⟨C.next x.1, 0⟩ := dif_neg h
    have hxl : x = ⟨x.1, Fin.last _⟩ := Place.ext_val rfl (by
      have := x.2.2
      simp only [Fin.val_last]
      omega)
    simp only [val]
    rw [e, if_pos (show (0 : Fin (P.count (C.next x.1) + 1)).1 = 0 from rfl), add_zero,
      hcorner x.1 hk, ← hxl]

variable {P : C.Pattern} {p q : Point P.count} (hd : p.1 = q.1) (hi : q.2.1 = p.2.1 + 1)
  (ha : P.arc p ≠ q) (hk : C.kind p.1 = .lake)

/-- The band between two neighbours. -/
noncomputable def bandPair : C.Pattern :=
  band (P.isBandable_of_succ hd hi ha)

include hd hi in
/-- The gap between the neighbours. -/
theorem gapBefore_eq_place : P.gapBefore q = p.place :=
  Place.ext_val hd.symm hi

include hd hk in
/-- The upper neighbour is in the lake. -/
theorem kind_upper : C.kind q.1 = .lake :=
  hd ▸ hk

include hi in
/-- The neighbours differ. -/
theorem ne_upper : p ≠ q := fun e => by
  rw [e] at hi
  omega

include hk in
/-- In a lake the band is one exchange of arcs. -/
theorem arc_bandPair : (bandPair hd hi ha).arc = repair P.arc p q :=
  band_eq_repair_of_lake (P.isBandable_of_succ hd hi ha) (by rw [hk]; decide)

/-- The colourings of the band are those of the surface. -/
theorem isColouring_bandPair_iff {col : Place P.count → Bool} :
    (bandPair hd hi ha).IsColouring col ↔ P.IsColouring col :=
  ⟨fun h => isColouring_of_steps (P := P) h.segment h.corner h.point,
    fun h => isColouring_of_steps (P := bandPair hd hi ha) h.segment h.corner h.point⟩

/-- The next gap before a point is the place of the other end of its arc. -/
theorem nextGap_gapBefore (P : C.Pattern) (r : Point P.count) :
    P.nextGap (P.gapBefore r) = (P.arc r).place :=
  dif_pos (show (P.gapBefore r).2.1 < P.count (P.gapBefore r).1 from r.2.2)

/-- The gaps before two points differ when the points do. -/
theorem gapBefore_injective (P : C.Pattern) : Injective P.gapBefore := fun _ _ e =>
  Point.ext_val (congrArg (fun x : Place P.count => x.1) e)
    (congrArg (fun x : Place P.count => x.2.1) e :)

include hk in
/-- The next gaps at the four changed gaps of a band. -/
theorem nextGap_bandPair :
    (bandPair hd hi ha).nextGap (P.gapBefore p) = q.place ∧
      (bandPair hd hi ha).nextGap p.place = p.place ∧
      (bandPair hd hi ha).nextGap (P.gapBefore (P.arc p)) = (P.arc q).place ∧
      (bandPair hd hi ha).nextGap (P.gapBefore (P.arc q)) = (P.arc p).place := by
  obtain ⟨v1, v2, v3, v4⟩ := repair_apply P.arc_arc P.arc_ne (ne_upper hi)
  have h : ∀ r, (bandPair hd hi ha).nextGap (P.gapBefore r) = (repair P.arc p q r).place :=
    fun r => by
      rw [← arc_bandPair hd hi ha hk]
      exact nextGap_gapBefore (bandPair hd hi ha) r
  refine ⟨by rw [h, v1], ?_, by rw [h, v3], by rw [h, v4]⟩
  rw [← gapBefore_eq_place hd hi, h, v2, gapBefore_eq_place hd hi]

include hk in
/-- Elsewhere the next gap is the old one. -/
theorem nextGap_bandPair_of_ne {x : Place P.count} (h₁ : x ≠ P.gapBefore p) (h₂ : x ≠ p.place)
    (h₃ : x ≠ P.gapBefore (P.arc p)) (h₄ : x ≠ P.gapBefore (P.arc q)) :
    (bandPair hd hi ha).nextGap x = P.nextGap x := by
  by_cases h : x.2.1 < P.count x.1
  swap
  · exact (show (bandPair hd hi ha).nextGap x = ⟨C.next x.1, 0⟩ from dif_neg h).trans
      (show P.nextGap x = ⟨C.next x.1, 0⟩ from dif_neg h).symm
  obtain ⟨r, rfl⟩ : ∃ r : Point P.count, P.gapBefore r = x :=
    ⟨⟨x.1, ⟨x.2.1, h⟩⟩, Place.ext_val rfl rfl⟩
  refine (nextGap_gapBefore (bandPair hd hi ha) r).trans ?_
  rw [nextGap_gapBefore P r, arc_bandPair hd hi ha hk]
  refine congrArg Point.place (repair_of_ne P.arc_arc (fun e => h₁ (by rw [e])) ?_
    (fun e => h₂ (by rw [e, gapBefore_eq_place hd hi])) fun e => h₄ (by rw [e]))
  exact fun e => h₃ (by rw [e])

include hd hi ha in
/-- **The gaps before the pair and before the far end of the upper arc bound different pieces.** -/
theorem not_sameCycle_gapBefore :
    ¬ P.nextPerm.SameCycle (P.gapBefore p) (P.gapBefore (P.arc q)) := by
  intro h
  let I : Place P.count → Prop := fun x =>
    x = (P.arc p).place ∨ Between (P.arc p).place p.place x
  have hpq : succPlace P.count p.place = q.place := by
    have hlt : p.place.2.1 < P.count p.place.1 := by
      show p.2.1 + 1 < P.count p.1
      have := q.2.2
      have : P.count q.1 = P.count p.1 := congrArg P.count hd.symm
      omega
    rw [succPlace, dif_pos hlt]
    exact Place.ext_val hd (by simp only [Point.place, Fin.val_succ]; omega)
  have hinj : Injective (succPlace P.count) := P.succPerm.injective
  have hsp : succPlace P.count (P.gapBefore p) = p.place := dif_pos p.2.2
  have hbp : (P.arc p).place ≠ p.place := fun e => P.arc_ne p (place_injective e)
  have hstep : ∀ x, I x → I (P.nextGap x) := by
    intro x hx
    by_cases hxp : x = P.gapBefore p
    · exact Or.inl (by rw [hxp, nextGap_gapBefore P p])
    have hy : Between (P.arc p).place p.place (succPlace P.count x) := by
      rcases hx with rfl | ⟨k, hk, hkx, hav⟩
      · refine ⟨1, Nat.one_pos, rfl, fun j hj => ?_⟩
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
        · exact hbp
        · exact fun e => hxp (hinj (e.trans hsp.symm))
      · refine ⟨k + 1, k.succ_pos, by rw [iterate_succ_apply', hkx], fun j hj => ?_⟩
        rcases Nat.of_le_succ hj with hj | rfl
        · exact hav j hj
        · rw [iterate_succ_apply', hkx]
          exact fun e => hxp (hinj (e.trans hsp.symm))
    rw [nextGap]
    split
    · next hlt =>
      have e : succPlace P.count x = Point.place (⟨x.1, ⟨x.2.1, hlt⟩⟩ : Point P.count) :=
        dif_pos hlt
      rw [e] at hy
      have := P.between_arc (P.arc p) ⟨x.1, ⟨x.2.1, hlt⟩⟩ (by rwa [P.arc_arc])
      rw [P.arc_arc] at this
      exact Or.inr this
    · next hlt =>
      have e : succPlace P.count x = ⟨C.next x.1, 0⟩ := dif_neg hlt
      exact Or.inr (e ▸ hy)
  obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
  have hall : ∀ k, I ((P.nextPerm ^ (k + 1)) (P.gapBefore p)) := by
    intro k
    induction k with
    | zero => exact Or.inl (by rw [pow_one, nextPerm_apply, nextGap_gapBefore P p])
    | succ k ih =>
      rw [pow_succ', Perm.mul_apply, nextPerm_apply]
      exact hstep _ ih
  have hq : I q.place := by
    have := hall n
    rw [pow_succ', Perm.mul_apply, hn, nextPerm_apply, nextGap_gapBefore P (P.arc q),
      P.arc_arc] at this
    exact this
  rcases hq with e | ⟨k, hk, hkx, hav⟩
  · exact ha (place_injective e).symm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [iterate_succ_apply', ← hpq] at hkx
    exact hav k (Nat.le_succ k) (hinj hkx)

variable {col : Place P.count → Bool}

include hd hk hi in
/-- The colours round the band: the gap before the pair, the gaps after it and at the far end of
the upper arc agree; the gap between and those at the far end of the lower arc are opposite. -/
theorem colours_bandPair (hcol : P.IsColouring col) :
    col q.place = col (P.gapBefore p) ∧ col (P.gapBefore (P.arc q)) = col (P.gapBefore p) ∧
      col p.place = !col (P.gapBefore p) ∧
      col (P.gapBefore (P.arc p)) = !col (P.gapBefore p) := by
  have h₁ := hcol.point p hk
  have h₂ := hcol.point q (kind_upper hd hk)
  rw [gapBefore_eq_place hd hi, h₁, Bool.not_not] at h₂
  have hkp : C.kind (P.arc p).1 = .lake := (P.kind_arc p).trans hk
  have hkq : C.kind (P.arc q).1 = .lake := (P.kind_arc q).trans (kind_upper hd hk)
  have h₃ := hcol.arc _ hkp
  have h₄ := hcol.arc _ hkq
  rw [P.arc_arc] at h₃ h₄
  exact ⟨h₂, h₄ ▸ h₂, h₁, h₃ ▸ h₁⟩

include hk in
/-- **The Euler characteristic of a side under a band.** -/
theorem sideEuler_band (hcol : P.IsColouring col) :
    P.sideEuler col = (bandPair hd hi ha).sideEuler col +
      if col (P.gapBefore p) then 1 else -1 := by
  classical
  have hcolT := (isColouring_bandPair_iff hd hi ha).2 hcol
  obtain ⟨c₁, c₂, c₃, c₄⟩ := colours_bandPair hd hi hk hcol
  obtain ⟨n₁, n₂, n₃, n₄⟩ := nextGap_bandPair hd hi ha hk
  have e₁ : P.nextGap (P.gapBefore p) = (P.arc p).place := nextGap_gapBefore P p
  have e₂ : P.nextGap p.place = (P.arc q).place := by
    rw [← gapBefore_eq_place hd hi]
    exact nextGap_gapBefore P q
  have e₃ : P.nextGap (P.gapBefore (P.arc p)) = p.place := by
    rw [nextGap_gapBefore P, P.arc_arc]
  have e₄ : P.nextGap (P.gapBefore (P.arc q)) = q.place := by
    rw [nextGap_gapBefore P, P.arc_arc]
  have hka : C.kind (P.arc q).1 = .lake := (P.kind_arc q).trans (kind_upper hd hk)
  have hkb : C.kind (P.arc p).1 = .lake := (P.kind_arc p).trans hk
  have hf : ∀ k : ℤ, (Nat.card (Quotient (P.faceSetoid.comap
      (Subtype.val : P.sideGaps col → _))) : ℤ) =
      Nat.card (Quotient ((bandPair hd hi ha).faceSetoid.comap
        (Subtype.val : P.sideGaps col → _))) + k →
      P.sideEuler col = (bandPair hd hi ha).sideEuler col + k := by
    intro k hk'
    show (P.innerVertices col : ℤ) - _ + _ = (P.innerVertices col : ℤ) -
      (Nat.card (Quotient (P.gapSetoid.comap (Subtype.val : P.sideGaps col → _))) : ℤ) +
      Nat.card (Quotient ((bandPair hd hi ha).faceSetoid.comap
        (Subtype.val : P.sideGaps col → _))) + k
    rw [hk']
    ring
  apply hf
  rw [card_faces_eq hcol]
  erw [card_faces_eq hcolT]
  let σ : Perm (P.sideGaps col) := sidePerm hcol
  let τ : Perm (P.sideGaps col) := sidePerm (P := bandPair hd hi ha) hcolT
  show (Nat.card (Quotient (Perm.SameCycle.setoid σ)) : ℤ) =
    Nat.card (Quotient (Perm.SameCycle.setoid τ)) + _
  cases hg : col (P.gapBefore p)
  · -- the gap between the pair is in the side
    rw [hg, Bool.not_false] at c₃ c₄
    let u : P.sideGaps col := ⟨p.place, hk, c₃⟩
    let w : P.sideGaps col := ⟨P.gapBefore (P.arc p), hkb, c₄⟩
    have huw : u ≠ w := fun e => ha (gapBefore_injective P
      ((gapBefore_eq_place hd hi).trans (congrArg Subtype.val e))).symm
    have hτ : τ = σ * swap u w := by
      refine Equiv.ext fun x => Subtype.ext ?_
      rw [Perm.mul_apply]
      refine ((bandPair hd hi ha).nextPerm_apply x.1).trans
        (Eq.trans ?_ (P.nextPerm_apply (swap u w x).1).symm)
      by_cases h₂ : x = u
      · rw [h₂, swap_apply_left]
        show (bandPair hd hi ha).nextGap p.place = P.nextGap (P.gapBefore (P.arc p))
        rw [n₂, e₃]
      by_cases h₃ : x = w
      · rw [h₃, swap_apply_right]
        show (bandPair hd hi ha).nextGap (P.gapBefore (P.arc p)) = P.nextGap p.place
        rw [n₃, e₂]
      rw [swap_apply_of_ne_of_ne h₂ h₃]
      refine nextGap_bandPair_of_ne hd hi ha hk (fun e => ?_) (fun e => h₂ (Subtype.ext e))
        (fun e => h₃ (Subtype.ext e)) fun e => ?_
      · have := x.2.2
        rw [e, hg] at this
        cases this
      · have := x.2.2
        rw [e, c₂, hg] at this
        cases this
    have hcyc : σ.SameCycle u w := Perm.SameCycle.symm
      ⟨1, by rw [zpow_one]; exact Subtype.ext ((nextPerm_apply P _).trans e₃)⟩
    rw [hτ, Perm.card_cycles_mul_swap_of_sameCycle σ hcyc huw, if_neg (by simp)]
    push_cast
    ring
  · rw [hg] at c₂
    let u : P.sideGaps col := ⟨P.gapBefore p, hk, hg⟩
    let w : P.sideGaps col := ⟨P.gapBefore (P.arc q), hka, c₂⟩
    have hτ : τ = σ * swap u w := by
      refine Equiv.ext fun x => Subtype.ext ?_
      rw [Perm.mul_apply]
      refine ((bandPair hd hi ha).nextPerm_apply x.1).trans
        (Eq.trans ?_ (P.nextPerm_apply (swap u w x).1).symm)
      by_cases h₁ : x = u
      · rw [h₁, swap_apply_left]
        show (bandPair hd hi ha).nextGap (P.gapBefore p) = P.nextGap (P.gapBefore (P.arc q))
        rw [n₁, e₄]
      by_cases h₄ : x = w
      · rw [h₄, swap_apply_right]
        show (bandPair hd hi ha).nextGap (P.gapBefore (P.arc q)) = P.nextGap (P.gapBefore p)
        rw [n₄, e₁]
      rw [swap_apply_of_ne_of_ne h₁ h₄]
      refine nextGap_bandPair_of_ne hd hi ha hk (fun e => h₁ (Subtype.ext e)) (fun e => ?_)
        (fun e => ?_) fun e => h₄ (Subtype.ext e)
      · have := x.2.2
        rw [e, c₃, hg] at this
        cases this
      · have := x.2.2
        rw [e, c₄, hg] at this
        cases this
    have hnot : ¬ σ.SameCycle u w := fun h =>
      not_sameCycle_gapBefore hd hi ha ((Perm.sameCycle_subtypePerm (x := u) (y := w)).1 h)
    rw [hτ, ← Perm.card_cycles_mul_swap_of_not_sameCycle σ hnot, if_pos rfl]
    push_cast
    ring

include hk in
/-- **What is joined on a side of the band is so on the surface**, when the gaps on both sides of
the pair are. -/
theorem sideJoined_band_le (hcol : P.IsColouring col)
    (hjoin : ∀ (h₁ : C.kind p.1 = .lake ∧ col (P.gapBefore p) = true)
      (h₂ : C.kind q.1 = .lake ∧ col q.place = true),
      P.SideJoined col ⟨P.gapBefore p, h₁⟩ ⟨q.place, h₂⟩)
    {x y : P.sideGaps col} (h : (bandPair hd hi ha).SideJoined col x y) :
    P.SideJoined col x y := by
  classical
  have hcolT := (isColouring_bandPair_iff hd hi ha).2 hcol
  obtain ⟨c₁, c₂, c₃, c₄⟩ := colours_bandPair hd hi hk hcol
  obtain ⟨n₁, n₂, n₃, n₄⟩ := nextGap_bandPair hd hi ha hk
  have hka : C.kind (P.arc q).1 = .lake := (P.kind_arc q).trans (kind_upper hd hk)
  have hkb : C.kind (P.arc p).1 = .lake := (P.kind_arc p).trans hk
  have step : ∀ {u v : P.sideGaps col}, P.nextGap u.1 = v.1 → P.SideJoined col u v :=
    fun {u v} e => by
      obtain rfl : sidePerm hcol u = v := Subtype.ext ((val_sidePerm hcol u).trans e)
      exact sideJoined_sidePerm hcol u
  have hnext : ∀ u : P.sideGaps col,
      P.SideJoined col u (sidePerm (P := bandPair hd hi ha) hcolT u) := by
    intro u
    set v : P.sideGaps col := sidePerm (P := bandPair hd hi ha) hcolT u
    have hv : v.1 = (bandPair hd hi ha).nextGap u.1 := val_sidePerm hcolT u
    by_cases h₁ : u.1 = P.gapBefore p
    · rw [h₁, n₁] at hv
      have hu : col (P.gapBefore p) = true := h₁ ▸ u.2.2
      have := hjoin ⟨hk, hu⟩ ⟨kind_upper hd hk, c₁.trans hu⟩
      rwa [show (⟨P.gapBefore p, hk, hu⟩ : P.sideGaps col) = u from Subtype.ext h₁.symm,
        show (⟨q.place, kind_upper hd hk, c₁.trans hu⟩ : P.sideGaps col) = v from
          Subtype.ext hv.symm] at this
    by_cases h₂ : u.1 = p.place
    · rw [h₂, n₂] at hv
      rw [show v = u from Subtype.ext (hv.trans h₂.symm)]
      exact Relation.EqvGen.refl _
    by_cases h₃ : u.1 = P.gapBefore (P.arc p)
    · rw [h₃, n₃] at hv
      have hu : col (P.gapBefore (P.arc p)) = true := h₃ ▸ u.2.2
      rw [c₄] at hu
      refine Relation.EqvGen.trans _ ⟨p.place, hk, c₃.trans hu⟩ _
        (step (by show P.nextGap u.1 = p.place; rw [h₃, nextGap_gapBefore P, P.arc_arc]))
        (step ?_)
      show P.nextGap p.place = v.1
      rw [← gapBefore_eq_place hd hi, nextGap_gapBefore P q]
      exact hv.symm
    by_cases h₄ : u.1 = P.gapBefore (P.arc q)
    · rw [h₄, n₄] at hv
      have hu : col (P.gapBefore p) = true := c₂.symm.trans (h₄ ▸ u.2.2)
      refine Relation.EqvGen.trans _ ⟨q.place, kind_upper hd hk, c₁.trans hu⟩ _
        (step (by show P.nextGap u.1 = q.place; rw [h₄, nextGap_gapBefore P, P.arc_arc])) ?_
      refine Relation.EqvGen.trans _ ⟨P.gapBefore p, hk, hu⟩ _
        (Relation.EqvGen.symm (⟨P.gapBefore p, hk, hu⟩ : P.sideGaps col)
          ⟨q.place, kind_upper hd hk, c₁.trans hu⟩
          (hjoin ⟨hk, hu⟩ ⟨kind_upper hd hk, c₁.trans hu⟩)) (step ?_)
      show P.nextGap (P.gapBefore p) = v.1
      rw [nextGap_gapBefore P p]
      exact hv.symm
    exact step ((nextGap_bandPair_of_ne hd hi ha hk h₁ h₂ h₃ h₄).symm.trans hv.symm)
  clear hjoin
  induction h with
  | rel u v h =>
    rcases h with h | h
    · exact Relation.EqvGen.rel _ _ (Or.inl h)
    · have : Finite ((bandPair hd hi ha).sideGaps col) := Subtype.finite
      obtain ⟨n, hn⟩ := ((sameCycle_sidePerm_iff hcolT).2 h).exists_nat_pow_eq
      subst hn
      clear h
      induction n with
      | zero => exact Relation.EqvGen.refl _
      | succ n ih =>
        rw [pow_succ']
        exact Relation.EqvGen.trans _ _ _ ih (hnext _)
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih ih' => exact Relation.EqvGen.trans _ _ _ ih ih'

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
