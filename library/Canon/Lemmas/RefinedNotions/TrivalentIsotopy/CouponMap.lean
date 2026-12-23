/-
Sliced tangle diagrams with renamed coupons.
-/
import Canon.Lemmas.Links3.Tangle.WordEquivalence
import Canon.Published3.Tangle.CouponIsotopy

/-!
# Renaming the coupons of sliced diagrams

The moves of sliced diagrams neither add nor remove coupons.  So diagrams with coupons in a smaller
family are isotopic as soon as they are isotopic as diagrams with coupons in a larger one.

## Main definitions and results

* `Published3.couponsOf`: the coupons of a word of simple tangles.
* `Published3.mapCoupons`: a word of simple tangles with renamed coupons.
* `Published3.IsotopyMove.mapCoupons`: renamed coupons in a move.
-/

universe u v w

namespace Published3

open Diagram.Layered SlicedTangle

variable {I : Type u} {K : Type v} {L : Type w}

/-- The coupons of a word of simple tangles, in the order in which they are met. -/
def couponsOf (x : List (SimpleTangle I K)) : List K :=
  x.filterMap fun l => l.2.1.getLeft?

/-- A word of simple tangles with renamed coupons. -/
def mapCoupons (g : K → L) (x : List (SimpleTangle I K)) : List (SimpleTangle I L) :=
  x.map fun l => (l.1, l.2.1.map g _root_.id, l.2.2)

@[simp]
theorem couponsOf_append (x y : List (SimpleTangle I K)) :
    couponsOf (x ++ y) = couponsOf x ++ couponsOf y :=
  List.filterMap_append

theorem couponsOf_cons (l : SimpleTangle I K) (x : List (SimpleTangle I K)) :
    couponsOf (l :: x) = couponsOf [l] ++ couponsOf x :=
  couponsOf_append [l] x

@[simp]
theorem mapCoupons_append (g : K → L) (x y : List (SimpleTangle I K)) :
    mapCoupons g (x ++ y) = mapCoupons g x ++ mapCoupons g y :=
  List.map_append

@[simp]
theorem couponsOf_whisker (p q : List (TangleEnd I)) (x : List (SimpleTangle I K)) :
    couponsOf (x.map (Layer.whisker p q)) = couponsOf x := by
  simp [couponsOf, List.filterMap_map, Function.comp_def, Layer.whisker]

@[simp]
theorem mapCoupons_whisker (g : K → L) (p q : List (TangleEnd I)) (x : List (SimpleTangle I K)) :
    mapCoupons g (x.map (Layer.whisker p q)) = (mapCoupons g x).map (Layer.whisker p q) := by
  simp [mapCoupons, Function.comp_def, Layer.whisker]

theorem couponsOf_mapCoupons (g : K → L) (x : List (SimpleTangle I K)) :
    couponsOf (mapCoupons g x) = (couponsOf x).map g := by
  induction x with
  | nil => rfl
  | cons l x ih =>
    obtain ⟨p, k | e, q⟩ := l
    · exact congrArg (g k :: ·) ih
    · exact ih

/-- Renamed coupons get their names back. -/
theorem mapCoupons_leftInverse {g : K → L} {h : L → K} (H : Function.LeftInverse h g)
    (x : List (SimpleTangle I K)) : mapCoupons h (mapCoupons g x) = x := by
  refine List.map_map.trans (List.map_congr_left (g := _root_.id) fun l _ => ?_) |>.trans
    (List.map_id x)
  obtain ⟨p, k | e, q⟩ := l
  · exact congrArg (fun k => (p, Sum.inl k, q)) (H k)
  · rfl

/-- Nested cups have no coupons. -/
@[simp]
theorem couponsOf_cupsWord (s : List (TangleEnd I)) :
    couponsOf (cupsWord s : List (SimpleTangle I K)) = [] := by
  induction s with
  | nil => rfl
  | cons a s ih => exact (couponsOf_whisker _ _ _).trans ih

@[simp]
theorem mapCoupons_cupsWord (g : K → L) (s : List (TangleEnd I)) :
    mapCoupons g (cupsWord s) = cupsWord s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    exact congrArg (_ :: ·) ((mapCoupons_whisker g _ _ _).trans (congrArg _ ih))

/-- Nested caps have no coupons. -/
@[simp]
theorem couponsOf_capsWord (s : List (TangleEnd I)) :
    couponsOf (capsWord s : List (SimpleTangle I K)) = [] := by
  induction s with
  | nil => rfl
  | cons a s ih => exact ih

@[simp]
theorem mapCoupons_capsWord (g : K → L) (s : List (TangleEnd I)) :
    mapCoupons g (capsWord s) = capsWord s := by
  induction s with
  | nil => rfl
  | cons a s ih => exact congrArg (_ :: ·) ih

/-- A strand that crosses a row meets no coupons. -/
@[simp]
theorem couponsOf_pass (z : TangleEnd I) (over : Bool) (p s : List (TangleEnd I)) :
    couponsOf (Layer.pass z over p s : List (SimpleTangle I K)) = [] := by
  induction s generalizing p with
  | nil => rfl
  | cons a s ih => exact ih _

@[simp]
theorem mapCoupons_pass (g : K → L) (z : TangleEnd I) (over : Bool) (p s : List (TangleEnd I)) :
    mapCoupons g (Layer.pass z over p s) = Layer.pass z over p s := by
  induction s generalizing p with
  | nil => rfl
  | cons a s ih => exact congrArg (_ :: ·) (ih _)

variable {bot top : K → List (TangleEnd I)} {bot' top' : L → List (TangleEnd I)}
  {x y : List (SimpleTangle I K)}

/-- The moves of regular isotopy are moves of isotopy. -/
theorem IsotopyMove.of_move (h : Move TangleEnd.flip bot top x y) : IsotopyMove bot top x y := by
  by_cases hs : IsCouponSlide bot top x y
  · exact .inr (.inl hs)
  · exact .inl (.inl ⟨h, hs⟩)

/-- A move keeps the coupons. -/
theorem IsotopyMove.couponsOf_perm (h : IsotopyMove bot top x y) :
    (couponsOf x).Perm (couponsOf y) := by
  rcases h with (⟨h, -⟩ | ⟨a, o, rfl, rfl⟩) | ⟨z, k, o, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
  · rcases h with ⟨g, h, m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨z, x, o, rfl, rfl⟩ |
      ⟨z, x, o, rfl, rfl⟩ | ⟨x, y, o, rfl, rfl⟩ | ⟨x, y, z, o, rfl, rfl⟩ | ⟨z, k, o, rfl, rfl⟩
    · rcases g with g | g <;> rcases h with h | h
      · exact List.Perm.swap _ _ _
      all_goals exact .refl _
    iterate 6 exact .refl _
    · refine List.Perm.of_eq ?_
      rw [couponsOf_append, couponsOf_pass]
      exact congrArg (k :: ·) (couponsOf_pass z o [] (top k))
  · exact .refl _
  · refine List.Perm.of_eq ?_
    rw [couponsOf_append, couponsOf_pass]
    exact congrArg (k :: ·) (couponsOf_pass z o [] (top k))
  · refine List.Perm.of_eq ?_
    have h (p q r s : List (TangleEnd I)) (w w' : List (SimpleTangle I K))
        (hw : couponsOf w = []) (hw' : couponsOf w' = []) :
        couponsOf (w.map (Layer.whisker p q) ++ (r, .node k, s) :: w') = [k] := by
      rw [couponsOf_append, couponsOf_whisker, hw]
      exact congrArg (k :: ·) hw'
    exact (h _ _ _ _ _ _ (couponsOf_cupsWord _) (by simp)).trans
      (h _ _ _ _ _ _ (couponsOf_cupsWord _) (by simp)).symm

/-- The ends of an elementary tangle with a renamed coupon. -/
theorem dom_cod_map {g : K → L} {p : ElementaryTangle I K}
    (hp : ∀ k, p = .inl k → bot' (g k) = bot k ∧ top' (g k) = top k) :
    Piece.dom TangleEnd.flip bot' (p.map g _root_.id) = Piece.dom TangleEnd.flip bot p ∧
      Piece.cod TangleEnd.flip top' (p.map g _root_.id) = Piece.cod TangleEnd.flip top p := by
  rcases p with k | p | p | p
  · exact hp k rfl
  all_goals exact ⟨rfl, rfl⟩

/-- **Renamed coupons in a move**, when the rows of the coupons stay the same. -/
theorem IsotopyMove.mapCoupons {g : K → L} (h : IsotopyMove bot top x y)
    (hg : ∀ k ∈ couponsOf x, bot' (g k) = bot k ∧ top' (g k) = top k) :
    IsotopyMove bot' top' (Published3.mapCoupons g x) (Published3.mapCoupons g y) := by
  rcases h with (⟨h, -⟩ | ⟨a, o, rfl, rfl⟩) | ⟨z, k, o, rfl, rfl⟩ | ⟨k, rfl, rfl⟩
  · refine .of_move ?_
    rcases h with ⟨p, q, m, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨x, rfl, rfl⟩ | ⟨z, x, o, rfl, rfl⟩ |
      ⟨z, x, o, rfl, rfl⟩ | ⟨x, y, o, rfl, rfl⟩ | ⟨x, y, z, o, rfl, rfl⟩ | ⟨z, k, o, rfl, rfl⟩
    · obtain ⟨hp, hp'⟩ := dom_cod_map (p := p) fun k hk => hg k (by subst hk; exact .head _)
      obtain ⟨hq, hq'⟩ := dom_cod_map (p := q) fun k hk => hg k (by
        subst hk
        rcases p with p | p
        · exact .tail _ (.head _)
        · exact .head _)
      exact .inl ⟨p.map g _root_.id, q.map g _root_.id, m, by rw [hq, hp']; rfl,
        by rw [hp, hq']; rfl⟩
    · exact .inr (.inl ⟨x, rfl, rfl⟩)
    · exact .inr (.inr (.inl ⟨x, rfl, rfl⟩))
    · exact .inr (.inr (.inr (.inl ⟨z, x, o, rfl, rfl⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨z, x, o, rfl, rfl⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨x, y, o, rfl, rfl⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨x, y, z, o, rfl, rfl⟩))))))
    · obtain ⟨hb, ht⟩ := hg k (.head _)
      refine .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨z, g k, o, ?_, ?_⟩))))))
      · rw [ht]
        exact congrArg (_ :: ·) (mapCoupons_pass g z o [] (top k))
      · rw [mapCoupons_append, mapCoupons_pass, hb]
        rfl
  · exact .inl (.inr ⟨a, o, rfl, rfl⟩)
  · obtain ⟨hb, ht⟩ := hg k (.head _)
    refine .inr (.inl ⟨z, g k, o, ?_, ?_⟩)
    · rw [ht]
      exact congrArg (_ :: ·) (mapCoupons_pass g z o [] (top k))
    · rw [mapCoupons_append, mapCoupons_pass, hb]
      rfl
  · obtain ⟨hb, ht⟩ := hg k (by
      rw [couponTurnedLeft, couponsOf_append, couponsOf_whisker, couponsOf_cupsWord]
      exact .head _)
    refine .inr (.inr ⟨g k, ?_, ?_⟩)
    · rw [couponTurnedLeft, couponTurnedLeft, mapCoupons_append, mapCoupons_whisker,
        mapCoupons_cupsWord, hb, ht]
      exact congrArg (_ ++ ·) (congrArg (_ :: ·) ((mapCoupons_whisker g _ _ _).trans
        (congrArg _ (mapCoupons_capsWord g _))))
    · rw [couponTurnedRight, couponTurnedRight, mapCoupons_append, mapCoupons_whisker,
        mapCoupons_cupsWord, hb, ht]
      exact congrArg (_ ++ ·) (congrArg (_ :: ·) ((mapCoupons_whisker g _ _ _).trans
        (congrArg _ (mapCoupons_capsWord g _))))

variable {s t : List (TangleEnd I)}

/-- A diagram with renamed coupons. -/
theorem isPath_mapCoupons {g : K → L} (h : IsPath TangleEnd.flip bot top s x t)
    (hg : ∀ k ∈ couponsOf x, bot' (g k) = bot k ∧ top' (g k) = top k) :
    IsPath TangleEnd.flip bot' top' s (mapCoupons g x) t := by
  induction x generalizing s with
  | nil => exact h
  | cons l x ih =>
    obtain ⟨p, e, q⟩ := l
    obtain ⟨hd, hc⟩ := dom_cod_map (bot := bot) (top := top) (bot' := bot') (top' := top')
      (g := g) (p := e) fun k hk => hg k (by subst hk; exact .head _)
    refine ⟨h.1.trans (congrArg (p ++ · ++ q) hd.symm), ?_⟩
    rw [show Layer.cod TangleEnd.flip top' (p, e.map g _root_.id, q) =
      Layer.cod TangleEnd.flip top (p, e, q) from congrArg (p ++ · ++ q) hc]
    refine ih h.2 fun k hk => hg k ?_
    rcases e with e | e
    · exact .tail _ hk
    · exact hk

/-- Isotopic diagrams have the same coupons, and they stay isotopic when these are renamed. -/
theorem SlicedTangle.Isotopic.mapCoupons {g : K → L} {T T' : SlicedTangle bot top s t}
    (h : T.Isotopic T') : (couponsOf T.1).Perm (couponsOf T'.1) ∧
      ((∀ k ∈ couponsOf T.1, bot' (g k) = bot k ∧ top' (g k) = top k) →
        WordEquivalent (IsotopyMove bot' top') bot' top' s (Published3.mapCoupons g T.1)
          (Published3.mapCoupons g T'.1) t) := by
  induction h with
  | rel T T' h =>
    obtain ⟨B, C, M, M', p, q, h, e, e'⟩ := h
    have hp : (couponsOf T.1).Perm (couponsOf T'.1) := by
      rw [e, e']
      simpa using ((List.Perm.refl _).append h.couponsOf_perm).append_right _
    refine ⟨hp, fun hg => .replace (h.mapCoupons fun k hk => hg k ?_) (Published3.mapCoupons g B)
      (Published3.mapCoupons g C) p q ?_ ?_ (isPath_mapCoupons T.2 hg)
      (isPath_mapCoupons T'.2 fun k hk => hg k (hp.mem_iff.2 hk))⟩
    · rw [e]
      simp [hk]
    · rw [e]
      simp
    · rw [e']
      simp
  | refl T => exact ⟨.refl _, fun hg => .refl (isPath_mapCoupons T.2 hg)⟩
  | symm T T' _ ih =>
    exact ⟨ih.1.symm, fun hg => (ih.2 fun k hk => hg k (ih.1.mem_iff.1 hk)).symm⟩
  | trans T T' T'' _ _ ih ih' =>
    exact ⟨ih.1.trans ih'.1, fun hg =>
      (ih.2 hg).trans (ih'.2 fun k hk => hg k (ih.1.mem_iff.2 hk))⟩

end Published3
