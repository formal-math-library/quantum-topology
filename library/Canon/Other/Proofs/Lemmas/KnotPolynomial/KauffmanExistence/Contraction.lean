import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanExistence.Transposition
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Transport of heights along contractions

When one code comes from another by contracting the runs through some crossings, with the slots of
the crossings kept possibly turned, heights and orientations of a resolution restrict: the cuts do
not grow, and the writhe and the circles change only by what is lost at the crossings left out.
-/

open Finset Function

namespace Canon

namespace UnorientedDiagram

open SkeinState (IsSkeinFamilyOn)

variable {D D' : UnorientedDiagram} {π : Fin D.numCrossings → Fin 3}
  {π' : Fin D'.numCrossings → Fin 3} {ι : Fin D'.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4}
  {k : Fin D.numCrossings × Fin 4 → Fin D.numCrossings × Fin 4}

section Runs

variable (H : IsStopAt (D.resolve π) k ι) (hι : ι.Injective)
  (hrel : ∀ y, generatedSetoid D.edge k (ι y) (ι (D'.edge y)))

include H hι hrel

/-- A set of whole passages loses cut edges under contraction. -/
theorem cutCard_preimage_le {S : Finset (Fin D.numCrossings × Fin 4)}
    (hS : ∀ x ∈ S, D.resolve π x ∈ S) :
    D'.cutCard (univ.filter (ι · ∈ S)) ≤ D.cutCard S := by
  refine card_le_card_of_forall_subsingleton
    (fun y x => generatedSetoid D.edge k (ι y) x) (fun y hy => ?_) fun x _ => ?_
  · simp only [mem_filter, mem_univ, true_and] at hy
    by_contra hno
    have hstay : ∀ x, generatedSetoid D.edge k (ι y) x → x ∈ S → D.edge x ∈ S := fun x hx hxS =>
      not_not.1 fun he => hno ⟨x, mem_filter.2 ⟨hxS, he⟩, hx⟩
    have hk : ∀ x, k x ∈ S ↔ x ∈ S := fun x => by
      by_cases hx : x ∈ Set.range ι
      · obtain ⟨z, rfl⟩ := hx; rw [H.kept]
      · rw [H.other x hx]
        exact ⟨fun h => D.resolve_involutive π x ▸ hS _ h, hS x⟩
    have : generatedSetoid D.edge k ≤
        Setoid.ker fun x => generatedSetoid D.edge k (ι y) x ∧ x ∈ S := by
      refine Setoid.eqvGen_le ?_
      rintro x z (rfl | rfl) <;> refine propext ⟨fun ⟨h₁, h₂⟩ => ?_, fun ⟨h₁, h₂⟩ => ?_⟩
      · exact ⟨.trans _ _ _ h₁ (.rel _ _ (Or.inl rfl)), hstay x h₁ h₂⟩
      · exact ⟨.trans _ _ _ h₁ (.symm _ _ (.rel _ _ (Or.inl rfl))),
          D.edge_edge x ▸ hstay _ h₁ h₂⟩
      · exact ⟨.trans _ _ _ h₁ (.rel _ _ (Or.inr rfl)), (hk x).2 h₂⟩
      · exact ⟨.trans _ _ _ h₁ (.symm _ _ (.rel _ _ (Or.inr rfl))), (hk x).1 h₂⟩
    exact hy.2 ((iff_of_eq (this (hrel y))).1 ⟨.refl _, hy.1⟩).2
  · rintro y ⟨hy, hyx⟩ y' ⟨hy', hyx'⟩
    simp only [mem_filter, mem_univ, true_and] at hy hy'
    by_contra hne
    refine hy.2 ?_
    rw [(H.existsUnique_exit hι D.edge_edge D.edge_ne (D.resolve_involutive π) (D.resolve_ne π)
      y).unique ⟨D'.edge_ne y, hrel y⟩ ⟨Ne.symm hne, .trans _ _ _ hyx (.symm _ _ hyx')⟩]
    exact hy'.1

/-- A height restricts to the kept passages. -/
theorem IsUnimodalOn.comap {h : Fin D.numCrossings × Fin 4 → ℕ}
    (hh : D.IsUnimodalOn π univ h) (hmap : ∀ y, ι (D'.resolve π' y) = D.resolve π (ι y)) :
    D'.IsUnimodalOn π' univ (h ∘ ι) where
  resolve y _ := by simp only [comp_apply, hmap, hh.resolve _ (mem_univ _)]
  eq_or y _ z _ he := by
    rcases hh.eq_or _ (mem_univ _) _ (mem_univ (ι z)) he with e | e
    exacts [Or.inl (hι e), Or.inr (hι (e.trans (hmap y).symm))]
  cut m := by
    have e : (univ : Finset (Fin D'.numCrossings × Fin 4)).filter ((h ∘ ι) · < m) =
        univ.filter (ι · ∈ univ.filter (h · < m)) := by
      ext y; simp
    rw [e]
    exact (cutCard_preimage_le H hι hrel fun x hx => by
      simpa [hh.resolve x (mem_univ x)] using hx).trans (hh.cut m)

/-- An orientation restricts to the kept passages. -/
theorem IsOrientation.comap {col : Fin D.numCrossings × Fin 4 → Bool}
    (hcol : D.IsOrientation π col) (hmap : ∀ y, ι (D'.resolve π' y) = D.resolve π (ι y)) :
    D'.IsOrientation π' (col ∘ ι) := fun y =>
  ⟨H.colour_exit hι D.edge_edge D.edge_ne (D.resolve_involutive π) (D.resolve_ne π) hcol.edge
    hcol.resolve (D'.edge_ne y) (hrel y), by simp only [comp_apply, hmap, hcol.resolve]⟩

/-- The circles are the kept ones and the lost ones. -/
theorem resolveCircles_eq_add_numLost (hmap : ∀ y, ι (D'.resolve π' y) = D.resolve π (ι y)) :
    D.resolveCircles π = D'.resolveCircles π' + H.numLost D.edge :=
  H.card_quotient_eq hι D.edge_edge D.edge_ne (D.resolve_involutive π) (D.resolve_ne π) hrel
    D'.edge_ne hmap

end Runs

variable (D) in
/-- Stays put at the crossings in the range of `e` and follows `π₀` at the others. -/
def outsidePass {n : ℕ} (e : Fin n → Fin D.numCrossings) (π₀ : Fin D.numCrossings → Fin 3)
    (x : Fin D.numCrossings × Fin 4) : Fin D.numCrossings × Fin 4 :=
  if ∃ c, e c = x.1 then x else D.resolve π₀ x

/-- A kept slot of a contracted code, its crossing renamed by `e` and turned by `k`. -/
def turnedSlot {n n' : ℕ} (e : Fin n' → Fin n) (k : Fin n' → Fin 4) (y : Fin n' × Fin 4) :
    Fin n × Fin 4 :=
  (e y.1, y.2 + k y.1)

/-- Whether a turn by `k` exchanges the two strands. -/
def isOddTurn (k : Fin 4) : Bool := decide (k = 1 ∨ k = 3)

variable (D D') in
/-- `D'` is `D` contracted outside the range of `e`, where `π₀` says how the runs pass, with the
kept crossings turned by `k`. -/
structure IsContraction (e : Fin D'.numCrossings → Fin D.numCrossings)
    (k : Fin D'.numCrossings → Fin 4) (π₀ : Fin D.numCrossings → Fin 3) : Prop where
  injective : e.Injective
  rel : ∀ y, generatedSetoid D.edge (D.outsidePass e π₀) (turnedSlot e k y)
    (turnedSlot e k (D'.edge y))
  numFreeCircles : D'.numFreeCircles = D.numFreeCircles +
    Nat.card {q : Quotient (generatedSetoid D.edge (D.outsidePass e π₀)) //
      ∀ y, q ≠ Quotient.mk _ (turnedSlot e k y)}

namespace IsContraction

variable {e : Fin D'.numCrossings → Fin D.numCrossings} {t : Fin D'.numCrossings → Fin 4}
  {π₀ : Fin D.numCrossings → Fin 3}

/-- Distinct slots of a contracted code come from distinct slots of the code. -/
theorem turnedSlot_injective (hc : D.IsContraction D' e t π₀) :
    (turnedSlot e t).Injective := by
  rintro ⟨c, s⟩ ⟨c', s'⟩ h
  simp only [turnedSlot, Prod.mk.injEq] at h
  obtain rfl := hc.injective h.1
  simpa using h.2

/-- The slots kept by a contraction are those of the kept crossings. -/
theorem mem_range_turnedSlot {x : Fin D.numCrossings × Fin 4} :
    x ∈ Set.range (turnedSlot e t) ↔ ∃ c, e c = x.1 :=
  ⟨fun ⟨y, hy⟩ => ⟨y.1, hy ▸ rfl⟩, fun ⟨c, hc⟩ => ⟨(c, x.2 - t c), by simp [turnedSlot, hc]⟩⟩

/-- The resolution of the contracted code. -/
abbrev state (_hc : D.IsContraction D' e t π₀) (π : Fin D.numCrossings → Fin 3) :
    Fin D'.numCrossings → Fin 3 :=
  SkeinState.pullState e (fun c => isOddTurn (t c)) π

/-- The pattern on the contracted code. -/
abbrev pattern (_hc : D.IsContraction D' e t π₀) (o : Fin D.numCrossings → Bool) :
    Fin D'.numCrossings → Bool :=
  SkeinState.pullPattern e (fun c => isOddTurn (t c)) o

/-- Resolving the contracted code agrees with resolving the code at the kept slots. -/
theorem map_resolve (hc : D.IsContraction D' e t π₀) (π : Fin D.numCrossings → Fin 3)
    (y : Fin D'.numCrossings × Fin 4) :
    turnedSlot e t (D'.resolve (hc.state π) y) = D.resolve π (turnedSlot e t y) := by
  have : ∀ (k : Fin 4) (j : Fin 3) (s : Fin 4),
      pairing (if isOddTurn k then Equiv.swap 0 1 j else j) s + k = pairing j (s + k) := by
    decide
  simp [turnedSlot, UnorientedDiagram.resolve, state, SkeinState.pullState, this]

/-- The runs through the crossings left out stop exactly at the kept slots, when the resolution
follows `π₀` outside. -/
theorem isStopAt (hπ : ∀ x ∉ Set.range e, π x = π₀ x) :
    IsStopAt (D.resolve π) (D.outsidePass e π₀) (turnedSlot e t) where
  kept y := if_pos ⟨y.1, rfl⟩
  other x hx := by
    rw [mem_range_turnedSlot] at hx
    rw [outsidePass, if_neg hx]
    simp [UnorientedDiagram.resolve, hπ x.1 hx]
  map_kept y := mem_range_turnedSlot.2 ⟨y.1, rfl⟩

variable (hc : D.IsContraction D' e t π₀) (hπ : ∀ x ∉ Set.range e, π x = π₀ x)

include hc hπ

/-- A unimodal height of the code restricts to one of the contracted code. -/
theorem isUnimodalOn {h : Fin D.numCrossings × Fin 4 → ℕ} (hh : D.IsUnimodalOn π univ h) :
    D'.IsUnimodalOn (hc.state π) univ (h ∘ turnedSlot e t) :=
  hh.comap (isStopAt hπ) hc.turnedSlot_injective hc.rel (hc.map_resolve π)

/-- An orientation of the code restricts to one of the contracted code. -/
theorem isOrientation {col : Fin D.numCrossings × Fin 4 → Bool} (hcol : D.IsOrientation π col) :
    D'.IsOrientation (hc.state π) (col ∘ turnedSlot e t) :=
  hcol.comap (isStopAt hπ) hc.turnedSlot_injective hc.rel (hc.map_resolve π)

/-- Contraction keeps the number of circles of a resolution, free circles included, when the
resolution follows `π₀` outside. -/
theorem resolveCircles_add :
    D.resolveCircles π + D.numFreeCircles =
      D'.resolveCircles (hc.state π) + D'.numFreeCircles := by
  rw [resolveCircles_eq_add_numLost (isStopAt hπ) hc.turnedSlot_injective hc.rel
    (hc.map_resolve π), hc.numFreeCircles, IsStopAt.numLost]
  omega

omit hπ in
/-- The pattern of a restricted height is the restricted pattern at straight crossings. -/
theorem heightPattern_comp {h : Fin D.numCrossings × Fin 4 → ℕ} (hh : D.IsUnimodalOn π univ h)
    {c : Fin D'.numCrossings} (hπc : hc.state π c = 2) :
    D'.heightPattern (h ∘ turnedSlot e t) c = hc.pattern (D.heightPattern h) c := by
  have h2 : π (e c) = 2 := by
    have : ∀ (q : Bool) (j : Fin 3), (if q then Equiv.swap 0 1 j else j) = 2 → j = 2 := by decide
    exact this _ _ hπc
  have e₀ := hh.resolve (e c, 0) (mem_univ _)
  have e₁ := hh.resolve (e c, 1) (mem_univ _)
  have hne := hh.ne_of_eq_two h2
  simp only [UnorientedDiagram.resolve, h2, show pairing 2 0 = 2 from rfl,
    show pairing 2 1 = 3 from rfl] at e₀ e₁
  simp only [heightPattern, comp_apply, turnedSlot, pattern, SkeinState.pullPattern, zero_add]
  rcases (show t c = 0 ∨ t c = 1 ∨ t c = 2 ∨ t c = 3 by omega) with hk | hk | hk | hk <;>
    rw [hk] <;> simp [isOddTurn, e₀, e₁, show (1 : Fin 4) + 1 = 2 from rfl,
      show (1 : Fin 4) + 2 = 3 from rfl, show (1 : Fin 4) + 3 = 0 from rfl] <;>
    rcases lt_or_gt_of_ne hne with hl | hl <;> simp [hl, hl.not_gt]

omit hπ in
/-- A kept straight crossing has the same sign in the contracted code. -/
theorem crossingSign_comp {col : Fin D.numCrossings × Fin 4 → Bool}
    (hcol : D.IsOrientation π col) (o : Fin D.numCrossings → Bool) {c : Fin D'.numCrossings}
    (hπc : π (e c) = 2) :
    D'.crossingSign (col ∘ turnedSlot e t) (hc.pattern o) c = D.crossingSign col o (e c) := by
  have e₀ := hcol.opposite hπc 0
  have e₁ := hcol.opposite hπc 1
  simp only [show (0 : Fin 4) + 2 = 2 from rfl, show (1 : Fin 4) + 2 = 3 from rfl] at e₀ e₁
  simp only [crossingSign, comp_apply, turnedSlot, pattern, SkeinState.pullPattern, zero_add]
  rcases (show t c = 0 ∨ t c = 1 ∨ t c = 2 ∨ t c = 3 by omega) with hk | hk | hk | hk <;>
    rw [hk] <;> simp [isOddTurn, e₀, e₁, show (1 : Fin 4) + 1 = 2 from rfl,
      show (1 : Fin 4) + 2 = 3 from rfl, show (1 : Fin 4) + 3 = 0 from rfl] <;>
    cases col (e c, 0) <;> cases col (e c, 1) <;> cases o (e c) <;> rfl

omit hπ in
/-- The writhe of a resolution is that of the contracted code plus the signs of the straight
crossings left out. -/
theorem stateWrithe_eq {col : Fin D.numCrossings × Fin 4 → Bool} (hcol : D.IsOrientation π col)
    (o : Fin D.numCrossings → Bool) :
    D.stateWrithe π col o = D'.stateWrithe (hc.state π) (col ∘ turnedSlot e t) (hc.pattern o) +
      ∑ x ∈ (univ.filter (π · = 2)) \ univ.image e, D.crossingSign col o x := by
  classical
  have hiff : ∀ c, hc.state π c = 2 ↔ π (e c) = 2 := fun c => by
    have : ∀ (q : Bool) (j : Fin 3), (if q then Equiv.swap 0 1 j else j) = 2 ↔ j = 2 := by decide
    exact this _ _
  have hin : univ.filter (π · = 2) ∩ univ.image e =
      (univ.filter fun c => hc.state π c = 2).image e := by
    ext x
    simp only [mem_inter, mem_filter, mem_univ, true_and, mem_image, hiff]
    exact ⟨fun ⟨h, c, hx⟩ => ⟨c, hx ▸ h, hx⟩, fun ⟨c, h, hx⟩ => ⟨hx ▸ h, c, hx⟩⟩
  rw [stateWrithe, ← sum_inter_add_sum_sdiff _ (univ.image e), hin,
    sum_image hc.injective.injOn, stateWrithe]
  exact congrArg (· + _) (sum_congr rfl fun c hcm => (hc.crossingSign_comp hcol o
    ((hiff c).1 (mem_filter.1 hcm).2)).symm)

omit hc hπ in
/-- To have a contraction it is enough that the runs are right and that one resolution keeps
its circles. -/
theorem of_resolveCircles (hinj : e.Injective)
    (hrel : ∀ y, generatedSetoid D.edge (D.outsidePass e π₀) (turnedSlot e t y)
      (turnedSlot e t (D'.edge y))) {π : Fin D.numCrossings → Fin 3}
    (hπ : ∀ x ∉ Set.range e, π x = π₀ x) {π' : Fin D'.numCrossings → Fin 3}
    (hmap : ∀ y, turnedSlot e t (D'.resolve π' y) = D.resolve π (turnedSlot e t y))
    (hcircles : D.resolveCircles π + D.numFreeCircles =
      D'.resolveCircles π' + D'.numFreeCircles) : D.IsContraction D' e t π₀ := by
  refine ⟨hinj, hrel, ?_⟩
  have hι : (turnedSlot e t).Injective := by
    rintro ⟨c, s⟩ ⟨c', s'⟩ h
    simp only [turnedSlot, Prod.mk.injEq] at h
    obtain rfl := hinj h.1
    simpa using h.2
  have := resolveCircles_eq_add_numLost (isStopAt (t := t) hπ) hι hrel hmap
  rw [IsStopAt.numLost] at this
  omega

end IsContraction

end UnorientedDiagram

end Canon
