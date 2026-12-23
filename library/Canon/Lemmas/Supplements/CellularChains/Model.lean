/-
The orientations of the surfaces of lists of items.
-/
import Canon.ChainFactorization.SurfaceCells
import Canon.Lemmas.Supplements.CellularChains.Pieces

/-!
# The orientations of the surfaces of lists of items

An order of the items of a surface orients its cohomology relative to the outgoing points.

## Main definitions

* `Supplements.IsModel`: pieces and points of the kinds of a list of items.
* `Supplements.IsModel.orientation`

## Main results

* `Supplements.IsModel.orientation_exchange`: the effect of an exchange of neighbours.
* `Supplements.IsModel.orientation_map`: the effect of isomorphisms.
-/

open Set DetCohomology StatementNotions.OpenModuli ChainFactorization CellItem

noncomputable section

namespace Supplements

section Items

variable {L : Type*} {W CI OI OO : Type}

/-- The items that carry a component: discs and annuli. -/
def isPiece : CellItem L W CI OI OO → Bool
  | freeDisc _ | disc _ | annulus _ _ => true
  | edge _ _ | closedIn _ _ | openIn _ _ | openOut _ _ => false

/-- The items that carry a class in degree `1`: nodes, outgoing points and annuli. -/
def isRow : CellItem L W CI OI OO → Bool
  | edge _ _ | openOut _ _ | annulus _ _ => true
  | freeDisc _ | disc _ | closedIn _ _ | openIn _ _ => false

theorem detCount_eq (x : CellItem L W CI OI OO) :
    x.detCount = (isPiece x).toNat - (isRow x).toNat := by
  cases x <;> rfl

end Items

/-- Two lists that differ by the exchange of neighbours. -/
theorem exists_exchange {α : Type*} (A B : List α) (x y : α) :
    ∃ σ : Fin (A ++ y :: x :: B).length ≃ Fin (A ++ x :: y :: B).length,
      (∀ k, (A ++ x :: y :: B).get (σ k) = (A ++ y :: x :: B).get k) ∧
        ∀ h : (A ++ x :: y :: B).length = (A ++ y :: x :: B).length,
          Equiv.Perm.sign (σ.trans (finCongr h)) = -1 := by
  have hl : (A ++ y :: x :: B).length = (A ++ x :: y :: B).length := by simp
  have h0 : A.length < (A ++ x :: y :: B).length := by simp
  have h1 : A.length + 1 < (A ++ x :: y :: B).length := by simp
  refine ⟨(finCongr hl).trans (Equiv.swap ⟨A.length, h0⟩ ⟨A.length + 1, h1⟩), fun k => ?_,
    fun h => ?_⟩
  · obtain ⟨k, hk⟩ := k
    rw [Equiv.trans_apply, finCongr_apply, Fin.cast_mk, Equiv.swap_apply_def]
    simp only [Fin.mk.injEq]
    split_ifs with h h'
    · subst h
      simp
    · subst h'
      simp
    · simp only [List.get_eq_getElem, List.getElem_append]
      split_ifs with h''
      · rfl
      · obtain ⟨j, rfl⟩ : ∃ j, k = A.length + (j + 2) := ⟨k - A.length - 2, by omega⟩
        simp
  · have : ((finCongr hl).trans (Equiv.swap ⟨A.length, h0⟩ ⟨A.length + 1, h1⟩)).trans
        (finCongr h) = Equiv.swap ⟨A.length, by simp⟩ ⟨A.length + 1, by simp⟩ := by
      ext k
      simp only [Equiv.trans_apply, finCongr_apply, Equiv.swap_apply_def, Fin.ext_iff, Fin.val_cast]
      split_ifs <;> rfl
    rw [this]
    exact Equiv.Perm.sign_swap fun h => by simp at h

/-- The exchange of neighbours in a list, after the removal of some members. -/
theorem exists_exchange_filter {α : Type*} (c : α → Bool) (A B : List α) (x y : α) :
    ∃ σ : Fin ((A ++ y :: x :: B).filter c).length ≃ Fin ((A ++ x :: y :: B).filter c).length,
      (∀ k, ((A ++ x :: y :: B).filter c).get (σ k) = ((A ++ y :: x :: B).filter c).get k) ∧
        ∀ h : ((A ++ x :: y :: B).filter c).length = ((A ++ y :: x :: B).filter c).length,
          Equiv.Perm.sign (σ.trans (finCongr h)) = (-1) ^ ((c x).toNat * (c y).toNat) := by
  by_cases hc : c x = true ∧ c y = true
  · have h₁ : (A ++ x :: y :: B).filter c = A.filter c ++ x :: y :: B.filter c := by
      simp [hc.1, hc.2]
    have h₂ : (A ++ y :: x :: B).filter c = A.filter c ++ y :: x :: B.filter c := by
      simp [hc.1, hc.2]
    rw [h₁, h₂, hc.1, hc.2]
    obtain ⟨σ, hσ, hs⟩ := exists_exchange (A.filter c) (B.filter c) x y
    exact ⟨σ, hσ, fun h => (hs h).trans (by simp)⟩
  · have h : (A ++ x :: y :: B).filter c = (A ++ y :: x :: B).filter c := by
      rcases hx : c x <;> rcases hy : c y <;> simp_all
    have h' : (c x).toNat * (c y).toNat = 0 := by
      rcases hx : c x <;> rcases hy : c y <;> simp_all
    rw [h, h']
    exact ⟨.refl _, fun _ => rfl, fun _ => by simp⟩

/-- The members of a list that remain after removing some correspond to those of its image. -/
theorem exists_map_filter {α β : Type*} (e : α → β) {c : α → Bool} {c' : β → Bool}
    (h : ∀ i, c' (e i) = c i) (T : List α) :
    ∃ σ : Fin (T.filter c).length ≃ Fin ((T.map e).filter c').length,
      (∀ k, ((T.map e).filter c').get (σ k) = e ((T.filter c).get k)) ∧
        ∀ h : ((T.map e).filter c').length = (T.filter c).length,
          Equiv.Perm.sign (σ.trans (finCongr h)) = 1 := by
  obtain rfl : c = c' ∘ e := funext fun i => (h i).symm
  rw [List.filter_map]
  refine ⟨finCongr (by simp), fun k => by simp, fun h => ?_⟩
  rw [show (finCongr _).trans (finCongr h) = Equiv.refl _ from rfl]
  exact Equiv.Perm.sign_refl

variable {L : Type*} {W CI OI OO : Type} {l : List (CellItem L W CI OI OO)}

/-- The pieces `P` and the points `pt` are of the kinds that the items of `l` ask for: discs at discs,
annuli at annuli, and points at nodes and outgoing boundaries alone.  Which points these are, and
whether an item has one or two, is left open: orientations exist without it.  That `P` and `pt` make
up the surface of `l` is `IsSlotModel`. -/
structure IsModel (l : List (CellItem L W CI OI OO)) (P : Fin l.length → Set ℂ)
    (pt : Fin l.length → Option ((Σ i, P i) × Option (Σ i, P i))) : Prop extends IsPieces P pt where
  isPiece_iff : ∀ i, isPiece (l.get i) ↔ P i ≠ ∅
  isRow_iff : ∀ i, isRow (l.get i) ↔ pt i ≠ none ∨ P i = Ring

namespace IsModel

variable {P : Fin l.length → Set ℂ} {pt : Fin l.length → Option ((Σ i, P i) × Option (Σ i, P i))}
  (h : IsModel l P pt)
include h

theorem isOrder {T : List (Fin l.length)} (hT : T.Nodup) (hT' : ∀ i, i ∈ T) :
    IsOrder Sigma.fst pt (winding P) (T.filter fun i => isPiece (l.get i)).get
      (T.filter fun i => isRow (l.get i)).get where
  injective_left := List.nodup_iff_injective_get.1 (hT.filter _)
  range_left := by
    ext i
    rw [range_list_get, mem_ofPred_eq, List.mem_filter, h.isPiece_iff, ← nonempty_iff_ne_empty]
    exact ⟨fun ⟨_, x, hx⟩ => ⟨⟨i, x, hx⟩, rfl⟩, fun ⟨x, hx⟩ => ⟨hT' i, x.2, hx ▸ x.2.2⟩⟩
  injective_right := List.nodup_iff_injective_get.1 (hT.filter _)
  range_right := by
    ext i
    rw [range_list_get, mem_ofPred_eq, List.mem_filter, h.isRow_iff, mem_ofPred_eq, winding_ne_zero]
    exact and_iff_right (hT' i)

variable {r : (Σ i, P i) → (Σ i, P i) → Prop} {A : Set (Quot r)} (hQ : IsNodalQuotient pt r A)

/-- The orientation of the surface that an order `T` of the items gives. -/
def orientation {T : List (Fin l.length)} (hT : T.Nodup) (hT' : ∀ i, i ∈ T) :
    StatementNotions.OpenModuli.Orientation (relCoboundary A) :=
  hQ.orientation h.isNodalData (h.isOrder hT hT')

theorem orientation_exchange {T T' : List (Fin l.length)} {x y : Fin l.length}
    (hT : (T ++ x :: y :: T').Nodup) (hT' : ∀ i, i ∈ T ++ x :: y :: T')
    (hS : (T ++ y :: x :: T').Nodup) (hS' : ∀ i, i ∈ T ++ y :: x :: T') :
    (h.orientation hQ hT hT').toLine =
      (((-1) ^ ((isPiece (l.get x)).toNat * (isPiece (l.get y)).toNat +
        (isRow (l.get x)).toNat * (isRow (l.get y)).toNat) : ℤˣ) : ℤ) •
        (h.orientation hQ hS hS').toLine := by
  obtain ⟨σ₀, h₀, hs₀⟩ := exists_exchange_filter (fun i => isPiece (l.get i)) T T' x y
  obtain ⟨σ₁, h₁, hs₁⟩ := exists_exchange_filter (fun i => isRow (l.get i)) T T' x y
  have hl := fun c : Fin l.length → Bool =>
    (((List.Perm.swap y x T').append_left T).filter c).length_eq
  rw [orientation, hQ.orientation_perm h.isNodalData (h.isOrder hT hT') (h.isOrder hS hS') σ₀ σ₁
    (hl _) (hl _) h₀ h₁, hs₀, hs₁, pow_add]
  rfl

/-- Isomorphic surfaces: the items correspond by `e`, and `s` says which nodes are reversed. -/
theorem orientation_map {l' : List (CellItem L W CI OI OO)} {P' : Fin l'.length → Set ℂ}
    {pt' : Fin l'.length → Option ((Σ i, P' i) × Option (Σ i, P' i))} (h' : IsModel l' P' pt')
    {r' : (Σ i, P' i) → (Σ i, P' i) → Prop} {A' : Set (Quot r')} (hQ' : IsNodalQuotient pt' r' A')
    {f : C(Quot r, Quot r')} {hf : MapsTo f A A'} (hq : (relRestrict f hf).IsQuis)
    (F : C(Σ i, P i, Σ i, P' i)) (hF : ∀ x, f (Quot.mk r x) = Quot.mk r' (F x))
    (e : Fin l.length ≃ Fin l'.length) (s : Fin l.length → ℤˣ) (hfst : ∀ x, (F x).1 = e x.1)
    (hpiece : ∀ i, isPiece (l'.get (e i)) = isPiece (l.get i))
    (hrow : ∀ i, isRow (l'.get (e i)) = isRow (l.get i))
    (hpt : ∀ i, pt i = none ↔ pt' (e i) = none)
    (hjump : ∀ i g, jump (pt i) (g ∘ F) = s i * jump (pt' (e i)) g)
    (hs : ∀ i, pt i = none → s i = 1) (hring : ∀ i, P' (e i) = Ring ↔ P i = Ring)
    (hF' : ∀ x, P x.1 = Ring → ((F x).2 : ℂ) = x.2) {T : List (Fin l.length)} (hT : T.Nodup)
    (hT' : ∀ i, i ∈ T) (hS : (T.map e).Nodup) (hS' : ∀ i, i ∈ T.map e) :
    ((h'.orientation hQ' hS hS').map hq).toLine =
      ((∏ i, s i : ℤˣ) : ℤ) • (h.orientation hQ hT hT').toLine := by
  classical
  obtain ⟨σ₀, h₀, hs₀⟩ := exists_map_filter (c := fun i => isPiece (l.get i))
    (c' := fun i => isPiece (l'.get i)) e hpiece T
  obtain ⟨σ₁, h₁, hs₁⟩ := exists_map_filter (c := fun i => isRow (l.get i))
    (c' := fun i => isRow (l'.get i)) e hrow T
  have hO := h.isOrder hT hT'
  have hO' := h'.isOrder hS hS'
  have hO₂ : IsOrder Sigma.fst pt' (winding P') (e ∘ (T.filter fun i => isPiece (l.get i)).get)
      (e ∘ (T.filter fun i => isRow (l.get i)).get) :=
    { injective_left := e.injective.comp hO.injective_left
      range_left := by
        rw [← hO'.range_left, ← σ₀.surjective.range_comp]
        exact congrArg range (funext fun k => (h₀ k).symm)
      injective_right := e.injective.comp hO.injective_right
      range_right := by
        rw [← hO'.range_right, ← σ₁.surjective.range_comp]
        exact congrArg range (funext fun k => (h₁ k).symm) }
  have hl₀ := Fin.equiv_iff_eq.1 ⟨σ₀.symm⟩
  have hl₁ := Fin.equiv_iff_eq.1 ⟨σ₁.symm⟩
  have key : h'.orientation hQ' hS hS' = hQ'.orientation h'.isNodalData hO₂ :=
    Orientation.toLine_injective (by
      rw [orientation, hQ'.orientation_perm h'.isNodalData hO' hO₂ σ₀ σ₁ hl₀ hl₁ h₀ h₁, hs₀, hs₁]
      simp)
  have hw : ∀ i {x y : Σ i, P i} (p : Path x y),
      (winding P' (e i)).1 _ _ (p.map F.continuous) = s i * (winding P i).1 _ _ p := fun i x y p => by
    by_cases hi : P i = Ring
    · have hi' := (hring i).2 hi
      have hpi : pt i = none := by
        by_contra hp
        exact notMem_empty _ ((h.eq_empty i hp).le (hi.ge (show (1 : ℂ) ∈ Ring by norm_num)))
      rw [hs i hpi, winding, winding, dif_pos hi, dif_pos hi', Units.val_one, one_mul]
      refine VanKampen.congr_of_forall_eq ringCocycle.1 _ _ fun t => ?_
      change toRing (e i) hi' (F (p t)) = toRing i hi (p t)
      by_cases ht : (p t).1 = i
      · refine Subtype.ext ?_
        rw [coe_toRing hi ht, coe_toRing hi' ((hfst _).trans (congrArg e ht)), hF' _ (ht ▸ hi)]
      · rw [toRing_of_ne hi ht, toRing_of_ne hi' fun h => ht (e.injective ((hfst _).symm.trans h))]
    · rw [winding, winding, dif_neg hi, dif_neg fun h => hi ((hring i).1 h)]
      exact (mul_zero _).symm
  have hp : ∏ a, s ((T.filter fun i => isRow (l.get i)).get a) = ∏ i, s i :=
    Fintype.prod_of_injective _ hO.injective_right _ _ (fun i hi => hs i (by_contra fun h =>
      hi (hO.range_right.ge (.inl h)))) fun _ => rfl
  rw [key, hQ.orientation_map h.isNodalData h'.isNodalData hQ' hq F hF e s hfst hpt hjump hw hO hO₂,
    hp]
  rfl

end IsModel

end Supplements
