import Canon.Other.Proofs.Lemmas.Combinatorics.ThreeBlocks
import Canon.Skein.Spider.TemperleyLieb

/-!
# Matchings of a finite order are crossingless matchings

`Canon.ThreeBlocks.IsMatching f` says that the function `f` joins the points of a linear order in
pairs without crossings. `Spider.CrossinglessMatching n` collects such pairings of `n` points on a
line. On an order with `n` points the first are the second, once the points are numbered in order.

## Main results

* `Published3.Links.ThreeBlocks.matchingEquiv`: the correspondence, a bijection.
* `Published3.Links.ThreeBlocks.isMatching_iff`: on `n` numbered points.
-/

open Canon.ThreeBlocks Spider

namespace Published3.Links.ThreeBlocks

variable {α : Type*} [LinearOrder α] {n : ℕ}

/-- **Matchings of `n` points on a line are crossingless matchings**: the functions which satisfy
the one definition are the partner functions of the other. -/
theorem isMatching_iff (f : Fin n → Fin n) :
    IsMatching f ↔ ∃ m : CrossinglessMatching n, m.partner = f :=
  ⟨fun h => ⟨⟨f, h.involutive, h.ne, fun i j hij => h.noncrossing i j hij.1 hij.2.1 hij.2.2⟩, rfl⟩,
    fun ⟨m, hm⟩ => hm ▸ ⟨m.involutive, m.ne_self, fun i j h₁ h₂ h₃ =>
      m.noncrossing i j ⟨h₁, h₂, h₃⟩⟩⟩

/-- Matchings are carried along an isomorphism of orders. -/
theorem isMatching_conj {β : Type*} [LinearOrder β] (e : α ≃o β) {f : α → α} (h : IsMatching f) :
    IsMatching (e ∘ f ∘ e.symm) where
  involutive x := by simp [h.involutive (e.symm x)]
  ne x hx := h.ne (e.symm x) ((e.symm_apply_apply _).symm.trans (congrArg e.symm hx))
  noncrossing x y h₁ h₂ h₃ := h.noncrossing (e.symm x) (e.symm y) (e.symm.lt_iff_lt.2 h₁)
    (e.symm_apply_lt.2 h₂) (e.lt_iff_lt.1 h₃)

/-- The matchings of an order with `n` points are the crossingless matchings of `n` points: a
numbering of the points in order carries the one partner to the other. -/
def matchingEquiv (e : α ≃o Fin n) : {f : α → α // IsMatching f} ≃ CrossinglessMatching n where
  toFun f :=
    have h := isMatching_conj e f.2
    ⟨e ∘ f.1 ∘ e.symm, h.involutive, h.ne, fun i j hij => h.noncrossing i j hij.1 hij.2.1 hij.2.2⟩
  invFun m := ⟨e.symm ∘ m.partner ∘ e,
    isMatching_conj e.symm ((isMatching_iff m.partner).2 ⟨m, rfl⟩)⟩
  left_inv f := Subtype.ext (funext fun x => by simp)
  right_inv m := CrossinglessMatching.ext (funext fun i => by simp)

/-- The correspondence joins the numbers of the points that are joined. -/
theorem matchingEquiv_partner (e : α ≃o Fin n) (f : {f : α → α // IsMatching f}) (x : α) :
    (matchingEquiv e f).partner (e x) = e (f.1 x) :=
  congrArg (fun y => e (f.1 y)) (e.symm_apply_apply x)

end Published3.Links.ThreeBlocks
