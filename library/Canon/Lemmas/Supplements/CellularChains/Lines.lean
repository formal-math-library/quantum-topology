/-
The determinant lines of the surfaces of lists of items.
-/
import Canon.Lemmas.Supplements.CellularChains.Slots
import Canon.Lemmas.Supplements.LineSection

/-!
# The determinant lines of the surfaces of lists of items

An order of the items of a surface gives a generator of its determinant line.

## Main definitions

* `Supplements.IsSlotModel.generator`

## Main results

* `Supplements.IsSlotModel.generator_exchange`: the effect of an exchange of neighbours.
* `Supplements.IsSlotModel.pull_generator`: the effect of isomorphisms.
* `Supplements.IsSlotModel.eulerChar`: the Euler characteristic.
-/

open Set DetCohomology StatementNotions.OpenModuli ChainFactorization CellItem

universe u v

noncomputable section

namespace Supplements

section Signs

variable {S : Type u} [TopologicalSpace S] [T1Space S] {A : Set S} (K : Type v) [CommRing K] (d : ℤ)

theorem lineSection_eq_smul (hA : A.Finite)
    {o o' : StatementNotions.OpenModuli.Orientation (relCoboundary A)} {ε : ℤˣ}
    (h : o.toLine = (ε : ℤ) • o'.toLine) :
    lineSection K d hA o = (((ε ^ d : ℤˣ) : ℤ) : K) • lineSection K d hA o' := by
  obtain rfl | rfl := Int.units_eq_one_or ε
  · rw [show o = o' from Orientation.toLine_injective (by simpa using h)]
    simp
  · rw [show o = -o' from Orientation.toLine_injective (by simpa using h), lineSection_neg]
    rfl

end Signs

theorem countP_sub_countP {L : Type*} {W CI OI OO : Type} (l : List (CellItem L W CI OI OO)) :
    (l.countP isPiece : ℤ) - l.countP isRow = (l.map detCount).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, detCount_eq, ← ih, List.countP_cons, List.countP_cons]
    rcases isPiece x <;> rcases isRow x <;> simp <;> ring

namespace IsSlotModel

variable {L : Type*} {W CI OI OO : Type} {l : List (CellItem L W CI OI OO)}
  {P : Fin l.length → Set ℂ} {S : ℕ → (Σ i, P i) → Prop} (h : IsSlotModel l P S)
  [T1Space (Quot fun y z => ∃ a b, edge a b ∈ l ∧ S a y ∧ S b z)] (K : Type v) [CommRing K] (d : ℤ)

/-- The element of the determinant line of the surface that an order of the items gives. -/
def generator {T : List (Fin l.length)} (hT : T.Nodup ∧ ∀ i, i ∈ T) :
    surfaceLine K d {x | ∃ o a z, openOut o a ∈ l ∧ S a z ∧
      (Quot.mk fun y z => ∃ a b, edge a b ∈ l ∧ S a y ∧ S b z) z = x} :=
  lineSection K d h.isNodalQuotient.finite (h.isModel.orientation h.isNodalQuotient hT.1 hT.2)

theorem bijective_smul_generator {T : List (Fin l.length)} (hT : T.Nodup ∧ ∀ i, i ∈ T) :
    Function.Bijective fun r : K => r • h.generator K d hT :=
  bijective_smul_lineSection _ _ _ _

theorem generator_exchange {T T' : List (Fin l.length)} {x y : Fin l.length}
    (hT : (T ++ x :: y :: T').Nodup ∧ ∀ i, i ∈ T ++ x :: y :: T')
    (hU : (T ++ y :: x :: T').Nodup ∧ ∀ i, i ∈ T ++ y :: x :: T') :
    h.generator K d hT = (((((-1) ^ ((isPiece (l.get x)).toNat * (isPiece (l.get y)).toNat +
      (isRow (l.get x)).toNat * (isRow (l.get y)).toNat)) ^ d : ℤˣ) : ℤ) : K) •
        h.generator K d hU :=
  lineSection_eq_smul _ _ _ (h.isModel.orientation_exchange _ _ _ _ _)

theorem pull_generator {l' : List (CellItem L W CI OI OO)} {P' : Fin l'.length → Set ℂ}
    {S' : ℕ → (Σ i, P' i) → Prop} (h' : IsSlotModel l' P' S')
    [T1Space (Quot fun y z => ∃ a b, edge a b ∈ l' ∧ S' a y ∧ S' b z)] (σ : Equiv.Perm ℕ)
    (e : Fin l.length ≃ Fin l'.length) (he : ∀ i, Agrees ((l.get i).mapSlots σ) (l'.get (e i)))
    (F : C(Σ i, P i, Σ i, P' i)) (hfst : ∀ x, (F x).1 = e x.1)
    (hslot : ∀ {a x}, S a x → S' (σ a) (F x)) (hF' : ∀ x, P x.1 = Ring → ((F x).2 : ℂ) = x.2)
    {f : C(Quot fun y z => ∃ a b, edge a b ∈ l ∧ S a y ∧ S b z,
      Quot fun y z => ∃ a b, edge a b ∈ l' ∧ S' a y ∧ S' b z)}
    {hm : MapsTo f {x | ∃ o a z, openOut o a ∈ l ∧ S a z ∧ Quot.mk _ z = x}
      {x | ∃ o a z, openOut o a ∈ l' ∧ S' a z ∧ Quot.mk _ z = x}} (hf : IsLineIso f hm)
    (hq : (relRestrict f hm).IsQuis) (hF : ∀ x, f (Quot.mk _ x) = Quot.mk _ (F x))
    {T : List (Fin l.length)} (hT : T.Nodup ∧ ∀ i, i ∈ T)
    (hU : (T.map e).Nodup ∧ ∀ i, i ∈ T.map e) :
    surfaceLine.pull f hm hf (h'.generator K d hU) =
      ((((∏ i, flipSign ((l.get i).mapSlots σ) (l'.get (e i))) ^ d : ℤˣ) : ℤ) : K) •
        h.generator K d hT := by
  rw [generator, pull_lineSection K d h.isNodalQuotient.finite _ hf hq]
  exact lineSection_eq_smul _ _ _
    (h.orientation_map h' σ e he F hfst hslot hF' hq hF hT.1 hT.2 hU.1 hU.2)

include h in
/-- The Euler characteristic of the surface relative to its outgoing points. -/
theorem eulerChar : (Module.finrank ℤ (AlgebraicTopology.relativeCohomology ℤ
      (Quot fun y z => ∃ a b, edge a b ∈ l ∧ S a y ∧ S b z) ℤ ∅ 0) -
    Module.finrank ℤ (AlgebraicTopology.relativeCohomology ℤ
      (Quot fun y z => ∃ a b, edge a b ∈ l ∧ S a y ∧ S b z) ℤ ∅ 1) -
    {x | ∃ o a z, openOut o a ∈ l ∧ S a z ∧
      (Quot.mk fun y z => ∃ a b, edge a b ∈ l ∧ S a y ∧ S b z) z = x}.ncard : ℤ) =
      (l.map detCount).sum := by
  obtain ⟨χ, h₁, h₂⟩ := h.isNodalQuotient.exists_inverse_restrict
  have hO := h.isModel.isOrder (List.nodup_finRange l.length) fun i => List.mem_finRange i
  rw [eulerChar_of_finite h.isNodalQuotient.finite
    ((h.isModel.isNodalData.res hO).push (isQuis_of_inverse h₂ h₁))]
  change ((((List.finRange l.length).filter fun i => isPiece (l.get i)).length : ℕ) : ℤ) -
    (((List.finRange l.length).filter fun i => isRow (l.get i)).length : ℕ) = _
  have hc : ∀ c : CellItem L W CI OI OO → Bool,
      ((List.finRange l.length).filter fun i => c (l.get i)).length = l.countP c := fun c => by
    conv_rhs => rw [← List.map_get_finRange l]
    rw [List.countP_map, List.countP_eq_length_filter]
    rfl
  rw [hc, hc]
  exact countP_sub_countP l

end IsSlotModel

end Supplements
