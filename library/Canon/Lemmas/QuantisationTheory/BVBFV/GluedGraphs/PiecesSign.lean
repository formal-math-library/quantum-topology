/-
The sign of the factors of two pieces with the seam insertions in front.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossingItems

/-!
# The sign of two pieces

The signed sorting of the factors of two pieces, for an action that differs from the two actions
one after the other by a known sign, is that sign, an explicit one of degrees and parameters and
the signs of the pieces.  Signs of items and of parameters only see the order of the keys.

## Main results

* `QuantisationTheory.BVBFV.itemSign_map`: items renamed.
* `QuantisationTheory.BVBFV.dataSign_congr_key`: positions renamed in the same order.
* `QuantisationTheory.BVBFV.itemSign_mul_dataSign_pieces`: **two pieces.**

This file contains lemmas and auxiliary definitions only.
-/

open _root_.BVBFV

noncomputable section

namespace QuantisationTheory.BVBFV

variable {J J' : Type*} [DecidableEq J] [DecidableEq J']

/-- The position of a renamed item. -/
theorem idxOf_map_of_injective {f : J → J'} (hf : Function.Injective f) (l : List J) (z : J) :
    (l.map f).idxOf (f z) = l.idxOf z := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    by_cases h : x = z
    · simp [h]
    · rw [List.map_cons, List.idxOf_cons_ne _ (fun e => h (hf e)), List.idxOf_cons_ne _ h, ih]

/-- A factor with renamed items. -/
def renameItems (f : J → J') (x : ItemFactor J) : ItemFactor J' :=
  (x.1, x.2.map f)

/-- **Renaming the items** keeps the sign of sorting. -/
theorem itemSign_map (deg : J → ℤ) (deg' : J' → ℤ) {f : J → J'} (hf : Function.Injective f)
    (hdeg : ∀ z, deg' (f z) = deg z) (F : List (ItemFactor J)) (act : List J) :
    itemSign deg' (F.map (renameItems f)) (act.map f) = itemSign deg F act := by
  have e : factorsItems (F.map (renameItems f)) = (factorsItems F).map f := by
    simp [factorsItems, renameItems, List.flatMap_map, List.map_flatMap]
  simp [itemSign, keyed, e, idxOf_map_of_injective hf, hdeg, Function.comp_def]

omit [DecidableEq J] [DecidableEq J'] in
/-- **Positions renamed in the same order** keep the sign of the parameters. -/
theorem dataSign_congr_key (dim : ℤ) (φ : ℕ → ℕ) :
    ∀ ds : List (ℤ × Option (ℤ × ℕ)),
      (∀ p ∈ dataItems ds, ∀ r ∈ dataItems ds, (φ p.2 < φ r.2 ↔ p.2 < r.2)) →
      dataSign dim (ds.map fun d => (d.1, d.2.map fun p => (p.1, φ p.2))) = dataSign dim ds
  | [], _ => rfl
  | d :: ds, h => by
    have ih := dataSign_congr_key dim φ ds fun p hp r hr =>
      h p (by simp [dataItems_cons, hp]) r (by simp [dataItems_cons, hr])
    have hitems : dataItems (ds.map fun d => (d.1, d.2.map fun p => (p.1, φ p.2))) =
        (dataItems ds).map fun p => (p.1, φ p.2) := by
      simp only [dataItems, List.filterMap_map, List.map_filterMap]
      rfl
    rw [List.map_cons, dataSign, dataSign, ih, hitems]
    congr 2
    rcases hd : d.2 with _ | p
    · simp [degreeTotal, crossParity, Function.comp_def]
    · have hp : p ∈ dataItems (d :: ds) := by simp [dataItems_cons, hd]
      simp only [Option.map_some, Option.toList_some, degreeTotal, List.map_map,
        Function.comp_def, List.map_cons, List.map_nil, crossParity, List.filter_map]
      congr 4
      exact congrArg List.sum (congrArg (List.map Prod.fst) (List.filter_congr fun r hr => by
        simp [h r (by simp [dataItems_cons, hr]) p hp]))

/-- **Two pieces**: their parameters are moved through both integrals, of which the joint one has
`e` dimensions less. -/
theorem itemSign_mul_dataSign_pieces (deg : J → ℤ) {F₁ F₂ : List (ItemFactor J)}
    {act act₁ act₂ : List J} (U : ℤˣ) (dim e d₁ d₂ : ℤ) (h₁ : act₁.Perm (factorsItems F₁))
    (h₂ : act₂.Perm (factorsItems F₂)) (hnd : (factorsItems (F₁ ++ F₂)).Nodup)
    (hact : itemSign deg (F₁ ++ F₂) act = U * itemSign deg (F₁ ++ F₂) (act₁ ++ act₂))
    (hdim : dim + e = d₁ + d₂) :
    itemSign deg (F₁ ++ F₂) act * dataSign dim (factorsData (F₁ ++ F₂)) =
      (e * (degreeTotal (dataItems (factorsData F₁)) + degreeTotal (dataItems (factorsData F₂))) +
          (((factorsData F₁).map Prod.fst).sum * degreeTotal (dataItems (factorsData F₂)) +
            crossParity (dataItems (factorsData F₁)) (dataItems (factorsData F₂)) +
            d₂ * degreeTotal (dataItems (factorsData F₁)) +
            d₁ * degreeTotal (dataItems (factorsData F₂)))).negOnePow * U *
        ((itemSign deg F₁ act₁ * dataSign d₁ (factorsData F₁)) *
          (itemSign deg F₂ act₂ * dataSign d₂ (factorsData F₂))) := by
  have hd := dataSign_add_dim dim e (factorsData (F₁ ++ F₂))
  rw [hdim] at hd
  simp only [factorsData, List.map_append, dataSign_product, dataItems_append,
    degreeTotal_append] at hd ⊢
  rw [hact, itemSign_append deg h₁ h₂ hnd]
  set a := (e * (degreeTotal (dataItems (F₁.map Prod.fst)) +
    degreeTotal (dataItems (F₂.map Prod.fst)))).negOnePow
  have hx : dataSign dim (F₁.map Prod.fst ++ F₂.map Prod.fst) = a * (a *
      dataSign dim (F₁.map Prod.fst ++ F₂.map Prod.fst)) := by
    rw [← mul_assoc, Int.units_mul_self, one_mul]
  rw [hx, ← hd]
  simp only [a, Int.negOnePow_add]
  ac_rfl

end QuantisationTheory.BVBFV
