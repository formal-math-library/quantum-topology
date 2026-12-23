/-
The colours admitted by the pure braids drawn in the category of framed tangles: a braid permutes
the colours of its strands as it permutes the strands, so a pure braid admits only equal colours
on its two lines.
-/
import Canon.Lemmas.Tangle.ColouredBraid
import Canon.Lemmas.Tangle.Coloured.Classes
import Canon.Lemmas.Tangle.Ribbon.FTBraid

/-!
# Colours of coloured braids

A class of framed tangles admits a list of colours on its lower line and a list on its upper line
when the strings of a member can be coloured accordingly (`TangleB.FramedHom.Admits`). The
crossing of the strands in the places `i` and `i + 1` exchanges the colours in these places; a
braid acting on the morphisms into the words of `n` letters permutes the colours by its
permutation; and a pure braid drawn on a word admits only equal colours below and above.

## Main results

* `TangleB.FT.braid_singleton`: the braiding of two one-letter words is the class of the crossing.
* `TangleB.FT.exists_admits_of_admits_braidAction`: the colours admitted after the action of a
  braid.
* `TangleB.FT.eq_of_admits_colouredBraid`: a pure braid admits only equal colours.
-/

open CategoryTheory MonoidalCategory

namespace TangleB

namespace FT

open RibbonCat

/-- The braid of two one-letter words is the class of the crossing of two strands. -/
theorem braid_singleton (p a b : Bool) :
    braid p [a] [b] = (FramedHom.crossing p a b : of [a] ⊗ of [b] ⟶ of [b] ⊗ of [a]) := by
  cases p
  · exact ((μ_comp_eq_comp_μ_iff _ _).1 (μ_comp_map_braid_false [a] [b])).symm.trans
      ((μ_comp_eq_comp_μ_iff _ _).1 (mapsToBraiding_crossing_false a b))
  · exact ((μ_comp_eq_comp_μ_iff _ _).1 (mapsToBraiding_braid_true [a] [b])).symm.trans
      ((μ_comp_eq_comp_μ_iff _ _).1 (mapsToBraiding_crossing_true a b))

/-- The crossing of two letters is the class of the crossing of two strands. -/
theorem cross_eq_crossing (p a b : Bool) :
    cross p a b = (FramedHom.crossing p a b : of [a] ⊗ of [b] ⟶ of [b] ⊗ of [a]) := by
  cases p
  · exact braid_singleton false a b
  · exact braid_singleton true a b

variable {S : Type*}

/-- The crossing of two letters admits two colours below and the same two colours, exchanged,
above. -/
theorem admits_cross_iff (p a b : Bool) {α β : List S} :
    FramedHom.Admits (v := [a, b]) (w := [b, a]) (cross p a b) α β ↔
      ∃ x y, α = [x, y] ∧ β = [y, x] := by
  rw [cross_eq_crossing]
  exact (FramedHom.isClassOf_mk _ _).admits_iff.trans (admits_crossing_iff p (!a) (!b))

variable [Nonempty S]

/-- The crossing of the strands in the places `i` and `i + 1` of a word exchanges the colours in
these places. -/
theorem getElem?_of_admits_crossAt (p : Bool) : ∀ (i : ℕ) (v : List Bool) (_ : i + 1 < v.length)
    {γ γ' : List S}, FramedHom.Admits (v := v) (w := swapAt i v) (crossAt p i v) γ γ' →
    ∀ j : ℕ, γ'[j]? = γ[swapNat i j]?
  | 0, a :: b :: v, _, γ, γ', h, j => by
    obtain ⟨α₁, α₂, β₁, β₂, rfl, rfl, h1, h2⟩ :=
      (FramedHom.stacking.admits_tensor_iff (u := [a, b]) (v := [b, a]) (cross p a b)
        (FramedHom.strands v)).1 h
    obtain ⟨x, y, rfl, rfl⟩ := (admits_cross_iff p a b).1 h1
    obtain ⟨rfl, -⟩ := (FramedHom.admits_strands_iff v).1 h2
    match j with
    | 0 => rfl
    | 1 => rfl
    | j + 2 => rfl
  | i + 1, a :: v, hi, γ, γ', h, j => by
    obtain ⟨α₁, α₂, β₁, β₂, rfl, rfl, h1, h2⟩ :=
      (FramedHom.stacking.admits_tensor_iff (FramedHom.strands [a])
        (show FramedHom v (swapAt i v) from crossAt p i v)).1 h
    obtain ⟨rfl, hl⟩ := (FramedHom.admits_strands_iff [a]).1 h1
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.1 hl
    have ih := getElem?_of_admits_crossAt p i v (by simpa using hi) h2
    match j with
    | 0 => rfl
    | j + 1 =>
      have h2' : swapNat (i + 1) (j + 1) = swapNat i j + 1 := by
        unfold swapNat
        split_ifs <;> omega
      rw [h2']
      exact ih j

/-- The permutation of the generator `σ i` exchanges `i` and `i + 1`. -/
theorem toPerm_σ {n : ℕ} (i : Fin (n - 1)) :
    Braid.BraidGroup.toPerm n (Braid.BraidGroup.σ i) = Braid.BraidGroup.adjSwap n i := by
  unfold Braid.BraidGroup.toPerm
  rw [Braid.BraidGroup.lift_σ]

/-- The exchange of `i` and `i + 1` on the numbers below `n`. -/
theorem val_adjSwap {n : ℕ} (i : Fin (n - 1)) (j : Fin n) :
    (Braid.BraidGroup.adjSwap n i j).val = swapNat i.val j.val := by
  have hi := i.2
  unfold swapNat Braid.BraidGroup.adjSwap
  rw [Equiv.swap_apply_def]
  split_ifs with h3 h4 h5 h6 h7 h8 <;> simp_all [Fin.ext_iff]

variable {u : FT} {n : ℕ}

/-- A braid permutes the colours as it permutes the strands: the colours admitted by a morphism
after the action of a braid `β` are colours admitted by the morphism, permuted by the
permutation of `β`. -/
theorem exists_admits_of_admits_braidAction (β : Braid.BraidGroup n) (x : WordHom u n)
    {α γ' : List S}
    (h : FramedHom.Admits (v := u) (w := (braidAction u n β x).1.1) (braidAction u n β x).2
      α γ') :
    ∃ γ, FramedHom.Admits (v := u) (w := x.1.1) x.2 α γ ∧
      ∀ j : Fin n, γ'[j.val]? = γ[((Braid.BraidGroup.toPerm n β)⁻¹ j).val]? := by
  have hβ : β ∈ Subgroup.closure (Set.range (Braid.BraidGroup.σ : Fin (n - 1) → _)) := by
    rw [Braid.BraidGroup.closure_range_σ]
    exact Subgroup.mem_top β
  induction hβ using Subgroup.closure_induction'' generalizing x γ' with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    have hi := i.2
    have h1 : braidAction u n (Braid.BraidGroup.σ i) x = crossHom true i.val x := by
      unfold braidAction
      rw [Braid.BraidGroup.lift_σ]
      rfl
    rw [h1] at h
    obtain ⟨γ, hγ, hc⟩ := (FramedHom.stacking.admits_comp_iff (u := u) (v := x.1.1)
      (w := swapAt i.val x.1.1) x.2 (crossAt true i.val x.1.1)).1 h
    refine ⟨γ, hγ, fun j => ?_⟩
    rw [toPerm_σ, show (Braid.BraidGroup.adjSwap n i)⁻¹ = Braid.BraidGroup.adjSwap n i from
      Equiv.swap_inv _ _, val_adjSwap]
    exact getElem?_of_admits_crossAt true i.val x.1.1 (by rw [x.1.2]; omega) hc j.val
  | inv_mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    have hi := i.2
    have h1 : braidAction u n (Braid.BraidGroup.σ i)⁻¹ x = crossHom false i.val x := by
      rw [map_inv]
      unfold braidAction
      rw [Braid.BraidGroup.lift_σ]
      rfl
    rw [h1] at h
    obtain ⟨γ, hγ, hc⟩ := (FramedHom.stacking.admits_comp_iff (u := u) (v := x.1.1)
      (w := swapAt i.val x.1.1) x.2 (crossAt false i.val x.1.1)).1 h
    refine ⟨γ, hγ, fun j => ?_⟩
    rw [map_inv, inv_inv, toPerm_σ, val_adjSwap]
    exact getElem?_of_admits_crossAt false i.val x.1.1 (by rw [x.1.2]; omega) hc j.val
  | one =>
    refine ⟨γ', ?_, fun j => ?_⟩
    · rw [map_one] at h
      exact h
    · rw [map_one, inv_one]
      rfl
  | mul a b _ _ iha ihb =>
    rw [map_mul] at h
    obtain ⟨γ₁, h1, e1⟩ := iha (braidAction u n b x) h
    obtain ⟨γ, h2, e2⟩ := ihb x h1
    refine ⟨γ, h2, fun j => ?_⟩
    rw [e1, e2, map_mul, mul_inv_rev]
    rfl

/-- An identity between two equal words admits only equal colours. -/
theorem eq_of_admits_eqToHom {v w : List Bool} (e : v = w) (e' : of v = of w) {α β : List S}
    (h : FramedHom.Admits (v := v) (w := w) (eqToHom e') α β) : α = β := by
  subst e
  exact ((FramedHom.admits_strands_iff v).1 h).1

/-- A pure braid drawn on a word admits only equal colours on its two lines: every strand ends
above the place where it starts. -/
theorem eq_of_admits_colouredBraid (v : List Bool) (h : v.length = n)
    (β : ↥(Braid.PureBraidGroup n)) {α γ : List S}
    (hα : FramedHom.Admits (v := v) (w := v) (colouredBraid v h β) α γ) : α = γ := by
  obtain ⟨γ', h1, h2⟩ := (FramedHom.stacking.admits_comp_iff (u := v)
    (v := (braidAction (of v) n β.1 ⟨⟨v, h⟩, 𝟙 (of v)⟩).1.1) (w := v)
    (braidAction (of v) n β.1 ⟨⟨v, h⟩, 𝟙 (of v)⟩).2 (eqToHom (congrArg
      (fun w : {v : List Bool // v.length = n} => of w.1)
      (fst_braidAction β ⟨⟨v, h⟩, 𝟙 (of v)⟩)))).1 hα
  have h3 : γ' = γ := eq_of_admits_eqToHom
    (congrArg Subtype.val (fst_braidAction β ⟨⟨v, h⟩, 𝟙 (of v)⟩)) _ h2
  subst h3
  obtain ⟨γ₀, h4, h5⟩ :=
    exists_admits_of_admits_braidAction β.1 ⟨⟨v, h⟩, 𝟙 (of v)⟩ h1
  obtain ⟨rfl, hl⟩ := (FramedHom.admits_strands_iff v).1 h4
  have hl' := (FramedHom.Admits.length_eq hα).2
  refine List.ext_getElem? fun j => ?_
  by_cases hj : j < n
  · have h6 := h5 ⟨j, hj⟩
    have h7 : Braid.BraidGroup.toPerm n β.1 = 1 := β.2
    rw [h7] at h6
    exact h6.symm
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

end FT

end TangleB
