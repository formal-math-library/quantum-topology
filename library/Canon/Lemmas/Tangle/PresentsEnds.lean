/-
The end points of a tangle and of its codes: their numbers agree, and a local change of a tangle
with a code has a code with the same numbers of end points.
-/
import Canon.Lemmas.Tangle.LocalChange
import Canon.Lemmas.Tangle.ExistsMarking

/-!
# End points of a code and of its tangle

A code `D : TangleB.RawPD a b` of the plane diagram of a tangle `T` lists the end points of `T` on
the bottom face and on the top face, each of them once, from left to right.  So `a` and `b` are
the numbers of end points of `T` on the two faces.  A local change of a tangle
(`TangleB.IsLocalChange`) does not move the end points, so that the changed tangle, which is in
generic position, has a code with the same numbers `a` and `b`.

## Main results

* `TangleB.RawPD.Presents.card_ends`: the numbers of bottom and top end points of a code are those
  of the tangle.
* `TangleB.IsLocalChange.endPoint_eq`: a local change keeps the end points.
* `TangleB.IsLocalChange.exists_presents`, `TangleB.IsLocalChange.exists_presents'`: if one of two
  tangles that differ by a local change has a code in `TangleB.RawPD a b`, so has the other.
-/

open Set

namespace TangleB

variable {k l a b : ℕ}

/-- Points `q 0, …, q (n - 1)` with increasing first coordinates, all of them end points of the
tangle `T` at the height `z`, among which every end point at that height occurs: the tangle has
`n` end points at the height `z`. -/
theorem card_endPoint_eq_of_strictMono (T : TangleB k l) {n : ℕ} {z : ℝ} {q : Fin n → ℝ × ℝ × ℝ}
    (hq : ∀ i, ∃ e : Fin k × Bool, q i = T.endPoint e ∧ (T.endPoint e).2.2 = z)
    (hmono : StrictMono fun i => (q i).1)
    (hsurj : ∀ e, (T.endPoint e).2.2 = z → ∃ i, q i = T.endPoint e) :
    Nat.card {e : Fin k × Bool // (T.endPoint e).2.2 = z} = n := by
  choose e he using hq
  have hbij : Function.Bijective
      fun i => (⟨e i, (he i).2⟩ : {e : Fin k × Bool // (T.endPoint e).2.2 = z}) := by
    refine ⟨fun i j hij => hmono.injective ?_, fun e' => ?_⟩
    · have hij' : e i = e j := congrArg Subtype.val hij
      show (q i).1 = (q j).1
      rw [(he i).1, (he j).1, hij']
    · obtain ⟨i, hi⟩ := hsurj e'.1 e'.2
      exact ⟨i, Subtype.ext (T.endPoint_injective ((he i).1.symm.trans hi))⟩
  rw [← Nat.card_eq_of_bijective _ hbij, Nat.card_fin]

/-- The numbers of bottom and of top end points of a code of the plane diagram of a tangle are
the numbers of end points of the tangle on the bottom face and on the top face. -/
theorem RawPD.Presents.card_ends {T : TangleB k l} {D : RawPD a b} {o : D.Orientation}
    (h : D.Presents o T) :
    Nat.card {e : Fin k × Bool // (T.endPoint e).2.2 = 0} = a ∧
      Nat.card {e : Fin k × Bool // (T.endPoint e).2.2 = T.height} = b := by
  obtain ⟨-, comp, par, -, -, -, -, -, -, hbot, hbotMono, hbotSurj, htop, htopMono, htopSurj, -, -⟩ :=
    h
  refine ⟨T.card_endPoint_eq_of_strictMono (fun i => ?_) hbotMono hbotSurj,
    T.card_endPoint_eq_of_strictMono (fun i => ?_) htopMono htopSurj⟩
  · obtain ⟨e, hc, hp, -, hz⟩ := hbot i
    exact ⟨e, by rw [hc, hp]; rfl, hz⟩
  · obtain ⟨e, hc, hp, -, hz⟩ := htop i
    exact ⟨e, by rw [hc, hp]; rfl, hz⟩

/-- A local change of a tangle keeps its end points: the windows of the arcs lie between their
end points. -/
theorem IsLocalChange.endPoint_eq {T T' : TangleB k l} {r : ℕ} {x : Fin r → Fin k ⊕ Fin l}
    {lo hi : Fin r → ℝ} (h : IsLocalChange T T' x lo hi) (e : Fin k × Bool) :
    T'.endPoint e = T.endPoint e := by
  have hmem : (if e.2 then (1 : ℝ) else 0) ∈ familyDomain (Sum.inl e.1 : Fin k ⊕ Fin l) := by
    show (if e.2 then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1
    split_ifs
    · exact ⟨zero_le_one, le_rfl⟩
    · exact ⟨le_rfl, zero_le_one⟩
  refine h.curve_eq (Sum.inl e.1) _ hmem fun j hj hw => ?_
  obtain ⟨σ, hσ, hσe⟩ := hw
  have hj' := h.mem j
  rw [hj] at hj'
  have hσe' : σ = if e.2 then (1 : ℝ) else 0 := hσe
  have h0 : 0 < σ := hj'.1.trans hσ.1
  have h1 : σ < 1 := hσ.2.trans hj'.2
  split_ifs at hσe'
  · exact h1.ne hσe'
  · exact h0.ne' hσe'

/-- A local change of a tangle keeps the numbers of its end points on the bottom face and on the
top face. -/
theorem IsLocalChange.card_ends_eq {T T' : TangleB k l} {r : ℕ} {x : Fin r → Fin k ⊕ Fin l}
    {lo hi : Fin r → ℝ} (h : IsLocalChange T T' x lo hi) :
    Nat.card {e : Fin k × Bool // (T'.endPoint e).2.2 = 0} =
        Nat.card {e : Fin k × Bool // (T.endPoint e).2.2 = 0} ∧
      Nat.card {e : Fin k × Bool // (T'.endPoint e).2.2 = T'.height} =
        Nat.card {e : Fin k × Bool // (T.endPoint e).2.2 = T.height} := by
  have he : T'.endPoint = T.endPoint := funext h.endPoint_eq
  rw [he, h.height_eq]
  exact ⟨rfl, rfl⟩

/-- If a tangle has a code with `a` bottom and `b` top end points, then a local change of it has
a code with `a` bottom and `b` top end points. -/
theorem IsLocalChange.exists_presents {T T' : TangleB k l} {r : ℕ} {x : Fin r → Fin k ⊕ Fin l}
    {lo hi : Fin r → ℝ} (h : IsLocalChange T T' x lo hi) {D : RawPD a b} {o : D.Orientation}
    (hD : D.Presents o T) : ∃ (D' : RawPD a b) (o' : D'.Orientation), D'.Presents o' T' :=
  let ⟨D', o', comp, par, hm⟩ := exists_marking T' h.generic'
    (h.card_ends_eq.1.trans hD.card_ends.1) (h.card_ends_eq.2.trans hD.card_ends.2)
  ⟨D', o', h.generic', comp, par, hm⟩

/-- If a local change of a tangle has a code with `a` bottom and `b` top end points, then the
tangle has a code with `a` bottom and `b` top end points. -/
theorem IsLocalChange.exists_presents' {T T' : TangleB k l} {r : ℕ} {x : Fin r → Fin k ⊕ Fin l}
    {lo hi : Fin r → ℝ} (h : IsLocalChange T T' x lo hi) {D : RawPD a b} {o : D.Orientation}
    (hD : D.Presents o T') : ∃ (D' : RawPD a b) (o' : D'.Orientation), D'.Presents o' T :=
  let ⟨D', o', comp, par, hm⟩ := exists_marking T h.generic
    (h.card_ends_eq.1.symm.trans hD.card_ends.1) (h.card_ends_eq.2.symm.trans hD.card_ends.2)
  ⟨D', o', h.generic, comp, par, hm⟩

end TangleB
