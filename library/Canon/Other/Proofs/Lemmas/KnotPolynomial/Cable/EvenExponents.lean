import Canon.Other.Proofs.Lemmas.Knot.SublinkCable
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesExponents
import Canon.Other.Proofs.Lemmas.KnotPolynomial.GaussSum.EvenCableColouring

/-!
# Exponents of the bracket of a cable with evenly many parallels

When every component has an even number of parallels, perhaps none, the cable is shaded, the
parallels form pairs, and the exponents of its bracket are divisible by four.

## Main results

* `Canon.LinkDiagram.even_numComponents_cable`
* `Canon.LinkDiagram.four_dvd_numCrossings_add_stateCircles_cable`
-/

open Finset

namespace Canon.LinkDiagram

open QHolonomicity (slotPoint slotPoint_edge_symm)

variable {D : LinkDiagram} {j : D.Component → ℕ}

/-- A straight step at a crossing of a cable stays on the parallel. -/
theorem slotPoint_opposite (a : D.CableVisit j) (o : Bool) :
    (D.cable j).opposite ((slotPoint D j).symm (a, o)) = (slotPoint D j).symm (a, !o) := by
  obtain ⟨⟨e, b⟩, rfl⟩ := (D.cableVisitEquiv j).surjective a
  rw [slotPoint_symm_apply, slotPoint_symm_apply]
  show (_, _ + 2) = _
  cases b <;> cases o <;> cases h : D.isPositive e.1 <;> rfl

/-- A cable with evenly many parallels of each component has evenly many components. -/
theorem even_numComponents_cable (heven : ∀ i, Even (j i)) :
    Even (D.cable j).numComponents := by
  classical
  refine Even.add ?_ (Finset.even_sum _ fun i _ => heven i)
  have hswap : ∀ a : D.CableVisit j,
      (if (a.2.1 : ℕ) % 2 = 0 then (a.2.1 : ℕ) + 1 else a.2.1 - 1) < D.strandCopies j a.1 := by
    intro a
    have h1 := a.2.1.isLt
    have h2 : Even (D.strandCopies j a.1) := heven _
    rw [Nat.even_iff] at h2
    split_ifs <;> omega
  obtain ⟨τ, hτ⟩ : ∃ τ : D.CableVisit j → D.CableVisit j, ∀ a, (τ a).1 = a.1 ∧
      ((τ a).2.1 : ℕ) = (if (a.2.1 : ℕ) % 2 = 0 then (a.2.1 : ℕ) + 1 else a.2.1 - 1) ∧
      ((τ a).2.2 : ℕ) = a.2.2 :=
    ⟨fun a => ⟨a.1, ⟨_, hswap a⟩, a.2.2⟩, fun a => ⟨rfl, rfl, rfl⟩⟩
  have hττ : ∀ a, τ (τ a) = a := fun a =>
    D.cableVisit_ext j ((hτ _).1.trans (hτ a).1)
      (by rw [(hτ _).2.1, (hτ a).2.1]; split_ifs <;> omega) ((hτ _).2.2.trans (hτ a).2.2)
  have hk : ∀ a, ((D.cableSuccessor j a).2.1 : ℕ) = a.2.1 := fun a => by
    by_cases h : (a.2.2 : ℕ) + 1 < D.crossedCopies j a.1
    · rw [show D.cableSuccessor j a = _ from dif_pos h]
    · rw [show D.cableSuccessor j a = _ from dif_neg h]; rfl
  have hτs : ∀ a, τ (D.cableSuccessor j a) = D.cableSuccessor j (τ a) := fun a => by
    obtain ⟨g1, g2, g3⟩ := hτ (D.cableSuccessor j a)
    obtain ⟨h1, h2, h3⟩ := hτ a
    obtain ⟨v, k, p⟩ := a
    generalize τ ⟨v, k, p⟩ = b at h1 h2 h3 ⊢
    obtain ⟨w, k', p'⟩ := b
    obtain rfl : w = v := h1
    obtain rfl : p' = p := Fin.ext h3
    refine D.cableVisit_ext j ?_ (by rw [g2, hk, hk]; exact h2.symm) ?_
    all_goals
      first | rw [g1] | rw [g3]
      by_cases h : (p' : ℕ) + 1 < D.crossedCopies j w
      · rw [show D.cableSuccessor j ⟨w, k, p'⟩ = _ from dif_pos h,
          show D.cableSuccessor j ⟨w, k', p'⟩ = _ from dif_pos h]
      · rw [show D.cableSuccessor j ⟨w, k, p'⟩ = _ from dif_neg h,
          show D.cableSuccessor j ⟨w, k', p'⟩ = _ from dif_neg h]
  set par : Fin (D.cable j).numCrossings × Fin 4 → Bool :=
    fun x => decide (Odd ((slotPoint D j x).1.2.1 : ℕ)) with hpar
  set T : Fin (D.cable j).numCrossings × Fin 4 → Fin (D.cable j).numCrossings × Fin 4 :=
    fun x => (slotPoint D j).symm (τ (slotPoint D j x).1, (slotPoint D j x).2) with hT
  have hTp : ∀ x, par (T x) = !par x := fun x => by
    have h := (hτ (slotPoint D j x).1).2.1
    simp only [hpar, hT]
    erw [Equiv.apply_symm_apply]
    rw [← decide_not, decide_eq_decide, Nat.odd_iff, Nat.odd_iff, h]
    split_ifs <;> omega
  have hTT : ∀ x, T (T x) = x := fun x => by simp [hT, hττ]
  have hfix : ∀ x, par ((D.cable j).edge x) = par x ∧
      T ((D.cable j).edge x) = (D.cable j).edge (T x) := by
    intro x
    obtain ⟨⟨a, o⟩, rfl⟩ := (slotPoint D j).symm.surjective x
    cases o
    · obtain ⟨b, rfl⟩ := (D.cableSuccessor j).surjective a
      rw [← slotPoint_edge_symm D j b, UnorientedDiagram.edge_edge]
      refine ⟨?_, ?_⟩
      · rw [slotPoint_edge_symm D j b]
        simp only [hpar]
        erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        simp [hk]
      · rw [slotPoint_edge_symm D j b]
        simp only [hT, Equiv.apply_symm_apply]
        rw [hτs, ← slotPoint_edge_symm D j (τ b), UnorientedDiagram.edge_edge]
    · rw [slotPoint_edge_symm D j a]
      refine ⟨?_, ?_⟩
      · simp only [hpar]
        erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        simp [hk]
      · simp only [hT, Equiv.apply_symm_apply]
        rw [hτs, slotPoint_edge_symm]
  have hopp : ∀ x, par ((D.cable j).opposite x) = par x ∧
      T ((D.cable j).opposite x) = (D.cable j).opposite (T x) := fun x => by
    obtain ⟨⟨a, o⟩, rfl⟩ := (slotPoint D j).symm.surjective x
    rw [slotPoint_opposite]
    refine ⟨?_, ?_⟩
    · simp only [hpar]
      erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    · simp only [hT]
      erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rw [slotPoint_opposite]
  set r := generatedSetoid (D.cable j).edge (D.cable j).opposite with hr
  have hparR : ∀ x y, r x y → par x = par y := fun x y h => by
    induction h with
    | rel x y h => rcases h with rfl | rfl; exacts [(hfix x).1.symm, (hopp x).1.symm]
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hTR : ∀ x y, r x y → r (T x) (T y) := fun x y h => by
    induction h with
    | rel x y h =>
      rcases h with rfl | rfl
      exacts [.rel _ _ (Or.inl (hfix x).2.symm), .rel _ _ (Or.inr (hopp x).2.symm)]
    | refl x => exact .refl _
    | symm x y _ ih => exact .symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  let P : Quotient r → Bool := Quotient.lift par hparR
  let S : Quotient r → Quotient r := Quotient.map T hTR
  have hSS : ∀ q, S (S q) = q := fun q => by
    induction q using Quotient.inductionOn with | _ x => exact congrArg (Quotient.mk r) (hTT x)
  have hPS : ∀ q, P (S q) = !P q := fun q => by
    induction q using Quotient.inductionOn with | _ x => exact hTp x
  let e : {q : Quotient r // P q = false} ≃ {q : Quotient r // P q = true} :=
    { toFun := fun q => ⟨S q, by rw [hPS, q.2]; rfl⟩
      invFun := fun q => ⟨S q, by rw [hPS, q.2]; rfl⟩
      left_inv := fun q => Subtype.ext (hSS q)
      right_inv := fun q => Subtype.ext (hSS q) }
  rw [numClassesUnder_eq_card_quotient (D.cable j).edge_injective
      (D.cable j).opposite_involutive.injective, ← hr,
    ← Nat.card_congr (Equiv.sumCompl fun q => P q = false), Nat.card_sum,
    Nat.card_congr (Equiv.subtypeEquivRight fun q => (Bool.not_eq_false (P q)).to_iff :
      {q // ¬P q = false} ≃ {q // P q = true}), ← Nat.card_congr e]
  exact ⟨_, rfl⟩

/-- In a cable with evenly many parallels of each component `c + 2 s_A` is divisible by four. -/
theorem four_dvd_numCrossings_add_stateCircles_cable (heven : ∀ i, Even (j i)) :
    (4 : ℤ) ∣ (D.cable j).numCrossings + 2 * (D.cable j).stateCircles ∅ := by
  have h := (D.parityShading j heven).four_dvd_numCrossings_add_stateCircles_add_writhe
  have hw : (4 : ℤ) ∣ (D.cable j).writhe := by
    rw [writhe_cable_eq_sum]
    refine Finset.dvd_sum fun c _ => Dvd.dvd.mul_left ?_ _
    obtain ⟨a, ha⟩ := heven (D.componentAt (c, false))
    obtain ⟨b, hb⟩ := heven (D.componentAt (c, true))
    exact ⟨a * b, by push_cast [ha, hb]; ring⟩
  obtain ⟨μ, hμ⟩ := even_numComponents_cable heven
  rw [hμ] at h
  push_cast at h
  omega

end Canon.LinkDiagram
