/-
A pairing of the end points without crossings is the pairing of a planar tangle code.
-/
import Canon.Lemmas.Tangle.FlowPlanar
import Canon.Lemmas.Tangle.CutOpenFaces
import Canon.Lemmas.Tangle.PlanarResolve
import Canon.Lemmas.TemperleyLieb.Ops

/-!
# Pairings without crossings are planar

A tangle code without crossings is a pairing `τ` of its end points.  If no two pairs of `τ`
interlace along the boundary of the strip (`TemperleyLiebB.IsDiagram τ`), the code is planar
(`TangleB.RawPD.isPlanar_of_isDiagram`, `TangleB.PD.isPlanar_of_isDiagram`): its arcs can be drawn
in the strip.  In particular the curves of a resolution of a planar code form a planar code
(`TangleB.PD.isPlanar_partner`).

The proof uses the criterion by face potentials
(`TangleB.RawPD.isPlanar_of_forall_isFacePotential`). For a flow `z` the potential of an end point
is the sum of `z` over the end points up to it along the boundary; the values of `z` over the end
points strictly between the two ends of an arc add up to zero, because the arcs that start there end
there.
-/

open TemperleyLiebB

namespace TangleB

variable {a b : ℕ}

/-- The place of an end point on the boundary is smaller than the number of end points. -/
theorem boundaryPos_lt (p : Fin a ⊕ Fin b) : boundaryPos p < a + b := by
  rw [← RawPD.val_boundaryEquiv]
  exact (RawPD.boundaryEquiv a b p).isLt

/-- The sum over the end points in a range of places of a function that changes sign along the
arcs of a pairing without crossings vanishes if the range lies strictly between the two ends of
an arc: the arcs that start in the range end in it. -/
theorem sum_between_eq_zero {τ : Fin a ⊕ Fin b → Fin a ⊕ Fin b} (hτ : IsDiagram τ)
    {f : Fin a ⊕ Fin b → ℤ} (hf : ∀ q, f (τ q) = -f q) (p : Fin a ⊕ Fin b) :
    (∑ q, if boundaryPos p < boundaryPos q ∧ boundaryPos q < boundaryPos (τ p) then f q else 0)
      = 0 := by
  obtain ⟨hinv, hne, hni⟩ := hτ
  rw [← Finset.sum_filter]
  refine Finset.sum_involution (fun q _ => τ q) (fun q _ => ?_) (fun q _ _ => hne q)
    (fun q hq => ?_) (fun q _ => hinv q)
  · rw [hf q]
    exact add_neg_cancel _
  · rw [Finset.mem_filter] at hq ⊢
    obtain ⟨-, h1, h2⟩ := hq
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · by_contra hlt
      have hle : boundaryPos (τ q) ≤ boundaryPos p := not_lt.1 hlt
      have hne' : boundaryPos (τ q) ≠ boundaryPos p := fun e => by
        have e' : q = τ p := by rw [← hinv q, boundaryPos_injective e]
        rw [e'] at h2
        exact lt_irrefl _ h2
      exact hni (τ q) p (lt_of_le_of_ne hle hne') (by rw [hinv q]; exact h1)
        (by rw [hinv q]; exact h2)
    · by_contra hlt
      have hle : boundaryPos (τ p) ≤ boundaryPos (τ q) := not_lt.1 hlt
      have hne' : boundaryPos (τ p) ≠ boundaryPos (τ q) := fun e => by
        have e' : p = q := by rw [← hinv p, boundaryPos_injective e, hinv]
        rw [e'] at h1
        exact lt_irrefl _ h1
      exact hni p q h1 h2 (lt_of_le_of_ne hle hne')

namespace RawPD

/-- **A tangle code without crossings whose arcs do not cross is planar.** -/
theorem isPlanar_of_isDiagram (R : RawPD a b) [IsEmpty R.Crossing]
    {τ : Fin a ⊕ Fin b → Fin a ⊕ Fin b} (hτ : IsDiagram τ)
    (hR : ∀ p, R.edge (Sum.inr p) = Sum.inr (τ p)) : R.IsPlanar := by
  refine R.isPlanar_of_forall_isFacePotential fun z hz => ?_
  obtain ⟨hinv, hne, hni⟩ := id hτ
  -- the flow on the end points and its partial sums along the boundary
  let f : Fin a ⊕ Fin b → ℤ := fun q => z (Sum.inr q)
  have hf : ∀ q, f (τ q) = -f q := fun q => by
    have := hz.1 (Sum.inr q)
    rwa [hR] at this
  let P : ℕ → ℤ := fun k => ∑ q, if boundaryPos q < k then f q else 0
  have hP0 : P 0 = 0 := Finset.sum_eq_zero fun q _ => by simp
  have hPN : P (a + b) = 0 := by
    have h1 : P (a + b) = ∑ q, f q :=
      Finset.sum_congr rfl fun q _ => if_pos (boundaryPos_lt q)
    have h2 : ∑ q, f q = ∑ q, f (τ q) :=
      (Equiv.sum_comp (Function.Involutive.toPerm τ hinv) f).symm
    have h3 : ∑ q, f (τ q) = -∑ q, f q := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun q _ => hf q
    rw [h1]
    omega
  -- the difference of two partial sums
  have hdiff : ∀ m n : ℕ, m ≤ n →
      P n - P m = ∑ q, if m ≤ boundaryPos q ∧ boundaryPos q < n then f q else 0 := by
    intro m n hmn
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h1 : boundaryPos q < m
    · rw [if_pos h1, if_pos (lt_of_lt_of_le h1 hmn), if_neg (by omega), sub_self]
    · by_cases h2 : boundaryPos q < n
      · rw [if_pos h2, if_neg h1, if_pos ⟨by omega, h2⟩, sub_zero]
      · rw [if_neg h2, if_neg h1, if_neg (by omega), sub_zero]
  -- the sum over the end points from the place after `p` to the place of `τ p`
  have hupto : ∀ p, boundaryPos p < boundaryPos (τ p) →
      P (boundaryPos (τ p) + 1) - P (boundaryPos p + 1) = f (τ p) := by
    intro p hp
    rw [hdiff _ _ (by omega)]
    have h0 := sum_between_eq_zero hτ hf p
    have h1 : (∑ q, if boundaryPos p + 1 ≤ boundaryPos q ∧ boundaryPos q < boundaryPos (τ p) + 1
        then f q else 0) =
        (∑ q, if boundaryPos p < boundaryPos q ∧ boundaryPos q < boundaryPos (τ p) then f q
          else 0) + ∑ q, if q = τ p then f q else 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hq : q = τ p
      · subst hq
        rw [if_pos ⟨by omega, by omega⟩, if_neg (by omega), if_pos rfl, zero_add]
      · have hq' : boundaryPos q ≠ boundaryPos (τ p) := fun e => hq (boundaryPos_injective e)
        rw [if_neg hq, add_zero]
        by_cases h2 : boundaryPos p < boundaryPos q ∧ boundaryPos q < boundaryPos (τ p)
        · rw [if_pos h2, if_pos ⟨by omega, by omega⟩]
        · rw [if_neg h2, if_neg (by omega)]
    rw [h1, h0, zero_add, Finset.sum_ite_eq' Finset.univ (τ p) f, if_pos (Finset.mem_univ _)]
  -- the sum over the end points strictly before `τ p` and after `p`
  have hbefore : ∀ p, boundaryPos p < boundaryPos (τ p) →
      P (boundaryPos (τ p)) = P (boundaryPos p + 1) := by
    intro p hp
    have h := hdiff (boundaryPos p + 1) (boundaryPos (τ p)) (by omega)
    have h0 := sum_between_eq_zero hτ hf p
    have h1 : (∑ q, if boundaryPos p + 1 ≤ boundaryPos q ∧ boundaryPos q < boundaryPos (τ p)
        then f q else 0) =
        ∑ q, if boundaryPos p < boundaryPos q ∧ boundaryPos q < boundaryPos (τ p) then f q
          else 0 :=
      Finset.sum_congr rfl fun q _ => by
        by_cases h2 : boundaryPos p < boundaryPos q ∧ boundaryPos q < boundaryPos (τ p)
        · rw [if_pos h2, if_pos ⟨by omega, by omega⟩]
        · rw [if_neg h2, if_neg (by omega)]
    rw [h1, h0] at h
    omega
  -- one step along the boundary
  have hstep : ∀ q, P (boundaryPos q + 1) - P (boundaryPos q) = f q := by
    intro q
    rw [hdiff _ _ (Nat.le_succ _)]
    refine (Finset.sum_congr rfl fun q' _ => ?_).trans
      ((Finset.sum_ite_eq' Finset.univ q f).trans (if_pos (Finset.mem_univ _)))
    by_cases hq : q' = q
    · subst hq
      rw [if_pos ⟨le_rfl, Nat.lt_succ_self _⟩, if_pos rfl]
    · have hq' : boundaryPos q' ≠ boundaryPos q := fun e => hq (boundaryPos_injective e)
      rw [if_neg hq, if_neg (by omega)]
  have hcases : ∀ p, boundaryPos p < boundaryPos (τ p) ∨ boundaryPos (τ p) < boundaryPos p := by
    intro p
    rcases lt_trichotomy (boundaryPos p) (boundaryPos (τ p)) with h | h | h
    · exact Or.inl h
    · exact absurd (boundaryPos_injective h).symm (hne p)
    · exact Or.inr h
  -- the two properties of the potential, on the end points
  have hA : ∀ p, f p = P (boundaryPos p + 1) - P (boundaryPos (τ p) + 1) := by
    intro p
    rcases hcases p with h | h
    · have := hupto p h
      have := hf p
      omega
    · have := hupto (τ p) (by rw [hinv]; exact h)
      rw [hinv] at this
      omega
  have hB : ∀ p, P (boundaryPos (τ p)) = P (boundaryPos p + 1) := by
    intro p
    rcases hcases p with h | h
    · exact hbefore p h
    · have h2 := hupto (τ p) (by rw [hinv]; exact h)
      rw [hinv] at h2
      have h3 := hstep (τ p)
      have h4 := hf p
      omega
  -- the place of the end point before a given one about the outer vertex
  have hrot : ∀ q : Fin a ⊕ Fin b, P (boundaryPos ((boundaryEquiv a b).symm
      ((finRotate (a + b)).symm (boundaryEquiv a b q))) + 1) = P (boundaryPos q) := by
    intro q
    rw [← val_boundaryEquiv, Equiv.apply_symm_apply]
    rcases Nat.eq_zero_or_pos (boundaryPos q) with h0 | hpos
    · have e : boundaryEquiv a b q = ⟨0, by have := boundaryPos_lt q; omega⟩ :=
        Fin.ext ((val_boundaryEquiv q).trans h0)
      have hN : a + b - 1 + 1 = a + b := by have := boundaryPos_lt q; omega
      rw [e, finRotate_symm_apply_zero]
      show P (a + b - 1 + 1) = P (boundaryPos q)
      rw [h0, hP0, hN, hPN]
    · obtain ⟨k, hk⟩ : ∃ k, boundaryPos q = k + 1 := ⟨boundaryPos q - 1, by omega⟩
      have e : boundaryEquiv a b q = ⟨k + 1, by have := boundaryPos_lt q; omega⟩ :=
        Fin.ext ((val_boundaryEquiv q).trans hk)
      rw [e, finRotate_symm_apply_succ]
      show P (k + 1) = P (boundaryPos q)
      rw [hk]
  refine ⟨Sum.elim (fun _ => 0) fun p => (P (boundaryPos p + 1) : ℚ), ?_, ?_⟩
  · rintro (x | p)
    · exact isEmptyElim x.1
    · rw [hR, rotPerm_apply_inr]
      show ((P _ : ℤ) : ℚ) = ((P _ : ℤ) : ℚ)
      rw [hrot, hB]
  · rintro (x | p)
    · exact isEmptyElim x.1
    · rw [hR]
      show ((f p : ℤ) : ℚ) = ((P _ : ℤ) : ℚ) - ((P _ : ℤ) : ℚ)
      rw [hA p, Int.cast_sub]

end RawPD

namespace PD

/-- **A pairing of the end points without crossings is planar**: it is the pairing of a plane
tangle diagram without crossings. -/
theorem isPlanar_of_isDiagram {τ : Fin a ⊕ Fin b → Fin a ⊕ Fin b} (hτ : IsDiagram τ) :
    PD.IsPlanar (n := 0) (Sum.elim (fun x => x.1.elim0) fun p => Sum.inr (τ p)) := by
  let R : RawPD a b :=
    { numCrossings := 0
      edge := Sum.elim (fun x => x.1.elim0) fun p => Sum.inr (τ p)
      edge_edge := by
        rintro (x | p)
        · exact x.1.elim0
        · exact congrArg Sum.inr (hτ.1 p)
      edge_ne := by
        rintro (x | p)
        · exact x.1.elim0
        · exact fun h => hτ.2.1 p (Sum.inr_injective h)
      oddOver := fun c => c.elim0
      loops := 0 }
  have : IsEmpty R.Crossing := Fin.isEmpty
  exact R.isPlanar_iff.1 (R.isPlanar_of_isDiagram hτ fun _ => rfl)

/-- The curves of a resolution of a diagram code pair the end points without crossing each
other. -/
theorem partner_isDiagram (D : PD a b) (s : D.Crossing → Bool) : IsDiagram (D.partner s) :=
  D.isPlanar_toRaw.isDiagram_partner s

/-- The curves of a resolution of a diagram code pair its end points as a plane diagram without
crossings does. -/
theorem isPlanar_partner (D : PD a b) (s : D.Crossing → Bool) :
    PD.IsPlanar (n := 0) (Sum.elim (fun x => x.1.elim0) fun p => Sum.inr (D.partner s p)) :=
  isPlanar_of_isDiagram (D.partner_isDiagram s)

/-- The curve of a resolution through an end point ends at another end point, from which it leads
back. -/
theorem partner_partner (D : PD a b) (s : D.Crossing → Bool) (p : Fin a ⊕ Fin b) :
    D.partner s (D.partner s p) = p :=
  D.toRaw.partner_partner s p

/-- The curve of a resolution through an end point ends at another end point. -/
theorem partner_ne (D : PD a b) (s : D.Crossing → Bool) (p : Fin a ⊕ Fin b) :
    D.partner s p ≠ p :=
  D.toRaw.partner_ne s p

end PD

end TangleB
