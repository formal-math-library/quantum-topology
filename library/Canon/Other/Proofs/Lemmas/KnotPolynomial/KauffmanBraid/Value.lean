import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanBraid.BraidMove
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanBraid.Smoothing
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanBraid.Stabilisation
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanCircles
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.GroupTheory.Congruence.Hom

/-!
# Kauffman's invariant on closed braids

A regular invariant of the closed-up diagram of a word depends only on the braid that the word
spells and is unchanged by conjugation. A further strand and a stabilisation multiply it by known
factors, and the skein relation makes the two kink relations of the BMW algebra true of its
values.
-/

namespace Canon

open BraidGroup BraidWord UnorientedDiagram

variable {n : ℕ} {R : Type*} [CommRing R] {a : Rˣ} {z : R} {Φ : UnorientedDiagram → R}

namespace IsRegularInvariant

variable (hΦ : IsRegularInvariant a Φ)

include hΦ

theorem apply_closureDiagram_cancel (i : Fin (n - 1)) (b : Bool) (w : BraidWord n) :
    Φ (closureDiagram ((i, !b) :: (i, b) :: w)).toUnorientedDiagram =
      Φ w.closureDiagram.toUnorientedDiagram :=
  hΦ.regular _ _ (isPlanar_closureDiagram _) (isPlanar_closureDiagram _)
    (regularEquiv_of_isReidemeisterTwo (isReidemeisterTwo_cancel i b w))

theorem apply_closureDiagram_append_comm (u v : BraidWord n) :
    Φ (closureDiagram (u ++ v)).toUnorientedDiagram =
      Φ (closureDiagram (v ++ u)).toUnorientedDiagram := by
  induction u generalizing v with
  | nil => rw [List.nil_append, List.append_nil]
  | cons x u ih =>
    rw [List.cons_append, ← hΦ.eq_of_isIso (isIso_closureDiagram_rotate x (u ++ v)),
      List.append_assoc, ih (v ++ [x]), List.append_assoc, List.singleton_append]

/-- A change of the first letters that does not matter on top does not matter anywhere. -/
theorem apply_closureDiagram_congr {u v : BraidWord n}
    (h : ∀ w, Φ (closureDiagram (u ++ w)).toUnorientedDiagram =
      Φ (closureDiagram (v ++ w)).toUnorientedDiagram) (x y : BraidWord n) :
    Φ (closureDiagram (x ++ u ++ y)).toUnorientedDiagram =
      Φ (closureDiagram (x ++ v ++ y)).toUnorientedDiagram := by
  rw [List.append_assoc, hΦ.apply_closureDiagram_append_comm, List.append_assoc, h,
    ← List.append_assoc, ← hΦ.apply_closureDiagram_append_comm, List.append_assoc]

/-- A regular invariant of closed-up words is a function of the braid. -/
theorem exists_braidValue :
    ∃ T : BraidGroup n → R, ∀ w : BraidWord n,
      T (ofWord w) = Φ w.closureDiagram.toUnorientedDiagram := by
  let c : Con (FreeMonoid (Fin (n - 1) × Bool)) :=
    { r := fun u v => ∀ x y : BraidWord n,
        Φ (closureDiagram (x ++ u.toList ++ y)).toUnorientedDiagram =
          Φ (closureDiagram (x ++ v.toList ++ y)).toUnorientedDiagram
      iseqv := ⟨fun _ _ _ => rfl, fun h x y => (h x y).symm,
        fun h₁ h₂ x y => (h₁ x y).trans (h₂ x y)⟩
      mul' := fun {u v u' v'} h h' x y => by
        rw [FreeMonoid.toList_mul, FreeMonoid.toList_mul]
        have e₁ := h x (u'.toList ++ y)
        have e₂ := h' (x ++ v.toList) y
        simp only [List.append_assoc] at e₁ e₂ ⊢
        exact e₁.trans e₂ }
  let q : BraidWord n → c.Quotient := fun w => (FreeMonoid.ofList w : FreeMonoid _)
  have hq : ∀ u v, (∀ w, Φ (closureDiagram (u ++ w)).toUnorientedDiagram =
      Φ (closureDiagram (v ++ w)).toUnorientedDiagram) → q u = q v :=
    fun u v h => c.eq.2 (hΦ.apply_closureDiagram_congr h)
  have qmul : ∀ u v, q (u ++ v) = q u * q v := fun u v => rfl
  have cancel : ∀ i b, q [(i, !b)] * q [(i, b)] = 1 := fun i b => by
    rw [← qmul]
    exact hq _ [] fun w => hΦ.apply_closureDiagram_cancel i b w
  let g : Fin (n - 1) → c.Quotientˣ := fun i =>
    ⟨q [(i, true)], q [(i, false)], cancel i false, cancel i true⟩
  let F : BraidGroup n →* c.Quotientˣ := BraidGroup.lift g
    (fun i j h => Units.ext (hq [(i, true), (j, true)] [(j, true), (i, true)]
      fun w => hΦ.eq_of_isIso (isIso_closureDiagram_comm h true true w)))
    (fun i j h => Units.ext (hq [(i, true), (j, true), (i, true)] [(j, true), (i, true), (j, true)]
      fun w => hΦ.regular _ _ (isPlanar_closureDiagram _) (isPlanar_closureDiagram _)
        (regularEquiv_of_isReidemeisterThree (isReidemeisterThree_braid h w))))
  have hF : ∀ w, (F (ofWord w) : c.Quotient) = q w := fun w => by
    induction w with
    | nil => rw [ofWord_nil, map_one]; rfl
    | cons x w ih =>
      obtain ⟨i, b⟩ := x
      rw [ofWord_cons, map_mul, Units.val_mul, ih, show (i, b) :: w = [(i, b)] ++ w from rfl, qmul]
      cases b <;> simp [F, g]
  choose s hs using ofWord_surjective (n := n)
  refine ⟨fun β => Φ (s β).closureDiagram.toUnorientedDiagram, fun w => ?_⟩
  have h := c.eq.1
    ((hF _).symm.trans ((congrArg (fun β => (F β : c.Quotient)) (hs _)).trans (hF w)))
    [] []
  simpa using h

theorem apply_circle (h : Φ (circles 1) = 1) :
    Φ (closureDiagram ([] : BraidWord 1)).toUnorientedDiagram = 1 := by
  rw [← h]
  exact hΦ.eq_of_isIso ⟨rfl, Equiv.refl _, fun _ => false, fun x => x.1.elim0⟩

/-- A letter that joins a further strand to the others is worth the factor of its sign. -/
theorem apply_closureDiagram_stabilisation (w : BraidWord (n + 1)) (b : Bool) :
    Φ (closureDiagram ((Fin.last n, b) :: addStrand w)).toUnorientedDiagram =
      (if b then (a : R) else (↑a⁻¹ : R)) * Φ w.closureDiagram.toUnorientedDiagram := by
  rw [hΦ.curl _ _ _ _ _ (isPlanar_closureDiagram _) (isPlanar_closureDiagram _)
    (isKink_stabilisation w b) (isErasure_stabilisation w b)]
  cases b <;> simp [Nat.even_iff]

end IsRegularInvariant

namespace IsKauffmanLambda

variable (hΦ : IsKauffmanLambda a z Φ)

include hΦ

/-- A further strand multiplies the value by the factor of a circle. -/
theorem add_inv_mul_apply_addStrand (w : BraidWord (n + 1)) :
    ((a : R) + ↑a⁻¹) * Φ w.closureDiagram.toUnorientedDiagram =
      z * (Φ w.closureDiagram.toUnorientedDiagram +
        Φ (addStrand w).closureDiagram.toUnorientedDiagram) := by
  rw [← hΦ.eq_of_isIso (isIso_closureDiagram_addStrand w)]
  exact hΦ.add_inv_mul_apply_of_isKink (isPlanar_closureDiagram _) (isPlanar_closureDiagram _)
    (isKink_stabilisation w true) (isErasure_stabilisation w true)

/-- The skein relation at the first letter, with the cup-cap as the second smoothing. -/
theorem apply_skein_first {w : BraidWord n} (hw : IsFull w) (i : Fin (n - 1)) :
    Φ (closureDiagram ((i, true) :: w)).toUnorientedDiagram +
        Φ (closureDiagram ((i, false) :: w)).toUnorientedDiagram =
      z * (Φ w.closureDiagram.toUnorientedDiagram + Φ (hookDiagram i w)) := by
  rw [← hΦ.eq_of_isIso (isIso_smooth_first hw i),
    ← hΦ.eq_of_isIso (isIso_switchCrossing_first i w)]
  exact hΦ.skein _ (isPlanar_closureDiagram _) _

theorem apply_hookDiagram_cons {w : BraidWord n} (hw : IsFull w) (i : Fin (n - 1)) :
    Φ (hookDiagram i ((i, true) :: w)) = (↑a⁻¹ : R) * Φ (hookDiagram i w) := by
  rw [hΦ.eq_mul_smooth_of_isKink (isPlanar_hookDiagram _ _) (isKink_hookDiagram_cons i w),
    if_neg (by decide)]
  exact congrArg _ (hΦ.eq_of_isIso (isIso_hookDiagram_cons_smooth hw i))

theorem apply_hookDiagram_hook {w : BraidWord n} (hw : IsFull w) {i j : Fin (n - 1)}
    (hij : (i : ℕ) + 1 = j) :
    Φ (hookDiagram i ((j, true) :: (i, true) :: w)) +
        Φ (hookDiagram i ((j, true) :: (i, false) :: w)) =
      z * (Φ (hookDiagram i ((j, true) :: w)) + (a : R) * Φ (hookDiagram i w)) := by
  set D := hookDiagram i ((j, true) :: (i, true) :: w)
  have hD : D.IsPlanar := isPlanar_hookDiagram _ _
  have hk := isKink_smooth_hookDiagram hij w
  obtain ⟨E, g, he, hE, -, h₂⟩ := hk.exists_isErasure (IsPlanar.smooth hD _ _)
  have hiso : E.IsIso (hookDiagram i w) :=
    IsIso.of_addCircle (h₂.symm.trans ((isIso_smooth_smooth_hookDiagram hw i j).trans
      (isIso_hookDiagram_cons_addCircle hw i)))
  have hcurl : Φ (D.smooth (1 : Fin (w.length + 2)) true) = (a : R) * Φ (hookDiagram i w) := by
    rw [hΦ.curl _ E _ _ g (IsPlanar.smooth hD _ _) hE hk he, hΦ.eq_of_isIso hiso,
      if_pos (by decide)]
  rw [← hΦ.eq_of_isIso (isIso_hookDiagram_switchCrossing i j w), ← hcurl,
    ← hΦ.eq_of_isIso (isIso_smooth_hookDiagram hw i j)]
  exact hΦ.skein D hD _

/-- On the values of a regular invariant with the skein relation the cup-cap swallows a crossing
and, between two cup-caps, a neighbouring crossing. Here `S β` is `z` times the value with a
cup-cap of index `i` on top of `β`. -/
theorem braidValue_kink_hook (T : BraidGroup n → R)
    (hT : ∀ w : BraidWord n, T (ofWord w) = Φ w.closureDiagram.toUnorientedDiagram)
    (i : Fin (n - 1)) (β : BraidGroup n) :
    let S := fun γ => T (σ i * γ) + T ((σ i)⁻¹ * γ) - z * T γ
    S (σ i * β) = (↑a⁻¹ : R) * S β ∧
      ∀ j : Fin (n - 1), (i : ℕ) + 1 = j →
        S (σ j * σ i * β) + S (σ j * (σ i)⁻¹ * β) - z * S (σ j * β) = (a : R) * z * S β := by
  intro S
  obtain ⟨w, hw, rfl⟩ : ∃ w, IsFull w ∧ ofWord w = β := by
    obtain ⟨v, rfl⟩ := ofWord_surjective β
    refine ⟨v ++ (List.finRange (n - 1)).flatMap fun k => [(k, true), (k, false)], fun p => ?_, ?_⟩
    · obtain ⟨k, hk⟩ : ∃ k : Fin (n - 1), p = left k ∨ p = right k := by
        have hn : 0 < n - 1 := i.pos
        by_cases h : (p : ℕ) < n - 1
        · exact ⟨⟨p, h⟩, .inl rfl⟩
        · exact ⟨⟨n - 2, by omega⟩, .inr (Fin.ext (show (p : ℕ) = n - 2 + 1 by omega))⟩
      obtain ⟨c, hc⟩ := List.get_of_mem (a := (k, true)) (l := v ++
        (List.finRange (n - 1)).flatMap fun k => [(k, true), (k, false)]) (by simp)
      exact ⟨c, by unfold Touches; rwa [hc]⟩
    · have : ∀ l : List (Fin (n - 1)),
          ofWord (l.flatMap fun k => [(k, true), (k, false)]) = (1 : BraidGroup n) := fun l => by
        induction l with
        | nil => rfl
        | cons k l ih => simp [ih]
      rw [ofWord_append, this, mul_one]
  have hS : ∀ v, IsFull v → S (ofWord v) = z * Φ (hookDiagram i v) := fun v hv => by
    have h := hΦ.apply_skein_first hv i
    simp only [← hT, ofWord_cons, Bool.cond_true, Bool.cond_false] at h
    simp only [S]
    linear_combination h
  have step : ∀ (k : Fin (n - 1)) v, σ k * ofWord v = ofWord ((k, true) :: v) := fun k v => by
    simp
  refine ⟨?_, fun j hij => ?_⟩
  · rw [step, hS _ (hw.cons _), hS _ hw, hΦ.apply_hookDiagram_cons hw]
    ring
  · rw [mul_assoc, mul_assoc, step i, show (σ i)⁻¹ * ofWord w = ofWord ((i, false) :: w) by simp,
      step, step, step, hS _ ((hw.cons _).cons _), hS _ ((hw.cons _).cons _), hS _ (hw.cons _),
      hS _ hw]
    linear_combination z * hΦ.apply_hookDiagram_hook hw hij

end IsKauffmanLambda

end Canon
