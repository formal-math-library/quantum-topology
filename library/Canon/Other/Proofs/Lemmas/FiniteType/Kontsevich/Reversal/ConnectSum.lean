import Canon.Other.Proofs.FiniteType.ConnectSumAt
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.LinkRenormalized
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Reversal.ChordSpace

/-!
# Reversal and connected sum at a component

Reversal with signs carries the connected sum at a circle to the connected sum of the reversed
diagrams, the diagram on the circle being reversed when the component is. A series on the circle
that reversal fixes therefore acts equivariantly, and so do its powers and its inverse.

## Main results

* `Canon.FiniteType.ChordSpace.reverse_connectSumAt`, its framed form.
* `Canon.FiniteType.UnframedCircleSeries.IsReversalInvariant` is stable under products and inverses.
-/

noncomputable section

namespace Canon.FiniteType

open ChordWord

variable {X : Skeleton} {R : Type*} [CommRing R] {i j n : ℕ}

namespace ChordWord

/-- Renaming does not see the reversal. -/
theorem reverseWords_map {α β : Type*} (r : X.Component → Bool) (f : α → β)
    (v : X.Component → List α) (c : X.Component) :
    reverseWords r (fun d => (v d).map f) c = (reverseWords r v c).map f := by
  simp only [reverseWords]
  split_ifs <;> simp

end ChordWord

namespace FramedChordSpace

/-- The reversal of the class of a family of words. -/
theorem reverse_classOf {α : Type*} [DecidableEq α] [Fintype α] (r : X.Component → Bool)
    (v : X.Component → List α) :
    reverse r (classOf R n v) = endsSign R r v • classOf R n (reverseWords r v) := by
  by_cases h : Fintype.card α = n ∧ ∀ a, ∑ c, (v c).count a = 2
  · let e : α ≃ Fin n := Fintype.equivFinOfCardEq h.1
    let w : ChordWord X (Fin n) := (⟨v, h.2⟩ : ChordWord X α).relabel e
    rw [classOf_congr (w' := w.word) e fun c => .refl _, classOf_word_fin, reverse_ofDiagram,
      endsSign_congr r (v' := v) fun c => by simp [w], ← classOf_word_fin,
      classOf_congr (w := reverseWords r v) (w' := (w.reverseAt r).word) e fun c =>
        .of_eq (reverseWords_map r e v c).symm]
  · rw [classOf, classOf, dif_neg h, dif_neg (by simpa [count_reverseWords] using h), map_zero,
      smul_zero]

/-- Reversing nothing is the identity. -/
theorem reverse_none (x : FramedChordSpace R X n) : reverse (fun _ => false) x = x := by
  induction x using induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    rw [reverse_ofDiagram, show w.reverseAt (fun _ => false) = w from
      ChordWord.ext (funext fun c => by simp [ChordWord.reverseAt, reverseWords])]
    simp [endsSign]
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy]
  | smul a x hx => rw [map_smul, hx]

/-- Reversal carries the connected sum at a circle to that of the reversed diagrams. -/
theorem reverse_connectSumAt (r : X.Component → Bool) (c : Fin X.numCircles) (hn : i + j = n)
    (a : FramedChordSpace R X i) (b : FramedChordSpace R Skeleton.circle j) :
    reverse r (connectSumAt (.inl c) hn a b) =
      connectSumAt (.inl c) hn (reverse r a) (reverse (fun _ => r (.inl c)) b) := by
  induction a using induction_on with
  | diagram D =>
    induction b using induction_on with
    | diagram E =>
      obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
      obtain ⟨v, rfl⟩ := ChordDiagram.mk_surjective E
      rw [connectSumAt_mk, reverse_classOf, reverse_ofDiagram, reverse_ofDiagram, map_smul,
        map_smul, LinearMap.smul_apply, connectSumAt_mk, smul_smul]
      congr 1
      · have hsign : endsSign R (fun _ : Skeleton.circle.Component => r (.inl c)) v.word =
            if r (.inl c) then (-1) ^ (v.word (.inl 0)).length else 1 := by
          simp [endsSign, Fintype.prod_sum_type]
        rw [hsign, endsSign, endsSign, mul_comm,
          show (if r (.inl c) then (-1 : R) ^ (v.word (.inl 0)).length else 1) =
            ∏ d : X.Component, if d = .inl c then
              (if r d then (-1 : R) ^ (v.word (.inl 0)).length else 1) else 1 by simp,
          ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun d _ => ?_
        simp only [spliceWord, List.length_append, List.length_map]
        split_ifs <;> simp [pow_add]
      · refine classOf_congr_order fun d => ?_
        simp only [spliceWord, ChordWord.reverseAt, reverseWords]
        by_cases hd : d = Sum.inl c
        · subst hd
          by_cases hr : r (Sum.inl c)
          · simp only [hr, if_true, List.reverse_append, ← List.map_reverse]
            exact List.isRotated_append
          · simp only [hr, if_true, Bool.false_eq_true, if_false]
            exact .refl _
        · simp only [hd, if_false, List.map_nil, List.append_nil]
          split_ifs <;> exact .of_eq (by simp)
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | smul t x hx => simp only [map_smul, hx]
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul t x hx => simp only [map_smul, LinearMap.smul_apply, hx]

end FramedChordSpace

namespace ChordSpace

/-- Reversal commutes with forgetting the framing. -/
theorem reverse_ofFramed (r : X.Component → Bool) (x : FramedChordSpace R X n) :
    reverse r (ofFramed R x) = ofFramed R (FramedChordSpace.reverse r x) := by
  induction x using FramedChordSpace.induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    rw [ofFramed_ofDiagram, reverse_ofDiagram, FramedChordSpace.reverse_ofDiagram, map_smul,
      ofFramed_ofDiagram]
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | smul a x hx => rw [map_smul, map_smul, hx, map_smul, map_smul]

/-- Reversing nothing is the identity. -/
theorem reverse_none (x : ChordSpace R X n) : reverse (fun _ => false) x = x := by
  obtain ⟨x, rfl⟩ := ofFramed_surjective (R := R) x
  rw [reverse_ofFramed, FramedChordSpace.reverse_none]

/-- Reversal carries the connected sum at a circle to that of the reversed diagrams. -/
theorem reverse_connectSumAt (r : X.Component → Bool) (c : Fin X.numCircles) (hn : i + j = n)
    (a : ChordSpace R X i) (b : ChordSpace R Skeleton.circle j) :
    reverse r (connectSumAt (.inl c) hn a b) =
      connectSumAt (.inl c) hn (reverse r a) (reverse (fun _ => r (.inl c)) b) := by
  obtain ⟨a, rfl⟩ := ofFramed_surjective (R := R) a
  obtain ⟨b, rfl⟩ := ofFramed_surjective (R := R) b
  rw [connectSumAt_ofFramed, reverse_ofFramed, FramedChordSpace.reverse_connectSumAt,
    reverse_ofFramed, reverse_ofFramed, connectSumAt_ofFramed]

end ChordSpace

namespace UnframedCircleSeries

/-- Reversal with signs fixes every part of the series. -/
def IsReversalInvariant (x : UnframedCircleSeries R) : Prop :=
  ∀ k, ChordSpace.reverse (fun _ => true) (component R k x) = component R k x

/-- Products of invariant series are invariant. -/
theorem IsReversalInvariant.mul {x y : UnframedCircleSeries R} (hx : IsReversalInvariant x)
    (hy : IsReversalInvariant y) : IsReversalInvariant (x * y) := fun k => by
  rw [component_mul', map_sum]
  exact Finset.sum_congr rfl fun p _ => by rw [ChordSpace.reverse_connectSumAt, hx, hy]

/-- The unit is invariant. -/
theorem isReversalInvariant_one : IsReversalInvariant (1 : UnframedCircleSeries R) := by
  intro k
  rw [component, LinearMap.comp_apply, GradedCompletion.component_one]
  split_ifs with hk
  · subst hk
    have h : DirectSum.component R ℕ (UnframedCircleSpace R) 0 (1 : UnframedCircleSum R) =
        ChordSpace.circleOne :=
      DirectSum.component.lof_self R (M := ChordSpace R Skeleton.circle) 0 _
    have e : (FramedChordSpace.circleOne : FramedChordSpace R Skeleton.circle 0) =
        FramedChordSpace.ofDiagram R (.mk (ChordWord.empty Skeleton.circle)) := by
      rw [FramedChordSpace.circleOne, FramedChordSpace.one, FramedChordSpace.closeUpEquiv_ofDiagram,
        ChordDiagram.empty, ChordDiagram.closeUp_mk]
      exact congrArg _ (congrArg _ (ChordWord.ext (funext fun _ => rfl)))
    rw [h, ChordSpace.circleOne, ChordSpace.reverse_ofFramed, e,
      FramedChordSpace.reverse_ofDiagram, show (ChordWord.empty Skeleton.circle).reverseAt
        (fun _ => true) = ChordWord.empty Skeleton.circle from
        ChordWord.ext (funext fun c => by simp [ChordWord.reverseAt, reverseWords, ChordWord.empty])]
    simp [endsSign, ChordWord.empty]
  · simp

/-- Powers of invariant series are invariant. -/
theorem IsReversalInvariant.pow {x : UnframedCircleSeries R} (hx : IsReversalInvariant x) :
    ∀ k, IsReversalInvariant (x ^ k)
  | 0 => pow_zero x ▸ isReversalInvariant_one
  | k + 1 => pow_succ x k ▸ (IsReversalInvariant.pow hx k).mul hx

/-- The inverse of an invariant series is invariant. -/
theorem IsReversalInvariant.of_mul_eq_one {x y : UnframedCircleSeries R}
    (hy : IsReversalInvariant y) (h : x * y = 1) : IsReversalInvariant x := by
  set x' := mk fun k => ChordSpace.reverse (fun _ => true) (component R k x) with hx'
  suffices e : x' = x from fun k => by
    conv_rhs => rw [← e, hx', component_mk]
  refine left_inv_eq_right_inv (a := y) ?_ (mul_comm x y ▸ h)
  ext k
  rw [component_mul', ← isReversalInvariant_one (R := R) k, ← h, component_mul', map_sum]
  exact Finset.sum_congr rfl fun p _ => by
    rw [ChordSpace.reverse_connectSumAt, hy, hx', component_mk]

/-- An invariant series acts equivariantly at a circle. -/
theorem IsReversalInvariant.reverse_connectSumAt {z : UnframedCircleSeries R}
    (hz : IsReversalInvariant z) (r : X.Component → Bool) (c : Fin X.numCircles)
    (Y : ∀ m, ChordSpace R X m) (m : ℕ) :
    ChordSpace.reverse r (connectSumAt (.inl c) z Y m) =
      connectSumAt (.inl c) z (fun k => ChordSpace.reverse r (Y k)) m := by
  simp only [connectSumAt, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ChordSpace.reverse_connectSumAt]
  cases r (.inl c)
  · rw [ChordSpace.reverse_none]
  · rw [hz]

/-- So do any number of invariant series at circles. -/
theorem reverse_foldr_connectSumAt {ι : Type*} (r : X.Component → Bool) (l : List ι)
    (c : ι → Fin X.numCircles) (z : ι → UnframedCircleSeries R)
    (hz : ∀ i, IsReversalInvariant (z i)) (Y : ∀ m, ChordSpace R X m) :
    (fun m => ChordSpace.reverse r (l.foldr (fun i => connectSumAt (.inl (c i)) (z i)) Y m)) =
      l.foldr (fun i => connectSumAt (.inl (c i)) (z i)) fun m => ChordSpace.reverse r (Y m) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons, List.foldr_cons, ← ih]
    exact funext fun m => (hz i).reverse_connectSumAt r (c i) _ m

end UnframedCircleSeries

end Canon.FiniteType
