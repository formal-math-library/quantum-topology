import Canon.Other.Proofs.FiniteType.ConnectSumAt
import Canon.Other.Proofs.FiniteType.UnframedCircleAlgebra

/-!
# Laws of the connected sum at a component

The empty circle is neutral, on one circle the operation is the connected sum, and the sums at two
different components commute.
-/

noncomputable section

namespace Canon.FiniteType

variable {X : Skeleton} {R : Type*} [CommRing R] {i j k n m m' : ℕ}

attribute [local instance 2000] instBEqOfDecidableEq

namespace FramedChordSpace

open ChordWord

/-- The empty circle is neutral for the connected sum at a component. -/
theorem connectSumAt_circleOne (c : X.Component) (h : n + 0 = n) (a : FramedChordSpace R X n) :
    connectSumAt c h a circleOne = a := by
  induction a using induction_on with
  | diagram D =>
    obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
    have e : (circleOne : FramedChordSpace R Skeleton.circle 0) =
        ofDiagram R (.mk (ChordWord.empty Skeleton.circle)) := by
      rw [circleOne, one, closeUpEquiv_ofDiagram, ChordDiagram.empty, ChordDiagram.closeUp_mk]
      exact congrArg _ (congrArg _ (ChordWord.ext (funext fun _ => rfl)))
    rw [e, connectSumAt_mk, ← classOf_word_fin]
    refine classOf_congr (Equiv.sumEmpty (Fin n) (Fin 0)) fun d => .of_eq ?_
    simp [spliceWord, ChordWord.empty, Function.comp_def]
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]

/-- On one circle the connected sum at the circle is the connected sum. -/
theorem connectSumAt_circle (a : FramedChordSpace R Skeleton.circle i)
    (b : FramedChordSpace R Skeleton.circle j) :
    connectSumAt (.inl 0) rfl a b = connectSum a b := by
  induction a using induction_on with
  | diagram D =>
    induction b using induction_on with
    | diagram E =>
      obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
      obtain ⟨v, rfl⟩ := ChordDiagram.mk_surjective E
      rw [connectSumAt_mk, connectSum_mk, ← classOf_word_fin]
      refine classOf_congr finSumFinEquiv fun d => ?_
      rcases d with d | d
      · rw [Subsingleton.elim d 0]
        simp only [spliceWord, if_true, ChordWord.closeUp, ChordWord.relabel, ChordWord.stack,
          ChordWord.cutOpen, List.map_append, List.map_map, Skeleton.SameOrder]
        exact List.isRotated_append
      · exact d.elim0
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | smul r x hx => simp only [map_smul, hx]
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]

/-- Connected sums at two different components commute. -/
theorem connectSumAt_comm {c d : X.Component} (hcd : c ≠ d) (h₁ : i + j = m) (h₂ : m + k = n)
    (h₃ : i + k = m') (h₄ : m' + j = n) (a : FramedChordSpace R X i)
    (b : FramedChordSpace R Skeleton.circle j) (b' : FramedChordSpace R Skeleton.circle k) :
    connectSumAt d h₂ (connectSumAt c h₁ a b) b' =
      connectSumAt c h₄ (connectSumAt d h₃ a b') b := by
  induction a using induction_on with
  | diagram D =>
    induction b using induction_on with
    | diagram E =>
      induction b' using induction_on with
      | diagram E' =>
        obtain ⟨w, rfl⟩ := ChordDiagram.mk_surjective D
        obtain ⟨v, rfl⟩ := ChordDiagram.mk_surjective E
        obtain ⟨v', rfl⟩ := ChordDiagram.mk_surjective E'
        let e : Fin i ⊕ Fin j ≃ Fin m := Fintype.equivFinOfCardEq (by simpa using h₁)
        let e' : Fin i ⊕ Fin k ≃ Fin m' := Fintype.equivFinOfCardEq (by simpa using h₃)
        have hsum : ∀ (l : ℕ) (u : ChordWord Skeleton.circle (Fin l)) (f : X.Component)
            (x : Fin i ⊕ Fin l),
            ∑ g, (spliceWord f w.word (u.word (.inl 0)) g).count x = 2 :=
          fun l u f x => ChordDiagram.count_splice f w u.cutOpen x
        rw [connectSumAt_mk, connectSumAt_mk,
          show classOf R m (spliceWord c w.word (v.word (.inl 0))) = ofDiagram R
            (.mk ((⟨_, hsum _ v c⟩ : ChordWord X _).relabel e)) by
            rw [← classOf_word_fin]; exact classOf_congr e fun _ => .refl _,
          show classOf R m' (spliceWord d w.word (v'.word (.inl 0))) = ofDiagram R
            (.mk ((⟨_, hsum _ v' d⟩ : ChordWord X _).relabel e')) by
            rw [← classOf_word_fin]; exact classOf_congr e' fun _ => .refl _,
          connectSumAt_mk, connectSumAt_mk]
        let σ : (Fin i ⊕ Fin j) ⊕ Fin k ≃ (Fin i ⊕ Fin k) ⊕ Fin j :=
          { toFun := Sum.elim (Sum.elim (.inl ∘ .inl) .inr) (.inl ∘ .inr)
            invFun := Sum.elim (Sum.elim (.inl ∘ .inl) .inr) (.inl ∘ .inr)
            left_inv := by rintro ((x | x) | x) <;> rfl
            right_inv := by rintro ((x | x) | x) <;> rfl }
        refine classOf_congr ((e.sumCongr (Equiv.refl _)).symm.trans
          (σ.trans (e'.sumCongr (Equiv.refl _)))) fun g => .of_eq ?_
        by_cases hc : g = c
        · subst hc
          simp [spliceWord, hcd, σ, Function.comp_def]
        · by_cases hd : g = d
          · subst hd
            simp [spliceWord, hc, σ, Function.comp_def]
          · simp [spliceWord, hc, hd, σ, Function.comp_def]
      | zero => simp
      | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
      | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx]

end FramedChordSpace

namespace ChordSpace

/-- The empty circle is neutral for the connected sum at a component, on unframed diagrams. -/
theorem connectSumAt_circleOne (c : X.Component) (h : n + 0 = n) (a : ChordSpace R X n) :
    connectSumAt c h a circleOne = a := by
  obtain ⟨a, rfl⟩ := ofFramed_surjective R a
  rw [circleOne, connectSumAt_ofFramed, FramedChordSpace.connectSumAt_circleOne]

/-- On one circle the connected sum at the circle is the connected sum of unframed diagrams. -/
theorem connectSumAt_circle (a : ChordSpace R Skeleton.circle i)
    (b : ChordSpace R Skeleton.circle j) :
    connectSumAt (.inl 0) rfl a b = connectSum a b := by
  obtain ⟨a, rfl⟩ := ofFramed_surjective R a
  obtain ⟨b, rfl⟩ := ofFramed_surjective R b
  rw [connectSumAt_ofFramed, connectSum_ofFramed, FramedChordSpace.connectSumAt_circle]

/-- Connected sums of unframed diagrams at two different components commute. -/
theorem connectSumAt_comm {c d : X.Component} (hcd : c ≠ d) (h₁ : i + j = m) (h₂ : m + k = n)
    (h₃ : i + k = m') (h₄ : m' + j = n) (a : ChordSpace R X i)
    (b : ChordSpace R Skeleton.circle j) (b' : ChordSpace R Skeleton.circle k) :
    connectSumAt d h₂ (connectSumAt c h₁ a b) b' =
      connectSumAt c h₄ (connectSumAt d h₃ a b') b := by
  obtain ⟨a, rfl⟩ := ofFramed_surjective R a
  obtain ⟨b, rfl⟩ := ofFramed_surjective R b
  obtain ⟨b', rfl⟩ := ofFramed_surjective R b'
  simp only [connectSumAt_ofFramed, FramedChordSpace.connectSumAt_comm hcd h₁ h₂ h₃ h₄]

end ChordSpace

end Canon.FiniteType
