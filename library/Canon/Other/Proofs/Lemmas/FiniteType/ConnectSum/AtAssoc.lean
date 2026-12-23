import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.LinkRenormalized

/-!
# Associativity of the connected sum at a component

Two connected sums at the same component are one connected sum with the product, so series of
diagrams on the circle act at each component as an algebra.
-/

noncomputable section

namespace Canon.FiniteType

variable {X : Skeleton} {R : Type*} [CommRing R] {i j k n m : ℕ}

attribute [local instance 2000] instBEqOfDecidableEq

namespace FramedChordSpace

open ChordWord

/-- Connected sums at one component compose by the connected sum on the circle. -/
theorem connectSumAt_assoc (c : X.Component) (h₁ : i + j = m) (h₂ : m + k = n)
    (h₃ : i + (j + k) = n) (a : FramedChordSpace R X i)
    (b : FramedChordSpace R Skeleton.circle j) (b' : FramedChordSpace R Skeleton.circle k) :
    connectSumAt c h₂ (connectSumAt c h₁ a b) b' = connectSumAt c h₃ a (connectSum b b') := by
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
        let e' : Fin j ⊕ Fin k ≃ Fin (j + k) := finSumFinEquiv
        have hl : ∀ x : Fin i ⊕ Fin j,
            ∑ g, (spliceWord c w.word (v.word (.inl 0)) g).count x = 2 :=
          fun x => ChordDiagram.count_splice c w v.cutOpen x
        have hr : ∀ x : Fin j ⊕ Fin k,
            ∑ g, (spliceWord (X := Skeleton.circle) (.inl 0) v.word (v'.word (.inl 0)) g).count x
              = 2 :=
          fun x => ChordDiagram.count_splice (.inl 0) v v'.cutOpen x
        rw [← connectSumAt_circle, connectSumAt_mk, connectSumAt_mk,
          show classOf R m (spliceWord c w.word (v.word (.inl 0))) = ofDiagram R
            (.mk ((⟨_, hl⟩ : ChordWord X _).relabel e)) by
            rw [← classOf_word_fin]; exact classOf_congr e fun _ => .refl _,
          show classOf R (j + k) (spliceWord (X := Skeleton.circle) (.inl 0) v.word
            (v'.word (.inl 0))) = ofDiagram R (.mk ((⟨_, hr⟩ : ChordWord _ _).relabel e')) by
            rw [← classOf_word_fin]; exact classOf_congr e' fun _ => .refl _,
          connectSumAt_mk, connectSumAt_mk]
        refine classOf_congr ((e.sumCongr (Equiv.refl _)).symm.trans
          ((Equiv.sumAssoc _ _ _).trans ((Equiv.refl _).sumCongr e'))) fun g => .of_eq ?_
        by_cases hc : g = c
        · subst hc
          simp [spliceWord, Function.comp_def, List.map_append]
        · simp [spliceWord, hc, Function.comp_def]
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

/-- Connected sums of unframed diagrams at one component compose by the connected sum. -/
theorem connectSumAt_assoc (c : X.Component) (h₁ : i + j = m) (h₂ : m + k = n)
    (h₃ : i + (j + k) = n) (a : ChordSpace R X i) (b : ChordSpace R Skeleton.circle j)
    (b' : ChordSpace R Skeleton.circle k) :
    connectSumAt c h₂ (connectSumAt c h₁ a b) b' = connectSumAt c h₃ a (connectSum b b') := by
  obtain ⟨a, rfl⟩ := ofFramed_surjective R a
  obtain ⟨b, rfl⟩ := ofFramed_surjective R b
  obtain ⟨b', rfl⟩ := ofFramed_surjective R b'
  simp only [connectSumAt_ofFramed, connectSum_ofFramed,
    FramedChordSpace.connectSumAt_assoc c h₁ h₂ h₃]

/-- The same, with the product written as a connected sum at the circle. -/
theorem connectSumAt_connectSumAt (c : X.Component) {l : ℕ} (h₁ : i + j = m) (h₂ : m + k = n)
    (h₃ : i + l = n) (h₄ : j + k = l) (a : ChordSpace R X i)
    (b : ChordSpace R Skeleton.circle j) (b' : ChordSpace R Skeleton.circle k) :
    connectSumAt c h₂ (connectSumAt c h₁ a b) b' =
      connectSumAt c h₃ a (connectSumAt (X := Skeleton.circle) (.inl 0) h₄ b b') := by
  subst h₄
  rw [connectSumAt_circle, connectSumAt_assoc c h₁ h₂ h₃]

end ChordSpace

namespace UnframedCircleSeries

/-- The action of a product is the composite of the actions. -/
theorem connectSumAt_mul (c : X.Component) (z w : UnframedCircleSeries R)
    (Y : ∀ m, ChordSpace R X m) :
    connectSumAt c (z * w) Y = connectSumAt c w (connectSumAt c z Y) := by
  funext m
  simp only [connectSumAt, component_mul', map_sum, LinearMap.sum_apply]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun x => ⟨⟨(x.1.1.1 + x.2.1.1, x.2.1.2), by
        have := Finset.mem_antidiagonal.1 x.1.2
        have := Finset.mem_antidiagonal.1 x.2.2
        simp only [Finset.mem_antidiagonal]; omega⟩,
      ⟨(x.1.1.1, x.2.1.1), by simp⟩⟩)
    (fun x => ⟨⟨(x.2.1.1, x.2.1.2 + x.1.1.2), by
        have := Finset.mem_antidiagonal.1 x.1.2
        have := Finset.mem_antidiagonal.1 x.2.2
        simp only [Finset.mem_antidiagonal]; omega⟩,
      ⟨(x.2.1.2, x.1.1.2), by simp⟩⟩)
    (by simp) (by simp) ?_ ?_ fun x _ => ?_
  · rintro ⟨⟨⟨a, b⟩, h⟩, ⟨⟨p, q⟩, h'⟩⟩ -
    obtain rfl : p + q = b := Finset.mem_antidiagonal.1 h'
    rfl
  · rintro ⟨⟨⟨a, b⟩, h⟩, ⟨⟨p, q⟩, h'⟩⟩ -
    obtain rfl : p + q = a := Finset.mem_antidiagonal.1 h'
    rfl
  · obtain ⟨⟨⟨a, b⟩, h⟩, ⟨⟨p, q⟩, h'⟩⟩ := x
    have hb : p + q = b := by simpa using h'
    subst hb
    dsimp only
    exact (ChordSpace.connectSumAt_connectSumAt c _ _ _ _ _ _ _).symm

end UnframedCircleSeries

end Canon.FiniteType

end
