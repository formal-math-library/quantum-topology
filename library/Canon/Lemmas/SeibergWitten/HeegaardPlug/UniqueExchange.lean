/-
The exchange of two copies of the plug is unique.
-/
import Canon.Lemmas.MonopoleFloer.Signs.MassTerm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugExchange
import Canon.Lemmas.SeibergWitten.VortexSurface.SwappedSides

/-!
# The exchange is unique

Two copies of the plug are exchanged by a complex structure. It is unique, and it does not see the
bounds of the wide strip. If both copies have the same data, then it becomes the opposite one when
they change places.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsExchange.isComplexFor`: the complex structure on the
  operators.
* `SeibergWitten.HeegaardPlug.AlignedField.IsExchange.eq`: **it is unique.**
* `SeibergWitten.HeegaardPlug.AlignedField.IsExchange.swap`: **the copies change places.**
-/

open ContinuousLinearMap (adjoint)
open FloerAnalysis Manifold FurtherProofs.InstantonKnot FurtherProofs.MonopoleKnot
open SeibergWitten.VortexSurface
open scoped ContDiff Quaternion

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

section

variable {H₁ H₂ H₃ H₄ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]
  [NormedAddCommGroup H₄] [InnerProductSpace ℝ H₄] {R₁ : PathOperator H₁} {R₂ : PathOperator H₂}
  {R₃ : PathOperator H₃} {R₄ : PathOperator H₄}

/-- Operators which are injective and have dense range. -/
private def IsThick (R : PathOperator H₁) : Prop := Function.Injective R ∧ DenseRange R

private theorem IsThick.greenSum (h₁ : IsThick R₁) (h₂ : IsThick R₂) : IsThick (greenSum R₁ R₂) :=
  ⟨injective_greenSum h₁.1 h₂.1, denseRange_greenSum h₁.2 h₂.2⟩

variable [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace H₃] [CompleteSpace H₄]

private theorem isComplexFor_of_isThick {J C} (h : IsCopiesStructure R₁ R₂ R₃ R₄ J C)
    (h₁ : IsThick (greenSum R₁ R₂)) (h₃ : IsThick (greenSum R₃ R₄)) {R₂' : PathOperator H₂}
    {R₄' : PathOperator H₄} (h₂ : R₂' = R₂) (h₄ : R₄' = R₄) :
    IsComplexFor (greenSum (greenSum R₁ R₂') (greenSum R₃ R₄')) J C := by
  subst h₂ h₄
  exact h.hasCommutator.isComplexFor (h₁.greenSum h₃).1 (h₁.greenSum h₃).2 h.comp_self

end

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {w d : ℝ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ} {N : AlignedField F A H P ν ε δ μ B}
  {s : FineScale w d} {Z : StripSize g} {G G' : ExactField o}
  {m : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ} {V V' : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {Q : DataPath M V}
  {Q' : DataPath M V'} {v : V} {v' : V'}

/-- The operators on one copy. -/
private theorem isThick (hZ : Z.α < Z.β) (Q : DataPath M V) (v : V) :
    IsThick (greenSum Z.green (-(Q.datum v).green (Q.datum v).massTerm)) := by
  have h1 : IsStatic 1 (timeGreen (intervalInverse (d := g) Z.α Z.β)) :=
    ⟨_, isSymmetric_intervalInverse hZ subset_rfl, isCompactOperator_intervalInverse ..,
      injective_intervalInverse hZ, (one_smul ℝ _).symm⟩
  have h2 := h1.dilatedOperator Z.c_pos
  have h3 := ((Q.datum v).isStatic_green (Q.isSymmetric_massTerm v) (Q.isInvertible_massTerm v)).neg
  have h4 : 1 / Z.c ≠ 0 := (one_div_pos.2 Z.c_pos).ne'
  have h5 : (-1 : ℝ) ≠ 0 := by norm_num
  exact IsThick.greenSum ⟨h2.injective h4, h2.denseRange h4⟩ ⟨h3.injective h5, h3.denseRange h5⟩

namespace AlignedField.IsExchange

/-- **The complex structure of the exchange** on the operators on both copies. -/
theorem isComplexFor {J C}
    (h : N.IsExchange s Z G G' m (Q.datum v).massTerm (Q'.datum v').massTerm J C) :
    IsComplexFor (greenSum
      (greenSum Z.green (adjoint (oppositeOperator ((Q.datum v).green (Q.datum v).massTerm))))
      (greenSum Z.green (adjoint (oppositeOperator ((Q'.datum v').green (Q'.datum v').massTerm)))))
      J C := by
  obtain ⟨h, -, hC⟩ := h
  exact isComplexFor_of_isThick hC (isThick h.lt Q v) (isThick h.lt Q' v')
    (Q.adjoint_oppositeOperator_massTerm v) (Q'.adjoint_oppositeOperator_massTerm v')

/-- **The exchange is unique**, and it does not see the bounds of the strip. -/
theorem eq {J C J' C'} {b : StripBounds}
    (h : N.IsExchange s Z G G' m (Q.datum v).massTerm (Q'.datum v').massTerm J C)
    (h' : N.IsExchange s { Z with toStripBounds := b } G G' m (Q.datum v).massTerm
      (Q'.datum v').massTerm J' C') : J = J' ∧ C = C' := by
  obtain ⟨h, h1, hC⟩ := h
  obtain ⟨h', h2, hC'⟩ := h'
  have h3 : J = J' := h1.trans h2.symm
  subst h3
  have h4 := (isThick h.lt Q v).greenSum (isThick h.lt Q' v')
  exact ⟨rfl, hC.hasCommutator.eq h4.2 h4.1 hC'.hasCommutator⟩

/-- **The copies change places.** If they have the same data, then the complex structure becomes the
opposite one. -/
theorem swap (hm : m.IsSymm) {J C}
    (h : N.IsExchange s Z G G m (Q.datum v).massTerm (Q.datum v).massTerm J C) :
    (swapCopies _ _).arrowCongr (swapCopies _ _) J = -J ∧
      (swapCopies _ _).arrowCongr (swapCopies _ _) C = -C := by
  obtain ⟨h, rfl, hC⟩ := h
  have h1 := h.arrowCongr_swapCopies_exchange (fun e => Matrix.IsSymm.ext fun i j => hm.apply _ _)
    rfl (funext fun y => ?_) (funext fun y => ?_) rfl
  · have h2 := isThick h.lt Q v
    exact ⟨h1, hC.hasCommutator.arrowCongr_swapCopies h2.1 h2.2 h1⟩
  · change 1 * Real.cos _ = -(-1 * Real.cos _)
    ring
  · change 1 * Real.sin _ = -(-1 * Real.sin _)
    ring

end AlignedField.IsExchange

end SeibergWitten.HeegaardPlug
