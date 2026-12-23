import Canon.Other.Proofs.Braid.Closure
import Canon.Other.Proofs.Knot.Families.TwoBridge
import Canon.Other.Proofs.Lemmas.Knot.ClassCertificate
import Canon.Other.Proofs.Lemmas.Knot.Erasure
import Canon.Other.Proofs.Lemmas.Knot.KnotDiagramOrientation
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesInvariance
import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesSymmetry
import Canon.Other.Proofs.Lemmas.KnotPolynomial.KauffmanBraid.Edges

/-!
# The knot `6₁` as a closed braid

One kink and two triangle slides carry `J(2, -4)` to the closure of the four-strand word
`σ₁ σ₂ σ₃⁻¹ σ₂ σ₃⁻¹ σ₁ σ₂⁻¹`, so every diagram of `6₁` has the coloured Jones polynomials of
that closure or those of its mirror.

## Main results

* `Canon.SixOne.coloredJones_eq_of_represents`
-/

noncomputable section

namespace Canon.SixOne

open LaurentPolynomial

/-- The braid word `σ₁ σ₂ σ₃⁻¹ σ₂ σ₃⁻¹ σ₁ σ₂⁻¹`. -/
abbrev word : BraidWord 4 :=
  [(⟨0, by omega⟩, true), (⟨1, by omega⟩, true), (⟨2, by omega⟩, false), (⟨1, by omega⟩, true),
    (⟨2, by omega⟩, false), (⟨0, by omega⟩, true), (⟨1, by omega⟩, false)]

/-- The word after one braid relation. -/
abbrev slidWord : BraidWord 4 :=
  [(⟨0, by omega⟩, false), (⟨1, by omega⟩, true), (⟨0, by omega⟩, true), (⟨0, by omega⟩, true),
    (⟨2, by omega⟩, false), (⟨1, by omega⟩, true), (⟨2, by omega⟩, false)]

/-- An orientation of the code of `J(2, -4)`. -/
abbrev twistCode : LinkDiagram where
  numCrossings := 6
  numFreeCircles := 0
  edge := Function.Involutive.toPerm
    (fun x : Fin 6 × Fin 4 => ![
      ![(2, 1), (2, 0), (3, 1), (5, 2)],
      ![(4, 1), (4, 0), (2, 3), (2, 2)],
      ![(0, 1), (0, 0), (1, 3), (1, 2)],
      ![(5, 3), (0, 2), (4, 3), (5, 0)],
      ![(1, 1), (1, 0), (5, 1), (3, 2)],
      ![(3, 3), (4, 2), (0, 3), (3, 0)]] x.1 x.2)
    (by unfold Function.Involutive; decide +kernel)
  edge_edge := by decide +kernel
  edge_ne := by decide +kernel
  isPositive := ![true, true, true, false, true, false]
  edge_outgoing := by decide +kernel

/-- The same code with a kink on one edge. -/
abbrev kinkCode : LinkDiagram where
  numCrossings := 7
  numFreeCircles := 0
  edge := Function.Involutive.toPerm
    (fun x : Fin 7 × Fin 4 => ![
      ![(2, 1), (2, 0), (3, 1), (5, 2)],
      ![(4, 1), (4, 0), (6, 0), (2, 2)],
      ![(0, 1), (0, 0), (1, 3), (6, 3)],
      ![(5, 3), (0, 2), (4, 3), (5, 0)],
      ![(1, 1), (1, 0), (5, 1), (3, 2)],
      ![(3, 3), (4, 2), (0, 3), (3, 0)],
      ![(1, 2), (6, 2), (6, 1), (2, 3)]] x.1 x.2)
    (by unfold Function.Involutive; decide +kernel)
  edge_edge := by decide +kernel
  edge_ne := by decide +kernel
  isPositive := ![true, true, true, false, true, false, false]
  edge_outgoing := by decide +kernel

/-- A table of numbers read at a slot. -/
def slotTable {n : ℕ} (l : List ℕ) (x : Fin n × Fin 4) : ℕ :=
  l.getD (4 * (x.1 : ℕ) + (x.2 : ℕ)) 0

theorem isKnotDiagram_of_classes {D : UnorientedDiagram}
    (h : numClassesUnder D.edge D.opposite = 1) (h₀ : D.numFreeCircles = 0) : D.IsKnotDiagram := by
  rw [UnorientedDiagram.IsKnotDiagram, UnorientedDiagram.numComponents, h, h₀]

theorem twistCode_isPlanar : twistCode.IsPlanar := by
  have hF : twistCode.numFaces = 8 :=
    numClassesUnder_eq_of_label ((twistCode.turn_injective).comp twistCode.edge.injective)
      Function.injective_id 8
      (fun x => Fin.ofNat 8 (slotTable (n := 6)
        [0, 1, 2, 3, 0, 4, 2, 5, 2, 1, 0, 5, 6, 3, 2, 7, 2, 4, 0, 7, 6, 7, 0, 3] x))
      ![((0 : Fin 6), 0), ((0 : Fin 6), 1), ((0 : Fin 6), 2), ((0 : Fin 6), 3),
        ((1 : Fin 6), 1), ((1 : Fin 6), 3), ((3 : Fin 6), 0), ((3 : Fin 6), 3)]
      (slotTable (n := 6)
        [0, 0, 0, 0, 3, 0, 2, 0, 1, 1, 4, 1, 0, 1, 4, 0, 3, 1, 2, 1, 1, 2, 1, 2])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hT : numClassesUnder twistCode.edge twistCode.turn = 1 :=
    numClassesUnder_eq_of_label twistCode.edge.injective twistCode.turn_injective 1 (fun _ => 0)
      (fun _ => ((0 : Fin 6), 0))
      (slotTable (n := 6)
        [0, 3, 2, 1, 6, 5, 4, 5, 2, 1, 4, 3, 4, 3, 6, 5, 6, 5, 4, 7, 4, 3, 2, 5])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [UnorientedDiagram.IsPlanar, hF, hT]

theorem twistCode_isKnotDiagram : twistCode.IsKnotDiagram :=
  isKnotDiagram_of_classes (numClassesUnder_eq_of_label twistCode.edge.injective
    twistCode.opposite_involutive.injective 1 (fun _ => 0) (fun _ => ((0 : Fin 6), 0))
    (slotTable (n := 6)
      [0, 7, 1, 6, 4, 11, 3, 10, 8, 1, 9, 2, 8, 2, 7, 3, 12, 5, 11, 6, 4, 10, 5, 9])
    (fun _ => rfl) (fun _ => rfl) (fun j => (Fin.fin_one_eq_zero j).symm) (by decide +kernel)) rfl

theorem kinkCode_isPlanar : kinkCode.IsPlanar := by
  have hF : kinkCode.numFaces = 9 :=
    numClassesUnder_eq_of_label ((kinkCode.turn_injective).comp kinkCode.edge.injective)
      Function.injective_id 9
      (fun x => Fin.ofNat 9 (slotTable (n := 7)
        [0, 1, 2, 3, 0, 4, 2, 5, 2, 1, 0, 5, 6, 3, 2, 7, 2, 4, 0, 7, 6, 7, 0, 3, 5, 2, 8, 2] x))
      ![((0 : Fin 7), 0), ((0 : Fin 7), 1), ((0 : Fin 7), 2), ((0 : Fin 7), 3),
        ((1 : Fin 7), 1), ((1 : Fin 7), 3), ((3 : Fin 7), 0), ((3 : Fin 7), 3),
        ((6 : Fin 7), 2)]
      (slotTable (n := 7)
        [0, 0, 0, 0, 3, 0, 4, 0, 1, 1, 4, 2, 0, 1, 6, 0, 5, 1, 2, 1, 1, 2, 1, 2, 1, 3, 0, 2])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hT : numClassesUnder kinkCode.edge kinkCode.turn = 1 :=
    numClassesUnder_eq_of_label kinkCode.edge.injective kinkCode.turn_injective 1 (fun _ => 0)
      (fun _ => ((0 : Fin 7), 0))
      (slotTable (n := 7)
        [0, 3, 2, 1, 6, 7, 6, 5, 2, 1, 4, 3, 4, 3, 6, 5, 6, 5, 4, 7, 4, 3, 2, 5, 7, 6, 5, 4])
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [UnorientedDiagram.IsPlanar, hF, hT]

theorem kinkCode_isKnotDiagram : kinkCode.IsKnotDiagram :=
  isKnotDiagram_of_classes (numClassesUnder_eq_of_label kinkCode.edge.injective
    kinkCode.opposite_involutive.injective 1 (fun _ => 0) (fun _ => ((0 : Fin 7), 0))
    (slotTable (n := 7)
      [0, 7, 1, 6, 8, 11, 7, 10, 8, 1, 9, 2, 12, 2, 11, 3, 12, 9, 13, 10, 4, 14, 5, 13, 6,
        4, 5, 3])
    (fun _ => rfl) (fun _ => rfl) (fun j => (Fin.fin_one_eq_zero j).symm) (by decide +kernel)) rfl

/-- The renumbering of the crossings of `J(2, -4)`. -/
def twistEquiv : Fin 6 ≃ Fin 6 where
  toFun := ![0, 2, 1, 4, 3, 5]
  invFun := ![0, 2, 1, 4, 3, 5]
  left_inv := by decide
  right_inv := by decide

/-- The renumbering of the crossings in the slide to the code with a kink. -/
def kinkEquiv : Fin 7 ≃ Fin 7 where
  toFun := ![6, 0, 1, 2, 3, 4, 5]
  invFun := ![1, 2, 3, 4, 5, 6, 0]
  left_inv := by decide
  right_inv := by decide

/-- The renumbering of the crossings in the braid relation. -/
def relationEquiv : Fin 7 ≃ Fin 7 where
  toFun := ![5, 3, 6, 1, 4, 2, 0]
  invFun := ![6, 3, 5, 1, 4, 0, 2]
  left_inv := by decide
  right_inv := by decide

theorem doubleTwistDiagram_isIso_twistCode :
    (doubleTwistDiagram 2 (-4)).IsIso twistCode.toUnorientedDiagram :=
  ⟨by decide +kernel, twistEquiv, ![false, true, false, true, true, false], by decide +kernel⟩

theorem doubleTwistDiagram_isIso_mirror :
    (doubleTwistDiagram (-2) 4).IsIso twistCode.mirror.toUnorientedDiagram :=
  ⟨by decide +kernel, twistEquiv, ![false, true, false, true, true, false], by decide +kernel⟩

theorem kinkCode_isErasure :
    kinkCode.IsErasure {(6 : Fin 7)} twistCode.toUnorientedDiagram
      (Fin.castSucc : Fin 6 → Fin 7) := by
  refine ⟨Fin.castSucc_injective _, fun c => ?_, fun x => ?_,
    twistCode_isKnotDiagram.trans kinkCode_isKnotDiagram.symm⟩
  · show c ∈ Set.range (Fin.castSucc : Fin 6 → Fin 7) ↔ c ∉ ({Fin.last 6} : Finset (Fin 7))
    rw [Fin.range_castSucc, Finset.mem_singleton]
    exact Fin.lt_last_iff_ne_last
  · rw [UnorientedDiagram.mem_closureUnder_passThrough_iff]
    let f := kinkCode.edge
    let g := kinkCode.passThrough {(6 : Fin 7)}
    let ι := Prod.map (Fin.castSucc : Fin 6 → Fin 7) (id : Fin 4 → Fin 4)
    have h : ι (twistCode.edge x) = f (ι x) ∨
        ι (twistCode.edge x) = f (g (f (g (f (ι x))))) := by
      revert x
      decide +kernel
    have hf : ∀ y, generatedSetoid f g y (f y) := fun y => .rel _ _ (.inl rfl)
    have hg : ∀ y, generatedSetoid f g y (g y) := fun y => .rel _ _ (.inr rfl)
    show generatedSetoid f g (ι x) (ι (twistCode.edge x))
    rcases h with h | h <;> rw [h]
    · exact hf _
    · exact .trans _ _ _ (hf _) (.trans _ _ _ (hg _) (.trans _ _ _ (hf _)
        (.trans _ _ _ (hg _) (hf _))))

theorem kinkCode_isReidemeisterOne : kinkCode.IsReidemeisterOne twistCode :=
  ⟨(6 : Fin 7), 1, (Fin.castSucc : Fin 6 → Fin 7),
    show kinkCode.edge ((6 : Fin 7), 1) = ((6 : Fin 7), 1 + 1) by decide +kernel,
    kinkCode_isErasure, by decide +kernel⟩

theorem slidWord_isReidemeisterThree : slidWord.closureDiagram.IsReidemeisterThree kinkCode :=
  ⟨by decide +kernel, (⟨3, by decide +kernel⟩ : Fin slidWord.closureDiagram.numCrossings),
    ⟨0, by decide +kernel⟩, ⟨2, by decide +kernel⟩, 1, 1, 0, kinkEquiv,
    by unfold UnorientedDiagram.IsTriangle; decide +kernel, by decide +kernel,
    by decide +kernel⟩

theorem word_isReidemeisterThree :
    word.closureDiagram.IsReidemeisterThree slidWord.closureDiagram :=
  ⟨by decide +kernel, (⟨6, by decide +kernel⟩ : Fin word.closureDiagram.numCrossings),
    ⟨1, by decide +kernel⟩, ⟨0, by decide +kernel⟩, 3, 3, 2, relationEquiv,
    by unfold UnorientedDiagram.IsTriangle; decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- The moves from the twist code to the closed braid. -/
theorem twistCode_reidemeisterEquiv : twistCode.ReidemeisterEquiv word.closureDiagram := by
  have h₀ := twistCode_isPlanar
  have h₁ := kinkCode_isPlanar
  have h₂ := slidWord.isPlanar_closureDiagram
  have h₃ := word.isPlanar_closureDiagram
  exact .trans _ _ _
    (.rel _ _ (.inr ⟨_, _, LinkDiagram.isIso_refl _, LinkDiagram.isIso_refl _, h₀, h₁,
      .inr (.inl kinkCode_isReidemeisterOne)⟩))
    (.trans _ _ _
      (.rel _ _ (.inr ⟨_, _, LinkDiagram.isIso_refl _, LinkDiagram.isIso_refl _, h₁, h₂,
        .inr (.inr (.inr slidWord_isReidemeisterThree))⟩))
      (.rel _ _ (.inr ⟨_, _, LinkDiagram.isIso_refl _, LinkDiagram.isIso_refl _, h₂, h₃,
        .inr (.inr (.inr word_isReidemeisterThree))⟩)))

theorem word_isKnotDiagram : word.closureDiagram.IsKnotDiagram :=
  twistCode_reidemeisterEquiv.numComponents_eq.symm.trans twistCode_isKnotDiagram

/-- An oriented code of a diagram of a knot has the coloured Jones polynomials of every diagram
of the knot. -/
theorem coloredJones_eq_of_isIso {K : Knot} {D E : LinkDiagram} {U : UnorientedDiagram}
    (hU : U.Represents K.1) (hE : U.IsIso E.toUnorientedDiagram) (hD : D.Represents K.1) (n : ℤ) :
    D.coloredJones n = E.coloredJones n := by
  have hk : D.IsKnotDiagram := hD.isKnotDiagram_iff.2 K.2
  rcases hU.represents_or_represents_reverse K.2 hE.symm with h | h
  · exact LinkDiagram.coloredJones_eq_of_isIsotopic hD h (Link.isIsotopic_refl _) hk n
  · rw [← LinkDiagram.coloredJones_reverse D]
    exact LinkDiagram.coloredJones_eq_of_isIsotopic hD.reverse h (Link.isIsotopic_refl _)
      (hD.reverse.isKnotDiagram_iff.2 K.2) n

/-- The coloured Jones polynomials of every diagram of `6₁` are those of the closed braid, or
all of them those of its mirror. -/
theorem coloredJones_eq_of_represents {K : Knot} (hK : K.IsSixOne) {D : LinkDiagram}
    (hD : D.Represents K.1) :
    (∀ n, D.coloredJones n = word.closureDiagram.coloredJones n) ∨
      ∀ n, D.coloredJones n = invert (word.closureDiagram.coloredJones n) := by
  have h := twistCode_isKnotDiagram
  rcases hK with hK | hK
  · refine .inl fun n => ?_
    rw [coloredJones_eq_of_isIso hK doubleTwistDiagram_isIso_twistCode hD,
      twistCode_reidemeisterEquiv.coloredJones_eq h]
  · refine .inr fun n => ?_
    rw [coloredJones_eq_of_isIso hK doubleTwistDiagram_isIso_mirror hD,
      LinkDiagram.coloredJones_mirror, twistCode_reidemeisterEquiv.coloredJones_eq h]

end Canon.SixOne

end
