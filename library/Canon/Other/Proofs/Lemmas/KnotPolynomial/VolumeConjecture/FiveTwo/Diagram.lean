import Canon.Other.Proofs.Lemmas.Braid.Closure.Realisation
import Canon.Other.Proofs.Lemmas.Knot.AlternatingDiagram
import Canon.Other.Proofs.Lemmas.Knot.Erasure
import Canon.Other.Proofs.Lemmas.Knot.PlatExamples
import Canon.Other.Proofs.Lemmas.Knot.ReidemeisterInvariance
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.FiveTwo.StateSum

/-!
# The closed word of `5₂`

Two slides of triangles and the removal of a kink carry the closure of `σ₁ σ₂ σ₁⁻¹ σ₂ σ₁ σ₁` to
the alternating code of `5₂` with five crossings.

## Main results

* `Canon.FiveTwo.reidemeisterEquiv_word`
-/

noncomputable section

namespace Canon.FiveTwo

/-- The word reached by the first slide. -/
def slidWord : BraidWord 3 :=
  [(⟨0, by omega⟩, true), (⟨0, by omega⟩, true), (⟨1, by omega⟩, false), (⟨0, by omega⟩, true),
    (⟨1, by omega⟩, true), (⟨1, by omega⟩, true)]

/-- The slots that the edges of `kinkedFiveTwo` join to those of each crossing. -/
def kinkedFiveTwoEdge (x : Fin 6 × Fin 4) : Fin 6 × Fin 4 :=
  ![![(3, 1), (1, 0), (1, 3), (4, 2)], ![(0, 1), (3, 0), (4, 3), (0, 2)],
    ![(2, 3), (4, 1), (5, 0), (2, 0)], ![(1, 1), (0, 0), (5, 3), (5, 2)],
    ![(5, 1), (2, 1), (0, 3), (1, 2)], ![(2, 2), (4, 0), (3, 3), (3, 2)]] x.1 x.2

/-- The code of `5₂` with one kink, reached by the second slide. -/
def kinkedFiveTwo : LinkDiagram where
  numCrossings := 6
  numFreeCircles := 0
  edge := ⟨kinkedFiveTwoEdge, kinkedFiveTwoEdge, by unfold Function.LeftInverse; decide,
    by unfold Function.RightInverse Function.LeftInverse; decide⟩
  edge_edge := by decide
  edge_ne := by decide
  isPositive := ![true, true, false, true, true, true]
  edge_outgoing := by decide

open UnorientedDiagram in
/-- The first slide. -/
theorem isReidemeisterThree_word :
    word.closureDiagram.IsReidemeisterThree slidWord.closureDiagram := by
  refine ⟨by decide +kernel, (2 : Fin 6), (0 : Fin 6), (1 : Fin 6), 1, 1, 0,
    (Equiv.ofBijective ![4, 3, 2, 5, 0, 1] (by decide) : Fin 6 ≃ Fin 6), ?_, ?_, ?_⟩
  · refine ⟨show ¬ @Eq (Fin 6) _ _ by decide, show ¬ @Eq (Fin 6) _ _ by decide,
      show ¬ @Eq (Fin 6) _ _ by decide, ?_, ?_, ?_, by decide, by decide⟩ <;>
      exact Prod.ext (Fin.ext (by decide +kernel)) (by decide +kernel)
  · decide +kernel
  · decide +kernel

open UnorientedDiagram in
/-- The second slide. -/
theorem isReidemeisterThree_slidWord :
    slidWord.closureDiagram.IsReidemeisterThree kinkedFiveTwo := by
  refine ⟨by decide +kernel, (4 : Fin 6), (2 : Fin 6), (5 : Fin 6), 3, 3, 2,
    (Equiv.refl (Fin 6)), ?_, ?_, ?_⟩
  · refine ⟨show ¬ @Eq (Fin 6) _ _ by decide, show ¬ @Eq (Fin 6) _ _ by decide,
      show ¬ @Eq (Fin 6) _ _ by decide, ?_, ?_, ?_, by decide, by decide⟩ <;>
      exact Prod.ext (Fin.ext (by decide +kernel)) (by decide +kernel)
  · decide +kernel
  · decide +kernel

/-- The code with one kink has one component. -/
theorem isKnotDiagram_kinkedFiveTwo : kinkedFiveTwo.IsKnotDiagram :=
  (isReidemeisterThree_slidWord.toUnoriented.numComponents_eq.trans
    isReidemeisterThree_word.toUnoriented.numComponents_eq).trans word_isKnotDiagram

/-- The removal of the kink. -/
theorem isReidemeisterOne_kinkedFiveTwo :
    kinkedFiveTwo.IsReidemeisterOne LinkDiagram.fiveTwo := by
  obtain ⟨K, hK⟩ := KnotExample.exists_fiveTwo_isProjectionOf
  refine ⟨(2 : Fin 6), 3, (![4, 5, 3, 0, 1] : Fin 5 → Fin 6),
    show kinkedFiveTwoEdge (2, 3) = (2, 3 + 1) by decide, ⟨show Function.Injective (![4, 5, 3, 0,
        1] : Fin 5 → Fin 6) by decide,
      ?_, fun x => ?_, (hK.represents.numComponents_eq.trans K.2).trans
        isKnotDiagram_kinkedFiveTwo.symm⟩, by decide⟩
  · show ∀ c : Fin 6, c ∈ Set.range (![4, 5, 3, 0, 1] : Fin 5 → Fin 6) ↔ c ∉ ({2} : Finset (Fin 6))
    decide
  · rw [UnorientedDiagram.mem_closureUnder_passThrough_iff]
    let t : Fin 6 × Fin 4 → Fin 6 × Fin 4 :=
      fun u => if u.1 ∈ ({2} : Finset (Fin 6)) then (u.1, u.2 + 2) else u
    let G : Setoid (Fin 6 × Fin 4) :=
      UnorientedDiagram.throughSetoid kinkedFiveTwo.toUnorientedDiagram
        ({2} : Finset (Fin 6))
    have he : ∀ u, G u (kinkedFiveTwoEdge u) := fun u => .rel _ _ (.inl rfl)
    have ht : ∀ u, G u (t u) := fun u => .rel _ _ (.inr rfl)
    have h : ∀ x : Fin 5 × Fin 4,
        let y : Fin 6 × Fin 4 := Prod.map ![4, 5, 3, 0, 1] id x
        let z : Fin 6 × Fin 4 := Prod.map ![4, 5, 3, 0, 1] id (LinkDiagram.fiveTwoEdge x)
        z = kinkedFiveTwoEdge y ∨ z = kinkedFiveTwoEdge
          (t (kinkedFiveTwoEdge (t (kinkedFiveTwoEdge y)))) := by decide
    have key : ∀ y z : Fin 6 × Fin 4, z = kinkedFiveTwoEdge y ∨ z = kinkedFiveTwoEdge
        (t (kinkedFiveTwoEdge (t (kinkedFiveTwoEdge y)))) → G y z := by
      rintro y z (rfl | rfl)
      · exact he y
      · exact .trans _ _ _ (he _) (.trans _ _ _ (ht _) (.trans _ _ _ (he _)
          (.trans _ _ _ (ht _) (he _))))
    exact key _ _ (h x)

/-- The code with one kink has eight faces. -/
theorem numFaces_kinkedFiveTwo : kinkedFiveTwo.numFaces = 8 := by
  let f : Fin 6 × Fin 4 → Fin 6 × Fin 4 := fun x =>
    ((kinkedFiveTwoEdge x).1, (kinkedFiveTwoEdge x).2 + 1)
  let face : Fin 6 × Fin 4 → Fin 8 := fun x => ![![0, 1, 2, 3], ![2, 1, 4, 3], ![5, 0, 6, 0],
    ![4, 1, 0, 7], ![4, 6, 0, 3], ![0, 6, 4, 7]] x.1 x.2
  let first : Fin 8 → Fin 6 × Fin 4 :=
    ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 2), (2, 0), (2, 2), (3, 3)]
  have hlab : ∀ x, face (f x) = face x := by decide
  have hfirst : ∀ i, face (first i) = i := by decide
  have hreach : ∀ x, ∃ k : Fin 6, f^[k] (first (face x)) = x := by decide +kernel
  have hf : Function.Injective f := by unfold Function.Injective; decide +kernel
  let G : Setoid (Fin 6 × Fin 4) := generatedSetoid f id
  have hc : ∀ x y, G x y → face x = face y := fun x y h => by
    induction h with
    | rel a b h => rcases h with rfl | rfl <;> simp [hlab]
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  have hx : ∀ x, G (first (face x)) x := fun x => by
    obtain ⟨k, hk⟩ := hreach x
    refine hk ▸ ?_
    rw [show face (f^[k] (first (face x))) = face x from congrArg face hk]
    induction (k : ℕ) with
    | zero => exact .refl _
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact .trans _ _ _ ih (.rel _ _ (.inl rfl))
  refine (numClassesUnder_eq_card_quotient (f := f) hf Function.injective_id).trans ?_
  rw [← Nat.card_fin 8]
  exact Nat.card_congr ⟨Quotient.lift face hc, fun i => Quotient.mk G (first i),
    fun z => Quotient.inductionOn z fun x => Quotient.sound (hx x), hfirst⟩

/-- The closed word is Reidemeister equivalent to the alternating code of `5₂`. -/
theorem reidemeisterEquiv_word :
    word.closureDiagram.ReidemeisterEquiv LinkDiagram.fiveTwo := by
  have hP : ∀ w : BraidWord 3, w.closureDiagram.IsPlanar := fun w =>
    let ⟨_, _, _, hM⟩ := w.exists_represents_closureDiagram (by norm_num)
    hM.isPlanar
  obtain ⟨K, hK⟩ := KnotExample.exists_fiveTwo_isProjectionOf
  have euler : ∀ D : UnorientedDiagram, D.numFaces = 8 → D.numCrossings = 6 →
      D.numFreeCircles = 0 → D.IsConnected → D.IsPlanar := fun D h₁ h₂ h₃ h₄ => by
    unfold UnorientedDiagram.IsConnected UnorientedDiagram.numPieces at h₄
    unfold UnorientedDiagram.IsPlanar
    omega
  have hk : kinkedFiveTwo.IsPlanar :=
    euler _ numFaces_kinkedFiveTwo rfl rfl isKnotDiagram_kinkedFiveTwo.isConnected
  refine .trans _ slidWord.closureDiagram _ (.rel _ _ (.inr ⟨_, _, LinkDiagram.isIso_refl _,
      LinkDiagram.isIso_refl _, hP _, hP _,
    .inl (.inr (.inr isReidemeisterThree_word))⟩)) ?_
  exact .trans _ kinkedFiveTwo _ (.rel _ _ (.inr ⟨_, _, LinkDiagram.isIso_refl _,
      LinkDiagram.isIso_refl _, hP _, hk,
    .inl (.inr (.inr isReidemeisterThree_slidWord))⟩)) (.rel _ _ (.inr ⟨_, _,
        LinkDiagram.isIso_refl _, LinkDiagram.isIso_refl _, hk,
    hK.isPlanar, .inl (.inl isReidemeisterOne_kinkedFiveTwo)⟩))

end Canon.FiveTwo
