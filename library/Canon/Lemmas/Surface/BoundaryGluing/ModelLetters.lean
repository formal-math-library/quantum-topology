/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.BoundaryGluing.ModelCircles
import Canon.Lemmas.Surface.BoundaryGluing.ThirdsLetters

/-!
# The letters of the large boundary circle of the model

Let `p` be a map of the disc with bands `Surface.BandModel.loneCarrier g (a + 2 * b + d)` into a
space `X` under which the bands `Surface.BandModel.gluedBand g sg` become bands `bX` over the
image of the disc with sides glued in thirds (`Surface.IsBandGluing`): the lone bands of the
folded circles and of the tubes are glued, the bands of the handles and of the free circles are
not.  After the cut into thirds the image is a disc with bands
(`Surface.IsBandGluing.thirdsCore`, `Surface.IsBandGluing.cutBand`), and the image of the large
boundary circle `Surface.BandModel.outerChain` of the model, each of its arcs cut into three,
reads the letters `Surface.gluingLetters` off these bands, one by one.

## Main results

* `Surface.forall₂_isBandLetter_gluingLetters`: the thirds of the arcs of the image of the large
  boundary circle read the letters `Surface.gluingLetters g a sg d`.
-/

open Set Function

noncomputable section

namespace Surface

open BandModel

variable {X : Type*} [TopologicalSpace X] {g a b d : ℕ}

/-! ### The bands of the model -/

namespace BandModel

/-- The band `V` of a handle, as a band of the model. -/
theorem gluedBand_inl_inl (sg : Fin b → Bool) (j : Fin g) :
    gluedBand g sg (Sum.inl (Sum.inl j) : (Fin g ⊕ Fin g) ⊕ GluingIndex a b d) =
      bandV (g + (a + 2 * b + d)) (Fin.castAdd (a + 2 * b + d) j) := rfl

/-- The band `H` of a handle, as a band of the model. -/
theorem gluedBand_inl_inr (sg : Fin b → Bool) (j : Fin g) :
    gluedBand g sg (Sum.inl (Sum.inr j) : (Fin g ⊕ Fin g) ⊕ GluingIndex a b d) =
      bandH (g + (a + 2 * b + d)) (Fin.castAdd (a + 2 * b + d) j) := rfl

/-- The band of a boundary circle which is not run through backwards is its lone band. -/
theorem gluedBand_inr_of_not_isFlipped {sg : Fin b → Bool} {κ : GluingIndex a b d}
    (hκ : κ.isFlipped sg = false) :
    gluedBand g sg (Sum.inr κ) =
      bandH (g + (a + 2 * b + d)) (Fin.natAdd g (GluingIndex.equivFin a b d κ)) := by
  show (if κ.isFlipped sg then _ else _) = _
  rw [hκ]
  rfl

/-- The band of a boundary circle which is run through backwards is its lone band
reflected. -/
theorem gluedBand_inr_of_isFlipped {sg : Fin b → Bool} {κ : GluingIndex a b d}
    (hκ : κ.isFlipped sg = true) :
    gluedBand g sg (Sum.inr κ) =
      (bandH (g + (a + 2 * b + d)) (Fin.natAdd g (GluingIndex.equivFin a b d κ))).comp
        flipSquare := by
  show (if κ.isFlipped sg then _ else _) = _
  rw [hκ]
  rfl

end BandModel

namespace GluingIndex

/-- A boundary circle whose band is run through backwards is glued. -/
theorem mem_glued_of_isFlipped {sg : Fin b → Bool} {κ : GluingIndex a b d}
    (hκ : κ.isFlipped sg = true) : κ ∈ (glued : Set (GluingIndex a b d)) := by
  rintro i rfl
  simp [isFlipped] at hκ

end GluingIndex

/-! ### The letters, arc by arc -/

/-- The letters of the thirds of the eight arcs of the large boundary circle in a handle, arc by
arc. -/
private def handleTriples (j : Fin g) :
    List (List (FreeGroup ((Fin g ⊕ Fin g) ⊕ GluingIndex a b d))) :=
  [[1, FreeGroup.of (Sum.inl (Sum.inr j)), 1], [1, 1, 1],
    [1, (FreeGroup.of (Sum.inl (Sum.inl j)))⁻¹, 1], [1, 1, 1],
    [1, (FreeGroup.of (Sum.inl (Sum.inr j)))⁻¹, 1], [1, 1, 1],
    [1, FreeGroup.of (Sum.inl (Sum.inl j)), 1], [1, 1, 1]]

/-- The letters of the thirds of the arcs of a handle, arc after arc, are the letters of the
handle. -/
private theorem flatten_handleTriples (j : Fin g) :
    (handleTriples j : List (List (FreeGroup ((Fin g ⊕ Fin g) ⊕ GluingIndex a b d)))).flatten =
      handleLetters j := rfl

/-- The letters of the thirds of the four arcs of the large boundary circle at the lone band of
a boundary circle, arc by arc. -/
private def loneTriples (sg : Fin b → Bool) :
    GluingIndex a b d → List (List (FreeGroup ((Fin g ⊕ Fin g) ⊕ GluingIndex a b d)))
  | Sum.inr (Sum.inr i) =>
    [[1, FreeGroup.of (Sum.inr (Sum.inr (Sum.inr i))), 1], [1, 1, 1], [1, 1, 1], [1, 1, 1]]
  | κ =>
    if κ.isFlipped sg then
      [[(FreeGroup.of (Sum.inr κ.partner))⁻¹, 1, (FreeGroup.of (Sum.inr κ))⁻¹],
        [1, 1, 1], [1, 1, 1], [1, 1, 1]]
    else
      [[FreeGroup.of (Sum.inr κ), 1, FreeGroup.of (Sum.inr κ.partner)],
        [1, 1, 1], [1, 1, 1], [1, 1, 1]]

/-- The letters of the thirds of the arcs at the lone band of a boundary circle, arc after arc, are
the letters of that lone band. -/
private theorem flatten_loneTriples (sg : Fin b → Bool) (κ : GluingIndex a b d) :
    (loneTriples sg κ : List (List (FreeGroup ((Fin g ⊕ Fin g) ⊕ GluingIndex a b d)))).flatten =
      loneLetters sg κ := by
  rcases κ with i | p | i
  · simp only [loneTriples, loneLetters]
    split_ifs <;> rfl
  · simp only [loneTriples, loneLetters]
    split_ifs <;> rfl
  · rfl

/-- Flattening commutes with `flatMap`. -/
private theorem flatten_flatMap' {α β : Type*} (l : List α) (f : α → List (List β)) :
    (l.flatMap f).flatten = l.flatMap fun x => (f x).flatten := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.flatMap_cons, ih]

/-- Two related lists and a list related to the second give a list related to the first. -/
private theorem forall₂_comp' {α β γ : Type*} {R : α → β → Prop} {Q : β → γ → Prop}
    {S : α → γ → Prop} (hS : ∀ x y z, R x y → Q y z → S x z) :
    ∀ {l₁ : List α} {l₂ : List β} {l₃ : List γ}, List.Forall₂ R l₁ l₂ → List.Forall₂ Q l₂ l₃ →
      List.Forall₂ S l₁ l₃
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons h₁ t₁, .cons h₂ t₂ => .cons (hS _ _ _ h₁ h₂) (forall₂_comp' hS t₁ t₂)

section Letters

variable (p : C(↥(loneCarrier g (a + 2 * b + d)), X)) {sg : Fin b → Bool}
  {bX : (Fin g ⊕ Fin g) ⊕ GluingIndex a b d → C(unitInterval × unitInterval, X)}
  (hbX : ∀ j z (hz : gluedBand g sg j z ∈ loneCarrier g (a + 2 * b + d)),
    bX j z = p ⟨gluedBand g sg j z, hz⟩)
  (h : IsBandGluing (p '' {x | (x : ℂ × ℝ) ∈ range disc}) bX (Sum.inr '' GluingIndex.glued)
    (Sum.map id GluingIndex.partner))

/-- The thirds of the image of the model arc `e` read the letters `ws`. -/
private def ReadsTriple (e : C(unitInterval, ℂ × ℝ))
    (ws : List (FreeGroup ((Fin g ⊕ Fin g) ⊕ GluingIndex a b d))) : Prop :=
  ∀ c : C(unitInterval, X),
    (∀ s (hs : e s ∈ loneCarrier g (a + 2 * b + d)), c s = p ⟨e s, hs⟩) →
    List.Forall₂ (IsBandLetter
        (IsBandGluing.thirdsCore (p '' {x | (x : ℂ × ℝ) ∈ range disc}) bX
          (Sum.inr '' GluingIndex.glued)) h.cutBand)
      (subdivideArc 3 c) ws

include hbX in
/-- The image of a line `s = const` of a band of the model is the line of its image. -/
private theorem apply_eq_of_gluedBand {e : C(unitInterval, ℂ × ℝ)} {c : C(unitInterval, X)}
    (hc : ∀ s (hs : e s ∈ loneCarrier g (a + 2 * b + d)), c s = p ⟨e s, hs⟩)
    {j : (Fin g ⊕ Fin g) ⊕ GluingIndex a b d} {z : unitInterval × unitInterval}
    {t : unitInterval} (he : e t = gluedBand g sg j z) : c t = bX j z := by
  have hz := gluedBand_mem_loneCarrier g sg j z
  rw [hbX j z hz, hc t (by rw [he]; exact hz)]
  exact congrArg p (Subtype.ext he)

/-- The image of an arc of the disc reads trivial letters. -/
private theorem readsTriple_arc (i : Fin (g + (a + 2 * b + d))) (k : ℕ) :
    ReadsTriple p h (arc (g + (a + 2 * b + d)) i k) [1, 1, 1] := by
  intro c hc
  refine h.forall₂_isBandLetter_of_subset ?_
  rintro _ ⟨s, rfl⟩
  have hs : arc (g + (a + 2 * b + d)) i k s ∈ range disc := ⟨_, rfl⟩
  exact ⟨⟨_, Or.inl hs⟩, hs, (hc s (Or.inl hs)).symm⟩

/-- The bands of the handles are not glued. -/
private theorem inl_notMem_glued (x : Fin g ⊕ Fin g) :
    (Sum.inl x : (Fin g ⊕ Fin g) ⊕ GluingIndex a b d) ∉
      (Sum.inr '' (GluingIndex.glued : Set (GluingIndex a b d))) := by
  rintro ⟨κ, -, hκ⟩
  exact Sum.inr_ne_inl hκ

include hbX in
/-- The letters of the thirds of the eight arcs of the image of the large boundary circle in a
handle. -/
private theorem forall₂_readsTriple_handleChain (j : Fin g) :
    List.Forall₂ (ReadsTriple p h)
      (handleChain (g + (a + 2 * b + d)) (Fin.castAdd (a + 2 * b + d) j)) (handleTriples j) := by
  refine .cons ?_ (.cons (readsTriple_arc p h _ 5) (.cons ?_ (.cons (readsTriple_arc p h _ 3)
    (.cons ?_ (.cons (readsTriple_arc p h _ 1) (.cons ?_ (.cons (readsTriple_arc p h _ 7)
      .nil)))))))
  · intro c hc
    exact h.forall₂_isBandLetter_of_notMem (inl_notMem_glued _) (s₀ := 1) fun t =>
      apply_eq_of_gluedBand p hbX hc (j := Sum.inl (Sum.inr j)) (z := (1, t)) rfl
  · intro c hc
    exact h.forall₂_isBandLetter_symm_of_notMem (inl_notMem_glued _) (s₀ := 0) fun t =>
      apply_eq_of_gluedBand p hbX hc (j := Sum.inl (Sum.inl j))
        (z := (0, unitInterval.symm t)) rfl
  · intro c hc
    exact h.forall₂_isBandLetter_symm_of_notMem (inl_notMem_glued _) (s₀ := 0) fun t =>
      apply_eq_of_gluedBand p hbX hc (j := Sum.inl (Sum.inr j))
        (z := (0, unitInterval.symm t)) rfl
  · intro c hc
    exact h.forall₂_isBandLetter_of_notMem (inl_notMem_glued _) (s₀ := 1) fun t =>
      apply_eq_of_gluedBand p hbX hc (j := Sum.inl (Sum.inl j)) (z := (1, t)) rfl

include hbX in
/-- The letters of the thirds of the four arcs of the image of the large boundary circle at the
lone band of a boundary circle. -/
private theorem forall₂_readsTriple_loneChain (κ : GluingIndex a b d) :
    List.Forall₂ (ReadsTriple p h)
      (loneChain (g + (a + 2 * b + d)) (Fin.natAdd g (GluingIndex.equivFin a b d κ)))
      (loneTriples sg κ) := by
  have key : ∀ ws : List (FreeGroup ((Fin g ⊕ Fin g) ⊕ GluingIndex a b d)),
      ReadsTriple p h ((bandH (g + (a + 2 * b + d))
        (Fin.natAdd g (GluingIndex.equivFin a b d κ))).comp squareRight) ws →
      List.Forall₂ (ReadsTriple p h)
        (loneChain (g + (a + 2 * b + d)) (Fin.natAdd g (GluingIndex.equivFin a b d κ)))
        [ws, [1, 1, 1], [1, 1, 1], [1, 1, 1]] := fun ws hws =>
    .cons hws (.cons (readsTriple_arc p h _ 5) (.cons (readsTriple_arc p h _ 6)
      (.cons (readsTriple_arc p h _ 7) .nil)))
  -- the outer side of the lone band, forwards or backwards on the band of the model
  have hfwd : κ.isFlipped sg = false → ∀ c : C(unitInterval, X),
      (∀ s (hs : (bandH (g + (a + 2 * b + d))
        (Fin.natAdd g (GluingIndex.equivFin a b d κ))).comp squareRight s ∈
          loneCarrier g (a + 2 * b + d)), c s = p ⟨_, hs⟩) →
      ∀ t, c t = bX (Sum.inr κ) (1, t) := fun hκ c hc t =>
    apply_eq_of_gluedBand p hbX hc (j := Sum.inr κ) (z := (1, t)) (by
      rw [gluedBand_inr_of_not_isFlipped hκ]
      rfl)
  have hbwd : κ.isFlipped sg = true → ∀ c : C(unitInterval, X),
      (∀ s (hs : (bandH (g + (a + 2 * b + d))
        (Fin.natAdd g (GluingIndex.equivFin a b d κ))).comp squareRight s ∈
          loneCarrier g (a + 2 * b + d)), c s = p ⟨_, hs⟩) →
      ∀ t, c t = bX (Sum.inr κ) (1, unitInterval.symm t) := fun hκ c hc t =>
    apply_eq_of_gluedBand p hbX hc (j := Sum.inr κ) (z := (1, unitInterval.symm t)) (by
      rw [gluedBand_inr_of_isFlipped hκ]
      show _ = bandH _ _ (1, unitInterval.symm (unitInterval.symm t))
      rw [unitInterval.symm_symm]
      rfl)
  have hglued : ∀ κ' : GluingIndex a b d, κ' ∈ (GluingIndex.glued : Set (GluingIndex a b d)) →
      (Sum.inr κ' : (Fin g ⊕ Fin g) ⊕ GluingIndex a b d) ∈
        Sum.inr '' (GluingIndex.glued : Set (GluingIndex a b d)) := fun κ' hκ' => ⟨κ', hκ', rfl⟩
  have hfold : ∀ κ' : GluingIndex a b d, (∀ i, κ' ≠ Sum.inr (Sum.inr i)) →
      κ' = κ → List.Forall₂ (ReadsTriple p h)
        (loneChain (g + (a + 2 * b + d)) (Fin.natAdd g (GluingIndex.equivFin a b d κ)))
        (if κ.isFlipped sg then
          [[(FreeGroup.of (Sum.inr κ.partner))⁻¹, 1, (FreeGroup.of (Sum.inr κ))⁻¹],
            [1, 1, 1], [1, 1, 1], [1, 1, 1]]
        else
          [[FreeGroup.of (Sum.inr κ), 1, FreeGroup.of (Sum.inr κ.partner)],
            [1, 1, 1], [1, 1, 1], [1, 1, 1]]) := by
    rintro κ' hκ' rfl
    cases hκ : κ'.isFlipped sg
    · rw [if_neg (by simp)]
      exact key _ fun c hc => h.forall₂_isBandLetter_of_mem (hglued κ' hκ') (hfwd hκ c hc)
    · rw [if_pos rfl]
      exact key _ fun c hc => h.forall₂_isBandLetter_symm_of_mem (hglued κ' hκ') (hbwd hκ c hc)
  rcases κ with i | q | i
  · exact hfold _ (fun i => by simp) rfl
  · exact hfold _ (fun i => by simp) rfl
  · refine key _ fun c hc => h.forall₂_isBandLetter_of_notMem ?_ (hfwd rfl c hc)
    rintro ⟨κ', hκ', e⟩
    exact hκ' i (Sum.inr_injective e)

include hbX in
/-- **The letters of the large boundary circle.**  Let the bands of the model become, under the
map `p`, bands over the image of the disc with sides glued in thirds, the glued bands being the
lone bands of the folded circles and of the tubes.  If the arcs of the list `arcs` are the images
of the arcs of the large boundary circle of the model, then their thirds read the letters
`Surface.gluingLetters g a sg d` off the bands of the disc with flaps. -/
theorem forall₂_isBandLetter_gluingLetters {arcs : List C(unitInterval, X)}
    (harcs : List.Forall₂ (fun (c : C(unitInterval, X)) (e : C(unitInterval, ℂ × ℝ)) =>
        ∀ s (hs : e s ∈ loneCarrier g (a + 2 * b + d)), c s = p ⟨e s, hs⟩)
      arcs (outerChain g (a + 2 * b + d))) :
    List.Forall₂ (IsBandLetter
        (IsBandGluing.thirdsCore (p '' {x | (x : ℂ × ℝ) ∈ range disc}) bX
          (Sum.inr '' GluingIndex.glued)) h.cutBand)
      (arcs.flatMap (subdivideArc 3)) (gluingLetters g a sg d) := by
  -- the letters of the model arcs, arc by arc
  have h1 : List.Forall₂ (ReadsTriple p h) (outerChain g (a + 2 * b + d))
      (((List.finRange g).flatMap handleTriples) ++
        (List.finRange (a + 2 * b + d)).flatMap fun k =>
          loneTriples sg ((GluingIndex.equivFin a b d).symm k)) := by
    refine List.rel_append
      (List.rel_flatMap (List.forall₂_same.2 fun _ _ => rfl) ?_)
      (List.rel_flatMap (List.forall₂_same.2 fun _ _ => rfl) ?_)
    · rintro j _ rfl
      exact forall₂_readsTriple_handleChain p hbX h j
    · rintro k _ rfl
      have h2 := forall₂_readsTriple_loneChain p hbX h ((GluingIndex.equivFin a b d).symm k)
      rwa [Equiv.apply_symm_apply] at h2
  -- the thirds of the arcs
  have h2 := forall₂_comp' (fun c e ws (hc : ∀ s (hs : e s ∈ loneCarrier g (a + 2 * b + d)),
    c s = p ⟨e s, hs⟩) (he : ReadsTriple p h e ws) => he c hc) harcs h1
  have h3 := List.rel_flatten (List.forall₂_map_left_iff.2 h2)
  have h4 : (((List.finRange g).flatMap handleTriples) ++
      (List.finRange (a + 2 * b + d)).flatMap fun k =>
        loneTriples sg ((GluingIndex.equivFin a b d).symm k)).flatten =
      gluingLetters g a sg d := by
    rw [List.flatten_append, flatten_flatMap', flatten_flatMap']
    simp only [flatten_handleTriples, flatten_loneTriples]
    rfl
  rw [h4] at h3
  exact h3

end Letters

end Surface
