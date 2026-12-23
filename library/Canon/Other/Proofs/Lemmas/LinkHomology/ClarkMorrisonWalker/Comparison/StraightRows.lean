import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.DisorientedLayerSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.ThirdMoveRows

/-!
# The rows of a third move at a straight oriented state

Let the layer of the isotopy be disoriented and the first corner negative, so that the oriented
state `O` is straight. Followed into the state with all three corners changed, the component from
`O` to the oriented state after the slide and that at the normal state agree, up to sign, with the
component at that state behind saddles.

## Main results

* `ClarkMorrisonWalker.straight_disoriented`, `ClarkMorrisonWalker.straight_disoriented_image`;
* `ClarkMorrisonWalker.straight_edgeSign`;
* `ClarkMorrisonWalker.straightRowOriented_eq`, `ClarkMorrisonWalker.straightRowNormal_eq`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram
open Triangle (ofThree)

/-- The corners of the triangle and the crossings off it. -/
theorem corner_cases {D D' : LinkDiagram} (M : ReidemeisterThreeData D D')
    (x : Fin D.numCrossings) :
    x = M.crossingA ∨ x = M.crossingB ∨ x = M.crossingC ∨ ∀ j, M.corner j ≠ x := by
  by_cases h : ∀ j, M.corner j ≠ x
  · exact .inr (.inr (.inr h))
  push Not at h
  obtain ⟨j, rfl⟩ := h
  fin_cases j
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (.inl rfl))]

variable {R : Type} [CommRing R] {ω : Rˣ} {D D' : LinkDiagram} {M : ReidemeisterThreeData D D'}
  (hc : D.isPositive M.crossingC = true) (hA : D.isPositive M.crossingA = false)
  {O : Finset (Fin D.numCrossings)} (hO : ∀ x, ¬IsDisorientedAt D O x)

include hc hA hO

/-- The oriented state is straight: of the corners it contains the first alone. -/
theorem straight_isStraight :
    M.crossingA ∈ O ∧ M.crossingB ∉ O ∧ M.crossingC ∉ O ∧ (ofThree M).IsStraight O ∧
      (ofThree M).toggle O = insert M.crossingB (O.erase M.crossingA) := by
  have hB : D.isPositive M.crossingB = true := by rw [M.isPositive_crossingB hc, hA]; rfl
  have hm := IsOrientedState.mem_iff (B := O) hO
  have h₀ : M.crossingA ∈ O := (hm _).2 hA
  have h₁ : M.crossingB ∉ O := fun e => by simp [(hm _).1 e] at hB
  have h₂ : M.crossingC ∉ O := fun e => by simp [(hm _).1 e] at hc
  have hst : (ofThree M).IsStraight O := (three_isStraight_iff M).2 ⟨h₂, h₀, h₁⟩
  exact ⟨h₀, h₁, h₂, hst, three_toggle_eq M hst⟩

/-- A state that agrees with the oriented one off the triangle is disoriented only at the corners
that it has changed, and so is its image. -/
theorem straight_disoriented_off {X : Finset (Fin D.numCrossings)}
    (hX : ∀ x, x ≠ M.crossingA → x ≠ M.crossingB → x ≠ M.crossingC → (x ∈ X ↔ x ∈ O)) :
    (∀ x, IsDisorientedAt D X x ↔ x = M.crossingA ∧ M.crossingA ∉ X ∨
      x = M.crossingB ∧ M.crossingB ∈ X ∨ x = M.crossingC ∧ M.crossingC ∈ X) ∧
    ∀ x, IsDisorientedAt D' (X.image (ofThree M).position) ((ofThree M).position x) ↔
      x = M.crossingA ∧ M.crossingA ∈ X ∨ x = M.crossingB ∧ M.crossingB ∉ X ∨
        x = M.crossingC ∧ M.crossingC ∈ X := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  have hB : D.isPositive M.crossingB = true := by rw [M.isPositive_crossingB hc, hA]; rfl
  set p := (ofThree M).position
  have hA' : D'.isPositive (p M.crossingA) = true := (M.isPositive_position 0).trans hB
  have hB' : D'.isPositive (p M.crossingB) = false := (M.isPositive_position 1).trans hA
  have hC' : D'.isPositive (p M.crossingC) = true := (M.isPositive_position 2).trans hc
  have hmem : ∀ x, (p x ∈ X.image p) ↔ x ∈ X := fun x => p.injective.mem_finset_image
  constructor <;> intro x <;> rcases corner_cases M x with rfl | rfl | rfl | hx
  all_goals try simp [IsDisorientedAt, hmem, hA, hB, hc, hA', hB', hC', hab, hac, hbc, hab.symm,
    hac.symm, hbc.symm]
  all_goals
    have h₀ : x ≠ M.crossingA := fun e => hx 0 e.symm
    have h₁ : x ≠ M.crossingB := fun e => hx 1 e.symm
    have h₂ : x ≠ M.crossingC := fun e => hx 2 e.symm
    have he : D'.isPositive (p x) = D.isPositive x := M.isPositive_of_forall_ne hx
    have := IsOrientedState.mem_iff (B := O) hO x
    cases hp : D.isPositive x <;> simp_all

/-- Where the states above the oriented and the normal one are disoriented. -/
theorem straight_disoriented :
    (∀ x, IsDisorientedAt D (insert M.crossingC O) x ↔ x = M.crossingC) ∧
    ∀ x, IsDisorientedAt D (insert M.crossingC (O.erase M.crossingA)) x ↔
      x = M.crossingA ∨ x = M.crossingC := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  obtain ⟨hAO, hBO, hCO, -, -⟩ := straight_isStraight hc hA hO
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [(straight_disoriented_off hc hA hO fun y _ _ hy => by simp [hy]).1 x]
    simp [hAO, hBO, hac, hbc]
  · rw [(straight_disoriented_off hc hA hO fun y hy _ hy' => by simp [hy, hy']).1 x]
    simp [hBO, hac, hbc]

/-- Where the images are disoriented. -/
theorem straight_disoriented_image :
    (∀ y, ¬IsDisorientedAt D'
      ((insert M.crossingB (O.erase M.crossingA)).image (ofThree M).position) y) ∧
    (∀ x, IsDisorientedAt D' ((insert M.crossingC (O.erase M.crossingA)).image (ofThree M).position)
      ((ofThree M).position x) ↔ x = M.crossingB ∨ x = M.crossingC) ∧
    ∀ x, IsDisorientedAt D'
      ((insert M.crossingC (insert M.crossingB (O.erase M.crossingA))).image (ofThree M).position)
      ((ofThree M).position x) ↔ x = M.crossingC := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  obtain ⟨hAO, hBO, hCO, -, -⟩ := straight_isStraight hc hA hO
  refine ⟨fun y => ?_, fun x => ?_, fun x => ?_⟩
  · obtain ⟨x, rfl⟩ := (ofThree M).position.surjective y
    rw [(straight_disoriented_off hc hA hO fun y h₁ h₂ _ => by simp [h₁, h₂]).2 x]
    simp [hCO, hab, hbc.symm]
  · rw [(straight_disoriented_off hc hA hO fun y hy _ hy' => by simp [hy, hy']).2 x]
    simp [hBO, hac, hbc]
  · rw [(straight_disoriented_off hc hA hO fun y h₁ h₂ h₃ => by simp [h₁, h₂, h₃]).2 x]
    simp [hac, hab, hbc]

/-- The signs of the edges from the oriented and from the normal state and from their images. -/
theorem straight_edgeSign :
    edgeSign D O (insert M.crossingC O) = 1 ∧
    edgeSign D (insert M.crossingC (O.erase M.crossingA)) (insert M.crossingC O) = -1 ∧
    edgeSign D' ((insert M.crossingB (O.erase M.crossingA)).image (ofThree M).position)
      ((insert M.crossingC (insert M.crossingB (O.erase M.crossingA))).image
        (ofThree M).position) = 1 ∧
    edgeSign D' ((insert M.crossingC (O.erase M.crossingA)).image (ofThree M).position)
      ((insert M.crossingC (insert M.crossingB (O.erase M.crossingA))).image
        (ofThree M).position) = -1 := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  obtain ⟨hAO, hBO, hCO, -, -⟩ := straight_isStraight hc hA hO
  obtain ⟨-, hN⟩ := straight_disoriented hc hA hO
  obtain ⟨ht, hN', -⟩ := straight_disoriented_image hc hA hO
  set p := (ofThree M).position
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [edgeSign_insert_eq hCO,
      Finset.filter_false_of_mem fun x _ e => (M.lt_crossingC (ne_of_gt e.1)).not_gt e.1]
    rfl
  · rw [show insert M.crossingC O = insert M.crossingA (insert M.crossingC (O.erase M.crossingA))
        by rw [Finset.insert_comm, Finset.insert_erase hAO],
      edgeSign_insert_eq (by simp [hac]), show Finset.univ.filter _ = {M.crossingC} from ?_]
    · rfl
    · ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hN]
      exact ⟨fun e => e.2.resolve_left e.1.ne',
        fun e => by subst e; exact ⟨M.lt_crossingC hac, .inr rfl⟩⟩
  · rw [Finset.image_insert (⇑p) M.crossingC (insert M.crossingB (O.erase M.crossingA)),
      edgeSign_insert_eq (fun e => by
        simp [p.injective.mem_finset_image, hbc.symm, hCO] at e),
      Finset.filter_false_of_mem fun x _ e => ht x e.2]
    rfl
  · rw [Finset.insert_comm M.crossingC M.crossingB (O.erase M.crossingA),
      Finset.image_insert (⇑p) M.crossingB (insert M.crossingC (O.erase M.crossingA)),
      edgeSign_insert_eq (fun e => by simp [p.injective.mem_finset_image, hbc, hBO] at e),
      show Finset.univ.filter _ = {p M.crossingC} from ?_]
    · rfl
    · ext y
      obtain ⟨x, rfl⟩ := p.surjective y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hN',
        p.injective.eq_iff]
      exact ⟨fun e => e.2.resolve_left fun e' => e.1.ne (by rw [e']),
        fun e => by subst e; exact ⟨M.lt_crossingC hbc, .inr rfl⟩⟩

variable {g : ∀ B A, StateHom (D := D) (D' := D) R ω B A}
  {g' : ∀ B B', StateHom (D := D) (D' := D') R ω B B'}
  (hg : ∀ B A, (ofThree M).InSummand B →
    Triangle.IsEntryOf R ω ((ofThree M).IsRetractEntry R B A) (g B A))
  (hg' : ∀ B B', (ofThree M).InSummand B →
    Triangle.IsEntryOf R ω ((ofThree M).IsSlideEntry R B B') (g' B B'))
  (hrow' : ∀ B C, (ofThree M).InSummand B → ∑ B', g' B B' ≫ edgeMap ω D' B' C =
    ∑ B₁ ∈ Finset.univ.filter (ofThree M).InSummand,
      (∑ A, g B A ≫ edgeMap ω D A B₁) ≫ g' B₁ C)

include hg hg' hrow'

/-- From the oriented state into the image of the state with all corners changed. -/
theorem straightRowOriented_eq
    (hgd : ∀ B C, (ofThree M).InSummand B → ∑ A, g B A ≫ edgeMap ω D A C =
      ∑ B₁ ∈ Finset.univ.filter (ofThree M).InSummand,
        (∑ A, g B A ≫ edgeMap ω D A B₁) ≫ g B₁ C) :
    g' O ((insert M.crossingB (O.erase M.crossingA)).image (ofThree M).position) ≫
        edgeMap ω D' ((insert M.crossingB (O.erase M.crossingA)).image (ofThree M).position)
          ((insert M.crossingC (insert M.crossingB (O.erase M.crossingA))).image
            (ofThree M).position) ≫
        edgeMap ω D'
          ((insert M.crossingC (insert M.crossingB (O.erase M.crossingA))).image
            (ofThree M).position)
          ((insert M.crossingC (insert M.crossingB O)).image (ofThree M).position) =
      -(edgeMap ω D O (insert M.crossingC O) ≫
        edgeMap ω D (insert M.crossingC O) (insert M.crossingC (insert M.crossingB O)) ≫
        g' (insert M.crossingC (insert M.crossingB O))
          ((insert M.crossingC (insert M.crossingB O)).image (ofThree M).position)) := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  obtain ⟨hAO, hBO, hCO, hst, htog⟩ := straight_isStraight hc hA hO
  set t := insert M.crossingB (O.erase M.crossingA) with ht
  set S₂ := insert M.crossingC t with hS₂
  have hAt : insert M.crossingA t = insert M.crossingB O := by
    rw [ht, Finset.insert_comm, Finset.insert_erase hAO]
  have hAS₂' : M.crossingA ∉ S₂ := by simp [hS₂, ht, hac, hab]
  have hbig := eq_neg_of_add_eq_zero_right (bigonRow_eq hg hgd hst)
  have hstr := straightRow_eq (S := S₂) hg hg' hrow' hst (Finset.mem_insert_self _ _)
    (fun e => hAS₂' (e.1 hAO))
    fun e => hAS₂' ((ofThree M).position.injective.mem_finset_image.1
      (e.1 (Finset.mem_image_of_mem _ hAO)))
  rw [htog] at hbig hstr
  have hiso := isotopyRow_eq (B := S₂) (S := insert M.crossingC (insert M.crossingB O)) hg hg'
    hrow' (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
  have sq₁ := edgeMap_square (R := R) (ω := ω) (show M.crossingA ∉ t by simp [ht, hab])
    (show M.crossingC ∉ t by simp [ht, hbc.symm, hCO]) hac
  have sq₂ := edgeMap_square (R := R) (ω := ω) hBO hCO hbc
  rw [hAt] at sq₁
  change edgeMap ω D t S₂ ≫
    edgeMap ω D S₂ (insert M.crossingC (insert M.crossingB O)) = _ at sq₁
  change edgeMap ω D O (insert M.crossingC O) ≫
    edgeMap ω D (insert M.crossingC O) (insert M.crossingC (insert M.crossingB O)) = _ at sq₂
  rw [← Category.assoc, hstr, Category.assoc, Category.assoc, hiso, ← Category.assoc
    (edgeMap ω D t S₂), sq₁, ← Category.assoc (edgeMap ω D O (insert M.crossingC O)), sq₂]
  simp only [Preadditive.neg_comp, Preadditive.comp_neg, ← Category.assoc, hbig, neg_neg]

/-- From the normal state into the image of the state with all corners changed. -/
theorem straightRowNormal_eq :
    g' (insert M.crossingC (O.erase M.crossingA))
          ((insert M.crossingC (O.erase M.crossingA)).image (ofThree M).position) ≫
        edgeMap ω D' ((insert M.crossingC (O.erase M.crossingA)).image (ofThree M).position)
          ((insert M.crossingC (insert M.crossingB (O.erase M.crossingA))).image
            (ofThree M).position) ≫
        edgeMap ω D'
          ((insert M.crossingC (insert M.crossingB (O.erase M.crossingA))).image
            (ofThree M).position)
          ((insert M.crossingC (insert M.crossingB O)).image (ofThree M).position) =
      -(edgeMap ω D (insert M.crossingC (O.erase M.crossingA)) (insert M.crossingC O) ≫
        edgeMap ω D (insert M.crossingC O) (insert M.crossingC (insert M.crossingB O)) ≫
        g' (insert M.crossingC (insert M.crossingB O))
          ((insert M.crossingC (insert M.crossingB O)).image (ofThree M).position)) := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  obtain ⟨hAO, hBO, hCO, -, -⟩ := straight_isStraight hc hA hO
  set N := insert M.crossingC (O.erase M.crossingA) with hN
  set t := insert M.crossingB (O.erase M.crossingA) with ht
  have hBN : insert M.crossingB N = insert M.crossingC t := Finset.insert_comm _ _ _
  have hAN : insert M.crossingA N = insert M.crossingC O := by
    rw [hN, Finset.insert_comm, Finset.insert_erase hAO]
  have hBS : insert M.crossingB (insert M.crossingC O) =
      insert M.crossingC (insert M.crossingB O) := Finset.insert_comm _ _ _
  have hisoN := isotopyRow_eq (B := N) (S := insert M.crossingC t) hg hg' hrow'
    (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
  have hisoT := isotopyRow_eq (B := insert M.crossingC t)
    (S := insert M.crossingC (insert M.crossingB O)) hg hg' hrow'
    (Finset.mem_insert_self _ _) (Finset.mem_insert_self _ _)
  have sq₃ := edgeMap_square (R := R) (ω := ω) (show M.crossingA ∉ N by simp [hN, hac])
    (show M.crossingB ∉ N by simp [hN, hbc, hBO]) hab
  rw [hBN, hAN, hBS] at sq₃
  rw [← Category.assoc, hisoN, Category.assoc, hisoT, ← Category.assoc, sq₃,
    Preadditive.neg_comp, Category.assoc]

end Canon.ClarkMorrisonWalker

end
