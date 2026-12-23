import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.DisorientedLayerSurfaces
import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.Comparison.ThirdMoveRows

/-!
# The rows of a cyclic third move

Let the layer of the isotopy of a third move be disoriented and the strands point round the
triangle, and let the state `E` be disoriented at the second corner alone. Then the oriented states
are `E` with that corner changed and the image of the straight state `S`, which is `E` with the
first corner changed. The rows at `S` and at the normal state, the square at `E` and the chain
rule at `E` give three equations for the component between the oriented states, free of the signs
of the edges at the triangle.

## Main results

* `ClarkMorrisonWalker.cyclic_disoriented`, `ClarkMorrisonWalker.cyclic_disoriented_image`;
* `ClarkMorrisonWalker.cyclicRow_eq`, `ClarkMorrisonWalker.cyclicBigon_eq`,
  `ClarkMorrisonWalker.cyclicChain_eq`.
-/

noncomputable section

open scoped Classical

namespace Canon.ClarkMorrisonWalker

open CategoryTheory LinkHomology UnorientedVirtualTangleDiagram
open Triangle (ofThree)

variable {R : Type} [CommRing R] {ω : Rˣ} {D D' : LinkDiagram} {h : IsSquareZero R ω D}
  {h' : IsSquareZero R ω D'} {M : ReidemeisterThreeData D D'}

/-- The first corner comes before the second. -/
theorem _root_.Canon.LinkHomology.ReidemeisterThreeData.crossingA_lt_crossingB
    (M : ReidemeisterThreeData D D') : M.crossingA < M.crossingB := by
  show (⟨_, _⟩ : Fin D.numCrossings) < ⟨_, _⟩
  simp

variable (hc : D.isPositive M.crossingC = true) (hA : D.isPositive M.crossingA = true)

include hc hA

/-- The oriented state with the second corner changed is disoriented there alone. -/
theorem isDisorientedAt_erase_crossingB {O : Finset (Fin D.numCrossings)}
    (hO : ∀ x, ¬IsDisorientedAt D O x) :
    (∀ x, IsDisorientedAt D (O.erase M.crossingB) x ↔ x = M.crossingB) ∧
      insert M.crossingB (O.erase M.crossingB) = O := by
  have hB : D.isPositive M.crossingB = false := by rw [M.isPositive_crossingB hc, hA]; rfl
  have hBO : M.crossingB ∈ O := by
    by_contra e
    exact hO M.crossingB (by simp [IsDisorientedAt, e, hB])
  refine ⟨fun x => ?_, Finset.insert_erase hBO⟩
  by_cases hx : x = M.crossingB
  · subst hx
    simp [IsDisorientedAt, hB]
  · have := hO x
    simpa [IsDisorientedAt, hx] using this

variable {E : Finset (Fin D.numCrossings)}
  (hE : ∀ x, IsDisorientedAt D E x ↔ x = M.crossingB)

include hE

/-- The three corners are outside the state. -/
theorem cyclic_notMem :
    M.crossingA ∉ E ∧ M.crossingB ∉ E ∧ M.crossingC ∉ E := by
  obtain ⟨hab, -, hbc⟩ := M.crossing_ne
  have hB : D.isPositive M.crossingB = false := by rw [M.isPositive_crossingB hc, hA]; rfl
  exact ⟨fun e => hab ((hE _).1 (by simp [IsDisorientedAt, e, hA])),
    fun e => by simpa [IsDisorientedAt, e, hB] using (hE _).2 rfl,
    fun e => hbc ((hE _).1 (by simp [IsDisorientedAt, e, hc])).symm⟩

/-- Where the states about `E` are disoriented: the straight one, the oriented one, the normal one
and that above the straight and the normal one. -/
theorem cyclic_disoriented :
    (∀ x, IsDisorientedAt D (insert M.crossingA E) x ↔ x = M.crossingA ∨ x = M.crossingB) ∧
    (∀ x, ¬IsDisorientedAt D (insert M.crossingB E) x) ∧
    (∀ x, IsDisorientedAt D (insert M.crossingC E) x ↔ x = M.crossingB ∨ x = M.crossingC) ∧
    ∀ x, IsDisorientedAt D (insert M.crossingC (insert M.crossingA E)) x ↔
      x = M.crossingA ∨ x = M.crossingB ∨ x = M.crossingC := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  have hB : D.isPositive M.crossingB = false := by rw [M.isPositive_crossingB hc, hA]; rfl
  obtain ⟨hAE, hBE, hCE⟩ := cyclic_notMem hc hA hE
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_⟩ <;>
    rcases em (x = M.crossingA) with h₀ | h₀ <;> rcases em (x = M.crossingB) with h₁ | h₁ <;>
      rcases em (x = M.crossingC) with h₂ | h₂
  all_goals
    have := hE x
    simp_all [IsDisorientedAt]

/-- Where the images after the slide are disoriented. -/
theorem cyclic_disoriented_image :
    (∀ y, ¬IsDisorientedAt D' ((insert M.crossingA E).image (ofThree M).position) y) ∧
    (∀ x, IsDisorientedAt D' ((insert M.crossingC E).image (ofThree M).position)
      ((ofThree M).position x) ↔ x = M.crossingA ∨ x = M.crossingC) ∧
    ∀ x, IsDisorientedAt D' ((insert M.crossingC (insert M.crossingA E)).image
      (ofThree M).position) ((ofThree M).position x) ↔ x = M.crossingC := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  have hB : D.isPositive M.crossingB = false := by rw [M.isPositive_crossingB hc, hA]; rfl
  obtain ⟨hAE, hBE, hCE⟩ := cyclic_notMem hc hA hE
  have hA' : D'.isPositive ((ofThree M).position M.crossingA) = false :=
    (M.isPositive_position 0).trans hB
  have hB' : D'.isPositive ((ofThree M).position M.crossingB) = true :=
    (M.isPositive_position 1).trans hA
  have hC' : D'.isPositive ((ofThree M).position M.crossingC) = true :=
    (M.isPositive_position 2).trans hc
  have hoff : ∀ x, x ≠ M.crossingA → x ≠ M.crossingB → x ≠ M.crossingC →
      D'.isPositive ((ofThree M).position x) = D.isPositive x ∧
        decide (x ∈ E) ≠ D.isPositive x := fun x h₀ h₁ h₂ => by
    refine ⟨M.isPositive_of_forall_ne fun j e => ?_, fun e => h₁ ((hE x).1 e)⟩
    fin_cases j
    exacts [h₀ e.symm, h₁ e.symm, h₂ e.symm]
  have hmem : ∀ (X : Finset (Fin D.numCrossings)) x,
      ((ofThree M).position x ∈ X.image (ofThree M).position) ↔ x ∈ X := fun X x =>
    (ofThree M).position.injective.mem_finset_image
  refine ⟨fun y => ?_, fun x => ?_, fun x => ?_⟩
  · obtain ⟨x, rfl⟩ := (ofThree M).position.surjective y
    rcases em (x = M.crossingA) with h₀ | h₀ <;> rcases em (x = M.crossingB) with h₁ | h₁ <;>
      rcases em (x = M.crossingC) with h₂ | h₂
    all_goals
      have := hoff x
      simp_all [IsDisorientedAt]
  all_goals
    rcases em (x = M.crossingA) with h₀ | h₀ <;> rcases em (x = M.crossingB) with h₁ | h₁ <;>
      rcases em (x = M.crossingC) with h₂ | h₂
    all_goals
      have := hoff x
      simp_all [IsDisorientedAt]

/-- The state with the first corner changed is straight; its toggle is the oriented state. -/
theorem cyclic_isStraight :
    (ofThree M).IsStraight (insert M.crossingA E) ∧
      (ofThree M).toggle (insert M.crossingA E) = insert M.crossingB E := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  obtain ⟨hAE, hBE, hCE⟩ := cyclic_notMem hc hA hE
  have hst : (ofThree M).IsStraight (insert M.crossingA E) :=
    (three_isStraight_iff M).2 ⟨by simp [hac.symm, hCE], Finset.mem_insert_self _ _,
      by simp [hab.symm, hBE]⟩
  exact ⟨hst, by rw [three_toggle_eq M hst, Finset.erase_insert hAE]⟩

/-- The signs of the edges at the triangle about `E`. -/
theorem cyclic_edgeSign :
    edgeSign D E (insert M.crossingA E) = -1 ∧ edgeSign D E (insert M.crossingB E) = 1 ∧
      edgeSign D E (insert M.crossingC E) = 1 ∧
      edgeSign D (insert M.crossingB E) (insert M.crossingA (insert M.crossingB E)) = 1 := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  obtain ⟨hAE, hBE, hCE⟩ := cyclic_notMem hc hA hE
  have hlt := M.crossingA_lt_crossingB
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [edgeSign_insert_eq hAE, show Finset.univ.filter _ = {M.crossingB} from ?_]
    · rfl
    · ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hE]
      exact ⟨And.right, fun e => by subst e; exact ⟨hlt, rfl⟩⟩
  · rw [edgeSign_insert_eq hBE, Finset.filter_false_of_mem fun x _ e => e.1.ne' ((hE x).1 e.2)]
    rfl
  · rw [edgeSign_insert_eq hCE, Finset.filter_false_of_mem fun x _ e =>
      absurd ((hE x).1 e.2 ▸ M.lt_crossingC hbc) e.1.not_gt]
    rfl
  · rw [edgeSign_insert_eq (by simp [hab, hAE]),
      Finset.filter_false_of_mem fun x _ e => (cyclic_disoriented hc hA hE).2.1 x e.2]
    rfl

/-- The signs of the edges into the image of the state above the straight and the normal one. -/
theorem cyclic_edgeSign_image :
    edgeSign D' ((insert M.crossingA E).image (ofThree M).position)
        ((insert M.crossingC (insert M.crossingA E)).image (ofThree M).position) = 1 ∧
      edgeSign D' ((insert M.crossingC E).image (ofThree M).position)
        ((insert M.crossingC (insert M.crossingA E)).image (ofThree M).position) = -1 := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  obtain ⟨hAE, hBE, hCE⟩ := cyclic_notMem hc hA hE
  obtain ⟨hS, hN, -⟩ := cyclic_disoriented_image hc hA hE
  set p := (ofThree M).position
  constructor
  · rw [Finset.image_insert (⇑p) M.crossingC (insert M.crossingA E),
      edgeSign_insert_eq (fun e => by simp [p.injective.mem_finset_image, hac.symm, hCE] at e),
      Finset.filter_false_of_mem fun x _ e => hS x e.2]
    rfl
  · rw [Finset.insert_comm, Finset.image_insert (⇑p) M.crossingA (insert M.crossingC E),
      edgeSign_insert_eq (fun e => by simp [p.injective.mem_finset_image, hac, hAE] at e),
      show Finset.univ.filter _ = {p M.crossingC} from ?_]
    · rfl
    · ext y
      obtain ⟨x, rfl⟩ := p.surjective y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hN,
        p.injective.eq_iff]
      exact ⟨fun e => e.2.resolve_left fun e' => e.1.ne (by rw [e']),
        fun e => by subst e; exact ⟨M.lt_crossingC hac, .inr rfl⟩⟩

variable {g : ∀ B A, StateHom (D := D) (D' := D) R ω B A}
  {g' : ∀ B B', StateHom (D := D) (D' := D') R ω B B'}
  (hg : ∀ B A, (ofThree M).InSummand B →
    Triangle.IsEntryOf R ω ((ofThree M).IsRetractEntry R B A) (g B A))
  (hg' : ∀ B B', (ofThree M).InSummand B →
    Triangle.IsEntryOf R ω ((ofThree M).IsSlideEntry R B B') (g' B B'))

include hg

/-- **The bigon at the straight state.** Its correction cancels the edge from the oriented one,
after the edge from `E`. -/
theorem cyclicBigon_eq
    (hgd : ∀ B C, (ofThree M).InSummand B → ∑ A, g B A ≫ edgeMap ω D A C =
      ∑ B₁ ∈ Finset.univ.filter (ofThree M).InSummand,
        (∑ A, g B A ≫ edgeMap ω D A B₁) ≫ g B₁ C)
    {r : R} {f : DisorientedSurface (disorientedSmoothing D (insert M.crossingA E))
      (disorientedSmoothing D (insert M.crossingB E))} {hf : f.IsUndotted}
    (hr : g (insert M.crossingA E) (insert M.crossingB E) =
      r • UndottedDisorientedCob.ofSurface f hf) :
    r • (stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) E (insert M.crossingA E))
        (samePoint D) ≫ UndottedDisorientedCob.ofSurface
          (X := ⟨disorientedSmoothing D (insert M.crossingA E),
            stateShift D (insert M.crossingA E)⟩)
          (Y := ⟨disorientedSmoothing D (insert M.crossingB E),
            stateShift D (insert M.crossingB E)⟩) f hf ≫
        stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) (insert M.crossingB E)
          (insert M.crossingA (insert M.crossingB E))) (samePoint D)) =
      -(stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) E (insert M.crossingB E))
          (samePoint D) ≫
        stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) (insert M.crossingB E)
          (insert M.crossingA (insert M.crossingB E))) (samePoint D)) := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  obtain ⟨hAE, hBE, hCE⟩ := cyclic_notMem hc hA hE
  obtain ⟨hst, htog⟩ := cyclic_isStraight hc hA hE
  obtain ⟨sA, sB, -, sBA⟩ := cyclic_edgeSign hc hA hE
  have hbig := eq_neg_of_add_eq_zero_right (bigonRow_eq hg hgd hst)
  rw [htog, hr, Finset.insert_comm M.crossingB M.crossingA E] at hbig
  have sq := edgeMap_square (R := R) (ω := ω) hBE hAE hab.symm
  have hedge : ∀ {X : Finset (Fin D.numCrossings)} {x}, x ∉ X → IsEdge X (insert x X) :=
    fun hx => ⟨Finset.subset_insert _ _, Finset.card_insert_of_notMem hx⟩
  -- follow the edge from `E` by the bigon and turn round the square
  have key := congrArg (edgeMap ω D E (insert M.crossingA E) ≫ ·) hbig
  simp only [Preadditive.comp_neg] at key
  rw [sq, neg_neg] at key
  rw [edgeMap_eq_smul (hedge hAE), edgeMap_eq_smul (hedge hBE),
    edgeMap_eq_smul (hedge (show M.crossingA ∉ insert M.crossingB E by simp [hab, hAE])), sA, sB,
    sBA] at key
  simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, Preadditive.neg_comp,
    Linear.smul_comp, Linear.comp_smul, smul_neg] at key
  exact neg_eq_iff_eq_neg.1 key

include hg'

/-- **The rows at the straight and at the normal state**, joined by the square at `E`: the
component after the straight state is tied to the normal one. -/
theorem cyclicRow_eq
    (hrow' : ∀ B C, (ofThree M).InSummand B → ∑ B', g' B B' ≫ edgeMap ω D' B' C =
      ∑ B₁ ∈ Finset.univ.filter (ofThree M).InSummand,
        (∑ A, g B A ≫ edgeMap ω D A B₁) ≫ g' B₁ C)
    {c₀ : R} {f₀ : DisorientedSurface (disorientedSmoothing D (insert M.crossingA E))
      (disorientedSmoothing D' ((insert M.crossingA E).image (ofThree M).position))}
    {hf₀ : f₀.IsUndotted}
    (h₀ : g' (insert M.crossingA E) ((insert M.crossingA E).image (ofThree M).position) =
      c₀ • UndottedDisorientedCob.ofSurface f₀ hf₀) :
    c₀ • (stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) E (insert M.crossingA E))
        (samePoint D) ≫ UndottedDisorientedCob.ofSurface
          (X := ⟨disorientedSmoothing D (insert M.crossingA E),
            stateShift D (insert M.crossingA E)⟩)
          (Y := ⟨disorientedSmoothing D' ((insert M.crossingA E).image (ofThree M).position),
            stateShift D' ((insert M.crossingA E).image (ofThree M).position)⟩) f₀ hf₀ ≫
        stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _)
          ((insert M.crossingA E).image (ofThree M).position)
          ((insert M.crossingC (insert M.crossingA E)).image (ofThree M).position))
          (samePoint D')) =
      stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) E (insert M.crossingC E))
          (samePoint D) ≫
        stateHom R ω ((ofThree M).isSeamPairing_normalMate (insert M.crossingC E)
          ((insert M.crossingC E).image (ofThree M).position)) (ofThree M).slideOuter ≫
        stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _)
          ((insert M.crossingC E).image (ofThree M).position)
          ((insert M.crossingC (insert M.crossingA E)).image (ofThree M).position))
          (samePoint D') := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  obtain ⟨hAE, hBE, hCE⟩ := cyclic_notMem hc hA hE
  obtain ⟨hst, htog⟩ := cyclic_isStraight hc hA hE
  obtain ⟨sA, -, sC, -⟩ := cyclic_edgeSign hc hA hE
  obtain ⟨sS', sN'⟩ := cyclic_edgeSign_image hc hA hE
  set p := (ofThree M).position
  set S := insert M.crossingA E with hS
  set T := insert M.crossingC S with hT
  have hSs : (ofThree M).InSummand S := .inr hst
  have hCT : M.crossingC ∈ T := Finset.mem_insert_self _ _
  have hBT : M.crossingB ∉ T := by simp [hT, hS, hab.symm, hbc, hBE]
  have hBO : M.crossingB ∈ insert M.crossingB E := Finset.mem_insert_self _ _
  -- the row from the straight state
  have hrowS : g' S (S.image p) ≫ edgeMap ω D' (S.image p) (T.image p) =
      edgeMap ω D S T ≫ g' T (T.image p) := by
    have := hrow' S (T.image p) hSs
    rw [Finset.sum_eq_single_of_mem (S.image p) (Finset.mem_univ _) fun B' _ hB' => ?_,
      Finset.sum_eq_single_of_mem T
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, .inl (decide_eq_true hCT)⟩)
        fun B₁ hB₁ hne => ?_] at this
    · rwa [Finset.sum_eq_single_of_mem S (Finset.mem_univ _) fun A _ hA' => ?_,
        retractEntry_self hg hSs, Category.id_comp] at this
      by_cases hAO : A = insert M.crossingB E
      · subst hAO
        rw [edgeMap, if_neg fun e => hBT (e.1 hBO), Limits.comp_zero]
      · rw [retractEntry_eq_zero hg hSs hA' fun _ => by rwa [htog], Limits.zero_comp]
    · rw [slideEntry_eq_zero hg' (Finset.mem_filter.1 hB₁).2
        (fun _ e => hne (Finset.image_injective p.injective e.symm)) fun hs => ?_,
        Limits.comp_zero]
      refine ⟨fun e => hne (Finset.image_injective p.injective e.symm), fun e => ?_⟩
      have hc' := Finset.image_injective p.injective e ▸ hCT
      rw [three_toggle_eq M hs] at hc'
      simp [hac.symm, hbc.symm, show M.crossingC ∉ B₁ from of_decide_eq_false hs.1] at hc'
    · by_cases h₁ : B' = (insert M.crossingB E).image p
      · subst h₁
        rw [edgeMap, if_neg fun e =>
          hBT (p.injective.mem_finset_image.1 (e.1 (Finset.mem_image_of_mem _ hBO))),
          Limits.comp_zero]
      · rw [slideEntry_eq_zero hg' hSs (fun h => absurd (of_decide_eq_true h)
          (of_decide_eq_false hst.1)) fun _ => ⟨hB', by rwa [htog]⟩, Limits.zero_comp]
  have hrowN := isotopyRow_eq (B := insert M.crossingC E) (S := T) hg hg' hrow'
    (Finset.mem_insert_self _ _) hCT
  change g' (insert M.crossingC E) ((insert M.crossingC E).image p) ≫
    edgeMap ω D' ((insert M.crossingC E).image p) (T.image p) =
      edgeMap ω D (insert M.crossingC E) T ≫ g' T (T.image p) at hrowN
  have sq := edgeMap_square (R := R) (ω := ω) hAE hCE hac
  change edgeMap ω D E (insert M.crossingC E) ≫ edgeMap ω D (insert M.crossingC E) T =
    -(edgeMap ω D E S ≫ edgeMap ω D S T) at sq
  have key : edgeMap ω D E S ≫ g' S (S.image p) ≫ edgeMap ω D' (S.image p) (T.image p) =
      -(edgeMap ω D E (insert M.crossingC E) ≫
        g' (insert M.crossingC E) ((insert M.crossingC E).image p) ≫
        edgeMap ω D' ((insert M.crossingC E).image p) (T.image p)) := by
    rw [hrowS, hrowN, ← Category.assoc, ← Category.assoc, sq, Preadditive.neg_comp, neg_neg]
  -- read it without the signs
  have hnorm : (ofThree M).IsNormalState (insert M.crossingC E) :=
    ⟨decide_eq_true (Finset.mem_insert_self _ _), by
      rw [if_pos (show D.isPositive (ofThree M).c = (ofThree M).isotopyAt from hc)]
      exact ⟨decide_eq_false (show M.crossingA ∉ insert M.crossingC E by simp [hac, hAE]),
        decide_eq_false (show M.crossingB ∉ insert M.crossingC E by simp [hbc, hBE])⟩⟩
  have hedge : ∀ {X : Finset (Fin D.numCrossings)} {x}, x ∉ X → IsEdge X (insert x X) :=
    fun hx => ⟨Finset.subset_insert _ _, Finset.card_insert_of_notMem hx⟩
  have himage : ∀ {X : Finset (Fin D.numCrossings)} {x}, x ∉ X →
      IsEdge (X.image p) ((insert x X).image p) := fun {X x} hx =>
    ⟨Finset.image_subset_image (Finset.subset_insert _ _), by
      rw [Finset.card_image_of_injective _ p.injective,
        Finset.card_image_of_injective _ p.injective, Finset.card_insert_of_notMem hx]⟩
  have hN' : IsEdge ((insert M.crossingC E).image p) (T.image p) := by
    rw [hT, hS, Finset.insert_comm]
    exact himage (by simp [hac, hAE])
  rw [h₀, slideEntry_normalState hg' hc hnorm, edgeMap_eq_smul (hedge hAE),
    edgeMap_eq_smul (himage (show M.crossingC ∉ S by simp [hS, hac.symm, hCE])),
    edgeMap_eq_smul (hedge hCE), edgeMap_eq_smul hN', sA, sS', sC, sN'] at key
  simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, Preadditive.neg_comp,
    Preadditive.comp_neg, neg_neg, Linear.smul_comp, Linear.comp_smul, smul_neg, neg_inj] at key
  exact key

/-- **The chain rule at `E`** to the oriented state after the slide, with the row at the straight
state put in. -/
theorem cyclicChain_eq (φ : disorientedComplex D h ⟶ disorientedComplex D' h')
    (hrow : ∀ B B', (ofThree M).InSummand B → ∑ A, g B A ≫ mapEntry φ A B' = g' B B')
    {r : R} {f : DisorientedSurface (disorientedSmoothing D (insert M.crossingA E))
      (disorientedSmoothing D (insert M.crossingB E))} {hf : f.IsUndotted}
    (hr : g (insert M.crossingA E) (insert M.crossingB E) =
      r • UndottedDisorientedCob.ofSurface f hf)
    {c₀ : R} {f₀ : DisorientedSurface (disorientedSmoothing D (insert M.crossingA E))
      (disorientedSmoothing D' ((insert M.crossingA E).image (ofThree M).position))}
    {hf₀ : f₀.IsUndotted}
    (h₀ : g' (insert M.crossingA E) ((insert M.crossingA E).image (ofThree M).position) =
      c₀ • UndottedDisorientedCob.ofSurface f₀ hf₀) :
    stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) E (insert M.crossingB E))
          (samePoint D) ≫
          mapEntry φ (insert M.crossingB E) ((insert M.crossingA E).image (ofThree M).position) +
        r • (stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) E (insert M.crossingA E))
          (samePoint D) ≫ UndottedDisorientedCob.ofSurface
            (X := ⟨disorientedSmoothing D (insert M.crossingA E),
              stateShift D (insert M.crossingA E)⟩)
            (Y := ⟨disorientedSmoothing D (insert M.crossingB E),
              stateShift D (insert M.crossingB E)⟩) f hf ≫
          mapEntry φ (insert M.crossingB E) ((insert M.crossingA E).image (ofThree M).position)) =
      c₀ • (stateHom R ω (isSeamPairing_crossingMate (Equiv.refl _) E (insert M.crossingA E))
          (samePoint D) ≫ UndottedDisorientedCob.ofSurface
            (X := ⟨disorientedSmoothing D (insert M.crossingA E),
              stateShift D (insert M.crossingA E)⟩)
            (Y := ⟨disorientedSmoothing D' ((insert M.crossingA E).image (ofThree M).position),
              stateShift D' ((insert M.crossingA E).image (ofThree M).position)⟩) f₀ hf₀) +
        ∑ Y, mapEntry φ E Y ≫ edgeMap ω D' Y ((insert M.crossingA E).image (ofThree M).position) -
        ∑ X ∈ Finset.univ.filter (fun X => X ≠ insert M.crossingA E ∧
            X ≠ insert M.crossingB E ∧ X ≠ insert M.crossingC E),
          edgeMap ω D E X ≫
            mapEntry φ X ((insert M.crossingA E).image (ofThree M).position) := by
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  obtain ⟨hAE, hBE, hCE⟩ := cyclic_notMem hc hA hE
  obtain ⟨hst, htog⟩ := cyclic_isStraight hc hA hE
  obtain ⟨sA, sB, -, -⟩ := cyclic_edgeSign hc hA hE
  set p := (ofThree M).position
  have hSs : (ofThree M).InSummand (insert M.crossingA E) := .inr hst
  have hNi : (ofThree M).InIsotopyLayer (insert M.crossingC E) :=
    decide_eq_true (Finset.mem_insert_self _ _)
  have hSO : (insert M.crossingA E) ≠ (insert M.crossingB E) := fun e => by
    have : M.crossingA ∈ (insert M.crossingB E) := e ▸ Finset.mem_insert_self _ _
    simp [hab, hAE] at this
  have hSN : (insert M.crossingA E) ≠ (insert M.crossingC E) := fun e => by
    have : M.crossingA ∈ (insert M.crossingC E) := e ▸ Finset.mem_insert_self _ _
    simp [hac, hAE] at this
  have hON : (insert M.crossingB E) ≠ (insert M.crossingC E) := fun e => by
    have : M.crossingB ∈ (insert M.crossingC E) := e ▸ Finset.mem_insert_self _ _
    simp [hbc, hBE] at this
  -- the component from the straight state, by its row
  have hφS : mapEntry φ (insert M.crossingA E) ((insert M.crossingA E).image p) +
      g (insert M.crossingA E) (insert M.crossingB E) ≫
        mapEntry φ (insert M.crossingB E) ((insert M.crossingA E).image p) =
      g' (insert M.crossingA E) ((insert M.crossingA E).image p) := by
    have := hrow (insert M.crossingA E) ((insert M.crossingA E).image p) hSs
    rw [Finset.sum_eq_add_of_mem (insert M.crossingA E) (insert M.crossingB E)
        (Finset.mem_univ _) (Finset.mem_univ _) hSO
        fun X _ hX => by
          rw [retractEntry_eq_zero hg hSs hX.1 fun _ => by rw [htog]; exact hX.2,
            Limits.zero_comp],
      retractEntry_self hg hSs, Category.id_comp] at this
    exact this
  -- that from the normal state vanishes
  have hφN : mapEntry φ (insert M.crossingC E) ((insert M.crossingA E).image p) = 0 := by
    have := hrow (insert M.crossingC E) ((insert M.crossingA E).image p) (.inl hNi)
    rw [Finset.sum_eq_single_of_mem (insert M.crossingC E) (Finset.mem_univ _) fun X _ hX => by
        rw [retractEntry_eq_zero hg (.inl hNi) hX fun h => absurd (of_decide_eq_true hNi)
          (of_decide_eq_false h.1), Limits.zero_comp],
      retractEntry_self hg (.inl hNi), Category.id_comp] at this
    rw [this, slideEntry_eq_zero hg' (.inl hNi)
      (fun _ e => hSN (Finset.image_injective p.injective e))
      fun h => absurd (of_decide_eq_true hNi) (of_decide_eq_false h.1)]
  have hchain := (sum_mapEntry_comp_edgeMap φ E ((insert M.crossingA E).image p)).symm
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun X => X ≠ insert M.crossingA E ∧ X ≠ insert M.crossingB E ∧ X ≠ insert M.crossingC E),
    show Finset.univ.filter (fun X => ¬(X ≠ insert M.crossingA E ∧ X ≠ insert M.crossingB E ∧
      X ≠ insert M.crossingC E)) =
        {insert M.crossingA E, insert M.crossingB E, insert M.crossingC E} from ?_,
    Finset.sum_insert (by simp [hSO, hSN]), Finset.sum_pair hON, hφN, Limits.comp_zero,
    add_zero] at hchain
  swap
  · ext X
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  have hedge : ∀ {X : Finset (Fin D.numCrossings)} {x}, x ∉ X → IsEdge X (insert x X) :=
    fun hx => ⟨Finset.subset_insert _ _, Finset.card_insert_of_notMem hx⟩
  rw [edgeMap_eq_smul (hedge hAE), edgeMap_eq_smul (hedge hBE), sA, sB,
    eq_sub_of_add_eq hφS, hr, h₀] at hchain
  simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, Preadditive.neg_comp,
    Preadditive.comp_sub, Linear.comp_smul, Linear.smul_comp, smul_neg] at hchain
  rw [← hchain]
  abel

end Canon.ClarkMorrisonWalker

end
