import Canon.Bridge.Proofs.Diagram.Represents
import Canon.Bridge.Proofs.Diagram.SlicedCodeJoins
import Canon.Bridge.Proofs.Montesinos.TangleDrawing
import Canon.Lemmas.FoamCategories.Sl2.SmoothedWord
import Canon.Lemmas.Links3.Proofs.Tangle.UnorientedRows

/-!
# The code of a closed sliced diagram

A closed sliced diagram has a code `Canon.SlicedTangle.linkDiagram`, built up slice by slice. The
official code of a sliced link diagram, `Diagram.Sliced.toPD`, is read off a word of rows of
elementary pieces. The two codes agree, up to the numbering of the crossings and half turns of
their slots, whenever the pieces of the rows, read from the bottom up, are the slices.

Both codes are determined by their labellings: for given colours at the corners of the crossings,
count the ways to colour the strands. The labellings of the slices are their threadings, and those
of the rows are counted here.

## Main definitions

* `pieceSlices`: the slice of a piece that is not a vertical strand.
* `colourings`: the colourings of the points between the pieces that go on along the strands.

## Main results

* `ncard_colourings`: the number of colourings of a closed word.
* `isIso_linkDiagram`, `isIso_linkDiagram_rows`: the two codes agree.
* `draws_iff`: an unoriented closed word draws a link exactly when its official code, with some
  directions, is a diagram of the link.
-/

namespace Published3.Links.SlicedCode

open Canon Canon.SlicedTangle Canon.UnorientedWord Diagram Diagram.Sliced
open scoped Manifold

/-- The colours `χ` of the points fit a piece: they go on along a vertical strand, a minimum or a
maximum, and at the corners of a crossing, from the lower right one on counterclockwise, they are
`c 0`, `c 1`, `c 2` and `c 3`. -/
def Fits (c : Fin 4 → Bool) (χ : ℕ × ℕ → Bool) (P : Piece) : Prop :=
  match P.kind with
  | .id => χ (P.upperPoint 0) = χ (P.lowerPoint 0)
  | .max => χ (P.lowerPoint 1) = χ (P.lowerPoint 0)
  | .min => χ (P.upperPoint 1) = χ (P.upperPoint 0)
  | _ => [χ (P.lowerPoint 0), χ (P.lowerPoint 1)] = [c 3, c 0] ∧
      χ (P.upperPoint 0) = c 2 ∧ χ (P.upperPoint 1) = c 1

/-- Points that the pieces `l` reach on their upper sides. -/
def IsNew (l : List Piece) (x : ℕ × ℕ) : Prop :=
  ∃ Q ∈ l, ∃ b < Q.kind.ends true, x = Q.upperPoint b

/-- The points reached by one more piece. -/
theorem isNew_cons {P : Piece} {l : List Piece} {x : ℕ × ℕ} :
    IsNew (P :: l) x ↔ (∃ b < P.kind.ends true, x = P.upperPoint b) ∨ IsNew l x := by
  simp [IsNew]

/-- The colourings of points that fit the pieces `l` and agree with `χ₀` at the points that these
pieces do not reach. -/
def colourings (c : Piece → Fin 4 → Bool) (l : List Piece) (χ₀ : ℕ × ℕ → Bool) :
    Set (ℕ × ℕ → Bool) :=
  {χ | (∀ x, ¬ IsNew l x → χ x = χ₀ x) ∧ ∀ P ∈ l, Fits (c P) χ P}

/-- Whether colours fit a piece depends on those at its ends. -/
theorem fits_congr {c : Fin 4 → Bool} {χ χ' : ℕ × ℕ → Bool} {P : Piece}
    (h₀ : ∀ a < P.kind.ends false, χ (P.lowerPoint a) = χ' (P.lowerPoint a))
    (h₁ : ∀ a < P.kind.ends true, χ (P.upperPoint a) = χ' (P.upperPoint a)) :
    Fits c χ P ↔ Fits c χ' P := by
  obtain ⟨j, l, e, r⟩ := P
  cases e <;> simp only [Elementary.ends] at h₀ h₁
  · simp [Fits, h₀ 0 (by omega), h₁ 0 (by omega)]
  · simp [Fits, h₀ 0 (by omega), h₁ 0 (by omega), h₀ 1 (by omega), h₁ 1 (by omega)]
  · simp [Fits, h₀ 0 (by omega), h₁ 0 (by omega), h₀ 1 (by omega), h₁ 1 (by omega)]
  · simp [Fits, h₀ 0 (by omega), h₀ 1 (by omega)]
  · simp [Fits, h₁ 0 (by omega), h₁ 1 (by omega)]

/-- A colouring for one more piece: first the upper ends of this piece get colours that fit it. -/
theorem mem_colourings_cons {c : Piece → Fin 4 → Bool} {P : Piece} {l : List Piece}
    {χ₀ χ : ℕ × ℕ → Bool} (h₀ : ∀ a < P.kind.ends false, ¬ IsNew (P :: l) (P.lowerPoint a))
    (h₁ : ∀ a < P.kind.ends true, ¬ IsNew l (P.upperPoint a)) :
    χ ∈ colourings c (P :: l) χ₀ ↔ ∃ χ₁, (∀ x, (∀ a < P.kind.ends true, x ≠ P.upperPoint a) →
      χ₁ x = χ₀ x) ∧ Fits (c P) χ₁ P ∧ χ ∈ colourings c l χ₁ := by
  classical
  constructor
  · rintro ⟨ha, hf⟩
    have hP := hf P List.mem_cons_self
    let χ₁ : ℕ × ℕ → Bool := fun x =>
      if ∃ a < P.kind.ends true, x = P.upperPoint a then χ x else χ₀ x
    refine ⟨χ₁, fun x hx => if_neg fun ⟨a, ha, he⟩ => hx a ha he, ?_, fun x hx => ?_,
      fun Q hQ => hf Q (List.mem_cons_of_mem _ hQ)⟩
    · refine (fits_congr (fun a ha' => ?_) fun a ha' => ?_).1 hP
      · have hn := h₀ a ha'
        rw [ha _ hn]
        exact (if_neg fun h => hn (isNew_cons.2 (Or.inl h))).symm
      · exact (if_pos ⟨a, ha', rfl⟩).symm
    · by_cases hu : ∃ a < P.kind.ends true, x = P.upperPoint a
      · exact (if_pos hu).symm
      · exact (ha x fun h => (isNew_cons.1 h).elim hu hx).trans (if_neg hu).symm
  · rintro ⟨χ₁, ha, hP, hb, hf⟩
    refine ⟨fun x hx => ?_, fun Q hQ => ?_⟩
    · rw [hb x fun h => hx (isNew_cons.2 (Or.inr h))]
      exact ha x fun a ha' he => hx (isNew_cons.2 (Or.inl ⟨a, ha', he⟩))
    · rcases List.mem_cons.1 hQ with rfl | hQ
      · exact (fits_congr (fun a ha' => hb _ fun h => h₀ a ha' (isNew_cons.2 (Or.inr h)))
          fun a ha' => hb _ (h₁ a ha')).2 hP
      · exact hf Q hQ

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The threadings of a word that starts with a crossing. -/
theorem threads_crossing (A B : List K) (x y : K) (o : Bool) (w : List UnorientedSlice)
    (c : Fin 4 → K) (C : List (Fin 4 → K)) :
    threads (⟨A.length, .crossing o, B.length⟩ :: w) (c :: C) (A ++ ([x, y] ++ B)) =
      if [x, y] = [c 3, c 0] then threads w C (A ++ ([c 2, c 1] ++ B)) else 0 := by
  have h : (A ++ ([x, y] ++ B)).length = A.length + (2 + B.length) := by simp; omega
  rw [threads]
  simp only [h, true_and]
  simp

/-- The threadings of a word that starts with a minimum. -/
theorem threads_cup (A B : List K) (w : List UnorientedSlice) (C : List (Fin 4 → K)) :
    threads (⟨A.length, .cup, B.length⟩ :: w) C (A ++ B) =
      (Finset.univ : Finset K).val.bind fun a => threads w C (A ++ ([a, a] ++ B)) := by
  have h : (A ++ B).length = A.length + (0 + B.length) := by simp
  rw [threads]
  simp only [h, if_true]
  simp

/-- The threadings of a word that starts with a maximum. -/
theorem threads_cap (A B : List K) (x y : K) (w : List UnorientedSlice) (C : List (Fin 4 → K)) :
    threads (⟨A.length, .cap, B.length⟩ :: w) C (A ++ ([x, y] ++ B)) =
      if y = x then threads w C (A ++ B) else 0 := by
  have h : (A ++ ([x, y] ++ B)).length = A.length + (2 + B.length) := by simp; omega
  rw [threads]
  simp only [h, true_and]
  refine if_congr ?_ (by simp) rfl
  simp [eq_comm]

/-- The slice of a piece without directions; a vertical strand has none. -/
def pieceSlices (P : Piece) : List UnorientedSlice :=
  match P.kind with
  | .id => []
  | .crossPos => [⟨P.leftPoints.length, .crossing true, P.rightPoints.length⟩]
  | .crossNeg => [⟨P.leftPoints.length, .crossing false, P.rightPoints.length⟩]
  | .max => [⟨P.leftPoints.length, .cap, P.rightPoints.length⟩]
  | .min => [⟨P.leftPoints.length, .cup, P.rightPoints.length⟩]

/-- **The threadings of the slices of pieces are the colourings of the points that these pieces
reach.** -/
theorem card_threads (c : Piece → Fin 4 → Bool) :
    ∀ (l : List Piece) {L L' : List (ℕ × ℕ)}, IsPieceChain L l L' →
      l.Pairwise (fun P Q => ∀ b < Q.kind.ends true, Q.upperPoint b ∉ P.above) →
      (∀ x ∈ L, ¬ IsNew l x) → ∀ χ₀ : ℕ × ℕ → Bool, (colourings c l χ₀).Finite ∧
      (threads (l.flatMap pieceSlices) ((l.filter fun P => P.kind.isCross).map c)
        (L.map χ₀)).card = (colourings c l χ₀).ncard
  | [], L, L', _, _, _, χ₀ => by
    have h : colourings c [] χ₀ = {χ₀} := by
      ext χ
      simp [colourings, IsNew, funext_iff]
    rw [h]
    simp [threads]
  | P :: l, L, L', ⟨hL, hl⟩, hp, hf, χ₀ => by
    subst hL
    obtain ⟨hp₁, hp₂⟩ := List.pairwise_cons.1 hp
    have hup : ∀ x ∈ P.above, ¬ IsNew l x := fun x hx ⟨Q, hQ, b, hb, e⟩ => hp₁ Q hQ b hb (e ▸ hx)
    have ih := card_threads c l hl hp₂ hup
    have hmem := fun χ => mem_colourings_cons (c := c) (P := P) (l := l) (χ₀ := χ₀) (χ := χ)
      (fun a ha => hf _ (by
        simp only [Piece.below, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inr (Or.inl ⟨a, ha, rfl⟩)))
      (fun a ha => hup _ (by
        simp only [Piece.above, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inr (Or.inl ⟨a, ha, rfl⟩)))
    have hleft : ∀ χ₁ : ℕ × ℕ → Bool, (∀ x, (∀ a < P.kind.ends true, x ≠ P.upperPoint a) →
        χ₁ x = χ₀ x) → P.leftPoints.map χ₁ = P.leftPoints.map χ₀ ∧
          P.rightPoints.map χ₁ = P.rightPoints.map χ₀ := fun χ₁ h =>
      ⟨List.map_congr_left fun x hx => h x fun a ha e => hf x (by simp [Piece.below, hx])
          (isNew_cons.2 (Or.inl ⟨a, ha, e⟩)),
        List.map_congr_left fun x hx => h x fun a ha e => hf x (by simp [Piece.below, hx])
          (isNew_cons.2 (Or.inl ⟨a, ha, e⟩))⟩
    have hone : ∀ χ₁ : ℕ × ℕ → Bool, (∀ x, (∀ a < P.kind.ends true, x ≠ P.upperPoint a) →
        χ₁ x = χ₀ x) → Fits (c P) χ₁ P → (∀ χ₂ : ℕ × ℕ → Bool, (∀ x,
        (∀ a < P.kind.ends true, x ≠ P.upperPoint a) → χ₂ x = χ₀ x) → Fits (c P) χ₂ P →
          ∀ a < P.kind.ends true, χ₂ (P.upperPoint a) = χ₁ (P.upperPoint a)) →
        colourings c (P :: l) χ₀ = colourings c l χ₁ := fun χ₁ h₁ h₂ h₃ => Set.ext fun χ =>
      (hmem χ).trans ⟨fun ⟨χ₂, a₁, a₂, a₃⟩ => by
        obtain rfl : χ₂ = χ₁ := funext fun x => by
          by_cases hx : ∃ a < P.kind.ends true, x = P.upperPoint a
          · obtain ⟨a, ha, rfl⟩ := hx
            exact h₃ χ₂ a₁ a₂ a ha
          · have hx' : ∀ a < P.kind.ends true, x ≠ P.upperPoint a := fun a ha e => hx ⟨a, ha, e⟩
            rw [a₁ x hx', h₁ x hx']
        exact a₃, fun h => ⟨χ₁, h₁, h₂, h⟩⟩
    have hnone : (∀ χ₁ : ℕ × ℕ → Bool, (∀ x, (∀ a < P.kind.ends true, x ≠ P.upperPoint a) →
        χ₁ x = χ₀ x) → ¬ Fits (c P) χ₁ P) → colourings c (P :: l) χ₀ = ∅ := fun h =>
      Set.eq_empty_iff_forall_notMem.2 fun χ hχ => by
        obtain ⟨χ₁, a₁, a₂, -⟩ := (hmem χ).1 hχ
        exact h χ₁ a₁ a₂
    have hlow : ∀ χ₁ : ℕ × ℕ → Bool, (∀ x, (∀ a < P.kind.ends true, x ≠ P.upperPoint a) →
        χ₁ x = χ₀ x) → ∀ b < P.kind.ends false, χ₁ (P.lowerPoint b) = χ₀ (P.lowerPoint b) :=
      fun χ₁ h b _ => h _ fun a _ e => by simp [Piece.lowerPoint, Piece.upperPoint] at e
    rw [List.flatMap_cons, pieceSlices]
    have hbelow : P.below.map χ₀ = P.leftPoints.map χ₀ ++
        ((List.range (P.kind.ends false)).map (fun a => χ₀ (P.lowerPoint a)) ++
          P.rightPoints.map χ₀) := by
      simp [Piece.below, Function.comp_def]
    have habove : ∀ χ₁ : ℕ × ℕ → Bool, (∀ x, (∀ a < P.kind.ends true, x ≠ P.upperPoint a) →
        χ₁ x = χ₀ x) → P.above.map χ₁ = P.leftPoints.map χ₀ ++
        ((List.range (P.kind.ends true)).map (fun a => χ₁ (P.upperPoint a)) ++
          P.rightPoints.map χ₀) := fun χ₁ h => by
      simp [Piece.above, Function.comp_def, (hleft χ₁ h).1, (hleft χ₁ h).2]
    rw [hbelow]
    have hu : P.upperPoint 1 ≠ P.upperPoint 0 ∧ P.upperPoint 0 ≠ P.upperPoint 1 := by
      simp [Piece.upperPoint]
    have hnil : ∀ χ₁ : ℕ × ℕ → Bool, (∀ x, (∀ a < P.kind.ends true, x ≠ P.upperPoint a) →
        χ₁ x = χ₀ x) → (colourings c l χ₁).Finite ∧
        (threads (l.flatMap pieceSlices) ((l.filter fun P => P.kind.isCross).map c)
          (P.leftPoints.map χ₀ ++ ((List.range (P.kind.ends true)).map
            (fun a => χ₁ (P.upperPoint a)) ++ P.rightPoints.map χ₀))).card =
          (colourings c l χ₁).ncard := fun χ₁ h => habove χ₁ h ▸ ih χ₁
    have hcross : P.kind.isCross = true → ∀ o : Bool, (colourings c (P :: l) χ₀).Finite ∧
        (threads (⟨P.leftPoints.length, .crossing o, P.rightPoints.length⟩ ::
          l.flatMap pieceSlices) (((P :: l).filter fun P => P.kind.isCross).map c)
          (P.leftPoints.map χ₀ ++ ([χ₀ (P.lowerPoint 0), χ₀ (P.lowerPoint 1)] ++
            P.rightPoints.map χ₀))).card = (colourings c (P :: l) χ₀).ncard := by
      intro hc o
      have hends : P.kind.ends true = 2 ∧ P.kind.ends false = 2 := by
        revert hc
        cases P.kind <;> simp [Elementary.isCross, Elementary.ends]
      have hfit : ∀ χ₁, Fits (c P) χ₁ P ↔
          [χ₁ (P.lowerPoint 0), χ₁ (P.lowerPoint 1)] = [c P 3, c P 0] ∧
            χ₁ (P.upperPoint 0) = c P 2 ∧ χ₁ (P.upperPoint 1) = c P 1 := fun χ₁ => by
        revert hc
        unfold Fits
        cases P.kind <;> simp [Elementary.isCross]
      simp only [hends] at hone hnone hlow hnil
      rw [List.filter_cons_of_pos (by simpa using hc), List.map_cons]
      have e := threads_crossing (P.leftPoints.map χ₀) (P.rightPoints.map χ₀)
        (χ₀ (P.lowerPoint 0)) (χ₀ (P.lowerPoint 1)) o (l.flatMap pieceSlices) (c P)
        ((l.filter fun P => P.kind.isCross).map c)
      rw [List.length_map, List.length_map] at e
      rw [e]
      by_cases h : [χ₀ (P.lowerPoint 0), χ₀ (P.lowerPoint 1)] = [c P 3, c P 0]
      · let χ₁ := Function.update (Function.update χ₀ (P.upperPoint 0) (c P 2))
          (P.upperPoint 1) (c P 1)
        have h₁ : ∀ x, (∀ a < 2, x ≠ P.upperPoint a) → χ₁ x = χ₀ x := fun x hx => by
          simp [χ₁, hx 0 (by omega), hx 1 (by omega)]
        have hv : χ₁ (P.upperPoint 0) = c P 2 ∧ χ₁ (P.upperPoint 1) = c P 1 := by
          simp [χ₁, hu]
        rw [if_pos h, hone χ₁ h₁ ((hfit χ₁).2 ⟨by rwa [hlow χ₁ h₁ 0 (by omega),
          hlow χ₁ h₁ 1 (by omega)], hv⟩) fun χ₂ _ hf a ha => ?_]
        · simpa [List.range_succ, hv] using hnil χ₁ h₁
        · obtain rfl | rfl : a = 0 ∨ a = 1 := by omega
          · exact ((hfit χ₂).1 hf).2.1.trans hv.1.symm
          · exact ((hfit χ₂).1 hf).2.2.trans hv.2.symm
      · rw [if_neg h, hnone fun χ₁ h₁ hf => h (by
          rw [← hlow χ₁ h₁ 0 (by omega), ← hlow χ₁ h₁ 1 (by omega)]
          exact ((hfit χ₁).1 hf).1)]
        simp
    rcases hk : P.kind with _ | _ | _ | _ | _
    · rw [List.filter_cons_of_neg (by simp [hk, Elementary.isCross])]
      simp only [hk, Elementary.ends] at hone hnone hlow hnil
      let χ₁ := Function.update χ₀ (P.upperPoint 0) (χ₀ (P.lowerPoint 0))
      have h₁ : ∀ x, (∀ a < 1, x ≠ P.upperPoint a) → χ₁ x = χ₀ x := fun x hx => by
        simp [χ₁, hx 0 (by omega)]
      have hv : χ₁ (P.upperPoint 0) = χ₀ (P.lowerPoint 0) := by simp [χ₁]
      rw [hone χ₁ h₁ (by simp [Fits, hk, hv, hlow χ₁ h₁]) fun χ₂ h₂ hf a ha => ?_]
      · simpa [hv, Elementary.ends] using hnil χ₁ h₁
      · obtain rfl : a = 0 := by omega
        simp only [Fits, hk] at hf
        rw [hf, hv, hlow χ₂ h₂ 0 (by omega)]
    · exact hcross (by simp [hk, Elementary.isCross]) true
    · exact hcross (by simp [hk, Elementary.isCross]) false
    · rw [List.filter_cons_of_neg (by simp [hk, Elementary.isCross])]
      simp only [hk, Elementary.ends] at hone hnone hlow hnil
      have e := threads_cap (P.leftPoints.map χ₀) (P.rightPoints.map χ₀)
        (χ₀ (P.lowerPoint 0)) (χ₀ (P.lowerPoint 1)) (l.flatMap pieceSlices)
        ((l.filter fun P => P.kind.isCross).map c)
      rw [List.length_map, List.length_map] at e
      refine (congrArg (fun x => _ ∧ Multiset.card x = _) e).mpr ?_
      by_cases h : χ₀ (P.lowerPoint 1) = χ₀ (P.lowerPoint 0)
      · rw [if_pos h, hone χ₀ (fun _ _ => rfl) (by simpa [Fits, hk] using h)
          fun _ _ _ a ha => absurd ha (by omega)]
        simpa using hnil χ₀ fun _ _ => rfl
      · rw [if_neg h, hnone fun χ₁ h₁ hf => h (by
          rw [← hlow χ₁ h₁ 0 (by omega), ← hlow χ₁ h₁ 1 (by omega)]
          simpa [Fits, hk] using hf)]
        simp
    · rw [List.filter_cons_of_neg (by simp [hk, Elementary.isCross])]
      have e := threads_cup (P.leftPoints.map χ₀) (P.rightPoints.map χ₀)
        (l.flatMap pieceSlices) ((l.filter fun P => P.kind.isCross).map c)
      rw [List.length_map, List.length_map] at e
      refine (congrArg (fun x => _ ∧ Multiset.card x = _) e).mpr ?_
      simp only [hk, Elementary.ends] at hmem hnil
      let χ₁ : Bool → ℕ × ℕ → Bool := fun a =>
        Function.update (Function.update χ₀ (P.upperPoint 0) a) (P.upperPoint 1) a
      have h₁ : ∀ a x, (∀ b < 2, x ≠ P.upperPoint b) → χ₁ a x = χ₀ x := fun a x hx => by
        simp [χ₁, hx 0 (by omega), hx 1 (by omega)]
      have hv : ∀ a, χ₁ a (P.upperPoint 0) = a ∧ χ₁ a (P.upperPoint 1) = a := fun a => by
        simp [χ₁, hu]
      have hset : colourings c (P :: l) χ₀ = colourings c l (χ₁ true) ∪ colourings c l (χ₁ false) :=
        Set.ext fun χ => (hmem χ).trans ⟨fun ⟨χ₂, a₁, a₂, a₃⟩ => by
          simp only [Fits, hk] at a₂
          have hχ : χ₂ = χ₁ (χ₂ (P.upperPoint 0)) := funext fun x => by
            by_cases hx₀ : x = P.upperPoint 0
            · rw [hx₀, (hv _).1]
            by_cases hx₁ : x = P.upperPoint 1
            · rw [hx₁, (hv _).2, a₂]
            have hx : ∀ b < 2, x ≠ P.upperPoint b := fun b hb => by
              obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
              exacts [hx₀, hx₁]
            rw [a₁ x hx, h₁ _ x hx]
          rw [hχ] at a₃
          generalize χ₂ (P.upperPoint 0) = a at a₃
          cases a
          exacts [Or.inr a₃, Or.inl a₃], fun h => by
          rcases h with h | h
          · exact ⟨χ₁ true, h₁ true, by simp [Fits, hk, hv], h⟩
          · exact ⟨χ₁ false, h₁ false, by simp [Fits, hk, hv], h⟩⟩
      have hdisj : Disjoint (colourings c l (χ₁ true)) (colourings c l (χ₁ false)) :=
        Set.disjoint_left.2 fun χ h h' => by
          have hn : ¬ IsNew l (P.upperPoint 0) := hup _ (by
            simp [Piece.above, hk, Elementary.ends, List.range_succ])
          have := (h.1 _ hn).symm.trans (h'.1 _ hn)
          simp [hv] at this
      obtain ⟨t₁, t₂⟩ := hnil (χ₁ true) (h₁ true)
      obtain ⟨f₁, f₂⟩ := hnil (χ₁ false) (h₁ false)
      rw [hset, Set.ncard_union_eq hdisj t₁ f₁, ← t₂, ← f₂]
      refine ⟨t₁.union f₁, ?_⟩
      simp [List.range_succ, hv]

/-- The points on the line above a piece lie in its row and not left of it, or in the next row. -/
theorem of_mem_above {P : Piece} {x : ℕ × ℕ} (h : x ∈ P.above) :
    x.1 = P.row + 1 ∨ x.1 = P.row ∧ simpleEnds P.left true ≤ x.2 := by
  simp only [Piece.above, Piece.leftPoints, Piece.rightPoints, List.mem_append, List.mem_map] at h
  rcases h with ⟨q, -, rfl⟩ | ⟨q, -, rfl⟩ | ⟨q, -, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl, Nat.le_add_right _ _⟩
  · refine Or.inr ⟨rfl, ?_⟩
    simp only [simpleEnds, List.map_append, List.sum_append]
    omega

/-- A piece of a word reaches no point of the line above a piece that is read before it. -/
theorem pairwise_wordPieces : ∀ (w : List (List Elementary)) (j : ℕ),
    (wordPieces j w).Pairwise fun P Q => ∀ b < Q.kind.ends true, Q.upperPoint b ∉ P.above := by
  have hrow : ∀ (j : ℕ) (s s₁ : List Elementary), (rowPieces j s₁ s).Pairwise fun P Q =>
      ∀ b < Q.kind.ends true, Q.upperPoint b ∉ P.above := by
    intro j s
    induction s with
    | nil => exact fun _ => List.Pairwise.nil
    | cons e s ih =>
      refine fun s₁ => List.pairwise_append.2 ⟨ih _, List.pairwise_singleton _ _, fun P hP Q hQ b hb
        hx => ?_⟩
      obtain rfl := List.mem_singleton.1 hQ
      obtain ⟨hr, he, hl⟩ := mem_rowPieces hP
      obtain ⟨t, ht⟩ : s₁ ++ [e] <+: P.left := List.prefix_of_prefix_length_le
        (List.prefix_append _ s) (he ▸ List.prefix_append _ _) hl
      have h := of_mem_above hx
      simp only [Piece.upperPoint, ← ht, simpleEnds, List.map_append, List.sum_append,
        List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h hb
      omega
  intro w
  induction w with
  | nil => exact fun _ => List.Pairwise.nil
  | cons s w ih =>
    refine fun j => List.pairwise_append.2 ⟨ih _, hrow j s [], fun P hP Q hQ b _ hx => ?_⟩
    have h₁ := (mem_wordPieces hP).1
    have h₂ := (mem_rowPieces hQ).1
    have h := of_mem_above hx
    simp only [Piece.upperPoint] at h
    omega

open FoamCat BorderedKnot.StateSum

variable {W : List (List Elementary)}

/-- The point at an end of a piece. -/
def endPoint (g : ℕ × Bool × ℕ) : ℕ × ℕ :=
  if g.2.1 then (g.1, g.2.2) else (g.1 + 1, g.2.2)

/-- The points at the ends of a piece. -/
theorem endPoint_endOf (P : Piece) (side : Bool) (loc : ℕ) :
    endPoint (P.endOf side loc) = if side then P.upperPoint loc else P.lowerPoint loc := by
  cases side <;> rfl

/-- The neighbouring ends at a point. -/
theorem endPoint_cross (hW : IsSliced W 0 0) {g : ℕ × Bool × ℕ} (hg : IsEnd W g) :
    endPoint (Sliced.cross g) = endPoint g := by
  have h := hg.isOuter hW
  obtain ⟨j, b, a⟩ := g
  cases b <;> simp [isOuter, endPoint, Sliced.cross] at h ⊢
  omega

/-- A point has no other ends than two neighbouring ones. -/
theorem eq_or_eq_cross (hW : IsSliced W 0 0) {g h : ℕ × Bool × ℕ} (hg : IsEnd W g)
    (hh : IsEnd W h) (e : endPoint g = endPoint h) : g = h ∨ g = Sliced.cross h := by
  have o := hg.isOuter hW
  have o' := hh.isOuter hW
  obtain ⟨j, b, a⟩ := g
  obtain ⟨j', b', a'⟩ := h
  cases b <;> cases b' <;>
    simp [isOuter, endPoint, Sliced.cross] at o o' e ⊢ <;> omega

/-- The colours at the corners of a crossing, from the lower right one on. -/
def corner (γ : ℕ × Bool × ℕ → Bool) (P : Piece) : Fin 4 → Bool :=
  ![γ (P.endOf false 1), γ (P.endOf true 1), γ (P.endOf true 0), γ (P.endOf false 0)]

/-- The points of a closed word. -/
theorem isNew_wordPieces (hW : IsSliced W 0 0) {x : ℕ × ℕ} :
    IsNew (wordPieces 0 W) x ↔ ∃ g, IsEnd W g ∧ endPoint g = x := by
  constructor
  · rintro ⟨Q, hQ, b, hb, rfl⟩
    exact ⟨Q.endOf true b, (mem_of_mem_wordPieces hQ).isEnd hb, endPoint_endOf Q true b⟩
  · rintro ⟨g, hg, rfl⟩
    have key : ∀ g, IsEnd W g → g.2.1 = true → IsNew (wordPieces 0 W) (endPoint g) := by
      rintro ⟨j, b, a⟩ hg (rfl : b = true)
      obtain ⟨s₁, e, s₂, loc, hrow, hloc, ha⟩ := hg.exists_piece
      have hP := mem_wordPieces_of_getElem? (j := 0) hrow
      rw [Nat.zero_add] at hP
      exact ⟨_, hP, loc, hloc, Prod.ext rfl ha⟩
    by_cases hb : g.2.1 = true
    · exact key g hg hb
    · rw [← endPoint_cross hW hg]
      refine key _ (hg.cross hW) ?_
      obtain ⟨j, b, a⟩ := g
      cases b
      · rfl
      · exact absurd rfl hb

/-- A colouring of a closed word that fits all pieces goes on along the strands and has the given
colours at the crossings. -/
theorem mem_colourings_iff (hW : IsSliced W 0 0) {γ : ℕ × Bool × ℕ → Bool} {χ : ℕ × ℕ → Bool} :
    χ ∈ colourings (corner γ) (wordPieces 0 W) (fun _ => false) ↔
      (∀ x, (∀ g, IsEnd W g → endPoint g ≠ x) → χ x = false) ∧ ∀ g, IsEnd W g →
        if isCrossEnd W g then χ (endPoint g) = γ g
        else χ (endPoint (Sliced.exit W g)) = χ (endPoint g) := by
  refine and_congr (forall_congr' fun x => ?_) ?_
  · rw [isNew_wordPieces hW]
    simp
  constructor
  · intro h g hg
    obtain ⟨P, side, loc, hM, hl, rfl⟩ : ∃ (P : Piece) (side : Bool) (loc : ℕ), P.Mem W ∧
        loc < P.kind.ends side ∧ P.endOf side loc = g := by
      obtain ⟨s₁, e, s₂, loc, hrow, hloc, ha⟩ := hg.exists_piece
      exact ⟨⟨g.1, s₁, e, s₂⟩, g.2.1, loc, hrow, hloc, Prod.ext rfl (Prod.ext rfl ha.symm)⟩
    have hP := mem_wordPieces_of_getElem? (j := 0) hM
    rw [Nat.zero_add] at hP
    have hf := h _ hP
    rw [hM.isCrossEnd_endOf hl, hM.exit_endOf hl]
    simp only [endPoint_endOf]
    obtain ⟨j, s₁, e, s₂⟩ := P
    have hl' : loc = 0 ∨ loc = 1 := by
      cases e <;> cases side <;> simp [Elementary.ends] at hl <;> omega
    rcases hl' with rfl | rfl <;> cases e <;> cases side <;>
      simp [Elementary.ends, Elementary.isCross, Elementary.through, Fits, corner] at hl hf ⊢ <;>
      simp [hf]
  · intro h P hP
    have hM := mem_of_mem_wordPieces hP
    have key : ∀ side loc, loc < P.kind.ends side → if P.kind.isCross then
        χ (endPoint (P.endOf side loc)) = γ (P.endOf side loc) else
        χ (endPoint (P.endOf (P.kind.through (side, loc)).1 (P.kind.through (side, loc)).2)) =
          χ (endPoint (P.endOf side loc)) := fun side loc hl => by
      have := h _ (hM.isEnd hl)
      rwa [hM.isCrossEnd_endOf hl, hM.exit_endOf hl] at this
    simp only [endPoint_endOf] at key
    obtain ⟨j, s₁, e, s₂⟩ := P
    have h₀ := key false 0
    have h₁ := key false 1
    have h₂ := key true 0
    have h₃ := key true 1
    cases e <;> simp [Elementary.ends, Elementary.isCross, Elementary.through] at h₀ h₁ h₂ h₃
    · exact h₀
    · simp [Fits, corner, h₀, h₁, h₂, h₃]
    · simp [Fits, corner, h₀, h₁, h₂, h₃]
    · exact h₀
    · exact h₂

/-- The colours at the ends of a closed word that are given at the crossings and at one end of each
component without crossings. -/
noncomputable def endColour (W : List (List Elementary)) (γ : ℕ × Bool × ℕ → Bool)
    (v : Fin (freeLeaders W).length → Bool) (g : ℕ × Bool × ℕ) : Bool := by
  classical exact
    if h : ∃ D, FirstCross W g D then γ h.choose
    else if h : ∃ i, ∃ e, Leads W (freeLeaders W)[(i : Fin (freeLeaders W).length).1] (dirEnd e g)
      then v h.choose else false

section

variable {γ : ℕ × Bool × ℕ → Bool} {v : Fin (freeLeaders W).length → Bool} {g D : ℕ × Bool × ℕ}

/-- On a strand that meets a crossing the colour is that at the first one. -/
theorem endColour_of_firstCross (h : FirstCross W g D) : endColour W γ v g = γ D := by
  have hx : ∃ D, FirstCross W g D := ⟨D, h⟩
  rw [endColour, dif_pos hx, hx.choose_spec.unique h]

/-- On a component without crossings the colour is the chosen one. -/
theorem endColour_of_leads (hW : IsSliced W 0 0) (hg : IsEnd W g) (h : ¬ Reaches W g)
    {i : Fin (freeLeaders W).length} {e : Bool} (hi : Leads W (freeLeaders W)[i.1] (dirEnd e g)) :
    endColour W γ v g = v i := by
  have hx : ¬ ∃ D, FirstCross W g D := fun ⟨D, hD⟩ => h (meets_of_firstCross hD)
  have hy : ∃ i, ∃ e, Leads W (freeLeaders W)[(i : Fin (freeLeaders W).length).1] (dirEnd e g) :=
    ⟨i, e, hi⟩
  rw [endColour, dif_neg hx, dif_pos hy]
  obtain ⟨e', he'⟩ := hy.choose_spec
  rw [(freeLeader_unique hW hg he' hi).1]

/-- The colour is the same on the two sides of a line. -/
theorem endColour_cross (hW : IsSliced W 0 0) (hg : IsEnd W g)
    (hγ : ∀ d, γ (dartEnd W (edgeFun W d)) = γ (dartEnd W d)) :
    endColour W γ v (Sliced.cross g) = endColour W γ v g := by
  by_cases h : Reaches W g
  · obtain ⟨D, hD⟩ := exists_firstCross_of_reaches h
    obtain ⟨d, rfl⟩ := exists_dartEnd_eq (mem_dartEnds_iff.2 ⟨hD.isEnd hW hg, hD.isCrossEnd_eq⟩)
    have h' := (FirstCross.reverse hW (hg.cross hW) (by rwa [hg.cross_cross hW]) _).1
      (firstCross_edgeFun hW d)
    rw [endColour_of_firstCross h', endColour_of_firstCross hD, hγ]
  · obtain ⟨i, e, hi⟩ := exists_freeLeader hW hg h
    have h' : ¬ Reaches W (Sliced.cross g) := fun h' => h (reaches_of_cross hW hg h')
    have hi' : Leads W (freeLeaders W)[i.1] (dirEnd (!e) (Sliced.cross g)) := by
      cases e
      · simpa [dirEnd, hg.cross_cross hW] using hi
      · simpa [dirEnd] using hi
    rw [endColour_of_leads hW hg h hi, endColour_of_leads hW (hg.cross hW) h' hi']

/-- The colour goes on along a piece that is not a crossing. -/
theorem endColour_exit (hW : IsSliced W 0 0) (hg : IsEnd W g) (hc : isCrossEnd W g = false)
    (hγ : ∀ d, γ (dartEnd W (edgeFun W d)) = γ (dartEnd W d)) :
    endColour W γ v (Sliced.exit W g) = endColour W γ v g := by
  rw [← endColour_cross hW hg.exit hγ]
  change endColour W γ v (Sliced.next W g) = _
  by_cases h : Reaches W g
  · obtain ⟨D, hD⟩ := exists_firstCross_of_reaches h
    rw [endColour_of_firstCross hD, endColour_of_firstCross ((firstCross_next_iff hc).2 hD)]
  · obtain ⟨i, e, hi⟩ := exists_freeLeader hW hg h
    have hl : Leads W g (Sliced.next W g) := ⟨1, rfl⟩
    have h' : ¬ Reaches W (Sliced.next W g) := fun h' => h (hl.meets h')
    have hi' : Leads W (freeLeaders W)[i.1] (dirEnd e (Sliced.next W g)) := by
      cases e
      · exact hi.trans hl
      · exact hi.trans ((hl.cross hW hg).symm hW ((hg.next hW).cross hW))
    rw [endColour_of_leads hW hg h hi, endColour_of_leads hW (hg.next hW) h' hi']

end

section

variable {γ : ℕ × Bool × ℕ → Bool} {χ : ℕ × ℕ → Bool}

/-- A colouring that goes on along the strands is constant up to the first crossing. -/
theorem colour_iterate (hW : IsSliced W 0 0) (hχ : ∀ g, IsEnd W g → isCrossEnd W g = false →
      χ (endPoint (Sliced.exit W g)) = χ (endPoint g)) {g : ℕ × Bool × ℕ} (hg : IsEnd W g) :
    ∀ k, (∀ i < k, isCrossEnd W ((Sliced.next W)^[i] g) = false) →
      χ (endPoint ((Sliced.next W)^[k] g)) = χ (endPoint g)
  | 0, _ => rfl
  | k + 1, h => by
    have hk := hg.iterate_next hW k
    rw [Function.iterate_succ_apply', Sliced.next, endPoint_cross hW hk.exit,
      hχ _ hk (h k (Nat.lt_succ_self k)), colour_iterate hW hχ hg k fun i hi => h i (by omega)]

/-- **The colourings of a closed word** with given colours at the crossings: if these agree at the
two ends of every arc, a colour may be chosen on each component without crossings, and otherwise
there is none. -/
theorem ncard_colourings (hW : IsSliced W 0 0) (γ : ℕ × Bool × ℕ → Bool) :
    (colourings (corner γ) (wordPieces 0 W) fun _ => false).ncard =
      if ∀ d, γ (dartEnd W (edgeFun W d)) = γ (dartEnd W d) then 2 ^ (freeLeaders W).length
      else 0 := by
  have hgo : ∀ χ ∈ colourings (corner γ) (wordPieces 0 W) fun _ => false, ∀ g, IsEnd W g →
      isCrossEnd W g = false → χ (endPoint (Sliced.exit W g)) = χ (endPoint g) :=
    fun χ hχ g hg hc => by simpa [hc] using ((mem_colourings_iff hW).1 hχ).2 g hg
  have hfirst : ∀ χ ∈ colourings (corner γ) (wordPieces 0 W) fun _ => false, ∀ g D, IsEnd W g →
      FirstCross W g D → χ (endPoint g) = γ D := fun χ hχ g D hg hD => by
    have h := ((mem_colourings_iff hW).1 hχ).2 D (hD.isEnd hW hg)
    rw [hD.isCrossEnd_eq] at h
    obtain ⟨k, hk, -, rfl⟩ := hD
    exact (colour_iterate hW (hgo χ hχ) hg k hk).symm.trans (by simpa using h)
  split_ifs with hγ
  · have hend : ∀ i : Fin (freeLeaders W).length, IsEnd W (freeLeaders W)[i.1] ∧
        ¬ Reaches W (freeLeaders W)[i.1] := fun i =>
      let h := mem_freeLeaders hW (List.getElem_mem i.2)
      ⟨h.1, h.2.2⟩
    rw [← Nat.card_coe_set_eq, Nat.card_eq_of_bijective (β := Fin (freeLeaders W).length → Bool)
      (fun χ i => χ.1 (endPoint (freeLeaders W)[i.1])) ⟨fun χ χ' h => ?_, fun v => ?_⟩]
    · simp
    · refine Subtype.ext (funext fun x => ?_)
      by_cases hx : ∃ g, IsEnd W g ∧ endPoint g = x
      · obtain ⟨g, hg, rfl⟩ := hx
        by_cases hr : Reaches W g
        · obtain ⟨D, hD⟩ := exists_firstCross_of_reaches hr
          rw [hfirst _ χ.2 g D hg hD, hfirst _ χ'.2 g D hg hD]
        · obtain ⟨i, e, k, hk⟩ := exists_freeLeader hW hg hr
          have he : endPoint (dirEnd e g) = endPoint g := by
            cases e
            exacts [rfl, endPoint_cross hW hg]
          have hno : ∀ j < k, isCrossEnd W ((Sliced.next W)^[j] (freeLeaders W)[i.1]) = false :=
            fun j _ => by simpa using fun hj => (hend i).2 ⟨j, hj⟩
          rw [← he, ← hk, colour_iterate hW (hgo _ χ.2) (hend i).1 k hno,
            colour_iterate hW (hgo _ χ'.2) (hend i).1 k hno]
          exact congrFun h i
      · have hx' : ∀ g, IsEnd W g → endPoint g ≠ x := fun g hg e => hx ⟨g, hg, e⟩
        rw [((mem_colourings_iff hW).1 χ.2).1 x hx', ((mem_colourings_iff hW).1 χ'.2).1 x hx']
    · classical
      let χ : ℕ × ℕ → Bool := fun x =>
        if h : ∃ g, IsEnd W g ∧ endPoint g = x then endColour W γ v h.choose else false
      have hχ : ∀ g, IsEnd W g → χ (endPoint g) = endColour W γ v g := fun g hg => by
        have h : ∃ g', IsEnd W g' ∧ endPoint g' = endPoint g := ⟨g, hg, rfl⟩
        refine (dif_pos h).trans ?_
        rcases eq_or_eq_cross hW h.choose_spec.1 hg h.choose_spec.2 with e | e <;> rw [e]
        exact endColour_cross hW hg hγ
      refine ⟨⟨χ, (mem_colourings_iff hW).2 ⟨fun x hx => dif_neg fun ⟨g, hg, e⟩ => hx g hg e,
        fun g hg => ?_⟩⟩, funext fun i => ?_⟩
      · split_ifs with hc
        · rw [hχ g hg, endColour_of_firstCross (firstCross_self hc)]
        · rw [hχ g hg, hχ _ hg.exit, endColour_exit hW hg (by simpa using hc) hγ]
      · exact (hχ _ (hend i).1).trans (endColour_of_leads hW (hend i).1 (hend i).2 (e := false)
          (Leads.refl _))
  · refine (congrArg Set.ncard (Set.eq_empty_iff_forall_notMem.2 fun χ hχ => hγ fun d => ?_)).trans
      (Set.ncard_empty _)
    obtain ⟨hD, hc⟩ := mem_dartEnds_iff.1 (dartEnd_mem d)
    rw [← hfirst χ hχ _ _ (hD.cross hW) (firstCross_edgeFun hW d), endPoint_cross hW hD,
      hfirst χ hχ _ _ hD (firstCross_self hc)]

end

/-- The types of the crossings of the slices of pieces. -/
theorem flags_flatMap_pieceSlices : ∀ l : List Piece, flags (l.flatMap pieceSlices) =
    (l.filter fun P => P.kind.isCross).map fun P => P.kind == Elementary.crossPos
  | [] => rfl
  | P :: l => by
    rw [List.flatMap_cons, flags_append, flags_flatMap_pieceSlices l]
    obtain ⟨j, s, e, r⟩ := P
    cases e <;> rfl

/-- The crossings of the code of a word are its crossing pieces. -/
theorem exists_crossing_bijective {cs : List Piece}
    (hcs : ((wordPieces 0 W).filter fun P => P.kind.isCross) = cs) :
    ∃ f : Fin cs.length → Fin ((dartEnds W).length / 4), Function.Bijective f ∧
      ∀ i, dartEnd W (f i, 0) = cs[i.1].endOf false 0 ∧
        dartEnd W (f i, 1) = cs[i.1].endOf false 1 ∧ dartEnd W (f i, 2) = cs[i.1].endOf true 1 ∧
        dartEnd W (f i, 3) = cs[i.1].endOf true 0 := by
  have hmem : ∀ P ∈ cs, P.Mem W ∧ P.kind.isCross = true := fun P hP => by
    rw [← hcs] at hP
    exact ⟨mem_of_mem_wordPieces (List.mem_filter.1 hP).1, (List.mem_filter.1 hP).2⟩
  choose f hf using fun i : Fin cs.length => exists_crossing_dartEnd
    (hmem _ (List.getElem_mem i.2)).1 (hmem _ (List.getElem_mem i.2)).2
  refine ⟨f, ⟨fun i i' h => ?_, fun c => ?_⟩, hf⟩
  · have h₀ : cs[i.1].endOf false 0 = cs[i'.1].endOf false 0 :=
      (hf i).1.symm.trans (h ▸ (hf i').1)
    have hl : ∀ P ∈ cs, 0 < P.kind.ends false := fun P hP => by
      have := (hmem P hP).2
      revert this
      cases P.kind <;> simp [Elementary.isCross, Elementary.ends]
    have hat := (hmem _ (List.getElem_mem i.2)).1.pieceAt_endOf (hl _ (List.getElem_mem i.2))
    rw [h₀, (hmem _ (List.getElem_mem i'.2)).1.pieceAt_endOf (hl _ (List.getElem_mem i'.2))] at hat
    simp only [Option.some.injEq, Prod.mk.injEq] at hat
    have hnd : (cs.map Piece.key).Nodup :=
      hcs ▸ (nodup_key_wordPieces W 0).sublist (List.filter_sublist.map _)
    have hkey : cs[i.1].key = cs[i'.1].key := Prod.ext (congrArg Prod.fst h₀ :) hat.1.symm
    exact Fin.ext ((hnd.getElem_inj_iff (hi := by simp) (hj := by simp)).1 (by simpa using hkey))
  · obtain ⟨j, s₁, e, s₂, hrow, he, h₀, -⟩ := exists_piece_dartEnd c
    have hP : (⟨0 + j, s₁, e, s₂⟩ : Piece) ∈ cs :=
      hcs ▸ List.mem_filter.2 ⟨mem_wordPieces_of_getElem? hrow, he⟩
    obtain ⟨i, hi, hiP⟩ := List.mem_iff_getElem.1 hP
    exact ⟨⟨i, hi⟩, congrArg Prod.fst (dartEnd_injective (a₁ := (f ⟨i, hi⟩, 0)) (a₂ := (c, 0)) (by
      simp [(hf ⟨i, hi⟩).1, h₀, hiP]))⟩

/-- The threadings of the slices of a closed word of rows. -/
theorem count_threads (hW : IsSliced W 0 0) (γ : ℕ × Bool × ℕ → Bool) :
    (threads ((wordPieces 0 W).flatMap pieceSlices)
      (((wordPieces 0 W).filter fun P => P.kind.isCross).map (corner γ)) []).card =
      if ∀ d, γ (dartEnd W (edgeFun W d)) = γ (dartEnd W d) then 2 ^ (freeLeaders W).length
      else 0 := by
  have h := (card_threads (corner γ) (wordPieces 0 W) (isPieceChain_wordPieces W 0 0 0 hW)
    (pairwise_wordPieces W 0) (by simp [linePoints]) fun _ => false).2
  rwa [ncard_colourings hW, show (linePoints (0 + W.length) 0).map (fun _ => false) = [] from rfl]
    at h

/-- **The code of a closed sliced diagram is the official code of a word of rows** whose pieces,
read from the bottom up, are its slices. -/
theorem isIso_linkDiagram (hW : IsSliced W 0 0) (d : SlicedTangle Unit (NoCoupon Unit) [] [])
    (hd : forget d.slices = (wordPieces 0 W).flatMap pieceSlices) :
    d.linkDiagram.toUnorientedDiagram.IsIso (toPD W).toUnoriented := by
  obtain ⟨cs, hcs⟩ : ∃ cs, ((wordPieces 0 W).filter fun P => P.kind.isCross) = cs := ⟨_, rfl⟩
  obtain ⟨f, hf, hend⟩ := exists_crossing_bijective hcs
  obtain ⟨S, hS⟩ : ∃ S, slots d.slices = S := ⟨_, rfl⟩
  have hflags : S.map (fun s => decide (s = 0 ∨ s = 2)) =
      cs.map fun P => P.kind == Elementary.crossPos := by
    rw [← hS, ← flags_forget, hd, flags_flatMap_pieceSlices, hcs]
  have hlen : S.length = cs.length := by simpa using congrArg List.length hflags
  have hnum : d.linkDiagram.numCrossings = cs.length := by
    rw [numCrossings_linkDiagram, hS, hlen]
  rw [toPD_eq_wordPD hW]
  set Q := wordPD W hW with hQ
  let e : Fin d.linkDiagram.numCrossings ≃ Fin Q.numCrossings :=
    (finCongr hnum).trans (Equiv.ofBijective f hf)
  let r : Fin d.linkDiagram.numCrossings → Bool := fun i =>
    decide (S[i.1] = 1 ∨ S[i.1] = 2)
  refine UnorientedDiagram.isIso_of_pinCount e r fun F => ?_
  set φ := UnorientedDiagram.slotEquiv (D := d.linkDiagram.toUnorientedDiagram)
    (D' := Q.toUnoriented) e r
  let b : ZMod 2 → Bool := fun z => decide (z = 1)
  have hb : ∀ x y, b x = b y ↔ x = y := by decide
  let γ := Function.extend (dartEnd W) (fun y => b (F (Q.slotMap.symm y))) fun _ => false
  have hγ : ∀ y, γ (dartEnd W y) = b (F (Q.slotMap.symm y)) :=
    dartEnd_injective.extend_apply _ _
  let G : ℕ → Fin 4 → Bool := fun i q =>
    if h : i < d.linkDiagram.numCrossings then b (F (φ (⟨i, h⟩, q))) else false
  have hG : ∀ x : Fin d.linkDiagram.numCrossings × Fin 4, G x.1 x.2 = b (F (φ x)) := fun x =>
    dif_pos x.1.2
  have hcorners : corners d.slices 0 G = cs.map (corner γ) := by
    refine List.ext_getElem (by simp [corners, hS, hlen]) fun i h₁ h₂ => funext fun q => ?_
    have hi : i < cs.length := by simpa using h₂
    obtain ⟨h0, h1, h2, h3⟩ := hend ⟨i, hi⟩
    have hodd : Q.oddOver (f ⟨i, hi⟩) = !(cs[i].kind == Elementary.crossPos) := by
      have hM : cs[i] ∈ (wordPieces 0 W).filter fun P => P.kind.isCross := hcs ▸ List.getElem_mem hi
      obtain ⟨hM, hc⟩ := List.mem_filter.1 hM
      have hc' : cs[i].kind = .crossPos ∨ cs[i].kind = .crossNeg := by
        revert hc
        cases cs[i].kind <;> simp [Elementary.isCross]
      have ho : Q.oddOver (f ⟨i, hi⟩) = isNegEnd W (dartEnd W (f ⟨i, hi⟩, 0)) := by
        change PD.overOfOdd (fun c => isNegEnd W ((dartEnds W).getD (4 * c.val) (0, false, 0)))
          (f ⟨i, hi⟩, 1) = _
        simp [PD.overOfOdd, dartEnd]
      rw [ho, h0, isNegEnd, (mem_of_mem_wordPieces hM).pieceAt_endOf (by
        rcases hc' with h | h <;> simp [h, Elementary.ends])]
      rcases hc' with h | h <;> simp [h]
    have hflag : decide (S[i] = 0 ∨ S[i] = 2) = (cs[i].kind == Elementary.crossPos) := by
      have := congrArg (fun l : List Bool => l[i]?) hflags
      simpa [hi, hlen] using this
    have e₁ : (corners d.slices 0 G)[i] q = b (F (φ (⟨i, hnum ▸ hi⟩, q - S[i]))) := by
      refine (congrFun (List.getElem_map _) q).trans ?_
      rw [← hG]
      simp [hS, hi, hlen]
    have e₂ : (cs.map (corner γ))[i] q = γ (dartEnd W (f ⟨i, hi⟩, (q + 1 : Fin 4))) := by
      rw [List.getElem_map]
      fin_cases q
      exacts [congrArg γ h1.symm, congrArg γ h2.symm, congrArg γ h3.symm, congrArg γ h0.symm]
    rw [e₁, e₂, hγ]
    refine congrArg b (congrArg F (Prod.ext rfl ?_))
    show q - S[i] + (if decide (S[i] = 1 ∨ S[i] = 2) then 2 else 0) =
      (q + 1 : Fin 4) - (if Q.oddOver (f ⟨i, hi⟩) then 0 else 1)
    rw [hodd, ← hflag]
    exact (by decide : ∀ q s : Fin 4, q - s + (if decide (s = 1 ∨ s = 2) then 2 else 0) =
      q + 1 - if !decide (s = 0 ∨ s = 2) then 0 else 1) q _
  have key := count_threads_linkDiagram d G
  have hnil : ∀ T ∈ threads (forget d.slices) (corners d.slices 0 G) [], [] = T := fun T hT =>
    (List.length_eq_zero_iff.1 (length_of_mem_threads (isPath_forget d.isPath) hT rfl)).symm
  rw [Multiset.count_eq_card.2 hnil, hcorners, hd, ← hcs, count_threads hW] at key
  refine (if_congr (forall_congr' fun x => ?_) rfl rfl).trans (key.symm.trans
    (if_congr ⟨fun h x => ?_, fun h y => ?_⟩ rfl rfl))
  · rw [hG, hG, hb]
    rfl
  · have := (hb _ _).1 ((hγ _).symm.trans ((h (Q.slotMap x)).trans (hγ _)))
    exact this.trans (congrArg F (Q.slotMap.symm_apply_apply x))
  · rw [hγ, hγ, hb]
    exact (congrArg (fun z => F (Q.slotMap.symm (Q.edge z)))
      (Q.slotMap.apply_symm_apply y)).symm.trans (h (Q.slotMap.symm y))

/-- The pieces of a word, cut in two. -/
theorem wordPieces_append (w w' : List (List Elementary)) (j : ℕ) :
    wordPieces j (w ++ w') = wordPieces (j + w.length) w' ++ wordPieces j w := by
  induction w generalizing j with
  | nil => simp [wordPieces]
  | cons s w ih =>
    rw [List.cons_append, wordPieces, ih, wordPieces, List.append_assoc, List.length_cons,
      Nat.add_right_comm, Nat.add_assoc]

/-- The slices of a row with vertical strands on both sides of a piece. -/
theorem slices_rowPieces (j l r : ℕ) (s₁ : List Elementary) (e : Elementary) :
    (rowPieces j s₁ (List.replicate l .id ++ e :: List.replicate r .id)).flatMap pieceSlices =
      pieceSlices ⟨j, s₁ ++ List.replicate l .id, e, List.replicate r .id⟩ := by
  have hid : ∀ (k : ℕ) (s₁ : List Elementary),
      (rowPieces j s₁ (List.replicate k .id)).flatMap pieceSlices = [] := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro s₁
      rw [List.replicate_succ, rowPieces, List.flatMap_append, ih]
      rfl
  induction l generalizing s₁ with
  | zero =>
    rw [List.replicate_zero, List.nil_append, List.append_nil, rowPieces, List.flatMap_append, hid,
      List.nil_append, List.flatMap_singleton]
  | succ l ih =>
    rw [List.replicate_succ, List.cons_append, rowPieces, List.flatMap_append, ih,
      List.append_assoc]
    exact List.append_nil _

/-- The slices of the rows of slices are these slices. -/
theorem slices_rows (A : List UnorientedSlice) (j : ℕ) :
    (wordPieces j (UnorientedRows.rows A)).flatMap pieceSlices = A := by
  have hid : ∀ (k : ℕ) (b : Bool), simpleEnds (List.replicate k .id) b = k := fun k b => by
    simp [simpleEnds, show Elementary.id.ends b = 1 from rfl]
  induction A generalizing j with
  | nil => rfl
  | cons x A ih =>
    rw [UnorientedRows.rows, List.map_cons, List.reverse_cons, wordPieces_append,
      List.flatMap_append, ← UnorientedRows.rows, ih, wordPieces, wordPieces, List.nil_append,
      UnorientedRows.row, slices_rowPieces]
    obtain ⟨l, g, r⟩ := x
    rcases g with (_ | _) | _ | _ <;>
      simp [pieceSlices, UnorientedRows.generatorEquiv, UnorientedRows.piece, Piece.leftPoints,
        Piece.rightPoints, hid]

/-- **The code of a closed sliced diagram is the official code of its rows.** -/
theorem isIso_linkDiagram_rows (d : SlicedTangle Unit (NoCoupon Unit) [] []) :
    d.linkDiagram.toUnorientedDiagram.IsIso
      (toPD (UnorientedRows.rows (forget d.slices))).toUnoriented :=
  isIso_linkDiagram (UnorientedRows.isSliced_rows_iff.2 (isPath_forget d.isPath)) d
    (slices_rows _ 0).symm

/-- The slices of a chain of pieces fit together. -/
theorem isPath_slices : ∀ {l : List Piece} {L L' : List (ℕ × ℕ)}, IsPieceChain L l L' →
    UnorientedSlicedTangle.IsPath L.length (l.flatMap pieceSlices) L'.length
  | [], _, _, h => congrArg List.length h
  | P :: l, L, L', ⟨hL, h⟩ => by
    subst hL
    have ih := isPath_slices h
    rw [List.flatMap_cons, pieceSlices]
    simp only [Piece.above, Piece.below, List.length_append, List.length_map, List.length_range]
      at ih ⊢
    rcases hk : P.kind with _ | _ | _ | _ | _ <;> simp only [hk, Elementary.ends] at ih ⊢
    · exact ih
    all_goals exact ⟨rfl, ih⟩

/-- **A closed word of slices draws a link exactly when the official code of its rows, with some
directions, is a diagram of the link.** -/
theorem draws_iff (hW : IsSliced W 0 0) {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} :
    Draws ((wordPieces 0 W).flatMap pieceSlices) L.toPeriodOne ↔
      ∃ o : (toPD W).Orientation, (toPD W).IsDiagramOf o L := by
  rw [PD.exists_isDiagramOf_iff_represents]
  constructor
  · rintro ⟨d, L', hd, hr, hL⟩
    exact (UnorientedDiagram.Represents.of_linkDiagram hr
      (isIso_linkDiagram hW d hd)).of_isIsotopicUnoriented hL.symm
  · rintro ⟨E, hE, r, hr⟩
    obtain ⟨d, hd⟩ := exists_lift (isPath_slices (isPieceChain_wordPieces W 0 0 0 hW))
    obtain ⟨L', hL', hiso⟩ :=
      exists_represents_of_isIso hr (hE.trans (isIso_linkDiagram hW d hd).symm)
    exact ⟨d, L', hd, hL', Link.IsIsotopicUnoriented.trans ⟨r, Link.isIsotopic_refl _⟩ hiso⟩

end Published3.Links.SlicedCode
