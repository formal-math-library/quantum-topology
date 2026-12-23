import Canon.Other.Proofs.Knot.Tangle.BottomTangleClosure
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Loose
import Canon.Other.Proofs.Lemmas.Knot.Tangle.PieceColours
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SelfWrithe

/-!
# Closures of bottom tangles coloured by their components

The arcs below a bottom tangle with a colour for each component, and the colouring of the tangle
itself by its components. Together they label the closure with any curls by its components.

## Main definitions

* `Canon.BottomTangleDiagram.colouredArcs`

## Main results

* `Canon.BottomTangleDiagram.exists_componentColouring`
-/

noncomputable section

namespace Canon.BottomTangleDiagram

open SlicedTangle

universe u

variable {κ : Type u} {κ' : Type u}

/-- The bottom line of a bottom tangle with a colour for each component. -/
def pairEnds : ∀ {n : ℕ}, (Fin n → κ) → List (TangleEnd κ)
  | 0, _ => []
  | _ + 1, c => (c 0, false) :: (c 0, true) :: pairEnds fun i => c i.succ

/-- The colours along the bottom line. -/
def pairColours {α : Type*} : ∀ {n : ℕ}, (Fin n → α) → List α
  | 0, _ => []
  | _ + 1, c => c 0 :: c 0 :: pairColours fun i => c i.succ

/-- A small arc of one colour with `|z|` curls of the sign of `z`. -/
def colouredArc (a : κ) (z : ℤ) : List (Slice κ (NoCoupon κ)) :=
  ⟨[], .cup (a, false), []⟩ ::
    (List.replicate z.natAbs
      ((curlWord (a, true) (decide (0 < z))).map (Slice.whisker · [(a, false)] []))).flatten

/-- The arcs side by side, the arc `i` of the colour `c i`. -/
def colouredArcs : ∀ {n : ℕ}, (Fin n → κ) → (Fin n → ℤ) → List (Slice κ (NoCoupon κ))
  | 0, _, _ => []
  | _ + 1, c, f => colouredArc (c 0) (f 0) ++
      (colouredArcs (fun i => c i.succ) fun i => f i.succ).map
        (Slice.whisker · [(c 0, false), (c 0, true)] [])

theorem isPath_colouredArc (a : κ) (z : ℤ) :
    IsPath [] (colouredArc a z) [(a, false), (a, true)] := by
  refine ⟨rfl, ?_⟩
  induction z.natAbs with
  | zero => exact rfl
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons]
    exact ((isPath_curlWord (a, true) _).whisker [(a, false)] []).append ih

theorem isPath_colouredArcs : ∀ {n : ℕ} (c : Fin n → κ) (f : Fin n → ℤ),
    IsPath [] (colouredArcs c f) (pairEnds c)
  | 0, _, _ => rfl
  | _ + 1, c, f => by
    have h := (isPath_colouredArcs (fun i => c i.succ) fun i => f i.succ).whisker
      [(c 0, false), (c 0, true)] []
    simp only [List.append_nil] at h
    exact (isPath_colouredArc (c 0) (f 0)).append h

theorem colourStrands_colouredArcs (g : κ → κ') : ∀ {n : ℕ} (c : Fin n → κ) (f : Fin n → ℤ),
    (colouredArcs c f).map (Slice.colourStrands g) = colouredArcs (g ∘ c) f
  | 0, _, _ => rfl
  | _ + 1, c, f => by
    refine (List.map_append ..).trans (congrArg₂ (· ++ ·) ?_ ((List.map_map.trans
      ((List.map_congr_left fun x _ => ?_).trans List.map_map.symm)).trans
      (congrArg _ (colourStrands_colouredArcs g (fun i => c i.succ) fun i => f i.succ))))
    · simp [colouredArc, List.map_flatten, Slice.colourStrands, Generator.colourStrands,
        Slice.whisker, curlWord, TangleEnd.flip]
    · exact Slice.colourStrands_whisker _ x _ _

theorem slices_curls (pos : Bool) : ∀ m : ℕ,
    (curls pos m).slices = (List.replicate m (curl pos).slices).flatten
  | 0 => rfl
  | m + 1 => by
    rw [List.replicate_succ', List.flatten_append, ← slices_curls pos m]
    rfl

/-- Without colours the arcs are those of the closure. -/
theorem colouredArcs_unit : ∀ {n : ℕ} (f : Fin n → ℤ),
    colouredArcs (fun _ => ()) f = (framedArcs f).slices
  | 0, _ => rfl
  | n + 1, f => by
    rw [show framedArcs f = (framedArc (f 0)).tensor (framedArcs fun i => f i.succ) from rfl]
    simp [colouredArcs, SlicedTangle.tensor, SlicedTangle.comp, slices_curls,
      colouredArc, framedArc, colouredArcs_unit, curl, curlWord, Slice.whisker, TangleEnd.flip,
      List.map_flatten, bottomEnds]

/-- Every arc has its colour. -/
theorem exists_mem_colouredArcs : ∀ {n : ℕ} (c : Fin n → κ) (f : Fin n → ℤ) (i : Fin n),
    ∃ x ∈ colouredArcs c f, ∃ a ∈ x.src ++ x.tgt, a.1 = c i
  | 0, _, _, i => i.elim0
  | _ + 1, c, f, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨_, List.mem_append_left _ (List.mem_cons_self ..), (c 0, false),
        by simp [Slice.tgt, Generator.tgt], rfl⟩
    · obtain ⟨x, hx, a, ha, e⟩ := exists_mem_colouredArcs (fun i => c i.succ) (fun i => f i.succ) j
      refine ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨x, hx, rfl⟩), a, ?_, e⟩
      simp [Slice.src, Slice.tgt, Slice.whisker] at ha ⊢
      tauto

/-- The arcs count the curls for their colours. -/
theorem selfWrithe_colouredArcs [DecidableEq κ] (k : κ) : ∀ {n : ℕ} (c : Fin n → κ)
    (f : Fin n → ℤ), selfWrithe k (colouredArcs c f) = ∑ i, if c i = k then f i else 0
  | 0, _, _ => by simp [colouredArcs, selfWrithe, selfWeight]
  | _ + 1, c, f => by
    have h : ∀ m : ℕ, selfWrithe k (List.replicate m ((curlWord (c 0, true) (decide (0 < f 0))).map
        (Slice.whisker · [(c 0, false)] []))).flatten =
          m * if c 0 = k then (if 0 < f 0 then 1 else -1) else 0 := by
      intro m
      induction m with
      | zero => simp [selfWrithe, selfWeight]
      | succ m ih =>
        rw [List.replicate_succ, List.flatten_cons, selfWrithe_append, selfWrithe_whisker,
          selfWrithe_curlWord, ih]
        push_cast
        split_ifs <;> simp_all
        all_goals ring
    rw [colouredArcs, selfWrithe_append, selfWrithe_whisker, selfWrithe_colouredArcs k,
      Fin.sum_univ_succ, colouredArc, ← List.singleton_append, selfWrithe_append, h]
    simp [selfWrithe, selfWeight, Slice.selfFactor]
    split_ifs with h₁ h₂
    · exact abs_of_pos h₂
    · rw [abs_of_nonpos (not_lt.1 h₂), neg_neg]
    · rfl

/-- The curls on the arcs can be undone. -/
theorem plainIsotopic_colouredArcs : ∀ {n : ℕ} (c : Fin n → κ) (f : Fin n → ℤ),
    PlainIsotopic [] (pairEnds c) (colouredArcs c f) (colouredArcs c 0)
  | 0, _, _ => .refl rfl
  | _ + 1, c, f => by
    have h₁ : PlainIsotopic [] [(c 0, false), (c 0, true)]
        (colouredArc (c 0) (f 0)) (colouredArc (c 0) 0) := by
      have hcup : IsPath [] [(⟨[], .cup (c 0, false), []⟩ : Slice κ (NoCoupon κ))]
          [(c 0, false), (c 0, true)] := ⟨rfl, rfl⟩
      refine (PlainIsotopic.refl hcup).append ?_
      induction (f 0).natAbs with
      | zero => exact .refl rfl
      | succ m ih =>
        rw [List.replicate_succ, List.flatten_cons]
        exact (((PlainIsotopic.uncurl (c 0, true) _).whisker [(c 0, false)] []).append ih).trans
          (.refl rfl)
    have h₂ := (plainIsotopic_colouredArcs (fun i => c i.succ) fun i => f i.succ).whisker
      [(c 0, false), (c 0, true)] []
    simp only [List.append_nil] at h₂
    exact h₁.append h₂

/-- A trace of the arcs gives each arc one colour. -/
theorem traces_colouredArcs {α : Type*} : ∀ {n : ℕ} (c : Fin n → κ) (f : Fin n → ℤ)
    {T C : List α}, Traces (colouredArcs c f) [] T C →
    ∃ d : Fin n → α, T = pairColours d ∧ ∀ x ∈ C, x ∈ Set.range d
  | 0, _, _, _, _, h => ⟨Fin.elim0, h.1.symm, fun x hx => by simp [h.2] at hx⟩
  | n + 1, c, f, T, C, h => by
    obtain ⟨U, C₁, C₂, h₁, h₂, rfl⟩ := Traces.exists_of_append h
    obtain ⟨-, e, C', rfl, h₁⟩ := h₁
    obtain ⟨rfl, hC'⟩ : U = [e, e] ∧ ∀ x ∈ C', x = e := by
      simp only [List.take_nil, List.drop_nil, List.nil_append, List.append_nil] at h₁
      clear h h₂
      generalize (f 0).natAbs = m at h₁
      induction m generalizing C' with
      | zero => exact ⟨h₁.1.symm, fun x hx => by simp [h₁.2] at hx⟩
      | succ m ih =>
        rw [List.replicate_succ, List.flatten_cons] at h₁
        obtain ⟨V, D₁, D₂, hV, hrest, rfl⟩ := Traces.exists_of_append h₁
        simp [curlWord, Traces, Slice.whisker, TangleEnd.flip] at hV
        obtain ⟨rfl, rfl⟩ := hV
        obtain ⟨hU, hD₂⟩ := ih _ hrest
        exact ⟨hU, fun x hx => by
          rcases List.mem_append.1 hx with hx | hx
          · simpa using hx
          · exact hD₂ x hx⟩
    obtain ⟨N, hN, rfl⟩ := h₂.exists_of_whisker (L := [e, e]) (M := []) (R := [])
      (by simp) rfl rfl
    obtain ⟨d, rfl, hd⟩ := traces_colouredArcs _ _ hN
    refine ⟨Fin.cons e d, by simp [pairColours], fun x hx => ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · refine ⟨0, ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · simp
      · simp [hC' x hx]
    · obtain ⟨i, rfl⟩ := hd x hx
      exact ⟨i.succ, by simp⟩

theorem withColours_pairColours {α : Type u} : ∀ {n : ℕ} (c : Fin n → α),
    withColours (pairColours c) (bottomEnds n) = pairEnds c
  | 0, _ => rfl
  | _ + 1, c => by
    simp only [pairColours, pairEnds, ← withColours_pairColours fun i => c i.succ]
    rfl

theorem length_pairColours {α : Type*} : ∀ {n : ℕ} (c : Fin n → α),
    (pairColours c).length = (bottomEnds n).length
  | 0, _ => rfl
  | _ + 1, c => congrArg (· + 2) (length_pairColours fun i => c i.succ)

theorem getElem_pairColours {α : Type*} : ∀ {n : ℕ} (c : Fin n → α) (j : ℕ)
    (hj : j < (pairColours c).length) (hi : j / 2 < n), (pairColours c)[j] = c ⟨j / 2, hi⟩
  | _ + 1, c, 0, _, _ => rfl
  | _ + 1, c, 1, _, _ => rfl
  | n + 1, c, j + 2, hj, hi => by
    show (pairColours fun i => c i.succ)[j]'(Nat.lt_of_add_lt_add_right hj) = _
    rw [getElem_pairColours _ j _ (by omega)]
    exact congrArg c (Fin.ext (by simp))

theorem traces_colourStrands {α : Type*} (g : κ → κ') : ∀ {w : List (Slice κ (NoCoupon κ))}
    {S T C : List α}, Traces (w.map (Slice.colourStrands g) : List (Slice κ' (NoCoupon κ'))) S T C ↔
      Traces w S T C
  | [], _, _, _ => Iff.rfl
  | ⟨l, x, r⟩ :: w, _, _, _ => by
    cases x with
    | coupon box => exact nomatch box
    | _ => simp [Traces, Slice.colourStrands, Generator.colourStrands, traces_colourStrands g]

variable {n : ℕ} (T : BottomTangleDiagram n)

/-- The strands of a bottom tangle take the numbers of their components, and below arcs with any
curls this labels the closure by its components. -/
theorem exists_componentColouring :
    ∃ v : List (Slice (Fin n) (NoCoupon (Fin n))), IsPath (pairEnds _root_.id) v [] ∧
      v.map (Slice.colourStrands fun _ => ()) = T.diagram.slices ∧
      ∀ f (h : IsPath [] (colouredArcs (_root_.id : Fin n → Fin n) f ++ v) []),
        IsComponentLabelled
          (⟨_, h⟩ : SlicedTangle (Fin n) (NoCoupon (Fin n)) [] []) := by
  let e := Equiv.ofBijective _ T.bijective_component
  have hlen : (bottomEnds n).length = 2 * n := by
    simp [List.length_flatten, mul_comm]
  obtain ⟨f₀, C, hC, hb, -⟩ := exists_traces_pieces T.diagram.isPath
    (StrandTrace.initial (bottomEnds n)) fun z => e.symm z
  have hf₀ : (List.ofFn fun j => f₀ ((StrandTrace.initial (bottomEnds n)).top j)) =
      pairColours (_root_.id : Fin n → Fin n) := by
    refine List.ext_getElem (by rw [List.length_ofFn, length_pairColours]) fun j hj hj' => ?_
    rw [List.length_ofFn, hlen] at hj
    rw [getElem_pairColours _ _ _ (by omega), List.getElem_ofFn]
    refine (hb ⟨j, by omega⟩).symm.trans (e.symm_apply_eq.2 ?_)
    rcases Nat.mod_two_eq_zero_or_one j with hj2 | hj2
    · refine (congrArg T.diagram.strandTrace.bottom (Fin.ext ?_)).trans
        (T.component_pair ⟨j / 2, by omega⟩)
      simp
      omega
    · refine congrArg T.diagram.strandTrace.bottom (Fin.ext ?_)
      simp
      omega
  rw [hf₀] at hC
  obtain ⟨v, hv, hrec⟩ := hC.exists_lift T.diagram.isPath (length_pairColours _)
  rw [withColours_pairColours] at hv
  refine ⟨v, hv, hrec, fun f h => isComponentLabelled_of_traces _ (fun i => ?_)
    fun {α} _ {D} hD => ?_⟩
  · obtain ⟨x, hx, a, ha, rfl⟩ := exists_mem_colouredArcs _root_.id f i
    exact ⟨x, List.mem_append_left _ hx, a, ha, rfl⟩
  obtain ⟨U, D₁, D₂, h₁, h₂, rfl⟩ := Traces.exists_of_append hD
  obtain ⟨d, rfl, hd⟩ := traces_colouredArcs _ _ h₁
  rw [← traces_colourStrands fun _ => (),
    show v.map (Slice.colourStrands fun _ => ()) = _ from hrec] at h₂
  let g : Fin (StrandTrace.initial (bottomEnds n)).numPieces → α := fun j =>
    d ⟨j.1 / 2, by have : j.1 < 2 * n := hlen ▸ j.isLt; omega⟩
  have hg : pairColours d =
      List.ofFn fun j => g ((StrandTrace.initial (bottomEnds n)).top j) := by
    refine List.ext_getElem (by rw [List.length_ofFn, length_pairColours]) fun j hj hj' => ?_
    rw [length_pairColours, hlen] at hj
    rw [getElem_pairColours _ _ _ (by omega), List.getElem_ofFn]
    rfl
  rw [hg] at h₂
  obtain ⟨g', -, hbot, -, hD₂⟩ := h₂.exists_pieceColours T.diagram.isPath _ _
  refine ⟨d, fun c hc => ?_⟩
  rcases List.mem_append.1 hc with hc | hc
  · exact hd c hc
  · obtain ⟨z, rfl⟩ := hD₂ c hc
    obtain ⟨i, rfl⟩ := e.surjective z
    exact ⟨i, ((hbot _).trans (congrArg d (Fin.ext (by
      simp [StrandTrace.initial, StrandTrace.bottom]
      omega)))).symm⟩

end Canon.BottomTangleDiagram
