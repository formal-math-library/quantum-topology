/-
Planar isotopies of sliced pictures do not change the Gauss diagram.
-/
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.GaussChange
import Canon.Lemmas.RefinedNotions.TrivalentIsotopy.LocalIsotopies

/-!
# Planar isotopies of pictures and their Gauss diagrams

A planar isotopy of a sliced picture of a trivalent tangle does not change its Gauss diagram, apart
from the numbers of the crossings.

## Main results

The names are in the namespace `RefinedNotions.TrivalentIsotopy`.

* `isRewritten_interchange`: two elementary tangles side by side are met in the other order.
* `isRewritten_zigzag`: a strand that turns up and down again is straightened.
* `isRewritten_slide_cap`, `isRewritten_slide_cup`: a crossing is pushed through a turning point.
* `isRewritten_turned`: a vertex is turned by half a turn.
-/

namespace RefinedNotions.TrivalentIsotopy

open WFoamB WFoamB.Diagram WFoamB.SKTG Published3 Diagram.Layered Function

variable {t : List (TangleEnd Label)} {w w' : Picture [] t}
  {B C M M' : List (SimpleTangle Label Vertex)} {p q : List (TangleEnd Label)}

/-- A local change that keeps the crossings with their numbers does not change the Gauss diagram. -/
theorem isRewritten_of_fits (hw : IsNumbered w) (hw' : IsNumbered w')
    (hlen : (gauss w').loops.length = (gauss w).loops.length)
    (e : w.1 = B ++ M.map (Layer.whisker p q) ++ C)
    (e' : w'.1 = B ++ M'.map (Layer.whisker p q) ++ C) (hM : M ≠ [])
    (hv : couponsOf M' = couponsOf M)
    (hc : (crossed M').map crossingData = (crossed M).map crossingData)
    (h : ∀ (α : Type) (ι : α → α) (F : Mark → Bool → α) (E : End → α) (n : ℕ), Involutive ι →
      ∀ u v, FitsWord ι F E n M u v → FitsWord ι F E n M' u v) :
    IsRewritten (gauss w) (gauss w') := by
  have hl : (crossed M').length = (crossed M).length := by simpa using congrArg List.length hc
  refine isRewritten_of_change hw hw' hlen e e' hM (.of_eq hv) (g := id) (by simp [hl])
    (fun c _ => by rw [id, ← List.getElem?_map, ← List.getElem?_map, hc])
    fun α ι F F' E n hι hF u v hf => ?_
  refine (fitsWord_congr (fun i hi o => ?_) fun _ _ _ => rfl).2 (h α ι F E n hι u v hf)
  exact hF i (hl ▸ hi) o

/-- **Two elementary tangles side by side** may be met in either order. -/
theorem isRewritten_interchange (hw : IsNumbered w) (hw' : IsNumbered w')
    (hlen : (gauss w').loops.length = (gauss w).loops.length) {g h : ElementaryTangle Label Vertex}
    {m : List (TangleEnd Label)}
    (e : w.1 = B ++ [([], g, m ++ Piece.dom TangleEnd.flip Vertex.bot h),
      (Piece.cod TangleEnd.flip Vertex.top g ++ m, h, [])].map (Layer.whisker p q) ++ C)
    (e' : w'.1 = B ++ [(Piece.dom TangleEnd.flip Vertex.bot g ++ m, h, []),
      ([], g, m ++ Piece.cod TangleEnd.flip Vertex.top h)].map (Layer.whisker p q) ++ C) :
    IsRewritten (gauss w) (gauss w') := by
  obtain ⟨G, hG⟩ : ∃ G, G = crossed [([], g, [])] := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = crossed [([], h, [])] := ⟨_, rfl⟩
  have h₀ : crossed [([], g, m ++ Piece.dom TangleEnd.flip Vertex.bot h),
      (Piece.cod TangleEnd.flip Vertex.top g ++ m, h, [])] = G ++ H := by
    rw [hG, hH, ← List.singleton_append, crossed_append]
    rfl
  have h₁ : crossed [(Piece.dom TangleEnd.flip Vertex.bot g ++ m, h, []),
      ([], g, m ++ Piece.cod TangleEnd.flip Vertex.top h)] = H ++ G := by
    rw [hG, hH, ← List.singleton_append, crossed_append]
    rfl
  refine isRewritten_of_change hw hw' hlen e e' (List.cons_ne_nil _ _) ?_
    (g := fun c => if c < G.length then H.length + c else c - G.length) ?_ (fun c hc => ?_)
    fun α ι F F' E n hι hF u v hf => ?_
  · rw [couponsOf_cons, couponsOf_cons ([], g, m ++ Piece.dom TangleEnd.flip Vertex.bot h)]
    exact List.perm_append_comm
  · rw [h₀, h₁, List.length_append, List.length_append, List.range_add, List.range_add,
      List.map_append, List.map_map]
    refine List.perm_append_comm.trans (List.Perm.of_eq (congrArg₂ _ ?_ ?_))
    · refine (List.map_congr_left fun c _ => ?_).trans (List.map_id _)
      simp
    · exact List.map_congr_left fun c hc => if_pos (List.mem_range.1 hc)
  · rw [h₀, List.length_append] at hc
    rw [h₀, h₁]
    split_ifs with h
    · rw [List.getElem?_append_left h, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left]
    · rw [List.getElem?_append_right (not_lt.1 h), List.getElem?_append_left (by omega)]
  · rw [h₀, List.length_append] at hF
    subst hG hH
    refine (fitsWord_interchange (fun h o => ?_) fun h o => ?_).1 hf
    · have := hF 0 (by omega) o
      rwa [if_pos (by omega), Nat.add_zero, Nat.add_zero] at this
    · have := hF (crossed [([], g, [])]).length (by omega) o
      rwa [if_neg (lt_irrefl _), Nat.sub_self, Nat.add_zero] at this

/-- **A strand that turns up and down again** may be straightened. -/
theorem isRewritten_zigzag (hw : IsNumbered w) (hw' : IsNumbered w')
    (hlen : (gauss w').loops.length = (gauss w).loops.length) {x : TangleEnd Label}
    (e : w.1 = B ++ [([], .cup x, [x]), ([x], .cap x, [])].map (Layer.whisker p q) ++ C ∨
      w.1 = B ++ [([x.flip], .cup x, []), ([], .cap x, [x.flip])].map (Layer.whisker p q) ++ C)
    (e' : w'.1 = B ++ [].map (Layer.whisker p q) ++ C) : IsRewritten (gauss w) (gauss w') := by
  rcases e with e | e
  · refine isRewritten_of_fits hw hw' hlen e e' (List.cons_ne_nil _ _) rfl rfl
      fun α ι F E n hι u v h => ?_
    obtain ⟨a, rfl, rfl⟩ := (fitsWord_zigzag hι).1 h
    exact fitsWord_nil.2 rfl
  · refine isRewritten_of_fits hw hw' hlen e e' (List.cons_ne_nil _ _) rfl rfl
      fun α ι F E n hι u v h => ?_
    obtain ⟨a, rfl, rfl⟩ := (fitsWord_zigzag' hι).1 h
    exact fitsWord_nil.2 rfl

theorem crossingData_flip (z x : TangleEnd Label) (o : Bool) :
    crossingData (x.flip, z, !o) = crossingData (z, x, o) := by
  obtain ⟨i, _ | _⟩ := z <;> obtain ⟨j, _ | _⟩ := x <;> cases o <;> rfl

/-- **A crossing may be pushed through a maximum.** -/
theorem isRewritten_slide_cap (hw : IsNumbered w) (hw' : IsNumbered w')
    (hlen : (gauss w').loops.length = (gauss w).loops.length) {z x : TangleEnd Label} {o : Bool}
    (e : w.1 = B ++ [([x.flip], .cross z x o, []), ([], .cap x, [z])].map (Layer.whisker p q) ++ C)
    (e' : w'.1 = B ++ [([], .cross x.flip z (!o), [x]), ([z], .cap x, [])].map
      (Layer.whisker p q) ++ C) : IsRewritten (gauss w) (gauss w') :=
  isRewritten_of_fits hw hw' hlen e e' (List.cons_ne_nil _ _) rfl
    (congrArg (fun a => [a]) (crossingData_flip z x o))
    fun _ _ _ _ _ hι _ _ => (fitsWord_slide_cap hι).1

/-- **A crossing may be pushed through a minimum.** -/
theorem isRewritten_slide_cup (hw : IsNumbered w) (hw' : IsNumbered w')
    (hlen : (gauss w').loops.length = (gauss w).loops.length) {z x : TangleEnd Label} {o : Bool}
    (e : w.1 = B ++ [([z], .cup x, []), ([], .cross z x o, [x.flip])].map (Layer.whisker p q) ++ C)
    (e' : w'.1 = B ++ [([], .cup x, [z]), ([x], .cross x.flip z (!o), [])].map
      (Layer.whisker p q) ++ C) : IsRewritten (gauss w) (gauss w') :=
  isRewritten_of_fits hw hw' hlen e e' (List.cons_ne_nil _ _) rfl
    (congrArg (fun a => [a]) (crossingData_flip z x o))
    fun _ _ _ _ _ hι _ _ => (fitsWord_slide_cup hι).1

/-- **A vertex may be turned by half a turn in either direction.** -/
theorem isRewritten_turned (hw : IsNumbered w) (hw' : IsNumbered w')
    (hlen : (gauss w').loops.length = (gauss w).loops.length) {k : Vertex}
    (e : w.1 = B ++ (couponTurnedLeft Vertex.bot Vertex.top k).map (Layer.whisker p q) ++ C)
    (e' : w'.1 = B ++ (couponTurnedRight Vertex.bot Vertex.top k).map (Layer.whisker p q) ++ C) :
    IsRewritten (gauss w) (gauss w') :=
  isRewritten_of_fits hw hw' hlen e e' (List.cons_ne_nil _ _) rfl rfl
    fun _ _ _ _ _ hι _ _ => (fitsWord_turned hι).1

end RefinedNotions.TrivalentIsotopy
