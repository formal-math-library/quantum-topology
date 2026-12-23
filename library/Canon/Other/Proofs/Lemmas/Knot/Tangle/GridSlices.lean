import Canon.Other.Proofs.Lemmas.Braid.BlockCable
import Canon.Other.Proofs.Lemmas.Knot.Tangle.Braiding
import Canon.Other.Proofs.Knot.Tangle.BraidTangle

/-!
# The slices of words given by natural numbers

A list of natural numbers with senses gives slices of crossings on a line of ends. The grid of the
crossings of two blocks, read from the other side, gives the crossing of the two bundles up to
isotopy of sliced diagrams.

## Main definitions

* `Canon.SlicedTangle.natSlices`, `Canon.SlicedTangle.natEnds`
* `Canon.SlicedTangle.revGrid`

## Main results

* `Canon.SlicedTangle.wordIsotopic_revGrid`
-/

namespace Canon.SlicedTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The slices of crossings at the positions of a list, on a line of ends. -/
def natSlices : List (TangleEnd κ) → List (ℕ × Bool) → List (Slice κ Coupon)
  | _, [] => []
  | L, (j, o) :: v =>
    match L.drop j with
    | a :: b :: r => ⟨L.take j, .crossing a b o, r⟩ :: natSlices (L.take j ++ b :: a :: r) v
    | _ => natSlices L v

/-- The line of ends above the slices of a list. -/
def natEnds : List (TangleEnd κ) → List (ℕ × Bool) → List (TangleEnd κ)
  | L, [] => L
  | L, (j, _) :: v =>
    match L.drop j with
    | a :: b :: r => natEnds (L.take j ++ b :: a :: r) v
    | _ => natEnds L v

theorem natEnds_append : ∀ (L : List (TangleEnd κ)) (u v : List (ℕ × Bool)),
    natEnds L (u ++ v) = natEnds (natEnds L u) v
  | _, [], _ => rfl
  | L, (j, o) :: u, v => by
    simp only [List.cons_append, natEnds]
    split <;> exact natEnds_append _ u v

theorem natSlices_append : ∀ (L : List (TangleEnd κ)) (u v : List (ℕ × Bool)),
    natSlices (Coupon := Coupon) L (u ++ v) = natSlices L u ++ natSlices (natEnds L u) v
  | _, [], _ => rfl
  | L, (j, o) :: u, v => by
    simp only [List.cons_append, natEnds, natSlices]
    split
    · exact congrArg (_ :: ·) (natSlices_append _ u v)
    · exact natSlices_append _ u v

theorem length_natEnds : ∀ (L : List (TangleEnd κ)) (u : List (ℕ × Bool)),
    (natEnds L u).length = L.length
  | _, [] => rfl
  | L, (j, _) :: u => by
    simp only [natEnds]
    split
    · next a b r h =>
      rw [length_natEnds, List.length_append, List.length_cons, List.length_cons]
      have := congrArg List.length h
      simp only [List.length_drop, List.length_cons] at this
      simp only [List.length_take]
      omega
    · exact length_natEnds L u

/-- The slices of a word in a window are those of the word there, beside the outside strands. -/
theorem natSlices_window : ∀ (l m r : List (TangleEnd κ)) (u : List (ℕ × Bool)),
    (∀ x ∈ u, x.1 + 2 ≤ m.length) →
      natSlices (Coupon := Coupon) (l ++ (m ++ r)) (u.map (Prod.map (l.length + ·) _root_.id)) =
          (natSlices m u).map (Slice.whisker · l r) ∧
        natEnds (l ++ (m ++ r)) (u.map (Prod.map (l.length + ·) _root_.id)) = l ++ (natEnds m u ++ r)
  | _, _, _, [], _ => ⟨rfl, rfl⟩
  | l, m, r, (j, o) :: u, h => by
    have hj : j + 2 ≤ m.length := h (j, o) List.mem_cons_self
    obtain ⟨a, b, r', e⟩ : ∃ a b r', m.drop j = a :: b :: r' := by
      have hlen : 2 ≤ (m.drop j).length := by rw [List.length_drop]; omega
      match m.drop j, hlen with
      | a :: b :: r', _ => exact ⟨a, b, r', rfl⟩
    have e₁ : (l ++ (m ++ r)).drop (l.length + j) = a :: b :: (r' ++ r) := by
      rw [List.drop_length_add_append, List.drop_append_of_le_length (by omega), e]
      rfl
    have e₂ : (l ++ (m ++ r)).take (l.length + j) = l ++ m.take j := by
      rw [List.take_length_add_append, List.take_append_of_le_length (by omega)]
    have hm : (m.take j ++ b :: a :: r').length = m.length := by
      have := congrArg List.length e
      simp only [List.length_drop, List.length_cons] at this
      simp only [List.length_append, List.length_take, List.length_cons]
      omega
    have key := natSlices_window l (m.take j ++ b :: a :: r') r u fun x hx => by
      rw [hm]; exact h x (List.mem_cons_of_mem _ hx)
    simp only [List.map_cons, Prod.map_apply, _root_.id, natSlices, natEnds, e, e₁, e₂]
    have e₃ : (l ++ m.take j) ++ b :: a :: (r' ++ r) =
        l ++ ((m.take j ++ b :: a :: r') ++ r) := by simp
    rw [e₃, key.1, key.2]
    exact ⟨by simp [Slice.whisker], rfl⟩

/-- The grid of two blocks read from the other side: `a` parallels on the right cross `b` on the
left. -/
def revGrid (a b : ℕ) : List ℕ := (CableFormula.gridLetters a b).map fun i => a + b - 2 - i

theorem revGrid_succ (a b : ℕ) :
    revGrid (a + 1) b = revGrid a b ++ (List.range b).map fun i => a + b - 1 - i := by
  rw [revGrid, revGrid, CableFormula.gridLetters, List.map_append, List.map_map]
  refine congrArg₂ (· ++ ·) (List.map_congr_left fun i _ => ?_)
    (List.map_congr_left fun i _ => ?_)
  · simp only [Function.comp_apply]; omega
  · omega

theorem add_two_le_of_mem_revGrid {a b i : ℕ} (h : i ∈ revGrid a b) : i + 2 ≤ a + b := by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
  have := CableFormula.add_two_le_of_mem_gridLetters hj
  omega

/-- One strand on the right passes the bundle on its left. -/
theorem natSlices_descending (x : TangleEnd κ) (o : Bool) : ∀ s : List (TangleEnd κ),
    natSlices (Coupon := Coupon) (s ++ [x])
        (((List.range s.length).map fun i => s.length - 1 - i).map (·, o)) =
      braidWord o s [x] ∧
    natEnds (s ++ [x]) (((List.range s.length).map fun i => s.length - 1 - i).map (·, o)) = x :: s
  | [] => ⟨rfl, rfl⟩
  | a :: s => by
    have e : ((List.range (a :: s).length).map fun i => (a :: s).length - 1 - i).map (·, o) =
        (((List.range s.length).map fun i => s.length - 1 - i).map (·, o)).map
          (Prod.map ([a].length + ·) _root_.id) ++ [(0, o)] := by
      rw [List.length_cons, List.range_succ, List.map_append, List.map_append]
      simp only [List.map_map, List.map_cons, List.map_nil]
      refine congrArg₂ (· ++ ·) (List.map_congr_left fun i hi => ?_) (by simp)
      simp only [List.mem_range] at hi
      simp only [Function.comp_apply, Prod.map_apply, _root_.id, List.length_cons, List.length_nil]
      refine Prod.ext ?_ rfl
      show s.length + 1 - 1 - i = 0 + 1 + (s.length - 1 - i)
      omega
    obtain ⟨ih₁, ih₂⟩ := natSlices_descending x o s
    obtain ⟨h₁, h₂⟩ := natSlices_window (Coupon := Coupon) [a] (s ++ [x]) []
      (((List.range s.length).map fun i => s.length - 1 - i).map (·, o)) (by
        intro y hy
        simp only [List.mem_map, List.mem_range] at hy
        obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := hy
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega)
    simp only [List.append_nil, List.singleton_append] at h₁ h₂
    rw [e, natSlices_append, natEnds_append, List.cons_append, h₁, h₂, ih₁, ih₂]
    exact ⟨by simp [braidWord, passRight, natSlices, Slice.whisker], by simp [natEnds]⟩

/-- **The grid read from the other side is the crossing of the bundles.** -/
theorem wordIsotopic_revGrid (o : Bool) (s t : List (TangleEnd κ)) :
    WordIsotopic (s ++ t) (t ++ s)
        (natSlices (Coupon := Coupon) (s ++ t) ((revGrid t.length s.length).map (·, o)))
        (braidWord o s t) ∧
      natEnds (s ++ t) ((revGrid t.length s.length).map (·, o)) = t ++ s := by
  induction t using List.reverseRecOn with
  | nil =>
    simp only [List.append_nil, List.nil_append, List.length_nil, revGrid,
      CableFormula.gridLetters, List.map_nil, natSlices, natEnds, braidWord_nil_right, and_true]
    exact .refl rfl
  | append_singleton t x ih =>
    obtain ⟨ih, ihe⟩ := ih
    have e : (revGrid (t ++ [x]).length s.length).map (·, o) =
        ((revGrid t.length s.length).map (·, o)).map (Prod.map (([] : List (TangleEnd κ)).length + ·) _root_.id) ++
          (((List.range s.length).map fun i => s.length - 1 - i).map (·, o)).map
            (Prod.map (t.length + ·) _root_.id) := by
      rw [List.length_append, List.length_singleton, revGrid_succ, List.map_append]
      simp only [List.map_map, List.length_nil]
      refine congrArg₂ (· ++ ·) (List.map_congr_left fun i _ => by simp)
        (List.map_congr_left fun i hi => ?_)
      simp only [List.mem_range] at hi
      simp only [Function.comp_apply, Prod.map_apply, _root_.id]
      refine Prod.ext ?_ rfl
      show t.length + s.length - 1 - i = t.length + (s.length - 1 - i)
      omega
    obtain ⟨h₁, h₂⟩ := natSlices_window (Coupon := Coupon) [] (s ++ t) [x]
      ((revGrid t.length s.length).map (·, o)) (by
        intro y hy
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
        have := add_two_le_of_mem_revGrid hi
        rw [List.length_append]
        simp only
        omega)
    obtain ⟨d₁, d₂⟩ := natSlices_descending (Coupon := Coupon) x o s
    obtain ⟨k₁, k₂⟩ := natSlices_window (Coupon := Coupon) t (s ++ [x]) []
      (((List.range s.length).map fun i => s.length - 1 - i).map (·, o)) (by
        intro y hy
        simp only [List.mem_map, List.mem_range] at hy
        obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := hy
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega)
    simp only [List.nil_append, List.append_assoc] at h₁ h₂
    simp only [List.append_nil, d₁, d₂] at k₁ k₂
    have hpass : IsPath (Coupon := Coupon) (t ++ (s ++ [x]))
        ((braidWord o s [x]).map (Slice.whisker · t [])) (t ++ ([x] ++ s)) := by
      simpa using (isPath_braidWord o s [x]).whisker t []
    refine ⟨?_, ?_⟩
    · rw [e, natSlices_append, h₁, h₂, ihe, List.append_assoc t s [x], k₁]
      refine WordIsotopic.trans (WordIsotopic.cast ?_ rfl rfl)
        (WordIsotopic.cast (wordIsotopic_braidWord_append_right o s t [x]).symm rfl
          (by simp))
      have hw := ih.whisker [] [x]
      simp only [List.nil_append, List.append_assoc] at hw
      simpa using hw.appendRight hpass
    · rw [e, natEnds_append, h₂, ihe, List.append_assoc t s [x], k₂]
      simp

end Canon.SlicedTangle
