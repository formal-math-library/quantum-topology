/-
Isotopies of lists of slices given by lists of moves, and tangles put beside straight strings.
-/
import Canon.Lemmas.PlanarAlgebra.PresentedWords

/-!
# Lists of isotopy moves, and tangles beside straight strings

An isotopy between two lists of slices can be given by a list of moves; whether the moves apply
and lead from the one list to the other is decided by evaluation
(`PlanarAlgebraB.isotopic_of_runMoves`).  Two blocks of slices on disjoint sets of strings may
exchange heights (`PlanarAlgebraB.IsotopicB.block_comm`).

In a planar algebra given by generators and relations, a list of slices above a place for a
tangle and a list of slices below it, with straight strings beside the place, act linearly
(`PlanarAlgebraB.Presented.exists_context_shift`), and putting a tangle beside straight strings
is a homomorphism of algebras (`PlanarAlgebraB.Presented.exists_algHom_shift`).
-/

universe u w

namespace PlanarAlgebraB

variable {L : ℕ → Type u}

/-! ### Isotopies -/

/-- One isotopy move between valid lists of slices is an isotopy. -/
theorem IsotopicB.of_step {s : Bool} {a b : ℕ} {w w' : List (Slice L)} (hw : Valid s a w b)
    (hw' : Valid s a w' b) (h : Step (fun _ => True) w w') : IsotopicB s a b w w' :=
  Relation.EqvGen.rel _ _ ⟨hw, hw', h⟩

/-- Isotopies of lists of slices can be composed. -/
theorem IsotopicB.trans {s : Bool} {a b : ℕ} {w w' w'' : List (Slice L)}
    (h : IsotopicB s a b w w') (h' : IsotopicB s a b w' w'') : IsotopicB s a b w w'' :=
  Relation.EqvGen.trans _ _ _ h h'

/-- An isotopy of lists of slices can be read backwards. -/
theorem IsotopicB.symm {s : Bool} {a b : ℕ} {w w' : List (Slice L)}
    (h : IsotopicB s a b w w') : IsotopicB s a b w' w :=
  Relation.EqvGen.symm _ _ h

/-- Every list of slices is isotopic to itself. -/
theorem IsotopicB.refl (s : Bool) (a b : ℕ) (w : List (Slice L)) : IsotopicB s a b w w :=
  Relation.EqvGen.refl _

/-- A block of slices and a list of slices on its right may exchange heights. -/
theorem IsotopicB.block_comm {s s' : Bool} {a b c : ℕ} {t : List (Slice L)}
    (ht : Valid s' c t c) (i : ℕ) (t' : List (Slice L)) (ht' : ∀ g ∈ t', i + c ≤ g.pos)
    (u v : List (Slice L)) (hw : Valid s a (u ++ (t.map (Slice.shift i) ++ t') ++ v) b) :
    IsotopicB s a b (u ++ (t.map (Slice.shift i) ++ t') ++ v)
      (u ++ (t' ++ t.map (Slice.shift i)) ++ v) := by
  induction t' generalizing u with
  | nil =>
    rw [List.append_nil, List.nil_append]
    exact IsotopicB.refl _ _ _ _
  | cons τ t' ih =>
    obtain ⟨q, κ⟩ := τ
    have hq : i + c ≤ q := ht' (q, κ) List.mem_cons_self
    obtain ⟨d, rfl⟩ : ∃ d, q = i + c + d := ⟨q - (i + c), by omega⟩
    have e₁ : u ++ (t.map (Slice.shift i) ++ (i + c + d, κ) :: t') ++ v =
        u ++ (t.map (Slice.shift i) ++ [(i + c + d, κ)]) ++ (t' ++ v) := by
      simp
    rw [e₁] at hw ⊢
    have h₁ := IsotopicB.block_up t i d κ ht u (t' ++ v) hw
    have hw₁ := (IsotopicB.valid_iff h₁).1 hw
    have e₂ : u ++ ((i + c + d, κ) :: t.map (Slice.shift i)) ++ (t' ++ v) =
        (u ++ [(i + c + d, κ)]) ++ (t.map (Slice.shift i) ++ t') ++ v := by
      simp
    rw [e₂] at h₁ hw₁
    have h₂ := ih (fun g hg => ht' g (List.mem_cons_of_mem _ hg)) (u ++ [(i + c + d, κ)]) hw₁
    have e₃ : (u ++ [(i + c + d, κ)]) ++ (t' ++ t.map (Slice.shift i)) ++ v =
        u ++ ((i + c + d, κ) :: t' ++ t.map (Slice.shift i)) ++ v := by
      simp
    rw [e₃] at h₂
    exact h₁.trans h₂

/-! ### Lists of moves -/

/-- An isotopy move on a list of slices, at the place `p` of the list: a slice moves below
the next slice, which lies on its right (`down`); a slice moves above the slice before it,
which lies on its right (`up`); a zigzag is removed (`del`); a zigzag, with its cap on the
left (`insL`) or on the right (`insR`), is put in with `i` strings on its left. -/
inductive Move : Type
  | down (p : ℕ)
  | up (p : ℕ)
  | del (p : ℕ)
  | insL (p i : ℕ)
  | insR (p i : ℕ)

/-- The list of slices after a move, if the move applies. -/
def Move.apply : Move → List (Slice L) → Option (List (Slice L))
  | .down p, w =>
    match w.drop p with
    | g :: (q, t) :: rest =>
      if g.pos + g.bot ≤ q then some (w.take p ++ (q - g.bot + g.top, t) :: g :: rest) else none
    | _ => none
  | .up p, w =>
    match w.drop p with
    | (q, t) :: g :: rest =>
      if g.pos + g.top ≤ q then some (w.take p ++ g :: (q - g.top + g.bot, t) :: rest) else none
    | _ => none
  | .del p, w =>
    match w.drop p with
    | (i, Sum.inl true) :: (i', Sum.inl false) :: rest =>
      if i' = i + 1 ∨ i = i' + 1 then some (w.take p ++ rest) else none
    | _ => none
  | .insL p i, w => some (w.take p ++ Slice.cap i :: Slice.cup (i + 1) :: w.drop p)
  | .insR p i, w => some (w.take p ++ Slice.cap (i + 1) :: Slice.cup i :: w.drop p)

/-- A move that applies is an isotopy move, in one of the two directions. -/
theorem Move.apply_step {m : Move} {w w' : List (Slice L)} (h : m.apply w = some w') :
    Step (fun _ => True) w w' ∨ Step (fun _ => True) w' w := by
  have hw : ∀ p, w = w.take p ++ w.drop p := fun p => (List.take_append_drop p w).symm
  cases m with
  | down p =>
    simp only [Move.apply] at h
    split at h
    · rename_i g q t rest hd
      split at h
      · rename_i hq
        cases h
        refine Or.inl ⟨w.take p, rest, [g, (q, t)], [(q - g.bot + g.top, t), g], ?_, by simp,
          Or.inr (Or.inl ⟨g, t, q - g.pos - g.bot, ?_, ?_⟩)⟩
        · conv_lhs => rw [hw p, hd]
          simp
        · have e : g.pos + g.bot + (q - g.pos - g.bot) = q := by omega
          rw [e]
        · have e : g.pos + g.top + (q - g.pos - g.bot) = q - g.bot + g.top := by omega
          rw [e]
      · cases h
    · cases h
  | up p =>
    simp only [Move.apply] at h
    split at h
    · rename_i q t g rest hd
      split at h
      · rename_i hq
        cases h
        refine Or.inr ⟨w.take p, rest, [g, (q - g.top + g.bot, t)], [(q, t), g], by simp, ?_,
          Or.inr (Or.inl ⟨g, t, q - g.pos - g.top, ?_, ?_⟩)⟩
        · conv_lhs => rw [hw p, hd]
          simp
        · have e : g.pos + g.bot + (q - g.pos - g.top) = q - g.top + g.bot := by omega
          rw [e]
        · have e : g.pos + g.top + (q - g.pos - g.top) = q := by omega
          rw [e]
      · cases h
    · cases h
  | del p =>
    simp only [Move.apply] at h
    split at h
    · rename_i i i' rest hd
      split at h
      · rename_i hi
        cases h
        refine Or.inl ⟨w.take p, rest, [(i, Sum.inl true), (i', Sum.inl false)], [], ?_, by simp,
          Or.inl ⟨?_, rfl⟩⟩
        · conv_lhs => rw [hw p, hd]
          simp
        · rcases hi with rfl | rfl
          · exact ⟨i, Or.inl rfl⟩
          · exact ⟨i', Or.inr rfl⟩
      · cases h
    · cases h
  | insL p i =>
    simp only [Move.apply] at h
    cases h
    refine Or.inr ⟨w.take p, w.drop p, [Slice.cap i, Slice.cup (i + 1)], [], by simp, ?_,
      Or.inl ⟨⟨i, Or.inl rfl⟩, rfl⟩⟩
    simp
  | insR p i =>
    simp only [Move.apply] at h
    cases h
    refine Or.inr ⟨w.take p, w.drop p, [Slice.cap (i + 1), Slice.cup i], [], by simp, ?_,
      Or.inl ⟨⟨i, Or.inr rfl⟩, rfl⟩⟩
    simp

/-- The list of slices after a list of moves, if every move applies and gives a list that is
valid between `a` and `b` end points. -/
def runMoves (s : Bool) (a b : ℕ) : List Move → List (Slice L) → Option (List (Slice L))
  | [], w => some w
  | m :: ms, w =>
    match m.apply w with
    | some w' => if Valid s a w' b then runMoves s a b ms w' else none
    | none => none

/-- A list of moves that leads from one valid list of slices to another, through valid lists,
is an isotopy. -/
theorem isotopic_of_runMoves {s : Bool} {a b : ℕ} (ms : List Move) {w w' : List (Slice L)}
    (hw : Valid s a w b) (h : runMoves s a b ms w = some w') : IsotopicB s a b w w' := by
  induction ms generalizing w with
  | nil =>
    cases h
    exact IsotopicB.refl _ _ _ _
  | cons m ms ih =>
    simp only [runMoves] at h
    split at h
    · rename_i w₁ hm
      split at h
      · rename_i hw₁
        refine IsotopicB.trans ?_ (ih hw₁ h)
        rcases m.apply_step hm with hs | hs
        · exact IsotopicB.of_step hw hw₁ hs
        · exact (IsotopicB.of_step hw₁ hw hs).symm
      · cases h
    · cases h

/-- Isotopic lists of slices stay isotopic between two lists of slices, at a place with an
unshaded region on its left. -/
theorem IsotopicB.context {i j k c : ℕ} {u v t t' : List (Slice L)} (hu : Valid false k u c)
    (hi : i + j ≤ c) (hs : shade false i = false) (hv : Valid false c v k)
    (h : IsotopicB false j j t t') :
    IsotopicB false k k (u ++ t.map (Slice.shift i) ++ v) (u ++ t'.map (Slice.shift i) ++ v) := by
  have hm : IsotopicB false c c (t.map (Slice.shift i)) (t'.map (Slice.shift i)) := by
    induction h with
    | rel x y h =>
      exact Relation.EqvGen.rel _ _
        ⟨valid_map_shift hs hi h.1, valid_map_shift hs hi h.2.1, h.2.2.map_shift i⟩
    | refl x => exact Relation.EqvGen.refl _
    | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  exact (hm.append_left hu).append_right hv

/-- A function on lists of slices that is unchanged by the isotopy moves between valid lists
takes the same value on isotopic lists. -/
theorem IsotopicB.eq_of_step {α : Type*} {s : Bool} {a b : ℕ} {F : List (Slice L) → α}
    (hF : ∀ w w', Valid s a w b → Valid s a w' b → Step (fun _ => True) w w' → F w = F w')
    {w w' : List (Slice L)} (h : IsotopicB s a b w w') : F w = F w' := by
  induction h with
  | rel x y h => exact hF x y h.1 h.2.1 h.2.2
  | refl x => rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-! ### Tangles beside straight strings -/

variable {K : Type w} [CommRing K]
  {R : Set (Σ j : ℕ, MonoidAlgebra K (TangleB L false j j))}

namespace Presented

/-- A list of slices above a place for a tangle and a list of slices below it, the place having
`i` strings on its left and an unshaded region there, act on the presented planar algebra: the
classes of lists of slices are moved `i` strings to the right and put between the two. -/
theorem exists_context_shift {i j k c : ℕ} {U V : List (Slice L)} (hU : Valid false k U c)
    (hi : i + j ≤ c) (hs : shade false i = false) (hV : Valid false c V k) :
    ∃ F : Presented K R j →ₗ[K] Presented K R k, ∀ t : List (Slice L), Valid false j t j →
      F (ofWord K R j t) = ofWord K R k (U ++ t.map (Slice.shift i) ++ V) := by
  have hv : Valid (L := Holed L) false k
      (U.map Slice.unholed ++ (i, Sum.inr ⟨j, none⟩) :: V.map Slice.unholed) k ∧
      holes (U.map Slice.unholed ++ (i, Sum.inr ⟨j, none⟩) :: V.map Slice.unholed) = [j] := by
    constructor
    · refine hU.map_unholed.append ⟨⟨hi, hs⟩, ?_⟩
      have e : c - j + j = c := by omega
      show Valid false (c - j + j) (V.map Slice.unholed) k
      rw [e]
      exact hV.map_unholed
    · rw [holes_append, holes_cons, holes_map_unholed, holes_map_unholed]
      rfl
  obtain ⟨F, hF⟩ := exists_act K R (AnnularTangle.ofWord _ hv)
  refine ⟨F, fun t ht => ?_⟩
  have hfill : fill t (U.map Slice.unholed ++ (i, Sum.inr ⟨j, none⟩) :: V.map Slice.unholed) =
      U ++ t.map (Slice.shift i) ++ V := by
    rw [fill_append, fill_cons, fill_map_unholed, fill_map_unholed, List.append_assoc]
    rfl
  have hUV : Valid false k (U ++ t.map (Slice.shift i) ++ V) k := by
    rw [← hfill]
    exact Valid.fill ht hv.1 fun _ hn => List.mem_singleton.1 (hv.2 ▸ hn)
  rw [ofWord_of_valid ht, hF, AnnularTangle.act_ofWord, ofWord_of_valid hUV]
  exact congrArg (fun T => mk K R k (MonoidAlgebra.of K _ T)) (TangleB.ofWord_congr hfill _ _)

/-- Putting `i` straight strings on the left of a tangle, the region on the left of the tangle
being unshaded again, and straight strings on its right is a homomorphism of algebras. -/
theorem exists_algHom_shift {i j k : ℕ} (hs : shade false i = false) (hk : i + j ≤ k) :
    ∃ F : Presented K R j →ₐ[K] Presented K R k, ∀ t : List (Slice L), Valid false j t j →
      F (ofWord K R j t) = ofWord K R k (t.map (Slice.shift i)) := by
  have h0 : Valid false k ([] : List (Slice L)) k := rfl
  obtain ⟨F, hF⟩ := exists_context_shift (K := K) (R := R) h0 hk hs h0
  have hF' : ∀ t : List (Slice L), Valid false j t j →
      F (ofWord K R j t) = ofWord K R k (t.map (Slice.shift i)) := fun t ht => by
    rw [hF t ht, List.nil_append, List.append_nil]
  have hone : F 1 = 1 := by
    have h := hF' [] rfl
    rwa [ofWord_nil, List.map_nil, ofWord_nil] at h
  have hmul : ∀ y z, F (y * z) = F y * F z := by
    intro y z
    refine induction_ofWord (C := fun y => F (y * z) = F y * F z) y ?_ ?_ ?_ ?_
    · rw [zero_mul, map_zero, zero_mul]
    · intro y y' h h'
      rw [add_mul, map_add, map_add, add_mul, h, h']
    · intro r y h
      rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, h]
    · intro t ht
      refine induction_ofWord (C := fun z => F (ofWord K R j t * z) = F (ofWord K R j t) * F z) z
        ?_ ?_ ?_ ?_
      · rw [mul_zero, map_zero, mul_zero]
      · intro z z' h h'
        rw [mul_add, map_add, map_add, mul_add, h, h']
      · intro r z h
        rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, h]
      · intro t' ht'
        rw [← ofWord_append ht ht', hF' _ (ht.append ht'), hF' t ht, hF' t' ht', List.map_append,
          ofWord_append (valid_map_shift hs hk ht) (valid_map_shift hs hk ht')]
  exact ⟨AlgHom.ofLinearMap F hone hmul, hF'⟩

/-- Classes of lists of slices joined by a list of isotopy moves are equal. -/
theorem ofWord_eq_of_runMoves {k : ℕ} (ms : List Move) {w w' : List (Slice L)}
    (hw : Valid false k w k) (h : runMoves false k k ms w = some w') :
    ofWord K R k w = ofWord K R k w' :=
  ofWord_eq_of_isotopic (isotopic_of_runMoves ms hw h)

end Presented

end PlanarAlgebraB
