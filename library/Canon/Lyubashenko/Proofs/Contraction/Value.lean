import Canon.Lyubashenko.Proofs.Contraction.Legs
import Canon.Lyubashenko.Proofs.Contraction.Mate

/-!
# The contraction of a word of events with an element of the coend

The value of a word of events on a coloured bottom line is found by reading the word from the
bottom.  Crossings and maxima are slices of the ribbon category.  At a minimum whose ends lie on
one arc that closes on itself in the word above, the family in the colour of that arc is factored
through the legs of the coend and the given element is put in; any other minimum takes the colour
of the arc that it continues.

## Main definitions

* `Lyubashenko.Contraction.IsLift`: a family factors through the legs at a place.
* `Lyubashenko.Contraction.closeV`: closing an arc by an element of the coend.
* `Lyubashenko.Contraction.zv`: the value of a word of events on a line.

## Main results

* `Lyubashenko.Contraction.closeV_eq`: closing is computed by any factorisation.
* `Lyubashenko.Contraction.exists_isLift`: dinatural families factor.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]

/-- The pullback along one slice on the line where it starts. -/
theorem pullW_singleton_src (x : Sl C) (K : Val C) :
    pullW [x] K x.src = x.eval id boxMap ≫ K x.tgt := by
  simp [pre]

open Classical in
/-- A family that is the given morphism on one line and zero on the others. -/
def single (L : List (TangleEnd C)) (h : lineObj L ⟶ 𝟙_ C) : Val C := fun L' =>
  if e : L' = L then eqToHom (congrArg lineObj e) ≫ h else 0

omit [BraidedCategory C] [Canon.RibbonCategory C] in
@[simp]
theorem single_self (L : List (TangleEnd C)) (h : lineObj L ⟶ 𝟙_ C) : single L h L = h := by
  simp [single]

variable {F : C} (j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) (α : 𝟙_ C ⟶ F)

/-- The family `K` on the lines with a pair of one colour between `l` and `r` is `H` behind the
legs of the coend. -/
def IsLift (l r : List (TangleEnd C)) (d : Bool) (K H : Val C) : Prop :=
  ∀ X : C, pullW [legS j l r d X] H (l ++ (pairLine d X X ++ r)) =
    K (l ++ (pairLine d X X ++ r))

open Classical in
/-- The element put in for an arc between `i` and `i + 1` that closes on itself. -/
def closeV (i : ℕ) (d : Bool) (K : Val C) : Val C := fun L =>
  if h : ∃ H, IsLift j (L.take i) (L.drop i) d K H then
    pullW [pointS (L.take i) (L.drop i) α] h.choose L
  else 0

variable {j α}

theorem IsLift.ext (hj : IsRightDualCoend F j) {l r : List (TangleEnd C)} {d : Bool}
    {K H H' : Val C} (h : IsLift j l r d K H) (h' : IsLift j l r d K H') :
    H (l ++ (F, true) :: r) = H' (l ++ (F, true) :: r) :=
  legS_hom_ext hj l r d fun X =>
    (pullW_singleton_src (legS j l r d X) H).symm.trans
      ((h X).trans ((h' X).symm.trans (pullW_singleton_src (legS j l r d X) H')))

omit [HasZeroMorphisms C] in
/-- The list before a place and the list after it. -/
theorem take_drop_length {β : Type*} (l r : List β) :
    (l ++ r).take l.length = l ∧ (l ++ r).drop l.length = r := by
  simp

/-- Any factorisation computes the closing. -/
theorem closeV_eq (hj : IsRightDualCoend F j) {l r : List (TangleEnd C)} {d : Bool}
    {K H : Val C} (h : IsLift j l r d K H) :
    closeV j α l.length d K (l ++ r) = pullW [pointS l r α] H (l ++ r) := by
  obtain ⟨e1, e2⟩ := take_drop_length l r
  have hex : ∃ H, IsLift j ((l ++ r).take l.length) ((l ++ r).drop l.length) d K H :=
    ⟨H, by rw [e1, e2]; exact h⟩
  rw [closeV, dif_pos hex]
  have h' := hex.choose_spec
  generalize hex.choose = H' at h'
  rw [e1, e2] at h' ⊢
  exact pullW_congr (show IsPath (l ++ r) [pointS l r α] (l ++ (F, true) :: r) from ⟨rfl, rfl⟩)
    (h'.ext hj h)

/-- A family that is dinatural in the colour of the pair factors through the legs. -/
theorem exists_isLift (hj : IsRightDualCoend F j) (l r : List (TangleEnd C)) (d : Bool)
    (K : Val C)
    (hK : ∀ ⦃A B : C⦄ (g : A ⟶ B),
      pullW ((upW d g).map (Slice.whisker · l r)) K (l ++ (pairLine d A B ++ r)) =
        pullW ((downW d g).map (Slice.whisker · l r)) K (l ++ (pairLine d A B ++ r))) :
    ∃ H, IsLift j l r d K H := by
  obtain ⟨h, hh, -⟩ := existsUnique_legS_comp hj l r d
    (fun X => K (l ++ (pairLine d X X ++ r))) fun A B g => by
      have hu := (isPath_upW d g).whisker l r
      have hd := (isPath_downW d g).whisker l r
      rw [← evalPath_whisker id boxMap l r (isPath_upW d g) hu,
        ← evalPath_whisker id boxMap l r (isPath_downW d g) hd,
        ← pullW_of_isPath hu, ← pullW_of_isPath hd]
      exact hK g
  refine ⟨single (l ++ (F, true) :: r) h, fun X => ?_⟩
  refine (pullW_singleton_src (legS j l r d X) _).trans (Eq.trans ?_ (hh X))
  exact congrArg (_ ≫ ·) (single_self _ h)

/-- The unit coloured end, for places off a line. -/
abbrev noEnd : TangleEnd C := (𝟙_ C, true)

/-- The end at a place of a line. -/
def endAt (L : List (TangleEnd C)) (i : ℕ) : TangleEnd C := L.getD i noEnd

/-- The slice of a crossing at a place of a line. -/
def crossS (L : List (TangleEnd C)) (i : ℕ) (o : Bool) : Sl C :=
  ⟨L.take i, .crossing (endAt L i) (endAt L (i + 1)) o, L.drop (i + 2)⟩

/-- The slice of a maximum at a place of a line. -/
def capS (L : List (TangleEnd C)) (i : ℕ) : Sl C :=
  ⟨L.take i, .cap (endAt L i), L.drop (i + 2)⟩

/-- The slice of a minimum at a place of a line. -/
def cupS (L : List (TangleEnd C)) (i : ℕ) (a : TangleEnd C) : Sl C :=
  ⟨L.take i, .cup a, L.drop i⟩

/-- The colour of the arc that a minimum at `i` continues. -/
def joinColour (w : List Ev) (L : List (TangleEnd C)) (i : ℕ) : C :=
  (endAt L (del2 i (mate w i))).1

variable (j α)

open Classical in
/-- The value of a word of events on a coloured line, its closed arcs contracted with `α`. -/
def zv : List Ev → Val C
  | [] => single [] (𝟙 _)
  | .cross i o :: w => fun L => pre (crossS L i o) (zv w) L
  | .cap i :: w => fun L => pre (capS L i) (zv w) L
  | .cup i d :: w => fun L =>
    if mate w i = i + 1 then closeV j α i d (zv w) L
    else pre (cupS L i (joinColour w L i, d)) (zv w) L

variable {j α}

/-- A crossing at the place after `l`. -/
theorem zv_cross_append (w : List Ev) (o : Bool) (l r : List (TangleEnd C)) (a b : TangleEnd C) :
    zv j α (.cross l.length o :: w) (l ++ a :: b :: r) =
      pullW [⟨l, .crossing a b o, r⟩] (zv j α w) (l ++ a :: b :: r) := by
  show pre (crossS _ _ o) _ _ = pre _ _ _
  simp [crossS, endAt, List.getD_eq_getElem?_getD]

/-- A maximum at the place after `l`. -/
theorem zv_cap_append (w : List Ev) (l r : List (TangleEnd C)) (a b : TangleEnd C) :
    zv j α (.cap l.length :: w) (l ++ a :: b :: r) =
      pullW [⟨l, .cap a, r⟩] (zv j α w) (l ++ a :: b :: r) := by
  show pre (capS _ _) _ _ = pre _ _ _
  simp [capS, endAt, List.getD_eq_getElem?_getD]

/-- A minimum that continues an arc. -/
theorem zv_cup_join (w : List Ev) (d : Bool) (l r : List (TangleEnd C))
    (h : mate w l.length ≠ l.length + 1) :
    zv j α (.cup l.length d :: w) (l ++ r) =
      pullW [⟨l, .cup (joinColour w (l ++ r) l.length, d), r⟩] (zv j α w) (l ++ r) := by
  simp [zv, h, cupS]

/-- A minimum that closes an arc on itself. -/
theorem zv_cup_close (hj : IsRightDualCoend F j) (w : List Ev) (d : Bool)
    (l r : List (TangleEnd C)) (h : mate w l.length = l.length + 1) {H : Val C}
    (hH : IsLift j l r d (zv j α w) H) :
    zv j α (.cup l.length d :: w) (l ++ r) = pullW [pointS l r α] H (l ++ r) := by
  simp only [zv, h, if_pos]
  exact closeV_eq hj hH

end Lyubashenko.Contraction
