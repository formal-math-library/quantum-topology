/-
The chains of cells without vertices, by tetrahedra, sides, faces, edges and wedges.
-/
import Canon.Lemmas.SpineCalculus.OneLoop.Spine
import Canon.Lemmas.SpineCalculus.OneLoop.Truncated.Shapes

/-!
# The classes of flags by their cells

The chains of cells in dimensions from `1` to `3` are the tetrahedra, the sides, the faces, the
edges and the wedges.  A wedge and its reverse have their edge in common; one of them starts at
the chosen end of the edge, and these left wedges also list the chains in the dimensions `1, 2`
and `1, 3`.

## Main definitions

* `SpineCalculus.OneLoop.Truncated.wedgeOf`: the wedge of a flag.
* `SpineCalculus.OneLoop.Truncated.stepsToBase`: the place of a left wedge around its edge.

## Main results

* `SpineCalculus.OneLoop.Truncated.cls_one_two_three_eq_iff` and its companions.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus.OneLoop.Truncated

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The flag of a wedge. -/
def flagOf (s : T.Wedge) : Flag T := (s.1, s.2.1)

/-- The even order with the same cells in the dimensions `1, 2, 3`. -/
def evenOrder (π : Perm (Fin 4)) : {π : Perm (Fin 4) // Perm.sign π = 1} :=
  if h : Perm.sign π = 1 then ⟨π, h⟩ else
    ⟨π * swap 0 1, by
      rw [Perm.sign_mul, Perm.sign_swap (by decide), (Int.units_eq_one_or _).resolve_left h]
      rfl⟩

/-- The wedge of a flag. -/
def wedgeOf (x : Flag T) : T.Wedge := (x.1, evenOrder x.2)

/-- The wedge of the flag of a wedge. -/
@[simp]
theorem wedgeOf_flagOf (s : T.Wedge) : wedgeOf (flagOf s) = s := by
  simp [wedgeOf, flagOf, evenOrder, s.2.2]

/-- An order up to the first two. -/
theorem evenOrder_cases (π : Perm (Fin 4)) :
    (evenOrder π).1 = π ∨ (evenOrder π).1 = π * swap 0 1 := by
  rw [evenOrder]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Steps in one tetrahedron multiply the order. -/
theorem step_of_mul {D : Finset (Fin 4)} (t : T.Tet) (π σ : Perm (Fin 4))
    (h : ∀ d ∈ D, ∀ i, σ i ≤ d ↔ i ≤ d) : Step D ((t, π) : Flag T) (t, π * σ) :=
  Or.inl ⟨rfl, fun d hd i => by simpa [Perm.mul_apply] using h d hd i⟩

/-- A flag and its wedge have the same cells in the dimensions `1, 2, 3`. -/
theorem cls_flagOf_wedgeOf {D : Finset (Fin 4)} (h : D ⊆ {1, 2, 3}) (x : Flag T) :
    cls D (flagOf (wedgeOf x)) = cls D x := by
  obtain ⟨t, π⟩ := x
  rcases evenOrder_cases π with e | e
  · simp [flagOf, wedgeOf, e]
  · simp only [flagOf, wedgeOf, e]
    exact (cls_eq_of_step (step_of_mul t π (swap 0 1) fun d hd i => by
      have key : ∀ d ∈ ({1, 2, 3} : Finset (Fin 4)), ∀ i, swap (0 : Fin 4) 1 i ≤ d ↔ i ≤ d := by
        decide
      exact key d (h hd) i)).symm

/-- The permutations that keep the cells in the dimensions `1, 2, 3`. -/
theorem eq_one_or_swap : ∀ σ : Perm (Fin 4),
    (∀ d ∈ ({1, 2, 3} : Finset (Fin 4)), ∀ i, σ i ≤ d ↔ i ≤ d) → σ = 1 ∨ σ = swap 0 1 := by
  decide +kernel

/-- **Chains in the dimensions `1, 2, 3` are wedges.** -/
theorem cls_one_two_three_eq_iff {x y : Flag T} :
    cls {1, 2, 3} x = cls {1, 2, 3} y ↔ wedgeOf x = wedgeOf y := by
  refine ⟨fun h => eq_of_cls_eq wedgeOf ?_ h, fun h => ?_⟩
  · rintro ⟨t, π⟩ ⟨t', π'⟩ (⟨ht, hσ⟩ | ⟨h3, -⟩)
    · obtain rfl : t' = t := ht
      rcases eq_one_or_swap (π.symm * π') (fun d hd i => hσ d hd i) with e | e
      · rw [show π' = π from Equiv.ext fun i => π.symm.injective
          (by simpa [Perm.mul_apply] using congrArg (fun σ => σ i) e)]
      · have e' : π' = π * swap 0 1 := Equiv.ext fun i => π.symm.injective
          (by simpa [Perm.mul_apply] using congrArg (fun σ => σ i) e)
        refine Prod.ext rfl (Subtype.ext ?_)
        rcases Int.units_eq_one_or (Perm.sign π) with hs | hs <;>
          simp [wedgeOf, evenOrder, e', hs, Perm.sign_mul, Perm.sign_swap', mul_assoc,
            show swap (0 : Fin 4) 1 * swap 0 1 = 1 by decide]
    · exact absurd h3 (by decide)
  · rw [← cls_flagOf_wedgeOf (subset_refl _) x, h, cls_flagOf_wedgeOf (subset_refl _) y]

/-- **Chains in the dimension `3` are tetrahedra.** -/
theorem cls_three_eq_iff {x y : Flag T} : cls {3} x = cls {3} y ↔ x.1 = y.1 := by
  refine ⟨fun h => eq_of_cls_eq Prod.fst ?_ h, fun h => cls_eq_of_step (Or.inl ⟨h.symm, ?_⟩)⟩
  · rintro x y (⟨h, -⟩ | ⟨h3, -⟩)
    · exact h.symm
    · exact absurd h3 (by decide)
  · intro d hd i
    rw [Finset.mem_singleton.1 hd]
    exact iff_of_true (Fin.le_last _) (Fin.le_last _)

/-- **Chains in the dimensions `2, 3` are sides.** -/
theorem cls_two_three_eq_iff {x y : Flag T} :
    cls {2, 3} x = cls {2, 3} y ↔ x.1 = y.1 ∧ x.2 3 = y.2 3 := by
  have key : ∀ σ : Perm (Fin 4), (∀ d ∈ ({2, 3} : Finset (Fin 4)), ∀ i, σ i ≤ d ↔ i ≤ d) ↔
      σ 3 = 3 := by decide +kernel
  refine ⟨fun h => ?_, fun ⟨h1, h3⟩ => cls_eq_of_step (Or.inl ⟨h1.symm, ?_⟩)⟩
  · refine Prod.ext_iff.1 (eq_of_cls_eq (fun x : Flag T => (x.1, x.2 3)) ?_ h)
    rintro ⟨t, π⟩ ⟨t', π'⟩ (⟨ht, hσ⟩ | ⟨h3, -⟩)
    · refine Prod.ext ht.symm ?_
      have := (key (π.symm * π')).1 fun d hd i => hσ d hd i
      exact ((Equiv.symm_apply_eq π).1 this).symm
    · exact absurd h3 (by decide)
  · exact fun d hd i => (key (x.2.symm * y.2)).2 (by simp [Perm.mul_apply, ← h3]) d hd i

/-- The face opposite to the last vertex. -/
def faceOf (x : Flag T) : T.Face := (T.side.symm (x.1, x.2 3)).1

/-- **Chains in the dimension `2` are faces.** -/
theorem cls_two_eq_iff {x y : Flag T} : cls {2} x = cls {2} y ↔ faceOf x = faceOf y := by
  have key : ∀ σ : Perm (Fin 4), (∀ d ∈ ({2} : Finset (Fin 4)), ∀ i, σ i ≤ d ↔ i ≤ d) ↔
      σ 3 = 3 := by decide +kernel
  have hside : ∀ a b : Flag T, a.1 = b.1 → a.2 3 = b.2 3 → cls {2} a = cls {2} b := fun a b h1 h3 =>
    cls_eq_of_step (Or.inl ⟨h1.symm, fun d hd i =>
      (key (a.2.symm * b.2)).2 (by simp [Perm.mul_apply, ← h3]) d hd i⟩)
  have hnb : ∀ t b, T.neighbourSide t b =
      T.side ((T.side.symm (t, b)).1, !(T.side.symm (t, b)).2) := fun _ _ => rfl
  refine ⟨fun h => eq_of_cls_eq faceOf ?_ h, fun h => ?_⟩
  · rintro ⟨t, π⟩ ⟨t', π'⟩ (⟨ht, hσ⟩ | ⟨-, hy⟩)
    · obtain rfl : t' = t := ht
      have := (key (π.symm * π')).1 fun d hd i => hσ d hd i
      simp only [faceOf, (Equiv.symm_apply_eq π).1 this]
    · rw [hy, faceOf, faceOf, crossFlag_apply_three]
      show _ = (T.side.symm (T.neighbourSide t (π 3))).1
      rw [hnb, Equiv.symm_apply_apply]
  · by_cases hb : (T.side.symm (x.1, x.2 3)).2 = (T.side.symm (y.1, y.2 3)).2
    · have := T.side.symm.injective (Prod.ext h hb)
      exact hside _ _ (congrArg Prod.fst this :) (congrArg Prod.snd this :)
    · have hy : T.neighbourSide x.1 (x.2 3) = (y.1, y.2 3) := by
        rw [hnb, Bool.not_eq.2 hb, show (T.side.symm (x.1, x.2 3)).1 =
          (T.side.symm (y.1, y.2 3)).1 from h, Equiv.apply_symm_apply]
      rw [← cls_crossFlag (by decide) x]
      exact hside _ _ (congrArg Prod.fst hy :)
        ((crossFlag_apply_three x).trans (congrArg Prod.snd hy :))

/-- The edge of the first two vertices. -/
def edgeOfFlag (x : Flag T) : T.Edge := T.edge x.1 (leadingEdge x.2)

/-- The edge of the flag of a wedge. -/
theorem edgeOfFlag_flagOf (s : T.Wedge) :
    edgeOfFlag (flagOf s) = CuspVertex.edge T (T.vertexAt (Wedge.corner T s)) := rfl

/-- **Chains in the dimension `1` are edges.** -/
theorem cls_one_eq_iff {x y : Flag T} : cls {1} x = cls {1} y ↔ edgeOfFlag x = edgeOfFlag y := by
  have key : ∀ σ : Perm (Fin 4), (∀ d ∈ ({1} : Finset (Fin 4)), ∀ i, σ i ≤ d ↔ i ≤ d) ↔
      ({σ 0, σ 1} : Finset (Fin 4)) = {0, 1} := by decide +kernel
  have hedge : ∀ π π' : Perm (Fin 4), (leadingEdge π = leadingEdge π') ↔
      (∀ d ∈ ({1} : Finset (Fin 4)), ∀ i, π.symm (π' i) ≤ d ↔ i ≤ d) := by
    intro π π'
    refine Iff.trans ?_ (key (π.symm * π')).symm
    simp only [leadingEdge, Subtype.mk.injEq, Perm.mul_apply]
    constructor
    · intro h
      have := congrArg (Finset.image π.symm) h
      simpa [image_insert, image_singleton] using this.symm
    · intro h
      have := congrArg (Finset.image π) h
      simpa [image_insert, image_singleton] using this.symm
  refine ⟨fun h => eq_of_cls_eq edgeOfFlag ?_ h, fun h => ?_⟩
  · rintro ⟨t, π⟩ ⟨t', π'⟩ (⟨ht, hσ⟩ | ⟨-, hy⟩)
    · obtain rfl : t' = t := ht
      simp only [edgeOfFlag, (hedge π π').2 hσ]
    · rw [hy]
      obtain ⟨f, i, hf⟩ := T.exists_side_eq (t, π 3)
      obtain ⟨ht, hb⟩ : (T.side (f, i)).1 = t ∧ (T.side (f, i)).2 = π 3 := by simp [hf]
      have hne : ∀ j : Fin 4, j = 0 ∨ j = 1 → π j ≠ π 3 := fun j hj =>
        π.injective.ne (by rcases hj with rfl | rfl <;> decide)
      have himage : (leadingEdge (T.gluingPerm t (π 3) * π)).1 =
          (leadingEdge π).1.image (T.gluingPerm t (π 3)) := by
        simp [leadingEdge, image_insert, image_singleton, Perm.mul_apply]
      cases i
      · refine Quot.sound ⟨f, ht.symm, ?_, ?_, ?_⟩
        · simp [leadingEdge, hb, (hne 0 (Or.inl rfl)).symm, (hne 1 (Or.inr rfl)).symm]
        · show (T.neighbourSide t (π 3)).1 = _
          rw [← ht, ← hb, T.neighbourSide_side_false]
        · refine himage.trans ?_
          rw [← ht, ← hb, T.gluingPerm_side_false]
      · have hnb : T.neighbourSide t (π 3) = T.side (f, false) := by
          rw [← ht, ← hb, T.neighbourSide_side_true]
        refine (Quot.sound ⟨f, congrArg Prod.fst hnb, ?_, ht.symm, ?_⟩).symm
        · have hap : (T.side (f, false)).2 = (T.gluingPerm t (π 3)) (π 3) := by
            rw [T.gluingPerm_apply_self, hnb]
          show _ ∉ (leadingEdge (T.gluingPerm t (π 3) * π)).1
          simp [leadingEdge, hap, Perm.mul_apply, (hne 0 (Or.inl rfl)).symm,
            (hne 1 (Or.inr rfl)).symm]
        · show (leadingEdge π).1 = (leadingEdge (T.gluingPerm t (π 3) * π)).1.image (T.perm f)
          rw [himage, image_image, ← ht, ← hb, T.gluingPerm_side_true, Equiv.self_comp_symm,
            image_id]
  · -- flags on one edge
    have hsame : ∀ (t : T.Tet) (π π' : Perm (Fin 4)), leadingEdge π = leadingEdge π' →
        cls {1} ((t, π) : Flag T) = cls {1} (t, π') := fun t π π' he =>
      cls_eq_of_step (Or.inl ⟨rfl, (hedge π π').1 he⟩)
    have hex : ∀ p : TetEdge, ∃ π, leadingEdge π = p := by decide +kernel
    have hF : ∀ a b : T.Tet × TetEdge, T.EdgeStep a b →
        cls {1} ((a.1, (hex a.2).choose) : Flag T) = cls {1} (b.1, (hex b.2).choose) := by
      rintro ⟨t, p⟩ ⟨t', p'⟩ ⟨f, ht, hb, ht', hp'⟩
      dsimp only at ht hb ht' hp' ⊢
      subst ht ht'
      set b := (T.side (f, false)).2
      obtain ⟨π, hπ, hπ3⟩ : ∃ π, leadingEdge π = p ∧ π 3 = b := by
        have key : ∀ (p : TetEdge) (b : Fin 4), b ∉ p.1 →
            ∃ π, leadingEdge π = p ∧ π 3 = b := by decide +kernel
        exact key p b hb
      rw [← hsame _ π _ (hπ.trans (hex p).choose_spec.symm), ← cls_crossFlag (by decide)]
      show cls {1} ((T.neighbourSide (T.side (f, false)).1 (π 3)).1,
        T.gluingPerm (T.side (f, false)).1 (π 3) * π) = _
      rw [hπ3, T.neighbourSide_side_false, T.gluingPerm_side_false]
      refine hsame _ _ _ ?_
      rw [(hex p').choose_spec]
      refine Subtype.ext ?_
      rw [hp', ← hπ]
      simp [leadingEdge, image_insert, image_singleton, Perm.mul_apply]
    have := congrArg (Quot.lift _ hF) h
    exact (hsame x.1 _ _ (hex (leadingEdge x.2)).choose_spec.symm).trans
      (this.trans (hsame y.1 _ _ (hex (leadingEdge y.2)).choose_spec))

/-- A wedge that starts at the chosen end of its edge. -/
def IsLeft (s : T.Wedge) : Prop :=
  T.vertexAt (Wedge.corner T s) = edgeVertex (edgeOfFlag (flagOf s))

variable (T) in
/-- The wedges at the chosen ends. -/
abbrev LeftWedge : Type := {s : T.Wedge // IsLeft s}

/-- Base wedges are left. -/
theorem isLeft_baseWedge (e : T.Edge) : IsLeft (baseWedge e) := by
  show _ = edgeVertex _
  rw [edgeOfFlag_flagOf]
  exact congrArg edgeVertex (edge_edgeVertex e).symm

/-- The edge at the base wedge. -/
theorem edgeOfFlag_baseWedge (e : T.Edge) : edgeOfFlag (flagOf (baseWedge e)) = e :=
  edge_edgeVertex e

/-- A left wedge is one at the chosen end of an edge. -/
theorem isLeft_iff_exists {s : T.Wedge} :
    IsLeft s ↔ ∃ e, T.vertexAt (Wedge.corner T s) = edgeVertex e := by
  refine ⟨fun h => ⟨_, h⟩, fun ⟨e, he⟩ => ?_⟩
  rw [IsLeft, edgeOfFlag_flagOf, he, edge_edgeVertex]

variable (h : T.IsOrientedIdeal)
include h

/-- The next wedge keeps the end. -/
theorem isLeft_nextWedge_iff (s : T.Wedge) : IsLeft (nextWedge h s) ↔ IsLeft s := by
  simp only [isLeft_iff_exists, vertexAt_corner_nextWedge]

/-- Just one of a wedge and its reverse is left. -/
theorem isLeft_reverse_iff (s : T.Wedge) : IsLeft (Wedge.reverse T s) ↔ ¬IsLeft s := by
  have he : edgeOfFlag (flagOf (Wedge.reverse T s)) = edgeOfFlag (flagOf s) := by
    rw [edgeOfFlag_flagOf, edgeOfFlag_flagOf, vertexAt_corner_reverse, CuspVertex.edge_opposite]
  rw [IsLeft, IsLeft, he, vertexAt_corner_reverse]
  set v := T.vertexAt (Wedge.corner T s)
  rcases CuspVertex.eq_or_opposite (v := v) (w := edgeVertex (edgeOfFlag (flagOf s)))
    (by rw [edge_edgeVertex, edgeOfFlag_flagOf]) with e | e
  · rw [e]
    exact iff_of_false (CuspVertex.opposite_ne h v) (not_not_intro rfl)
  · rw [e]
    exact iff_of_true rfl fun e' => CuspVertex.opposite_ne h v e'.symm

omit h in
open Classical in
/-- The left wedge with the edge of a wedge. -/
def leftOf (s : T.Wedge) : T.Wedge :=
  if IsLeft s then s else Wedge.reverse T s

/-- It is left. -/
theorem isLeft_leftOf (s : T.Wedge) : IsLeft (leftOf s) := by
  classical
  rw [leftOf]
  split_ifs with hs
  · exact hs
  · exact (isLeft_reverse_iff h s).2 hs

omit h in
open Classical in
/-- The left wedge of the crossing of a wedge: itself, or the next after the reverse. -/
def crossingOf (h : T.IsOrientedIdeal) (s : T.Wedge) : T.Wedge :=
  if IsLeft s then s else nextWedge h (Wedge.reverse T s)

/-- It is left. -/
theorem isLeft_crossingOf (s : T.Wedge) : IsLeft (crossingOf h s) := by
  classical
  rw [crossingOf]
  split_ifs with hs
  · exact hs
  · exact (isLeft_nextWedge_iff h _).2 ((isLeft_reverse_iff h s).2 hs)

/-- Crossing the side opposite to the last vertex reaches the next wedge after the reverse. -/
theorem wedgeOf_crossFlag (x : Flag T) :
    wedgeOf (crossFlag x) = nextWedge h (Wedge.reverse T (wedgeOf x)) := by
  obtain ⟨t, π⟩ := x
  have h2 : (Wedge.reverse T (wedgeOf (t, π))).2.1 2 = π 3 := by
    rcases evenOrder_cases π with e | e <;>
      simp [Wedge.reverse, wedgeOf, e, Perm.mul_apply,
        show swap (2 : Fin 4) 3 2 = 3 by decide, show swap (0 : Fin 4) 1 3 = 3 by decide]
  refine Prod.ext ?_ (Subtype.ext ?_)
  · show (T.neighbourSide t (π 3)).1 = (T.neighbourSide t _).1
    rw [h2]
  · show (evenOrder (T.gluingPerm t (π 3) * π)).1 =
      T.gluingPerm t _ * ((evenOrder π).1 * (swap 0 1 * swap 2 3)) * swap 2 3
    rw [h2]
    rcases Int.units_eq_one_or (Perm.sign π) with hs | hs <;>
      simp [evenOrder, hs, Perm.sign_mul, h.sign_gluingPerm, mul_assoc,
        show swap (2 : Fin 4) 3 * swap 2 3 = 1 by decide]

/-- The flag of a wedge and that of the next have the same cells in the dimensions `1, 2`, after
exchanging the last two vertices. -/
theorem cls_flagOf_nextWedge_reverse {D : Finset (Fin 4)} (hD : D ⊆ {1, 2}) (s : T.Wedge) :
    cls D (flagOf (nextWedge h (Wedge.reverse T s))) = cls D (flagOf s) := by
  have hsub : D ⊆ {1, 2, 3} := hD.trans (by decide)
  conv_lhs => rw [← wedgeOf_flagOf s, ← wedgeOf_crossFlag h, cls_flagOf_wedgeOf hsub]
  exact cls_crossFlag (fun h3 => absurd (hD h3) (by decide)) _

/-- **Chains in the dimensions `1, 2` are left wedges.** -/
theorem cls_one_two_eq_iff {x y : Flag T} :
    cls {1, 2} x = cls {1, 2} y ↔ crossingOf h (wedgeOf x) = crossingOf h (wedgeOf y) := by
  classical
  have hcls : ∀ s : T.Wedge, cls {1, 2} (flagOf (crossingOf h s)) = cls {1, 2} (flagOf s) := by
    intro s
    rw [crossingOf]
    split_ifs
    · rfl
    · exact cls_flagOf_nextWedge_reverse h (subset_refl _) s
  refine ⟨fun he => eq_of_cls_eq (fun z : Flag T => crossingOf h (wedgeOf z)) ?_ he, fun he => ?_⟩
  · rintro ⟨t, π⟩ ⟨t', π'⟩ (⟨ht, hσ⟩ | ⟨-, hy⟩)
    · refine congrArg (crossingOf h) ((cls_one_two_three_eq_iff).1
        (cls_eq_of_step (Or.inl ⟨ht, fun d hd i => ?_⟩)))
      obtain rfl | hd := Finset.mem_insert.1 hd
      · exact hσ 1 (by decide) i
      obtain rfl | hd := Finset.mem_insert.1 hd
      · exact hσ 2 (by decide) i
      · rw [Finset.mem_singleton.1 hd]
        exact iff_of_true (Fin.le_last _) (Fin.le_last _)
    · rw [hy, wedgeOf_crossFlag h]
      set w := wedgeOf ((t, π) : Flag T)
      by_cases hw : IsLeft w
      · have : ¬IsLeft (nextWedge h (Wedge.reverse T w)) := fun e =>
          (isLeft_reverse_iff h w).1 ((isLeft_nextWedge_iff h _).1 e) hw
        simp [crossingOf, hw, this, nextWedge_reverse_nextWedge, Wedge.reverse_reverse]
      · have : IsLeft (nextWedge h (Wedge.reverse T w)) :=
          (isLeft_nextWedge_iff h _).2 ((isLeft_reverse_iff h w).2 hw)
        simp [crossingOf, hw, this]
  · have hsub : ({1, 2} : Finset (Fin 4)) ⊆ {1, 2, 3} := by decide
    rw [← cls_flagOf_wedgeOf hsub x, ← hcls, he, hcls, cls_flagOf_wedgeOf hsub y]

/-- **Chains in the dimensions `1, 3` are left wedges.** -/
theorem cls_one_three_eq_iff {x y : Flag T} :
    cls {1, 3} x = cls {1, 3} y ↔ leftOf (wedgeOf x) = leftOf (wedgeOf y) := by
  classical
  have key : ∀ σ : Perm (Fin 4), (∀ d ∈ ({1, 3} : Finset (Fin 4)), ∀ i, σ i ≤ d ↔ i ≤ d) →
      σ = 1 ∨ σ = swap 0 1 ∨ σ = swap 2 3 ∨ σ = swap 0 1 * swap 2 3 := by decide +kernel
  have hrev : ∀ s : T.Wedge, cls {1, 3} (flagOf (Wedge.reverse T s)) = cls {1, 3} (flagOf s) :=
    fun s => (cls_eq_of_step (step_of_mul s.1 s.2.1 (swap 0 1 * swap 2 3) (by decide))).symm
  have hleft : ∀ s : T.Wedge, cls {1, 3} (flagOf (leftOf s)) = cls {1, 3} (flagOf s) := fun s => by
    rw [leftOf]
    split_ifs
    · rfl
    · exact hrev s
  refine ⟨fun he => eq_of_cls_eq (fun z : Flag T => leftOf (wedgeOf z)) ?_ he, fun he => ?_⟩
  · rintro ⟨t, π⟩ ⟨t', π'⟩ (⟨ht, hσ⟩ | ⟨h3, -⟩)
    · obtain rfl : t' = t := ht
      have hw : wedgeOf ((t', π') : Flag T) = wedgeOf (t', π) ∨
          wedgeOf ((t', π') : Flag T) = Wedge.reverse T (wedgeOf (t', π)) := by
        have hmul : π' = π * (π.symm * π') := Equiv.ext fun i => by simp [Perm.mul_apply]
        rcases key (π.symm * π') (fun d hd i => hσ d hd i) with e | e | e | e <;>
          rcases Int.units_eq_one_or (Perm.sign π) with hs | hs <;>
          · rw [hmul, e]
            first
              | (refine Or.inl (Prod.ext rfl (Subtype.ext ?_))
                 simp [wedgeOf, evenOrder, hs, Perm.sign_mul, Perm.sign_swap', mul_assoc,
                   show swap (0 : Fin 4) 1 * swap 0 1 = 1 by decide]
                 done)
              | (refine Or.inr (Prod.ext rfl (Subtype.ext ?_))
                 simp [wedgeOf, evenOrder, Wedge.reverse, hs, Perm.sign_mul, Perm.sign_swap',
                   mul_assoc] <;> decide)
      rcases hw with e | e
      · exact congrArg leftOf e.symm
      · rw [e, leftOf, leftOf]
        by_cases hl : IsLeft (wedgeOf ((t', π) : Flag T))
        · rw [if_pos hl, if_neg fun e' => (isLeft_reverse_iff h _).1 e' hl, Wedge.reverse_reverse]
        · rw [if_neg hl, if_pos ((isLeft_reverse_iff h _).2 hl)]
    · exact absurd h3 (by decide)
  · have hsub : ({1, 3} : Finset (Fin 4)) ⊆ {1, 2, 3} := by decide
    rw [← cls_flagOf_wedgeOf hsub x, ← hleft, he, hleft, cls_flagOf_wedgeOf hsub y]

/-- Every left wedge is carried to the base of its edge. -/
theorem exists_stepsToBase {s : T.Wedge} (hs : IsLeft s) :
    ∃ k : ℕ, (nextWedgePerm h ^ k) s = baseWedge (edgeOfFlag (flagOf s)) := by
  obtain ⟨k, -, hk⟩ := (sameCycle_of_vertexAt_eq h (s' := baseWedge (edgeOfFlag (flagOf s)))
    (hs : _ = T.vertexAt _)).exists_pow_eq'
  exact ⟨k, hk⟩

omit h in
open Classical in
/-- The number of steps from a left wedge to the base of its edge. -/
def stepsToBase (h : T.IsOrientedIdeal) (s : T.Wedge) : ℕ :=
  if hs : ∃ k : ℕ, (nextWedgePerm h ^ k) s = baseWedge (edgeOfFlag (flagOf s))
  then Nat.find hs else 0

/-- The edge of the next wedge. -/
theorem edgeOfFlag_nextWedge (s : T.Wedge) :
    edgeOfFlag (flagOf (nextWedge h s)) = edgeOfFlag (flagOf s) := by
  rw [edgeOfFlag_flagOf, edgeOfFlag_flagOf, vertexAt_corner_nextWedge]

/-- A step comes nearer to the base, except at the base. -/
theorem stepsToBase_nextWedge {s : T.Wedge} (hs : IsLeft s)
    (hne : s ≠ baseWedge (edgeOfFlag (flagOf s))) :
    stepsToBase h (nextWedge h s) + 1 = stepsToBase h s := by
  classical
  have h1 := exists_stepsToBase h hs
  have h2 := exists_stepsToBase h ((isLeft_nextWedge_iff h s).2 hs)
  rw [stepsToBase, dif_pos h2, stepsToBase, dif_pos h1]
  have hpos : Nat.find h1 ≠ 0 := fun e => hne (by simpa [e] using Nat.find_spec h1)
  have hstep : ∀ k, (nextWedgePerm h ^ k) (nextWedge h s) = (nextWedgePerm h ^ (k + 1)) s :=
    fun k => by rw [pow_succ, Perm.mul_apply]; rfl
  refine le_antisymm ?_ ?_
  · have := Nat.find_spec h1
    rw [← Nat.succ_pred_eq_of_ne_zero hpos, Nat.succ_eq_add_one, ← hstep] at this
    have hle := Nat.find_le (h := h2) (n := Nat.find h1 - 1)
      (by rw [edgeOfFlag_nextWedge]; exact this)
    omega
  · refine Nat.find_le ?_
    have := Nat.find_spec h2
    rw [hstep] at this
    exact this.trans (by rw [edgeOfFlag_nextWedge])

end SpineCalculus.OneLoop.Truncated

end
