/-
The empty tangle among closed tangles.
-/
import Canon.PlanarAlgebra.Presented

/-!
# The empty tangle

A list of slices of a closed tangle is isotopic to the empty list only if it is empty, since a
zigzag needs a string that leaves the tangle.  So an annular tangle whose hole has end points
never gives the empty tangle, and relations between tangles with strings have no consequence
that involves the empty tangle: in the planar algebra that they present, the coefficient of the
empty tangle is a well-defined functional on the closed tangles.
-/

namespace PlanarAlgebraB

universe u w

variable {L : ℕ → Type u}

/-- Among lists of slices of closed tangles an isotopy move relates the empty list to itself
alone: a zigzag needs a string that leaves the tangle. -/
theorem Step.eq_nil_iff {p : Sigma L → Prop} {s : Bool} {w w' : List (Slice L)}
    (hw : Valid s 0 w 0) (h : Step p w w') : w = [] ↔ w' = [] := by
  obtain ⟨u, v, l, l', rfl, rfl, h | h | h⟩ := h
  · obtain ⟨⟨i, hi⟩, rfl⟩ := h
    constructor
    · intro e
      rcases hi with rfl | rfl <;> simp at e
    · intro e
      obtain ⟨hu, hv⟩ : u = [] ∧ v = [] := by simpa using e
      subst hu hv
      exfalso
      rcases hi with rfl | rfl
      · obtain ⟨h1, h2, -⟩ := hw
        have h1' : i ≤ 0 := h1
        have h2' : i + 1 + 2 ≤ 0 - 0 + 2 := h2
        omega
      · obtain ⟨h1, -⟩ := hw
        have h1' : i + 1 ≤ 0 := h1
        omega
  · obtain ⟨g, t, d, rfl, rfl⟩ := h
    simp
  · obtain ⟨i, k, x, -, rfl, h'⟩ := h
    rcases h' with rfl | rfl <;> simp

/-- A list of slices of a closed tangle gives the empty tangle only if it is empty. -/
theorem TangleB.ofWord_eq_one_iff {s : Bool} {w : List (Slice L)} (h : Valid s 0 w 0) :
    TangleB.ofWord w h = 1 ↔ w = [] := by
  constructor
  · intro e
    have h1 := congrArg (Quot.lift (fun w : { w : List (Slice L) // Valid s 0 w 0 } => w.1 = [])
      (fun w w' hs => propext (Step.eq_nil_iff w.2 hs))) e
    exact h1.mpr rfl
  · rintro rfl
    rfl

/-- An annular tangle without outer end points whose hole has end points never gives the empty
tangle: a string must lead to the hole. -/
theorem AnnularTangle.act_ne_one {j : ℕ} (hj : j ≠ 0) (A : AnnularTangle L j 0)
    (T : TangleB L false j j) : A.act T ≠ 1 := by
  obtain ⟨w⟩ := A
  obtain ⟨t⟩ := T
  show TangleB.ofWord (fill t.1 w.1) _ ≠ 1
  rw [Ne, TangleB.ofWord_eq_one_iff]
  obtain ⟨u, v, p, hw⟩ := exists_eq_unholed_hole_unholed w.2.2
  rw [hw, fill_append, fill_map_unholed]
  rcases u with _ | ⟨g, u⟩
  · exfalso
    have h1 := w.2.1
    rw [hw] at h1
    obtain ⟨⟨h2, -⟩, -⟩ := h1
    have h2' : p + j ≤ 0 := h2
    omega
  · simp

variable (K : Type w) [CommRing K]

/-- Relations between tangles that have strings have no consequence that involves the empty
tangle: its coefficient vanishes on every combination of closed tangles that is zero in the
planar algebra presented by such relations. -/
theorem Presented.coeff_one_eq_zero_of_mk_eq_zero
    (R : Set (Σ j : ℕ, MonoidAlgebra K (TangleB L false j j))) (hR : ∀ r ∈ R, r.1 ≠ 0)
    {y : MonoidAlgebra K (TangleB L false 0 0)} (h : Presented.mk K R 0 y = 0) :
    y.coeff 1 = 0 := by
  rw [Presented.mk_eq_zero_iff] at h
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, r, A, hr, rfl⟩ := hy
    have hj : j ≠ 0 := hR _ hr
    have key : ∀ r : MonoidAlgebra K (TangleB L false j j),
        (MonoidAlgebra.mapDomain A.act r).coeff 1 = 0 := by
      intro r
      induction r using MonoidAlgebra.induction_linear with
      | zero => simp
      | add f g hf hg => rw [MonoidAlgebra.mapDomain_add, MonoidAlgebra.coeff_add,
          Finsupp.add_apply, hf, hg, add_zero]
      | single T c =>
        rw [MonoidAlgebra.mapDomain_single, MonoidAlgebra.coeff_single]
        exact Finsupp.single_eq_of_ne (A.act_ne_one hj T).symm
    exact key r
  | zero => simp
  | add y z _ _ hy hz => rw [MonoidAlgebra.coeff_add, Finsupp.add_apply, hy, hz, add_zero]
  | smul c y _ hy => rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, hy, smul_zero]

end PlanarAlgebraB
