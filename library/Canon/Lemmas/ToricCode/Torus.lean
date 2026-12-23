import Canon.Lemmas.ToricCode.Chain
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Chains on the square lattice of the torus

The edge `(v, b)` of the square lattice on `(ZMod L)²` joins `v` to its neighbour in the
direction `b`.  A chain without boundary has the same winding numbers modulo two across every
seam, and it bounds a set of faces exactly when both winding numbers vanish.
-/

open Finset EdgeTrail

namespace TorusChain

variable {L : ℕ}

/-- The vertices, and also the faces, of the square lattice on the torus. -/
abbrev Site (L : ℕ) := ZMod L × ZMod L

/-- The edges of the square lattice on the torus. -/
abbrev Edge (L : ℕ) := Site L × Fin 2

/-- The first endpoint of an edge. -/
abbrev src (e : Edge L) : Site L := e.1

/-- The second endpoint of an edge. -/
abbrev tgt (e : Edge L) : Site L := e.1 + ![(1, 0), (0, 1)] e.2

/-- The coordinate along the direction `b`. -/
def coord (b : Fin 2) (v : Site L) : ZMod L := ![v.1, v.2] b

/-- The site with coordinate `c` along the direction `b` and `j` across it. -/
def place (b : Fin 2) (c j : ZMod L) : Site L := ![(c, j), (j, c)] b

/-- The indicator of the seam of the edges in direction `b` that start at coordinate `c`. -/
def seam (b : Fin 2) (c : ZMod L) (e : Edge L) : ZMod 2 :=
  if e.2 = b ∧ coord b e.1 = c then 1 else 0

/-- The edges between a face and its two predecessors: the boundary of a set of faces. -/
def faceBoundary (x : Site L → ZMod 2) (e : Edge L) : ZMod 2 :=
  x e.1 + x (e.1 - ![(0, 1), (1, 0)] e.2)

/-- The sum of a chain over the four edges of a face. -/
def plaquette (z : Edge L → ZMod 2) (f : Site L) : ZMod 2 :=
  z (f, 0) + z (f, 1) + z (f + (0, 1), 0) + z (f + (1, 0), 1)

/-- The edge of the dual lattice that crosses an edge. -/
def dual (e : Edge L) : Edge L := (-e.1, e.2.rev)

/-- Crossing twice gives back the edge. -/
theorem dual_dual (e : Edge L) : dual (dual e) = e := by
  simp [dual]

/-- Partial sums of a function on `ZMod L` with sum zero give its primitive. -/
def primitive (f : ZMod L → ZMod 2) (i : ZMod L) : ZMod 2 :=
  ∑ k ∈ range i.val, f ((k : ZMod L) + 1)

variable [NeZero L]

/-- A function of `ZMod L` that does not change under the successor is constant. -/
theorem eq_zero_of_add_one {α : Type*} (g : ZMod L → α) (h : ∀ c, g (c + 1) = g c) (c : ZMod L) :
    g c = g 0 := by
  rw [← ZMod.natCast_zmod_val c]
  induction c.val with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, h, ih]

/-- The sum over `ZMod L` as a sum over a range. -/
theorem sum_range_add_one (f : ZMod L → ZMod 2) :
    ∑ k ∈ range L, f ((k : ZMod L) + 1) = ∑ j, f j := by
  rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod L)) f]
  refine sum_nbij' (fun k => (k : ZMod L)) ZMod.val ?_ ?_ ?_ ?_ ?_
  · exact fun k _ => mem_univ _
  · exact fun j _ => mem_range.mpr j.val_lt
  · exact fun k hk => ZMod.val_cast_of_lt (mem_range.mp hk)
  · exact fun j _ => ZMod.natCast_zmod_val j
  · exact fun k _ => rfl

/-- The primitive of a function with sum zero has it as its difference. -/
theorem primitive_add_primitive_sub_one {f : ZMod L → ZMod 2} (hf : ∑ j, f j = 0) (i : ZMod L) :
    primitive f i + primitive f (i - 1) = f i := by
  have hper : ∑ k ∈ range ((i - 1).val + 1), f ((k : ZMod L) + 1) = primitive f i := by
    by_cases h : (i - 1).val + 1 = L
    · rw [h, sum_range_add_one, hf]
      have : i = 0 := by
        have := congrArg (Nat.cast : ℕ → ZMod L) h
        rw [Nat.cast_succ, ZMod.natCast_zmod_val, ZMod.natCast_self, sub_add_cancel] at this
        exact this
      simp [primitive, this]
    · have hlt : (i - 1).val + 1 < L := lt_of_le_of_ne (i - 1).val_lt h
      have : i.val = (i - 1).val + 1 := by
        have := ZMod.val_cast_of_lt hlt
        rwa [Nat.cast_succ, ZMod.natCast_zmod_val, sub_add_cancel] at this
      rw [primitive, this]
  rw [← hper, sum_range_succ, primitive, ZMod.natCast_zmod_val, sub_add_cancel]
  ring_nf
  simp [CharTwo.two_eq_zero]

/-- A sum over the edges splits by direction. -/
theorem sum_edge (F : Edge L → ZMod 2) : ∑ e, F e = ∑ v, F (v, 0) + ∑ v, F (v, 1) := by
  rw [Fintype.sum_prod_type_right, Fin.sum_univ_two]

/-- The boundary of a chain at a site is the sum over its four edges. -/
theorem boundary_eq (z : Edge L → ZMod 2) (v : Site L) :
    boundary src tgt z v = z (v, 0) + z (v, 1) + z (v - (1, 0), 0) + z (v - (0, 1), 1) := by
  simp only [boundary, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero]
  rw [sum_edge, sum_edge]
  simp [src, tgt, ← eq_sub_iff_add_eq]

/-- The boundary of the boundary of a set of faces vanishes. -/
theorem boundary_faceBoundary (x : Site L → ZMod 2) (v : Site L) :
    boundary src tgt (faceBoundary x) v = 0 := by
  rw [boundary_eq]
  have h : v - (1, 0) - (0, 1) = v - (0, 1) - (1, 0) := sub_right_comm _ _ _
  simp only [faceBoundary, Matrix.cons_val_zero, Matrix.cons_val_one, h]
  ring_nf
  simp [CharTwo.two_eq_zero]

/-- The plaquette sums of a chain are the boundary of its dual chain. -/
theorem boundary_comp_dual (z : Edge L → ZMod 2) (f : Site L) :
    boundary src tgt (z ∘ dual) (-f) = plaquette z f := by
  rw [boundary_eq]
  simp only [Function.comp_apply, dual, neg_neg, neg_sub, plaquette, sub_neg_eq_add]
  rw [show ((0 : Fin 2).rev) = 1 from rfl, show ((1 : Fin 2).rev) = 0 from rfl,
    add_comm (1, 0) f, add_comm (0, 1) f]
  ring

/-- The sites along a seam. -/
theorem seam_pairing (b : Fin 2) (c : ZMod L) (z : Edge L → ZMod 2) :
    ∑ e, z e * seam b c e = ∑ j, z (place b c j, b) := by
  rw [sum_edge, Fintype.sum_prod_type, Fintype.sum_prod_type]
  fin_cases b <;> simp [seam, coord, place]

/-- The winding number across a seam does not depend on the seam. -/
theorem winding_eq {z : Edge L → ZMod 2} (hz : ∀ v, boundary src tgt z v = 0) (b : Fin 2)
    (c : ZMod L) : ∑ e, z e * seam b c e = ∑ e, z e * seam b 0 e := by
  refine eq_zero_of_add_one (fun c => ∑ e, z e * seam b c e) (fun c => ?_) c
  simp only [seam_pairing]
  have hsum : ∑ j, boundary src tgt z (place b (c + 1) j) = 0 := sum_eq_zero fun j _ => hz _
  simp only [boundary_eq, sum_add_distrib] at hsum
  rw [← CharTwo.add_eq_zero]
  refine (Eq.trans ?_ hsum)
  fin_cases b
  · have := Equiv.sum_comp (Equiv.subRight (1 : ZMod L)) fun j => z ((c + 1, j), (1 : Fin 2))
    simp only [Equiv.subRight_apply] at this
    simp [place, this]
    ring_nf
    simp [CharTwo.two_eq_zero]
  · have := Equiv.sum_comp (Equiv.subRight (1 : ZMod L)) fun j => z ((j, c + 1), (0 : Fin 2))
    simp only [Equiv.subRight_apply] at this
    simp [place, this]
    ring_nf
    simp [CharTwo.two_eq_zero]

/-- The winding numbers of the boundary of a set of faces vanish. -/
theorem winding_faceBoundary (x : Site L → ZMod 2) (b : Fin 2) (c : ZMod L) :
    ∑ e, faceBoundary x e * seam b c e = 0 := by
  rw [seam_pairing]
  simp only [faceBoundary, sum_add_distrib]
  rw [← CharTwo.add_self_eq_zero (∑ j, x (place b c j))]
  congr 1
  rw [← Equiv.sum_comp (Equiv.subRight (1 : ZMod L)) fun j => x (place b c j)]
  fin_cases b <;> simp [place]

/-- A chain without boundary and without winding bounds a set of faces. -/
theorem exists_faceBoundary_eq {z : Edge L → ZMod 2} (hz : ∀ v, boundary src tgt z v = 0)
    (hw : ∀ b, ∑ e, z e * seam b 0 e = 0) : ∃ x, faceBoundary x = z := by
  have h0 : ∀ i, ∑ j, z ((i, j), 0) = 0 := fun i => by
    have := winding_eq hz 0 i
    rwa [hw, seam_pairing] at this
  have h1 : ∑ i, z ((i, 0), 1) = 0 := by simpa [seam_pairing, place] using hw 1
  let x : Site L → ZMod 2 := fun v =>
    primitive (fun i => z ((i, 0), 1)) v.1 + primitive (fun j => z ((v.1, j), 0)) v.2
  have hh : ∀ i j, x (i, j) + x (i, j - 1) = z ((i, j), 0) := fun i j => by
    have := primitive_add_primitive_sub_one (h0 i) j
    simp only [x]
    rw [← this]
    ring_nf
    simp [CharTwo.two_eq_zero]
  refine ⟨x, funext fun ⟨⟨i, j⟩, b⟩ => ?_⟩
  fin_cases b
  · simpa [faceBoundary] using hh i j
  · have hg := eq_zero_of_add_one (fun j => x (i, j) + x (i - 1, j) + z ((i, j), 1))
      (fun j => by
        rw [← CharTwo.add_eq_zero]
        have e := hz (i, j + 1)
        rw [boundary_eq, ← hh] at e
        simp only [Prod.mk_sub_mk, sub_zero, add_sub_cancel_right] at e
        rw [← hh] at e
        simp only [add_sub_cancel_right] at e
        rw [← e]
        ring) j
    have hbase : x (i, 0) + x (i - 1, 0) + z ((i, 0), 1) = 0 := by
      simp only [x, primitive, ZMod.val_zero, range_zero, sum_empty, add_zero]
      have := primitive_add_primitive_sub_one h1 i
      simp only [primitive] at this
      rw [this, CharTwo.add_self_eq_zero]
    rw [hbase, CharTwo.add_eq_zero] at hg
    simpa [faceBoundary] using hg

/-- Every site of the lattice lies on at most four edges. -/
theorem card_incident_le (v : Site L) : #{e : Edge L | src e = v ∨ tgt e = v} ≤ 4 := by
  refine le_trans (card_le_card (t := {(v, 0), (v, 1), (v - (1, 0), 0), (v - (0, 1), 1)}) ?_)
    card_le_four
  rintro ⟨u, b⟩ he
  simp only [mem_filter, mem_univ, true_and] at he
  simp only [mem_insert, mem_singleton, Prod.mk.injEq]
  rcases he with he | he <;> fin_cases b <;> simp_all [src, tgt, eq_sub_iff_add_eq]

end TorusChain
