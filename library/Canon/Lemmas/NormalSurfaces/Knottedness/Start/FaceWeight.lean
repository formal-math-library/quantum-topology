/-
A function on pairs of vertices as a face cochain of the first stage.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.FaceCocycle
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.Vertex
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Groups
import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# Face cochains mod 2 from functions on pairs of vertices

Let `w` be a face cocycle of the listed tetrahedra.
Giving a corner of the first stage the value of `w` from the least vertex of its region to the
vertex at the corner makes a face cochain, which sees the edge classes of `w` on the boundary.

## Main definitions

* `IsStageData.regionSet`: the vertices of the tetrahedra along the region of a corner.
* `IsStageData.faceWeight`: the face cochain.
-/

namespace NormalSurfaces.Knottedness.IsStageData

open Equiv TruncatedTetrahedron PatternedComplex Stage

variable {V : Type*} [DecidableEq V] {n : ℕ} {v : Fin n → Fin 4 → V} (h : IsStageData v)

/-- The vertices of the tetrahedra along the region of a corner. -/
def regionSet (u : Fin h.start.size) : Finset V :=
  rimVertices v h ((truncEquiv (C := stage v h) (boundaryBridge v)).symm u)

/-- The corner is among them. -/
theorem cornerVertex_mem_regionSet (u : Fin h.start.size) :
    h.cornerVertex u ∈ h.regionSet u :=
  truncVertex_mem_rimVertices h _

/-- They are those of the whole region. -/
theorem regionSet_next (u : Fin h.start.size) :
    h.regionSet (h.start.next u) = h.regionSet u := by
  obtain ⟨w, rfl⟩ := (truncEquiv (C := stage v h) (boundaryBridge v)).surjective u
  simp only [regionSet, show h.start.next (truncEquiv _ w) = _ from truncate_next _ w,
    symm_apply_apply, rimVertices_truncNext]

/-- Corners of one region have the same set. -/
theorem regionSet_eq_of_sameRegion {u e : Fin h.start.size} (he : h.start.SameRegion u e) :
    h.regionSet e = h.regionSet u := by
  obtain ⟨k, rfl⟩ := he.exists_nat_pow_eq
  clear he
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Perm.mul_apply, regionSet_next, ih]

/-- A region without gluing is in a face without partner or at a single vertex. -/
theorem regionSet_subset_or_eq {u : Fin h.start.size} (hu : h.start.kind u ≠ .glued) :
    (∃ p, partner v p = none ∧ h.regionSet u ⊆ faceSet v p) ∨ ∃ a, h.regionSet u = {a} := by
  obtain ⟨t, rfl⟩ := (truncEquiv (C := stage v h) (boundaryBridge v)).surjective u
  rw [show h.start.kind (truncEquiv _ t) = _ from truncate_kind _ t] at hu
  simp only [regionSet, symm_apply_apply]
  by_cases hl : truncKind t = .lake
  · exact Or.inl (exists_face_of_truncKind h hl)
  refine Or.inr ?_
  have hold : ∀ d : Fin (n * 36), kindOf v (dartEquiv n d) ≠ .glued →
      kindOf v (dartEquiv n d) ≠ .lake → ∃ a, rimVertices.regionVertices v d = {a} := by
    intro d h₁ h₂
    cases hr : region (dartEquiv n d).2 with
    | triangle a => exact ⟨_, by simp only [rimVertices.regionVertices, hr]; rfl⟩
    | hexagon a =>
      simp only [kindOf, hr] at h₁ h₂
      split at h₁ <;> simp_all
  rcases t with d | e | e | e
  · exact hold d hu hl
  · exact absurd rfl hl
  · exact absurd rfl hl
  · exact hold _ hu hl

end NormalSurfaces.Knottedness.IsStageData

namespace NormalSurfaces.Knottedness.IsStageData

open Equiv PatternedComplex Stage

variable {V : Type*} [LinearOrder V] {n : ℕ} {v : Fin n → Fin 4 → V} (h : IsStageData v)
  {w : V → V → ZMod 2}

/-- The value of `w` from the least vertex of the region of a corner to its vertex. -/
def weightAt (w : V → V → ZMod 2) (u : Fin h.start.size) : ZMod 2 :=
  w ((h.regionSet u).min' ⟨_, h.cornerVertex_mem_regionSet u⟩) (h.cornerVertex u)

/-- It depends on region and vertex only. -/
theorem weightAt_congr {a b : Fin h.start.size} (hab : h.start.SameRegion a b)
    (hv : h.cornerVertex a = h.cornerVertex b) : h.weightAt w a = h.weightAt w b := by
  simp only [weightAt, hv, h.regionSet_eq_of_sameRegion hab]

variable (hw : IsFaceCocycle v w)
include hw

/-- The weights at the two ends of a dart of the boundary add up to `w` of the ends, either way. -/
theorem weightAt_add_next {d : Fin h.start.size} (hd : h.start.kind d ≠ .glued) :
    h.weightAt w d + h.weightAt w (h.start.next d) =
      (if h.cornerVertex d = h.cornerVertex (h.start.next d) then 0
      else w (h.cornerVertex d) (h.cornerVertex (h.start.next d))) ∧
    (h.cornerVertex d ≠ h.cornerVertex (h.start.next d) →
      w (h.cornerVertex d) (h.cornerVertex (h.start.next d)) =
        w (h.cornerVertex (h.start.next d)) (h.cornerVertex d)) := by
  have hx := h.cornerVertex_mem_regionSet d
  have hy := h.cornerVertex_mem_regionSet (h.start.next d)
  rw [h.regionSet_next] at hy
  simp only [weightAt, h.regionSet_next]
  have ha := (h.regionSet d).min'_mem ⟨_, hx⟩
  generalize (h.regionSet d).min' ⟨_, hx⟩ = a at ha ⊢
  generalize h.cornerVertex d = x, h.cornerVertex (h.start.next d) = y at hx hy ⊢
  rcases h.regionSet_subset_or_eq hd with ⟨p, hp, hsub⟩ | ⟨b, hb⟩
  · have h₁ := hw p hp a (hsub ha) x (hsub hx) y (hsub hy)
    refine ⟨?_, fun _ => hw.comm hp (hsub hx) (hsub hy)⟩
    split
    · subst_vars; exact CharTwo.add_self_eq_zero _
    · linear_combination -h₁ + CharTwo.add_self_eq_zero (w a x)
  · rw [hb, Finset.mem_singleton] at hx hy
    subst hx hy
    exact ⟨by simp [CharTwo.add_self_eq_zero], fun hne => absurd rfl hne⟩

/-- **The face cochain of a function that adds up on the faces without partner.** -/
def faceWeight : h.start.FaceCochain (Multiplicative (ZMod 2)) where
  corner u := .ofAdd (h.weightAt w u)
  crossing_mate d hd _ := by
    set e := h.start.boundaryMate d with he
    have hek := kind_boundaryMate_ne hd
    have hed : h.start.boundaryMate e = d := boundaryMate_boundaryMate d
    have hx : h.cornerVertex (h.start.next e) = h.cornerVertex d :=
      h.cornerVertex_eq_of_vertexSetoid (vertexSetoid_next_boundaryMate hd)
    have hy : h.cornerVertex e = h.cornerVertex (h.start.next d) :=
      (hed ▸ h.cornerVertex_eq_of_vertexSetoid (vertexSetoid_next_boundaryMate hek)).symm
    obtain ⟨h₁, hsymm⟩ := h.weightAt_add_next hw hd
    obtain ⟨h₂, -⟩ := h.weightAt_add_next hw hek
    rw [hx, hy] at h₂
    simp only [crossing, turn_apply, hed, ← he]
    apply Multiplicative.toAdd.injective
    simp only [toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_one, CharTwo.neg_eq]
    by_cases hxy : h.cornerVertex d = h.cornerVertex (h.start.next d)
    · rw [if_pos hxy] at h₁
      rw [if_pos hxy.symm] at h₂
      linear_combination h₁ + h₂
    · rw [if_neg hxy, hsymm hxy] at h₁
      rw [if_neg (Ne.symm hxy)] at h₂
      linear_combination h₁ + h₂ + (CharTwo.add_self_eq_zero
        (w (h.cornerVertex (h.start.next d)) (h.cornerVertex d)))

end NormalSurfaces.Knottedness.IsStageData
