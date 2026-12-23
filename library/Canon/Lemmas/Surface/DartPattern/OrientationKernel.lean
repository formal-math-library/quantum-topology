import Canon.Lemmas.Surface.DartPattern.OrientationMatrix
import Mathlib.Data.Matrix.Mul

/-!
# Weights killed by the orientation matrix and by the ends

For a labelling of the sides of triangles without interior vertices, an integer weight of the
labels that is killed by the orientation matrix and whose total over the ends at every vertex
vanishes is zero.  So two monomials in the edges of a triangulation of a marked surface with the
same numbers of ends at every marked point and the same commutation with every edge have the
same exponents.

Let `Φ c` be the weighted excess, over all labels, of the starts at or before the corner `c` over
the ends at or after it.  The entry at the label of a dart `o` of the product of the orientation
matrix with the weight is `-(Φ o + Φ (nx o))`, so `Φ` is `0` at the three corners of every
triangle.  Across an interior dart `Φ` changes by twice its weight; at a boundary dart the first
corner of the vertex has `Φ` equal to twice the weight of the dart minus the total of the vertex.

## Main results

* `Surface.DartPattern.NoPuncture.eq_zero_of_ori_mulVec`: the result for labelled dart patterns.
* `Surface.IdealTriangulation.eq_zero_of_orientationMatrix_mulVec`: the result for ideal
  triangulations all of whose ideal vertices lie on the boundary.
-/

open Finset Matrix

namespace Surface

namespace DartPattern

variable {D E ι : Type*} {P : DartPattern D} {lab : D → E}

/-- A function of the corners that is kept by the rotation at interior corners takes one value
along the corners at a vertex. -/
theorem Before.apply_eq {g : D → ι} (hg : ∀ q, P.tw q ≠ q → g (P.rot q) = g q) {c c' : D}
    (h : P.Before c c') : g c = g c' := by
  induction h with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨hq, rfl⟩ := hstep
    rw [ih, hg _ hq]

/-- The corners of the class of the first corner at a vertex come after it. -/
theorem before_of_eqvGen_of_bdry {o c : D} (ho : P.tw o = o)
    (h : Relation.EqvGen (fun p q => P.tw p ≠ p ∧ q = P.rot p) o c) : P.Before o c := by
  suffices ∀ a b, Relation.EqvGen (fun p q => P.tw p ≠ p ∧ q = P.rot p) a b →
      (P.Before o a ↔ P.Before o b) from (this o c h).1 (before_refl P o)
  intro a b hab
  induction hab with
  | rel p q hpq =>
    obtain ⟨hp, rfl⟩ := hpq
    refine ⟨fun h1 => ?_, fun h1 => (before_iff_of_interior hp).2 (Or.inr h1)⟩
    rcases (before_iff_of_interior hp).1 h1 with rfl | h1
    · exact absurd ho hp
    · exact h1
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

variable [Fintype D] [Fintype E] [DecidableEq E]

omit [Fintype E] in
open Classical in
/-- The ends of a label at the vertex of a boundary dart: the two ends of any of its darts that
lie there are the start of the boundary dart, if it has the label, and the darts that end at or
after its corner. -/
theorem IsLabelling.ends_at_eq (hlab : IsLabelling P lab) {g : D → ι}
    (hg : ∀ q, P.tw q ≠ q → g (P.rot q) = g q) {o : D} (ho : P.tw o = o)
    (hsep : ∀ c, g c = g o → P.Before o c) (d : D) :
    ((if g d = g o then 1 else 0) + if g (P.nx d) = g o then 1 else 0 : ℤ) =
      ind (lab o) (lab d) + endsAfter P lab (lab d) o := by
  have hiff : ∀ c, P.Before o c ↔ g c = g o :=
    fun c => ⟨fun h => (h.apply_eq hg).symm, hsep c⟩
  have hafter : endsAfter P lab (lab d) o =
      ∑ e, ind (lab e) (lab d) * if g (P.nx e) = g o then 1 else 0 := by
    rw [← sum_ind_nx_nx P lab (lab d) fun c => if g c = g o then 1 else 0, endsAfter]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases h : g c = g o
    · rw [if_pos h, if_pos ((hiff c).2 h), mul_one]
    · rw [if_neg h, if_neg fun h' => h ((hiff c).1 h'), mul_zero]
  rw [hafter]
  by_cases hd : P.tw d = d
  · rw [hlab.sum_ind_of_bdry hd]
    by_cases hdo : g d = g o
    · have : o = d := (before_iff_of_bdry hd).1 (hsep d hdo)
      subst this
      rw [if_pos rfl, ind_self]
    · rw [if_neg hdo, ind_of_ne]
      intro h
      rcases (hlab o d).1 h with h1 | h1
      · exact hdo (by rw [h1])
      · exact hdo (by rw [h1, ho])
  · rw [hlab.sum_ind_of_interior hd]
    have hne : lab o ≠ lab d := by
      intro h
      rcases (hlab d o).1 h.symm with h1 | h1
      · exact hd (h1 ▸ ho)
      · exact P.tw_tw_ne hd (h1 ▸ ho)
    rw [ind_of_ne hne, zero_add, show g (P.nx (P.tw d)) = g d from hg d hd]
    ring

/-- **A weight killed by the orientation matrix and by the ends is zero.** -/
theorem NoPuncture.eq_zero_of_ori_mulVec (hP : P.NoPuncture) (hlab : IsLabelling P lab)
    (x : E → ℤ) (hker : ori P lab *ᵥ x = 0)
    (hdeg : ∀ o, P.tw o = o → ∑ i, x i * (ind (lab o) i + endsAfter P lab i o) = 0) (d : D) :
    x (lab d) = 0 := by
  classical
  set Φ : D → ℤ := fun c => ∑ i, x i * (startsBefore P lab i c - endsAfter P lab i c) with hΦ
  have hpair : ∀ o, Φ o + Φ (P.nx o) = 0 := by
    intro o
    have h1 : ∑ i, x i * ori P lab i (lab o) = Φ o + Φ (P.nx o) := by
      simp only [hΦ, ← Finset.sum_add_distrib, ← mul_add]
      exact Finset.sum_congr rfl fun i _ => by rw [hP.ori_apply_lab hlab i o]
    have h2 : ∑ i, x i * ori P lab i (lab o) = -(ori P lab *ᵥ x) (lab o) := by
      simp only [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [ori_skew P lab i (lab o)]; ring
    rw [← h1, h2, hker]
    simp
  have hzero : ∀ c, Φ c = 0 := by
    intro c
    have h1 := hpair c
    have h2 := hpair (P.nx c)
    have h3 := hpair (P.nx (P.nx c))
    rw [P.nx_cube] at h3
    omega
  have hsum : ∀ p, ∑ i, x i * ind p i = x p := by
    intro p
    simp [ind]
  by_cases hd : P.tw d = d
  · have h1 := hdeg d hd
    have h2 := hzero d
    simp only [hΦ, startsBefore_of_bdry _ hd, mul_sub, Finset.sum_sub_distrib, hsum] at h2
    simp only [mul_add, Finset.sum_add_distrib, hsum] at h1
    omega
  · have h1 : Φ d = Φ (P.rot d) + 2 * x (lab d) := by
      rw [hΦ, ← hsum (lab d)]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hP.startsBefore_of_interior i hd, hP.endsAfter_rot hlab i hd]
      ring
    rw [hzero, hzero] at h1
    omega

end DartPattern

namespace IdealTriangulation

open DartPattern

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] [Fintype E] [DecidableEq E]

open Classical in
/-- **A weight of the edges killed by the orientation matrix and by the ends is zero**, for an
ideal triangulation all of whose ideal vertices lie on the boundary; `n e v` is the number of
ends of the edge `e` at the ideal vertex `v`. -/
theorem eq_zero_of_orientationMatrix_mulVec (T : IdealTriangulation S F E)
    (hT : ∀ p : T.Vertex, T.IsBoundaryVertex p) (n : E → T.Vertex → ℤ)
    (hn : ∀ e, ∃ f k, T.side f k = e ∧ ∀ v, n e v =
      (if T.vertex f k = v then 1 else 0) + if T.vertex f (k + 1) = v then 1 else 0)
    (x : E → ℤ) (hker : T.orientationMatrix *ᵥ x = 0) (hdeg : ∀ v, ∑ e, x e * n e v = 0) :
    x = 0 := by
  set P := DartPattern.ofSide T.side T.side_le_two
  have hP : P.NoPuncture :=
    noPuncture_ofSide T.side T.side_le_two (T.exists_boundary_end_of_isBoundaryVertex hT)
  have hlab := isLabelling_ofSide T.side T.side_le_two
  have hrel : ∀ p q, CornerGlued T.side p q ↔ P.tw p ≠ p ∧ q = P.rot p :=
    cornerGlued_iff_rot T.side T.side_le_two
  let g : F × Fin 3 → T.Vertex := fun c => Quot.mk _ c
  have hg : ∀ q, P.tw q ≠ q → g (P.rot q) = g q :=
    fun q hq => (Quot.sound ((hrel q _).2 ⟨hq, rfl⟩)).symm
  funext e
  obtain ⟨f, k, rfl⟩ := T.side_surjective e
  refine hP.eq_zero_of_ori_mulVec hlab x ?_ (fun o ho => ?_) (f, k)
  · rw [ori_ofSide]
    exact hker
  · have hsep : ∀ c, g c = g o → P.Before o c := fun c h =>
      before_of_eqvGen_of_bdry ho
        (Relation.EqvGen.mono (fun p q hpq => (hrel p q).1 hpq) _ _
          (Relation.EqvGen.symm _ _ (Quot.eqvGen_exact h)))
    rw [← hdeg (g o)]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨f', k', rfl, hn'⟩ := hn i
    rw [hn']
    exact congrArg (x (T.side f' k') * ·) (hlab.ends_at_eq hg ho hsep (f', k')).symm

end IdealTriangulation

end Surface
