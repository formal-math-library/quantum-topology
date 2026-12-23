/-
Normal curves of a pants pattern without arcs at the start of the loops: the class in the closed
surface is given by the numbers of points on the curves and the sums of the twists.
-/
import Canon.Lemmas.Skein.ClosedDomain.NormalClass
import Canon.Lemmas.Skein.ClosedDomain.Slide
import Canon.Lemmas.Surface.NormalCurve.ClosedRun
import Canon.Lemmas.Surface.NormalCurve.ParallelLoop
import Canon.Lemmas.Surface.NormalRealisation.Exists
import Canon.Lemmas.Surface.PantsPattern.CornerCycle

/-!
# Normal curves of a pants pattern and the skein algebra of the closed surface

Let `T` be a triangulation of an oriented surface `S` without boundary by closed triangles with
the side labelling of a pants pattern `Q` (`Surface.PantsPattern`): the vertices are one point
on each curve of a pants decomposition, and each pair of pants is cut into a front triangle, a
back triangle and three hole triangles, one along each boundary curve.  Let `lam` be the
restriction of `T` to the complement `U` of the vertices, a smooth ideal triangulation
(`Surface.IsSmoothClosedTriangulation`).

A subset of `U` in normal position is given by corner numbers.  We consider the corner numbers
which vanish at the corner of every hole triangle at the start of its loop.  They are given by
the numbers of points on the curves and, at each port of each pair of pants, the corner number
of the triangle with the label of the colour of the pair of pants, the *twist* at this port
(`Surface.PantsPattern.edgeNumbers_eq_of_cone`).  A curve lies at a port of one pair of pants of
each colour; one unit of twist can be moved from the first port to the second without changing
the class in the skein algebra of `S`: by a slide across the vertex on the curve
(`Skein.curveClass_image_val_eq_of_slide`) if the subset meets the curve, and by moving a
closed curve parallel to the curve across it otherwise
(`Skein.curveClass_image_val_eq_of_closedRun`).  Hence the class in the skein algebra of `S` is
determined by the numbers of points on the curves and the sums of the two twists at the curves.

## Main results

* `Skein.curveClass_image_val_eq_of_closedRun`: two subsets in normal position which differ by
  a closed curve beside a loop edge, on the one side and on the other side of it, have the same
  class in the skein algebra of the closed surface.
* `Skein.exists_isNormalCurve_curveClass_eq_of_halfRun`: at a vertex with two loop faces, the
  corner numbers of a closed run on one side can be exchanged for those on the other side.
* `Surface.PantsPattern.closedRunCorners_sub_closedRunCorners`: the two closed runs at a vertex
  of a pants pattern differ by the shifts of a slide.
* `Skein.exists_isNormalCurve_curveClass_eq_of_pantsPattern`: the move of one twist across a
  curve of a pants pattern.
* `Skein.curveClass_image_val_eq_of_cone`: the class is determined by the numbers of points on
  the curves and the sums of the twists.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace

noncomputable section

namespace Surface.IdealTriangulation

open IdealRealization

/-- **Edge numbers from shifts of the edge ends.**  For an ideal triangulation without boundary
sides, a function `k` of the edges and a function `s` of the sides of the faces, there is a
function of the edges whose value on the edge of every side is the value of `k` plus the values
of `s` on the two sides of the edge. -/
theorem exists_forall_side_eq_add_add {F E : Type*} {S : Type*} [TopologicalSpace S]
    (lam : IdealTriangulation S F E) (hb : ∀ f k, ¬ IsBoundarySide lam.side f k) (k : E → ℤ)
    (s : F × Fin 3 → ℤ) :
    ∃ k' : E → ℤ, ∀ f j, k' (lam.side f j) =
      k (lam.side f j) + s (f, j) + s (partner lam.side f j) := by
  choose g l hgl using lam.side_surjective
  refine ⟨fun e => k e + s (g e, l e) + s (partner lam.side (g e) (l e)), fun f j => ?_⟩
  have key : ∀ r : F × Fin 3, lam.side r.1 r.2 = lam.side f j →
      s r + s (partner lam.side r.1 r.2) = s (f, j) + s (partner lam.side f j) := by
    intro r hr
    by_cases h : r = (f, j)
    · subst h
      rfl
    · have h1 : r = partner lam.side f j := eq_partner lam.sideLeTwo h hr
      rw [h1, partner_partner lam.sideLeTwo hb]
      ring
  have h2 := key (g (lam.side f j), l (lam.side f j)) (hgl _)
  dsimp only at h2 ⊢
  linarith

end Surface.IdealTriangulation

namespace Surface

open IdealRealization Sum

namespace PantsPattern

variable {P Γ : Type*} {Q : PantsPattern P Γ} {p p' : P} {j j' : Fin 3}

/-- The inverse of the corner permutation shifts the ten corners at a vertex backwards. -/
theorem cornerPerm_inv_vertexCorner (hc : Q.colour p' = !Q.colour p)
    (h : Q.curve p' j' = Q.curve p j) (i : ZMod 10) :
    (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)⁻¹ (Q.vertexCorner p j p' j' i) =
      Q.vertexCorner p j p' j' (i - 1) := by
  rw [Equiv.Perm.inv_eq_iff_eq, cornerPerm_vertexCorner hc h, sub_add_cancel]

/-- The apex of the hole triangle at a port does not lie on the curve at this port. -/
theorem vert_inr_zero_ne (Q : PantsPattern P Γ) (p : P) (j : Fin 3) :
    Q.vert (p, inr j) 0 ≠ Q.curve p j := fun e =>
  ne_add_one_fin_three j (Q.curve_injective rfl e).2.symm

/-- **The corners of the closed run at a port.**  The closed run at the port `j` of the pair of
pants `p`, beside the curve at this port, consists of the corner of the front or back triangle
with the label of the colour of `p`, the apex of the hole triangle `j - 1` and the corner of the
other one of the front and back triangles; its curve cuts off the apex of the hole triangle
`j` as well. -/
theorem closedRunCorners_vertexCorner_one [DecidableEq P] (hc : Q.colour p' = !Q.colour p)
    (h : Q.curve p' j' = Q.curve p j) (g : P × (Bool ⊕ Fin 3)) (k : Fin 3) :
    closedRunCorners (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)
        (Q.vertexCorner p j p' j' 1) 3 g k =
      if (g, k) = ((p, inl (Q.colour p)), j) ∨ (g, k) = ((p, inr (j - 1)), 0) ∨
        (g, k) = ((p, inl (!Q.colour p)), -j) ∨ (g, k) = ((p, inr j), 0) then 1 else 0 := by
  have e0 : (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side ^ 0)
      (Q.vertexCorner p j p' j' 1) = ((p, inl (Q.colour p)), j) :=
    cornerPerm_pow_vertexCorner hc h 0 1
  have e1 : (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side ^ 1)
      (Q.vertexCorner p j p' j' 1) = ((p, inr (j - 1)), 0) :=
    cornerPerm_pow_vertexCorner hc h 1 1
  have e2 : (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side ^ 2)
      (Q.vertexCorner p j p' j' 1) = ((p, inl (!Q.colour p)), -j) :=
    cornerPerm_pow_vertexCorner hc h 2 1
  have ei : (((cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)⁻¹
      (Q.vertexCorner p j p' j' 1)).1,
      ((cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)⁻¹
        (Q.vertexCorner p j p' j' 1)).2 + 2) = ((p, inr j), 0) := by
    rw [cornerPerm_inv_vertexCorner hc h,
      show Q.vertexCorner p j p' j' (1 - 1) = ((p, inr j), 1) from rfl]
    rfl
  have key : ((∃ i < 3, (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side ^ i)
      (Q.vertexCorner p j p' j' 1) = (g, k)) ∨ (g, k) = ((p, inr j), 0)) ↔
      ((g, k) = ((p, inl (Q.colour p)), j) ∨ (g, k) = ((p, inr (j - 1)), 0) ∨
        (g, k) = ((p, inl (!Q.colour p)), -j) ∨ (g, k) = ((p, inr j), 0)) := by
    constructor
    · rintro (⟨n, hn, e⟩ | e)
      · interval_cases n
        · exact Or.inl (e.symm.trans e0)
        · exact Or.inr (Or.inl (e.symm.trans e1))
        · exact Or.inr (Or.inr (Or.inl (e.symm.trans e2)))
      · exact Or.inr (Or.inr (Or.inr e))
    · rintro (e | e | e | e)
      · exact Or.inl ⟨0, by norm_num, e0.trans e.symm⟩
      · exact Or.inl ⟨1, by norm_num, e1.trans e.symm⟩
      · exact Or.inl ⟨2, by norm_num, e2.trans e.symm⟩
      · exact Or.inr e
  unfold closedRunCorners
  rw [ei]
  by_cases hB : (g, k) = ((p, inl (Q.colour p)), j) ∨ (g, k) = ((p, inr (j - 1)), 0) ∨
      (g, k) = ((p, inl (!Q.colour p)), -j) ∨ (g, k) = ((p, inr j), 0)
  · rw [if_pos hB, if_pos (key.2 hB)]
  · rw [if_neg hB, if_neg (mt key.1 hB)]

/-- The shifts of the slide, across the vertex on a curve, of the run of the first four corners
of a pair of pants after the loop. -/
theorem slideShift_vertexCorner_one [DecidableEq P] [DecidableEq Γ]
    (hc : Q.colour p' = !Q.colour p) (h : Q.curve p' j' = Q.curve p j)
    (r : (P × (Bool ⊕ Fin 3)) × Fin 3) :
    slideShift (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)
        (Q.vertexCorner p j p' j' 1) 4 r =
      if r = Q.vertexCorner p j p' j' 1 ∨ r = Q.vertexCorner p j p' j' 2 ∨
        r = Q.vertexCorner p j p' j' 3 ∨ r = Q.vertexCorner p j p' j' 4 ∨
        r = Q.vertexCorner p j p' j' 5 then -1
      else if Q.vert r.1 r.2 = Q.curve p j then 1 else 0 := by
  have e0 : (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side ^ 0)
      (Q.vertexCorner p j p' j' 1) = Q.vertexCorner p j p' j' 1 :=
    cornerPerm_pow_vertexCorner hc h 0 1
  have e1 : (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side ^ 1)
      (Q.vertexCorner p j p' j' 1) = Q.vertexCorner p j p' j' 2 :=
    cornerPerm_pow_vertexCorner hc h 1 1
  have e2 : (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side ^ 2)
      (Q.vertexCorner p j p' j' 1) = Q.vertexCorner p j p' j' 3 :=
    cornerPerm_pow_vertexCorner hc h 2 1
  have e3 : (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side ^ 3)
      (Q.vertexCorner p j p' j' 1) = Q.vertexCorner p j p' j' 4 :=
    cornerPerm_pow_vertexCorner hc h 3 1
  have e4 : (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side ^ 4)
      (Q.vertexCorner p j p' j' 1) = Q.vertexCorner p j p' j' 5 :=
    cornerPerm_pow_vertexCorner hc h 4 1
  have key1 : (∃ i ≤ 4, (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side ^ i)
      (Q.vertexCorner p j p' j' 1) = r) ↔
      (r = Q.vertexCorner p j p' j' 1 ∨ r = Q.vertexCorner p j p' j' 2 ∨
        r = Q.vertexCorner p j p' j' 3 ∨ r = Q.vertexCorner p j p' j' 4 ∨
        r = Q.vertexCorner p j p' j' 5) := by
    constructor
    · rintro ⟨n, hn, e⟩
      interval_cases n
      · exact Or.inl (e.symm.trans e0)
      · exact Or.inr (Or.inl (e.symm.trans e1))
      · exact Or.inr (Or.inr (Or.inl (e.symm.trans e2)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (e.symm.trans e3))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (e.symm.trans e4))))
    · rintro (e | e | e | e | e)
      · exact ⟨0, by norm_num, e0.trans e.symm⟩
      · exact ⟨1, by norm_num, e1.trans e.symm⟩
      · exact ⟨2, by norm_num, e2.trans e.symm⟩
      · exact ⟨3, by norm_num, e3.trans e.symm⟩
      · exact ⟨4, by norm_num, e4.trans e.symm⟩
  have key2 : (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side).SameCycle
      (Q.vertexCorner p j p' j' 1) r ↔ Q.vert r.1 r.2 = Q.curve p j := by
    rw [Q.sameCycle_cornerPerm_iff, vert_vertexCorner h, eq_comm]
  unfold slideShift
  by_cases hB1 : r = Q.vertexCorner p j p' j' 1 ∨ r = Q.vertexCorner p j p' j' 2 ∨
      r = Q.vertexCorner p j p' j' 3 ∨ r = Q.vertexCorner p j p' j' 4 ∨
      r = Q.vertexCorner p j p' j' 5
  · rw [if_pos hB1, if_pos (key1.2 hB1)]
  · rw [if_neg hB1, if_neg (mt key1.1 hB1)]
    by_cases hB2 : Q.vert r.1 r.2 = Q.curve p j
    · rw [if_pos hB2, if_pos (key2.2 hB2)]
    · rw [if_neg hB2, if_neg (mt key2.1 hB2)]

/-- The jumps of the slide of `Surface.PantsPattern.slideShift_vertexCorner_one`: at the corners
of the two hole triangles at the start of the loop. -/
theorem slideJump_vertexCorner_one [DecidableEq P] (hc : Q.colour p' = !Q.colour p)
    (h : Q.curve p' j' = Q.curve p j) (r : (P × (Bool ⊕ Fin 3)) × Fin 3) :
    slideJump (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)
        (Q.vertexCorner p j p' j' 1) 4 r =
      if r = ((p', inr j'), 1) then 1 else if r = ((p, inr j), 1) then -1 else 0 := by
  have e4 : (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side ^ 4)
      (Q.vertexCorner p j p' j' 1) = ((p', inr j'), 1) :=
    cornerPerm_pow_vertexCorner hc h 4 1
  have ei : (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)⁻¹
      (Q.vertexCorner p j p' j' 1) = ((p, inr j), 1) :=
    cornerPerm_inv_vertexCorner hc h 1
  unfold slideJump
  rw [e4, ei]
  split_ifs <;> rfl

/-- **The two closed runs at a vertex and the slide.**  At the vertex on a curve of a pants
pattern, the corner numbers of the closed run in the second pair of pants minus those of the
closed run in the first pair of pants are the changes of the corner numbers under the slide of
the run of the first four corners of the first pair of pants after the loop: the shift of the
edge end at which the corner starts, corrected by the jumps at the three corners of its
triangle. -/
theorem closedRunCorners_sub_closedRunCorners (hc : Q.colour p' = !Q.colour p)
    (h : Q.curve p' j' = Q.curve p j) (r : (P × (Bool ⊕ Fin 3)) × Fin 3) :
    ((closedRunCorners (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)
        (Q.vertexCorner p j p' j' 6) 3 r.1 r.2 : ℕ) : ℤ) -
        closedRunCorners (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)
          (Q.vertexCorner p j p' j' 1) 3 r.1 r.2 =
      slideShift (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)
          (Q.vertexCorner p j p' j' 1) 4 r +
        slideJump (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)
          (Q.vertexCorner p j p' j' 1) 4 r +
        slideJump (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)
          (Q.vertexCorner p j p' j' 1) 4 (r.1, r.2 + 1) -
        slideJump (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)
          (Q.vertexCorner p j p' j' 1) 4 (r.1, r.2 + 2) := by
  classical
  have hc' : Q.colour p = !Q.colour p' := by rw [hc, Bool.not_not]
  have hpp : p' ≠ p := by
    rintro rfl
    cases hq : Q.colour p' <;> simp [hq] at hc
  have e6 : closedRunCorners (cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side)
      (Q.vertexCorner p j p' j' 6) 3 r.1 r.2 = _ :=
    closedRunCorners_vertexCorner_one hc' h.symm r.1 r.2
  rw [e6, closedRunCorners_vertexCorner_one hc h, slideShift_vertexCorner_one hc h,
    slideJump_vertexCorner_one hc h, slideJump_vertexCorner_one hc h,
    slideJump_vertexCorner_one hc h]
  -- the corners one and two steps before a corner of a hole triangle at the start of the loop
  have t1 : ∀ k : Fin 3, k + 1 = 1 ↔ k = 0 := by decide
  have t2 : ∀ k : Fin 3, k + 2 = 1 ↔ k = 2 := by decide
  have s1 : ∀ (g g₀ : P × (Bool ⊕ Fin 3)) (k : Fin 3), (g, k + 1) = (g₀, 1) ↔ (g, k) = (g₀, 0) :=
    fun g g₀ k => ⟨fun e => Prod.ext (Prod.mk.inj e).1 ((t1 k).1 (Prod.mk.inj e).2),
      fun e => Prod.ext (Prod.mk.inj e).1 ((t1 k).2 (Prod.mk.inj e).2)⟩
  have s2 : ∀ (g g₀ : P × (Bool ⊕ Fin 3)) (k : Fin 3), (g, k + 2) = (g₀, 1) ↔ (g, k) = (g₀, 2) :=
    fun g g₀ k => ⟨fun e => Prod.ext (Prod.mk.inj e).1 ((t2 k).1 (Prod.mk.inj e).2),
      fun e => Prod.ext (Prod.mk.inj e).1 ((t2 k).2 (Prod.mk.inj e).2)⟩
  by_cases hr : Q.vert r.1 r.2 = Q.curve p j
  · -- a corner at the vertex
    obtain ⟨i, rfl⟩ : ∃ i, Q.vertexCorner p j p' j' i = r := by
      obtain ⟨n, hn⟩ := Q.sameCycle_cornerPerm_iff.2 ((vert_vertexCorner h 0).trans hr.symm)
      exact ⟨0 + n, by rw [← hn, cornerPerm_zpow_vertexCorner hc h]⟩
    have b : ∀ i i' : ZMod 10, Q.vertexCorner p j p' j' i = Q.vertexCorner p j p' j' i' ↔
        i = i' := fun i i' => (vertexCorner_injective hc j j').eq_iff
    have a1 : ∀ i : ZMod 10, ((Q.vertexCorner p j p' j' i).1, (Q.vertexCorner p j p' j' i).2) =
        ((p, inl (Q.colour p)), j) ↔ i = 1 := fun i => b i 1
    have a2 : ∀ i : ZMod 10, ((Q.vertexCorner p j p' j' i).1, (Q.vertexCorner p j p' j' i).2) =
        ((p, inr (j - 1)), 0) ↔ i = 2 := fun i => b i 2
    have a3 : ∀ i : ZMod 10, ((Q.vertexCorner p j p' j' i).1, (Q.vertexCorner p j p' j' i).2) =
        ((p, inl (!Q.colour p)), -j) ↔ i = 3 := fun i => b i 3
    have a4 : ∀ i : ZMod 10, ((Q.vertexCorner p j p' j' i).1, (Q.vertexCorner p j p' j' i).2) =
        ((p, inr j), 2) ↔ i = 4 := fun i => b i 4
    have a6 : ∀ i : ZMod 10, ((Q.vertexCorner p j p' j' i).1, (Q.vertexCorner p j p' j' i).2) =
        ((p', inl (Q.colour p')), j') ↔ i = 6 := fun i => b i 6
    have a7 : ∀ i : ZMod 10, ((Q.vertexCorner p j p' j' i).1, (Q.vertexCorner p j p' j' i).2) =
        ((p', inr (j' - 1)), 0) ↔ i = 7 := fun i => b i 7
    have a8 : ∀ i : ZMod 10, ((Q.vertexCorner p j p' j' i).1, (Q.vertexCorner p j p' j' i).2) =
        ((p', inl (!Q.colour p')), -j') ↔ i = 8 := fun i => b i 8
    have a9 : ∀ i : ZMod 10, ((Q.vertexCorner p j p' j' i).1, (Q.vertexCorner p j p' j' i).2) =
        ((p', inr j'), 2) ↔ i = 9 := fun i => b i 9
    have a0' : ∀ i : ZMod 10, Q.vertexCorner p j p' j' i = ((p, inr j), 1) ↔ i = 0 :=
      fun i => b i 0
    have a5' : ∀ i : ZMod 10, Q.vertexCorner p j p' j' i = ((p', inr j'), 1) ↔ i = 5 :=
      fun i => b i 5
    have aD : ∀ i : ZMod 10, ((Q.vertexCorner p j p' j' i).1, (Q.vertexCorner p j p' j' i).2) =
        ((p, inr j), 0) ↔ False := fun i => iff_false_intro fun e => by
      have h1 := vert_vertexCorner h i
      rw [show Q.vertexCorner p j p' j' i = ((p, inr j), 0) from e] at h1
      exact Q.vert_inr_zero_ne p j h1
    have aD' : ∀ i : ZMod 10, ((Q.vertexCorner p j p' j' i).1, (Q.vertexCorner p j p' j' i).2) =
        ((p', inr j'), 0) ↔ False := fun i => iff_false_intro fun e => by
      have h1 := vert_vertexCorner h i
      rw [show Q.vertexCorner p j p' j' i = ((p', inr j'), 0) from e] at h1
      exact Q.vert_inr_zero_ne p' j' (h1.trans h.symm)
    have aV : ∀ i : ZMod 10, Q.vert (Q.vertexCorner p j p' j' i).1
        (Q.vertexCorner p j p' j' i).2 = Q.curve p j ↔ True :=
      fun i => iff_true_intro (vert_vertexCorner h i)
    simp only [s1, s2, b, a1, a2, a3, a4, a6, a7, a8, a9, a0', a5', aD, aD', aV]
    clear e6 hr
    revert i
    decide
  · -- a corner at another vertex
    have nv : ∀ i, r ≠ Q.vertexCorner p j p' j' i := fun i e =>
      hr (by rw [e]; exact vert_vertexCorner h i)
    have n1 : (r.1, r.2) = ((p, inl (Q.colour p)), j) ↔ False := iff_false_intro (nv 1)
    have n2 : (r.1, r.2) = ((p, inr (j - 1)), 0) ↔ False := iff_false_intro (nv 2)
    have n3 : (r.1, r.2) = ((p, inl (!Q.colour p)), -j) ↔ False := iff_false_intro (nv 3)
    have n4 : (r.1, r.2) = ((p, inr j), 2) ↔ False := iff_false_intro (nv 4)
    have n6 : (r.1, r.2) = ((p', inl (Q.colour p')), j') ↔ False := iff_false_intro (nv 6)
    have n7 : (r.1, r.2) = ((p', inr (j' - 1)), 0) ↔ False := iff_false_intro (nv 7)
    have n8 : (r.1, r.2) = ((p', inl (!Q.colour p')), -j') ↔ False := iff_false_intro (nv 8)
    have n9 : (r.1, r.2) = ((p', inr j'), 2) ↔ False := iff_false_intro (nv 9)
    have n0' : r = ((p, inr j), 1) ↔ False := iff_false_intro (nv 0)
    have n5' : r = ((p', inr j'), 1) ↔ False := iff_false_intro (nv 5)
    have nb : ∀ i, r = Q.vertexCorner p j p' j' i ↔ False := fun i => iff_false_intro (nv i)
    simp only [s1, s2, nb, n1, n2, n3, n4, n6, n7, n8, n9, n0', n5', hr, false_or, if_false]
    by_cases h1 : (r.1, r.2) = ((p', inr j'), 0)
    · have h2 : ¬ (r.1, r.2) = ((p, inr j), 0) := fun h2 =>
        hpp (congrArg (fun c : (P × (Bool ⊕ Fin 3)) × Fin 3 => c.1.1) (h1.symm.trans h2))
      simp only [if_pos h1, if_neg h2]
      norm_num
    · by_cases h2 : (r.1, r.2) = ((p, inr j), 0)
      · simp only [if_neg h1, if_pos h2]
        norm_num
      · simp only [if_neg h1, if_neg h2]
        norm_num

/-! ### Corner numbers without arcs at the start of the loops -/

section Cone

variable {k k' : Γ ⊕ P × Fin 3 × Bool → ℤ} {x x' : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}

/-- The number of points on an arc with the label of the colour of its pair of pants, from the
corner numbers of the front or back triangle with this label. -/
theorem edgeNumber_inr_colour (hx : ∀ f i, k (Q.side f i) = x f i + x f (i + 1)) (q : P)
    (i : Fin 3) :
    k (inr (q, i, Q.colour q)) = x (q, inl (Q.colour q)) i + x (q, inl (Q.colour q)) (i + 1) := by
  have h1 := hx (q, inl (Q.colour q)) i
  have e : Q.side (q, inl (Q.colour q)) i = inr (q, i, Q.colour q) := by
    simp [side]
  rwa [e] at h1

/-- If no arc cuts off the corners of the hole triangles at the start of the loops, the number
of points on an arc with the other label is the number of points on the curve at its first
port plus the number of points on the arc with the label of the colour between the same
ports. -/
theorem edgeNumber_inr_not_colour (hx : ∀ f i, k (Q.side f i) = x f i + x f (i + 1))
    (hcone : ∀ q i, x (q, inr i) 1 = 0) (q : P) (i : Fin 3) :
    k (inr (q, i, !Q.colour q)) = k (inl (Q.curve q i)) + k (inr (q, i, Q.colour q)) := by
  have h0 : k (inr (q, i, Q.colour q)) = x (q, inr i) 0 + x (q, inr i) 1 := hx (q, inr i) 0
  have h1 : k (inl (Q.curve q i)) = x (q, inr i) 1 + x (q, inr i) 2 := hx (q, inr i) 1
  have h2 : k (inr (q, i, !Q.colour q)) = x (q, inr i) 2 + x (q, inr i) 0 := hx (q, inr i) 2
  rw [hcone] at h0 h1
  push_cast at h0 h1
  linarith

/-- If no arc cuts off the corners of the hole triangles at the start of the loops, the corner
number of the triangle with the other label at a port is the corner number of the triangle
with the label of the colour at this port plus half the number of points on the curve at this
port plus that on the curve before minus that on the curve after it. -/
theorem two_mul_cornerNumber_not_colour (hx : ∀ f i, k (Q.side f i) = x f i + x f (i + 1))
    (hcone : ∀ q i, x (q, inr i) 1 = 0) (q : P) (i : Fin 3) :
    2 * (x (q, inl (!Q.colour q)) (-i) : ℤ) + k (inl (Q.curve q (i + 1))) =
      2 * x (q, inl (Q.colour q)) i + k (inl (Q.curve q i)) + k (inl (Q.curve q (i - 1))) := by
  have e : ∀ l : Fin 3, Q.side (q, inl (!Q.colour q)) l = inr (q, Fin.rev l, !Q.colour q) :=
    fun l => by simp [side]
  have g0 : k (inr (q, 2, !Q.colour q)) =
      x (q, inl (!Q.colour q)) 0 + x (q, inl (!Q.colour q)) 1 := by
    have := hx (q, inl (!Q.colour q)) 0
    rwa [e] at this
  have g1 : k (inr (q, 1, !Q.colour q)) =
      x (q, inl (!Q.colour q)) 1 + x (q, inl (!Q.colour q)) 2 := by
    have := hx (q, inl (!Q.colour q)) 1
    rwa [e] at this
  have g2 : k (inr (q, 0, !Q.colour q)) =
      x (q, inl (!Q.colour q)) 2 + x (q, inl (!Q.colour q)) 0 := by
    have := hx (q, inl (!Q.colour q)) 2
    rwa [e] at this
  have a0 := edgeNumber_inr_not_colour hx hcone q 0
  have a1 := edgeNumber_inr_not_colour hx hcone q 1
  have a2 := edgeNumber_inr_not_colour hx hcone q 2
  have b0 : k (inr (q, 0, Q.colour q)) =
      x (q, inl (Q.colour q)) 0 + x (q, inl (Q.colour q)) 1 := edgeNumber_inr_colour hx q 0
  have b1 : k (inr (q, 1, Q.colour q)) =
      x (q, inl (Q.colour q)) 1 + x (q, inl (Q.colour q)) 2 := edgeNumber_inr_colour hx q 1
  have b2 : k (inr (q, 2, Q.colour q)) =
      x (q, inl (Q.colour q)) 2 + x (q, inl (Q.colour q)) 0 := edgeNumber_inr_colour hx q 2
  have c0 : 2 * (x (q, inl (!Q.colour q)) 0 : ℤ) + k (inl (Q.curve q 1)) =
      2 * x (q, inl (Q.colour q)) 0 + k (inl (Q.curve q 0)) + k (inl (Q.curve q 2)) := by
    linarith
  have c1 : 2 * (x (q, inl (!Q.colour q)) 2 : ℤ) + k (inl (Q.curve q 2)) =
      2 * x (q, inl (Q.colour q)) 1 + k (inl (Q.curve q 1)) + k (inl (Q.curve q 0)) := by
    linarith
  have c2 : 2 * (x (q, inl (!Q.colour q)) 1 : ℤ) + k (inl (Q.curve q 0)) =
      2 * x (q, inl (Q.colour q)) 2 + k (inl (Q.curve q 2)) + k (inl (Q.curve q 1)) := by
    linarith
  exact match i with
    | 0 => c0
    | 1 => c1
    | 2 => c2

/-- **Corner numbers without arcs at the start of the loops are given by the curves and the
twists.**  Two systems of corner numbers of a pants pattern without arcs at the corners of the
hole triangles at the start of the loops, with the same numbers of points on the curves and the
same corner numbers of the triangles with the label of the colour of their pair of pants, have
the same numbers of points on all edges. -/
theorem edgeNumbers_eq_of_cone (hx : ∀ f i, k (Q.side f i) = x f i + x f (i + 1))
    (hx' : ∀ f i, k' (Q.side f i) = x' f i + x' f (i + 1)) (hcone : ∀ q i, x (q, inr i) 1 = 0)
    (hcone' : ∀ q i, x' (q, inr i) 1 = 0) (hn : ∀ c, k (inl c) = k' (inl c))
    (hτ : ∀ q i, x (q, inl (Q.colour q)) i = x' (q, inl (Q.colour q)) i) : k = k' := by
  funext e
  rcases e with c | ⟨q, i, b⟩
  · exact hn c
  · have h1 : k (inr (q, i, Q.colour q)) = k' (inr (q, i, Q.colour q)) := by
      rw [edgeNumber_inr_colour hx, edgeNumber_inr_colour hx', hτ, hτ]
    by_cases hb : b = Q.colour q
    · rw [hb, h1]
    · have hb' : b = !Q.colour q := by
        cases b <;> cases hq : Q.colour q <;> simp_all
      rw [hb', edgeNumber_inr_not_colour hx hcone, edgeNumber_inr_not_colour hx' hcone', hn, h1]

end Cone

end PantsPattern

end Surface

namespace Skein

open Surface Surface.IdealRealization Surface.IdealTriangulation

variable {F E : Type*} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]

/-- **A closed curve beside a loop edge, moved to the other side.**  Let `T` be a triangulation
of the oriented surface `S` by closed triangles and `lam` its restriction to the complement `U`
of the vertices, a smooth ideal triangulation.  Let `C` and `C'` be subsets of `U` in normal
position, with corner numbers `x` and `x'`, which carry closed runs at the corners `q` and `q'`
(`Surface.IdealTriangulation.IsNormalCurve.exists_closedRun`), beside the two sides of one loop
edge, and whose numbers of points on the edges agree apart from the two closed curves of the
runs.  Then `C` and `C'` have the same class in the skein algebra of `S`: the two closed curves
are freely homotopic in `S` to the loop edge, and the other curves correspond. -/
theorem curveClass_image_val_eq_of_closedRun (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*)
    [CommRing R] (A : Rˣ) {V : Set S} {T : PuncturedIdealTriangulation S V F E} {U : Opens S}
    {lam : IdealTriangulation U F E} (hT : IsSmoothClosedTriangulation o T lam)
    (hb : ∀ f k, ¬ IsBoundarySide lam.side f k) {C C' : Set U} {k k' : E → ℤ}
    {x x' : F → Fin 3 → ℕ} (hC : lam.IsNormalCurve C k) (hC' : lam.IsNormalCurve C' k')
    (hx : ∀ f j, k (lam.side f j) = x f j + x f (j + 1))
    (hx' : ∀ f j, k' (lam.side f j) = x' f j + x' f (j + 1)) {q q' : F × Fin 3} {m m' : ℕ}
    (hm : 0 < m) (hm' : 0 < m')
    (hpos : ∀ i < m, 0 < x ((cornerPerm lam.sideLeTwo hb ^ i) q).1
      ((cornerPerm lam.sideLeTwo hb ^ i) q).2)
    (hleft : x ((cornerPerm lam.sideLeTwo hb)⁻¹ q).1 ((cornerPerm lam.sideLeTwo hb)⁻¹ q).2 = 0)
    (hright : x ((cornerPerm lam.sideLeTwo hb)⁻¹ q).1
      (((cornerPerm lam.sideLeTwo hb)⁻¹ q).2 + 1) = 0)
    (hclose : (cornerPerm lam.sideLeTwo hb ^ m) q =
      (((cornerPerm lam.sideLeTwo hb)⁻¹ q).1, ((cornerPerm lam.sideLeTwo hb)⁻¹ q).2 + 1))
    (hfar : ¬ (cornerPerm lam.sideLeTwo hb).SameCycle q
      (((cornerPerm lam.sideLeTwo hb)⁻¹ q).1, ((cornerPerm lam.sideLeTwo hb)⁻¹ q).2 + 2))
    (hpos' : ∀ i < m', 0 < x' ((cornerPerm lam.sideLeTwo hb ^ i) q').1
      ((cornerPerm lam.sideLeTwo hb ^ i) q').2)
    (hleft' : x' ((cornerPerm lam.sideLeTwo hb)⁻¹ q').1
      ((cornerPerm lam.sideLeTwo hb)⁻¹ q').2 = 0)
    (hright' : x' ((cornerPerm lam.sideLeTwo hb)⁻¹ q').1
      (((cornerPerm lam.sideLeTwo hb)⁻¹ q').2 + 1) = 0)
    (hclose' : (cornerPerm lam.sideLeTwo hb ^ m') q' =
      (((cornerPerm lam.sideLeTwo hb)⁻¹ q').1, ((cornerPerm lam.sideLeTwo hb)⁻¹ q').2 + 1))
    (hfar' : ¬ (cornerPerm lam.sideLeTwo hb).SameCycle q'
      (((cornerPerm lam.sideLeTwo hb)⁻¹ q').1, ((cornerPerm lam.sideLeTwo hb)⁻¹ q').2 + 2))
    (hne : q ≠ q')
    (hloop : lam.side ((cornerPerm lam.sideLeTwo hb)⁻¹ q).1 ((cornerPerm lam.sideLeTwo hb)⁻¹ q).2 =
      lam.side ((cornerPerm lam.sideLeTwo hb)⁻¹ q').1 ((cornerPerm lam.sideLeTwo hb)⁻¹ q').2)
    (hk : ∀ f j, k' (lam.side f j) -
        (closedRunCorners (cornerPerm lam.sideLeTwo hb) q' m' f j +
          closedRunCorners (cornerPerm lam.sideLeTwo hb) q' m' f (j + 1) : ℕ) =
      k (lam.side f j) - (closedRunCorners (cornerPerm lam.sideLeTwo hb) q m f j +
          closedRunCorners (cornerPerm lam.sideLeTwo hb) q m f (j + 1) : ℕ)) :
    curveClass o R A (Subtype.val '' C : Set S) = curveClass o R A (Subtype.val '' C') := by
  obtain ⟨n, γ, i₀, ε, t, f, a, b, y, k₀, hγ, rfl, hε, hcut, hfa, hb1, hb2, hk₀, -, hrest⟩ :=
    hC.exists_closedRun hT.isSmooth hb hx hm hpos hleft hright hclose hfar
  obtain ⟨n', γ', i₀', ε', t', f', a', b', y', k₀', hγ', rfl, hε', hcut', hfa', hb1', hb2',
    hk₀', -, hrest'⟩ :=
    hC'.exists_closedRun hT.isSmooth hb hx' hm' hpos' hleft' hright' hclose' hfar'
  -- the other curves of the two systems correspond
  have hρ : lam.IsNormalSystem fun j => γ (i₀.succAbove j) :=
    hγ.comp_injective Fin.succAbove_right_injective
  have hρ' : lam.IsNormalSystem fun j => γ' (i₀'.succAbove j) :=
    hγ'.comp_injective Fin.succAbove_right_injective
  obtain ⟨-, -, -, -, hr⟩ := hrest
  obtain ⟨-, -, -, -, hr'⟩ := hrest'
  have hkk : ∀ e, ((⋃ j, range (γ (i₀.succAbove j))) ∩ lam.edgeSet e).ncard =
      ((⋃ j, range (γ' (i₀'.succAbove j))) ∩ lam.edgeSet e).ncard := fun e => by
    obtain ⟨g, j, rfl⟩ := lam.side_surjective e
    have h1 := hr (lam.side g j)
    have h2 := hr' (lam.side g j)
    have h3 := hk g j
    dsimp only at h1 h2
    rw [hk₀ g j] at h1
    rw [hk₀' g j] at h2
    push_cast at h3
    have h4 : (((⋃ j', range (γ (i₀.succAbove j'))) ∩ lam.edgeSet (lam.side g j)).ncard : ℤ) =
        ((⋃ j', range (γ' (i₀'.succAbove j'))) ∩ lam.edgeSet (lam.side g j)).ncard := by
      rw [← h1, ← h2]
      linarith
    exact_mod_cast h4
  obtain ⟨τ, ε₁, hε₁, hH⟩ := hρ.exists_equiv_loopHomotopic hT.isSmooth hρ' hkk
  -- the two closed curves of the runs are freely homotopic in the closed surface
  have hc : ∀ i : ℕ, 0 < i → i < m + 1 → b ((m : ℤ) + i) = a ((m : ℤ) + i) + 2 := by
    intro i h0 hi
    have e1 : ((m : ℤ) + i) = ((i - 1 : ℕ) : ℤ) + 1 * ((m + 1 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub h0]
      ring
    rw [e1, hcut.b_add_mul, hcut.a_add_mul]
    exact hb1 (i - 1) (by omega)
  have hc' : ∀ i : ℕ, 0 < i → i < m' + 1 → b' ((m' : ℤ) + i) = a' ((m' : ℤ) + i) + 2 := by
    intro i h0 hi
    have e1 : ((m' : ℤ) + i) = ((i - 1 : ℕ) : ℤ) + 1 * ((m' + 1 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub h0]
      ring
    rw [e1, hcut'.b_add_mul, hcut'.a_add_mul]
    exact hb1' (i - 1) (by omega)
  have hq : (f m, a m) = (((cornerPerm lam.sideLeTwo hb)⁻¹ q).1,
      ((cornerPerm lam.sideLeTwo hb)⁻¹ q).2 + 1) := (hfa m le_rfl).trans hclose
  have hq' : (f' m', a' m') = (((cornerPerm lam.sideLeTwo hb)⁻¹ q').1,
      ((cornerPerm lam.sideLeTwo hb)⁻¹ q').2 + 1) := (hfa' m' le_rfl).trans hclose'
  have hfm : f m = ((cornerPerm lam.sideLeTwo hb)⁻¹ q).1 := congrArg Prod.fst hq
  have ham : a m + 2 = ((cornerPerm lam.sideLeTwo hb)⁻¹ q).2 := by
    have h1 : a m = ((cornerPerm lam.sideLeTwo hb)⁻¹ q).2 + 1 := congrArg Prod.snd hq
    rw [h1, add_one_add_two]
  have hfm' : f' m' = ((cornerPerm lam.sideLeTwo hb)⁻¹ q').1 := congrArg Prod.fst hq'
  have ham' : a' m' + 2 = ((cornerPerm lam.sideLeTwo hb)⁻¹ q').2 := by
    have h1 : a' m' = ((cornerPerm lam.sideLeTwo hb)⁻¹ q').2 + 1 := congrArg Prod.snd hq'
    rw [h1, add_one_add_two]
  have hδ := hcut.loopHomotopic_neg_of_side_eq (ι := Subtype.val) hT.side_eq hT.faceMap_eq hcut'
    (j₀ := m) (j₀' := m') hb2 hc hb2' hc'
    (by
      rw [hfm, ham, hfm', ham']
      exact fun h => hne ((cornerPerm lam.sideLeTwo hb)⁻¹.injective h))
    (by
      rw [hfm, ham, hfm', ham', ← hT.side_eq]
      exact hloop)
  -- the closed curves of the runs, with the parameters of the system
  have hδ' : LoopHomotopic (fun s => (γ i₀ s : S)) fun s => (γ' i₀' (-(ε' * ε) * s) : S) := by
    have h1 := hδ.comp_mul hε
    have h2 : (fun s => (γ i₀ (ε * (ε * s)) : S)) = fun s => (γ i₀ s : S) := by
      funext s
      rcases hε with rfl | rfl <;> simp
    have h3 : (fun s => (γ' i₀' (ε' * -(ε * s)) : S)) =
        fun s => (γ' i₀' (-(ε' * ε) * s) : S) := by
      funext s
      congr 2
      ring
    rwa [h2, h3] at h1
  have hεε : -(ε' * ε) = 1 ∨ -(ε' * ε) = -1 := by
    rcases hε with rfl | rfl <;> rcases hε' with rfl | rfl <;> norm_num
  -- the correspondence of all curves
  obtain ⟨τ', hτ0, hτs⟩ : ∃ τ' : Fin (n + 1) ≃ Fin (n' + 1), τ' i₀ = i₀' ∧
      ∀ j, τ' (i₀.succAbove j) = i₀'.succAbove (τ j) :=
    ⟨(finSuccEquiv' i₀).trans ((Equiv.optionCongr τ).trans (finSuccEquiv' i₀').symm),
      by simp, fun j => by simp⟩
  obtain ⟨ε₂, hε0, hεs⟩ : ∃ ε₂ : Fin (n + 1) → ℝ, ε₂ i₀ = -(ε' * ε) ∧
      ∀ j, ε₂ (i₀.succAbove j) = ε₁ j :=
    ⟨Fin.insertNth (α := fun _ => ℝ) i₀ (-(ε' * ε)) ε₁, Fin.insertNth_apply_same _ _ _,
      fun j => Fin.insertNth_apply_succAbove _ _ _ _⟩
  rw [image_val_iUnion_range, image_val_iUnion_range]
  refine curveClass_iUnion_range_eq_of_equiv_loopHomotopic o R A hγ.toIsCurveSystem.coe_opens
    hγ'.toIsCurveSystem.coe_opens τ' (ε := ε₂) (fun i => ?_) fun i => ?_
  · rcases eq_or_ne i i₀ with rfl | hi
    · rw [hε0]
      exact hεε
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      rw [hεs]
      exact hε₁ j
  · rcases eq_or_ne i i₀ with rfl | hi
    · rw [hε0, hτ0]
      exact hδ'
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      rw [hεs, hτs]
      exact (hH j).comp continuous_subtype_val

/-- **The move of a half run across a vertex with two loop faces.**  Let `T` be a triangulation
of the oriented surface `S` without boundary by closed triangles and `lam` its restriction to
the complement `U` of the vertices, a smooth ideal triangulation.  Let the corners at a vertex
be, in their order around it: the corner `(h, a)`, the `m` corners `q, σ q, …` of a first half
run, the corner `(h, a + 1)` of the same face, the corner `(h', a')`, the `m'` corners
`q', σ q', …` of a second half run, and the corner `(h', a' + 1)`, while the third corners of
`h` and `h'` lie at other vertices; suppose that the corner numbers of the closed runs at `q`
and `q'` differ by the shifts of the slide of the run `q, …, σ^m q`.  Let `C` be in normal
position, with corner numbers `x` which are positive on the first half run and vanish at the
corners `(h, a)` and `(h', a')`.  Then the corner numbers `x` minus those of the closed run at
`q` plus those of the closed run at `q'` are the corner numbers of a subset in normal position
with the same class in the skein algebra of `S`: it is obtained from `C` by the slide of the
run `q, …, σ^m q` across the vertex if an arc of `C` cuts off the corner `(h, a + 1)`, and by
moving a closed curve beside the loop edge to the other side of it otherwise. -/
theorem exists_isNormalCurve_curveClass_eq_of_halfRun [BoundarylessManifold (𝓡∂ 2) S]
    (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R] (A : Rˣ) {V : Set S}
    {T : PuncturedIdealTriangulation S V F E} {U : Opens S} {lam : IdealTriangulation U F E}
    (hT : IsSmoothClosedTriangulation o T lam) (hb : ∀ f k, ¬ IsBoundarySide lam.side f k)
    {C : Set U} {k : E → ℤ} {x : F → Fin 3 → ℕ} (hC : lam.IsNormalCurve C k)
    (hx : ∀ f j, k (lam.side f j) = x f j + x f (j + 1)) {q q' : F × Fin 3} {m m' : ℕ}
    (hm : 0 < m) (hm' : 0 < m')
    (hle : m + 3 ≤ Function.minimalPeriod (cornerPerm lam.sideLeTwo hb) q)
    (hle' : m' + 3 ≤ Function.minimalPeriod (cornerPerm lam.sideLeTwo hb) q')
    (hpos : ∀ i < m, 0 < x ((cornerPerm lam.sideLeTwo hb ^ i) q).1
      ((cornerPerm lam.sideLeTwo hb ^ i) q).2)
    (hleft : x ((cornerPerm lam.sideLeTwo hb)⁻¹ q).1 ((cornerPerm lam.sideLeTwo hb)⁻¹ q).2 = 0)
    (hclose : (cornerPerm lam.sideLeTwo hb ^ m) q =
      (((cornerPerm lam.sideLeTwo hb)⁻¹ q).1, ((cornerPerm lam.sideLeTwo hb)⁻¹ q).2 + 1))
    (hfar : ¬ (cornerPerm lam.sideLeTwo hb).SameCycle q
      (((cornerPerm lam.sideLeTwo hb)⁻¹ q).1, ((cornerPerm lam.sideLeTwo hb)⁻¹ q).2 + 2))
    (hlink : (cornerPerm lam.sideLeTwo hb ^ (m + 1)) q = (cornerPerm lam.sideLeTwo hb)⁻¹ q')
    (hleft' : x ((cornerPerm lam.sideLeTwo hb)⁻¹ q').1
      ((cornerPerm lam.sideLeTwo hb)⁻¹ q').2 = 0)
    (hclose' : (cornerPerm lam.sideLeTwo hb ^ m') q' =
      (((cornerPerm lam.sideLeTwo hb)⁻¹ q').1, ((cornerPerm lam.sideLeTwo hb)⁻¹ q').2 + 1))
    (hfar' : ¬ (cornerPerm lam.sideLeTwo hb).SameCycle q'
      (((cornerPerm lam.sideLeTwo hb)⁻¹ q').1, ((cornerPerm lam.sideLeTwo hb)⁻¹ q').2 + 2))
    (hcrc : ∀ r : F × Fin 3,
      ((closedRunCorners (cornerPerm lam.sideLeTwo hb) q' m' r.1 r.2 : ℕ) : ℤ) -
          closedRunCorners (cornerPerm lam.sideLeTwo hb) q m r.1 r.2 =
        slideShift (cornerPerm lam.sideLeTwo hb) q (m + 1) r +
          slideJump (cornerPerm lam.sideLeTwo hb) q (m + 1) r +
            slideJump (cornerPerm lam.sideLeTwo hb) q (m + 1) (r.1, r.2 + 1) -
              slideJump (cornerPerm lam.sideLeTwo hb) q (m + 1) (r.1, r.2 + 2)) :
    ∃ (C' : Set U) (k' : E → ℤ) (x' : F → Fin 3 → ℕ), lam.IsNormalCurve C' k' ∧
      (∀ f j, k' (lam.side f j) = x' f j + x' f (j + 1)) ∧
      (∀ f j, x' f j + closedRunCorners (cornerPerm lam.sideLeTwo hb) q m f j =
        x f j + closedRunCorners (cornerPerm lam.sideLeTwo hb) q' m' f j) ∧
      curveClass o R A (Subtype.val '' C : Set S) = curveClass o R A (Subtype.val '' C') := by
  classical
  have : BoundarylessManifold (𝓡∂ 2) U :=
    ⟨fun y => (isInteriorPoint_opens_iff y).2 BoundarylessManifold.isInteriorPoint⟩
  set σ := cornerPerm lam.sideLeTwo hb with hσ
  -- an arc cuts off the third corner of the first loop face
  have hq0 : 0 < x q.1 q.2 := by
    have := hpos 0 hm
    rwa [pow_zero] at this
  have hD : 0 < x (σ⁻¹ q).1 ((σ⁻¹ q).2 + 2) := by
    have h1 : partner lam.side (σ⁻¹ q).1 ((σ⁻¹ q).2 + 2) = q :=
      partner_cornerPerm_inv lam.sideLeTwo hb q
    have h2 := (partner_spec (hb (σ⁻¹ q).1 ((σ⁻¹ q).2 + 2))).2
    rw [h1] at h2
    have h3 := hx (σ⁻¹ q).1 ((σ⁻¹ q).2 + 2)
    rw [← h2, hx q.1 q.2, add_two_add_one, hleft] at h3
    have h4 : (x q.1 q.2 : ℤ) + x q.1 (q.2 + 1) = x (σ⁻¹ q).1 ((σ⁻¹ q).2 + 2) + (0 : ℕ) := h3
    push_cast at h4
    omega
  have hcle : ∀ f j, closedRunCorners σ q m f j ≤ x f j := by
    intro f j
    unfold closedRunCorners
    split_ifs with h
    · rcases h with ⟨i, hi, e⟩ | e
      · have := hpos i hi
        rw [e] at this
        exact this
      · have h1 : f = (σ⁻¹ q).1 := congrArg Prod.fst e
        have h2 : j = (σ⁻¹ q).2 + 2 := congrArg Prod.snd e
        rw [h1, h2]
        exact hD
    · exact Nat.zero_le _
  -- the new corner numbers and edge numbers
  obtain ⟨x', hx'⟩ : ∃ x' : F → Fin 3 → ℕ, ∀ f j,
      x' f j + closedRunCorners σ q m f j = x f j + closedRunCorners σ q' m' f j :=
    ⟨fun f j => x f j - closedRunCorners σ q m f j + closedRunCorners σ q' m' f j, fun f j => by
      have := hcle f j
      dsimp only
      omega⟩
  have hx'z : ∀ f j, (x' f j : ℤ) = x f j + (slideShift σ q (m + 1) (f, j) +
      slideJump σ q (m + 1) (f, j) + slideJump σ q (m + 1) (f, j + 1) -
        slideJump σ q (m + 1) (f, j + 2)) := by
    intro f j
    have h1 := hcrc (f, j)
    have h2 : (x' f j : ℤ) + closedRunCorners σ q m f j =
        x f j + closedRunCorners σ q' m' f j := by
      exact_mod_cast hx' f j
    dsimp only at h1
    linarith
  obtain ⟨k', hk'⟩ := lam.exists_forall_side_eq_add_add hb k (slideShift σ q (m + 1))
  have hk'x : ∀ f j, k' (lam.side f j) = x' f j + x' f (j + 1) := by
    intro f j
    have h1 := slideShift_apply (σ := σ) (c := q) (m := m + 1) (by omega) (f, j + 1)
    rw [hσ, cornerPerm_add_one, ← hσ] at h1
    rw [hk' f j, hx f j, hx'z f j, hx'z f (j + 1), add_one_add_one, add_one_add_two, h1]
    ring
  obtain ⟨C', hC'⟩ := exists_isNormalCurve_of_cornerNumbers hT.isSmooth x' hk'x
  refine ⟨C', k', x', hC', hk'x, hx', ?_⟩
  have hσσ : σ (σ⁻¹ q') = q' := σ.apply_symm_apply q'
  by_cases hn : x (σ⁻¹ q).1 ((σ⁻¹ q).2 + 1) = 0
  · -- a closed run: the closed curve beside the loop edge moves to the other side of it
    have hx'q' : ∀ i < m', 0 < x' ((σ ^ i) q').1 ((σ ^ i) q').2 := by
      intro i hi
      have h1 := hx' ((σ ^ i) q').1 ((σ ^ i) q').2
      have h2 : closedRunCorners σ q' m' ((σ ^ i) q').1 ((σ ^ i) q').2 = 1 := by
        unfold closedRunCorners
        exact if_pos (Or.inl ⟨i, hi, rfl⟩)
      have h3 := hcle ((σ ^ i) q').1 ((σ ^ i) q').2
      omega
    have hc0 : closedRunCorners σ q' m' (σ⁻¹ q').1 (σ⁻¹ q').2 = 0 := by
      unfold closedRunCorners
      refine if_neg ?_
      rintro (⟨i, hi, e⟩ | e)
      · have e1 : (σ ^ (i + 1)) q' = (σ ^ 0) q' := by
          rw [pow_succ', Equiv.Perm.mul_apply, e, pow_zero, hσσ, Equiv.Perm.one_apply]
        have := eq_of_pow_apply_eq (by omega) (by omega) e1
        omega
      · exact ne_add_two_fin_three _ (congrArg Prod.snd e)
    have hc1 : closedRunCorners σ q' m' (σ⁻¹ q').1 ((σ⁻¹ q').2 + 1) = 0 := by
      unfold closedRunCorners
      refine if_neg ?_
      rintro (⟨i, hi, e⟩ | e)
      · have := eq_of_pow_apply_eq (by omega) (by omega) (e.trans hclose'.symm)
        omega
      · exact add_one_ne_add_two_fin_three _ (congrArg Prod.snd e)
    have hpart : partner lam.side (σ⁻¹ q).1 (σ⁻¹ q).2 = σ⁻¹ q' := by
      rw [← cornerPerm_add_one lam.sideLeTwo hb, ← hσ, ← hclose, ← hlink, pow_succ' σ m,
        Equiv.Perm.mul_apply]
    have hloop : lam.side (σ⁻¹ q).1 (σ⁻¹ q).2 = lam.side (σ⁻¹ q').1 (σ⁻¹ q').2 := by
      have h1 := (partner_spec (hb (σ⁻¹ q).1 (σ⁻¹ q).2)).2
      rw [hpart] at h1
      exact h1.symm
    have hx1 : x (σ⁻¹ q').1 ((σ⁻¹ q').2 + 1) = 0 := by
      have h1 := hx (σ⁻¹ q).1 (σ⁻¹ q).2
      rw [hloop, hx, hleft, hn, hleft'] at h1
      have h2 : ((0 : ℕ) : ℤ) + x (σ⁻¹ q').1 ((σ⁻¹ q').2 + 1) = ((0 : ℕ) : ℤ) + (0 : ℕ) := h1
      push_cast at h2
      omega
    refine curveClass_image_val_eq_of_closedRun o R A hT hb hC hC' hx hk'x hm hm' hpos hleft hn
      hclose hfar hx'q' ?_ ?_ hclose' hfar' ?_ hloop fun f j => ?_
    · have h1 := hx' (σ⁻¹ q').1 (σ⁻¹ q').2
      rw [hleft', hc0] at h1
      exact Nat.eq_zero_of_add_eq_zero_right h1
    · have h1 := hx' (σ⁻¹ q').1 ((σ⁻¹ q').2 + 1)
      rw [hx1, hc1] at h1
      exact Nat.eq_zero_of_add_eq_zero_right h1
    · intro e
      have e1 : (σ ^ (m + 2)) q = (σ ^ 0) q := by
        rw [pow_succ', Equiv.Perm.mul_apply, hlink, pow_zero, hσσ, Equiv.Perm.one_apply, e]
      have := eq_of_pow_apply_eq (by omega) (by omega) e1
      omega
    · have h1 : (x' f j : ℤ) + closedRunCorners σ q m f j =
          x f j + closedRunCorners σ q' m' f j := by
        exact_mod_cast hx' f j
      have h2 : (x' f (j + 1) : ℤ) + closedRunCorners σ q m f (j + 1) =
          x f (j + 1) + closedRunCorners σ q' m' f (j + 1) := by
        exact_mod_cast hx' f (j + 1)
      rw [hk'x f j, hx f j]
      push_cast
      linarith
  · -- a slide of the run with the corner of the loop face across the vertex
    have hrun : IsSlideRun σ x q (m + 1) := by
      refine ⟨by omega, fun i hi => ?_, hleft, ?_, hD, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
        · exact hpos i h
        · rw [hclose]
          exact Nat.pos_of_ne_zero hn
      · rw [hlink]
        exact hleft'
      · rw [← hclose]
        intro e
        have := eq_of_pow_apply_eq (by omega) (by omega) e
        omega
    exact curveClass_image_val_eq_of_slide o R A hT hb hC hC' hx hrun hk'

/-! ### The pants pattern -/

section Pattern

variable {P Γ : Type*} [BoundarylessManifold (𝓡∂ 2) S]

/-- **Moving one twist across a curve of a pants pattern.**  Let `T` be a triangulation of the
oriented surface `S` without boundary by closed triangles with the side labelling of a pants
pattern `Q`, and `lam` its restriction to the complement `U` of the vertices, a smooth ideal
triangulation.  Let `C` be in normal position, with corner numbers `x` which vanish at the
corners of the hole triangles at the start of the loops, and let a curve lie at the port `j` of
the pair of pants `p` of the colour `false` and at the port `j'` of the pair of pants `p'` of
the colour `true`.  If the corner numbers of the front and back triangles of `p` at the port
`j` are positive, some subset in normal position has the same class in the skein algebra of
`S`, corner numbers which vanish at the same corners, the same numbers of points on the curves,
and the same corner numbers of the front triangles of the pairs of pants of the colour `false`
and of the back triangles of the pairs of pants of the colour `true`, except that the first is
one less at the port `j` of `p` and the second one more at the port `j'` of `p'`. -/
theorem exists_isNormalCurve_curveClass_eq_of_pantsPattern
    (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R] (A : Rˣ) {V : Set S}
    {T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
    {U : Opens S} {lam : IdealTriangulation U (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
    (hT : IsSmoothClosedTriangulation o T lam) {Q : PantsPattern P Γ} (hQ : T.side = Q.side)
    {C : Set U} {k : Γ ⊕ P × Fin 3 × Bool → ℤ} {x : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}
    (hC : lam.IsNormalCurve C k) (hx : ∀ f i, k (lam.side f i) = x f i + x f (i + 1))
    (hcone : ∀ q i, x (q, .inr i) 1 = 0) {p p' : P} {j j' : Fin 3} (hp : Q.colour p = false)
    (hp' : Q.colour p' = true) (h : Q.curve p' j' = Q.curve p j)
    (h1 : 0 < x (p, .inl false) j) (h3 : 0 < x (p, .inl true) (-j)) :
    ∃ (C' : Set U) (k' : Γ ⊕ P × Fin 3 × Bool → ℤ) (x' : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ),
      lam.IsNormalCurve C' k' ∧ (∀ f i, k' (lam.side f i) = x' f i + x' f (i + 1)) ∧
      (∀ q i, x' (q, .inr i) 1 = 0) ∧ (∀ c, k' (.inl c) = k (.inl c)) ∧
      (∀ q i, Q.colour q = false → (q, i) ≠ (p, j) →
        x' (q, .inl false) i = x (q, .inl false) i) ∧
      x' (p, .inl false) j + 1 = x (p, .inl false) j ∧
      (∀ q i, Q.colour q = true → (q, i) ≠ (p', j') →
        x' (q, .inl true) i = x (q, .inl true) i) ∧
      x' (p', .inl true) j' = x (p', .inl true) j' + 1 ∧
      curveClass o R A (Subtype.val '' C : Set S) = curveClass o R A (Subtype.val '' C') := by
  classical
  have hside : lam.side = Q.side := hT.side_eq.trans hQ
  have hb : ∀ f i, ¬ IsBoundarySide lam.side f i := by
    rw [hside]
    exact Q.not_isBoundarySide_side
  have hσ : cornerPerm lam.sideLeTwo hb =
      cornerPerm Q.sideLeTwo_side Q.not_isBoundarySide_side := cornerPerm_congr hside _ _ _ _
  have hc : Q.colour p' = !Q.colour p := by rw [hp, hp']; rfl
  have hc' : Q.colour p = !Q.colour p' := by rw [hp, hp']; rfl
  have hpp : p' ≠ p := by
    rintro rfl
    rw [hp] at hp'
    exact Bool.false_ne_true hp'
  have hxQ : ∀ f i, k (Q.side f i) = x f i + x f (i + 1) := by
    rw [← hside]
    exact hx
  -- the corner numbers at the first three corners of `p` after the loop are positive
  have h1' : 0 < x (p, .inl (Q.colour p)) j := by rw [hp]; exact h1
  have h3' : 0 < x (p, .inl (!Q.colour p)) (-j) := by rw [hp]; exact h3
  have h2' : 0 < x (p, .inr (j - 1)) 0 := by
    have e1 : k (.inr (p, j - 1, Q.colour p)) = x (p, .inr (j - 1)) 0 + x (p, .inr (j - 1)) 1 :=
      hxQ (p, .inr (j - 1)) 0
    have e2 := PantsPattern.edgeNumber_inr_colour hxQ p (j - 1)
    rw [e2, sub_add_cancel, hcone] at e1
    push_cast at e1
    omega
  obtain ⟨C', k', x', hC', hk', hx', hcls⟩ :=
    exists_isNormalCurve_curveClass_eq_of_halfRun o R A hT hb hC hx
      (q := Q.vertexCorner p j p' j' 1) (q' := Q.vertexCorner p j p' j' 6) (m := 3) (m' := 3)
      (by norm_num) (by norm_num)
      (by rw [hσ, Q.minimalPeriod_cornerPerm]; norm_num)
      (by rw [hσ, Q.minimalPeriod_cornerPerm]; norm_num)
      (by
        intro i hi
        rw [hσ, PantsPattern.cornerPerm_pow_vertexCorner hc h]
        interval_cases i
        · exact h1'
        · exact h2'
        · exact h3')
      (by
        rw [hσ, PantsPattern.cornerPerm_inv_vertexCorner hc h]
        exact hcone p j)
      (by
        rw [hσ, PantsPattern.cornerPerm_pow_vertexCorner hc h,
          PantsPattern.cornerPerm_inv_vertexCorner hc h]
        rfl)
      (by
        rw [hσ, PantsPattern.cornerPerm_inv_vertexCorner hc h, Q.sameCycle_cornerPerm_iff,
          PantsPattern.vert_vertexCorner h]
        exact fun e => Q.vert_inr_zero_ne p j e.symm)
      (by
        rw [hσ, PantsPattern.cornerPerm_pow_vertexCorner hc h,
          PantsPattern.cornerPerm_inv_vertexCorner hc h]
        rfl)
      (by
        rw [hσ, PantsPattern.cornerPerm_inv_vertexCorner hc h]
        exact hcone p' j')
      (by
        rw [hσ, PantsPattern.cornerPerm_pow_vertexCorner hc h,
          PantsPattern.cornerPerm_inv_vertexCorner hc h]
        rfl)
      (by
        rw [hσ, PantsPattern.cornerPerm_inv_vertexCorner hc h, Q.sameCycle_cornerPerm_iff,
          PantsPattern.vert_vertexCorner h]
        exact fun e => Q.vert_inr_zero_ne p' j' (e.symm.trans h.symm))
      (fun r => by
        rw [hσ]
        exact PantsPattern.closedRunCorners_sub_closedRunCorners hc h r)
  -- the corners of the two closed runs
  have f1 : ∀ g i, closedRunCorners (cornerPerm lam.sideLeTwo hb)
      (Q.vertexCorner p j p' j' 1) 3 g i =
      if (g, i) = ((p, .inl false), j) ∨ (g, i) = ((p, .inr (j - 1)), 0) ∨
        (g, i) = ((p, .inl true), -j) ∨ (g, i) = ((p, .inr j), 0) then 1 else 0 := by
    intro g i
    have e := PantsPattern.closedRunCorners_vertexCorner_one hc h g i
    rw [hp] at e
    rw [hσ]
    exact e
  have f6 : ∀ g i, closedRunCorners (cornerPerm lam.sideLeTwo hb)
      (Q.vertexCorner p j p' j' 6) 3 g i =
      if (g, i) = ((p', .inl true), j') ∨ (g, i) = ((p', .inr (j' - 1)), 0) ∨
        (g, i) = ((p', .inl false), -j') ∨ (g, i) = ((p', .inr j'), 0) then 1 else 0 := by
    intro g i
    have e := PantsPattern.closedRunCorners_vertexCorner_one hc' h.symm g i
    rw [hp'] at e
    rw [hσ]
    exact e
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have z1 : ∀ q i, closedRunCorners (cornerPerm lam.sideLeTwo hb)
      (Q.vertexCorner p j p' j' 1) 3 (q, .inr i) 1 = 0 := fun q i => by
    rw [f1]
    exact if_neg (by simp [h10])
  have z6 : ∀ q i, closedRunCorners (cornerPerm lam.sideLeTwo hb)
      (Q.vertexCorner p j p' j' 6) 3 (q, .inr i) 1 = 0 := fun q i => by
    rw [f6]
    exact if_neg (by simp [h10])
  have y1 : ∀ q i, closedRunCorners (cornerPerm lam.sideLeTwo hb)
      (Q.vertexCorner p j p' j' 1) 3 (q, .inr i) 2 = 0 := fun q i => by
    rw [f1]
    exact if_neg (by simp [h20])
  have y6 : ∀ q i, closedRunCorners (cornerPerm lam.sideLeTwo hb)
      (Q.vertexCorner p j p' j' 6) 3 (q, .inr i) 2 = 0 := fun q i => by
    rw [f6]
    exact if_neg (by simp [h20])
  have hcone' : ∀ q i, x' (q, .inr i) 1 = 0 := fun q i => by
    have e := hx' (q, .inr i) 1
    rw [z1, z6, hcone] at e
    exact e
  refine ⟨C', k', x', hC', hk', hcone', fun c => ?_, fun q i hq hne => ?_, ?_,
    fun q i hq hne => ?_, ?_, hcls⟩
  · -- the numbers of points on the curves
    obtain ⟨q, i, -, rfl⟩ := Q.exists_curve_eq c false
    have e1 : k' (.inl (Q.curve q i)) = x' (q, .inr i) 1 + x' (q, .inr i) 2 := by
      have := hk' (q, .inr i) 1
      rw [hside] at this
      exact this
    have e2 : k (.inl (Q.curve q i)) = x (q, .inr i) 1 + x (q, .inr i) 2 := hxQ (q, .inr i) 1
    have e3 := hx' (q, .inr i) 2
    rw [y1, y6, add_zero, add_zero] at e3
    rw [e1, e2, hcone', hcone, e3]
  · -- the front triangles of the pairs of pants of the colour `false`
    have e := hx' (q, .inl false) i
    have w1 : closedRunCorners (cornerPerm lam.sideLeTwo hb)
        (Q.vertexCorner p j p' j' 1) 3 (q, .inl false) i = 0 := by
      rw [f1]
      refine if_neg ?_
      rintro (e | e | e | e)
      · exact hne (Prod.ext (Prod.mk.inj (Prod.mk.inj e).1).1 (Prod.mk.inj e).2)
      · simp at e
      · simp at e
      · simp at e
    have w6 : closedRunCorners (cornerPerm lam.sideLeTwo hb)
        (Q.vertexCorner p j p' j' 6) 3 (q, .inl false) i = 0 := by
      rw [f6]
      refine if_neg ?_
      rintro (e | e | e | e)
      · simp at e
      · simp at e
      · have e1 : q = p' := congrArg (fun c : (P × (Bool ⊕ Fin 3)) × Fin 3 => c.1.1) e
        rw [e1, hp'] at hq
        exact Bool.noConfusion hq
      · simp at e
    rw [w1, w6] at e
    exact e
  · have e := hx' (p, .inl false) j
    have w1 : closedRunCorners (cornerPerm lam.sideLeTwo hb)
        (Q.vertexCorner p j p' j' 1) 3 (p, .inl false) j = 1 := by
      rw [f1]
      exact if_pos (Or.inl rfl)
    have w6 : closedRunCorners (cornerPerm lam.sideLeTwo hb)
        (Q.vertexCorner p j p' j' 6) 3 (p, .inl false) j = 0 := by
      rw [f6]
      refine if_neg ?_
      rintro (e | e | e | e)
      · simp at e
      · simp at e
      · exact hpp (congrArg (fun c : (P × (Bool ⊕ Fin 3)) × Fin 3 => c.1.1) e).symm
      · simp at e
    rw [w1, w6] at e
    exact e
  · -- the back triangles of the pairs of pants of the colour `true`
    have e := hx' (q, .inl true) i
    have w1 : closedRunCorners (cornerPerm lam.sideLeTwo hb)
        (Q.vertexCorner p j p' j' 1) 3 (q, .inl true) i = 0 := by
      rw [f1]
      refine if_neg ?_
      rintro (e | e | e | e)
      · simp at e
      · simp at e
      · have e1 : q = p := congrArg (fun c : (P × (Bool ⊕ Fin 3)) × Fin 3 => c.1.1) e
        rw [e1, hp] at hq
        exact Bool.noConfusion hq
      · simp at e
    have w6 : closedRunCorners (cornerPerm lam.sideLeTwo hb)
        (Q.vertexCorner p j p' j' 6) 3 (q, .inl true) i = 0 := by
      rw [f6]
      refine if_neg ?_
      rintro (e | e | e | e)
      · exact hne (Prod.ext (Prod.mk.inj (Prod.mk.inj e).1).1 (Prod.mk.inj e).2)
      · simp at e
      · simp at e
      · simp at e
    rw [w1, w6] at e
    exact e
  · have e := hx' (p', .inl true) j'
    have w1 : closedRunCorners (cornerPerm lam.sideLeTwo hb)
        (Q.vertexCorner p j p' j' 1) 3 (p', .inl true) j' = 0 := by
      rw [f1]
      refine if_neg ?_
      rintro (e | e | e | e)
      · simp at e
      · simp at e
      · exact hpp (congrArg (fun c : (P × (Bool ⊕ Fin 3)) × Fin 3 => c.1.1) e)
      · simp at e
    have w6 : closedRunCorners (cornerPerm lam.sideLeTwo hb)
        (Q.vertexCorner p j p' j' 6) 3 (p', .inl true) j' = 1 := by
      rw [f6]
      exact if_pos (Or.inl rfl)
    rw [w1, w6] at e
    exact e

/-- **The class of a normal curve without arcs at the start of the loops is determined by the
curves and the sums of the twists.**  Let `T` be a triangulation of the oriented surface `S`
without boundary by closed triangles with the side labelling of a pants pattern `Q`, and `lam`
its restriction to the complement `U` of the vertices, a smooth ideal triangulation.  Let `C`
and `C'` be in normal position, with corner numbers `x` and `x'` which vanish at the corners of
the hole triangles at the start of the loops.  If `C` and `C'` have the same number of points
on every curve and, for every curve, the same sum of the corner number of the front triangle of
the pair of pants of the colour `false` and the corner number of the back triangle of the pair
of pants of the colour `true` at the ports of the curve, then `C` and `C'` have the same class
in the skein algebra of `S`. -/
theorem curveClass_image_val_eq_of_cone (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*)
    [CommRing R] (A : Rˣ) {V : Set S}
    {T : PuncturedIdealTriangulation S V (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
    {U : Opens S} {lam : IdealTriangulation U (P × (Bool ⊕ Fin 3)) (Γ ⊕ P × Fin 3 × Bool)}
    (hT : IsSmoothClosedTriangulation o T lam) {Q : PantsPattern P Γ} (hQ : T.side = Q.side)
    {C C' : Set U} {k k' : Γ ⊕ P × Fin 3 × Bool → ℤ} {x x' : P × (Bool ⊕ Fin 3) → Fin 3 → ℕ}
    (hC : lam.IsNormalCurve C k) (hC' : lam.IsNormalCurve C' k')
    (hx : ∀ f i, k (lam.side f i) = x f i + x f (i + 1))
    (hx' : ∀ f i, k' (lam.side f i) = x' f i + x' f (i + 1))
    (hcone : ∀ p j, x (p, .inr j) 1 = 0) (hcone' : ∀ p j, x' (p, .inr j) 1 = 0)
    (hn : ∀ c, k (.inl c) = k' (.inl c))
    (hkey : ∀ p p' j j', Q.colour p = false → Q.colour p' = true →
      Q.curve p j = Q.curve p' j' →
      x (p, .inl false) j + x (p', .inl true) j' =
        x' (p, .inl false) j + x' (p', .inl true) j') :
    curveClass o R A (Subtype.val '' C : Set S) = curveClass o R A (Subtype.val '' C') := by
  classical
  have hside : lam.side = Q.side := hT.side_eq.trans hQ
  have hfin := lam.finite_faces
  have : Finite P := Finite.of_injective (fun q : P => (q, (Sum.inl false : Bool ⊕ Fin 3)))
    fun a b e => congrArg Prod.fst e
  have := Fintype.ofFinite P
  -- induction on the total difference of the twists in the pairs of pants of the colour `false`
  obtain ⟨N, hN⟩ : ∃ N, (∑ a : P × Fin 3, if Q.colour a.1 = false then
      ((x (a.1, .inl false) a.2 : ℤ) - x' (a.1, .inl false) a.2).natAbs else 0) < N :=
    ⟨_, Nat.lt_succ_self _⟩
  induction N generalizing C C' k k' x x' with
  | zero => exact absurd hN (Nat.not_lt_zero _)
  | succ N ih =>
    have hxQ : ∀ f i, k (Q.side f i) = x f i + x f (i + 1) := by
      rw [← hside]
      exact hx
    have hxQ' : ∀ f i, k' (Q.side f i) = x' f i + x' f (i + 1) := by
      rw [← hside]
      exact hx'
    by_cases hall : ∀ q i, Q.colour q = false → x (q, .inl false) i = x' (q, .inl false) i
    · -- the same twists: the same numbers of points on all edges
      have hτ : ∀ q i, x (q, .inl (Q.colour q)) i = x' (q, .inl (Q.colour q)) i := by
        intro q i
        cases hq : Q.colour q
        · exact hall q i hq
        · obtain ⟨p, j, hp, hpj⟩ := Q.exists_curve_eq (Q.curve q i) false
          have e := hkey p q j i hp hq hpj
          rw [hall p j hp] at e
          exact Nat.add_left_cancel e
      have hkk : k = k' := PantsPattern.edgeNumbers_eq_of_cone hxQ hxQ' hcone hcone' hn hτ
      rw [← hkk] at hC'
      exact curveClass_image_val_eq_of_isNormalCurve o R A hT.isSmooth hC hC'
    · -- a curve with different twists: move one twist across it
      obtain ⟨p, j, hp, hne⟩ : ∃ p j, Q.colour p = false ∧
          x (p, .inl false) j ≠ x' (p, .inl false) j := by
        by_contra hcon
        exact hall fun q i hq => by_contra fun hne => hcon ⟨q, i, hq, hne⟩
      obtain ⟨p', j', hp', hpj'⟩ := Q.exists_curve_eq (Q.curve p j) true
      have hbox : 2 * (x (p, .inl true) (-j) : ℤ) - 2 * x (p, .inl false) j =
          2 * x' (p, .inl true) (-j) - 2 * x' (p, .inl false) j := by
        have b1 := PantsPattern.two_mul_cornerNumber_not_colour hxQ hcone p j
        have b2 := PantsPattern.two_mul_cornerNumber_not_colour hxQ' hcone' p j
        simp only [hp, Bool.not_false] at b1 b2
        rw [hn, hn, hn] at b1
        linarith
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · -- more twist in `C'`: move it in `C'`
        obtain ⟨C₁, k₁, x₁, hC₁, hx₁, hcone₁, hn₁, hF, hF1, hB, hB1, hcls⟩ :=
          exists_isNormalCurve_curveClass_eq_of_pantsPattern o R A hT hQ hC' hx' hcone' hp hp'
            hpj' (by omega) (by omega)
        rw [hcls]
        refine ih hC hC₁ hx hx₁ hcone hcone₁ (fun c => (hn c).trans (hn₁ c).symm)
          (fun q q' i i' hq hq' hqi => ?_) ?_
        · have e := hkey q q' i i' hq hq' hqi
          by_cases hqp : (q, i) = (p, j)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqp
            obtain ⟨rfl, rfl⟩ := Q.curve_injective (hq'.trans hp'.symm) (hqi.symm.trans hpj'.symm)
            omega
          · have hq'p : (q', i') ≠ (p', j') := by
              intro e'
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
              obtain ⟨rfl, rfl⟩ := Q.curve_injective (hq.trans hp.symm) (hqi.trans hpj')
              exact hqp rfl
            rw [hF q i hq hqp, hB q' i' hq' hq'p]
            exact e
        · have hsum : (∑ a : P × Fin 3, if Q.colour a.1 = false then
              ((x (a.1, .inl false) a.2 : ℤ) - x₁ (a.1, .inl false) a.2).natAbs else 0) <
              ∑ a : P × Fin 3, if Q.colour a.1 = false then
                ((x (a.1, .inl false) a.2 : ℤ) - x' (a.1, .inl false) a.2).natAbs else 0 := by
            refine Finset.sum_lt_sum (fun a _ => ?_) ⟨(p, j), Finset.mem_univ _, ?_⟩
            · split_ifs with hq
              · by_cases ha : a = (p, j)
                · subst ha
                  dsimp only
                  omega
                · rw [hF a.1 a.2 hq ha]
              · exact le_rfl
            · rw [if_pos hp, if_pos hp]
              dsimp only
              omega
          omega
      · -- more twist in `C`: move it in `C`
        obtain ⟨C₁, k₁, x₁, hC₁, hx₁, hcone₁, hn₁, hF, hF1, hB, hB1, hcls⟩ :=
          exists_isNormalCurve_curveClass_eq_of_pantsPattern o R A hT hQ hC hx hcone hp hp'
            hpj' (by omega) (by omega)
        rw [hcls]
        refine ih hC₁ hC' hx₁ hx' hcone₁ hcone' (fun c => (hn₁ c).trans (hn c))
          (fun q q' i i' hq hq' hqi => ?_) ?_
        · have e := hkey q q' i i' hq hq' hqi
          by_cases hqp : (q, i) = (p, j)
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hqp
            obtain ⟨rfl, rfl⟩ := Q.curve_injective (hq'.trans hp'.symm) (hqi.symm.trans hpj'.symm)
            omega
          · have hq'p : (q', i') ≠ (p', j') := by
              intro e'
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
              obtain ⟨rfl, rfl⟩ := Q.curve_injective (hq.trans hp.symm) (hqi.trans hpj')
              exact hqp rfl
            rw [hF q i hq hqp, hB q' i' hq' hq'p]
            exact e
        · have hsum : (∑ a : P × Fin 3, if Q.colour a.1 = false then
              ((x₁ (a.1, .inl false) a.2 : ℤ) - x' (a.1, .inl false) a.2).natAbs else 0) <
              ∑ a : P × Fin 3, if Q.colour a.1 = false then
                ((x (a.1, .inl false) a.2 : ℤ) - x' (a.1, .inl false) a.2).natAbs else 0 := by
            refine Finset.sum_lt_sum (fun a _ => ?_) ⟨(p, j), Finset.mem_univ _, ?_⟩
            · split_ifs with hq
              · by_cases ha : a = (p, j)
                · subst ha
                  dsimp only
                  omega
                · rw [hF a.1 a.2 hq ha]
              · exact le_rfl
            · rw [if_pos hp, if_pos hp]
              dsimp only
              omega
          omega

end Pattern

end Skein
