/-
Lifts of the faces of an ideal triangulation through a covering map, and the uniqueness of the
shear parameter along an edge of a developed hyperbolic structure.
-/
import Canon.Lemmas.Surface.IdealRealization.SimplyConnected
import Canon.Lemmas.Teichmuller.SquareShear

/-!
# Lifts of faces and the uniqueness of shear parameters

An ideal triangle is simply connected, so the characteristic map of a face of an ideal
triangulation lifts through every covering map, with a prescribed value at one point.  For an
interior edge, a lift of one of the two faces next to it and the lift of the other face that
agrees with it at one point of the edge agree along the whole edge.

It follows that a developed hyperbolic structure has at most one shear parameter along an
interior edge: the normal form of a lifted face is unique, and the ideal triangles with
vertices `0`, `t`, `∞` are different for different `t`.

## Main statements

* `Teichmuller.exists_isFaceLift`: a face lifts through a covering map.
* `Teichmuller.exists_glued_points`, `Teichmuller.side_eq_of_faceMap_eq`: the points of two
  sides that are glued in the surface.
* `Teichmuller.exists_isFaceLift_pair`: two lifts of the faces next to an interior edge that
  agree along the edge.
* `Teichmuller.eq_of_forall_isFaceLift_pair`: the shear parameter along an interior edge is
  unique.
-/

open Topology Surface UpperHalfPlane
open scoped MatrixGroups

namespace Teichmuller

variable {S X F E : Type*} [TopologicalSpace S] [TopologicalSpace X]

/-- The characteristic map of a face lifts through a covering map, with a given value over the
image of a given point of the triangle. -/
theorem exists_isFaceLift (T : IdealTriangulation S F E) {π : X → S} (hπ : IsCoveringMap π)
    (f : F) (y₀ : idealTriangle) {e : X} (he : π e = T.faceMap f y₀) :
    ∃ J : idealTriangle → X, IsFaceLift T π f J ∧ J y₀ = e := by
  obtain ⟨J, ⟨hJ0, hJ⟩, -⟩ :=
    hπ.existsUnique_continuousMap_lifts ⟨T.faceMap f, T.continuous_faceMap f⟩ y₀ e he
  exact ⟨J, ⟨J.continuous, fun y => congrFun hJ y⟩, hJ0⟩

/-- The point of the side `k` of the ideal triangle at a parameter strictly between `0` and
`1`. -/
def sidePoint (k : Fin 3) (t : Set.Ioo (0 : ℝ) 1) : idealTriangle :=
  ⟨sideAt k t, sideAt_mem k t.2.1 t.2.2⟩

/-- The point of a side depends continuously on the parameter. -/
theorem continuous_sidePoint (k : Fin 3) : Continuous (sidePoint k) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  unfold sideAt
  split_ifs
  · exact continuous_const
  · exact continuous_subtype_val
  · exact continuous_const.sub continuous_subtype_val

/-- The parameter `1 - t` of the open unit interval. -/
def flipParam (t : Set.Ioo (0 : ℝ) 1) : Set.Ioo (0 : ℝ) 1 :=
  ⟨1 - t, by linarith [t.2.2], by linarith [t.2.1]⟩

/-- The exchange of the two ends of the open unit interval is continuous. -/
theorem continuous_flipParam : Continuous flipParam :=
  Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _

/-- On an edge with two sides, the side `k` of the face `f` and the side `k'` of the face `f'`,
there is a pair of glued points of the two sides. -/
theorem exists_glued_points (T : IdealTriangulation S F E) {f f' : F} {k k' : Fin 3}
    (hne : (f, k) ≠ (f', k')) (hs : T.side f k = T.side f' k') :
    ∃ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 ∧ (y' : Fin 3 → ℝ) (k' + 2) = 0 ∧
      T.faceMap f y = T.faceMap f' y' := by
  obtain ⟨y', hy', -, hyy⟩ :=
    (T.isSidePoint_faceMap_sideAt f k (t := 1 / 2) (by norm_num) (by norm_num)).opposite hne hs
  exact ⟨⟨sideAt k (1 / 2), _⟩, y', sideAt_add_two k (1 / 2), hy', hyy.symm⟩

/-- Two points of two sides of faces that have the same image in the surface lie on sides of
the same edge. -/
theorem side_eq_of_faceMap_eq (T : IdealTriangulation S F E) {f f' : F} {k k' : Fin 3}
    {y y' : idealTriangle} (hy : (y : Fin 3 → ℝ) (k + 2) = 0) (hy' : (y' : Fin 3 → ℝ) (k' + 2) = 0)
    (h : T.faceMap f y = T.faceMap f' y') : T.side f k = T.side f' k' := by
  by_contra hne
  exact Set.disjoint_left.1 (T.edgeSet_disjoint hne) (T.faceMap_mem_edgeSet hy)
    (h ▸ T.faceMap_mem_edgeSet hy')

/-- The side `k` of the ideal triangle is the set of the points whose coordinate `k + 2`
vanishes. -/
theorem sidePoint_add_two (k : Fin 3) (t : Set.Ioo (0 : ℝ) 1) :
    (sidePoint k t : Fin 3 → ℝ) (k + 2) = 0 :=
  sideAt_add_two k t

/-- On an edge with two sides, the side `k` of the face `f` and the side `k'` of the face `f'`,
the point of the first side at the parameter `t` is glued to the point of the second side at the
parameter `1 - t`. -/
theorem faceMap_sidePoint_eq (T : IdealTriangulation S F E) {f f' : F} {k k' : Fin 3}
    (hne : (f, k) ≠ (f', k')) (hs : T.side f k = T.side f' k') (t : Set.Ioo (0 : ℝ) 1) :
    T.faceMap f (sidePoint k t) = T.faceMap f' (sidePoint k' (flipParam t)) :=
  ((T.isSidePoint_faceMap_sideAt f k t.2.1 t.2.2).opposite hne hs).eq
    (T.isSidePoint_faceMap_sideAt f' k' (flipParam t).2.1 (flipParam t).2.2)

/-- Along an interior edge, given as the side `k` of the face `f` and the side `k'` of the face
`f'`, and through a point `e` of a covering space over a point of the edge, there are lifts of
the two faces that agree at all the pairs of glued points of the two sides, the first lift
passing through `e`. -/
theorem exists_isFaceLift_pair_of (T : IdealTriangulation S F E) {π : X → S}
    (hπ : IsCoveringMap π) {f f' : F} {k k' : Fin 3} (hne : (f, k) ≠ (f', k'))
    (hs : T.side f k = T.side f' k') (t₀ : Set.Ioo (0 : ℝ) 1) {e : X}
    (he : π e = T.faceMap f (sidePoint k t₀)) :
    ∃ J J' : idealTriangle → X, IsFaceLift T π f J ∧ IsFaceLift T π f' J' ∧
      J (sidePoint k t₀) = e ∧
      ∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (y' : Fin 3 → ℝ) (k' + 2) = 0 →
        T.faceMap f y = T.faceMap f' y' → J y = J' y' := by
  have hglue := faceMap_sidePoint_eq T hne hs
  obtain ⟨J, hJ, hJ0⟩ := exists_isFaceLift T hπ f (sidePoint k t₀) he
  obtain ⟨J', hJ', hJ0'⟩ := exists_isFaceLift T hπ f' (sidePoint k' (flipParam t₀))
    (e := J (sidePoint k t₀)) (by rw [hJ.2, hglue])
  have : PreconnectedSpace (Set.Ioo (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioo
  have hAB : (fun t => J (sidePoint k t)) = fun t => J' (sidePoint k' (flipParam t)) :=
    hπ.eq_of_comp_eq (hJ.1.comp (continuous_sidePoint k))
      (hJ'.1.comp ((continuous_sidePoint k').comp continuous_flipParam))
      (funext fun t => by simp [hJ.2, hJ'.2, hglue]) t₀ hJ0'.symm
  refine ⟨J, J', hJ, hJ', hJ0, fun y y' hy hy' hyy => ?_⟩
  have hp : T.IsSidePoint f k ((y : Fin 3 → ℝ) (k + 1)) (T.faceMap f y) := ⟨y, hy, rfl, rfl⟩
  have hp' : T.IsSidePoint f' k' ((y' : Fin 3 → ℝ) (k' + 1)) (T.faceMap f y) :=
    ⟨y', hy', rfl, hyy.symm⟩
  have ht := hp.pos_lt_one
  have hpar : (y' : Fin 3 → ℝ) (k' + 1) = 1 - (y : Fin 3 → ℝ) (k + 1) :=
    hp'.param_eq (hp.opposite hne hs)
  have ey : y = sidePoint k ⟨_, ht.1, ht.2⟩ := Subtype.ext (eq_sideAt y.2 hy)
  have ey' : y' = sidePoint k' (flipParam ⟨_, ht.1, ht.2⟩) := by
    refine Subtype.ext ?_
    rw [eq_sideAt y'.2 hy', hpar]
    rfl
  rw [ey, ey']
  exact congrFun hAB _

/-- Along an interior edge, given as the side `k` of the face `f` and the side `k'` of the face
`f'`, there are lifts of the two faces through a covering map onto the surface that agree at
all the pairs of glued points of the two sides. -/
theorem exists_isFaceLift_pair (T : IdealTriangulation S F E) {π : X → S}
    (hπ : IsCoveringMap π) (hsurj : Function.Surjective π) {f f' : F} {k k' : Fin 3}
    (hne : (f, k) ≠ (f', k')) (hs : T.side f k = T.side f' k') :
    ∃ J J' : idealTriangle → X, IsFaceLift T π f J ∧ IsFaceLift T π f' J' ∧
      ∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (y' : Fin 3 → ℝ) (k' + 2) = 0 →
        T.faceMap f y = T.faceMap f' y' → J y = J' y' := by
  obtain ⟨e, he⟩ := hsurj (T.faceMap f (sidePoint k ⟨1 / 2, by norm_num, by norm_num⟩))
  obtain ⟨J, J', hJ, hJ', -, h⟩ := exists_isFaceLift_pair_of T hπ hne hs _ he
  exact ⟨J, J', hJ, hJ', h⟩

/-- **The shear parameter along an interior edge is determined by the development.**  Along an
interior edge, given as the side `k` of the face `f` and the side `k'` of the face `f'`, let
`t` and `t'` be two positive numbers such that, for all the lifts of the two faces that agree
along the edge, the second triangle is developed onto the ideal triangle with vertices `0`,
`t`, `∞`, and also onto the one with vertices `0`, `t'`, `∞`, once the first is in normal form.
Then `t = t'`: there are such lifts, the normal form of a lifted face is unique, and the ideal
triangles with vertices `0`, `t`, `∞` are different for different `t`. -/
theorem eq_of_forall_isFaceLift_pair {T : IdealTriangulation S F E} {π : X → S} {dev : X → ℍ}
    (hπ : IsCoveringMap π) (hsurj : Function.Surjective π) {f f' : F} {k k' : Fin 3}
    (hne : (f, k) ≠ (f', k')) (hs : T.side f k = T.side f' k') {t t' : ℝ} (ht : 0 < t)
    (ht' : 0 < t')
    (h : ∀ J J' : idealTriangle → X, IsFaceLift T π f J → IsFaceLift T π f' J' →
      (∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (y' : Fin 3 → ℝ) (k' + 2) = 0 →
        T.faceMap f y = T.faceMap f' y' → J y = J' y') →
      ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • dev (J y)) k ∧
        Set.range (fun y => g • dev (J' y)) = shearedTriangle t)
    (h' : ∀ J J' : idealTriangle → X, IsFaceLift T π f J → IsFaceLift T π f' J' →
      (∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (y' : Fin 3 → ℝ) (k' + 2) = 0 →
        T.faceMap f y = T.faceMap f' y' → J y = J' y') →
      ∃ g : SL(2, ℝ), IsStandardFace (fun y => g • dev (J y)) k ∧
        Set.range (fun y => g • dev (J' y)) = shearedTriangle t') :
    t = t' := by
  obtain ⟨J, J', hJ, hJ', hagree⟩ := exists_isFaceLift_pair T hπ hsurj hne hs
  obtain ⟨g, hg1, hg2⟩ := h J J' hJ hJ' hagree
  obtain ⟨g', hg1', hg2'⟩ := h' J J' hJ hJ' hagree
  have hgg : ∀ z, g' • z = g • z := IsStandardFace.smul_eq_smul hg1' hg1
  simp only [hgg] at hg2'
  exact shearedTriangle_injective ht ht' (hg2.symm.trans hg2')

/-- An edge of an ideal triangulation that is not a boundary edge is the side of two faces, or
two sides of one face. -/
theorem exists_side_eq_of_not_isBoundaryEdge (T : IdealTriangulation S F E) (f : F) (k : Fin 3)
    (hb : ¬ T.IsBoundaryEdge (T.side f k)) :
    ∃ f' k', (f, k) ≠ (f', k') ∧ T.side f k = T.side f' k' := by
  by_contra hcon
  push Not at hcon
  refine hb ⟨(f, k), rfl, fun p hp => ?_⟩
  by_contra hne
  exact hcon p.1 p.2 (fun h => hne (by rw [h])) hp.symm

end Teichmuller
