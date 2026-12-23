/-
A homotopy of a triangulated surface which keeps an edge induces a homotopy of a triangle glued
along that edge.
-/
import Canon.Lemmas.QuantumTrace.Reindex.SideExtension
import Canon.Lemmas.Surface.IdealRealization.BoundaryComponents
import Canon.Lemmas.Surface.IdealRealization.FaceIsotopy
import Canon.Lemmas.Surface.IdealTriangulation.GlueTriangle

/-!
# The homotopy of a triangle glued along an edge kept by a homotopy

Let `T` be an ideal triangulation of a space `S` and `H : [0, 1] × S → S` a continuous family
of maps every stage of which maps the edge of the side `k₀` of the face `f₀` into itself.  A
new ideal triangle is glued along its side `0` to that side.  The family `H` then induces a
continuous family of self-maps of the open side `0` of the new triangle, and these are extended
to the whole triangle along the parabolas through the two ends of the side
(`Surface.SideExtension.triangleMap`): the result is a continuous family `D` of self-maps of
the ideal triangle which fixes the sides `1` and `2` point by point, maps the side `0` into
itself, and agrees with `H` under the gluing.

## Main statements

* `Surface.SideExtension.continuous_triangleMap_family`: the extension along the parabolas
  depends continuously on a parameter.
* `Surface.IdealTriangulation.isClosedEmbedding_faceMap_side`: a side of a face is embedded.
* `Surface.IdealTriangulation.exists_continuous_lift_side`: a continuous map into an edge lifts
  continuously to a side on that edge.
* `Surface.IdealTriangulation.exists_triangle_homotopy_of_mapsTo_edgeSet`: the family `D`.
* `Surface.IdealTriangulation.exists_homotopy_addTriangle`: a homotopy of a triangulated surface
  which keeps a boundary edge extends to the surface with one more triangle glued to that edge.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace Surface

namespace SideExtension

/-- A point of the plane depends continuously on its two coordinates. -/
theorem continuous_planePoint {W : Type*} [TopologicalSpace W] {u v : W → ℝ} (hu : Continuous u)
    (hv : Continuous v) : Continuous fun w => (!₂[u w, v w] : EuclideanSpace ℝ (Fin 2)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> simpa)

/-- The extension of a map of the side which is the identity is the identity. -/
theorem planeMap_of_forall_eq {c : ℝ → ℝ} (hc : ∀ s ∈ Ioo (0 : ℝ) 1, c s = s)
    (p : EuclideanSpace ℝ (Fin 2)) : planeMap c p = p := by
  by_cases hs : p ∈ strip
  · rw [planeMap_of_mem c hs]
    have h : slide c (toParabola p) = toParabola p := by
      refine ext_coord ?_ rfl
      change blend c (toParabola p 1) (toParabola p 0) = toParabola p 0
      rw [blend, hc (toParabola p 0) hs]
      ring
    rw [h, ofParabola_toParabola hs]
  · exact planeMap_of_notMem c hs

/-- **The extension along the parabolas depends continuously on a parameter.**  If the maps
`c t` of the open interval into itself depend continuously on `t`, jointly with the point of the
interval, then their extensions to the ideal triangle depend continuously on `t`, jointly with
the point of the triangle. -/
theorem continuous_triangleMap_family {X : Type*} [TopologicalSpace X] {c : X → ℝ → ℝ}
    (hc : Continuous fun p : X × Ioo (0 : ℝ) 1 => c p.1 p.2)
    (hmaps : ∀ t, MapsTo (c t) (Ioo 0 1) (Ioo 0 1)) :
    Continuous fun p : X × idealTriangle => triangleMap (c p.1) (hmaps p.1) p.2 := by
  refine Continuous.subtype_mk (continuous_planeToTriangle.comp ?_) _
  have hP : Continuous fun p : X × idealTriangle => triangleToPlane (p.2 : Fin 3 → ℝ) :=
    continuous_triangleToPlane.comp (continuous_subtype_val.comp continuous_snd)
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  rcases planeTriangle_subset (triangleToPlane_mem x₀) with hs | hf
  · -- near a point over the strip, the formula in parabola coordinates
    have hopen : IsOpen {p : X × idealTriangle | triangleToPlane (p.2 : Fin 3 → ℝ) ∈ strip} :=
      isOpen_strip.preimage hP
    refine ContinuousOn.continuousAt ?_ (hopen.mem_nhds hs)
    have key : ContinuousOn (fun p : X × idealTriangle =>
        ofParabola (slide (c p.1) (toParabola (triangleToPlane (p.2 : Fin 3 → ℝ)))))
        {p : X × idealTriangle | triangleToPlane (p.2 : Fin 3 → ℝ) ∈ strip} := by
      rw [continuousOn_iff_continuous_domRestrict]
      set W := {p : X × idealTriangle | triangleToPlane (p.2 : Fin 3 → ℝ) ∈ strip}
      have hq : Continuous fun w : W => triangleToPlane (w.1.2 : Fin 3 → ℝ) :=
        hP.comp continuous_subtype_val
      have hs0 : Continuous fun w : W => triangleToPlane (w.1.2 : Fin 3 → ℝ) 0 :=
        (contDiff_coord 0).continuous.comp hq
      have hs1 : Continuous fun w : W => triangleToPlane (w.1.2 : Fin 3 → ℝ) 1 :=
        (contDiff_coord 1).continuous.comp hq
      have ha : Continuous fun w : W => toParabola (triangleToPlane (w.1.2 : Fin 3 → ℝ)) 1 :=
        hs1.div (hs0.mul (continuous_const.sub hs0)) fun w => (mul_one_sub_pos w.2).ne'
      have hcs : Continuous fun w : W => c w.1.1 (triangleToPlane (w.1.2 : Fin 3 → ℝ) 0) :=
        hc.comp ((continuous_fst.comp continuous_subtype_val).prodMk
          (Continuous.subtype_mk hs0 fun w => w.2))
      have hcut : Continuous fun w : W =>
          cutoff (toParabola (triangleToPlane (w.1.2 : Fin 3 → ℝ)) 1) :=
        contDiff_cutoff.continuous.comp ha
      have hb : Continuous fun w : W => blend (c w.1.1)
          (toParabola (triangleToPlane (w.1.2 : Fin 3 → ℝ)) 1)
          (triangleToPlane (w.1.2 : Fin 3 → ℝ) 0) :=
        ((continuous_const.sub hcut).mul hcs).add (hcut.mul hs0)
      exact contDiff_ofParabola.continuous.comp (continuous_planePoint hb ha)
    exact key.congr fun p hp => planeMap_of_mem _ hp
  · -- near a point above the parabola of parameter `1 / 3`, the identity
    have hopen : IsOpen {p : X × idealTriangle | triangleToPlane (p.2 : Fin 3 → ℝ) ∈ far} :=
      isOpen_far.preimage hP
    refine hP.continuousAt.congr ?_
    filter_upwards [hopen.mem_nhds hf] with p hp
    exact (planeMap_of_far _ hp).symm

end SideExtension

namespace IdealTriangulation

variable {S F E : Type*} [TopologicalSpace S] (T : IdealTriangulation S F E)

/-- The characteristic map of a face, restricted to one of its sides, is a closed embedding. -/
theorem isClosedEmbedding_faceMap_side (f : F) (k : Fin 3) :
    IsClosedEmbedding fun x : {x : idealTriangle // (x : Fin 3 → ℝ) (k + 2) = 0} =>
      T.faceMap f x := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap
    ((T.continuous_faceMap f).comp continuous_subtype_val) ?_ ?_
  · intro x y hxy
    rcases T.faceMap_eq_faceMap_iff.1 hxy with ⟨-, h⟩ | ⟨k', l', hne, -, hx, hy, -, -⟩
    · exact Subtype.ext h
    · have hk : k' = k := side_unique x.1.2 hx x.2
      have hl : l' = k := side_unique y.1.2 hy y.2
      exact absurd (by rw [hk, hl]) hne
  · have hcl : IsClosed {x : idealTriangle | (x : Fin 3 → ℝ) (k + 2) = 0} :=
      isClosed_eq ((continuous_apply (k + 2)).comp continuous_subtype_val) continuous_const
    exact (T.isClosedMap_faceMap f).comp hcl.isClosedEmbedding_subtypeVal.isClosedMap

/-- A continuous map into the edge on which a side of a face lies lifts to a continuous map
into that side of the triangle. -/
theorem exists_continuous_lift_side (f : F) (k : Fin 3) {Y : Type*} [TopologicalSpace Y]
    {g : Y → S} (hg : Continuous g) (hmem : ∀ y, g y ∈ T.edgeSet (T.side f k)) :
    ∃ u : Y → idealTriangle, Continuous u ∧ (∀ y, (u y : Fin 3 → ℝ) (k + 2) = 0) ∧
      ∀ y, T.faceMap f (u y) = g y := by
  have hex : ∀ y, ∃ x : {x : idealTriangle // (x : Fin 3 → ℝ) (k + 2) = 0},
      T.faceMap f x = g y := by
    intro y
    have h := hmem y
    rw [T.edgeSet_side] at h
    obtain ⟨x, hx, hxy⟩ := h
    exact ⟨⟨x, hx⟩, hxy⟩
  choose u hu using hex
  refine ⟨fun y => (u y : idealTriangle), continuous_subtype_val.comp ?_, fun y => (u y).2, hu⟩
  rw [(T.isClosedEmbedding_faceMap_side f k).isInducing.continuous_iff]
  exact hg.congr fun y => (hu y).symm

/-- **The homotopy of a triangle glued along an edge which a homotopy keeps.**  Let `H` be a
continuous family of maps of a space with an ideal triangulation `T`, parametrised by the unit
interval, every stage of which maps the edge of the side `k₀` of the face `f₀` into itself.
Then there is a continuous family `D` of self-maps of the ideal triangle such that

* every `D t` fixes the points of the sides `1` and `2`, and maps the side `0` into itself;
* under the gluing of the side `0` of the triangle to the side `k₀` of `f₀` (the point `y`
  glued to the point `x` with `x (k₀ + 1) = y 0`), the map `D t` corresponds to `H t`: the image
  under `H t` of the point of the surface given by `x` is given by the point of the side `k₀`
  glued to `D t y`;
* if `H 0` is the identity, so is `D 0`. -/
theorem exists_triangle_homotopy_of_mapsTo_edgeSet (f₀ : F) (k₀ : Fin 3) (H : C(I × S, S))
    (hH : ∀ t : I, MapsTo (fun x => H (t, x)) (T.edgeSet (T.side f₀ k₀))
      (T.edgeSet (T.side f₀ k₀))) :
    ∃ D : C(I × idealTriangle, idealTriangle),
      (∀ (t : I) (y : idealTriangle),
        (y : Fin 3 → ℝ) 0 = 0 ∨ (y : Fin 3 → ℝ) 1 = 0 → D (t, y) = y) ∧
      (∀ (t : I) (y : idealTriangle), (y : Fin 3 → ℝ) 2 = 0 →
        (D (t, y) : Fin 3 → ℝ) 2 = 0) ∧
      (∀ (t : I) (y x : idealTriangle), (y : Fin 3 → ℝ) 2 = 0 →
        (x : Fin 3 → ℝ) (k₀ + 2) = 0 → (x : Fin 3 → ℝ) (k₀ + 1) = (y : Fin 3 → ℝ) 0 →
        ∃ x' : idealTriangle, (x' : Fin 3 → ℝ) (k₀ + 2) = 0 ∧
          (x' : Fin 3 → ℝ) (k₀ + 1) = (D (t, y) : Fin 3 → ℝ) 0 ∧
          T.faceMap f₀ x' = H (t, T.faceMap f₀ x)) ∧
      ((∀ z, H (0, z) = z) → ∀ y, D (0, y) = y) := by
  -- the side `k₀`, parametrised by the open interval
  have hside : Continuous fun s : Ioo (0 : ℝ) 1 =>
      (⟨sideAt k₀ s, sideAt_mem k₀ s.2.1 s.2.2⟩ : idealTriangle) := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    unfold sideAt
    split_ifs
    · exact continuous_const
    · exact continuous_subtype_val
    · exact continuous_const.sub continuous_subtype_val
  -- the family read on the side `k₀`
  obtain ⟨u, hu, hu0, huH⟩ := T.exists_continuous_lift_side f₀ k₀
    (g := fun p : I × Ioo (0 : ℝ) 1 =>
      H (p.1, T.faceMap f₀ ⟨sideAt k₀ p.2, sideAt_mem k₀ p.2.2.1 p.2.2.2⟩))
    (H.continuous.comp (continuous_fst.prodMk
      ((T.continuous_faceMap f₀).comp (hside.comp continuous_snd))))
    (fun p => hH p.1 ⟨f₀, k₀, _, rfl, sideAt_add_two k₀ _, rfl⟩)
  have hupos : ∀ p, (u p : Fin 3 → ℝ) (k₀ + 1) ∈ Ioo (0 : ℝ) 1 := by
    intro p
    obtain ⟨h1, h2⟩ := idealTriangle_pos_of_side (u p).2 (hu0 p)
    have hs := idealTriangle_sum (u p).2 k₀
    rw [hu0 p] at hs
    exact ⟨h2, by linarith⟩
  -- the family of maps of the side `0` of the triangle, in its parameter
  set c : I → ℝ → ℝ := fun t a =>
    if h : a ∈ Ioo (0 : ℝ) 1 then
      1 - (u (t, ⟨1 - a, by constructor <;> linarith [h.1, h.2]⟩) : Fin 3 → ℝ) (k₀ + 1)
    else a with hcdef
  have hcof : ∀ (t : I) (a : ℝ) (h : a ∈ Ioo (0 : ℝ) 1), c t a =
      1 - (u (t, ⟨1 - a, by constructor <;> linarith [h.1, h.2]⟩) : Fin 3 → ℝ) (k₀ + 1) :=
    fun t a h => dif_pos h
  have hmaps : ∀ t, MapsTo (c t) (Ioo 0 1) (Ioo 0 1) := by
    intro t a ha
    rw [hcof t a ha]
    have h := hupos (t, ⟨1 - a, by constructor <;> linarith [ha.1, ha.2]⟩)
    constructor <;> linarith [h.1, h.2]
  have hflip : Continuous fun a : Ioo (0 : ℝ) 1 =>
      (⟨1 - a, by constructor <;> linarith [a.2.1, a.2.2]⟩ : Ioo (0 : ℝ) 1) :=
    Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
  have hc : Continuous fun p : I × Ioo (0 : ℝ) 1 => c p.1 p.2 := by
    have h1 : Continuous fun p : I × Ioo (0 : ℝ) 1 =>
        1 - (u (p.1, ⟨1 - p.2, by constructor <;> linarith [p.2.2.1, p.2.2.2]⟩) : Fin 3 → ℝ)
          (k₀ + 1) :=
      continuous_const.sub ((continuous_apply (k₀ + 1)).comp (continuous_subtype_val.comp
        (hu.comp (continuous_fst.prodMk (hflip.comp continuous_snd)))))
    exact h1.congr fun p => (hcof p.1 p.2 p.2.2).symm
  -- the extension to the triangle
  refine ⟨⟨fun p => SideExtension.triangleMap (c p.1) (hmaps p.1) p.2,
    SideExtension.continuous_triangleMap_family hc hmaps⟩, ?_, ?_, ?_, ?_⟩
  · -- the sides `1` and `2` are fixed
    intro t y hy
    have hfar : triangleToPlane (y : Fin 3 → ℝ) ∈ SideExtension.far := by
      have hs := idealTriangle_sum y.2 0
      have h0 := idealTriangle_nonneg y.2 0
      have h1 := idealTriangle_nonneg y.2 1
      have h2 := idealTriangle_nonneg y.2 2
      have l0 := idealTriangle_lt_one y.2 0
      have l1 := idealTriangle_lt_one y.2 1
      have l2 := idealTriangle_lt_one y.2 2
      change 1 / 3 * ((y : Fin 3 → ℝ) 1 * (1 - (y : Fin 3 → ℝ) 1)) < (y : Fin 3 → ℝ) 2
      simp only [zero_add] at hs
      rcases hy with hy | hy
      · have e : (y : Fin 3 → ℝ) 2 = 1 - (y : Fin 3 → ℝ) 1 := by linarith
        rw [e]
        nlinarith
      · rw [hy]
        have : 0 < (y : Fin 3 → ℝ) 2 := by linarith
        simpa using this
    apply Subtype.ext
    change planeToTriangle (SideExtension.planeMap (c t) (triangleToPlane (y : Fin 3 → ℝ))) = y
    rw [SideExtension.planeMap_of_far _ hfar, planeToTriangle_triangleToPlane y.2]
  · -- the side `0` is kept
    intro t y hy
    have hs := idealTriangle_sum y.2 0
    obtain ⟨p0, p1⟩ := idealTriangle_pos_of_side (k := 0) y.2 hy
    have hy1 : (y : Fin 3 → ℝ) 1 ∈ Ioo (0 : ℝ) 1 := ⟨p1, idealTriangle_lt_one y.2 1⟩
    have hq : triangleToPlane (y : Fin 3 → ℝ) = !₂[(y : Fin 3 → ℝ) 1, 0] := by
      rw [triangleToPlane, hy]
    change planeToTriangle (SideExtension.planeMap (c t) (triangleToPlane (y : Fin 3 → ℝ))) 2 = 0
    rw [hq, SideExtension.planeMap_side _ hy1, planeToTriangle_apply_two]
    rfl
  · -- the correspondence with the family on the surface
    intro t y x hy hx hxy
    have hs := idealTriangle_sum y.2 0
    obtain ⟨p0, p1⟩ := idealTriangle_pos_of_side (k := 0) y.2 hy
    have hy1 : (y : Fin 3 → ℝ) 1 ∈ Ioo (0 : ℝ) 1 := ⟨p1, idealTriangle_lt_one y.2 1⟩
    have hy2 : (y : Fin 3 → ℝ) (0 + 2) = 0 := hy
    have hy01 : 1 - (y : Fin 3 → ℝ) 1 = (y : Fin 3 → ℝ) 0 := by
      simp only [zero_add] at hs
      rw [hy] at hs
      linarith
    have hmem : 1 - (y : Fin 3 → ℝ) 1 ∈ Ioo (0 : ℝ) 1 := by
      constructor <;> linarith [hy1.1, hy1.2]
    have hq : triangleToPlane (y : Fin 3 → ℝ) = !₂[(y : Fin 3 → ℝ) 1, 0] := by
      rw [triangleToPlane, hy]
    refine ⟨u (t, ⟨1 - (y : Fin 3 → ℝ) 1, hmem⟩), hu0 _, ?_, ?_⟩
    · change _ = planeToTriangle (SideExtension.planeMap (c t)
        (triangleToPlane (y : Fin 3 → ℝ))) 0
      rw [hq, SideExtension.planeMap_side _ hy1, planeToTriangle_apply_zero, hcof t _ hy1]
      change _ = 1 - (1 - _) - (0 : ℝ)
      ring
    · rw [huH]
      have hxe : x = ⟨sideAt k₀ (1 - (y : Fin 3 → ℝ) 1), sideAt_mem k₀ hmem.1 hmem.2⟩ := by
        have h := eq_sideAt x.2 hx
        rw [hxy, ← hy01] at h
        exact Subtype.ext h
      rw [hxe]
  · -- at the time `0`
    intro h0 y
    have hc0 : ∀ a ∈ Ioo (0 : ℝ) 1, c 0 a = a := by
      intro a ha
      have hmem : 1 - a ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [ha.1, ha.2]
      rw [hcof 0 a ha]
      have h1 := huH (0, ⟨1 - a, hmem⟩)
      rw [h0] at h1
      have h2 : (⟨u (0, ⟨1 - a, hmem⟩), hu0 _⟩ :
          {x : idealTriangle // (x : Fin 3 → ℝ) (k₀ + 2) = 0}) =
          ⟨⟨sideAt k₀ (1 - a), sideAt_mem k₀ hmem.1 hmem.2⟩, sideAt_add_two k₀ _⟩ :=
        (T.isClosedEmbedding_faceMap_side f₀ k₀).injective h1
      have h3 : (u (0, ⟨1 - a, hmem⟩) : Fin 3 → ℝ) = sideAt k₀ (1 - a) :=
        congrArg (fun z : {x : idealTriangle // (x : Fin 3 → ℝ) (k₀ + 2) = 0} =>
          ((z : idealTriangle) : Fin 3 → ℝ)) h2
      rw [h3, sideAt_add_one]
      ring
    apply Subtype.ext
    change planeToTriangle (SideExtension.planeMap (c 0) (triangleToPlane (y : Fin 3 → ℝ))) = y
    rw [SideExtension.planeMap_of_forall_eq hc0, planeToTriangle_triangleToPlane y.2]

end IdealTriangulation

namespace IdealTriangulation

universe u v t

variable {S : Type u} [TopologicalSpace S] {F : Type v} {E : Type t}

/-- **A homotopy which keeps a boundary edge extends over a triangle glued to that edge.**  Let
`H` be a continuous family of maps of a space with an ideal triangulation `lam`, parametrised by
the unit interval, every stage of which maps the boundary edge `e` into itself.  On the space
with one more triangle glued along its side `0` to `e` there is a continuous family `H'` which
is `H` on the given surface and is given on the new triangle by a continuous family `D` of
self-maps of the ideal triangle; every `D t` fixes the points of the sides `1` and `2` and maps
the side `0` into itself.  If `H 0` is the identity, so are `D 0` and `H' 0`. -/
theorem exists_homotopy_addTriangle (lam : IdealTriangulation S F E) [Small.{u} F] {e : E}
    (he : lam.IsBoundaryEdge e) (H : C(I × S, S))
    (hH : ∀ t : I, MapsTo (fun x => H (t, x)) (lam.edgeSet e) (lam.edgeSet e)) :
    ∃ (H' : C(I × IdealRealization (lam.addTriangleSide e),
        IdealRealization (lam.addTriangleSide e))) (D : C(I × idealTriangle, idealTriangle)),
      (∀ (t : I) (s : S), H' (t, lam.addTriangleMap e s) = lam.addTriangleMap e (H (t, s))) ∧
      (∀ (t : I) (y : idealTriangle),
        H' (t, IdealRealization.mk (lam.addTriangleSide e) none y) =
          IdealRealization.mk (lam.addTriangleSide e) none (D (t, y))) ∧
      (∀ (t : I) (y : idealTriangle),
        (y : Fin 3 → ℝ) 0 = 0 ∨ (y : Fin 3 → ℝ) 1 = 0 → D (t, y) = y) ∧
      (∀ (t : I) (y : idealTriangle), (y : Fin 3 → ℝ) 2 = 0 →
        (D (t, y) : Fin 3 → ℝ) 2 = 0) ∧
      ((∀ z, H (0, z) = z) → (∀ y, D (0, y) = y) ∧ ∀ z, H' (0, z) = z) := by
  obtain ⟨⟨f₀, k₀⟩, hfk, huniq⟩ := he
  have hfk' : lam.side f₀ k₀ = e := hfk
  subst hfk'
  obtain ⟨D, hDfix, hDside, hDcorr, hD0⟩ :=
    lam.exists_triangle_homotopy_of_mapsTo_edgeSet f₀ k₀ H hH
  have hι : Continuous (lam.addTriangleMap (lam.side f₀ k₀)) :=
    (IdealRealization.continuous_map _ _ _ _).comp lam.toHomeomorph.symm.continuous
  -- the family on the triangles of the enlarged surface
  let Φ : I → Option (Shrink.{u} F) → idealTriangle →
      IdealRealization (lam.addTriangleSide (lam.side f₀ k₀)) := fun t i x =>
    match i with
    | some i => lam.addTriangleMap (lam.side f₀ k₀)
        (H (t, lam.faceMap ((equivShrink F).symm i) x))
    | none => IdealRealization.mk (lam.addTriangleSide (lam.side f₀ k₀)) none (D (t, x))
  -- a point of a given face glued to a point of the new triangle
  have hsn : ∀ (t : I) (i : Shrink.{u} F) (x y : idealTriangle),
      SideGlued (lam.addTriangleSide (lam.side f₀ k₀)) ⟨some i, x⟩ ⟨none, y⟩ →
      Φ t (some i) x = Φ t none y := by
    rintro t i x y ⟨k, l, -, hs, hx, hy, h1, -⟩
    have hl : l = 0 := by
      fin_cases l
      · rfl
      · exact absurd hs (by simp [addTriangleSide, newTriangleSide])
      · exact absurd hs (by simp [addTriangleSide, newTriangleSide])
    subst hl
    have hs' : lam.side ((equivShrink F).symm i) k = lam.side f₀ k₀ := Sum.inl_injective hs
    have hp := huniq ((equivShrink F).symm i, k) hs'
    obtain ⟨hi, hk⟩ := Prod.mk.inj hp
    subst hk
    have hx' : (x : Fin 3 → ℝ) (k + 2) = 0 := hx
    have hy' : (y : Fin 3 → ℝ) 2 = 0 := hy
    have h1' : (y : Fin 3 → ℝ) 0 = (x : Fin 3 → ℝ) (k + 1) := h1
    obtain ⟨x', hx'0, hx'1, hx'H⟩ := hDcorr t y x hy' hx' h1'.symm
    change lam.addTriangleMap (lam.side f₀ k) (H (t, lam.faceMap ((equivShrink F).symm i) x)) =
      IdealRealization.mk (lam.addTriangleSide (lam.side f₀ k)) none (D (t, y))
    rw [hi, ← hx'H, addTriangleMap_faceMap]
    have hsD := idealTriangle_sum (D (t, y)).2 0
    have hsx := idealTriangle_sum x'.2 k
    have hD2 := hDside t y hy'
    simp only [zero_add] at hsD
    refine IdealRealization.mk_eq_mk_of_glued ⟨k, 0, by simp, ?_, hx'0, hD2, hx'1.symm, ?_⟩
    · change lam.addTriangleSide (lam.side f₀ k) (some (equivShrink F f₀)) k = _
      rw [addTriangleSide_some]
      rfl
    · change (D (t, y) : Fin 3 → ℝ) (0 + 1) = (x' : Fin 3 → ℝ) k
      simp only [zero_add]
      rw [hD2] at hsD
      rw [hx'0] at hsx
      linarith
  -- the family respects the gluing
  have hglue : ∀ (t : I) (p q : (_ : Option (Shrink.{u} F)) × idealTriangle),
      SideGlued (lam.addTriangleSide (lam.side f₀ k₀)) p q → Φ t p.1 p.2 = Φ t q.1 q.2 := by
    rintro t ⟨_ | i, x⟩ ⟨_ | j, y⟩ hpq
    · obtain ⟨k, l, hne, hs, -⟩ := hpq
      exact absurd (by rw [newTriangleSide_injective _ hs]) hne
    · exact (hsn t j y x hpq.symm).symm
    · exact hsn t i x y hpq
    · obtain ⟨k, l, hne, hs, hx, hy, h1, h2⟩ := hpq
      have hs' : lam.side ((equivShrink F).symm i) k = lam.side ((equivShrink F).symm j) l :=
        Sum.inl_injective hs
      have hxy : lam.faceMap ((equivShrink F).symm i) x =
          lam.faceMap ((equivShrink F).symm j) y :=
        lam.faceMap_eq_faceMap_iff.2 (Or.inr ⟨k, l, fun h => hne (by
          obtain ⟨h1, h2⟩ := Prod.mk.inj h
          rw [(equivShrink F).symm.injective h1, h2]), hs', hx, hy, h1, h2⟩)
      change lam.addTriangleMap (lam.side f₀ k₀) (H (t, _)) =
        lam.addTriangleMap (lam.side f₀ k₀) (H (t, _))
      rw [hxy]
  have hΦ : ∀ i, Continuous fun p : I × idealTriangle => Φ p.1 i p.2 := by
    rintro (_ | i)
    · exact (IdealRealization.continuous_mk _ none).comp D.continuous
    · exact hι.comp (H.continuous.comp (continuous_fst.prodMk
        ((lam.continuous_faceMap _).comp continuous_snd)))
  have hsome : ∀ (t : I) (f : F) (x : idealTriangle),
      Φ t (some (equivShrink F f)) x =
        lam.addTriangleMap (lam.side f₀ k₀) (H (t, lam.faceMap f x)) := by
    intro t f x
    change lam.addTriangleMap (lam.side f₀ k₀)
      (H (t, lam.faceMap ((equivShrink F).symm (equivShrink F f)) x)) = _
    rw [Equiv.symm_apply_apply]
  refine ⟨⟨fun p => IdealRealization.lift (Φ p.1) (hglue p.1) p.2,
    IdealRealization.continuous_lift_prod hglue hΦ⟩, D, fun t s => ?_, fun t y => rfl, hDfix,
    hDside, fun h0 => ⟨hD0 h0, fun z => ?_⟩⟩
  · obtain ⟨f, x, rfl⟩ := lam.exists_faceMap_eq s
    change IdealRealization.lift (Φ t) (hglue t)
      (lam.addTriangleMap (lam.side f₀ k₀) (lam.faceMap f x)) = _
    rw [addTriangleMap_faceMap, IdealRealization.lift_mk, hsome]
  · obtain ⟨i, x, rfl⟩ := IdealRealization.exists_rep z
    change IdealRealization.lift (Φ 0) (hglue 0)
      (IdealRealization.mk (lam.addTriangleSide (lam.side f₀ k₀)) i x) = _
    rw [IdealRealization.lift_mk]
    rcases i with _ | i
    · change IdealRealization.mk (lam.addTriangleSide (lam.side f₀ k₀)) none (D (0, x)) = _
      rw [hD0 h0]
    · obtain ⟨f, rfl⟩ := (equivShrink F).surjective i
      rw [hsome, h0, addTriangleMap_faceMap]

end IdealTriangulation

end Surface
