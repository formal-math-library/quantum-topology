/-
The truncation surface of a triangulation as a union of closed triangles.
-/
import Canon.ThreeDIndex.PeripheralClass
import Canon.Lemmas.SingularCohomology.Simplex

/-!
# Truncation triangles

The truncation triangle at the vertex `a` of a tetrahedron is the convex set of the points with
barycentric coordinate `2 / 3` at `a`.  The disjoint union of these triangles maps onto the
truncation surface, and a function on it that agrees on glued sides descends to the surface.

## Main definitions

* `SpineCalculus.trianglePoints`: the truncation triangle in barycentric coordinates.
* `SpineCalculus.surfaceMap`: the map from the disjoint union of the triangles to the space.

## Main results

* `SpineCalculus.range_surfaceMap`: its range is the truncation surface.
* `SpineCalculus.eq_of_surfaceMap_eq`: functions agreeing on glued sides descend.
* `SpineCalculus.isClosedMap_surfaceMap`: the map is closed.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra

namespace SpineCalculus

/-- The truncation triangle at the vertex `a`, in barycentric coordinates. -/
def trianglePoints (a : Fin 4) : Set (Fin 4 → ℝ) :=
  {x | x ∈ stdSimplex ℝ (Fin 4) ∧ x a = 2 / 3}

/-- A truncation triangle is convex. -/
theorem convex_trianglePoints (a : Fin 4) : Convex ℝ (trianglePoints a) :=
  (convex_stdSimplex ℝ (Fin 4)).inter fun x (hx : x a = 2 / 3) y (hy : y a = 2 / 3)
      s t _ _ hst => show (s • x + t • y) a = 2 / 3 by
    simp [hx, hy, ← add_mul, hst]

/-- A truncation triangle is compact. -/
theorem isCompact_trianglePoints (a : Fin 4) : IsCompact (trianglePoints a) :=
  (isCompact_stdSimplex ℝ (Fin 4)).inter_right (isClosed_eq (continuous_apply a) continuous_const)

instance (a : Fin 4) : CompactSpace (trianglePoints a) :=
  isCompact_iff_compactSpace.1 (isCompact_trianglePoints a)

/-- The coordinates other than the one at the apex are at most `1 / 3`. -/
theorem le_third_of_mem_trianglePoints {a b : Fin 4} {x : Fin 4 → ℝ}
    (hx : x ∈ trianglePoints a) (hb : b ≠ a) : x b ≤ 1 / 3 := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {a, b})
    fun i _ _ => hx.1.1 i
  rw [Finset.sum_pair hb.symm, hx.1.2, hx.2] at h
  linarith

/-- A point lies in at most one truncation triangle of its tetrahedron. -/
theorem eq_of_mem_trianglePoints {a b : Fin 4} {x : Fin 4 → ℝ}
    (ha : x ∈ trianglePoints a) (hb : x b = 2 / 3) : b = a := by
  by_contra h
  have := le_third_of_mem_trianglePoints ha h
  linarith

/-- A truncation triangle lies in the truncated tetrahedron. -/
theorem trianglePoints_subset_truncated (I : Fin 4 → Prop) (a : Fin 4) :
    trianglePoints a ⊆ truncatedTetrahedron I := fun x hx => ⟨hx.1, fun b _ => by
  rcases eq_or_ne b a with rfl | h
  · exact hx.2.le
  · linarith [le_third_of_mem_trianglePoints hx h]⟩

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The disjoint union of the truncation triangles. -/
abbrev SurfacePoint : Type := Σ z : T.Tet × Fin 4, trianglePoints z.2

/-- The map of the disjoint union of the truncation triangles into the space. -/
def surfaceMap : C(SurfacePoint T, M) where
  toFun p := T.homeo (Quot.mk _ ⟨p.1.1, p.2.1, trianglePoints_subset_truncated _ _ p.2.2⟩)
  continuous_toFun := by
    refine T.homeo.continuous.comp (continuous_quot_mk.comp (continuous_sigma fun z => ?_))
    have h : Continuous fun x : trianglePoints z.2 => (⟨x.1, trianglePoints_subset_truncated
        (T.ideal z.1) z.2 x.2⟩ : truncatedTetrahedron (T.ideal z.1)) :=
      continuous_subtype_val.subtype_mk _
    exact (continuous_sigmaMk (σ := fun t => truncatedTetrahedron (T.ideal t)) (i := z.1)).comp h

variable {T}

/-- The map of the triangles, at a point. -/
theorem surfaceMap_apply (p : SurfacePoint T) : surfaceMap T p =
    T.homeo (Quot.mk _ ⟨p.1.1, p.2.1, trianglePoints_subset_truncated _ _ p.2.2⟩) :=
  rfl

/-- The map of the triangles lands in the truncation surface, at ideal vertices. -/
theorem surfaceMap_mem (p : SurfacePoint T) (h : T.ideal p.1.1 p.1.2) :
    surfaceMap T p ∈ T.truncationSurface :=
  ⟨p.1.1, p.1.2, ⟨p.2.1, trianglePoints_subset_truncated _ _ p.2.2⟩, h, p.2.2.2,
    (surfaceMap_apply p).symm⟩

/-- When all vertices are ideal, the triangles cover exactly the truncation surface. -/
theorem range_surfaceMap (h : ∀ t a, T.ideal t a) :
    Set.range (surfaceMap T) = T.truncationSurface := by
  refine Set.Subset.antisymm (Set.range_subset_iff.2 fun p => surfaceMap_mem p (h _ _)) ?_
  rintro y ⟨t, a, x, -, ha, rfl⟩
  exact ⟨⟨(t, a), x.1, x.2.1, ha⟩, (surfaceMap_apply _).trans rfl⟩

/-- **Descent to the surface.** A function on the triangles that agrees at glued points takes
equal values at points with one image. -/
theorem eq_of_surfaceMap_eq {Z : Type*} (F : SurfacePoint T → Z)
    (hF : ∀ (f : T.Face) (a : Fin 4) (x : trianglePoints a) (y : trianglePoints (T.perm f a)),
      a ≠ (T.side (f, false)).2 → x.1 (T.side (f, false)).2 = 0 →
        y.1 = x.1 ∘ (T.perm f).symm →
          F ⟨((T.side (f, false)).1, a), x⟩ = F ⟨((T.side (f, true)).1, T.perm f a), y⟩)
    {p q : SurfacePoint T} (h : surfaceMap T p = surfaceMap T q) : F p = F q := by
  classical
  let G : (Σ t, truncatedTetrahedron (T.ideal t)) → Option Z := fun w =>
    if h : ∃ a, (w.2 : Fin 4 → ℝ) a = 2 / 3 then
      some (F ⟨(w.1, h.choose), w.2.1, w.2.2.1, h.choose_spec⟩) else none
  have hG : ∀ s : SurfacePoint T,
      G ⟨s.1.1, s.2.1, trianglePoints_subset_truncated _ _ s.2.2⟩ = some (F s) := by
    rintro ⟨⟨t, a⟩, x⟩
    have he : ∃ b, x.1 b = 2 / 3 := ⟨a, x.2.2⟩
    simp only [G, dif_pos he, Option.some.injEq]
    have hc := eq_of_mem_trianglePoints x.2 he.choose_spec
    have key : ∀ (b : Fin 4) (hm : x.1 ∈ trianglePoints b), b = a →
        F ⟨(t, b), x.1, hm⟩ = F ⟨(t, a), x⟩ := fun b hm hb => by
      subst hb
      rfl
    exact key _ _ hc
  have hstep : ∀ u v, GlueStep T.side T.perm T.ideal u v → G u = G v := by
    rintro ⟨t, x⟩ ⟨t', y⟩ ⟨f, ht, h0, ht', hy⟩
    dsimp only at ht h0 ht' hy
    subst ht ht'
    by_cases hx : ∃ a, (x : Fin 4 → ℝ) a = 2 / 3
    · obtain ⟨a, ha⟩ := hx
      have hne : a ≠ (T.side (f, false)).2 := fun e => by
        rw [e, h0] at ha
        norm_num at ha
      have hy' : (y : Fin 4 → ℝ) ∈ trianglePoints (T.perm f a) := ⟨y.2.1, by simp [hy, ha]⟩
      exact (hG ⟨(_, a), x.1, x.2.1, ha⟩).trans ((congrArg some
        (hF f a ⟨x.1, x.2.1, ha⟩ ⟨y.1, hy'⟩ hne h0 hy)).trans
          (hG ⟨(_, T.perm f a), y.1, hy'⟩).symm)
    · have hy' : ¬ ∃ a, (y : Fin 4 → ℝ) a = 2 / 3 := fun ⟨a, ha⟩ =>
        hx ⟨(T.perm f).symm a, by rw [← ha, hy]; rfl⟩
      simp only [G, dif_neg hx, dif_neg hy']
  rw [surfaceMap_apply, surfaceMap_apply] at h
  have := congrArg (Quot.lift G hstep) (T.homeo.injective h)
  exact Option.some.inj ((hG p).symm.trans (this.trans (hG q)))

/-- Glued points of two triangles have one image. -/
theorem surfaceMap_glue (f : T.Face) (a : Fin 4) (x : trianglePoints a)
    (y : trianglePoints (T.perm f a)) (h0 : x.1 (T.side (f, false)).2 = 0)
    (hy : y.1 = x.1 ∘ (T.perm f).symm) :
    surfaceMap T ⟨((T.side (f, false)).1, a), x⟩ =
      surfaceMap T ⟨((T.side (f, true)).1, T.perm f a), y⟩ :=
  (surfaceMap_apply (⟨(_, a), x⟩ : SurfacePoint T)).trans (Eq.trans
    (congrArg T.homeo (Quot.sound (r := GlueStep T.side T.perm T.ideal)
      (a := ⟨(T.side (f, false)).1, x.1, trianglePoints_subset_truncated _ _ x.2⟩)
      (b := ⟨(T.side (f, true)).1, y.1, trianglePoints_subset_truncated _ _ y.2⟩)
      ⟨f, rfl, h0, rfl, hy⟩)) (surfaceMap_apply (⟨(_, T.perm f a), y⟩ : SurfacePoint T)).symm)

/-- The map of the triangles is closed. -/
theorem isClosedMap_surfaceMap [T2Space M] : IsClosedMap (surfaceMap T) :=
  (surfaceMap T).continuous.isClosedMap

end SpineCalculus

end
