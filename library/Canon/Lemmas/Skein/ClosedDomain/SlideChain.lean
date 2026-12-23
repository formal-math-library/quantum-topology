/-
Chains of slides of a normal curve across the vertices do not change its class in the closed
surface.
-/
import Canon.Lemmas.Skein.ClosedDomain.NormalClass
import Canon.Lemmas.Skein.ClosedDomain.Slide
import Canon.Lemmas.Surface.VertexSlide.Step
import Canon.Lemmas.Surface.NormalRealisation.CornerNumbers
import Canon.Lemmas.Surface.NormalRealisation.Exists

/-!
# Chains of slides across the vertices

Let `T` be a triangulation of an oriented surface `S` without boundary by closed triangles and
`lam` its restriction to the complement `U` of the vertices, a smooth ideal triangulation.  A
subset of `U` in normal position is given, up to isotopy in `U`, by its corner numbers: the
numbers of its arcs around the corners of the triangles.  A slide of an innermost run of
strands across a vertex (`Surface.IsSlideRun`) turns corner numbers into corner numbers
(`Surface.IsSlideStep`), and every system of corner numbers is realised by a subset in normal
position.  So a chain of slides of the corner numbers is followed by subsets in normal
position, all of which have the same class in the skein algebra of `S`.  This reduces the
question which normal positions a class of the closed surface has to the arithmetic of the
corner numbers.

## Main results

* `Skein.exists_isNormalCurve_curveClass_eq_of_isSlideStep`: a step of the corner numbers of a
  subset in normal position is realised by a subset in normal position with the same class in
  the skein algebra of the closed surface.
* `Skein.exists_isNormalCurve_curveClass_eq_of_reflTransGen`: the same for a chain of steps.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace

namespace Skein

open Surface Surface.IdealRealization

variable {F E : Type*} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S] [T2Space S]

omit [BoundarylessManifold (𝓡∂ 2) S] in
/-- **Two normal curves with the same corner numbers have the same class.**  Let `lam` be a
smooth ideal triangulation of an open subset `U` of the oriented surface `S`.  Two subsets of
`U` in normal position with the same corner numbers have the same class in the skein algebra
of `S`. -/
theorem curveClass_image_val_eq_of_cornerNumbers (o : Manifold.Orientation (𝓡∂ 2) S)
    (R : Type*) [CommRing R] (A : Rˣ) {U : Opens S} {lam : IdealTriangulation U F E}
    (h : lam.IsSmooth (𝓡∂ 2) (o.restrictOpens U)) {C C' : Set U} {k k' : E → ℤ}
    {x : F → Fin 3 → ℕ} (hC : lam.IsNormalCurve C k) (hC' : lam.IsNormalCurve C' k')
    (hx : ∀ f j, k (lam.side f j) = x f j + x f (j + 1))
    (hx' : ∀ f j, k' (lam.side f j) = x f j + x f (j + 1)) :
    curveClass o R A (Subtype.val '' C : Set S) = curveClass o R A (Subtype.val '' C') := by
  have hkk : k = k' := by
    funext e
    obtain ⟨f, j, rfl⟩ := lam.side_surjective e
    rw [hx, hx']
  subst hkk
  exact curveClass_image_val_eq_of_isNormalCurve o R A h hC hC'

/-- **A step of the corner numbers is realised with the same class.**  Let `T` be a
triangulation of the oriented surface `S` without boundary by closed triangles and `lam` its
restriction to the complement `U` of the vertices, a smooth ideal triangulation.  Let `C` be a
subset of `U` in normal position with the corner numbers `x`, and let the corner numbers `x'`
arise from `x` by the slide of a run across its vertex.  Then some subset of `U` in normal
position has the corner numbers `x'` and the same class in the skein algebra of `S` as `C`. -/
theorem exists_isNormalCurve_curveClass_eq_of_isSlideStep (o : Manifold.Orientation (𝓡∂ 2) S)
    (R : Type*) [CommRing R] (A : Rˣ) {V : Set S} {T : PuncturedIdealTriangulation S V F E}
    {U : Opens S} {lam : IdealTriangulation U F E} (hT : IsSmoothClosedTriangulation o T lam)
    (hb : ∀ f k, ¬ IsBoundarySide lam.side f k) {C : Set U} {k : E → ℤ}
    {x x' : F → Fin 3 → ℕ} (hC : lam.IsNormalCurve C k)
    (hx : ∀ f j, k (lam.side f j) = x f j + x f (j + 1))
    (hstep : IsSlideStep lam.side (cornerPerm lam.sideLeTwo hb) x x') :
    ∃ (C' : Set U) (k' : E → ℤ), lam.IsNormalCurve C' k' ∧
      (∀ f j, k' (lam.side f j) = x' f j + x' f (j + 1)) ∧
      curveClass o R A (Subtype.val '' C : Set S) = curveClass o R A (Subtype.val '' C') := by
  obtain ⟨c, m, hrun, hx'⟩ := hstep
  set σ := cornerPerm lam.sideLeTwo hb with hσ
  have hδ : ∀ q q' : F × Fin 3, lam.side q.1 q.2 = lam.side q'.1 q'.2 →
      slideShift σ c m q + slideShift σ c m (partner lam.side q.1 q.2) =
        slideShift σ c m q' + slideShift σ c m (partner lam.side q'.1 q'.2) := fun q q' hq =>
    slideShift_add_partner_eq_of_side_eq lam.sideLeTwo hb σ c m hq
  choose fe je hfe using lam.side_surjective
  have hk' : ∀ f j, k (lam.side f j) + (slideShift σ c m (fe (lam.side f j), je (lam.side f j)) +
      slideShift σ c m (partner lam.side (fe (lam.side f j)) (je (lam.side f j)))) =
      k (lam.side f j) + slideShift σ c m (f, j) + slideShift σ c m (partner lam.side f j) := by
    intro f j
    rw [hδ (fe (lam.side f j), je (lam.side f j)) (f, j) (hfe (lam.side f j)), add_assoc]
  have hk'x : ∀ f j, k (lam.side f j) + (slideShift σ c m (fe (lam.side f j), je (lam.side f j)) +
      slideShift σ c m (partner lam.side (fe (lam.side f j)) (je (lam.side f j)))) =
      x' f j + x' f (j + 1) := by
    intro f j
    rw [hk' f j, hx f j]
    have := hx' f j
    push_cast at this ⊢
    rw [this]
  obtain ⟨C', hC'⟩ := IdealTriangulation.exists_isNormalCurve_of_cornerNumbers hT.isSmooth
    (k := fun e => k e + (slideShift σ c m (fe e, je e) +
      slideShift σ c m (partner lam.side (fe e) (je e)))) x' hk'x
  exact ⟨C', _, hC', hk'x, curveClass_image_val_eq_of_slide o R A hT hb hC hC' hx hrun hk'⟩

/-- **A chain of steps of the corner numbers is realised with the same class.**  Let `T` be a
triangulation of the oriented surface `S` without boundary by closed triangles and `lam` its
restriction to the complement `U` of the vertices, a smooth ideal triangulation.  Let `C` be a
subset of `U` in normal position with the corner numbers `x`, and let the corner numbers `x'`
arise from `x` by finitely many slides of runs across vertices, one after the other.  Then
some subset of `U` in normal position has the corner numbers `x'` and the same class in the
skein algebra of `S` as `C`. -/
theorem exists_isNormalCurve_curveClass_eq_of_reflTransGen (o : Manifold.Orientation (𝓡∂ 2) S)
    (R : Type*) [CommRing R] (A : Rˣ) {V : Set S} {T : PuncturedIdealTriangulation S V F E}
    {U : Opens S} {lam : IdealTriangulation U F E} (hT : IsSmoothClosedTriangulation o T lam)
    (hb : ∀ f k, ¬ IsBoundarySide lam.side f k) {C : Set U} {k : E → ℤ}
    {x x' : F → Fin 3 → ℕ} (hC : lam.IsNormalCurve C k)
    (hx : ∀ f j, k (lam.side f j) = x f j + x f (j + 1))
    (hr : Relation.ReflTransGen (IsSlideStep lam.side (cornerPerm lam.sideLeTwo hb)) x x') :
    ∃ (C' : Set U) (k' : E → ℤ), lam.IsNormalCurve C' k' ∧
      (∀ f j, k' (lam.side f j) = x' f j + x' f (j + 1)) ∧
      curveClass o R A (Subtype.val '' C : Set S) = curveClass o R A (Subtype.val '' C') := by
  induction hr with
  | refl => exact ⟨C, k, hC, hx, rfl⟩
  | tail _ hstep ih =>
    obtain ⟨C₁, k₁, hC₁, hx₁, e₁⟩ := ih
    obtain ⟨C₂, k₂, hC₂, hx₂, e₂⟩ :=
      exists_isNormalCurve_curveClass_eq_of_isSlideStep o R A hT hb hC₁ hx₁ hstep
    exact ⟨C₂, k₂, hC₂, hx₂, e₁.trans e₂⟩

end Skein
