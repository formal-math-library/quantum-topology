/-
Surgery maps: the link with `Manifold3.IsOrientedDehnSurgery`, injectivity and continuity off
the link.
-/
import Canon.Manifold3.SurgeryMap
import Canon.Lemmas.Manifold3.OrientedSurgeryLink

/-!
# Surgery maps and oriented Dehn surgery

* `Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap`: a 3-manifold is obtained by Dehn
  surgery exactly when some map of the ambient manifold into it is a surgery map; the new solid
  tori of a Dehn surgery of 3-manifolds are embedded.
* `Manifold3.IsSurgeryMap.isOrientedDehnSurgery`: a surgery map exhibits a Dehn surgery.
* `Manifold3.IsSurgeryMap.injOn`, `Manifold3.IsSurgeryMap.continuousOn`: a surgery map is
  injective and continuous on the complement of the link.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {n : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M]
  {oY : Manifold.Orientation (𝓡 3) Y} {L : Knot.Link (𝓡 3) Y n} {T : Knot.Tube L}
  {p q : Fin n → ℤ} {oM : Manifold.Orientation I' M} {g : Y → M}

/-- A surgery map exhibits its target as the result of the surgery. -/
theorem IsSurgeryMap.isOrientedDehnSurgery (hg : IsSurgeryMap oY T p q oM g) :
    IsOrientedDehnSurgery oY T p q oM := by
  obtain ⟨h1, h2, h, r, s, a1, a2, a3, a4, a5, a6, a7, a8, -⟩ := hg
  exact ⟨h1, h2, fun y : L.complement => g y, h, r, s, a1, a2, a3, a4, a5, a6, a7, a8⟩

/-- A surgery map is injective on the complement of the link. -/
theorem IsSurgeryMap.injOn (hg : IsSurgeryMap oY T p q oM g) :
    Set.InjOn g (L.complement : Set Y) := by
  obtain ⟨-, -, h, r, s, hemb, -⟩ := hg
  intro x hx y hy hxy
  exact congrArg Subtype.val (hemb.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)

/-- A surgery map is continuous on the complement of the link. -/
theorem IsSurgeryMap.continuousOn (hg : IsSurgeryMap oY T p q oM g) :
    ContinuousOn g (L.complement : Set Y) := by
  obtain ⟨-, -, h, r, s, hemb, -⟩ := hg
  exact continuousOn_iff_continuous_domRestrict.2 hemb.continuous

/-- **Surgery maps and oriented Dehn surgery.**  An oriented 3-manifold is obtained from
`(Y, oY)` by Dehn surgery along a tube exactly when some map from `Y` to it is a surgery map: an
embedding of the link complement extends to a map of `Y`, in any way, and the new solid tori of
a Dehn surgery of 3-manifolds are embedded, pairwise disjoint, with cores outside the image of
the link complement. -/
theorem isOrientedDehnSurgery_iff_exists_isSurgeryMap {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (oY : Manifold.Orientation (𝓡 3) Y) {L : Knot.Link (𝓡 3) Y n} (T : Knot.Tube L)
    (p q : Fin n → ℤ) (oM : Manifold.Orientation (𝓡 3) M) :
    IsOrientedDehnSurgery oY T p q oM ↔ ∃ g : Y → M, IsSurgeryMap oY T p q oM g := by
  classical
  constructor
  · rintro ⟨h1, h2, e, h, r, s, h3⟩
    -- a point of `Y` goes to `M`: through `e` off the link, anywhere on the link
    have hne : ∀ y : Y, y ∉ L.complement → Nonempty M := by
      intro y hy
      have hy' : y ∈ L.carrier := by
        by_contra hc
        exact hy hc
      obtain ⟨i, -⟩ := Set.mem_iUnion.1 hy'
      exact ⟨h i (0, 0)⟩
    let g : Y → M := fun y =>
      if hy : y ∈ L.complement then e ⟨y, hy⟩ else Classical.choice (hne y hy)
    have hge : (fun y : L.complement => g y) = e := by
      funext y
      show (if hy : (y : Y) ∈ L.complement then e ⟨y, hy⟩ else _) = e y
      rw [dif_pos y.2]
    refine ⟨g, h1, h2, h, r, s, ?_⟩
    rw [hge]
    obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h3
    refine ⟨a1, a2, a3, a4, a5, a6, a7, fun i y t u θ hy => ?_, fun i j t t' w w' hx => ?_,
      fun i t => ?_⟩
    · rw [← a8 i y t u θ hy]
      exact congrFun hge y
    · exact SurgeryData.eq_of_apply_eq a1.isEmbedding a4
        (fun i x => SurgeryData.bijective_mfderiv_of_preservesAt (a5 i x)) a7 a8 hx
    · exact SurgeryData.core_notMem_range a1.isInducing (fun i => (a4 i).continuous) a8 i t
  · rintro ⟨g, hg⟩
    exact hg.isOrientedDehnSurgery

end Manifold3
