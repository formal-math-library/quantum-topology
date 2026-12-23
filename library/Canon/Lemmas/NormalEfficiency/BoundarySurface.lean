/-
The boundary of an ideal triangulation as a union of normal triangles.
-/
import Canon.Lemmas.Checks.NormalSurface.Manifold
import Canon.Lemmas.NormalEfficiency.TruncatedInclusion
import Canon.ThreeDIndex.PeripheralClass

/-!
# The boundary of an ideal triangulation

The truncation triangles of an ideal triangulation are disjoint normal triangles.  So the boundary
surface that they form has all properties of a normal surface, except that it does not lie in the
interior.

## Main results

* `ComparisonTheorems.NormalEfficiency.isNormalPieces_truncationSurface`: the discs.
* `ComparisonTheorems.NormalEfficiency.isClosedManifold_truncationSurface`: the boundary is a closed
  surface.
-/

open Set TuraevViro GluedTetrahedra

namespace ComparisonTheorems.NormalEfficiency

open _root_.NormalSurface

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The points of a tetrahedron on the boundary surface are those of its truncation triangles. -/
theorem mem_truncationSurface_iff_exists (t : T.Tet)
    (x : TuraevViro.truncatedTetrahedron (T.ideal t)) :
    T.homeo (Quot.mk _ ⟨t, x⟩) ∈ T.truncationSurface ↔
      ∃ a, T.ideal t a ∧ (x : Fin 4 → ℝ) a = 2 / 3 := by
  constructor
  · rintro ⟨s, a, y, ha, hy, h⟩
    let P (p : Σ t, TuraevViro.truncatedTetrahedron (T.ideal t)) : Prop :=
      ∃ a, T.ideal p.1 a ∧ (p.2 : Fin 4 → ℝ) a = 2 / 3
    have hP : ∀ p q, GlueStep T.side T.perm T.ideal p q → P p = P q := by
      rintro ⟨s, y⟩ ⟨s', y'⟩ ⟨f, hs, h0, hs', hy'⟩
      dsimp only at hs h0 hs' hy'
      subst hs hs'
      have hne : ∀ b, (y : Fin 4 → ℝ) b = 2 / 3 → b ≠ (T.side (f, false)).2 := by
        rintro b hb rfl
        rw [h0] at hb
        norm_num at hb
      refine propext ⟨fun ⟨b, hb, hyb⟩ => ⟨T.perm f b, (T.ideal_perm f b (hne b hyb)).2 hb, ?_⟩,
        fun ⟨b, hb, hyb⟩ => ⟨(T.perm f).symm b, ?_, ?_⟩⟩
      · simpa [hy'] using hyb
      · have hb' := hne ((T.perm f).symm b) (by simpa [hy'] using hyb)
        rw [← T.ideal_perm f _ hb']
        simpa using hb
      · simpa [hy'] using hyb
    exact (congrArg (Quot.lift P hP) (T.homeo.injective h)).mp ⟨a, ha, hy⟩
  · rintro ⟨a, ha, hx⟩
    exact ⟨t, a, x, ha, hx, rfl⟩

/-- Cutting a tetrahedron parallel to the face opposite to a vertex gives a normal triangle. -/
theorem isDiscSeparating_coord_eq (a : Fin 4) {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    IsDiscSeparating {a} {x | (x : Fin 4 → ℝ) a = r} := by
  refine ⟨Homeomorph.refl _, fun i => if i = a then r - 1 else r, fun _ _ => Iff.rfl,
    fun i hi => ?_, fun i hi => ?_, ?_⟩
  · simp only [Finset.mem_singleton.1 hi, if_true]
    linarith
  · simpa only [if_neg (Finset.mem_singleton.not.1 hi)]
  · have hx : ∀ x : stdSimplex ℝ (Fin 4), affineValue (fun i => if i = a then r - 1 else r) x =
        r - (x : Fin 4 → ℝ) a := fun x => by
      have h1 : ∑ i, (x : Fin 4 → ℝ) i = 1 := x.2.2
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h1
      rw [affineValue, ← Finset.add_sum_erase _ _ (Finset.mem_univ a), if_pos rfl,
        Finset.sum_congr rfl fun i hi => by rw [if_neg (Finset.ne_of_mem_erase hi)],
        ← Finset.mul_sum]
      linear_combination r * h1
    simp only [hx, sub_eq_zero, eq_comm (a := r)]
    exact (image_id _).symm

/-- Two coordinates of a point of the tetrahedron add up to at most one. -/
theorem add_coord_le_one (x : stdSimplex ℝ (Fin 4)) {a b : Fin 4} (hab : a ≠ b) :
    (x : Fin 4 → ℝ) a + (x : Fin 4 → ℝ) b ≤ 1 := by
  have h : ∑ i ∈ {a, b}, (x : Fin 4 → ℝ) i ≤ ∑ i, (x : Fin 4 → ℝ) i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => x.2.1 i
  rwa [Finset.sum_pair hab, show ∑ i, (x : Fin 4 → ℝ) i = 1 from x.2.2] at h

/-- The cuts at two vertices do not meet if they are nearer to the vertices than to the middle. -/
theorem disjoint_coord_eq {a b : Fin 4} (hab : a ≠ b) {r : ℝ} (hr : 1 / 2 < r) :
    Disjoint {x : stdSimplex ℝ (Fin 4) | (x : Fin 4 → ℝ) a = r} {x | (x : Fin 4 → ℝ) b = r} :=
  Set.disjoint_left.2 fun x (ha : (x : Fin 4 → ℝ) a = r) (hb : (x : Fin 4 → ℝ) b = r) => by
    have := add_coord_le_one x hab
    linarith

/-- The truncation triangles of a tetrahedron are disjoint normal triangles. -/
theorem isNormalPieces_truncationSurface (t : T.Tet) :
    IsNormalPieces {x : stdSimplex ℝ (Fin 4) |
      ∃ hx : (x : Fin 4 → ℝ) ∈ TuraevViro.truncatedTetrahedron (T.ideal t),
        T.homeo (Quot.mk _ ⟨t, x, hx⟩) ∈ T.truncationSurface} := by
  refine ⟨(fun a => {x | (x : Fin 4 → ℝ) a = 2 / 3}) '' {a | T.ideal t a},
    (toFinite _).image _, ?_, ?_, ?_⟩
  · rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ hne
    exact disjoint_coord_eq (fun e => hne (by rw [e])) (by norm_num)
  · rintro _ ⟨a, -, rfl⟩
    exact (isDiscSeparating_coord_eq a (by norm_num) (by norm_num)).isNormalDisc
      (Finset.singleton_nonempty a) (by fin_cases a <;> decide)
  · ext x
    simp only [sUnion_image, mem_iUnion, mem_ofPred_eq, exists_prop,
      mem_truncationSurface_iff_exists]
    refine ⟨fun ⟨a, ha, hx⟩ => ⟨⟨x.2, fun b _ => ?_⟩, a, ha, hx⟩, fun ⟨_, h⟩ => h⟩
    rcases eq_or_ne a b with rfl | hab
    · exact hx.le
    · have := add_coord_le_one x hab
      linarith

/-- The boundary of an ideal triangulation is a closed surface. -/
theorem isClosedManifold_truncationSurface :
    TopManifold.IsClosedManifold 2 T.truncationSurface := by
  obtain ⟨g, hg⟩ := T.exists_tetrahedralGluing
  refine (TetrahedralGluing.Checks.isClosedManifold_of_isNormalSurface (g := g)
    (S := inclusion hg '' T.truncationSurface) fun t => ?_).of_homeomorph
    ((isClosedEmbedding_inclusion hg).isEmbedding.homeomorphImage _).symm
  rw [tetrahedronPart_image_inclusion]
  exact isNormalPieces_truncationSurface t

end ComparisonTheorems.NormalEfficiency
