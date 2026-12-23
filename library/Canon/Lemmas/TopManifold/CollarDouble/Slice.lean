/-
The part of the collar of a double over a subset of the equator, and its slice.
-/
import Canon.Lemmas.TopManifold.CollarDouble.Pieces
import Canon.Lemmas.SingularHomology.CarriedNear

/-!
# Thickening a subset of the equator in the collar of a double

Let `Y` be a subset of a space `X`.  The equator `Y` of the double of `X` along `Y` has the
collar `Y × (-1, 1)`, and a subset `A` of `Y` thickens to the part `A × (a, b)` of the collar
lying over it.  The thickening of a neighbourhood of a point of `Y` is a neighbourhood of the
corresponding point of the equator, the thickening is compatible with removing the lift of a
subset of `X`, and it deformation retracts onto its slice `A × {0}` along the fibres of the
collar; in particular the slice carries its homology.

## Main definitions and statements

* `TopManifold.CollarDouble.thicken Y A a b`: the part of the double between the levels `a` and
  `b` lying over a subset `A` of `Y`.
* `TopManifold.CollarDouble.thicken_mem_nhds`: the thickening of a neighbourhood of `y` is a
  neighbourhood of the point of the equator over `y`.
* `TopManifold.CollarDouble.thicken_subset_compl_lift`: thickening and the lift of a subset.
* `TopManifold.CollarDouble.equatorThicken`, `TopManifold.CollarDouble.thickenProj`: the
  inclusion of the slice `A` into the thickening and the projection of the thickening onto it.
* `TopManifold.CollarDouble.surjective_homology_equator_thicken`: the inclusion of the slice is
  surjective on homology.
-/

open Set Topology CategoryTheory AlgebraicTopology

namespace TopManifold

namespace CollarDouble

section Sets

variable {X : Type*} (Y : Set X)

/-- The thickening of a subset `A` of `Y` in the double of `X` along `Y`: the points `(x, s)`
of the double with `a < s < b` and `x` in `A`, that is, the part `A × (a, b)` of the cylinder
on `Y`. -/
def thicken (A : Set ↥Y) (a b : ℝ) : Set ↥(collarDouble Y) :=
  {z | a < z.1.2 ∧ z.1.2 < b ∧ ∃ h : z.1.1 ∈ Y, (⟨z.1.1, h⟩ : ↥Y) ∈ A}

variable {Y}

variable (Y)

/-- The point of the equator over a point of `A` lies in the thickening of `A` between two
levels of opposite signs. -/
theorem equator_mem_thicken {A : Set ↥Y} {a b : ℝ} (ha : a < 0) (hb : 0 < b) {y : ↥Y}
    (hy : y ∈ A) : equator Y y ∈ thicken Y A a b :=
  ⟨ha, hb, y.2, hy⟩

/-- The thickening of a subset of `Y` that misses `D` misses the lift of `D`. -/
theorem thicken_subset_compl_lift {D : Set X} {A : Set ↥Y}
    (hA : A ⊆ (Subtype.val ⁻¹' D : Set ↥Y)ᶜ) (a b : ℝ) : thicken Y A a b ⊆ (lift Y D)ᶜ :=
  fun _ hz hD => hA hz.2.2.snd hD

/-- The second coordinate of a point of the thickening, shrunk towards `0`, stays between the
two levels. -/
theorem shrink_mem_thicken {A : Set ↥Y} {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {z : ↥(collarDouble Y)} (hz : z ∈ thicken Y A a b) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ h : (z.1.1, (1 - t) * z.1.2) ∈ collarDouble Y,
      (⟨(z.1.1, (1 - t) * z.1.2), h⟩ : ↥(collarDouble Y)) ∈ thicken Y A a b := by
  obtain ⟨hza, hzb, hY, hA⟩ := hz
  have h1 : |(1 - t) * z.1.2| ≤ |z.1.2| := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.2 ht1)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  have h2 : a < (1 - t) * z.1.2 := by
    rcases le_total 0 z.1.2 with h | h
    · exact lt_of_lt_of_le ha (mul_nonneg (sub_nonneg.2 ht1) h)
    · nlinarith
  have h3 : (1 - t) * z.1.2 < b := by
    rcases le_total 0 z.1.2 with h | h
    · nlinarith
    · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ht1) h) hb
  exact ⟨Or.inr ⟨hY, h1.trans (abs_snd_le_one z.2)⟩, h2, h3, hY, hA⟩

section Topology

variable [TopologicalSpace X]

/-- The thickening of a neighbourhood of a point `y` of `Y`, between two levels of opposite
signs in `[-1, 1]`, is a neighbourhood of the point of the equator over `y`. -/
theorem thicken_mem_nhds {A : Set ↥Y} {a b : ℝ} (ha : -1 ≤ a) (ha0 : a < 0) (hb0 : 0 < b)
    (hb : b ≤ 1) {y : ↥Y} (hA : A ∈ 𝓝 y) : thicken Y A a b ∈ 𝓝 (equator Y y) := by
  obtain ⟨u, hu, huA⟩ := mem_nhds_subtype Y y A |>.1 hA
  have h1 : slab Y a b ∈ 𝓝 (equator Y y) :=
    (isOpen_slab Y a b).mem_nhds (equator_mem_slab Y ha0 hb0 y)
  have h2 : (fun z : ↥(collarDouble Y) => z.1.1) ⁻¹' u ∈ 𝓝 (equator Y y) :=
    (continuous_fst_val Y).continuousAt hu
  filter_upwards [h1, h2] with z hz hzu
  exact ⟨hz.1, hz.2, fst_mem_of_mem_slab ha hb hz, huA hzu⟩

/-- The inclusion of a subset `A` of `Y` as the slice at the level `0` of its thickening. -/
def equatorThicken (A : Set ↥Y) {a b : ℝ} (ha : a < 0) (hb : 0 < b) :
    C(↥A, ↥(thicken Y A a b)) :=
  ⟨fun y => ⟨equator Y y.1, equator_mem_thicken Y ha hb y.2⟩,
    ((continuous_equator Y).comp continuous_subtype_val).subtype_mk _⟩

@[simp]
theorem equatorThicken_apply (A : Set ↥Y) {a b : ℝ} (ha : a < 0) (hb : 0 < b) (y : ↥A) :
    ((equatorThicken Y A ha hb y : ↥(thicken Y A a b)) : ↥(collarDouble Y)) = equator Y y.1 :=
  rfl

/-- The projection of the thickening of `A` onto `A`, along the fibres of the collar. -/
def thickenProj (A : Set ↥Y) (a b : ℝ) : C(↥(thicken Y A a b), ↥A) :=
  ⟨fun z => ⟨⟨z.1.1.1, z.2.2.2.fst⟩, z.2.2.2.snd⟩,
    (((continuous_fst_val Y).comp continuous_subtype_val).subtype_mk _).subtype_mk _⟩

@[simp]
theorem thickenProj_apply (A : Set ↥Y) (a b : ℝ) (z : ↥(thicken Y A a b)) :
    (((thickenProj Y A a b z : ↥A) : ↥Y) : X) = z.1.1.1 :=
  rfl

/-- The projection is a left inverse of the inclusion of the slice. -/
@[simp]
theorem thickenProj_equatorThicken (A : Set ↥Y) {a b : ℝ} (ha : a < 0) (hb : 0 < b) (y : ↥A) :
    thickenProj Y A a b (equatorThicken Y A ha hb y) = y :=
  rfl

/-- **The thickening deformation retracts onto its slice.**  The projection of the thickening
of `A` onto `A` followed by the inclusion of the slice is homotopic to the identity, by
shrinking the collar coordinate. -/
theorem equatorThicken_comp_thickenProj_homotopic (A : Set ↥Y) {a b : ℝ} (ha : a < 0)
    (hb : 0 < b) :
    ((equatorThicken Y A ha hb).comp (thickenProj Y A a b)).Homotopic
      (ContinuousMap.id ↥(thicken Y A a b)) := by
  refine ContinuousMap.Homotopic.symm ⟨?_⟩
  exact
    { toFun := fun p => ⟨⟨(p.2.1.1.1, (1 - (p.1 : ℝ)) * p.2.1.1.2),
          (shrink_mem_thicken Y ha hb p.2.2 p.1.2.1 p.1.2.2).fst⟩,
          (shrink_mem_thicken Y ha hb p.2.2 p.1.2.1 p.1.2.2).snd⟩
      continuous_toFun := by
        refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _) _
        · exact (continuous_fst_val Y).comp (continuous_subtype_val.comp continuous_snd)
        · exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            ((continuous_snd_val Y).comp (continuous_subtype_val.comp continuous_snd))
      map_zero_left := fun _ => Subtype.ext (Subtype.ext (Prod.ext rfl (by simp)))
      map_one_left := fun _ => Subtype.ext (Subtype.ext (Prod.ext rfl (by simp))) }

end Topology

end Sets

section Homology

variable {X : Type} [TopologicalSpace X] (Y : Set X) {R : Type} [CommRing R]
  (M : ModuleCat.{0} R)

/-- **The slice carries the homology of the thickening.**  For a subset `A` of `Y` and levels
`a < 0 < b`, the inclusion of `A` as the slice at the level `0` of its thickening `A × (a, b)`
in the double is surjective on homology in every degree. -/
theorem surjective_homology_equator_thicken (A : Set ↥Y) {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    (n : ℕ) :
    Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} R) n).obj M).map
      (TopCat.ofHom (equatorThicken Y A ha hb))).hom :=
  SingularHomology.surjective_homology_of_homotopic M (equatorThicken Y A ha hb)
    (thickenProj Y A a b) (equatorThicken_comp_thickenProj_homotopic Y A ha hb) n

end Homology

end CollarDouble

end TopManifold
