/-
Bundles over orbifolds in common gauges.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormAlgebraMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Deriv

/-!
# Common gauges

The gauges of a bundle are those of the metric frame.  So two bundles over one orbifold may have
different gauges.  Over the intersections of their domains both have gauges.

## Main definitions

* `FurtherProofs.Orbifold.MetricFrame.refine`: a metric frame with smaller gauges.
* `FurtherProofs.Orbifold.QuaternionBundle.refine`,
  `FurtherProofs.Orbifold.QuaternionBundle.refineRight`: two bundles in common gauges.
-/

open scoped Manifold ContDiff Quaternion Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} (T T' : MetricFrame I M n)

/-- The frame `T` with gauges over the intersections of the domains of the gauges of `T` and `T'`.
-/
def MetricFrame.refine : MetricFrame I M n where
  frame := T.frame
  Index := T.Index × T'.Index
  countable_index :=
    have := T.countable_index
    have := T'.countable_index
    inferInstance
  source k := T.source k.1 ∩ T'.source k.2
  isOpen_source k := (T.isOpen_source k.1).inter (T'.isOpen_source k.2)
  exists_mem_source x := ⟨(T.index x, T'.index x), T.mem_source_index x, T'.mem_source_index x⟩
  turn k := T.turn k.1
  turn_mem k := T.turn_mem k.1
  measurable_turn k := T.measurable_turn k.1
  isLocalFrameOn k := (T.isLocalFrameOn k.1).mono inter_subset_left

/-- The matrix of the frame `T` in the frame `T'`. -/
def MetricFrame.changeMatrix (x : M) : Matrix (Fin n) (Fin n) ℝ := T.derivMatrix T' id x

theorem MetricFrame.frame_eq_sum_changeMatrix (i : Fin n) (x : M) :
    T.frame i x = ∑ l, T.changeMatrix T' x i l • T'.frame l x := by
  have h := T.mfderiv_frame_eq_sum T' id x i
  rwa [mfderiv_id] at h

variable {T T'} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Derivatives along the frames. -/
private theorem frameDeriv_eq_sum (i : Fin n) (f : M → V) (x : M) :
    frameDeriv T.frame i f x = ∑ l, T.changeMatrix T' x i l • frameDeriv T'.frame l f x := by
  refine (congrArg (mfderiv I 𝓘(ℝ, V) f x) (T.frame_eq_sum_changeMatrix T' i x)).trans
    ((map_sum _ _ _).trans (Finset.sum_congr rfl fun l _ => ?_))
  exact map_smul (mfderiv I 𝓘(ℝ, V) f x) _ _

/-- The forms of a bundle along the other frame are smooth. -/
private theorem contMDiffOn_sum_turn (F : MetricBundle T' V) (k : T.Index) (l : T'.Index)
    (i : Fin n) (p : V) : ContMDiffOn I 𝓘(ℝ, V) ∞ (fun y => ∑ j, T.turn k y i j •
      (∑ m, T.changeMatrix T' y j m • F.form l m y) p) (T.source k ∩ T'.source l) := fun x hx => by
  have h1 : ContMDiffAt I 𝓘(ℝ, V) ∞ (fun y => ∑ m, (T.turn k y * T.changeMatrix T' y *
      (T'.turn l y)ᵀ) i m • ∑ j, T'.turn l y m j • F.form l j y p) x :=
    contMDiffAt_finsetSum fun m _ => (MetricFrame.contMDiffAt_turn_derivMatrix (j := .refl M)
      contMDiff_id.contMDiffOn contMDiff_id.contMDiffOn (mem_univ x) hx.2 hx.1 i m).smul
        ((F.contMDiffOn_form l m p).contMDiffAt ((T'.isOpen_source l).mem_nhds hx.2))
  refine (h1.congr_of_eventuallyEq (.of_forall fun y => ?_)).contMDiffWithinAt
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  rw [← sum_mul_smul, ← sum_mul_smul, Matrix.mul_assoc (T.turn k y * _),
    transpose_mul_of_mem (T'.turn_mem l y), mul_one]

/-- The bundle over the smaller domains. -/
def MetricBundle.refine (F : MetricBundle T V) (T' : MetricFrame I M n) :
    MetricBundle (T.refine T') V where
  turn k := F.turn k.1
  measurable_turn k := F.measurable_turn k.1
  contMDiffOn_turn k l p := (F.contMDiffOn_turn k.1 l.1 p).mono
    (inter_subset_inter inter_subset_left inter_subset_left)
  form k := F.form k.1
  contMDiffOn_form k i p := (F.contMDiffOn_form k.1 i p).mono inter_subset_left
  inner_form k := F.inner_form k.1
  turn_form k l i x p hk hl := F.turn_form k.1 l.1 i x p hk.1 hl.1

/-- A bundle with other frames and gauges over the smaller domains. -/
def MetricBundle.refineRight (F : MetricBundle T' V) (T : MetricFrame I M n) :
    MetricBundle (T.refine T') V where
  turn k := F.turn k.2
  measurable_turn k := F.measurable_turn k.2
  contMDiffOn_turn k l p := (F.contMDiffOn_turn k.2 l.2 p).mono
    (inter_subset_inter inter_subset_right inter_subset_right)
  form k i x := ∑ l, T.changeMatrix T' x i l • F.form k.2 l x
  contMDiffOn_form k i p := contMDiffOn_sum_turn F k.1 k.2 i p
  inner_form k i x p q := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum,
      real_inner_smul_left, real_inner_smul_right, ← Finset.sum_add_distrib, ← mul_add]
    exact Finset.sum_eq_zero fun l _ => by rw [F.inner_form, mul_zero]
  turn_form k l i x p hk hl := by
    rw [show (T.refine T').frame = T.frame from rfl, frameDeriv_eq_sum (T' := T')]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul,
      ← Finset.sum_add_distrib, ← smul_add]
    exact Finset.sum_congr rfl fun m _ => congrArg _ (F.turn_form k.2 l.2 m x p hk.2 hl.2)

namespace MetricBundle

variable [FiniteDimensional ℝ V] {f : M → V} {x : M} {i : Fin n}

/-- Covariant derivatives do not depend on the gauges. -/
theorem deriv_refine {F : MetricBundle T V} (hf : F.IsDiffAt f x) :
    (F.refine T').deriv i f x = F.deriv i f x := by
  have hk := ((T.refine T').mem_source_index x).1
  exact (F.turn _ x).injective (((F.turn _ x).apply_symm_apply _).trans (turn_deriv hk hf i).symm)

theorem isSmoothAt_refine {F : MetricBundle T V} :
    (F.refine T').IsSmoothAt f x ↔ F.IsSmoothAt f x :=
  (isSmoothAt_iff ((T.refine T').mem_source_index x).1).symm

variable {F : MetricBundle T' V}

/-- Covariant derivatives along the other frame. -/
theorem deriv_refineRight (hf : F.IsDiffAt f x) :
    (F.refineRight T).deriv i f x = ∑ l, T.changeMatrix T' x i l • F.deriv l f x := by
  have hk := ((T.refine T').mem_source_index x).2
  refine (F.turn _ x).injective (((F.turn _ x).apply_symm_apply _).trans ?_)
  rw [show (T.refine T').frame = T.frame from rfl, frameDeriv_eq_sum (T' := T')]
  simp only [map_sum, map_smul, turn_deriv hk hf, smul_add, Finset.sum_add_distrib]
  exact congrArg _ (by simp [refineRight]; rfl)

theorem isSmoothAt_refineRight : (F.refineRight T).IsSmoothAt f x ↔ F.IsSmoothAt f x :=
  (isSmoothAt_iff ((T.refine T').mem_source_index x).2).symm

end MetricBundle

end FurtherProofs.InstantonKnot

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ}

/-- The frame `T` with gauges over the intersections of the domains of the gauges of `T` and `T'`.
-/
def MetricFrame.refine (T T' : MetricFrame I X n) : MetricFrame I X n where
  cover := T.cover.refine T'.cover
  carry m k := (T.carry m k.1, T'.carry m k.2)
  mem_source_carry h hk := ⟨T.mem_source_carry h hk.1, T'.mem_source_carry h hk.2⟩
  mfderiv_gauge i h hk := T.mfderiv_gauge i h hk.1
  turn_carry h hk := T.turn_carry h hk.1

variable {T T' : MetricFrame I X n}

/-- At matched points the frames correspond in the same way. -/
theorem MetricFrame.changeMatrix_move {m : Move I X} {y : Cover I X} (h : IsMatched m y) :
    T.cover.changeMatrix T'.cover (move m y) = T.cover.changeMatrix T'.cover y := by
  refine T'.cover.eq_of_sum_smul_frame_eq (x := move m y) fun i => ?_
  rw [← T.cover.frame_eq_sum_changeMatrix, ← T.mfderiv_frame i h,
    T.cover.frame_eq_sum_changeMatrix T'.cover, map_sum]
  exact Finset.sum_congr rfl fun l _ => (map_smul _ _ _).trans (congrArg _ (T'.mfderiv_frame l h))

/-- The bundle over the smaller domains. -/
def QuaternionBundle.refine (F : QuaternionBundle T) (T' : MetricFrame I X n) :
    QuaternionBundle (T.refine T') where
  cover := F.cover.refine T'.cover
  turn_carry h hk := F.turn_carry h hk.1
  form_carry i h hk := F.form_carry i h hk.1
  turn_mul k := F.turn_mul k.1
  form_mul k := F.form_mul k.1

/-- A bundle with other frames and gauges over the smaller domains. -/
def QuaternionBundle.refineRight (F : QuaternionBundle T') (T : MetricFrame I X n) :
    QuaternionBundle (T.refine T') where
  cover := F.cover.refineRight T.cover
  turn_carry h hk := F.turn_carry h hk.2
  form_carry {m k y} i h hk := by
    show (∑ l, T.cover.changeMatrix T'.cover (move m y) i l •
      F.cover.form (T'.carry m k.2) l (move m y)) =
        ∑ l, T.cover.changeMatrix T'.cover y i l • F.cover.form k.2 l y
    rw [MetricFrame.changeMatrix_move h]
    exact Finset.sum_congr rfl fun l _ => congrArg _ (F.form_carry l h hk.2)
  turn_mul k := F.turn_mul k.2
  form_mul k i y p q := by
    show (∑ l, _ • _ : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) _ = (∑ l, _ • _ : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) _ * _ +
      _ * (∑ l, _ • _ : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]) _
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_mul, Finset.mul_sum,
      smul_mul_assoc, mul_smul_comm, ← Finset.sum_add_distrib, ← smul_add]
    exact Finset.sum_congr rfl fun l _ => congrArg _ (F.form_mul k.2 l y p q)

end FurtherProofs.Orbifold
