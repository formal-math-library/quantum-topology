/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.VectorBundle.StableLinearGroup

/-!
# Stable frames of a manifold with a `G`-structure

A `G`-structure on the stable tangent bundle is given by frames in `GL_∞(ℝ)`, and so contains a
metric. Every `G`-structure can be had with every metric, and for a subgroup `G` of `O` it is
determined by its frames.

## Main results

* `Manifold.StableFrames.equiv_iff`: the frames determine the structure.
* `Manifold.StableFrames.exists_of_metric`: change of the metric.
* `Manifold.StableFrames.exists_equiv_of_metric`: there are as many structures with one metric as
  with any other.
* `Manifold.StableFrames.nonempty_iso`: the principal `O`-bundles of all metrics are isomorphic.
* `Manifold.StableFrames.nonempty_special_iff`: a manifold with a metric has an `SO`-structure if
  and only if it is orientable.
-/

open Matrix (StableGeneralLinearGroup)
open StableOrthogonalGroup (toGL)
open scoped Manifold Topology

namespace Manifold.StableFrames

private theorem toGL_one : toGL 1 = 1 :=
  map_one StableOrthogonalGroup.toGLHom

private theorem toGL_mul (k l : StableOrthogonalGroup) : toGL (k * l) = toGL k * toGL l :=
  map_mul StableOrthogonalGroup.toGLHom k l

private theorem toGL_mul_toGL_inv (k : StableOrthogonalGroup) : toGL k * toGL k⁻¹ = 1 := by
  rw [← toGL_mul, mul_inv_cancel, toGL_one]

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M]

section Coordinates

variable {i j k : atlas H M} {y : M}

private theorem tangentCoordMatrix_eq (i j : atlas H M) (y : M) :
    tangentCoordMatrix I M i j y =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
        ((tangentBundleCore I M).coordChange i j y :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
  ext r s
  simp [tangentCoordMatrix, LinearMap.toMatrix_apply]

/-- The tangent coordinate matrices compose. -/
theorem tangentCoordMatrix_mul (hi : y ∈ i.1.source) (hj : y ∈ j.1.source)
    (hk : y ∈ k.1.source) :
    tangentCoordMatrix I M j k y * tangentCoordMatrix I M i j y =
      tangentCoordMatrix I M i k y := by
  rw [tangentCoordMatrix_eq, tangentCoordMatrix_eq, tangentCoordMatrix_eq, ← LinearMap.toMatrix_mul]
  congr 1
  ext v : 1
  exact (tangentBundleCore I M).coordChange_comp i j k y ⟨⟨hi, hj⟩, hk⟩ v

/-- The tangent coordinate matrix from a chart to itself is `1`. -/
theorem tangentCoordMatrix_self (hi : y ∈ i.1.source) : tangentCoordMatrix I M i i y = 1 := by
  rw [tangentCoordMatrix_eq, ← LinearMap.toMatrix_id (EuclideanSpace.basisFun (Fin n) ℝ).toBasis]
  congr 1
  ext v : 1
  exact (tangentBundleCore I M).coordChange_self i y hi v

/-- On the common domain of two charts `tangentCoordGL` is the tangent coordinate change. -/
theorem tangentCoordGL_coe (hi : y ∈ i.1.source) (hj : y ∈ j.1.source) :
    (tangentCoordGL I M i j y : Matrix (Fin n) (Fin n) ℝ) = tangentCoordMatrix I M i j y := by
  have h : IsUnit (tangentCoordMatrix I M i j y) :=
    ⟨⟨tangentCoordMatrix I M i j y, tangentCoordMatrix I M j i y,
      (tangentCoordMatrix_mul hj hi hj).trans (tangentCoordMatrix_self hj),
      (tangentCoordMatrix_mul hi hj hi).trans (tangentCoordMatrix_self hi)⟩, rfl⟩
  rw [tangentCoordGL, dif_pos h, IsUnit.unit_spec]

variable (I) in
/-- The stable tangent coordinate change. -/
private noncomputable def τ (i j : atlas H M) (y : M) : StableGeneralLinearGroup ℝ :=
  StableGeneralLinearGroup.of ℝ n (tangentCoordGL I M i j y)

private theorem τ_mul (hi : y ∈ i.1.source) (hj : y ∈ j.1.source) (hk : y ∈ k.1.source) :
    τ I j k y * τ I i j y = τ I i k y := by
  rw [τ, τ, ← map_mul]
  congr 1
  ext1
  rw [Units.val_mul, tangentCoordGL_coe hj hk, tangentCoordGL_coe hi hj, tangentCoordGL_coe hi hk,
    tangentCoordMatrix_mul hi hj hk]

private theorem det_τ (hi : y ∈ i.1.source) (hj : y ∈ j.1.source) :
    (τ I i j y).det = (tangentCoordMatrix I M i j y).det :=
  congrArg Matrix.det (tangentCoordGL_coe hi hj)

private theorem continuousOn_tangentCoordMatrix (i j : atlas H M) :
    ContinuousOn (tangentCoordMatrix I M i j) (i.1.source ∩ j.1.source) := by
  refine continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => ?_
  have hev : Continuous fun f : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) =>
      f (EuclideanSpace.single b 1) a :=
    (continuous_apply a).comp (PiLp.continuous_ofLp 2 _ |>.comp
      ((ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single b 1)).continuous))
  exact hev.comp_continuousOn ((tangentBundleCore I M).continuousOn_coordChange i j)

private theorem continuousOn_τ (i j : atlas H M) :
    ContinuousOn (τ I i j) (i.1.source ∩ j.1.source) := by
  have hinv (y : M) (hi : y ∈ i.1.source) (hj : y ∈ j.1.source) :
      tangentCoordGL I M j i y = (tangentCoordGL I M i j y)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    ext1
    rw [Units.val_mul, tangentCoordGL_coe hi hj, tangentCoordGL_coe hj hi,
      tangentCoordMatrix_mul hi hj hi, tangentCoordMatrix_self hi, Units.val_one]
  refine (StableGeneralLinearGroup.isClosedEmbedding_of n).continuous.comp_continuousOn ?_
  rw [continuousOn_iff_continuous_domRestrict, Units.continuous_iff]
  exact ⟨(continuousOn_tangentCoordMatrix i j).domRestrict.congr fun y =>
    (tangentCoordGL_coe y.2.1 y.2.2).symm,
    ((continuousOn_tangentCoordMatrix j i).mono fun _ h => h.symm).domRestrict.congr fun y =>
      (tangentCoordGL_coe y.2.2 y.2.1).symm.trans (congrArg Units.val (hinv y y.2.1 y.2.2))⟩

end Coordinates

variable {G : Type*} [Group G] [TopologicalSpace G] {ρ : G →ₜ* StableOrthogonalGroup}

/-- **For a subgroup `G` of `O` the frames determine the `G`-structure.** -/
theorem equiv_iff (hρ : Topology.IsEmbedding ρ) (r r' : TangentReduction I M ρ) :
    TangentReduction.Equiv I M r r' ↔ ∀ y, ∃ g, r'.frame y y * toGL (ρ g) =
      StableGeneralLinearGroup.of ℝ n (tangentCoordGL I M (r.chart y) (r'.chart y) y) *
        r.frame y y := by
  refine ⟨fun ⟨e, he⟩ y => ⟨_, he y y (r.mem_U y) (r'.mem_U y)⟩, fun h => ?_⟩
  choose g hg using h
  have key (a y : M) (ha : y ∈ r.U a) (ha' : y ∈ r'.U a) :
      r'.frame a y * toGL (ρ (r'.transition y a y * g y * r.transition a y y)) =
        τ I (r.chart a) (r'.chart a) y * r.frame a y := by
    have sa := r.U_subset a ha
    have sa' := r'.U_subset a ha'
    have sy := r.U_subset y (r.mem_U y)
    have sy' := r'.U_subset y (r'.mem_U y)
    have h1 : _ = τ I (r'.chart y) (r'.chart a) y * r'.frame y y := r'.spec y a y (r'.mem_U y) ha'
    have h2 : _ = τ I (r.chart a) (r.chart y) y * r.frame a y := r.spec a y y ha (r.mem_U y)
    have h3 : _ = τ I (r.chart y) (r'.chart y) y * r.frame y y := hg y
    rw [map_mul, map_mul, toGL_mul, toGL_mul, ← mul_assoc, ← mul_assoc, h1,
      mul_assoc _ (r'.frame y y), h3, ← mul_assoc, τ_mul sy sy' sa', mul_assoc, h2, ← mul_assoc,
      τ_mul sa sy sa']
  have := StableGeneralLinearGroup.isTopologicalGroup
  refine ⟨{ gauge := fun a y => r'.transition y a y * g y * r.transition a y y
            continuousOn_gauge := fun a => ?_
            transition_eq := fun a b y ha ha' hb hb' => ?_ }, key⟩
  · refine (StableOrthogonalGroup.isClosedEmbedding_toGL.isEmbedding.comp
      hρ).isInducing.continuousOn_iff.2 ?_
    refine (((r'.continuousOn_frame a).mono fun _ h => h.2).inv.mul
      (((continuousOn_τ (I := I) (r.chart a) (r'.chart a)).mono fun y h =>
        ⟨r.U_subset a h.1, r'.U_subset a h.2⟩).mul
          ((r.continuousOn_frame a).mono fun _ h => h.1))).congr fun y h => ?_
    exact eq_inv_mul_of_mul_eq (key a y h.1 h.2)
  · rw [eq_mul_inv_iff_mul_eq, ← mul_assoc, ← mul_assoc,
      r'.transition_comp y a b y (r'.mem_U y) ha' hb', mul_assoc _ (r.transition b y y),
      r.transition_comp a b y y ha hb (r.mem_U y)]

section Metric

variable (r : TangentReduction I M ρ)
  (s : TangentReduction I M (ContinuousMonoidHom.id StableOrthogonalGroup))

/-- The orthogonal part of the frame of `r` in that of `s`. -/
private noncomputable def turn (a y : M) : StableOrthogonalGroup :=
  ((s.frame a y)⁻¹ * (τ I (r.chart a) (s.chart a) y * r.frame a y)).orthogonalPart

variable {r s}

private theorem turn_mul {a b y : M} (ha : y ∈ r.U a) (ha' : y ∈ s.U a) (hb : y ∈ r.U b)
    (hb' : y ∈ s.U b) :
    turn r s b y * ρ (r.transition a b y) = s.transition a b y * turn r s a y := by
  have ra := r.U_subset a ha
  have sa := s.U_subset a ha'
  have rb := r.U_subset b hb
  have sb := s.U_subset b hb'
  have h1 := StableGeneralLinearGroup.orthogonalPart_mul_mul 1 (ρ (r.transition a b y))
    ((s.frame b y)⁻¹ * (τ I (r.chart b) (s.chart b) y * r.frame b y))
  have h2 := StableGeneralLinearGroup.orthogonalPart_mul_mul (s.transition a b y) 1
    ((s.frame a y)⁻¹ * (τ I (r.chart a) (s.chart a) y * r.frame a y))
  have h3 : r.frame b y * toGL (ρ (r.transition a b y)) =
    τ I (r.chart a) (r.chart b) y * r.frame a y := r.spec a b y ha hb
  have h4 : s.frame b y * toGL (s.transition a b y) =
    τ I (s.chart a) (s.chart b) y * s.frame a y := s.spec a b y ha' hb'
  rw [toGL_one, one_mul, one_mul] at h1
  rw [toGL_one, mul_one, mul_one] at h2
  refine h1.symm.trans ((congrArg _ ?_).trans h2)
  rw [mul_assoc, mul_assoc, h3, ← mul_assoc (τ _ _ _ _), τ_mul ra rb sb, inv_mul_eq_iff_eq_mul,
    ← mul_assoc, ← mul_assoc, h4, mul_assoc _ (s.frame a y), mul_inv_cancel, mul_one, ← mul_assoc,
    τ_mul ra sa sb]

private theorem continuousOn_turn (a : M) : ContinuousOn (turn r s a) (r.U a ∩ s.U a) := by
  have := StableGeneralLinearGroup.isTopologicalGroup
  exact StableGeneralLinearGroup.continuous_orthogonalPart.comp_continuousOn
    (((s.continuousOn_frame a).mono fun _ h => h.2).inv.mul
      (((continuousOn_τ (r.chart a) (s.chart a)).mono fun y h =>
        ⟨r.U_subset a h.1, s.U_subset a h.2⟩).mul ((r.continuousOn_frame a).mono fun _ h => h.1)))

/-- **Every `G`-structure can be had with every metric**, on the same principal `G`-bundle. -/
theorem exists_of_metric (r : TangentReduction I M ρ)
    (s : TangentReduction I M (ContinuousMonoidHom.id StableOrthogonalGroup)) :
    ∃ r' : TangentReduction I M ρ, Nonempty (r.toGCocycle.Iso r'.toGCocycle) ∧
      ∀ y, ∃ k, r'.frame y y * toGL k =
        StableGeneralLinearGroup.of ℝ n (tangentCoordGL I M (s.chart y) (r'.chart y) y) *
          s.frame y y := by
  have := StableGeneralLinearGroup.isTopologicalGroup
  refine ⟨{ r with
    U := fun a => r.U a ∩ s.U a
    isOpen_U := fun a => (r.isOpen_U a).inter (s.isOpen_U a)
    mem_U := fun a => ⟨r.mem_U a, s.mem_U a⟩
    continuousOn_transition := fun a b => (r.continuousOn_transition a b).mono
      fun _ h => ⟨h.1.1, h.2.1⟩
    transition_self := fun a y h => r.transition_self a y h.1
    transition_comp := fun a b c y ha hb hc => r.transition_comp a b c y ha.1 hb.1 hc.1
    U_subset := fun a y h => r.U_subset a h.1
    frame := fun a y => τ I (s.chart a) (r.chart a) y * s.frame a y * toGL (turn r s a y)
    continuousOn_frame := fun a => (((continuousOn_τ (s.chart a) (r.chart a)).mono fun y h =>
      ⟨s.U_subset a h.2, r.U_subset a h.1⟩).mul ((s.continuousOn_frame a).mono fun _ h => h.2)).mul
        (StableOrthogonalGroup.isClosedEmbedding_toGL.continuous.comp_continuousOn
          (continuousOn_turn a))
    spec := fun a b y ha hb => ?_ }, ⟨{
      gauge := fun _ _ => 1
      continuousOn_gauge := fun _ => continuousOn_const
      transition_eq := fun a b y _ _ _ _ => by simp }⟩, fun y => ⟨(turn r s y y)⁻¹, ?_⟩⟩
  · have ra := r.U_subset a ha.1
    have sa := s.U_subset a ha.2
    have rb := r.U_subset b hb.1
    have sb := s.U_subset b hb.2
    have h : s.frame b y * toGL (s.transition a b y) =
      τ I (s.chart a) (s.chart b) y * s.frame a y := s.spec a b y ha.2 hb.2
    show _ = τ I _ _ _ * _
    rw [mul_assoc _ (toGL _), ← toGL_mul, turn_mul ha.1 ha.2 hb.1 hb.2, toGL_mul, ← mul_assoc,
      mul_assoc _ (s.frame b y), h, ← mul_assoc, ← mul_assoc, ← mul_assoc, τ_mul sa sb rb,
      τ_mul sa ra rb]
  · rw [mul_assoc, toGL_mul_toGL_inv, mul_one]
    rfl

/-- **The principal `O`-bundles of any two metrics are isomorphic.** -/
theorem nonempty_iso (r s : TangentReduction I M (ContinuousMonoidHom.id StableOrthogonalGroup)) :
    Nonempty (r.toGCocycle.Iso s.toGCocycle) :=
  ⟨{ gauge := turn r s
     continuousOn_gauge := continuousOn_turn
     transition_eq := fun _ _ _ ha ha' hb hb' =>
       eq_mul_inv_of_mul_eq (turn_mul ha ha' hb hb').symm }⟩

/-- The frame of `r` over `U a`, read in the chart `c`. -/
private noncomputable def read (r : TangentReduction I M ρ) (c : atlas H M) (a y : M) :
    StableGeneralLinearGroup ℝ :=
  τ I (r.chart a) c y * r.frame a y

private theorem τ_mul_read (r : TangentReduction I M ρ) {c c' : atlas H M} {a y : M}
    (hc : y ∈ c.1.source) (hc' : y ∈ c'.1.source) (ha : y ∈ r.U a) :
    τ I c c' y * read r c a y = read r c' a y := by
  rw [read, read, ← mul_assoc, τ_mul (r.U_subset a ha) hc hc']

private theorem read_mul (r : TangentReduction I M ρ) {c : atlas H M} {a b y : M}
    (hc : y ∈ c.1.source) (ha : y ∈ r.U a) (hb : y ∈ r.U b) :
    read r c b y * toGL (ρ (r.transition a b y)) = read r c a y := by
  have h : r.frame b y * toGL (ρ (r.transition a b y)) =
    τ I (r.chart a) (r.chart b) y * r.frame a y := r.spec a b y ha hb
  rw [read, read, mul_assoc, h, ← mul_assoc, τ_mul (r.U_subset a ha) (r.U_subset b hb) hc]

private theorem continuousOn_read (r : TangentReduction I M ρ) (c : atlas H M) (a : M) :
    ContinuousOn (read r c a) (c.1.source ∩ r.U a) := by
  have := StableGeneralLinearGroup.isTopologicalGroup
  exact ((continuousOn_τ (I := I) (r.chart a) c).mono fun y h => ⟨r.U_subset a h.2, h.1⟩).mul
    ((r.continuousOn_frame a).mono fun _ h => h.2)

variable {s s' : TangentReduction I M (ContinuousMonoidHom.id StableOrthogonalGroup)}

/-- The automorphism of the stable tangent space at `y`, read in the chart `c`, that carries the
metric `s` to the metric `s'`. -/
private noncomputable def carry (e : s.toGCocycle.Iso s'.toGCocycle) (c : atlas H M) (a y : M) :
    StableGeneralLinearGroup ℝ :=
  read s' c a y * toGL (e.gauge a y) * (read s c a y)⁻¹

private theorem carry_eq (e : s.toGCocycle.Iso s'.toGCocycle) {c : atlas H M} {a b y : M}
    (hc : y ∈ c.1.source) (ha : y ∈ s.U a) (ha' : y ∈ s'.U a) (hb : y ∈ s.U b)
    (hb' : y ∈ s'.U b) : carry e c b y = carry e c a y := by
  have h1 : read s c b y * toGL (s.transition a b y) = read s c a y := read_mul s hc ha hb
  have h2 : read s' c b y * toGL (s'.transition a b y) = read s' c a y := read_mul s' hc ha' hb'
  have h3 : toGL (s'.transition a b y) * toGL (e.gauge a y) =
      toGL (e.gauge b y) * toGL (s.transition a b y) := by
    rw [← toGL_mul, ← toGL_mul, e.transition_eq a b y ha ha' hb hb', inv_mul_cancel_right]
  rw [carry, carry, ← h1, ← h2, mul_inv_rev, mul_assoc _ (toGL (s'.transition a b y)), h3]
  group

private theorem carry_mul_τ (e : s.toGCocycle.Iso s'.toGCocycle) {c c' : atlas H M} {a y : M}
    (hc : y ∈ c.1.source) (hc' : y ∈ c'.1.source) (ha : y ∈ s.U a) (ha' : y ∈ s'.U a) :
    carry e c' a y * τ I c c' y = τ I c c' y * carry e c a y := by
  rw [carry, carry, ← τ_mul_read s hc hc' ha, ← τ_mul_read s' hc hc' ha']
  group

private theorem carry_symm (e : s.toGCocycle.Iso s'.toGCocycle)
    (e' : s'.toGCocycle.Iso s.toGCocycle) {c : atlas H M} {a y : M}
    (h : e'.gauge a y * e.gauge a y = 1) : carry e' c a y * carry e c a y = 1 := by
  rw [carry, carry, mul_assoc, mul_assoc (read s' c a y), inv_mul_cancel_left, ← mul_assoc,
    mul_assoc (read s c a y), ← toGL_mul, h, toGL_one, mul_one, mul_inv_cancel]

/-- The presentation `r` with its frames carried from the metric `s` to the metric `s'`. -/
private noncomputable def carried (e : s.toGCocycle.Iso s'.toGCocycle)
    (r : TangentReduction I M ρ) : TangentReduction I M ρ :=
  { r with
    frame := fun a y => carry e (r.chart a) y y * r.frame a y
    continuousOn_frame := fun a x₀ hx₀ => by
      have := StableGeneralLinearGroup.isTopologicalGroup
      have hc : ContinuousOn (carry e (r.chart a) x₀)
          ((r.chart a).1.source ∩ (s.U x₀ ∩ s'.U x₀)) :=
        (((continuousOn_read s' (r.chart a) x₀).mono fun y h => ⟨h.1, h.2.2⟩).mul
          (StableOrthogonalGroup.isClosedEmbedding_toGL.continuous.comp_continuousOn
            ((e.continuousOn_gauge x₀).mono fun y h => h.2))).mul
          ((continuousOn_read s (r.chart a) x₀).mono fun y h => ⟨h.1, h.2.1⟩).inv
      have hU := (r.isOpen_U a).mem_nhds hx₀
      have hs := ((s.isOpen_U x₀).inter (s'.isOpen_U x₀)).mem_nhds ⟨s.mem_U x₀, s'.mem_U x₀⟩
      have hc' := (hc.continuousAt
        (Filter.inter_mem (Filter.mem_of_superset hU (r.U_subset a)) hs)).mul
          ((r.continuousOn_frame a).continuousAt hU)
      refine (hc'.congr ?_).continuousWithinAt
      filter_upwards [hU, hs] with y hy hy'
      exact congrArg (· * r.frame a y)
        (carry_eq e (r.U_subset a hy) (s.mem_U y) (s'.mem_U y) hy'.1 hy'.2)
    spec := fun a b y ha hb => by
      have h : r.frame b y * toGL (ρ (r.transition a b y)) =
        τ I (r.chart a) (r.chart b) y * r.frame a y := r.spec a b y ha hb
      show _ = τ I (r.chart a) (r.chart b) y * _
      rw [mul_assoc, h, ← mul_assoc, ← mul_assoc,
        carry_mul_τ e (r.U_subset a ha) (r.U_subset b hb) (s.mem_U y) (s'.mem_U y)] }

private theorem carried_carried {e : s.toGCocycle.Iso s'.toGCocycle}
    {e' : s'.toGCocycle.Iso s.toGCocycle} (h : ∀ y, e'.gauge y y * e.gauge y y = 1)
    (r : TangentReduction I M ρ) : carried e' (carried e r) = r := by
  have hf : (carried e' (carried e r)).frame = r.frame := funext₂ fun a y => by
    show carry e' (r.chart a) y y * (carry e (r.chart a) y y * r.frame a y) = _
    rw [← mul_assoc, carry_symm e e' (h y), one_mul]
  show { r with frame := _, continuousOn_frame := _, spec := _ } = r
  cases r
  congr

private theorem equiv_carried (e : s.toGCocycle.Iso s'.toGCocycle) {r r' : TangentReduction I M ρ}
    (h : TangentReduction.Equiv I M r r') :
    TangentReduction.Equiv I M (carried e r) (carried e r') := by
  obtain ⟨g, hg⟩ := h
  refine ⟨{ g with }, fun a y ha ha' => ?_⟩
  show carry e (r'.chart a) y y * r'.frame a y * toGL (ρ (g.gauge a y)) =
    τ I (r.chart a) (r'.chart a) y * (carry e (r.chart a) y y * r.frame a y)
  have h : r'.frame a y * toGL (ρ (g.gauge a y)) = τ I (r.chart a) (r'.chart a) y * r.frame a y :=
    hg a y ha ha'
  rw [mul_assoc, h, ← mul_assoc, ← mul_assoc,
    carry_mul_τ e (r.U_subset a ha) (r'.U_subset a ha') (s.mem_U y) (s'.mem_U y)]

/-- **The metric is immaterial**: the `G`-structures with one metric correspond to those with any
other, on the same principal `G`-bundles. -/
theorem exists_equiv_of_metric (ρ : G →ₜ* StableOrthogonalGroup)
    (s s' : TangentReduction I M (ContinuousMonoidHom.id StableOrthogonalGroup)) :
    ∃ e : Quot (TangentReduction.Equiv I M (ρ := ρ)) ≃ Quot (TangentReduction.Equiv I M (ρ := ρ)),
      ∀ r, ∃ r', e (Quot.mk _ r) = Quot.mk _ r' ∧ r'.toGCocycle = r.toGCocycle ∧
        ((∀ y, ∃ k, r.frame y y * toGL k =
            StableGeneralLinearGroup.of ℝ n (tangentCoordGL I M (s.chart y) (r.chart y) y) *
              s.frame y y) ↔
          ∀ y, ∃ k, r'.frame y y * toGL k =
            StableGeneralLinearGroup.of ℝ n (tangentCoordGL I M (s'.chart y) (r'.chart y) y) *
              s'.frame y y) := by
  obtain ⟨e⟩ := nonempty_iso s s'
  have := StableOrthogonalGroup.isTopologicalGroup
  let e' : s'.toGCocycle.Iso s.toGCocycle :=
    { gauge := fun a y => (e.gauge a y)⁻¹
      continuousOn_gauge := fun a => (e.continuousOn_gauge a).inv.mono fun _ h => h.symm
      transition_eq := fun a b y ha ha' hb hb' => by
        rw [e.transition_eq a b y ha' ha hb' hb]; group }
  refine ⟨⟨Quot.map (carried e) fun _ _ => equiv_carried e,
    Quot.map (carried e') fun _ _ => equiv_carried e', ?_, ?_⟩,
    fun r => ⟨carried e r, rfl, rfl, ?_⟩⟩
  · rintro ⟨r⟩
    exact congrArg (Quot.mk _) (carried_carried (fun y => inv_mul_cancel _) r)
  · rintro ⟨r⟩
    exact congrArg (Quot.mk _) (carried_carried (fun y => mul_inv_cancel _) r)
  · have key (y : M) (k : StableOrthogonalGroup) :
        (carried e r).frame y y * toGL (k * (e.gauge y y)⁻¹) = read s' (r.chart y) y y ↔
          r.frame y y * toGL k = read s (r.chart y) y y := by
      show read s' (r.chart y) y y * toGL (e.gauge y y) * (read s (r.chart y) y y)⁻¹ *
        r.frame y y * _ = _ ↔ _
      rw [toGL_mul, eq_inv_of_mul_eq_one_right (toGL_mul_toGL_inv (e.gauge y y)), mul_assoc,
        mul_assoc, mul_assoc, mul_eq_left, ← mul_assoc, ← mul_assoc, ← mul_assoc,
        mul_inv_eq_one, mul_assoc, mul_assoc, mul_eq_left, inv_mul_eq_one, eq_comm]
    refine forall_congr' fun y => ⟨fun ⟨k, hk⟩ => ⟨_, (key y k).2 hk⟩, fun ⟨k, hk⟩ =>
      ⟨k * e.gauge y y, (key y _).1 ?_⟩⟩
    rw [mul_inv_cancel_right]
    exact hk

end Metric

section Orientation

private theorem eventually_pos {D : StableGeneralLinearGroup ℝ → ℝ} (hD : Continuous D)
    (hD0 : ∀ x, D x ≠ 0) (r : TangentReduction I M ρ) {a x₀ : M} (h : x₀ ∈ r.U a) :
    ∀ᶠ x in 𝓝 x₀, 0 < D (τ I (r.chart a) (achart H x₀) x * r.frame a x) *
      D (τ I (r.chart a) (achart H x₀) x₀ * r.frame a x₀) := by
  have := StableGeneralLinearGroup.isTopologicalGroup
  have hU := (r.isOpen_U a).mem_nhds h
  exact ((hD.continuousAt.comp (((continuousOn_τ (r.chart a) (achart H x₀)).continuousAt
    (Filter.inter_mem (Filter.mem_of_superset hU (r.U_subset a))
      ((achart H x₀).1.open_source.mem_nhds (mem_chart_source H x₀)))).mul
        ((r.continuousOn_frame a).continuousAt hU))).mul continuousAt_const).eventually
          (lt_mem_nhds (mul_self_pos.2 (hD0 _)))

/-- **A `G`-structure for a group `G` of elements of determinant `1` orients the manifold.** The
function `D` is the determinant, or another homomorphism that extends it from `GL(n, ℝ)`. -/
theorem exists_sign {D : StableGeneralLinearGroup ℝ → ℝ} (hD : Continuous D)
    (hD0 : ∀ x, D x ≠ 0) (hDmul : ∀ x y, D (x * y) = D x * D y)
    (hDof : ∀ A : GL (Fin n) ℝ,
      D (StableGeneralLinearGroup.of ℝ n A) = (A : Matrix (Fin n) (Fin n) ℝ).det)
    (hρ : ∀ g, D (toGL (ρ g)) = 1) (r : TangentReduction I M ρ) :
    ∃ s : M → ℝ, ∀ x₀, ∀ᶠ x in 𝓝 x₀,
      0 < (tangentCoordMatrix I M (achart H x) (achart H x₀) x).det * s x * s x₀ := by
  refine ⟨fun x => D (τ I (r.chart x) (achart H x) x * r.frame x x), fun x₀ => ?_⟩
  filter_upwards [eventually_pos hD hD0 r (r.mem_U x₀), (r.isOpen_U x₀).mem_nhds (r.mem_U x₀),
    (achart H x₀).1.open_source.mem_nhds (mem_chart_source H x₀)] with x h hx hx'
  have h1 := r.U_subset x₀ hx
  have h2 := r.U_subset x (r.mem_U x)
  have h3 := mem_chart_source H x
  have h4 : D (r.frame x x * _) = D (τ I (r.chart x₀) (r.chart x) x * _) :=
    congrArg D (r.spec x₀ x x hx (r.mem_U x))
  rw [hDmul, hρ, mul_one] at h4
  convert h using 2
  rw [← tangentCoordGL_coe h3 hx', ← hDof, ← hDmul]
  change D (τ I _ _ x * _) = _
  rw [← mul_assoc, τ_mul h2 h3 hx', hDmul, h4, ← hDmul, ← mul_assoc, τ_mul h1 h2 hx']

/-- **An orientation reduces an `O`-structure to `SO`**, with the frames of the same metric. -/
theorem exists_of_sign (r : TangentReduction I M (ContinuousMonoidHom.id StableOrthogonalGroup))
    {s : M → ℝ} (hs : ∀ x₀, ∀ᶠ x in 𝓝 x₀,
      0 < (tangentCoordMatrix I M (achart H x) (achart H x₀) x).det * s x * s x₀) :
    ∃ r' : TangentReduction I M StableSpecialOrthogonalGroup.inclusion, r'.chart = r.chart ∧
      ∀ y, ∃ k, r'.frame y y * toGL k = r.frame y y := by
  have := StableOrthogonalGroup.isTopologicalGroup
  have := StableGeneralLinearGroup.isTopologicalGroup
  obtain ⟨κ, hκ⟩ := StableOrthogonalGroup.exists_det_toGL_eq_neg_one
  -- the sign of the frame over `U a`
  let δ (a y : M) : ℝ := (τ I (r.chart a) (achart H y) y * r.frame a y).det * s y
  have hs0 (y : M) : s y ≠ 0 := fun h0 => by simpa [h0] using (hs y).self_of_nhds
  have hδ0 (a y : M) : δ a y ≠ 0 := mul_ne_zero (StableGeneralLinearGroup.det_ne_zero _) (hs0 y)
  have hδ (a b y : M) (ha : y ∈ r.U a) (hb : y ∈ r.U b) :
      (toGL (r.transition a b y)).det * δ b y = δ a y := by
    have h : r.frame b y * toGL (r.transition a b y) = τ I (r.chart a) (r.chart b) y * _ :=
      r.spec a b y ha hb
    show _ * (_ * s y) = _ * s y
    rw [mul_left_comm, ← mul_assoc, ← map_mul, mul_assoc (τ _ _ _ _), h, ← mul_assoc,
      τ_mul (r.U_subset a ha) (r.U_subset b hb) (mem_chart_source H y)]
  classical
  let ε (a y : M) : StableOrthogonalGroup := if 0 < δ a y then 1 else κ
  have hε (a : M) : ContinuousOn (ε a) (r.U a) := fun x₀ hx₀ => by
    refine (continuousAt_const.congr (f := fun _ => ε a x₀) ?_).continuousWithinAt
    filter_upwards [hs x₀, eventually_pos StableGeneralLinearGroup.continuous_det
      StableGeneralLinearGroup.det_ne_zero r hx₀, (r.isOpen_U a).mem_nhds hx₀,
      (achart H x₀).1.open_source.mem_nhds (mem_chart_source H x₀)] with x h1 h2 hx hx'
    have h3 : x ∈ (achart H x).1.source := mem_chart_source H x
    refine if_congr (pos_iff_pos_of_mul_pos (pos_of_mul_pos_right ((mul_pos h1 h2).trans_eq ?_)
      (mul_self_nonneg (τ I (achart H x) (achart H x₀) x).det))).symm rfl rfl
    rw [← τ_mul (r.U_subset a hx) h3 hx', mul_assoc (τ _ _ _ _), map_mul, ← det_τ h3 hx']
    show _ = _ * (_ * s x * (_ * s x₀))
    ring
  have hdet (a y : M) : 0 < (toGL (ε a y)).det * δ a y := by
    rcases lt_or_gt_of_ne (hδ0 a y) with h | h
    · rw [show ε a y = κ from if_neg h.not_gt, hκ]
      linarith
    · rw [show ε a y = 1 from if_pos h, toGL_one, map_one, one_mul]
      exact h
  let t (a b y : M) := (ε b y)⁻¹ * r.transition a b y * ε a y
  have ht (a b y : M) : ε b y * t a b y = r.transition a b y * ε a y := by
    show ε b y * ((ε b y)⁻¹ * _ * _) = _
    rw [mul_assoc (ε b y)⁻¹, mul_inv_cancel_left]
  have hSO (a b y : M) :
      ∃ x, y ∈ r.U a → y ∈ r.U b → StableSpecialOrthogonalGroup.inclusion x = t a b y := by
    by_cases h : y ∈ r.U a ∧ y ∈ r.U b
    · refine (StableSpecialOrthogonalGroup.exists_inclusion_eq_iff.2
        ((t a b y).det_toGL.resolve_right fun h' => ?_)).imp fun _ hx _ _ => hx
      have h1 := congrArg (fun k => (toGL k).det) (ht a b y)
      simp only [toGL_mul, map_mul, h'] at h1
      have h2 := hdet a y
      have h3 := hdet b y
      rw [← hδ a b y h.1 h.2, mul_left_comm, ← mul_assoc, ← h1] at h2
      linarith
    · exact ⟨1, fun ha hb => (h ⟨ha, hb⟩).elim⟩
  choose q hq using hSO
  have hi := StableSpecialOrthogonalGroup.isClosedEmbedding_inclusion
  refine ⟨{ r with
    transition := q
    continuousOn_transition := fun a b => hi.isInducing.continuousOn_iff.2 ?_
    transition_self := fun a y h => hi.injective ?_
    transition_comp := fun a b c y ha hb hc => hi.injective ?_
    frame := fun a y => r.frame a y * toGL (ε a y)
    continuousOn_frame := fun a => (r.continuousOn_frame a).mul
      (StableOrthogonalGroup.isClosedEmbedding_toGL.continuous.comp_continuousOn (hε a))
    spec := fun a b y ha hb => ?_ }, rfl, fun y => ⟨(ε y y)⁻¹, ?_⟩⟩
  · exact ((((hε b).mono fun _ h => h.2).inv.mul (r.continuousOn_transition a b)).mul
      ((hε a).mono fun _ h => h.1)).congr fun y h => hq a b y h.1 h.2
  · refine (hq a a y h h).trans (Eq.trans ?_ (map_one _).symm)
    show (ε a y)⁻¹ * r.transition a a y * ε a y = 1
    rw [r.transition_self a y h, mul_one, inv_mul_cancel]
  · rw [map_mul, hq b c y hb hc, hq a b y ha hb, hq a c y ha hc]
    show (ε c y)⁻¹ * _ * ε b y * ((ε b y)⁻¹ * _ * ε a y) = (ε c y)⁻¹ * _ * ε a y
    rw [← r.transition_comp a b c y ha hb hc]
    group
  · rw [hq a b y ha hb, mul_assoc, ← toGL_mul, ht, toGL_mul, ← mul_assoc, ← mul_assoc]
    exact congrArg (· * toGL (ε a y)) (r.spec a b y ha hb)
  · rw [mul_assoc, toGL_mul_toGL_inv, mul_one]

/-- **A manifold with a metric has an `SO`-structure if and only if it is orientable.** -/
theorem nonempty_special_iff
    (r : TangentReduction I M (ContinuousMonoidHom.id StableOrthogonalGroup)) :
    Nonempty (TangentReduction I M StableSpecialOrthogonalGroup.inclusion) ↔
      ∃ s : M → ℝ, ∀ x₀, ∀ᶠ x in 𝓝 x₀,
        0 < (tangentCoordMatrix I M (achart H x) (achart H x₀) x).det * s x * s x₀ :=
  ⟨fun ⟨r'⟩ => exists_sign StableGeneralLinearGroup.continuous_det
    StableGeneralLinearGroup.det_ne_zero (map_mul _) (fun _ => rfl)
    (fun g => StableSpecialOrthogonalGroup.exists_inclusion_eq_iff.1 ⟨g, rfl⟩) r',
    fun ⟨_, hs⟩ => (exists_of_sign r hs).nonempty⟩

end Orientation

end Manifold.StableFrames
