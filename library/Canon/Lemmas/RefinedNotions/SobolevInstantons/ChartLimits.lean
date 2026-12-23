/-
Limits of gauge transformations of a bifold bundle in its charts.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.GaugeLimitFrame
import Canon.Lemmas.GaugeAnalysis.FrameAlgebra
import Canon.Lemmas.RefinedNotions.SobolevInstantons.SpinAutomorphism
import Canon.Lemmas.FurtherProofs.Orbifold.Official.GaugeIso

/-!
# Limits of gauge transformations in the charts

Smooth unit sections of the quaternions of a bifold bundle carry a connection `B` to connections
which tend to a continuous form `C`, uniformly near each point.  If the sections have a limit too,
its rotations are of class `C¹` and carry `B` to `C`.

## Main definition

* `RefinedNotions.IsLimitSectionAt`: limits of unit sections near a point.

## Main results

* `RefinedNotions.contDiffOn_limitSection`, `RefinedNotions.carries_limitSection`: the limit.
* `RefinedNotions.isCompatible_limitSection`: it has determinant one.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb GaugeAnalysis
open FarTopology.Excision.ParallelFrame
open FurtherProofs.InstantonKnot.Official
open FurtherProofs.Orbifold.Official (IsUnitSection)

noncomputable section

namespace RefinedNotions

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}

/-- In the charts at the point `m` the quaternions `q` are a limit of smooth unit sections, which
carry `B` to connections that tend to `C`. -/
def IsLimitSectionAt (P : BifoldBundle A) (B C : FrameOneForm A) (q : A.Index → Coord n → ℍ[ℝ])
    (m : M) : Prop :=
  ∃ (p : ℕ → A.Index → Coord n → ℍ[ℝ]) (D : ℕ → FrameOneForm A), (∀ k, IsUnitSection P (p k)) ∧
    (∀ k, Carries (fun i x => conjTurn (p k i x)) B (D k)) ∧
    ∀ i, ∀ x ∈ A.domain i, A.chart i x = m → ∃ O ∈ 𝓝 x,
      TendstoUniformlyOn (fun k => p k i) (q i) atTop O ∧
        TendstoUniformlyOn (fun k => D k i) (C i) atTop O

variable {P : BifoldBundle A} {B C : FrameOneForm A} {q : A.Index → Coord n → ℍ[ℝ]}
  (h : ∀ m, IsLimitSectionAt P B C q m)
include h

/-- The limit has norm one. -/
theorem norm_limitSection {i : A.Index} {x : Coord n} (hx : x ∈ A.domain i) : ‖q i x‖ = 1 := by
  obtain ⟨p, D, hp, -, h1⟩ := h (A.chart i x)
  obtain ⟨O, hO, h2, -⟩ := h1 i x hx rfl
  refine tendsto_nhds_unique (h2.tendsto_at (mem_of_mem_nhds hO)).norm ?_
  simp only [(hp _).norm_eq hx]
  exact tendsto_const_nhds

/-- The limit is continuous. -/
theorem continuousOn_limitSection (i : A.Index) : ContinuousOn (q i) (A.domain i) := fun x hx => by
  obtain ⟨p, D, hp, -, h1⟩ := h (A.chart i x)
  obtain ⟨O, hO, h2, -⟩ := h1 i x hx rfl
  refine (continuousAt_of_locally_uniform_approx_of_continuousAt
    fun u hu => ?_).continuousWithinAt
  obtain ⟨k, hk⟩ := (h2 u hu).exists
  exact ⟨O, hO, p k i, ((hp k).contDiffOn i).continuousOn.continuousAt
    ((A.isOpen_domain i).mem_nhds hx), hk⟩

/-- The changes of frames carry the limit to itself. -/
theorem quaternionTurn_limitSection {i j : A.Index} {x y : Coord n} (hx : A.IsRegularPoint i x)
    (hy : A.IsRegularPoint j y) (e : A.chart i x = A.chart j y) :
    quaternionTurn (P.transition i j x y) (q i x) = q j y := by
  obtain ⟨p, D, hp, -, h1⟩ := h (A.chart i x)
  obtain ⟨O, hO, h2, -⟩ := h1 i x hx.1 rfl
  obtain ⟨O', hO', h3, -⟩ := h1 j y hy.1 e.symm
  refine tendsto_nhds_unique (((quaternionTurn (P.transition i j x y)).continuous.tendsto _).comp
    (h2.tendsto_at (mem_of_mem_nhds hO))) ?_
  refine (h3.tendsto_at (mem_of_mem_nhds hO')).congr fun k => ?_
  exact ((hp k).turn_eq hx hy e).symm

/-- The rotations under the limit are differentiable. -/
theorem hasFDerivAt_limitSection (hB : ∀ i μ, ContinuousOn (B i · μ) (A.domain i))
    (hC : ∀ i μ, ContinuousOn (C i · μ) (A.domain i)) {i : A.Index} {x : Coord n}
    (hx : x ∈ A.domain i) : HasFDerivAt (fun x => conjTurn (q i x))
      (ofCoordValues fun μ => conjTurn (q i x) * B i x μ - C i x μ * conjTurn (q i x)) x := by
  obtain ⟨p, D, hp, hD, h1⟩ := h (A.chart i x)
  obtain ⟨O, hO, h2, h3⟩ := h1 i x hx rfl
  have hr (k : ℕ) {y : Coord n} (hy : y ∈ A.domain i) : IsRotation (conjTurn (p k i y)) :=
    isRotation_of_lifts (liftsRotation_conjTurn ((hp k).norm_eq hy))
  have hsub : interior O ∩ A.domain i ⊆ A.domain i := inter_subset_right
  refine hasFDerivAt_frameLimit (l := atTop) (f := fun k x => conjTurn (p k i x))
    (isOpen_interior.inter (A.isOpen_domain i)) (fun μ => (hB i μ).mono hsub)
    (fun μ => (hC i μ).mono hsub) ⟨fun k => contDiff_conjTurn.comp_contDiffOn
      (((hp k).contDiffOn i).mono hsub), fun k y hy => norm_le_one_of_isRotation (hr k hy.2),
      fun K hK hKO ε hε => ?_⟩ (fun y hy => ?_) ⟨mem_interior_iff_mem_nhds.2 hO, hx⟩
  · filter_upwards [Metric.tendstoUniformlyOn_iff.1 h3 ε hε] with k hk y hy μ
    have h4 := hD k i y (hKO hy).2 μ
    have h5 : pderiv μ (fun x => conjTurn (p k i x)) y -
        (conjTurn (p k i y) * B i y μ - C i y μ * conjTurn (p k i y)) =
          (C i y μ - D k i y μ) * conjTurn (p k i y) := by
      rw [sub_mul, h4]
      abel
    rw [h5]
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (norm_le_one_of_isRotation (hr k (hKO hy).2))).trans ?_)
    exact ((norm_le_pi_norm (C i y - D k i y) μ).trans_eq (dist_eq_norm _ _).symm).trans
      (hk y (interior_subset (hKO hy).1)).le
  · exact (contDiff_conjTurn.continuous.tendsto _).comp (h2.tendsto_at (interior_subset hy.1))

/-- **The rotations under the limit** are of class `C¹`. -/
theorem contDiffOn_limitSection (hB : ∀ i μ, ContinuousOn (B i · μ) (A.domain i))
    (hC : ∀ i μ, ContinuousOn (C i · μ) (A.domain i)) (i : A.Index) :
    ContDiffOn ℝ 1 (fun x => conjTurn (q i x)) (A.domain i) := by
  have h1 (x) (hx : x ∈ A.domain i) := hasFDerivAt_limitSection h hB hC hx
  have h2 : ContinuousOn (fun x => conjTurn (q i x)) (A.domain i) :=
    contDiff_conjTurn.continuous.comp_continuousOn (continuousOn_limitSection h i)
  refine (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) (A.isOpen_domain i)).2
    ⟨fun x hx => (h1 x hx).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.2 (ContinuousOn.congr ?_ fun x hx => (h1 x hx).fderiv)⟩
  unfold ofCoordValues
  exact continuousOn_finsetSum _ fun μ _ => ((ContinuousLinearMap.smulRightL ℝ (Coord n) End3
    (EuclideanSpace.proj μ)).continuous.comp_continuousOn
      ((h2.mul (hB i μ)).sub ((hC i μ).mul h2)))

/-- **They carry one connection to the other.** -/
theorem carries_limitSection (hB : ∀ i μ, ContinuousOn (B i · μ) (A.domain i))
    (hC : ∀ i μ, ContinuousOn (C i · μ) (A.domain i)) :
    Carries (fun i x => conjTurn (q i x)) B C := fun i x hx μ => by
  beta_reduce
  rw [pderiv, (hasFDerivAt_limitSection h hB hC hx).fderiv, ofCoordValues_single, sub_sub_cancel]

/-- The changes of frames carry them into each other. -/
theorem transition_mul_limitSection {i j : A.Index} {x y : Coord n} (hx : A.IsRegularPoint i x)
    (hy : A.IsRegularPoint j y) (e : A.chart i x = A.chart j y) :
    P.transition i j x y * conjTurn (q i x) = conjTurn (q j y) * P.transition i j x y := by
  have h1 := P.isRotation i j x y hx hy e
  have h2 := liftsRotation_quaternionTurn h1 (liftsRotation_conjTurn (norm_limitSection h hx.1))
  rw [quaternionTurn_limitSection h hx hy e] at h2
  rw [eq_of_lifts (liftsRotation_conjTurn (norm_limitSection h hy.1)) h2, mul_assoc, h1.1, mul_one]

/-- **They have determinant one.** -/
theorem isCompatible_limitSection {R : Set M} (L : SpinLift P R) (T : Set M) :
    L.IsCompatible L T fun i x => conjTurn (q i x) := by
  have hd {p : A.Index × Set (Coord n)} (hp : p ∈ L.pieces) {x : Coord n} (hx : x ∈ p.2) :=
    ((L.isOpen_piece p hp).2 x hx).1
  refine isCompatible_self_iff.2 ⟨fun p => q p.1, fun p hp x hx _ =>
    liftsRotation_conjTurn (norm_limitSection h (hd hp hx).1), fun p hp o ho x hx y hy e _ => ?_,
      fun p hp => (continuousOn_limitSection h p.1).mono fun x hx => (hd hp hx.1).1⟩
  have h1 := L.liftsRotation p hp o ho x hx y hy e
  have h2 := quaternionTurn_limitSection h (hd hp hx) (hd ho hy) e
  rw [quaternionTurn_of_lifts (P.isRotation _ _ _ _ (hd hp hx) (hd ho hy) e) h1] at h2
  beta_reduce
  rw [← h2, mul_assoc, (unit_mul_star h1.1).2, mul_one]

end RefinedNotions
