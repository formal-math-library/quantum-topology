/-
A frame along the boundary of the lower side of a balanced diagram.
-/
import Canon.Lemmas.Manifold.NoncriticalCompact
import Canon.Lemmas.Manifold.TangentPartition
import Canon.Lemmas.Sutured.DiagramOfField.Frames
import Canon.Lemmas.Sutured.Diffeomorphism.BoundaryVectors

/-!
# The frame at the bottom

Every component of the boundary of a balanced sutured manifold reaches the upper side, so the
part of the boundary at height at most zero carries a function without critical points.  With an
inward field, the vectors on which it increases give a positive frame along that part: one vector
inward and two tangent to the boundary.

## Main results

* `Sutured.BalancedDiagram.exists_bottomFrame`: the frame.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module

noncomputable section

namespace Sutured

/-- Three-space, the model of the tangent spaces. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {o : Manifold.Orientation (𝓡∂ 3) M}

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The determinant is linear in the last vector. -/
theorem frameDet_add_smul {p : M} (u x y z : TangentSpace (𝓡∂ 3) p) (a b : ℝ) :
    frameDet ![u, x, a • y + b • z] = a * frameDet ![u, x, y] + b * frameDet ![u, x, z] := by
  change E3 at u x y z
  show spaceDet ![u, x, a • y + b • z] = a * spaceDet ![u, x, y] + b * spaceDet ![u, x, z]
  simp [spaceDet, Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply]
  ring

/-- The last vectors which complete two to a positive frame form a convex set. -/
theorem convex_setOf_isPositiveFrame {p : M} (u x : TangentSpace (𝓡∂ 3) p) :
    Convex ℝ {y : TangentSpace (𝓡∂ 3) p | IsPositiveFrame o p ![u, x, y]} := by
  intro y hy z hz a b ha hb hab
  simp only [mem_ofPred_eq, isPositiveFrame_iff_det] at hy hz ⊢
  rw [frameDet_add_smul, mul_add, mul_left_comm, mul_left_comm (o.sign _ p) b]
  exact (convex_Ioi (0 : ℝ)) hy hz ha hb hab

attribute [local instance] boundaryCharts isManifold_boundaryCharts

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A vector with positive first coordinate and a nonzero boundary vector are completed to a
frame by a boundary vector. -/
theorem exists_frameDet_ne_zero {p : M} {u : TangentSpace (𝓡∂ 3) p}
    (hu : 0 < (show E3 from u) 0) {a : EuclideanSpace ℝ (Fin 2)} (ha : a ≠ 0) :
    ∃ b : EuclideanSpace ℝ (Fin 2), frameDet (p := p)
      ![(show E3 from u), Manifold.BoundaryStatement.insertZero 3 a,
        Manifold.BoundaryStatement.insertZero 3 b] ≠ 0 := by
  refine ⟨WithLp.toLp 2 ![-a 1, a 0], ?_⟩
  have h1 : 0 < a 0 ^ 2 + a 1 ^ 2 := by
    rcases not_and_or.1 (show ¬(a 0 = 0 ∧ a 1 = 0) from fun h =>
      ha (PiLp.ext fun i => by fin_cases i <;> simp [h.1, h.2])) with h | h <;> positivity
  change E3 at u
  have h2 : spaceDet ![u, Manifold.BoundaryStatement.insertZero 3 a,
      Manifold.BoundaryStatement.insertZero 3 (WithLp.toLp 2 ![-a 1, a 0])] =
        u 0 * (a 0 ^ 2 + a 1 ^ 2) := by
    simp [spaceDet, Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply,
      Manifold.BoundaryStatement.insertZero]
    ring
  exact ne_of_eq_of_ne h2 (mul_pos hu h1).ne'

variable [CompactSpace M] [T2Space M] {γ : SuturedManifold o}

namespace BalancedDiagram

variable (D : BalancedDiagram γ)

/-- **The frame at the bottom.**  If every component of the boundary meets an annulus, three
continuous fields form a positive frame at the boundary points of height at most zero, the first
pointing inward and the others tangent to the boundary. -/
theorem exists_bottomFrame (hγ : ∀ x ∈ (𝓡∂ 3).boundary M,
      (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty) :
    ∃ e : ∀ q : M, Fin 3 → TangentSpace (𝓡∂ 3) q,
      (∀ i, Continuous fun q => (⟨q, e q i⟩ : TangentBundle (𝓡∂ 3) M)) ∧
      ∀ q ∈ (𝓡∂ 3).boundary M, D.height q ≤ 0 → IsPositiveFrame o q (e q) ∧
        0 < (show E3 from e q 0) 0 ∧ (show E3 from e q 1) 0 = 0 ∧
          (show E3 from e q 2) 0 = 0 := by
  classical
  have hb : IsClosed ((𝓡∂ 3).boundary M) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)
  have : CompactSpace ((𝓡∂ 3).boundary M) := isCompact_iff_compactSpace.1 hb.isCompact
  have : LocallyConnectedSpace ((𝓡∂ 3).boundary M) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
  set N := (𝓡∂ 3).boundary M
  set ι : N → M := Subtype.val
  have hι : ContMDiff (𝓡 2) (𝓡∂ 3) ∞ ι := contMDiff_boundary_subtypeVal
  have hdι : ∀ (y : N) (a : EuclideanSpace ℝ (Fin 2)),
      (show E3 from mfderiv (𝓡 2) (𝓡∂ 3) ι y a) = Manifold.BoundaryStatement.insertZero 3 a :=
    Manifold.BoundaryChart.mfderiv_subtypeVal (n := 3) _
      (Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 3 M)
  set K : Set N := {y | D.height y ≤ 0}
  have hK : IsClosed K :=
    isClosed_le (D.isGradientLike.2.1.continuous.comp continuous_subtype_val) continuous_const
  -- every component reaches the upper side
  have hKc : ∀ y : N, ¬ connectedComponent y ⊆ K := fun y hsub => by
    obtain ⟨q, hqy, hqA⟩ := hγ y y.2
    obtain ⟨i, ⟨z, t⟩, -, rfl⟩ := mem_iUnion.1 hqA
    have hline : IsPreconnected (range fun s : ℝ => γ.collar i (z, s)) :=
      isPreconnected_range ((γ.collar i).contMDiff.continuous.comp
        (continuous_const.prodMk continuous_id))
    have h1 : γ.collar i (z, 1) ∈ connectedComponentIn N y := by
      rw [connectedComponentIn_eq hqy]
      exact hline.subset_connectedComponentIn ⟨t, rfl⟩
        (range_subset_iff.2 fun s => γ.collar_subset i ⟨_, rfl⟩) ⟨1, rfl⟩
    rw [connectedComponentIn_eq_image y.2] at h1
    obtain ⟨y', hy', he⟩ := h1
    have h2 : D.height y' ≤ 0 := hsub hy'
    rw [he, D.isGradientLike.2.2.2.2.2.2.1.2.2.1 _ ((γ.mem_rPlus_iff i (z, 1)).2 le_rfl)] at h2
    linarith
  obtain ⟨F, hF, hFK⟩ := Manifold.exists_noncritical_of_compact (I := 𝓡 2)
    (show 1 < finrank ℝ (EuclideanSpace ℝ (Fin 2)) by simp) hK hKc
  -- a field of the boundary along which the function increases
  set dF : ∀ y : N, EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun y => mfderiv (𝓡 2) 𝓘(ℝ, ℝ) F y
  obtain ⟨X, hX, hXK⟩ := Manifold.exists_continuous_tangent_forall_mem_convex (I := 𝓡 2)
    (p := id) continuous_id hK (C := fun y => {a | 0 < dF y a})
    (fun y _ => (convex_Ioi (0 : ℝ)).linear_preimage (dF y).toLinearMap) fun y hy => by
    obtain ⟨a, ha⟩ : ∃ a, 0 < dF y a := by
      obtain ⟨a, ha⟩ : ∃ a, dF y a ≠ 0 := by
        by_contra hall
        exact hFK y hy ⟨(hF y).mdifferentiableAt (by simp),
          ContinuousLinearMap.ext fun a => not_not.1 fun h => hall ⟨a, h⟩⟩
      rcases lt_or_gt_of_ne ha with h | h
      · exact ⟨-a, by simpa using h⟩
      · exact ⟨a, h⟩
    obtain ⟨σ, hσ, hσy⟩ := Manifold.exists_continuous_tangent_extension (I := 𝓡 2) (p := id)
      continuous_id (A := ({y} : Set N)) isClosed_singleton (σ := fun _ => a)
      (continuousOn_singleton _ _)
    have hc : Continuous fun z => dF z (σ z) :=
      (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous).comp
        ((hF.continuous_tangentMap (by simp)).comp hσ)
    refine ⟨{z | 0 < dF z (σ z)}, (isOpen_lt continuous_const hc).mem_nhds ?_, σ,
      hσ.continuousOn, fun z hz => hz.1⟩
    show 0 < dF y (σ y)
    rw [hσy y rfl]
    exact ha
  have hX0 : ∀ y ∈ K, (show EuclideanSpace ℝ (Fin 2) from X y) ≠ 0 := fun y hy e => by
    have h1 : 0 < dF y (X y) := hXK y hy
    have h2 : dF y (X y) = 0 := by
      rw [show (X y : EuclideanSpace ℝ (Fin 2)) = 0 from e]
      exact map_zero _
    linarith
  -- pushed into the manifold
  have hpush : ∀ Z : ∀ y : N, TangentSpace (𝓡 2) y,
      Continuous (fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 2) N)) →
        Continuous fun y => (⟨ι y, mfderiv (𝓡 2) (𝓡∂ 3) ι y (Z y)⟩ : TangentBundle (𝓡∂ 3) M) :=
    fun Z hZ => (hι.continuous_tangentMap (by simp)).comp hZ
  have hext : ∀ Z : ∀ y : N, TangentSpace (𝓡 2) y,
      Continuous (fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 2) N)) →
        ∃ e : ∀ q : M, TangentSpace (𝓡∂ 3) q,
          Continuous (fun q => (⟨q, e q⟩ : TangentBundle (𝓡∂ 3) M)) ∧
            ∀ y : N, e y = mfderiv (𝓡 2) (𝓡∂ 3) ι y (Z y) := fun Z hZ => by
    let σ : ∀ q : M, TangentSpace (𝓡∂ 3) q := fun q =>
      if h : q ∈ N then mfderiv (𝓡 2) (𝓡∂ 3) ι ⟨q, h⟩ (Z ⟨q, h⟩) else (0 : E3)
    have hσ : ∀ y : N, σ y = mfderiv (𝓡 2) (𝓡∂ 3) ι y (Z y) := fun y => dif_pos y.2
    have hσc : ContinuousOn (fun q => (⟨q, σ q⟩ : TangentBundle (𝓡∂ 3) M)) N := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact (hpush Z hZ).congr fun y => congrArg (Bundle.TotalSpace.mk (y : M)) (hσ y).symm
    obtain ⟨e, he, heσ⟩ :=
      Manifold.exists_continuous_tangent_extension (p := id) continuous_id hb hσc
    exact ⟨e, he, fun y => (heσ y y.2).trans (hσ y)⟩
  obtain ⟨e₁, he₁, he₁X⟩ := hext X hX
  obtain ⟨ν, hν, hνb⟩ := exists_outward_field (M := M)
  have he₀ : Continuous fun q => (⟨q, -ν q⟩ : TangentBundle (𝓡∂ 3) M) := by
    have h := Manifold.continuous_tangent_smul_add_smul (a := fun _ : M => (-1 : ℝ))
      (b := fun _ => (0 : ℝ)) hν hν continuous_const continuous_const
    simpa using h
  have hin : ∀ y : N, 0 < (show E3 from -ν y) 0 := fun y => by
    show 0 < (-(show E3 from ν y)) 0
    rw [PiLp.neg_apply, neg_pos]
    exact hνb y y.2
  -- the last vector
  have he₀N : Continuous fun y : N => (⟨ι y, -ν y⟩ : TangentBundle (𝓡∂ 3) M) :=
    he₀.comp continuous_subtype_val
  obtain ⟨Y, hY, hYK⟩ := Manifold.exists_continuous_tangent_forall_mem_convex (I := 𝓡 2)
    (p := id) continuous_id hK
    (C := fun y => {a | IsPositiveFrame o (ι y)
      ![-ν y, mfderiv (𝓡 2) (𝓡∂ 3) ι y (X y), mfderiv (𝓡 2) (𝓡∂ 3) ι y a]})
    (fun y _ => (convex_setOf_isPositiveFrame (o := o) (-ν (ι y))
      (mfderiv (𝓡 2) (𝓡∂ 3) ι y (X y))).linear_preimage
        (mfderiv (𝓡 2) (𝓡∂ 3) ι y).toLinearMap) fun y hy => by
    obtain ⟨b, hb⟩ := exists_frameDet_ne_zero (p := (y : M)) (u := -ν y) (hin y) (hX0 y hy)
    obtain ⟨a, ha⟩ : ∃ a, IsPositiveFrame o (ι y)
        ![-ν y, mfderiv (𝓡 2) (𝓡∂ 3) ι y (X y), mfderiv (𝓡 2) (𝓡∂ 3) ι y a] := by
      rw [← hdι y (X y), ← hdι y b] at hb
      rcases isPositiveFrame_or_neg (o := o) hb with h | h
      · exact ⟨b, h⟩
      · exact ⟨-b, by
          erw [(mfderiv (𝓡 2) (𝓡∂ 3) ι y).map_neg b]
          exact h⟩
    obtain ⟨σ, hσ, hσy⟩ := Manifold.exists_continuous_tangent_extension (I := 𝓡 2) (p := id)
      continuous_id (A := ({y} : Set N)) isClosed_singleton (σ := fun _ => a)
      (continuousOn_singleton _ _)
    have hev := eventually_isPositiveFrame (o := o) (π := ι) (s₀ := y)
      (v := fun z => ![-ν z, mfderiv (𝓡 2) (𝓡∂ 3) ι z (X z), mfderiv (𝓡 2) (𝓡∂ 3) ι z (σ z)])
      (fun i => by fin_cases i; exacts [he₀N.continuousAt, (hpush X hX).continuousAt,
        (hpush σ hσ).continuousAt])
      (by
        have h1 : σ y = a := hσy y rfl
        simp only [h1]
        exact ha)
    exact ⟨_, hev, σ, hσ.continuousOn, fun z hz => hz.1⟩
  obtain ⟨e₂, he₂, he₂Y⟩ := hext Y hY
  refine ⟨fun q => ![-ν q, e₁ q, e₂ q],
    fun i => by fin_cases i; exacts [he₀, he₁, he₂], fun q hq hq0 => ?_⟩
  have h1 : e₁ q = _ := he₁X ⟨q, hq⟩
  have h2 : e₂ q = _ := he₂Y ⟨q, hq⟩
  refine ⟨?_, hin ⟨q, hq⟩, ?_, ?_⟩
  · show IsPositiveFrame o q ![-ν q, e₁ q, e₂ q]
    rw [h1, h2]
    exact hYK ⟨q, hq⟩ hq0
  · show (show E3 from e₁ q) 0 = 0
    rw [h1]
    exact (congrArg (fun u : E3 => u 0) (hdι ⟨q, hq⟩ (X ⟨q, hq⟩))).trans
      (Manifold.BoundaryChartChange.insertZero_apply_zero _)
  · show (show E3 from e₂ q) 0 = 0
    rw [h2]
    exact (congrArg (fun u : E3 => u 0) (hdι ⟨q, hq⟩ (Y ⟨q, hq⟩))).trans
      (Manifold.BoundaryChartChange.insertZero_apply_zero _)

end BalancedDiagram

end Sutured
