/-
The class of the two-form `n^* (area form) / 4π` of a vector field on a closed three-manifold
does not depend on the field in its Euler structure.
-/
import Canon.SeibergWitten.Chamber
import Canon.Manifold.Period
import Canon.Lemmas.Manifold.AngularFormFrame
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.Integral.FrameVolume
import Canon.Lemmas.SeibergWitten.AreaFrameChange
import Canon.Lemmas.SeibergWitten.AreaPrimitive
import Canon.Lemmas.SeibergWitten.ChernFormApply
import Canon.Lemmas.SeibergWitten.ChernFormClosed
import Canon.Lemmas.SeibergWitten.Direction
import Canon.Lemmas.SeibergWitten.DirectionHomotopy
import Canon.Lemmas.SeibergWitten.FrameChange
import Canon.Lemmas.SeibergWitten.UnitChain

/-!
# Independence of the half Chern form of the choices

Let `M` be a compact oriented three-manifold without boundary with a smooth positively oriented
frame `e`, and let `u` be a smooth vector field without zeros, with the direction
`n = u / |u| : M → S²` in the frame.  The two-form `n^* (area form) / 4π` is
`SeibergWitten.IsHalfChernClass.halfChernForm he u`.

* `SeibergWitten.halfChernForm_apply_frame_eq`: its values on the fields of a frame.
* `SeibergWitten.integral_wedgeOne_angularForm_halfChernForm`: the integral of `η ∧ ω` for the
  closed one-form `η = (1 / 2π) Im (conj F dF)` with integral periods, as an integral for the
  volume of a frame.
* `SeibergWitten.integral_wedgeOne_halfChernForm_eq_of_frameCurl`: the integrals for two fields
  are equal when the difference of the pull-backs of the area form by the two directions is
  exact off an open set on which `η` is exact.
* `SeibergWitten.integral_wedgeOne_halfChernForm_eq_of_frames`: the integrals for one field and
  two positively oriented frames are equal.
* `SeibergWitten.integral_wedgeOne_halfChernForm_eq_of_homologous`,
  `SeibergWitten.isPeriodDual_halfChernForm_of_homologous`: homologous fields give the same
  integrals, so the same Poincaré dual classes, whatever the positively oriented frames.  The
  manifold need not be connected: the construction is made in every component.
-/

open scoped Manifold ContDiff Topology Real
open Set Matrix Manifold MeasureTheory

noncomputable section

namespace SeibergWitten

open IsHalfChernClass (halfChernForm)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e e' : Fin 3 → (x : M) → TangentSpace I x}

omit [IsManifold I ∞ M] in
/-- The pull-back of the area form changes sign when the two frame fields are exchanged. -/
theorem areaComponent_swap (N : M → Fin 3 → ℝ) (i j : Fin 3) (x : M) :
    areaComponent e N i j x = -areaComponent e N j i x := by
  unfold areaComponent
  rw [← cross_anticomm, dotProduct_neg]

/-- **The values of the half Chern form on a frame.**  Where the direction `n` of the vector
field `u` in the frame `e'` is differentiable, the two-form `n^* (area form) / 4π` has the value
`n · (e i n × e j n) / 4π` on the fields `e i, e j` of any family `e` of vector fields. -/
theorem halfChernForm_apply_frame_eq
    (he' : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (u : (x : M) → TangentSpace I x) (x : M)
    (hd : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (direction he' u) x)
    (e : Fin 3 → (x : M) → TangentSpace I x) (i j : Fin 3) :
    halfChernForm he' u x ![e i x, e j x] =
      (4 * π)⁻¹ * areaComponent e (direction he' u) i j x :=
  halfChernForm_apply he' u hd (e i x) (e j x)

variable [T2Space M] [CompactSpace M] [BoundarylessManifold I M] [MeasurableSpace M]
  [BorelSpace M]

/-- **The pairing of a closed one-form with integral periods and the half Chern form, in a
frame.**  On a compact three-manifold without boundary with a smooth frame `e` which defines the
orientation, for a smooth function `F` and a smooth vector field `u` without zeros, with the
direction `n` in a smooth frame `e'`, the integral of
`(1 / 2π) Im (conj F dF) ∧ n^* (area form) / 4π` is `1 / 4π` times the integral, for the volume
of the frame `e`, of `∑ k, η (e k) * n · (e (k + 1) n × e (k + 2) n)`. -/
theorem integral_wedgeOne_angularForm_halfChernForm (o : Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {F : M → ℂ} (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F)
    (he' : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (u : (x : M) → TangentSpace I x)
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M)))
    (hu0 : ∀ x, u x ≠ 0) :
    integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I F)
        (halfChernForm he' u)) =
      (4 * π)⁻¹ * ∫ x, ∑ k : Fin 3, angularForm I F x (fun _ => e k x)
        * areaComponent e (direction he' u) (k + 1) (k + 2) x ∂frameVolume e := by
  have hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he' u) := contMDiff_direction he' u hu hu0
  have hd : ∀ x, MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ) (direction he' u) x :=
    fun x => (hn x).mdifferentiableAt (by simp)
  -- the value of the three-form on the frame
  have hval : ∀ x, wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I F)
      (halfChernForm he' u) x ![e 0 x, e 1 x, e 2 x] =
      (4 * π)⁻¹ * ∑ k : Fin 3, angularForm I F x (fun _ => e k x)
        * areaComponent e (direction he' u) (k + 1) (k + 2) x := by
    intro x
    have h1 : ∀ v : TangentSpace I x, (![v] : Fin 1 → TangentSpace I x) = fun _ => v :=
      fun v => by
        funext i
        fin_cases i
        rfl
    rw [wedgeOne_apply_two, halfChernForm_apply_frame_eq he' u x (hd x) e,
      halfChernForm_apply_frame_eq he' u x (hd x) e, halfChernForm_apply_frame_eq he' u x (hd x) e,
      Fin.sum_univ_three, h1, h1, h1, areaComponent_swap (direction he' u) 0 2 x]
    simp only [ContinuousLinearMap.mul_apply']
    have e01 : (0 : Fin 3) + 1 = 1 := rfl
    have e02 : (0 : Fin 3) + 2 = 2 := rfl
    have e11 : (1 : Fin 3) + 1 = 2 := rfl
    have e12 : (1 : Fin 3) + 2 = 0 := rfl
    have e21 : (2 : Fin 3) + 1 = 0 := rfl
    have e22 : (2 : Fin 3) + 2 = 1 := rfl
    rw [e01, e02, e11, e12, e21, e22]
    ring
  -- the three-form is continuous in charts
  have hcont : ContinuousInCharts I (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I F)
      (halfChernForm he' u)) := by
    refine continuousInCharts_of_frame I (fun x => he.toBasisAt (mem_univ x)) (fun i => ?_) ?_
    · have h2 : (fun x : M => (⟨x, he.toBasisAt (mem_univ x) i⟩ : TangentBundle I M)) =
          fun x => ⟨x, e i x⟩ := by
        funext x
        rw [he.toBasisAt_coe]
      rw [h2]
      exact (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous
    · have h2 : (fun x => wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I F)
          (halfChernForm he' u) x (he.toBasisAt (mem_univ x))) = fun x =>
          (4 * π)⁻¹ * ∑ k : Fin 3, angularForm I F x (fun _ => e k x)
            * areaComponent e (direction he' u) (k + 1) (k + 2) x := by
        funext x
        rw [← hval x]
        congr 1
        funext i
        rw [he.toBasisAt_coe]
        fin_cases i <;> rfl
      rw [h2]
      exact continuous_const.mul (continuous_finsetSum _ fun k _ =>
        (contMDiff_angularForm_frame he hF k).continuous.mul
          (contMDiff_areaComponent he hn _ _).continuous)
  rw [integral_eq_integral_frameVolume_three I o he ho hcont, ← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall hval)

/-- The difference of the pairings of a closed one-form with integral periods with the half
Chern forms of two vector fields, each with its frame, as one integral for the volume of the
frame `e`. -/
theorem integral_wedgeOne_halfChernForm_sub (o : Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {F : M → ℂ} (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F)
    {e₁ e₂ : Fin 3 → (x : M) → TangentSpace I x}
    (he₁ : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e₁ univ)
    (he₂ : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e₂ univ)
    {u v : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, v x⟩ : TangentBundle I M))) (hv0 : ∀ x, v x ≠ 0) :
    integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I F)
        (halfChernForm he₁ u))
      - integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I F)
        (halfChernForm he₂ v)) =
      (4 * π)⁻¹ * ∫ x, ∑ k : Fin 3, angularForm I F x (fun _ => e k x)
        * (areaComponent e (direction he₁ u) (k + 1) (k + 2) x
          - areaComponent e (direction he₂ v) (k + 1) (k + 2) x) ∂frameVolume e := by
  have hnu : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he₁ u) :=
    contMDiff_direction he₁ u hu hu0
  have hnv : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he₂ v) :=
    contMDiff_direction he₂ v hv hv0
  have hint : ∀ {n : M → Fin 3 → ℝ}, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n →
      Integrable (fun x => ∑ k : Fin 3, angularForm I F x (fun _ => e k x)
        * areaComponent e n (k + 1) (k + 2) x) (frameVolume e) := by
    intro n hn
    have := isLocallyFiniteMeasure_frameVolume he
    exact (continuous_finsetSum _ fun k _ => (contMDiff_angularForm_frame he hF k).continuous.mul
      (contMDiff_areaComponent he hn _ _).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_wedgeOne_angularForm_halfChernForm o he ho hF he₁ u hu hu0,
    integral_wedgeOne_angularForm_halfChernForm o he ho hF he₂ v hv hv0, ← mul_sub,
    ← integral_sub (hint hnu) (hint hnv)]
  congr 2
  funext x
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **Two vector fields whose forms differ by an exact form off a set on which the one-form is
exact.**  On a compact three-manifold without boundary with a smooth frame `e` which defines the
orientation, let `u`, `v` be smooth vector fields without zeros, with the directions `n`, `n'`,
and `F` a smooth function of modulus one.  Suppose the manifold is the union of an open set `V`
on which the closed one-form `η = (1 / 2π) Im (conj F dF)` is the differential of a function,
and of an open set `U` on which `n^* σ - n'^* σ = dμ`, `σ` the area form of the sphere, for a
one-form `μ` smooth on `U`.  Then the two-forms `n^* (area form) / 4π` of `u` and of `v` have the
same integral against `η`. -/
theorem integral_wedgeOne_halfChernForm_eq_of_frameCurl (o : Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {F : M → ℂ} (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F) (hF1 : ∀ x, ‖F x‖ = 1)
    {u v : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, v x⟩ : TangentBundle I M))) (hv0 : ∀ x, v x ≠ 0)
    {U V : Set M} (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V = univ)
    {f : M → ℝ} (hf : ∀ x ∈ V, ContMDiffAt I 𝓘(ℝ) ∞ f x)
    (hηf : ∀ l, ∀ x ∈ V, angularForm I F x (fun _ => e l x) = frameDeriv e l f x)
    {μ : Fin 3 → M → ℝ} (hμ : ∀ l, ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ) ∞ (μ l) x)
    (hNμ : ∀ k, ∀ x ∈ U, areaComponent e (direction he u) (k + 1) (k + 2) x
      - areaComponent e (direction he v) (k + 1) (k + 2) x = frameCurl he μ k x) :
    integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I F)
        (halfChernForm he u)) =
      integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I F)
        (halfChernForm he v)) := by
  have key := integral_sum_mul_areaComponent_sub_eq_zero_of_frameCurl he
    (fun l => contMDiff_angularForm_frame he hF l)
    (fun k x => frameCurl_angularForm he hF hF1 k x) (contMDiff_direction he u hu hu0)
    (contMDiff_direction he v hv hv0) (fun x => dotProduct_direction_self he u (hu0 x))
    (fun x => dotProduct_direction_self he v (hv0 x)) hU hV hUV hf hηf hμ hNμ
  rw [← sub_eq_zero, integral_wedgeOne_halfChernForm_sub o he ho hF he he hu hu0 hv hv0, key,
    mul_zero]

/-- **Two positively oriented frames.**  On a compact three-manifold without boundary, let `e`
and `e'` be smooth frames which define the orientation, `u` a smooth vector field without zeros
and `F` a smooth function of modulus one.  The two-forms `n^* (area form) / 4π` of `u`, for the
direction `n` of `u` in the frame `e` and in the frame `e'`, have the same integral against
the closed one-form `(1 / 2π) Im (conj F dF)`.  The two directions are unit vectors of the
coordinates of one vector in two bases of the same orientation. -/
theorem integral_wedgeOne_halfChernForm_eq_of_frames (o : Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (he' : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (ho' : ∀ x, ((he'.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {F : M → ℂ} (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F) (hF1 : ∀ x, ‖F x‖ = 1)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0) :
    integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I F)
        (halfChernForm he u)) =
      integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I F)
        (halfChernForm he' u)) := by
  have key := integral_sum_mul_areaComponent_sub_eq_zero_of_smul he
    (fun l => contMDiff_angularForm_frame he hF l)
    (fun k x => frameCurl_angularForm he hF hF1 k x) (contMDiff_direction he u hu hu0)
    (contMDiff_direction he' u hu hu0) (fun x => dotProduct_direction_self he u (hu0 x))
    (fun x => dotProduct_direction_self he' u (hu0 x))
    (fun i => contMDiff_coeff_frame he he' i)
    (fun x => dotProduct_cross_coeff_frame_pos he he' _ ((ho x).trans (ho' x).symm))
    (fun x => exists_direction_eq_smul_sum he he' u (hu0 x))
  rw [← sub_eq_zero, integral_wedgeOne_halfChernForm_sub o he ho hF he he' hu hu0 hu hu0, key,
    mul_zero]

/-- **Homologous vector fields have the same half Chern class.**  On a compact three-manifold
without boundary with a smooth frame `e` which defines the orientation, let `u`, `v` be smooth
vector fields without zeros which are homologous: in every component, homotopic through fields
without zeros on the complement of a point.  Then the two-forms `n^* (area form) / 4π` of `u`
and of `v` have the same integral against every closed one-form `(1 / 2π) Im (conj F dF)` with
integral periods.  Near a point of each component the one-form is exact; off a neighbourhood of
the point the directions of the two fields are joined, in that component, by a chain of smooth
maps to the sphere, consecutive ones nowhere antipodal, which gives a primitive of the
difference of the two-forms there. -/
theorem integral_wedgeOne_halfChernForm_eq_of_homologous [LocallyConnectedSpace M]
    (o : Orientation I M) (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {F : M → ℂ} (hF : ContMDiff I 𝓘(ℝ, ℂ) ∞ F) (hF1 : ∀ x, ‖F x‖ = 1)
    {u v : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, v x⟩ : TangentBundle I M))) (hv0 : ∀ x, v x ≠ 0)
    (h : SmoothEulerStructure.Homologous I u v) :
    integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I F)
        (halfChernForm he u)) =
      integral I o (wedgeOne I (ContinuousLinearMap.mul ℝ ℝ) (angularForm I F)
        (halfChernForm he v)) := by
  -- the data of the component of a point `x₀`
  have D : ∀ x₀ : M, ∃ (f : M → ℝ) (V : Set M) (m : ℕ) (G : ℕ → M → Fin 3 → ℝ) (W : Set M),
      IsOpen V ∧ (∀ y ∈ V, ContMDiffAt I 𝓘(ℝ) ∞ f y) ∧
      (∀ y ∈ V, ∀ l : Fin 3, angularForm I F y (fun _ => e l y) = frameDeriv e l f y) ∧
      IsOpen W ∧ connectedComponent x₀ \ V ⊆ W ∧ G 0 = direction he u ∧
      G m = direction he v ∧
      (∀ i ≤ m, ContMDiffOn I 𝓘(ℝ, Fin 3 → ℝ) ∞ (G i) W ∧ ∀ y ∈ W, G i y ⬝ᵥ G i y = 1) ∧
      ∀ i < m, ∀ y ∈ W, 0 < 1 + G i y ⬝ᵥ G (i + 1) y := by
    intro x₀
    obtain ⟨f, V, hV, hxV, hfV, hηf⟩ :=
      exists_isOpen_angularForm_eq_frameDeriv (e := e) hF hF1 x₀
    obtain ⟨N, hNc, hN1, hN01⟩ := exists_direction_homotopy_of_homologous he h x₀
    have hK : IsCompact (connectedComponent x₀ \ V) :=
      (isClosed_connectedComponent.sdiff hV).isCompact
    have hKsub : connectedComponent x₀ \ V ⊆ connectedComponent x₀ \ {x₀} := by
      rintro y ⟨hy, hyV⟩
      refine ⟨hy, ?_⟩
      rintro rfl
      exact hyV hxV
    have hN1' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ connectedComponent x₀ \ V, N t y ⬝ᵥ N t y = 1 := by
      intro t ht y hy
      rw [← hN1 t ht y (hKsub hy)]
      exact Finset.sum_congr rfl fun j _ => (sq _).symm
    obtain ⟨m, G, W, hW, hKW, hG0, hGm, hG, hGa⟩ := exists_unit_chain_of_continuousOn I hK
      (hNc.mono (prod_mono subset_rfl hKsub)) hN1' (contMDiff_direction he u hu hu0)
      (contMDiff_direction he v hv hv0) (fun x => dotProduct_direction_self he u (hu0 x))
      (fun x => dotProduct_direction_self he v (hv0 x))
      (fun y hy => (hN01 y (hKsub hy)).1) (fun y hy => (hN01 y (hKsub hy)).2)
    exact ⟨f, V, m, G, W, hV, hfV, hηf, hW, hKW, hG0, hGm, hG, hGa⟩
  choose f V m G W hV hf hηf hW hKW hG0 hGm hG hGa using D
  -- one point in every component
  set rep : M → M := fun y => (connectedComponent_nonempty (x := y)).some with hrepdef
  have hrep_mem : ∀ y, rep y ∈ connectedComponent y := fun y =>
    (connectedComponent_nonempty (x := y)).some_mem
  have hsome : ∀ s t : Set M, s = t → ∀ (hs : s.Nonempty) (ht : t.Nonempty),
      hs.some = ht.some := by
    rintro s t rfl hs ht
    rfl
  have hrep : ∀ {y z : M}, z ∈ connectedComponent y → rep z = rep y := fun hz =>
    hsome _ _ (connectedComponent_eq hz).symm _ _
  have hnhds : ∀ y : M, ∀ᶠ z in 𝓝 y, rep z = rep y := fun y =>
    Filter.eventually_of_mem (isOpen_connectedComponent.mem_nhds mem_connectedComponent)
      fun z hz => hrep hz
  -- the glued data
  set V₀ : Set M := {y | y ∈ V (rep y)} with hV₀def
  set U₀ : Set M := {y | y ∈ W (rep y)} with hU₀def
  have hV₀ : IsOpen V₀ := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    filter_upwards [hnhds y, (hV (rep y)).mem_nhds hy] with z hz hzV
    show z ∈ V (rep z)
    rwa [hz]
  have hU₀ : IsOpen U₀ := by
    rw [isOpen_iff_mem_nhds]
    intro y hy
    filter_upwards [hnhds y, (hW (rep y)).mem_nhds hy] with z hz hzW
    show z ∈ W (rep z)
    rwa [hz]
  have hUV : U₀ ∪ V₀ = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ V (rep y)
    · exact Or.inr hy
    · refine Or.inl (hKW (rep y) ⟨?_, hy⟩)
      rw [← connectedComponent_eq (hrep_mem y)]
      exact mem_connectedComponent
  have hf₀ : ∀ y, (fun z => f (rep z) z) =ᶠ[𝓝 y] f (rep y) := by
    intro y
    filter_upwards [hnhds y] with z hz
    rw [hz]
  have hμ₀ : ∀ (l : Fin 3) (y : M),
      (fun z => ∑ i ∈ Finset.range (m (rep z)),
        areaPrimitive e (G (rep z) i) (G (rep z) (i + 1)) l z) =ᶠ[𝓝 y]
      fun z => ∑ i ∈ Finset.range (m (rep y)),
        areaPrimitive e (G (rep y) i) (G (rep y) (i + 1)) l z := by
    intro l y
    filter_upwards [hnhds y] with z hz
    rw [hz]
  have hchain : ∀ x ∈ U₀,
      (∀ l, ContMDiffAt I 𝓘(ℝ) ∞ (fun y => ∑ i ∈ Finset.range (m (rep x)),
        areaPrimitive e (G (rep x) i) (G (rep x) (i + 1)) l y) x) ∧
      ∀ k, areaComponent e (direction he u) (k + 1) (k + 2) x
          - areaComponent e (direction he v) (k + 1) (k + 2) x =
        frameCurl he (fun l y => ∑ i ∈ Finset.range (m (rep x)),
          areaPrimitive e (G (rep x) i) (G (rep x) (i + 1)) l y) k x := by
    intro x hx
    exact areaComponent_sub_eq_frameCurl_of_chain he (hW (rep x))
      (fun i hi y hy => ((hG (rep x) i hi).1 y hy).contMDiffAt ((hW (rep x)).mem_nhds hy))
      (fun i hi y hy => (hG (rep x) i hi).2 y hy) (fun y _ => by rw [hG0])
      (fun y _ => by rw [hGm]) (fun i hi y hy => (hGa (rep x) i hi y hy).ne') hx
  refine integral_wedgeOne_halfChernForm_eq_of_frameCurl o he ho hF hF1 hu hu0 hv hv0 hU₀ hV₀ hUV
    (f := fun z => f (rep z) z)
    (μ := fun l z => ∑ i ∈ Finset.range (m (rep z)),
      areaPrimitive e (G (rep z) i) (G (rep z) (i + 1)) l z)
    (fun y hy => (hf (rep y) y hy).congr_of_eventuallyEq (hf₀ y)) (fun l y hy => ?_)
    (fun l x hx => ((hchain x hx).1 l).congr_of_eventuallyEq (hμ₀ l x)) (fun k x hx => ?_)
  · rw [hηf (rep y) y hy l]
    exact (congrArg (fun L : TangentSpace I y →L[ℝ] ℝ => L (e l y)) (hf₀ y).mfderiv_eq).symm
  · rw [(hchain x hx).2 k]
    exact (frameCurl_congr he (fun l => hμ₀ l x) k).symm

end SeibergWitten

namespace SeibergWitten

open IsHalfChernClass (halfChernForm)

universe u

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] {e e' : Fin 3 → (x : M) → TangentSpace I x}

/-- **The Poincaré dual of the half Chern form depends only on the Euler structure.**  On an
oriented three-manifold, let `e`, `e'` be smooth frames which define the orientation
and `u`, `v` smooth vector fields without zeros which are homologous.  If the class of the
two-form `n^* (area form) / 4π` of `u`, for the direction `n` of `u` in the frame `e`, is
Poincaré dual to the homology class `c`, then so is the class of the two-form of `v`, for the
direction of `v` in the frame `e'`. -/
theorem isPeriodDual_halfChernForm_of_homologous [LocallyConnectedSpace M]
    (o : Orientation I M)
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (he' : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (ho' : ∀ x, ((he'.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {u v : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    (hv : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, v x⟩ : TangentBundle I M))) (hv0 : ∀ x, v x ≠ 0)
    (h : SmoothEulerStructure.Homologous I u v)
    {c : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)}
    (hc : IsPeriodDual I o (halfChernForm he u) 1 c) :
    IsPeriodDual I o (halfChernForm he' v) 1 c := by
  obtain ⟨hcpt, hbd, hdim, hpair⟩ := hc
  refine ⟨hcpt, hbd, hdim, fun F α hF hF1 hw => ?_⟩
  rw [← hpair F α hF hF1 hw]
  borelize M
  rw [← integral_wedgeOne_halfChernForm_eq_of_frames o he ho he' ho' hF hw.2.1 hv hv0]
  exact (integral_wedgeOne_halfChernForm_eq_of_homologous o he ho hF hw.2.1 hu hu0 hv hv0 h).symm

end SeibergWitten
