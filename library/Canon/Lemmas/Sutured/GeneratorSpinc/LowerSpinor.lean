/-
Coordinates over the lower side of a balanced diagram and spinors of compatible fields.
-/
import Canon.Lemmas.Sutured.CountedSpinc.FlowCoordinates
import Canon.Lemmas.Sutured.GeneratorSpinc.BottomFrame
import Canon.Lemmas.Sutured.GeneratorSpinc.LowerFrame

/-!
# Spinors over the lower side of a diagram

The lower side of a balanced diagram has a positive frame which at the boundary consists of an
inward vector and two tangent ones.  In the coordinates of this frame a field with the boundary
condition has non-negative first coordinate at the boundary, so it has spinors over the lower side
which are the projections of `(1, 0)` there.

## Main definitions

* `Sutured.frameCoordinates e`: the coordinates of a tangent vector in three vectors.

## Main results

* `Sutured.continuousOn_frameCoordinates`: their continuity on the tangent bundle.
* `Sutured.BalancedDiagram.exists_lowerFrame`: the frame.
* `Sutured.BalancedDiagram.exists_lift_lowerFrame`: the spinors.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module FloerAnalysis.SpinClass PoleDegree EulerVect

noncomputable section

namespace Sutured

/-- Three-space, the model of the tangent spaces. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The coordinate `i` of a vector of the space in three vectors, by the rule of Cramer. -/
def spaceCoord (e : Fin 3 → E3) (i : Fin 3) : E3 →ₗ[ℝ] ℝ :=
  (spaceDet e)⁻¹ • (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det.toMultilinearMap.toLinearMap e i

/-- The rule of Cramer. -/
theorem spaceCoord_apply (e : Fin 3 → E3) (i : Fin 3) (u : E3) :
    spaceCoord e i u = spaceDet (update e i u) / spaceDet e := by
  simp [spaceCoord, spaceDet, div_eq_inv_mul]

/-- The coordinates of the three vectors. -/
theorem spaceCoord_self {e : Fin 3 → E3} (he : spaceDet e ≠ 0) (i j : Fin 3) :
    spaceCoord e i (e j) = if i = j then 1 else 0 := by
  rw [spaceCoord_apply]
  split_ifs with hij
  · rw [hij, update_eq_self, div_self he]
  · rw [show spaceDet (update e i (e j)) = 0 from AlternatingMap.map_update_self _ e hij, zero_div]

/-- An invertible linear map keeps the coordinates. -/
theorem spaceCoord_map {A : E3 →L[ℝ] E3} (hA : A.det ≠ 0) (e : Fin 3 → E3) (i : Fin 3) (u : E3) :
    spaceCoord (fun j => A (e j)) i (A u) = spaceCoord e i u := by
  rw [spaceCoord_apply, spaceCoord_apply,
    show update (fun j => A (e j)) i (A u) = fun j => A (update e i u j) from
      funext fun j => (apply_update (fun _ => A) e i u j).symm,
    spaceDet_comp, spaceDet_comp, mul_div_mul_left _ _ hA]

/-- The coordinates of a vector of the space in three vectors, as a point of `ℝ × ℂ`. -/
def spaceCoordinates (w : Fin 3 → E3) : E3 →ₗ[ℝ] ℝ × ℂ :=
  (spaceCoord w 0).prod ((Complex.ofRealCLM.toLinearMap.comp (spaceCoord w 1)) +
    ((Complex.I • Complex.ofRealCLM).toLinearMap.comp (spaceCoord w 2)))

/-- The coordinates by their three parts. -/
theorem spaceCoordinates_apply (w : Fin 3 → E3) (u : E3) :
    spaceCoordinates w u = (spaceCoord w 0 u, ⟨spaceCoord w 1 u, spaceCoord w 2 u⟩) :=
  Prod.ext rfl (Complex.ext (by simp [spaceCoordinates]) (by simp [spaceCoordinates]))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {o : Manifold.Orientation (𝓡∂ 3) M}

/-- The coordinates of a tangent vector in three others, as a point of `ℝ × ℂ`. -/
def frameCoordinates {p : M} (e : Fin 3 → TangentSpace (𝓡∂ 3) p) :
    TangentSpace (𝓡∂ 3) p →ₗ[ℝ] ℝ × ℂ :=
  spaceCoordinates fun i => (show E3 from e i)

/-- In a positive frame the coordinates determine the vector. -/
theorem injective_frameCoordinates {p : M} {e : Fin 3 → TangentSpace (𝓡∂ 3) p}
    (he : IsPositiveFrame o p e) : Injective (frameCoordinates e) := by
  let w : Fin 3 → E3 := e
  have hw : spaceDet w ≠ 0 := right_ne_zero_of_mul ((isPositiveFrame_iff_det p e).1 he).ne'
  let C : E3 →ₗ[ℝ] ℝ × ℂ := frameCoordinates e
  show Injective C
  rw [LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp [Module.finrank_prod, Complex.finrank_real_complex])]
  intro y
  refine ⟨y.1 • w 0 + (y.2.re • w 1 + y.2.im • w 2), ?_⟩
  have h : ∀ j, C (w j) = (spaceCoord w 0 (w j), ⟨spaceCoord w 1 (w j), spaceCoord w 2 (w j)⟩) :=
    fun j => spaceCoordinates_apply w (w j)
  rw [map_add, map_add, map_smul, map_smul, map_smul, h, h, h]
  simp [spaceCoord_self hw, Prod.ext_iff, Complex.ext_iff]

/-- With two vectors tangent to the boundary the first coordinate is a multiple of the normal
one. -/
theorem frameCoordinates_fst_mul {p : M} {e : Fin 3 → TangentSpace (𝓡∂ 3) p}
    (he : IsPositiveFrame o p e) (h₁ : (show E3 from e 1) 0 = 0) (h₂ : (show E3 from e 2) 0 = 0)
    (u : TangentSpace (𝓡∂ 3) p) :
    (frameCoordinates e u).1 * (show E3 from e 0) 0 = (show E3 from u) 0 := by
  let w : Fin 3 → E3 := e
  have hw : spaceDet w ≠ 0 := right_ne_zero_of_mul ((isPositiveFrame_iff_det p e).1 he).ne'
  change E3 at u
  show spaceCoord w 0 u * w 0 0 = u 0
  rw [spaceCoord_apply, div_mul_eq_mul_div, div_eq_iff hw,
    show update w 0 u = ![u, w 1, w 2] by funext j; fin_cases j <;> rfl]
  change w 1 0 = 0 at h₁
  change w 2 0 = 0 at h₂
  simp [spaceDet, Basis.det_apply, Matrix.det_fin_three, Basis.toMatrix_apply, h₁, h₂]
  ring

/-- The coordinates in continuous fields are continuous on the tangent bundle where the fields
form a positive frame. -/
theorem continuousOn_frameCoordinates {K : Set M}
    {e : ∀ q : M, Fin 3 → TangentSpace (𝓡∂ 3) q}
    (he : ∀ i, Continuous fun q => (⟨q, e q i⟩ : TangentBundle (𝓡∂ 3) M))
    (hpos : ∀ q ∈ K, IsPositiveFrame o q (e q)) :
    ContinuousOn (fun v : TangentBundle (𝓡∂ 3) M => frameCoordinates (e v.1) v.2)
      (Bundle.TotalSpace.proj ⁻¹' K) := by
  intro v₀ hv₀
  refine ContinuousAt.continuousWithinAt ?_
  set q := v₀.proj
  have hπ : ContinuousAt (Bundle.TotalSpace.proj : TangentBundle (𝓡∂ 3) M → M) v₀ :=
    (FiberBundle.continuous_proj E3 (TangentSpace (𝓡∂ 3) (M := M))).continuousAt
  let A : TangentBundle (𝓡∂ 3) M → E3 →L[ℝ] E3 := fun v => tangentCoordChange (𝓡∂ 3) v.proj q v.proj
  let w : TangentBundle (𝓡∂ 3) M → Fin 3 → E3 := fun v j => A v (e v.proj j)
  have hw : ∀ j, ContinuousAt (fun v => w v j) v₀ := fun j =>
    ((FiberBundle.continuousAt_totalSpace E3
      (fun v : TangentBundle (𝓡∂ 3) M =>
        (⟨v.proj, e v.proj j⟩ : TangentBundle (𝓡∂ 3) M))).1 ((he j).continuousAt.comp hπ)).2
  have hu : ContinuousAt (fun v => A v v.2) v₀ :=
    ((FiberBundle.continuousAt_totalSpace E3 (id : TangentBundle (𝓡∂ 3) M → _)).1
      continuousAt_id).2
  have hne : spaceDet (w v₀) ≠ 0 := by
    have h1 : w v₀ = fun j => (show E3 from e q j) :=
      funext fun j => tangentCoordChange_self (mem_extChartAt_source q)
    rw [h1]
    exact right_ne_zero_of_mul ((isPositiveFrame_iff_det q (e q)).1 (hpos q hv₀)).ne'
  have hc : ∀ i, ContinuousAt (fun v => spaceCoord (w v) i (A v v.2)) v₀ := fun i => by
    have hw' := continuousAt_pi.2 hw
    have hup : ContinuousAt (fun v => update (w v) i (A v v.2)) v₀ := hw'.update i hu
    exact ((continuous_spaceDet.continuousAt.comp hup).div
      (continuous_spaceDet.continuousAt.comp hw') hne).congr
        (Eventually.of_forall fun v => (spaceCoord_apply _ i _).symm)
  have hev : ∀ᶠ v in 𝓝 v₀, (A v).det ≠ 0 :=
    (hπ.eventually (o.eventually_sign_mul_det_pos spaceBasis.orientation q)).mono
      fun v hv => right_ne_zero_of_mul hv.ne'
  refine ContinuousAt.congr (f := fun v : TangentBundle (𝓡∂ 3) M =>
    ((spaceCoord (w v) 0 (A v v.2),
      ⟨spaceCoord (w v) 1 (A v v.2), spaceCoord (w v) 2 (A v v.2)⟩) : ℝ × ℂ)) ?_ ?_
  · exact (hc 0).prodMk (Complex.equivRealProdCLM.symm.continuous.continuousAt.comp
      ((hc 1).prodMk (hc 2)))
  · filter_upwards [hev] with v hv
    refine ((spaceCoordinates_apply (fun j => (show E3 from e v.proj j)) v.2).trans ?_).symm
    refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> exact (spaceCoord_map hv _ _ _).symm

namespace BalancedDiagram

variable [CompactSpace M] [T2Space M] {γ : SuturedManifold o} (D : BalancedDiagram γ)

/-- The height flow of the diagram has saddle charts at the lower zeros and no other zeros on the
lower side. -/
theorem saddles_of_isDiagramFlow {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {Θ : ℝ → M → M} {s : ℝ}
    (h : CountedSpinc.IsDiagramFlow D v Θ s) :
    (∀ i, v (D.lowerZero i) = 0 ∧ D.height (D.lowerZero i) < 0 ∧
      ∃ k Φ, IsSaddleChart v (D.lowerZero i) k Φ) ∧
    ∀ q, v q = 0 → -1 < D.height q → D.height q ≤ 0 → q ∈ range D.lowerZero := by
  have hgl := D.isGradientLike
  refine ⟨fun i => ?_, fun q hq h1 h0 => ?_⟩
  · have hw : D.field (D.lowerZero i) = 0 := (hgl.2.2.2.1 _).2 (Or.inl (mem_range_self i))
    obtain ⟨Φ, hΦ, -⟩ := (hgl.2.2.2.2.1 i).1.exists_isSaddleChart (v := v)
      (isOpen_lt hgl.2.1.continuous.abs continuous_const) (h.abs_height_lt _ hw)
      fun q hq => h.eq_field q (le_of_lt hq)
    exact ⟨(h.eq_zero_iff _).2 (Or.inr hw), (hgl.2.2.2.2.1 i).2, 0, Φ, hΦ⟩
  · have hlt : |D.height q| < 1 := abs_lt.2 ⟨h1, by linarith⟩
    refine ((hgl.2.2.2.1 q).1 (((h.eq_zero_iff q).1 hq).resolve_left hlt.not_ge)).resolve_right ?_
    rintro ⟨j, rfl⟩
    exact (hgl.2.2.2.2.2.1 j).2.not_ge h0

/-- **The frame of the lower side.**  If every component of the boundary meets an annulus, three
continuous fields form a positive frame on the lower side of the diagram, the first pointing
inward at the boundary and the others tangent to it there. -/
theorem exists_lowerFrame (hγ : ∀ x ∈ (𝓡∂ 3).boundary M,
      (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty) :
    ∃ e : ∀ q : M, Fin 3 → TangentSpace (𝓡∂ 3) q,
      (∀ i, Continuous fun q => (⟨q, e q i⟩ : TangentBundle (𝓡∂ 3) M)) ∧
      (∀ q, D.height q ≤ 0 → IsPositiveFrame o q (e q)) ∧
      ∀ q ∈ (𝓡∂ 3).boundary M, D.height q ≤ 0 → 0 < (show E3 from e q 0) 0 ∧
        (show E3 from e q 1) 0 = 0 ∧ (show E3 from e q 2) 0 = 0 := by
  obtain ⟨v, Θ, s, h⟩ := CountedSpinc.exists_isDiagramFlow D
  obtain ⟨hsad, hz⟩ := D.saddles_of_isDiagramFlow h
  obtain ⟨e, he, heb⟩ := D.exists_bottomFrame hγ
  obtain ⟨f, hf, hfp, hfe⟩ := h.flow.exists_frame_below D.isGradientLike.2.2.1.1 hsad hz he
    fun q hq hq0 => (heb q hq hq0).1
  exact ⟨f, hf, hfp, fun q hq hq0 => by rw [hfe q hq hq0]; exact (heb q hq hq0).2⟩

/-- **Spinors over the lower side.**  In a frame of the lower side every field with the boundary
condition has a lift to spinors there, equal to the projection of `(1, 0)` at the boundary. -/
theorem exists_lift_lowerFrame {e : ∀ q : M, Fin 3 → TangentSpace (𝓡∂ 3) q}
    (he : ∀ i, Continuous fun q => (⟨q, e q i⟩ : TangentBundle (𝓡∂ 3) M))
    (hpos : ∀ q, D.height q ≤ 0 → IsPositiveFrame o q (e q))
    (hbot : ∀ q ∈ (𝓡∂ 3).boundary M, D.height q ≤ 0 → 0 < (show E3 from e q 0) 0 ∧
      (show E3 from e q 1) 0 = 0 ∧ (show E3 from e q 2) 0 = 0)
    {u : ∀ q : M, TangentSpace (𝓡∂ 3) q} (hu : γ.IsBoundaryCompatible u) :
    ∃ σ : M → ℂ × ℂ, ContinuousOn σ {q | D.height q ≤ 0} ∧
      (∀ q, D.height q ≤ 0 → IsSpinor (frameCoordinates (e q) (u q)) (σ q) ∧ σ q ≠ 0) ∧
      ∀ q ∈ (𝓡∂ 3).boundary M, D.height q ≤ 0 →
        σ q = project (frameCoordinates (e q) (u q)) (1, 0) := by
  obtain ⟨v, Θ, s, h⟩ := CountedSpinc.exists_isDiagramFlow D
  obtain ⟨hsad, hz⟩ := D.saddles_of_isDiagramFlow h
  set n : M → ℝ × ℂ := fun q => frameCoordinates (e q) (u q) with hn
  have hc : ContinuousOn n {q | D.height q ≤ 0} :=
    ContinuousOn.comp (f := fun q : M => (⟨q, u q⟩ : TangentBundle (𝓡∂ 3) M))
      (continuousOn_frameCoordinates (o := o) (K := {q : M | D.height q ≤ 0}) he hpos)
      hu.1.continuousOn fun q hq => hq
  refine h.flow.exists_lift_eq_project_bottom hsad hz (n := n) hc (fun q hq h0 => ?_)
    fun q hq hq0 => ?_
  · exact hu.2.1 q (injective_frameCoordinates (hpos q hq)
      (h0.trans (LinearMap.map_zero (frameCoordinates (e q))).symm))
  · obtain ⟨h₀, h₁, h₂⟩ := hbot q hq hq0
    refine nonneg_of_mul_nonneg_left ?_ h₀
    rw [frameCoordinates_fst_mul (hpos q hq0) h₁ h₂ (u q)]
    exact (D.normal_nonpos_of_height_nonneg hq (hu.2.2.1 q)).2 hq0

end BalancedDiagram

end Sutured
