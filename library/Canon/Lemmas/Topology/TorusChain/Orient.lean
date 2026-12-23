import Canon.Lemmas.Topology.TorusChain.Smooth

/-!
# The orientation of a chain of tori

The changes of charts of `StandardSurface.ChainSpace g` have positive Jacobian, so the standard
orientation of the plane in every chart orients the chain.
-/

open Set Real Topology Filter Manifold StandardSurface LagrangianTorusModel
open StandardSurface.TorusChain.Atlas
open StandardSurface.TorusChain.Smooth
open scoped Manifold ContDiff

noncomputable section

namespace StandardSurface.TorusChain.Orient

attribute [local instance] LagrangianTorusModel.fact_period_pos
  LagrangianTorusModel.translationCharts LagrangianTorusModel.isManifold_translationCharts

/-- `ang` is `2π` times the identification `toPlane`. -/
theorem ang_eq (u : EuclideanSpace ℝ (Fin 2)) : ang u = (2 * π) • NeckPlane.toPlane u :=
  rfl

/-- `turn` is `(2π)⁻¹` times the inverse of `toPlane`. -/
theorem turn_eq (θ : ℝ × ℝ) : turn θ = (2 * π)⁻¹ • NeckPlane.toPlane.symm θ := by
  refine E2_ext ?_ ?_ <;> simp only [turn, pt_zero, pt_one, PiLp.smul_apply, smul_eq_mul] <;>
    rw [div_eq_inv_mul] <;> rfl

/-- The lift `turn ∘ f ∘ ang` of a plane map `f` with derivative `N` has derivative `N` read on
`EuclideanSpace ℝ (Fin 2)` (the factors `2π` cancel). -/
theorem hasFDerivAt_lift {f : ℝ × ℝ → ℝ × ℝ} {N : ℝ × ℝ →L[ℝ] ℝ × ℝ} {u : EuclideanSpace ℝ (Fin 2)}
    (hf : HasFDerivAt f N (ang u)) :
    HasFDerivAt (fun u => turn (f (ang u)))
      ((NeckPlane.toPlane.symm : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        (N.comp (NeckPlane.toPlane : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ))) u := by
  have hπ : (2 * π) ≠ 0 := by positivity
  have hang : HasFDerivAt ang ((2 * π) • (NeckPlane.toPlane : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ)) u :=
    (NeckPlane.toPlane.hasFDerivAt.const_smul (2 * π)).congr_of_eventuallyEq
      (Eventually.of_forall fun w => ang_eq w)
  have hturn : HasFDerivAt turn
      ((2 * π)⁻¹ • (NeckPlane.toPlane.symm : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2))) (f (ang u)) :=
    (NeckPlane.toPlane.symm.hasFDerivAt.const_smul (2 * π)⁻¹).congr_of_eventuallyEq
      (Eventually.of_forall fun w => turn_eq w)
  refine (hturn.comp u (hf.comp u hang)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  simp only [ContinuousLinearMap.comp_apply, smul_apply, map_smul,
    ContinuousLinearEquiv.coe_coe, smul_smul]
  rw [mul_inv_cancel₀ hπ, one_smul]

/-- The derivative of a lift has the determinant of the plane derivative. -/
theorem det_lift (N : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    LinearMap.det (((NeckPlane.toPlane.symm : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        (N.comp (NeckPlane.toPlane : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ)) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
      LinearMap.det (N : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) :=
  NeckPlane.det_onE N

/-- A chart change that is, near the point, `w ↦ L (w + c₁) + c₂` has the derivative of `L`. -/
theorem tangentCoordChange_eq {g : ℕ} {x₀ x : ChainSpace g} {L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} {c₁ c₂ : EuclideanSpace ℝ (Fin 2)} (hL : HasFDerivAt L D (extChartAt (𝓡 2) x₀ x + c₁))
    (hf : (extChartAt (𝓡 2) x ∘ (extChartAt (𝓡 2) x₀).symm) =ᶠ[𝓝 (extChartAt (𝓡 2) x₀ x)]
      fun w => L (w + c₁) + c₂) :
    tangentCoordChange (𝓡 2) x₀ x x = D := by
  rw [tangentCoordChange_def]
  have hyr : extChartAt (𝓡 2) x₀ x ∈ range (𝓡 2) := by
    rw [modelWithCornersSelf_coe, range_id]
    trivial
  have h1 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 2) => w + c₁) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (extChartAt (𝓡 2) x₀ x) :=
    (hasFDerivAt_id _).add_const c₁
  have hd : HasFDerivAt (fun w => L (w + c₁) + c₂) D (extChartAt (𝓡 2) x₀ x) :=
    ((hL.comp (extChartAt (𝓡 2) x₀ x) h1).add_const c₂).congr_fderiv
      (ContinuousLinearMap.comp_id D)
  have hf' : (extChartAt (𝓡 2) x ∘ (extChartAt (𝓡 2) x₀).symm) =ᶠ[𝓝[range (𝓡 2)]
      extChartAt (𝓡 2) x₀ x] fun w => L (w + c₁) + c₂ :=
    nhdsWithin_le_nhds hf
  exact (hd.hasFDerivWithinAt.congr_of_eventuallyEq hf' (hf'.eq_of_nhdsWithin hyr)).fderivWithin
    ((𝓡 2).uniqueDiffOn _ hyr)

/-- Piece `k` of `Σ_g` as a partial homeomorphism to `Y2`. -/
abbrev P {g : ℕ} (k : Idx g) : OpenPartialHomeomorph (ChainSpace g) Y2 :=
  piece pieceEmb' k

/-- THE LOCAL FORM: if the piece transition from `x₀`'s piece to `x`'s piece is a map `F` of
`Y2` that lifts through `proj` to `L` on an open set `A`, then near the point the chart change
from `x₀` to `x` is `w ↦ L (w + c₁) + c₂`, at a lift `u₀ ∈ A`. -/
theorem chart_eventually_lift {g : ℕ} {x₀ x : ChainSpace g}
    (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) x₀).source) {F : Y2 → Y2} {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : IsOpen A)
    {L : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hLc : ∀ u ∈ A, ContinuousAt L u)
    (hF : ∀ u ∈ A, F (proj u) = proj (L u))
    (htr : ∀ z ∈ ((P (pieceIdx x₀)).symm ≫ₕ P (pieceIdx x)).source,
      ((P (pieceIdx x₀)).symm ≫ₕ P (pieceIdx x)) z = F z)
    (hz : P (pieceIdx x₀) x ∈ proj '' A) :
    ∃ u₀ ∈ A, ∃ c₁ c₂ : EuclideanSpace ℝ (Fin 2), extChartAt (𝓡 2) x₀ x + c₁ = u₀ ∧
      (extChartAt (𝓡 2) x ∘ (extChartAt (𝓡 2) x₀).symm) =ᶠ[𝓝 (extChartAt (𝓡 2) x₀ x)]
        fun w => L (w + c₁) + c₂ := by
  set P₀ := P (pieceIdx x₀) with hP₀
  set P₁ := P (pieceIdx x) with hP₁
  set cA := chartAt (EuclideanSpace ℝ (Fin 2)) (P₀ x₀) with hcA
  set cB := chartAt (EuclideanSpace ℝ (Fin 2)) (P₁ x) with hcB
  have hx' : x ∈ P₀.source ∧ P₀ x ∈ cA.source := hx
  have hy : extChartAt (𝓡 2) x₀ x = cA (P₀ x) := rfl
  have hyT : cA (P₀ x) ∈ cA.target := cA.map_source hx'.2
  have hz₀ : cA.symm (cA (P₀ x)) = P₀ x := cA.left_inv hx'.2
  obtain ⟨u₀, hu₀, hpu⟩ := hz
  have hzs : P₀ x ∈ (P₀.symm ≫ₕ P₁).source := by
    refine ⟨P₀.map_source hx'.1, ?_⟩
    change P₀.symm (P₀ x) ∈ P₁.source
    rw [P₀.left_inv hx'.1]
    exact mem_piece_source pieceEmb' x
  have hF0 : F (P₀ x) = P₁ x := by
    rw [← htr _ hzs, OpenPartialHomeomorph.coe_trans, Function.comp_apply, P₀.left_inv hx'.1]
  obtain ⟨c, hc⟩ := trans2_eventuallyEq (ctr (P₀ x₀).1) (ctr (P₀ x₀).2) (u₀ 0 - 1 / 2)
    (u₀ 1 - 1 / 2) (z := cA (P₀ x)) (by
      change cA.symm (cA (P₀ x)) ∈ (cu u₀).source
      rw [hz₀, ← hpu]
      exact proj_mem_source u₀)
  have hc0 : cA (P₀ x) + (c + sh u₀) = u₀ := by
    have h := hc.self_of_nhds
    change cu u₀ (cA.symm (cA (P₀ x))) = cA (P₀ x) + c at h
    rw [hz₀] at h
    have h' : cu u₀ (P₀ x) = u₀ - sh u₀ := by
      rw [← hpu]
      exact cu_proj u₀
    rw [← add_assoc, ← h, h', sub_add_cancel]
  obtain ⟨c', hc'⟩ := trans2_eventuallyEq 0 0 (ctr (P₁ x).1) (ctr (P₁ x).2)
    (z := L u₀ - pt 0 0) (by
      change (chart2 0 0).symm (L u₀ - pt 0 0) ∈ cB.source
      rw [← proj_eq_symm, ← hF u₀ hu₀, hpu, hF0]
      exact mem_chart_source _ _)
  have hLy : Tendsto (fun w => L (w + (c + sh u₀))) (𝓝 (cA (P₀ x))) (𝓝 (L u₀)) := by
    have h1 := (continuous_add_const (c + sh u₀)).tendsto (cA (P₀ x))
    rw [hc0] at h1
    exact (hLc u₀ hu₀).tendsto.comp h1
  have hB : ∀ᶠ w in 𝓝 (cA (P₀ x)),
      cB (proj (L (w + (c + sh u₀)))) = L (w + (c + sh u₀)) - pt 0 0 + c' := by
    have h2 := ((continuous_sub_right (pt 0 0)).tendsto (L u₀)).eventually hc'
    filter_upwards [hLy.eventually h2] with w hw
    rw [proj_eq_symm 0 0]
    exact hw
  have hAw : ∀ᶠ w in 𝓝 (cA (P₀ x)), w + (c + sh u₀) ∈ A := by
    have h1 := (continuous_add_const (c + sh u₀)).tendsto (cA (P₀ x))
    rw [hc0] at h1
    exact h1.eventually (hA.mem_nhds hu₀)
  have hsymm : Tendsto cA.symm (𝓝 (cA (P₀ x))) (𝓝 (P₀ x)) := by
    have h := (cA.continuousAt_symm hyT).tendsto
    rwa [hz₀] at h
  have hS1 : ∀ᶠ w in 𝓝 (cA (P₀ x)), cA.symm w ∈ (P₀.symm ≫ₕ P₁).source :=
    hsymm.eventually ((P₀.symm ≫ₕ P₁).open_source.mem_nhds hzs)
  have hS2 : ∀ᶠ w in 𝓝 (cA (P₀ x)), cA.symm w ∈ (cu u₀).source := by
    refine hsymm.eventually ((cu u₀).open_source.mem_nhds ?_)
    rw [← hpu]
    exact proj_mem_source u₀
  refine ⟨u₀, hu₀, c + sh u₀, c' - pt 0 0, hc0, ?_⟩
  rw [hy]
  filter_upwards [hc, hB, hAw, hS1, hS2] with w hw hwB hwA hw1 hw2
  have hw' : cu u₀ (cA.symm w) = w + c := hw
  have hsec : cA.symm w = proj (w + (c + sh u₀)) := by
    rw [← add_assoc, ← hw', proj_section u₀ hw2]
  change cB (P₁ (P₀.symm (cA.symm w))) = L (w + (c + sh u₀)) + (c' - pt 0 0)
  have htw := htr _ hw1
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply] at htw
  rw [htw, hsec, hF _ hwA, hwB]
  abel

/-- The lift of `neckY` through `proj`. -/
def Lneck (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := turn (NeckPlane.neckPlane (ang u))

/-- The lift of the inverse `psiY` through `proj`. -/
def Linv (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := turn (NeckPlane.neckInv (ang u))

/-- On the annulus, `Lneck` has a derivative of positive determinant. -/
theorem hasFDerivAt_Lneck {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ annT) :
    ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2), HasFDerivAt Lneck D u ∧
      0 < LinearMap.det (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  have hr := NeckPlane.neckAnnulus_subset hu
  refine ⟨_, hasFDerivAt_lift (NeckPlane.hasFDerivAt_neckPlane _ hr), ?_⟩
  rw [det_lift]
  exact NeckPlane.det_neckDeriv_pos _ hr

/-- On the image annulus, `Linv` has a derivative of positive determinant. -/
theorem hasFDerivAt_Linv {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ annPiT) :
    ∃ D : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2), HasFDerivAt Linv D u ∧
      0 < LinearMap.det (D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  have hr := NeckPlane.neckAnnulus_subset hu
  refine ⟨_, hasFDerivAt_lift (NeckPlane.hasFDerivAt_neckInv _ hr), ?_⟩
  rw [det_lift]
  exact NeckPlane.det_neckDeriv_pos _ hr

/-- The image of the neck annulus under `neckY` lies over the image annulus in turns. -/
theorem neckY_image_subset : neckY '' (toY2 '' neckSrc) ⊆ proj '' annPiT := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨u, hu, rfl⟩ := toY2_neckSrc_subset hy
  refine ⟨_, ?_, (neckY_proj hu).symm⟩
  change ang (turn _) ∈ NeckPlane.neckAnnulusPi
  rw [ang_turn]
  exact NeckPlane.neckPlane_mapsTo hu

/-- `psiY` inverts `neckY` on the neck annulus. -/
theorem psiY_neckY {q : Y2} (hq : q ∈ toY2 '' neckSrc) : psiY (neckY q) = q := by
  obtain ⟨p, hp, rfl⟩ := hq
  simp only [psiY, neckY, Function.comp_apply, Homeomorph.symm_apply_apply]
  rw [Topo.neckInv_neckMap hp]

/-- The point of `x` read in `x₀`'s piece lies in the source of the piece transition. -/
theorem mem_trans_source {g : ℕ} {x₀ x : ChainSpace g} (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) x₀).source) :
    P (pieceIdx x₀) x ∈ ((P (pieceIdx x₀)).symm ≫ₕ P (pieceIdx x)).source := by
  have hx1 : x ∈ (P (pieceIdx x₀)).source := hx.1
  refine ⟨(P (pieceIdx x₀)).map_source hx1, ?_⟩
  change (P (pieceIdx x₀)).symm (P (pieceIdx x₀) x) ∈ (P (pieceIdx x)).source
  rw [(P (pieceIdx x₀)).left_inv hx1]
  exact mem_piece_source pieceEmb' x

/-- The change from the chart `chartAt x₀` to the chart
`chartAt x` of `Σ_g` has a derivative of positive determinant. -/
theorem det_coordChange_pos {g : ℕ} (x₀ x : ChainSpace g)
    (hx : x ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) x₀).source) :
    0 < LinearMap.det (tangentCoordChange (𝓡 2) x₀ x x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
  have hzs := mem_trans_source hx
  rcases trans_cases pieceEmb' (pieceIdx x₀) (pieceIdx x) hzs with h | h | h
  · rw [tangentCoordChange_samePiece pieceEmb' neckSmooth' (Subtype.ext h.1) hx,
      ContinuousLinearMap.coe_id, LinearMap.det_id]
    exact one_pos
  · have htr : ∀ z ∈ ((P (pieceIdx x₀)).symm ≫ₕ P (pieceIdx x)).source,
        ((P (pieceIdx x₀)).symm ≫ₕ P (pieceIdx x)) z = neckY z := by
      intro z hz
      rcases trans_cases pieceEmb' (pieceIdx x₀) (pieceIdx x) hz with h' | h' | h'
      · have := congrArg Fin.val h'.1
        omega
      · exact h'.2.2
      · omega
    obtain ⟨u₀, hu₀, c₁, c₂, hy, hf⟩ := chart_eventually_lift hx isOpen_annT
      (L := Lneck) (fun u hu => (hasFDerivAt_Lneck hu).choose_spec.1.continuousAt)
      (fun u hu => neckY_proj hu) htr (toY2_neckSrc_subset h.2.1)
    obtain ⟨D, hD, hdet⟩ := hasFDerivAt_Lneck hu₀
    rw [← hy] at hD
    rw [tangentCoordChange_eq hD hf]
    exact hdet
  · have htr : ∀ z ∈ ((P (pieceIdx x₀)).symm ≫ₕ P (pieceIdx x)).source,
        ((P (pieceIdx x₀)).symm ≫ₕ P (pieceIdx x)) z = psiY z := by
      intro z hz
      rcases trans_cases pieceEmb' (pieceIdx x₀) (pieceIdx x) hz with h' | h' | h'
      · have := congrArg Fin.val h'.1
        omega
      · omega
      · obtain ⟨-, q, hq, rfl, hv⟩ := h'
        rw [hv, psiY_neckY hq]
    have hz : P (pieceIdx x₀) x ∈ proj '' annPiT := by
      obtain ⟨-, q, hq, hzq, -⟩ := h
      rw [hzq]
      exact neckY_image_subset ⟨q, hq, rfl⟩
    obtain ⟨u₀, hu₀, c₁, c₂, hy, hf⟩ := chart_eventually_lift hx isOpen_annPiT
      (L := Linv) (fun u hu => (hasFDerivAt_Linv hu).choose_spec.1.continuousAt)
      (fun u hu => psiY_proj hu) htr hz
    obtain ⟨D, hD, hdet⟩ := hasFDerivAt_Linv hu₀
    rw [← hy] at hD
    rw [tangentCoordChange_eq hD hf]
    exact hdet

/-- The orientation of `Σ_g`: the standard one `std2` in every chart. -/
def chainOrientation (g : ℕ) : TangentOrientation (𝓡 2) (ChainSpace g) 2 where
  toFun _ := std2.orientation
  exists_frame x₀ := by
    refine ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) x₀).source,
      (chartAt (EuclideanSpace ℝ (Fin 2)) x₀).open_source.mem_nhds (mem_chart_source _ x₀),
      fun i x => ⟨x, (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) x₀).symm x (std2 i)⟩,
      fun i => continuousOn_frame x₀ (std2 i), true, fun x hx => ?_⟩
    have hdet := det_coordChange_pos x₀ x hx
    let T : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := LinearMap.equivOfDetNeZero _ hdet.ne'
    refine ⟨std2.map T, fun i => ⟨rfl, ?_⟩, iff_of_true ?_ rfl⟩
    · change tangentCoordChange (𝓡 2) x₀ x x (std2 i) =
        (trivializationAt (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡 2)) x₀).symm x (std2 i)
      rw [frame_apply hx]
    · exact (std2.orientation_comp_linearEquiv_eq_iff_det_pos T).2 hdet

/-- Near any point, the changes of charts of `Σ_g` keep the standard orientation of the plane:
they have positive Jacobian. -/
theorem eventually_map_std2 {g : ℕ} (x₀ : ChainSpace g) :
    ∀ᶠ x in 𝓝 x₀, ∃ A : TangentSpace (𝓡 2) x ≃ₗ[ℝ] TangentSpace (𝓡 2) x₀,
      (∀ v, A v = tangentCoordChange (𝓡 2) x x₀ x v) ∧
        _root_.Orientation.map _ A
            (std2.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation =
          (std2.reindex
            (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation := by
  filter_upwards [(chartAt (EuclideanSpace ℝ (Fin 2)) x₀).open_source.mem_nhds
    (mem_chart_source _ x₀)] with x hx
  set D := (tangentCoordChange (𝓡 2) x₀ x x :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) with hD
  set D' := (tangentCoordChange (𝓡 2) x x₀ x :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) with hD'
  have hdet : 0 < LinearMap.det D := det_coordChange_pos x₀ x hx
  have hcomp : D ∘ₗ D' = LinearMap.id := by
    refine LinearMap.ext fun v => ?_
    have hz : x ∈ (extChartAt (𝓡 2) x).source ∩ (extChartAt (𝓡 2) x₀).source ∩
        (extChartAt (𝓡 2) x).source := by
      simp only [extChartAt_source]
      exact ⟨⟨mem_chart_source _ x, hx⟩, mem_chart_source _ x⟩
    change tangentCoordChange (𝓡 2) x₀ x x (tangentCoordChange (𝓡 2) x x₀ x v) = v
    rw [tangentCoordChange_comp hz, tangentCoordChange_self hz.2]
  have hmul : LinearMap.det D * LinearMap.det D' = 1 := by
    rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
  have hdet' : 0 < LinearMap.det D' := (pos_iff_pos_of_mul_pos (hmul ▸ one_pos)).1 hdet
  refine ⟨(LinearMap.equivOfDetNeZero D' hdet'.ne' :
    EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2)), fun v => rfl, ?_⟩
  exact (_root_.Orientation.map_eq_iff_det_pos (M := EuclideanSpace ℝ (Fin 2))
    (std2.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)).orientation
    (LinearMap.equivOfDetNeZero D' hdet'.ne') (Fintype.card_fin _)).2 hdet'

end StandardSurface.TorusChain.Orient
