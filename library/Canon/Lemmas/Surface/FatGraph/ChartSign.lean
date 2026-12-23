/-
The sign of a chart of a space homeomorphic to an oriented surface.
-/
import Canon.Lemmas.Manifold.PlanarChart
import Canon.Lemmas.Manifold.Orientation.HomeomorphLocalDegree
import Canon.Lemmas.Topology.LocalSignComp
import Canon.Surface.Homeotopy

/-!
# Signs of planar charts against the orientation of a surface

* `Surface.chartSign`: whether a planar chart of a space agrees, at a point, with the orientation
  of a surface homeomorphic to it.
* `Surface.chartSign_planarChart`: it is one for the preferred charts of the standard orientation.
* `Surface.chartSign_eq_of_isPreconnected`: it is constant on connected sets.
* `Surface.chartSign_change`: changing the chart multiplies it by the sign of the change.
* `Surface.chartSign_map`: orientation-preserving homeomorphisms keep it.
-/

noncomputable section

open Set Topology Module
open scoped Manifold ComplexConjugate

namespace Surface

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The local sign of a composite read in charts is the product of the two local signs. -/
theorem localSign_planarRead_comp {A : OpenPartialHomeomorph X ℂ}
    {B : OpenPartialHomeomorph Y ℂ} {C : OpenPartialHomeomorph Z ℂ} {f : X → Y} {g : Y → Z}
    (hf : Continuous f) (hfi : Function.Injective f) (hg : Continuous g)
    (hgi : Function.Injective g) {x : X} (hx : x ∈ A.source) (hfx : f x ∈ B.source)
    (hgx : g (f x) ∈ C.source) :
    Complex.localSign (C ∘ (g ∘ f) ∘ A.symm) (A x) =
      Complex.localSign (C ∘ g ∘ B.symm) (B (f x)) *
        Complex.localSign (B ∘ f ∘ A.symm) (A x) := by
  have hval : (B ∘ f ∘ A.symm) (A x) = B (f x) := by simp [A.left_inv hx]
  rw [← hval, ← Complex.localSign_comp (OpenPartialHomeomorph.isOpen_planarDom hf)
    (OpenPartialHomeomorph.continuousOn_planarRead hf)
    (OpenPartialHomeomorph.injOn_planarRead hfi) (OpenPartialHomeomorph.isOpen_planarDom hg)
    (OpenPartialHomeomorph.continuousOn_planarRead hg)
    (OpenPartialHomeomorph.injOn_planarRead hgi) (OpenPartialHomeomorph.mem_planarDom hx hfx)
    (hval ▸ OpenPartialHomeomorph.mem_planarDom hfx hgx)]
  refine Complex.localSign_congr ?_
  filter_upwards [(OpenPartialHomeomorph.isOpen_planarDom (Φ := A) (Ψ := B) hf).mem_nhds
    (OpenPartialHomeomorph.mem_planarDom hx hfx)] with z hz
  show C (g (f (A.symm z))) = C (g (B.symm (B (f (A.symm z)))))
  rw [B.left_inv hz.2]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- The standard orientation of the plane, that of the basis `(1, 0)`, `(0, 1)`, to which signs
refer. -/
def planeModel : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
  _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 2))
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm)
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation

variable [IsManifold (𝓡 2) 1 S] (o : Manifold.Orientation (𝓡 2) S)

/-- The sign, one or minus one, of a chart at a point against the orientation of the surface. -/
def chartSign (θ : X ≃ₜ S) (χ : OpenPartialHomeomorph X ℂ) (z : X) : ℝ :=
  Complex.localSign (Manifold.planarChart (𝓡 2) (θ z) ∘ θ ∘ χ.symm) (χ z) *
    o.sign planeModel (θ z)

theorem sign_eq_one_or (x : S) : o.sign planeModel x = 1 ∨ o.sign planeModel x = -1 := by
  unfold Manifold.Orientation.sign
  split_ifs <;> simp

variable {o}

theorem mem_planarChart_source_iff {x y : S} :
    y ∈ (Manifold.planarChart (𝓡 2) x).source ↔
      y ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) x).source :=
  Manifold.mem_planarChart_source.trans (and_iff_left BoundarylessManifold.isInteriorPoint)

theorem mem_planarChart_source_self (x : S) : x ∈ (Manifold.planarChart (𝓡 2) x).source :=
  mem_planarChart_source_iff.2 (mem_chart_source _ x)

/-- Where the surface has the standard orientation in its preferred chart, this chart has the sign
one. -/
theorem chartSign_planarChart {x : S} (h : @Eq (_root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) (o.toFun x) planeModel) :
    chartSign o (Homeomorph.refl S) (Manifold.planarChart (𝓡 2) x) x = 1 := by
  set P := Manifold.planarChart (𝓡 2) x
  have hx : P x ∈ P.target := P.map_source (mem_planarChart_source_self x)
  have hP : IsOrientationPreservingAt (P ∘ Homeomorph.refl S ∘ P.symm) (P x) :=
    (isOrientationPreservingAt_id _).congr
      ((P.open_target.eventually_mem hx).mono fun z hz => (P.right_inv hz).symm)
  exact (congrArg₂ (· * ·) (if_pos hP) (o.sign_of_eq h)).trans (one_mul 1)

theorem chartSign_ne_zero (θ : X ≃ₜ S) (χ : OpenPartialHomeomorph X ℂ) (z : X) :
    chartSign o θ χ z ≠ 0 := by
  refine mul_ne_zero ?_ ?_
  · unfold Complex.localSign
    split_ifs <;> simp
  · rcases sign_eq_one_or o (θ z) with h | h <;> simp [h]

/-- Near a point the sign of a chart is constant. -/
theorem eventually_chartSign_eq (θ : X ≃ₜ S) (χ : OpenPartialHomeomorph X ℂ) {z₀ : X}
    (h : z₀ ∈ χ.source) : ∀ᶠ z in 𝓝 z₀, chartSign o θ χ z = chartSign o θ χ z₀ := by
  set P := Manifold.planarChart (𝓡 2) (θ z₀)
  have hP : θ z₀ ∈ P.source := mem_planarChart_source_self (θ z₀)
  have e1 : ∀ᶠ z in 𝓝 z₀, Complex.localSign (P ∘ θ ∘ χ.symm) (χ z) =
      Complex.localSign (P ∘ θ ∘ χ.symm) (χ z₀) :=
    (χ.continuousAt h).eventually (Complex.eventually_localSign_eq
      (OpenPartialHomeomorph.isOpen_planarDom θ.continuous)
      (OpenPartialHomeomorph.continuousOn_planarRead θ.continuous)
      (OpenPartialHomeomorph.injOn_planarRead θ.injective)
      (OpenPartialHomeomorph.mem_planarDom h hP))
  filter_upwards [e1, χ.open_source.mem_nhds h,
    θ.continuous.continuousAt.eventually (P.open_source.mem_nhds hP),
    θ.continuous.continuousAt.eventually (o.eventually_sign_mul_det_pos planeModel (θ z₀))]
    with z h1 hz hzP h2
  have h3 := Manifold.localSign_planarChart_mul_det_pos (mem_planarChart_source_self (θ z)) hzP
  have h4 : Complex.localSign (P ∘ θ ∘ χ.symm) (χ z) =
      Complex.localSign (P ∘ (Manifold.planarChart (𝓡 2) (θ z)).symm)
        (Manifold.planarChart (𝓡 2) (θ z) (θ z)) *
      Complex.localSign (Manifold.planarChart (𝓡 2) (θ z) ∘ θ ∘ χ.symm) (χ z) :=
    OpenPartialHomeomorph.localSign_planarRead_codomain θ.continuous θ.injective hz
      (mem_planarChart_source_self _) hzP
  have hc : 0 < o.sign planeModel (θ z) * o.sign planeModel (θ z₀) *
      Complex.localSign (P ∘ (Manifold.planarChart (𝓡 2) (θ z)).symm)
        (Manifold.planarChart (𝓡 2) (θ z) (θ z)) := by
    have := mul_pos h2 h3
    have hd : 0 ≤ (tangentCoordChange (𝓡 2) (θ z) (θ z₀) (θ z)).det ^ 2 := sq_nonneg _
    nlinarith
  rw [chartSign, chartSign, ← h1, h4]
  rcases sign_eq_one_or o (θ z) with a | a <;> rcases sign_eq_one_or o (θ z₀) with b | b <;>
    rcases Complex.localSign_eq_one_or (P ∘ (Manifold.planarChart (𝓡 2) (θ z)).symm)
      (Manifold.planarChart (𝓡 2) (θ z) (θ z)) with c | c <;>
    rw [a, b, c] at hc <;> first | linarith | (rw [a, b, c]; ring)

/-- The sign of a chart is constant on connected sets. -/
theorem chartSign_eq_of_isPreconnected (θ : X ≃ₜ S) (χ : OpenPartialHomeomorph X ℂ) {s : Set X}
    (hs : IsPreconnected s) (hsub : s ⊆ χ.source) {x y : X} (hx : x ∈ s) (hy : y ∈ s) :
    chartSign o θ χ x = chartSign o θ χ y := by
  refine hs.induction₂ (fun a b => chartSign o θ χ a = chartSign o θ χ b) (fun a ha => ?_)
    (fun a b c _ _ _ h1 h2 => h1.trans h2) (fun a b _ _ h => h.symm) hx hy
  filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_chartSign_eq θ χ (hsub ha))] with b hb
  exact hb.symm

/-- Changing the chart multiplies the sign by that of the change. -/
theorem chartSign_change (θ : X ≃ₜ S) {χ χ' : OpenPartialHomeomorph X ℂ} {z : X}
    (h : z ∈ χ.source) (h' : z ∈ χ'.source) :
    chartSign o θ χ z = chartSign o θ χ' z * Complex.localSign (χ' ∘ χ.symm) (χ z) := by
  rw [chartSign, chartSign]
  have := localSign_planarRead_comp (A := χ) (B := χ')
    (C := Manifold.planarChart (𝓡 2) (θ z)) continuous_id Function.injective_id θ.continuous
    θ.injective h h' (mem_planarChart_source_self _)
  simp only [id_eq, Function.id_comp, Function.comp_id] at this
  rw [this]
  ring

/-- An orientation-preserving homeomorphism of the surface read in planar charts has the sign of
the product of the signs of the orientation. -/
theorem localSign_planarChart_of_preserves {φ : S ≃ₜ S} (hφ : o.HomeomorphPreserves o φ) (x : S) :
    Complex.localSign (Manifold.planarChart (𝓡 2) (φ x) ∘ φ ∘
        (Manifold.planarChart (𝓡 2) x).symm) (Manifold.planarChart (𝓡 2) x x) =
      o.sign planeModel x * o.sign planeModel (φ x) := by
  obtain ⟨A, U, G, hA, hU, hG, hv⟩ :=
    Manifold.Orientation.homeomorphPreserves_iff_forall_exists_chart.1 hφ x
      BoundarylessManifold.isInteriorPoint
  let A' : (EuclideanSpace ℝ (Fin 2)) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin 2)) := A
  let L : (EuclideanSpace ℝ (Fin 2)) ≃ₗᵢ[ℝ] ℂ := Manifold.planeToComplex
  have hmap : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) A'
      (o.toFun x : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
          (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) = o.toFun (φ x) :=
    (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hA
  set v := extChartAt (𝓡 2) x x
  have hLv : L.symm (L v) = v := L.symm_apply_apply v
  set F : (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) := fun w =>
      extChartAt (𝓡 2) (φ x) (φ ((extChartAt (𝓡 2) x).symm w))
  have hFv : F v = extChartAt (𝓡 2) (φ x) (φ x) := by simp [F, v]
  have hdeg : ∀ (M : ℂ ≃L[ℝ] ℂ), 0 < (M : ℂ →L[ℝ] ℂ).det * LinearMap.det
      (A' : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2))) →
      IsOrientationPreservingAt ((fun w => M (L w)) ∘ F ∘ L.symm) (L v) := by
    intro M hM
    refine isOrientationPreservingAt_comp_of_deformation (a := L.symm) (A := A')
      (U := U) (G := G) (Da := L.symm.toContinuousLinearEquiv) (by rwa [hLv]) hG (fun w hw => ?_)
      L.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
      (Filter.Eventually.of_forall fun w => L.symm.continuous.continuousAt)
      (Db := (M : ℂ →L[ℝ] ℂ).comp L.toContinuousLinearEquiv.toContinuousLinearMap) ?_ ?_ ?_
    · rw [hLv, hFv]
      exact hv w hw
    · exact ((M : ℂ →L[ℝ] ℂ).comp L.toContinuousLinearEquiv.toContinuousLinearMap).hasFDerivAt
    · exact Filter.Eventually.of_forall fun w => (M.continuous.comp L.continuous).continuousAt
    · convert hM using 1
      rw [ContinuousLinearMap.det, ← LinearMap.det_conj (A' : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 2)) L.toLinearEquiv, ← LinearMap.det_comp]
      rfl
  have hread : (Manifold.planarChart (𝓡 2) (φ x) ∘ φ ∘ (Manifold.planarChart (𝓡 2) x).symm) =
      (fun w => L w) ∘ F ∘ L.symm := rfl
  rw [hread, show Manifold.planarChart (𝓡 2) x x = L v from rfl]
  have hne : LinearMap.det (A' : (EuclideanSpace ℝ (Fin 2)) →ₗ[ℝ] (EuclideanSpace ℝ (Fin 2))) ≠ 0 :=
      (LinearEquiv.isUnit_det' A').ne_zero
  rcases hne.lt_or_gt with hneg | hpos
  · have hop := hdeg Complex.conjCLE (mul_pos_of_neg_of_neg (by
      rw [ContinuousLinearMap.det]
      show LinearMap.det (Complex.conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) < 0
      rw [Complex.det_conjLIE]
      norm_num) hneg)
    have hnot : ¬ IsOrientationPreservingAt ((fun w => L w) ∘ F ∘ L.symm) (L v) :=
      fun h => Complex.not_isOrientationPreservingAt_conj h hop
    rw [Complex.localSign, if_neg hnot]
    have hsign : ∀ a b : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))),
        _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) A' a = b →
        a = planeModel ∧ b ≠ planeModel ∨ a ≠ planeModel ∧ b = planeModel := by
      intro a b hab
      rw [(_root_.Orientation.map_eq_neg_iff_det_neg a A' (Fintype.card_fin _)).2 hneg] at hab
      subst hab
      rcases _root_.Orientation.eq_or_eq_neg a planeModel (Fintype.card_fin _) with e | e
      · exact Or.inl ⟨e, by rw [e]; exact (Module.Ray.ne_neg_self _).symm⟩
      · exact Or.inr ⟨by rw [e]; exact (Module.Ray.ne_neg_self _).symm,
            by rw [e]; exact neg_neg planeModel⟩
    rcases hsign _ _ hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [o.sign_of_eq h1, o.sign_of_ne h2, one_mul]
    · rw [o.sign_of_ne h1, o.sign_of_eq h2, mul_one]
  · have hop : IsOrientationPreservingAt ((fun w => L w) ∘ F ∘ L.symm) (L v) :=
      hdeg (ContinuousLinearEquiv.refl ℝ ℂ) (by simpa [ContinuousLinearMap.det] using hpos)
    rw [Complex.localSign, if_pos hop]
    have hsign : ∀ a b : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))),
        _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) A' a = b →
        a = planeModel ∧ b = planeModel ∨ a ≠ planeModel ∧ b ≠ planeModel := by
      intro a b hab
      rw [(_root_.Orientation.map_eq_iff_det_pos a A' (Fintype.card_fin _)).2 hpos] at hab
      subst hab
      by_cases e : a = planeModel
      · exact Or.inl ⟨e, e⟩
      · exact Or.inr ⟨e, e⟩
    rcases hsign _ _ hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [o.sign_of_eq h1, o.sign_of_eq h2, one_mul]
    · rw [o.sign_of_ne h1, o.sign_of_ne h2]
      norm_num

/-- A homeomorphism which is conjugate to an orientation-preserving one keeps the sign. -/
theorem chartSign_map {θ : X ≃ₜ S} {Φ : X ≃ₜ X} {φ : S ≃ₜ S} (hθ : ∀ z, θ (Φ z) = φ (θ z))
    (hφ : o.HomeomorphPreserves o φ) {χ χ' : OpenPartialHomeomorph X ℂ} {z : X}
    (h : z ∈ χ.source) (h' : Φ z ∈ χ'.source) :
    chartSign o θ χ' (Φ z) * Complex.localSign (χ' ∘ Φ ∘ χ.symm) (χ z) =
      chartSign o θ χ z := by
  set P := Manifold.planarChart (𝓡 2) (θ z)
  set P' := Manifold.planarChart (𝓡 2) (θ (Φ z))
  have h1 := localSign_planarRead_comp (A := χ) (B := χ') (C := P') Φ.continuous Φ.injective
    θ.continuous θ.injective h h' (mem_planarChart_source_self _)
  have h2 := localSign_planarRead_comp (A := χ) (B := P) (C := P') θ.continuous θ.injective
    φ.continuous φ.injective h (mem_planarChart_source_self _)
    (hθ z ▸ mem_planarChart_source_self _)
  have h3 : Complex.localSign (P' ∘ φ ∘ P.symm) (P (θ z)) =
      o.sign planeModel (θ z) * o.sign planeModel (θ (Φ z)) := by
    simp only [P', P]
    rw [hθ z]
    exact localSign_planarChart_of_preserves hφ (θ z)
  rw [show (θ ∘ Φ : X → S) = φ ∘ θ from funext hθ, h2, h3] at h1
  rw [chartSign, chartSign, mul_right_comm, ← h1]
  rcases sign_eq_one_or o (θ (Φ z)) with a | a <;> simp [a, P, mul_comm]

end Surface

end
