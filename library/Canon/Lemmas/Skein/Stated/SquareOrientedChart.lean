import Canon.Lemmas.Skein.Stated.AffineOrientedCharts
import Canon.Lemmas.Skein.Stated.Square

/-!
# Oriented cube charts of the thickened square

Read in the coordinates `(x, y, z)` of the thickened square, an oriented cube chart of
`squareOrientation` is a smooth map of an open set containing the cube whose derivative has
positive determinant everywhere. Such a map avoids the boundary, so composing it with a map that
is smooth inside the thickened square and preserves the orientation there gives an oriented cube
chart again.
-/

noncomputable section

open Set Topology Function ThickenedOrientation
open scoped Manifold ContDiff

namespace SquareOrientedChart

open SquareEdgeChart (Square mirror coe_mirror_fst mirror_mirror)

attribute [local instance] SquareEdgeChart.fact_finrank SquareEdgeChart.fact_finrank_thick

/-- The coordinates `(x, y, z)` as a linear equivalence of the model vector space. -/
def coordsEquiv : ((E1 × E1) × E1) ≃L[ℝ] ℝ × ℝ × ℝ :=
  ((toE.symm.prodCongr toE.symm).prodCongr toE.symm).trans
    (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ)

/-- The coordinates `(x, y, z)` of a point of the thickened square. -/
def coord (w : ThickenedSquare) : ℝ × ℝ × ℝ := ((w.1.1 : ℝ), (w.1.2 : ℝ), (w.2 : ℝ))

/-- `coord` is continuous. -/
theorem continuous_coord : Continuous coord := by
  unfold coord
  fun_prop

/-- `coord` is injective. -/
theorem coord_injective : Injective coord := fun v w h => by
  simp only [coord, Prod.mk.injEq] at h
  exact Prod.ext (Prod.ext (Subtype.ext h.1) (Subtype.ext h.2.1)) (Subtype.ext h.2.2)

/-- `coordsEquiv` reads `squareCoord` as `coord`. -/
theorem coordsEquiv_squareCoord (w : ThickenedSquare) :
    coordsEquiv (squareCoord w) = coord w := by
  simp [coordsEquiv, squareCoord, coord]

/-- The standard linear isomorphism of the square halves the three coordinates. -/
theorem coordsEquiv_squareIso (v : ℝ × ℝ × ℝ) :
    coordsEquiv (squareIso v) = (2⁻¹ : ℝ) • v := by
  have e : ∀ a : ℝ, toEHalf a = toE (2⁻¹ * a) := fun a => by
    simp [toEHalf, Units.smul_def]
  simp [coordsEquiv, squareIso, e, Prod.ext_iff]
  exact ⟨rfl, rfl, rfl⟩

/-- `coordsEquiv ∘ squareIso` preserves the standard orientation of `ℝ³`. -/
theorem map_squareIso_coordsEquiv :
    Orientation.map (Fin 3) (squareIso.toLinearEquiv.trans coordsEquiv.toLinearEquiv)
      Canon.Skein.StandardBall.orientation = Canon.Skein.StandardBall.orientation := by
  refine (Orientation.map_eq_iff_det_pos _ _ (by simp)).2 ?_
  have h : ((squareIso.toLinearEquiv.trans coordsEquiv.toLinearEquiv :
      (ℝ × ℝ × ℝ) ≃ₗ[ℝ] ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) =
      (2⁻¹ : ℝ) • LinearMap.id :=
    LinearMap.ext fun v => coordsEquiv_squareIso v
  rw [h, LinearMap.det_smul, LinearMap.det_id]
  positivity

/-- The orientation of the thickened square at a point, read in the chart at that point. -/
theorem orientation_toFun (w : ThickenedSquare) :
    Orientation.reindex ℝ ((E1 × E1) × E1) (finCongr finrank_thickenedSquare)
        (squareOrientation.toFun w) =
      Orientation.map (Fin 3) (squareIso.toLinearEquiv.trans (squareSign w).toLinearEquiv)
        Canon.Skein.StandardBall.orientation := by
  show Orientation.reindex ℝ _ _ (Orientation.map _ (squareSign w).toLinearEquiv
    (Orientation.reindex ℝ _ _ (Orientation.map (Fin 3) squareIso.toLinearEquiv _))) = _
  rw [ThickHalfPlane.orientation_reindex_map, ThickHalfPlane.orientation_reindex_reindex_symm]
  exact ManifoldOrientation.orientation_map_map _ _ _

/-- A linear isomorphism into the model space carries the standard orientation to that of the
square at `w` exactly when its reading in coordinates has positive determinant. -/
theorem map_eq_iff_det_pos (w : ThickenedSquare) (M : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ) :
    Orientation.map (Fin 3) ((M.trans coordsEquiv.symm).trans (squareSign w)).toLinearEquiv
        Canon.Skein.StandardBall.orientation =
      Orientation.reindex ℝ ((E1 × E1) × E1) (finCongr finrank_thickenedSquare)
        (squareOrientation.toFun w) ↔
      0 < LinearMap.det (M.toLinearEquiv : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) := by
  have hA := map_squareIso_coordsEquiv
  rw [orientation_toFun, ← Orientation.map_eq_iff_det_pos Canon.Skein.StandardBall.orientation
    M.toLinearEquiv (by simp),
    ← (Orientation.map (Fin 3) ((squareSign w).symm.toLinearEquiv.trans
      coordsEquiv.toLinearEquiv)).injective.eq_iff, ManifoldOrientation.orientation_map_map,
    ManifoldOrientation.orientation_map_map]
  have h1 : ((M.trans coordsEquiv.symm).trans (squareSign w)).toLinearEquiv.trans
      ((squareSign w).symm.toLinearEquiv.trans coordsEquiv.toLinearEquiv) = M.toLinearEquiv :=
    LinearEquiv.ext fun v => by simp
  have h2 : (squareIso.toLinearEquiv.trans (squareSign w).toLinearEquiv).trans
      ((squareSign w).symm.toLinearEquiv.trans coordsEquiv.toLinearEquiv) =
        squareIso.toLinearEquiv.trans coordsEquiv.toLinearEquiv :=
    LinearEquiv.ext fun v => by simp
  rw [h1, h2, hA]

/-- A linear endomorphism of `ℝ³` of positive determinant, as an equivalence. -/
def equivOfDetPos (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ)
    (h : 0 < LinearMap.det (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)) :
    (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ :=
  (LinearMap.equivOfDetNeZero (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) h.ne').toContinuousLinearEquiv

/-- In coordinates an oriented cube chart is smooth, with derivative of positive determinant, on
an open set containing the cube. -/
theorem exists_of_mem {β : C(SkeinCube, ThickenedSquare)}
    (hβ : β ∈ SkeinCube.orientedCharts squareOrientation) :
    ∃ (U : Set (ℝ × ℝ × ℝ)) (T : ℝ × ℝ × ℝ → ThickenedSquare), IsOpen U ∧
      Icc (-1 : ℝ × ℝ × ℝ) 1 ⊆ U ∧ InjOn T U ∧
      (∀ p ∈ U, ContDiffAt ℝ ∞ (fun y => coord (T y)) p ∧
        0 < LinearMap.det ((fderiv ℝ (fun y => coord (T y)) p : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) :
          (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)) ∧
      ∀ q : SkeinCube, β q = T q.1 := by
  obtain ⟨-, U, T, hU, hsub, hT, hinj, hder, hβT⟩ := hβ
  refine ⟨U, T, hU, fun v hv =>
    hsub (⟨v.1, hv.1.1, hv.2.1⟩, ⟨v.2.1, hv.1.2.1, hv.2.2.1⟩, ⟨v.2.2, hv.1.2.2, hv.2.2.2⟩),
    hinj, fun p hp => ?_, fun q => ?_⟩
  · let e₁ := squareSign (T p)
    have hg : ContDiffAt ℝ ∞
        (fun y => extChartAt (((𝓡∂ 1).prod (𝓡∂ 1)).prod (𝓡∂ 1)) (T p) (T y)) p :=
      contMDiffAt_iff_contDiffAt.1
        (contMDiffAt_iff_target.1 ((hT p hp).contMDiffAt (hU.mem_nhds hp))).2
    let A : ((E1 × E1) × E1) ≃L[ℝ] ℝ × ℝ × ℝ := e₁.symm.trans coordsEquiv
    have hfun : (fun y => coord (T y)) = fun y =>
        A (extChartAt (((𝓡∂ 1).prod (𝓡∂ 1)).prod (𝓡∂ 1)) (T p) (T y) - squareOffset) := by
      funext y
      rw [extChartAt_thickenedSquare, ← coordsEquiv_squareCoord]
      simp [A, e₁]
    obtain ⟨e, he, heo⟩ := hder p hp
    have hd : HasFDerivAt (fun y => coord (T y))
        ((A : ((E1 × E1) × E1) →L[ℝ] ℝ × ℝ × ℝ).comp
          (e : (ℝ × ℝ × ℝ) →L[ℝ] (E1 × E1) × E1)) p := by
      rw [hfun, he]
      exact (A : ((E1 × E1) × E1) →L[ℝ] ℝ × ℝ × ℝ).hasFDerivAt.comp p
        ((hg.differentiableAt (by simp)).hasFDerivAt.sub_const squareOffset)
    refine ⟨?_, ?_⟩
    · rw [hfun]
      exact A.contDiff.contDiffAt.comp p (hg.sub contDiffAt_const)
    · rw [hd.fderiv]
      refine (map_eq_iff_det_pos (T p) (e.trans A)).1 ?_
      have h1 : (((e.trans A).trans coordsEquiv.symm).trans (squareSign (T p))).toLinearEquiv =
          e.toLinearEquiv :=
        LinearEquiv.ext fun v => by simp [A, e₁]
      rw [h1]
      exact heo
  · exact (hβT (⟨q.1.1, q.2.1.1, q.2.2.1⟩, ⟨q.1.2.1, q.2.1.2.1, q.2.2.2.1⟩,
      ⟨q.1.2.2, q.2.1.2.2, q.2.2.2.2⟩))

/-- A map of an open neighbourhood of the cube which is injective, smooth and of positive
Jacobian determinant in coordinates restricts to an oriented cube chart. -/
theorem mem_of {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) (hc : Icc (-1 : ℝ × ℝ × ℝ) 1 ⊆ U)
    {T : ℝ × ℝ × ℝ → ThickenedSquare} (hTc : ∀ p ∈ U, ContinuousAt T p) (hinj : InjOn T U)
    (hT : ∀ p ∈ U, ContDiffAt ℝ ∞ (fun y => coord (T y)) p ∧
      0 < LinearMap.det ((fderiv ℝ (fun y => coord (T y)) p : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) :
        (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ))
    {β : C(SkeinCube, ThickenedSquare)} (hβ : ∀ q : SkeinCube, β q = T q.1) :
    β ∈ SkeinCube.orientedCharts squareOrientation := by
  have hfun : ∀ p, (fun y => extChartAt (((𝓡∂ 1).prod (𝓡∂ 1)).prod (𝓡∂ 1)) (T p) (T y)) =
      fun y => squareOffset + (coordsEquiv.symm.trans (squareSign (T p))) (coord (T y)) := by
    intro p
    funext y
    rw [extChartAt_thickenedSquare, ← coordsEquiv_squareCoord]
    simp
  refine ⟨inferInstance, U, T, hU, fun q => hc (SkeinCube.ofStandardBall q).2,
    fun p hp => ContMDiffAt.contMDiffWithinAt ?_, hinj, fun p hp => ?_, fun q => hβ _⟩
  · rw [contMDiffAt_iff_target]
    refine ⟨hTc p hp, contMDiffAt_iff_contDiffAt.2 ?_⟩
    show ContDiffAt ℝ ∞ (fun y => extChartAt (((𝓡∂ 1).prod (𝓡∂ 1)).prod (𝓡∂ 1)) (T p) (T y)) p
    rw [hfun]
    exact contDiffAt_const.add
      ((coordsEquiv.symm.trans (squareSign (T p))).contDiff.contDiffAt.comp p (hT p hp).1)
  · let M := equivOfDetPos _ (hT p hp).2
    refine ⟨(M.trans coordsEquiv.symm).trans (squareSign (T p)), ?_,
      (map_eq_iff_det_pos (T p) M).2 (hT p hp).2⟩
    rw [hfun, fderiv_const_add]
    refine ((coordsEquiv.symm.trans (squareSign (T p))).toContinuousLinearMap.hasFDerivAt.comp p
        (((hT p hp).1.differentiableAt (by simp)).hasFDerivAt)).fderiv.symm

/-- A real function that is at least its value at `p` near `p` cannot be a coordinate of a map
with surjective derivative at `p`. -/
theorem not_isLocalExtr_of_det_pos {f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {p : ℝ × ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p)
    (hd : 0 < LinearMap.det ((fderiv ℝ f p : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) :
      (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ))
    (l : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) {v : ℝ × ℝ × ℝ} (hv : l v ≠ 0) :
    ¬ IsLocalExtr (fun y => l (f y)) p := fun h => by
  have h0 := h.fderiv_eq_zero
  rw [show fderiv ℝ (fun y => l (f y)) p = l.comp (fderiv ℝ f p) from
    (l.hasFDerivAt.comp p hf.hasFDerivAt).fderiv] at h0
  obtain ⟨w, hw⟩ := (equivOfDetPos _ hd).surjective v
  have := congrArg (fun L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ => L w) h0
  exact hv (by rw [← hw]; exact this)

/-- An oriented cube chart stays off the boundary of the thickened square. -/
theorem coord_mem_Ioo {T : ℝ × ℝ × ℝ → ThickenedSquare} {p : ℝ × ℝ × ℝ}
    (hf : DifferentiableAt ℝ (fun y => coord (T y)) p)
    (hd : 0 < LinearMap.det ((fderiv ℝ (fun y => coord (T y)) p :
      (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)) :
    ((T p).1.1 : ℝ) ∈ Ioo (-1 : ℝ) 1 ∧ ((T p).1.2 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by
  have key : ∀ (l : (ℝ × ℝ × ℝ) →L[ℝ] ℝ) (v : ℝ × ℝ × ℝ), l v ≠ 0 →
      (∀ w, l (coord w) ∈ Icc (-1 : ℝ) 1) → l (coord (T p)) ∈ Ioo (-1 : ℝ) 1 := by
    intro l v hv hl
    refine ⟨(hl _).1.lt_of_ne fun h => ?_, (hl _).2.lt_of_ne fun h => ?_⟩
    · refine not_isLocalExtr_of_det_pos hf hd l hv (Or.inl ?_)
      exact Filter.Eventually.of_forall fun y => by
        show l (coord (T p)) ≤ l (coord (T y))
        rw [← h]
        exact (hl _).1
    · refine not_isLocalExtr_of_det_pos hf hd l hv (Or.inr ?_)
      exact Filter.Eventually.of_forall fun y => by
        show l (coord (T y)) ≤ l (coord (T p))
        rw [h]
        exact (hl _).2
  exact ⟨key (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) (1, 0, 0) (by simp) fun w => w.1.1.2,
    key ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) (0, 1, 0)
      (by simp) fun w => w.1.2.2⟩

/-- A map of the square which is injective inside, and smooth there with positive Jacobian
determinant, carries oriented cube charts of the thickened square to oriented cube charts. -/
theorem prodMap_comp_mem (f : C(Square, Square))
    (G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hG : ∀ w : ThickenedSquare, coord (f w.1, w.2) = G (coord w))
    (hinj : InjOn f {w | (w.1 : ℝ) ∈ Ioo (-1 : ℝ) 1 ∧ (w.2 : ℝ) ∈ Ioo (-1 : ℝ) 1})
    (hd : ∀ v : ℝ × ℝ × ℝ, v.1 ∈ Ioo (-1 : ℝ) 1 → v.2.1 ∈ Ioo (-1 : ℝ) 1 →
      ContDiffAt ℝ ∞ G v ∧ 0 < LinearMap.det
        ((fderiv ℝ G v : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ))
    {β : C(SkeinCube, ThickenedSquare)} (hβ : β ∈ SkeinCube.orientedCharts squareOrientation) :
    (f.prodMap (ContinuousMap.id _)).comp β ∈ SkeinCube.orientedCharts squareOrientation := by
  obtain ⟨U, T, hU, hc, hTi, hT, hβT⟩ := exists_of_mem hβ
  have hTc : ∀ p ∈ U, ContinuousAt T p := fun p hp => by
    have h := (hT p hp).1.continuousAt
    have hL : LeftInverse
        (fun v : ℝ × ℝ × ℝ => ((clamp v.1, clamp v.2.1), clamp v.2.2)) coord := fun w =>
      coord_injective (by simp [coord, SquareEdgeChart.coe_clamp, Subtype.coe_prop])
    have hLc : Continuous fun v : ℝ × ℝ × ℝ => ((clamp v.1, clamp v.2.1), clamp v.2.2) :=
      ((continuous_clamp.comp continuous_fst).prodMk
        (continuous_clamp.comp (continuous_fst.comp continuous_snd))).prodMk
        (continuous_clamp.comp (continuous_snd.comp continuous_snd))
    exact ((hLc.continuousAt).comp h).congr (Filter.Eventually.of_forall fun y => hL (T y))
  have hin : ∀ p ∈ U, ((T p).1.1 : ℝ) ∈ Ioo (-1 : ℝ) 1 ∧ ((T p).1.2 : ℝ) ∈ Ioo (-1 : ℝ) 1 :=
    fun p hp => coord_mem_Ioo ((hT p hp).1.differentiableAt (by simp)) (hT p hp).2
  refine mem_of hU hc (T := fun y => (f (T y).1, (T y).2)) (fun p hp => ?_) (fun p hp q hq h => ?_)
    (fun p hp => ?_) fun q => by
      rw [ContinuousMap.comp_apply, hβT]
      rfl
  · exact (show Continuous fun w : ThickenedSquare => (f w.1, w.2) by fun_prop).continuousAt.comp
      (hTc p hp)
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact hTi hp hq (Prod.ext (hinj (hin p hp) (hin q hq) h1) h2)
  · have e : (fun y => coord (f (T y).1, (T y).2)) = G ∘ fun y => coord (T y) :=
      funext fun y => hG (T y)
    obtain ⟨hGs, hGd⟩ := hd (coord (T p)) (hin p hp).1 (hin p hp).2
    refine ⟨by rw [e]; exact hGs.comp p (hT p hp).1, ?_⟩
    rw [e, fderiv_comp p (hGs.differentiableAt (by simp))
      ((hT p hp).1.differentiableAt (by simp)), ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp]
    exact mul_pos hGd (hT p hp).2

/-- Mirroring both the cube and the square carries oriented cube charts to oriented cube
charts. -/
theorem mirror_comp_reflect_mem {β : C(SkeinCube, ThickenedSquare)}
    (hβ : β ∈ SkeinCube.orientedCharts squareOrientation) :
    (mirror.prodMap (ContinuousMap.id _)).comp (β.comp SkeinCube.reflect) ∈
      SkeinCube.orientedCharts squareOrientation := by
  obtain ⟨U, T, hU, hc, hTi, hT, hβT⟩ := exists_of_mem hβ
  let R : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
    (-ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ (ℝ × ℝ))
  have hR : LinearMap.det (R : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) = -1 := by
    rw [show (R : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ) = LinearMap.prodMap (-LinearMap.id) LinearMap.id
      from LinearMap.ext fun _ => rfl, LinearMap.det_prodMap]
    simp
  have hRR : ∀ v, R (R v) = v := fun v => Prod.ext (neg_neg v.1) rfl
  have hRc : ∀ q : SkeinCube, R q.1 = (SkeinCube.reflect q).1 := fun q => rfl
  have hcoord : ∀ w : ThickenedSquare, coord (mirror w.1, w.2) = R (coord w) := fun w =>
    Prod.ext (coe_mirror_fst w.1) rfl
  have hLc : Continuous fun v : ℝ × ℝ × ℝ => ((clamp v.1, clamp v.2.1), clamp v.2.2) :=
    ((continuous_clamp.comp continuous_fst).prodMk
      (continuous_clamp.comp (continuous_fst.comp continuous_snd))).prodMk
      (continuous_clamp.comp (continuous_snd.comp continuous_snd))
  have e : (fun y => coord (mirror (T (R y)).1, (T (R y)).2)) =
      R ∘ ((fun y => coord (T y)) ∘ R) := funext fun y => hcoord _
  refine mem_of (hU.preimage R.continuous) (T := fun y => (mirror (T (R y)).1, (T (R y)).2))
    (fun v hv => hc ?_) (fun p hp => ?_) (fun p hp q hq h => ?_) (fun p hp => ?_) fun q => by
      rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, hβT, hRc]
      rfl
  · rw [hRc ⟨v, hv⟩]
    exact (SkeinCube.reflect ⟨v, hv⟩).2
  · have hc' : ContinuousAt (fun y => coord (mirror (T (R y)).1, (T (R y)).2)) p := by
      rw [e]
      exact R.continuous.continuousAt.comp
        ((hT (R p) hp).1.continuousAt.comp R.continuous.continuousAt)
    exact (hLc.continuousAt.comp hc').congr (Filter.Eventually.of_forall fun y =>
      coord_injective (by simp [coord, SquareEdgeChart.coe_clamp, Subtype.coe_prop]))
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    have h3 := congrArg mirror h1
    rw [mirror_mirror, mirror_mirror] at h3
    simpa only [hRR] using congrArg R (hTi hp hq (Prod.ext h3 h2))
  · refine ⟨(by
      rw [e]
      exact R.contDiff.contDiffAt.comp p
        ((hT (R p) hp).1.comp p R.contDiff.contDiffAt)), ?_⟩
    rw [e, fderiv_comp p R.differentiableAt
      (((hT (R p) hp).1.differentiableAt (by simp)).comp p R.differentiableAt),
      fderiv_comp p ((hT (R p) hp).1.differentiableAt (by simp)) R.differentiableAt, R.fderiv,
      R.fderiv, ContinuousLinearMap.toLinearMap_comp, ContinuousLinearMap.toLinearMap_comp,
      LinearMap.det_comp, LinearMap.det_comp, hR]
    linarith [(hT (R p) hp).2]

end SquareOrientedChart
