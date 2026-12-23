/-
A surface-knot moved by diffeomorphisms of four-space as a family of embedded surfaces.
-/
import Canon.SurfaceKnot.RosemanMove
import Canon.Lemmas.SurfaceKnot.Genericity
import Canon.Lemmas.SurfaceKnot.Coordinates
import Canon.Lemmas.Manifold.CoordChangeOrientation
import Canon.Lemmas.Manifold.OrientationPreserves
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# The family of a moving surface-knot

An orientation of a surface gives an atlas with positive changes of coordinates: near a point the
chart there, composed with the exchange of the two coordinates where it is negative.  A smooth
family of diffeomorphisms of four-space moves a surface-knot along a family of surfaces over this
atlas, with an ambient isotopy; its projection, heights and normals are those of the moved
surface-knots.

## Main definitions

* `SurfaceKnot.atlas`: the atlas of an oriented surface.
* `SurfaceKnot.movingFamily`: the family of a moving surface-knot.
* `SurfaceKnot.movingAmbient`: its ambient isotopy.

## Main results

* `SurfaceKnot.shadowDeriv_movingFamily`, `SurfaceKnot.normal_movingFamily`: its differential
  data are those of the moved surface-knots.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace SurfaceKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E2 M] [IsManifold (𝓡 2) ∞ M]

/-- The orientation at a point is the standard one in the chart there. -/
def IsPositiveChart (o : Manifold.Orientation (𝓡 2) M) (a : M) : Prop :=
  _root_.Orientation.reindex ℝ (TangentSpace (𝓡 2) a) (finCongr finrank_euclideanSpace_fin)
    (o.toFun a) = (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation

open Classical in
/-- The coordinates that are positive at a point, from those of the chart there. -/
def chartFlip (o : Manifold.Orientation (𝓡 2) M) (a : M) : E2 ≃L[ℝ] E2 :=
  if IsPositiveChart o a then ContinuousLinearEquiv.refl ℝ E2
  else (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
    (Equiv.swap (0 : Fin 2) 1)).toContinuousLinearEquiv

/-- The domain of the positive chart at a point. -/
def chartDomain (o : Manifold.Orientation (𝓡 2) M) (a : M) : Set M :=
  interior {x | ∃ T : TangentSpace (𝓡 2) x ≃ₗ[ℝ] TangentSpace (𝓡 2) a,
    (∀ v, T v = tangentCoordChange (𝓡 2) x a x v) ∧
      _root_.Orientation.map (Fin (Module.finrank ℝ E2)) T (o.toFun x) = o.toFun a}

theorem mem_chartDomain (o : Manifold.Orientation (𝓡 2) M) (a : M) : a ∈ chartDomain o a :=
  mem_interior_iff_mem_nhds.2 (o.locally_const a)

theorem det_chartFlip (o : Manifold.Orientation (𝓡 2) M) (a : M) [Decidable (IsPositiveChart o a)] :
    (chartFlip o a : E2 →L[ℝ] E2).det = if IsPositiveChart o a then 1 else -1 := by
  unfold chartFlip
  split_ifs with h
  · simp [ContinuousLinearMap.det]
  · rw [E2.det_eq]
    simp [Equiv.swap_apply_left, Equiv.swap_apply_right]

theorem chartFlip_symm (o : Manifold.Orientation (𝓡 2) M) (a : M) :
    (chartFlip o a).symm = chartFlip o a := by
  unfold chartFlip
  split_ifs with h
  · rfl
  · ext v i
    fin_cases i <;> simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply]

/-- Positive coordinates at corresponding points turn the differential of an orientation-preserving
map into a map of positive determinant. -/
theorem det_chartFlip_mul_pos_of_map {N : Type*} [TopologicalSpace N] [ChartedSpace E2 N]
    [IsManifold (𝓡 2) ∞ N] {o : Manifold.Orientation (𝓡 2) M}
    {o' : Manifold.Orientation (𝓡 2) N} {a : M} {b : N} (T : E2 ≃ₗ[ℝ] E2)
    (hT : _root_.Orientation.map (Fin (Module.finrank ℝ E2)) T
      (o.toFun a : _root_.Orientation ℝ E2 (Fin (Module.finrank ℝ E2))) = o'.toFun b) :
    0 < (chartFlip o' b : E2 →L[ℝ] E2).det * LinearMap.det (T : E2 →ₗ[ℝ] E2) *
      (chartFlip o a : E2 →L[ℝ] E2).det := by
  classical
  have hcard : Fintype.card (Fin (Module.finrank ℝ E2)) = Module.finrank ℝ E2 := by simp
  set oa : _root_.Orientation ℝ E2 (Fin (Module.finrank ℝ E2)) := o.toFun a
  set ob : _root_.Orientation ℝ E2 (Fin (Module.finrank ℝ E2)) := o'.toFun b
  set reidx := _root_.Orientation.reindex ℝ E2
    (finCongr finrank_euclideanSpace_fin : Fin (Module.finrank ℝ E2) ≃ Fin 2)
  set σ := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation
  have hneg : reidx (-oa) = -reidx oa := _root_.Orientation.reindex_neg _ oa
  have hσ : σ ≠ -σ := (Module.Ray.ne_neg_self σ)
  have hpa : IsPositiveChart o a ↔ reidx oa = σ := Iff.rfl
  have hpb : IsPositiveChart o' b ↔ reidx ob = σ := Iff.rfl
  have hor := (reidx oa).eq_or_eq_neg σ (by simp)
  rw [det_chartFlip, det_chartFlip]
  rcases ob.eq_or_eq_neg oa hcard with heq | heq
  · have hpos := (_root_.Orientation.map_eq_iff_det_pos oa T hcard).1 (hT.trans heq)
    rw [show IsPositiveChart o' b ↔ IsPositiveChart o a by rw [hpa, hpb, heq]]
    split_ifs <;> linarith
  · have hneg' := (_root_.Orientation.map_eq_neg_iff_det_neg oa T hcard).1 (hT.trans heq)
    rw [hpa, hpb, heq, hneg]
    rcases hor with h | h
    · simp [h, hσ.symm]
      linarith
    · rw [h, if_pos (neg_neg σ), if_neg hσ.symm]
      linarith

/-- Read in positive coordinates, the changes of the charts preserve the orientation. -/
theorem det_chartFlip_mul_pos (o : Manifold.Orientation (𝓡 2) M) {a b y : M}
    (hya : y ∈ (chartAt E2 a).source) (hyb : y ∈ (chartAt E2 b).source)
    (ha : y ∈ chartDomain o a) (hb : y ∈ chartDomain o b) :
    0 < (chartFlip o b : E2 →L[ℝ] E2).det * (tangentCoordChange (𝓡 2) a b y).det *
      (chartFlip o a : E2 →L[ℝ] E2).det := by
  classical
  have hyy := mem_chart_source E2 y
  obtain ⟨Ta, hTa, ha⟩ := interior_subset ha
  obtain ⟨Tb, hTb, hb⟩ := interior_subset hb
  set T := Manifold.coordChangeEquiv (I := 𝓡 2) hya hyb with hT
  set S := Manifold.coordChangeEquiv (I := 𝓡 2) hyy hya with hS
  -- the three orientations as orientations of the plane
  set oy : _root_.Orientation ℝ E2 (Fin (Module.finrank ℝ E2)) := o.toFun y with hoy
  set oa : _root_.Orientation ℝ E2 (Fin (Module.finrank ℝ E2)) := o.toFun a with hoa
  set ob : _root_.Orientation ℝ E2 (Fin (Module.finrank ℝ E2)) := o.toFun b with hob
  have hA : _root_.Orientation.map _ S oy = oa := by
    rw [hS, ← Manifold.eq_coordChangeEquiv (I := 𝓡 2) hyy hya (A := Ta) hTa]; exact ha
  have hB : _root_.Orientation.map _ (Manifold.coordChangeEquiv (I := 𝓡 2) hyy hyb) oy = ob := by
    rw [← Manifold.eq_coordChangeEquiv (I := 𝓡 2) hyy hyb (A := Tb) hTb]; exact hb
  have hab : _root_.Orientation.map _ T oa = ob := by
    rw [← hA, ← hB, ← Manifold.coordChangeEquiv_trans (I := 𝓡 2) hyy hya hyb,
      Manifold.Orientation.map_trans_apply]
  have hdet : LinearMap.det (T : E2 →ₗ[ℝ] E2) = (tangentCoordChange (𝓡 2) a b y).det := rfl
  rw [← hdet]
  exact det_chartFlip_mul_pos_of_map T hab

/-- The atlas of an oriented surface: near each point the chart there in positive coordinates. -/
def atlas (o : Manifold.Orientation (𝓡 2) M) : Atlas M where
  chart a := ((chartAt E2 a).restrOpen (chartDomain o a) isOpen_interior).transHomeomorph
    (chartFlip o a).toHomeomorph
  mem_source a := ⟨mem_chart_source E2 a, mem_chartDomain o a⟩
  smooth_change a b := by
    have h : ContDiffOn ℝ ∞ (chartAt E2 b ∘ (chartAt E2 a).symm)
        ((chartAt E2 a).target ∩ (chartAt E2 a).symm ⁻¹' (chartAt E2 b).source) := by
      simpa [extChartAt, ModelWithCorners.range_eq_univ, PartialEquiv.trans_source,
        Set.preimage_comp] using
        contDiffOn_ext_coord_change (I := 𝓡 2) (n := ∞) (x := b) (x' := a) (M := M)
    refine ((chartFlip o b).contDiff.comp_contDiffOn
      (h.comp ((chartFlip o a).symm.contDiff.contDiffOn) fun x hx => ?_))
    exact ⟨hx.1.1, hx.2.1⟩
  det_change_pos a b := by
    intro x hx
    set x' := (chartFlip o a).symm x with hx'
    set y := (chartAt E2 a).symm x' with hy
    have hya : y ∈ (chartAt E2 a).source := (chartAt E2 a).map_target hx.1.1
    have hxy : chartAt E2 a y = x' := (chartAt E2 a).right_inv hx.1.1
    have hT : fderiv ℝ (chartAt E2 b ∘ (chartAt E2 a).symm) x' =
        tangentCoordChange (𝓡 2) a b y := by
      simp [← hxy, Function.comp_def]
    have hd : fderiv ℝ (chartFlip o b ∘ ((chartAt E2 b ∘ (chartAt E2 a).symm) ∘
        (chartFlip o a).symm)) x = (chartFlip o b : E2 →L[ℝ] E2).comp
          ((tangentCoordChange (𝓡 2) a b y).comp ((chartFlip o a).symm : E2 →L[ℝ] E2)) := by
      rw [(chartFlip o b).comp_fderiv, (chartFlip o a).symm.comp_right_fderiv, hT]
    have hpos := det_chartFlip_mul_pos o hya hx.2.1 hx.1.2 hx.2.2
    change 0 < (fderiv ℝ (chartFlip o b ∘ ((chartAt E2 b ∘ (chartAt E2 a).symm) ∘
        (chartFlip o a).symm)) x).det
    rw [hd]
    simpa [ContinuousLinearMap.det, LinearMap.det_comp, chartFlip_symm, mul_assoc] using hpos

theorem atlas_chart_apply (o : Manifold.Orientation (𝓡 2) M) (a b : M) :
    (atlas o).chart a b = chartFlip o a (chartAt E2 a b) := rfl

theorem atlas_chart_symm_apply (o : Manifold.Orientation (𝓡 2) M) (a : M) (x : E2) :
    ((atlas o).chart a).symm x = (chartAt E2 a).symm ((chartFlip o a).symm x) := rfl

variable [CompactSpace M] [T2Space M] (K : SurfaceKnot M)

/-- A surface-knot in the chart at a point, in positive coordinates. -/
theorem comp_atlas_chart_symm {β : Type*} (f : M → β) (a : M) :
    f ∘ ((atlas K.orientation).chart a).symm =
      (f ∘ (extChartAt (𝓡 2) a).symm) ∘ (chartFlip K.orientation a).symm := by
  funext x
  simp [atlas_chart_symm_apply, extChartAt]

/-- The centre of the chart at a point, in positive coordinates. -/
theorem chartFlip_symm_chart_self (a : M) :
    (chartFlip K.orientation a).symm ((atlas K.orientation).chart a a) =
      extChartAt (𝓡 2) a a := by
  simp [atlas_chart_apply, extChartAt]

/-- A surface-knot is smooth in every chart. -/
theorem contDiffOn_extChartAt_symm (a : M) :
    ContDiffOn ℝ ∞ (K.toFun ∘ (extChartAt (𝓡 2) a).symm) (extChartAt (𝓡 2) a).target :=
  (K.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm a)).contDiffOn

/-- The tangent vectors of a surface-knot in positive coordinates. -/
theorem tangent_atlas (a : M) (i : Fin 2) :
    (atlas K.orientation).tangent K.toFun a i = mfderiv (𝓡 2) (𝓡 4) K.toFun a
      ((chartFlip K.orientation a).symm (EuclideanSpace.single i 1)) := by
  rw [Atlas.tangent, comp_atlas_chart_symm, ContinuousLinearEquiv.comp_right_fderiv,
    chartFlip_symm_chart_self]
  simp [mfderiv, (K.contMDiff a).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0),
    writtenInExtChartAt, Function.comp_def]
  rfl

variable {ψ : ℝ → E4 ≃ₘ⟮𝓡 4, 𝓡 4⟯ E4}
  (hψ : ContDiff ℝ ∞ fun p : ℝ × E4 => ψ p.1 p.2)

/-- The family of the surface-knot moved by a family of diffeomorphisms. -/
def movingFamily : Family (atlas K.orientation) where
  toFun s := (K.moved (ψ s)).toFun
  continuous_uncurry :=
    hψ.continuous.comp (continuous_fst.prodMk (K.contMDiff.continuous.comp continuous_snd))
  injective s := (K.moved (ψ s)).injective
  contDiffOn a := by
    refine hψ.comp_contDiffOn (contDiffOn_fst.prodMk ?_)
    refine ((K.contDiffOn_extChartAt_symm a).comp
      ((chartFlip K.orientation a).symm.contDiff.comp contDiff_snd).contDiffOn
      fun p hp => ?_).congr fun p _ => ?_
    · simpa [extChartAt] using hp.2.1
    · exact congrFun (K.comp_atlas_chart_symm K.toFun a) p.2
  immersion s a := by
    have h : (atlas K.orientation).tangent (K.moved (ψ s)).toFun a = fun i =>
        mfderiv (𝓡 2) (𝓡 4) (K.moved (ψ s)).toFun a
          ((chartFlip K.orientation a).symm (EuclideanSpace.single i 1)) :=
      funext fun i => (K.moved (ψ s)).tangent_atlas a i
    rw [h]
    set L : E2 →L[ℝ] E4 := mfderiv (𝓡 2) (𝓡 4) (K.moved (ψ s)).toFun a with hL
    have hLinj : Function.Injective L := (K.moved (ψ s)).mfderiv_injective a
    have hb := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent.map'
      (L.comp ((chartFlip K.orientation a).symm : E2 →L[ℝ] E2)).toLinearMap
      (LinearMap.ker_eq_bot.2 (hLinj.comp (chartFlip K.orientation a).symm.injective))
    have e : (fun i => L ((chartFlip K.orientation a).symm (EuclideanSpace.single i 1))) =
        (L.comp ((chartFlip K.orientation a).symm : E2 →L[ℝ] E2)).toLinearMap ∘
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis :=
      funext fun i => by simp
    exact e ▸ hb

theorem shadow_movingFamily (s : ℝ) :
    (K.movingFamily hψ).shadow s = (K.moved (ψ s)).shadow := rfl

/-- The differential of the projection, in positive coordinates. -/
theorem shadowDeriv_movingFamily (s : ℝ) (a : M) :
    (K.movingFamily hψ).shadowDeriv s a = ((K.moved (ψ s)).shadowDeriv a).comp
      ((chartFlip K.orientation a).symm : E2 →L[ℝ] E2) := by
  rw [Family.shadowDeriv, SurfaceKnot.shadowDeriv, shadow_movingFamily, comp_atlas_chart_symm,
    ContinuousLinearEquiv.comp_right_fderiv, chartFlip_symm_chart_self]
  rfl

/-- The projection is an immersion at the same points. -/
theorem isImmersedAt_movingFamily (s : ℝ) (a : M) :
    (K.movingFamily hψ).IsImmersedAt s a ↔
      Function.Injective ((K.moved (ψ s)).shadowDeriv a) := by
  rw [Family.IsImmersedAt, shadowDeriv_movingFamily, ContinuousLinearMap.coe_comp]
  exact Function.Injective.of_comp_iff' _ (chartFlip K.orientation a).symm.bijective

/-- The normal is that of the moved surface-knot. -/
theorem normal_movingFamily (s : ℝ) (a : M) :
    (K.movingFamily hψ).normal s a = (K.moved (ψ s)).normal a := by
  classical
  rw [Family.normal, Family.shadowTangent_eq, Family.shadowTangent_eq, shadowDeriv_movingFamily]
  unfold SurfaceKnot.normal
  rw [chartFlip_symm]
  unfold chartFlip
  by_cases h : IsPositiveChart K.orientation a
  · simp only [if_pos h]
    erw [if_pos h]
    rw [one_smul]
    rfl
  · simp only [if_neg h]
    erw [if_neg h]
    ext i
    fin_cases i <;>
      simp [cross₃_apply_zero, cross₃_apply_one, cross₃_apply_two, crossProduct,
        LinearIsometryEquiv.piLpCongrLeft_single] <;> ring

include hψ in
/-- The diffeomorphisms together with the time are a homeomorphism of `ℝ × ℝ⁴`. -/
theorem continuous_symm_apply : Continuous fun p : ℝ × E4 => (ψ p.1).symm p.2 := by
  let Φ : ℝ × E4 ≃ ℝ × E4 :=
    ⟨fun p => (p.1, ψ p.1 p.2), fun p => (p.1, (ψ p.1).symm p.2),
      fun p => Prod.ext rfl ((ψ p.1).symm_apply_apply p.2),
      fun p => Prod.ext rfl ((ψ p.1).apply_symm_apply p.2)⟩
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_fst.prodMk hψ
  have hopen : IsOpenMap Φ := IsOpenMap.of_nhds_le fun p => by
    set L := fderiv ℝ Φ p with hL
    have hF : HasStrictFDerivAt (fun q : ℝ × E4 => ψ q.1 q.2)
        (fderiv ℝ (fun q : ℝ × E4 => ψ q.1 q.2) p) p :=
      hψ.contDiffAt.hasStrictFDerivAt (by simp)
    have hLeq : L = (ContinuousLinearMap.fst ℝ ℝ E4).prod
        (fderiv ℝ (fun q : ℝ × E4 => ψ q.1 q.2) p) :=
      (hasFDerivAt_fst.prodMk hF.hasFDerivAt).fderiv
    have hinj : Function.Injective L := (injective_iff_map_eq_zero L).2 fun v hv => by
      rw [hLeq] at hv
      obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 hv
      have h1 : v.1 = 0 := h1
      have hslice : fderiv ℝ (ψ p.1) p.2 v.2 = 0 := by
        rw [← h2, show v = (0, v.2) from Prod.ext h1 rfl]
        exact DFunLike.congr_fun (hF.hasFDerivAt.comp p.2
          ((hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id (𝕜 := ℝ) p.2))).fderiv v.2
      have hm : Function.Injective (mfderiv (𝓡 4) (𝓡 4) (ψ p.1) p.2) :=
        ((ψ p.1).mfderivToContinuousLinearEquiv (by simp) p.2).injective
      rw [mfderiv_eq_fderiv] at hm
      exact Prod.ext h1 (hm (hslice.trans (map_zero _).symm))
    have hd : HasStrictFDerivAt Φ
        ((LinearEquiv.ofInjectiveEndo L.toLinearMap hinj).toContinuousLinearEquiv :
          ℝ × E4 →L[ℝ] ℝ × E4) p := by
      refine (hΦ.contDiffAt.hasStrictFDerivAt (by simp)).congr_fderiv ?_
      ext v <;> rfl
    exact hd.map_nhds_eq_of_equiv.ge
  exact continuous_snd.comp (Φ.toHomeomorphOfContinuousOpen hΦ.continuous hopen).symm.continuous

/-- The ambient isotopy of the moving surface-knot. -/
def movingAmbient : (K.movingFamily hψ).Ambient where
  toHomeo s := (ψ 0).toHomeomorph.symm.trans (ψ s).toHomeomorph
  continuous_uncurry :=
    hψ.continuous.comp (continuous_fst.prodMk ((ψ 0).symm.continuous.comp continuous_snd))
  continuous_symm := (ψ 0).continuous.comp (continuous_symm_apply hψ)
  apply_eq s a := by
    show ψ s ((ψ 0).symm (ψ 0 (K.toFun a))) = ψ s (K.toFun a)
    rw [(ψ 0).symm_apply_apply]

end SurfaceKnot
