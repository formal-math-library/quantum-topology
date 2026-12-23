import Canon.Models.FramedOneTransfer.Header
import Canon.Models.FramedOneTransfer.ModelChange
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section

open Set Function Manifold Module
open scoped Manifold ContDiff Topology

/-- The model of `Cobordism` at `n = 0`. -/
local notation "𝓑0" => ModelWithCorners.prod (𝓡 0) (𝓡∂ 1)
/-- Its model space. -/
local notation "ℍ0" => ModelProd (EuclideanSpace ℝ (Fin 0)) (EuclideanHalfSpace 1)

namespace FramedOneTransfer

/-- Two charted-space structures with the same atlas and the same preferred charts are equal. -/
theorem chartedSpace_ext {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
    {c₁ c₂ : ChartedSpace H M} (ha : c₁.atlas = c₂.atlas)
    (hc : ∀ x, c₁.chartAt x = c₂.chartAt x) : c₁ = c₂ := by
  obtain ⟨a₁, f₁, _, _⟩ := c₁
  obtain ⟨a₂, f₂, _, _⟩ := c₂
  obtain rfl : a₁ = a₂ := ha
  obtain rfl : f₁ = f₂ := funext hc
  rfl

/-- The charts of `OnB W` (header) are those of `halfLine.symm.Carrier W` (`ModelChange`). -/
theorem onB_chartedSpace_eq (W : Type) [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 1) W] :
    instChartedSpaceModelProdEuclideanSpaceRealFinOfNatNatEuclideanHalfSpaceOnB W =
      (ModelChange.instChartedSpaceCarrier ModelChange.halfLine.symm W :
        ChartedSpace ℍ0 (OnB W)) := by
  refine chartedSpace_ext ?_ fun x ↦ (OpenPartialHomeomorph.transHomeomorph_eq_trans _ _).symm
  show image2 OpenPartialHomeomorph.trans (atlas (EuclideanHalfSpace 1) W)
      {modelEquiv.symm.toOpenPartialHomeomorph} = _
  rw [image2_singleton_right]
  exact image_congr fun φ _ ↦ (φ.transHomeomorph_eq_trans _).symm

/-- The charts of `OnH V` (header) are those of `halfLine.Carrier V` (`ModelChange`). -/
theorem onH_chartedSpace_eq (V : Type) [TopologicalSpace V] [ChartedSpace ℍ0 V] :
    instChartedSpaceEuclideanHalfSpaceOfNatNatOnHOfModelProdEuclideanSpaceRealFin V =
      (ModelChange.instChartedSpaceCarrier ModelChange.halfLine V :
        ChartedSpace (EuclideanHalfSpace 1) (OnH V)) := by
  refine chartedSpace_ext ?_ fun x ↦ (OpenPartialHomeomorph.transHomeomorph_eq_trans _ _).symm
  show image2 OpenPartialHomeomorph.trans (atlas ℍ0 V) {modelEquiv.toOpenPartialHomeomorph} = _
  rw [image2_singleton_right]
  exact image_congr fun φ _ ↦ (φ.transHomeomorph_eq_trans _).symm

/-- F1a: a smooth manifold on `𝓡∂ 1` is a smooth manifold on `𝓑 0`, read on `OnB`. -/
theorem f1a : F1a := by
  intro W _ _ _
  rw [onB_chartedSpace_eq W]
  exact ModelChange.halfLine_symm_isManifold W

/-- F1a': a smooth manifold on `𝓑 0` is a smooth manifold on `𝓡∂ 1`, read on `OnH`. -/
theorem f1a' : F1a' := by
  intro V _ _ _
  rw [onH_chartedSpace_eq V]
  exact ModelChange.halfLine_isManifold V

/-- `∞ ≠ 0` in `WithTop ℕ∞`, the nondegeneracy asked by `mfderivToContinuousLinearEquiv`. -/
theorem infty_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 :=
  WithTop.coe_ne_zero.2 ENat.top_ne_zero

/-- F1c: the model change keeps the boundary, both ways. -/
theorem f1c : F1c := by
  refine ⟨fun W _ _ ↦ ?_, fun V _ _ ↦ ?_⟩
  · rw [onB_chartedSpace_eq W]
    ext x
    refine ⟨fun h ↦ ⟨x, (ModelChange.halfLine.symm.mem_boundary_iff (M := W) x).1 h, rfl⟩,
      ?_⟩
    rintro ⟨y, hy, rfl⟩
    exact (ModelChange.halfLine.symm.mem_boundary_iff (M := W) y).2 hy
  · rw [onH_chartedSpace_eq V]
    ext x
    refine ⟨fun h ↦ ⟨x, (ModelChange.halfLine.mem_boundary_iff (M := V) x).1 h, rfl⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩
    exact (ModelChange.halfLine.mem_boundary_iff (M := V) y).2 hy

namespace ModelChange

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} {I' : ModelWithCorners 𝕜 E' H'} (c : ModelChange I I')
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] (n : WithTop ℕ∞)

/-- In charts, `toCarrier` is `c.lin`: its differential at every point is `c.lin`. -/
theorem hasMFDerivAt_toCarrier (x : M) :
    HasMFDerivAt I I' (c.toCarrier M n) x (c.lin : E →L[𝕜] E') := by
  refine ⟨(c.toCarrier M n).continuous.continuousAt, ?_⟩
  have key : ∀ y ∈ (extChartAt I x).target,
      writtenInExtChartAt I I' x (c.toCarrier M n) y = c.lin y := by
    intro y hy
    show extChartAt I' (c.equiv M x) (c.equiv M ((extChartAt I x).symm y)) = c.lin y
    rw [c.extChartAt_apply, (extChartAt I x).right_inv hy]
  refine (c.lin : E →L[𝕜] E').hasFDerivWithinAt.congr_of_eventuallyEq ?_ ?_
  · exact Filter.mem_of_superset (extChartAt_target_mem_nhdsWithin x) key
  · exact key _ ((extChartAt I x).map_source (mem_extChartAt_source x))

/-- In charts, the inverse of `toCarrier` is `c.lin.symm`: so is its differential. -/
theorem hasMFDerivAt_toCarrier_symm (x : M) :
    HasMFDerivAt I' I (c.toCarrier M n).symm (c.equiv M x) (c.lin.symm : E' →L[𝕜] E) := by
  refine ⟨(c.toCarrier M n).symm.continuous.continuousAt, ?_⟩
  have key : ∀ y ∈ (extChartAt I' (c.equiv M x)).target,
      writtenInExtChartAt I' I (c.equiv M x) (c.toCarrier M n).symm y = c.lin.symm y := by
    intro y hy
    have h : c.lin.symm y ∈ (extChartAt I x).target := by
      rw [← mem_preimage, ← c.extChartAt_target]
      exact hy
    show extChartAt I x ((extChartAt I' (c.equiv M x)).symm y) = c.lin.symm y
    rw [c.extChartAt_symm_apply]
    exact (extChartAt I x).right_inv h
  refine (c.lin.symm : E' →L[𝕜] E).hasFDerivWithinAt.congr_of_eventuallyEq ?_ ?_
  · exact Filter.mem_of_superset (extChartAt_target_mem_nhdsWithin _) key
  · exact key _ ((extChartAt I' _).map_source (mem_extChartAt_source _))

/-- The differential of `toCarrier`. -/
theorem mfderiv_toCarrier (x : M) (v : E) : mfderiv I I' (c.toCarrier M n) x v = c.lin v := by
  rw [(c.hasMFDerivAt_toCarrier M n x).mfderiv]
  rfl

/-- The differential of the inverse of `toCarrier`. -/
theorem mfderiv_toCarrier_symm (x : M) (v : E') :
    mfderiv I' I (c.toCarrier M n).symm (c.equiv M x) v = c.lin.symm v := by
  rw [(c.hasMFDerivAt_toCarrier_symm M n x).mfderiv]
  rfl

/-- The differential of `toCarrier` is injective. -/
theorem injective_mfderiv_toCarrier (x : M) : Injective (mfderiv I I' (c.toCarrier M n) x) := by
  rw [(c.hasMFDerivAt_toCarrier M n x).mfderiv]
  exact c.lin.injective

/-- The differential of the inverse of `toCarrier` is injective. -/
theorem injective_mfderiv_toCarrier_symm (x : M) :
    Injective (mfderiv I' I (c.toCarrier M n).symm (c.equiv M x)) := by
  rw [(c.hasMFDerivAt_toCarrier_symm M n x).mfderiv]
  exact c.lin.symm.injective

end ModelChange

/-- F1b: the identifications `W ⇄ OnB W` are smooth with injective derivatives. -/
theorem f1b : F1b := by
  intro W _ _ _
  rw [onB_chartedSpace_eq W]
  let Φ := ModelChange.halfLine.symm.toCarrier W ∞
  exact ⟨Φ.contMDiff, Φ.symm.contMDiff,
    fun x ↦ ModelChange.halfLine.symm.injective_mfderiv_toCarrier W ∞ x,
    fun x ↦ ModelChange.halfLine.symm.injective_mfderiv_toCarrier_symm W ∞ x⟩

/-- F1b': the identifications `V ⇄ OnH V` are smooth with injective derivatives. -/
theorem f1b' : F1b' := by
  intro V _ _ _
  rw [onH_chartedSpace_eq V]
  let Φ := ModelChange.halfLine.toCarrier V ∞
  exact ⟨Φ.contMDiff, Φ.symm.contMDiff,
    fun x ↦ ModelChange.halfLine.injective_mfderiv_toCarrier V ∞ x,
    fun x ↦ ModelChange.halfLine.injective_mfderiv_toCarrier_symm V ∞ x⟩

/-- F1e: `d(toOnB) v = (0, v)`, `d(ofOnB) (a, v) = v`, and the same on `OnH`. -/
theorem f1e : F1e := by
  refine ⟨fun W _ _ _ ↦ ?_, fun V _ _ _ ↦ ?_⟩
  · rw [onB_chartedSpace_eq W]
    intro x v
    refine ⟨(ModelChange.halfLine.symm.mfderiv_toCarrier W ∞ x v).trans ?_, fun a ↦
      (ModelChange.halfLine.symm.mfderiv_toCarrier_symm W ∞ x (a, v)).trans rfl⟩
    exact Prod.ext (Subsingleton.elim _ _) rfl
  · rw [onH_chartedSpace_eq V]
    intro y a v
    refine ⟨(ModelChange.halfLine.mfderiv_toCarrier V ∞ y (a, v)).trans rfl,
      (ModelChange.halfLine.mfderiv_toCarrier_symm V ∞ y v).trans ?_⟩
    exact Prod.ext (Subsingleton.elim _ _) rfl

namespace ModelChange

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'} (c : ModelChange I I')
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {m : ℕ}

/-- The differential of `toCarrier` at `x`, as a linear equivalence of tangent spaces. -/
def dCarrier (x : M) : TangentSpace I x ≃ₗ[ℝ] TangentSpace I' (c.equiv M x) :=
  ((c.toCarrier M ∞).mfderivToContinuousLinearEquiv infty_ne_zero x).toLinearEquiv

omit [IsManifold I ∞ M] in
/-- `dCarrier` is the differential of `toCarrier`. -/
theorem dCarrier_apply (x : M) (v : TangentSpace I x) :
    c.dCarrier x v = mfderiv I I' (c.toCarrier M ∞) x v := rfl

/-- An orientation of `M`, pushed to the carrier by the differentials of `toCarrier`; its frames
are the old frames pushed by `tangentMap`. -/
def carrierOrientation (o : TangentOrientation I M m) : TangentOrientation I' (c.Carrier M) m where
  toFun y := Orientation.map (Fin m) (c.dCarrier ((c.equiv M).symm y))
    (o.toFun ((c.equiv M).symm y))
  exists_frame y₀ := by
    obtain ⟨U, hU, v, hv, s, h⟩ := o.exists_frame ((c.equiv M).symm y₀)
    refine ⟨U, hU, fun i ↦ tangentMap I I' (c.toCarrier M ∞) ∘ v i, fun i ↦
      (ContMDiff.continuous_tangentMap (c.toCarrier M ∞).contMDiff
        (by norm_num)).comp_continuousOn (hv i),
      s, fun y hy ↦ ?_⟩
    obtain ⟨x, rfl⟩ := (c.equiv M).surjective y
    obtain ⟨b, hb, hbo⟩ := h x hy
    have key : ∀ (q : TangentBundle I M), q.proj = x → ∀ w : TangentSpace I x, w = q.2 →
        c.dCarrier x w = (tangentMap I I' (c.toCarrier M ∞) q).2 := by
      rintro ⟨p, w'⟩ hp w hw
      obtain rfl : p = x := hp
      obtain rfl : w = w' := hw
      rfl
    refine ⟨b.map (c.dCarrier x), fun i ↦ ⟨(hb i).1, ?_⟩, ?_⟩
    · exact (Basis.map_apply b (c.dCarrier x) i).trans (key (v i x) (hb i).1 (b i) (hb i).2)
    · refine Iff.trans ?_ hbo
      refine (Eq.congr_left (Basis.orientation_map b (c.dCarrier x))).trans ?_
      exact (Orientation.map (Fin m) (c.dCarrier x)).injective.eq_iff

/-- `toCarrier` carries `o` to `carrierOrientation o`. -/
theorem carrierOrientation_spec (o : TangentOrientation I M m) (x : M)
    (b : Basis (Fin m) ℝ (TangentSpace I x))
    (b' : Basis (Fin m) ℝ (TangentSpace I' (c.equiv M x)))
    (hb : ∀ i, b' i = mfderiv I I' (c.toCarrier M ∞) x (b i)) :
    b.orientation = o.toFun x ↔
      b'.orientation = (c.carrierOrientation o).toFun (c.toCarrier M ∞ x) := by
  obtain rfl : b' = b.map (c.dCarrier x) :=
    Basis.eq_of_apply_eq fun i ↦ by rw [hb i, Basis.map_apply, dCarrier_apply]
  rw [Basis.orientation_map]
  exact (Orientation.map (Fin m) (c.dCarrier x)).injective.eq_iff.symm

/-- The orientation transport for any chart structure `inst` on the carrier equal to the carrier's
(the shape of the header's `OnB`, `OnH`), and any `IsManifold` proof for it. -/
theorem exists_orientation_of_eq (inst : ChartedSpace H' (c.Carrier M))
    (hinst : inst = instChartedSpaceCarrier c M) (hM : IsManifold I' ∞ (c.Carrier M))
    (o : TangentOrientation I M m) :
    ∃ o' : TangentOrientation I' (c.Carrier M) m, ∀ x (b : Basis (Fin m) ℝ (TangentSpace I x))
      (b' : Basis (Fin m) ℝ (TangentSpace I' (c.equiv M x))),
      (∀ i, b' i = mfderiv I I' (c.equiv M) x (b i)) →
        (b.orientation = o.toFun x ↔ b'.orientation = o'.toFun (c.equiv M x)) := by
  subst hinst
  exact ⟨c.carrierOrientation o, c.carrierOrientation_spec o⟩

end ModelChange

/-- F1d: orientations transported both ways, carried by `toOnB` and `toOnH`. -/
theorem f1d : F1d := by
  refine ⟨fun W _ _ _ ↦ ?_, fun V _ _ _ ↦ ?_⟩
  · intro hM o
    exact ModelChange.halfLine.symm.exists_orientation_of_eq (M := W) _ (onB_chartedSpace_eq W)
      hM o
  · intro hM o
    exact ModelChange.halfLine.exists_orientation_of_eq (M := V) _ (onH_chartedSpace_eq V) hM o

end FramedOneTransfer
