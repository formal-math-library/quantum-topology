/-
Fibre charts of thickened surfaces and of `I`-bundles.
-/
import Canon.Lemmas.Skein.Fibred.Basic
import Canon.Skein.Algebra
import Canon.Manifold.IBundle
import Canon.Lemmas.Manifold.InteriorChart
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.SurfaceChart

/-!
# Thickened surfaces and `I`-bundles are fibred

The projection of a thickened surface `F × ℝ` to the surface `F`, and the projection of a smooth
`I`-bundle over a surface, look near every interior point like the vertical projection of `ℝ³`
to the plane: they are fibred in the sense of `Skein.Fibred.IsFibred`.

The base chart is a chart of the surface onto the whole plane around an interior point
(`Manifold.exists_openPartialHomeomorph_of_isInteriorPoint`); the fibre coordinate is the height,
for an `I`-bundle the coordinate of the open interval carried to the line.  If the chart of the
three-manifold obtained in this way reverses the orientation, it is composed with the reflection
`(x, y, z) ↦ (-x, y, z)`, and the base chart with the reflection of the plane.

## Main statements

* `Skein.Fibred.isFibreChart_or_isFibreChart_mirror`, `Skein.Fibred.exists_isFibreChart`: the
  assembly, for a map `ψ : ℝ³ → M` with all the properties of a fibre chart except that it may
  reverse the orientation.
* `Skein.Fibred.isFibreChart_fst_or_isFibreChart_mirror`, `Skein.Fibred.isFibred_fst`: the
  thickened surface.
* `Skein.Fibred.isFibred_of_isIBundleWithZeroSection`: `I`-bundles.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.Fibred

/-! ### The assembly -/

/-- The reflection `(x, y) ↦ (-x, y)` of the plane. -/
def planeMirror : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun v := !₂[-v 0, v 1]
  invFun v := !₂[-v 0, v 1]
  left_inv v := by
    ext i
    fin_cases i <;> simp
  right_inv v := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The reflection of the plane is its own inverse. -/
theorem planeMirror_symm_apply (v : EuclideanSpace ℝ (Fin 2)) :
    planeMirror.symm v = !₂[-v 0, v 1] :=
  rfl

section Assembly

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

omit [IsManifold I ∞ M] in
/-- A differentiable map between manifolds of the same finite dimension which has a
differentiable left inverse has bijective differentials. -/
theorem bijective_mfderiv_of_leftInverse {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']
    (hdim : Module.finrank ℝ E' = Module.finrank ℝ E) {f : N → M} {g : M → N} {q : N}
    (hf : MDifferentiableAt I' I f q) (hg : MDifferentiableAt I I' g (f q))
    (hgf : ∀ q, g (f q) = q) : Function.Bijective (mfderiv I' I f q) := by
  have hcomp := mfderiv_comp q hg hf
  have hid : g ∘ f = id := funext hgf
  rw [hid, mfderiv_id] at hcomp
  refine bijective_of_leftInverse_of_finrank_eq (V := E') (V' := E) hdim
    (G := mfderiv I I' g (f q)) fun v => ?_
  exact (DFunLike.congr_fun hcomp v).symm

/-- **Assembly of a fibre chart, up to a reflection.**  Let `e` be a chart of `F` onto the plane
and `ψ : ℝ³ → M` a smooth injective map into the interior of the three-manifold `M`, with
bijective differentials, in which `p` is the vertical projection read in `e`, and whose image
contains the interior points over the domain of `e`.  Then, for any orientation of `M`, the map
`ψ` is a fibre chart over `e`, or `ψ` composed with the reflection `(x, y, z) ↦ (-x, y, z)` is a
fibre chart over `e` followed by the reflection of the plane. -/
theorem isFibreChart_or_isFibreChart_mirror (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (he : e.target = univ)
    (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ)
    (hbij : ∀ q, Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ q))
    (hinj : Function.Injective ψ) (hint : ∀ q, I.IsInteriorPoint (ψ q))
    (hproj : ∀ q, p (ψ q) = e.symm !₂[q 0, q 1])
    (hrange : ∀ x, I.IsInteriorPoint x → p x ∈ e.source → x ∈ range ψ) :
    IsFibreChart o p e ψ ∨
      IsFibreChart o p (e.transHomeomorph planeMirror) (ψ ∘ crossingMirror) := by
  have hfin : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hψ1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I 1 ψ univ :=
    (hψ.of_le (by simp)).contMDiffOn
  rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 3) o (hbij 0)
    with h0 | h0
  · refine Or.inl ⟨he, hψ, fun q => ?_, hinj, hint, hproj, hrange⟩
    exact Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ
      isPreconnected_univ hψ1 (fun q _ => hbij q) (mem_univ 0) h0 (mem_univ q)
  · have hrev : (Manifold.Orientation.euclidean 3).Preserves (-o) ψ := fun q =>
      Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ
        isPreconnected_univ hψ1 (fun q _ => hbij q) (mem_univ 0) h0 (mem_univ q)
    have hb : IsOrientedBall o (ψ ∘ crossingMirror) :=
      IsOrientedBall.comp_crossingMirror ⟨hψ, hrev, hinj.injOn⟩
    refine Or.inr ⟨?_, hb.1, hb.2.1, hinj.comp crossingMirror.injective, fun q => hint _,
      fun q => ?_, fun x hx hpx => ?_⟩
    · change planeMirror.symm ⁻¹' e.target = univ
      rw [he, preimage_univ]
    · change p (ψ (crossingMirror q)) = e.symm (planeMirror.symm !₂[q 0, q 1])
      rw [hproj, crossingMirror_apply, planeMirror_symm_apply]
      simp
    · obtain ⟨q, rfl⟩ := hrange x hx hpx
      exact ⟨crossingMirror q, congrArg ψ (crossingMirror_crossingMirror q)⟩

/-- **Assembly of a fibre chart.**  Let `e` be a chart of `F` onto the plane and `ψ : ℝ³ → M` a
smooth injective map into the interior of the three-manifold `M`, with bijective differentials,
in which `p` is the vertical projection read in `e`, and whose image contains the interior
points over the domain of `e`.  Then `ψ`, or `ψ` composed with the reflection
`(x, y, z) ↦ (-x, y, z)`, is a fibre chart over a chart of `F` with the same domain, for any
orientation of `M`. -/
theorem exists_isFibreChart (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
    {p : M → F} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (he : e.target = univ)
    (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ)
    (hbij : ∀ q, Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ q))
    (hinj : Function.Injective ψ) (hint : ∀ q, I.IsInteriorPoint (ψ q))
    (hproj : ∀ q, p (ψ q) = e.symm !₂[q 0, q 1])
    (hrange : ∀ x, I.IsInteriorPoint x → p x ∈ e.source → x ∈ range ψ) :
    ∃ e' ψ', IsFibreChart o p e' ψ' ∧ e'.source = e.source := by
  rcases isFibreChart_or_isFibreChart_mirror o hE he hψ hbij hinj hint hproj hrange with h | h
  · exact ⟨e, ψ, h, rfl⟩
  · exact ⟨_, _, h, rfl⟩

end Assembly

/-! ### The thickened surface -/

/-- The point of `ℝ³` over a point of the plane at height zero, as a continuous linear map. -/
def planeLift : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[v 0, v 1, 0]
      map_add' := fun v w => by
        ext i
        fin_cases i <;> simp
      map_smul' := fun c v => by
        ext i
        fin_cases i <;> simp }

/-- The point of the vertical axis of `ℝ³` at a given height, as a continuous linear map. -/
def heightLift : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 2 1)

/-- A point of `ℝ³` is the sum of the lift of its shadow and the lift of its height. -/
theorem planeLift_add_heightLift (q : EuclideanSpace ℝ (Fin 3)) :
    planeLift !₂[q 0, q 1] + heightLift (q 2) = q := by
  ext i
  fin_cases i <;> simp [planeLift, heightLift, ContinuousLinearMap.toSpanSingleton_apply]

section Thickened

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]

/-- **Fibre charts of the thickened surface.**  Let `e` be a smooth chart of the surface `F`
onto the plane, with smooth inverse, whose domain consists of interior points.  Then the map
`(x, y, z) ↦ (e⁻¹ (x, y), z)` is a fibre chart of the thickened surface `F × ℝ` over `e`, or its
composition with the reflection `(x, y, z) ↦ (-x, y, z)` is a fibre chart over `e` followed by
the reflection of the plane. -/
theorem isFibreChart_fst_or_isFibreChart_mirror (hE : Module.finrank ℝ E = 2)
    (o : Manifold.Orientation I F) {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    (het : e.target = univ) (hes : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e e.source)
    (hesymm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) I ∞ e.symm)
    (heint : ∀ y ∈ e.source, I.IsInteriorPoint y) :
    IsFibreChart (thickenedOrientation o) (Prod.fst : F × ℝ → F) e
        (fun q => (e.symm !₂[q 0, q 1], q 2)) ∨
      IsFibreChart (thickenedOrientation o) (Prod.fst : F × ℝ → F)
        (e.transHomeomorph planeMirror)
        ((fun q : EuclideanSpace ℝ (Fin 3) => (e.symm !₂[q 0, q 1], q 2)) ∘ crossingMirror) := by
  have hsrc : ∀ v, e.symm v ∈ e.source := fun v => e.map_target (by rw [het]; exact mem_univ v)
  set ψ : EuclideanSpace ℝ (Fin 3) → F × ℝ := fun q => (e.symm !₂[q 0, q 1], q 2) with hψ_def
  have hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (I.prod 𝓘(ℝ, ℝ)) ∞ ψ :=
    (hesymm.comp planeCoordinates.contDiff.contMDiff).prodMk
      (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contMDiff
  -- a smooth left inverse
  set g : F × ℝ → EuclideanSpace ℝ (Fin 3) := fun w => planeLift (e w.1) + heightLift w.2
    with hg_def
  have hgψ : ∀ q, g (ψ q) = q := by
    intro q
    change planeLift (e (e.symm !₂[q 0, q 1])) + heightLift (q 2) = q
    rw [e.right_inv (by rw [het]; exact mem_univ _), planeLift_add_heightLift]
  have hg : ∀ q, MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) g (ψ q) := by
    intro q
    have h1 : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e (ψ q).1 :=
      hes.contMDiffAt (e.open_source.mem_nhds (hsrc _))
    have h2 : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun w : F × ℝ => planeLift (e w.1)) (ψ q) :=
      planeLift.contDiff.contMDiff.contMDiffAt.comp (ψ q) (h1.comp (ψ q) contMDiffAt_fst)
    have h3 : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun w : F × ℝ => heightLift w.2) (ψ q) :=
      heightLift.contDiff.contMDiff.contMDiffAt.comp (ψ q) contMDiffAt_snd
    exact (h2.add h3).mdifferentiableAt (by simp)
  have hbij : ∀ q, Function.Bijective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (I.prod 𝓘(ℝ, ℝ)) ψ q) := fun q =>
    bijective_mfderiv_of_leftInverse (by
      rw [finrank_euclideanSpace_fin, Module.finrank_prod, hE, Module.finrank_self])
      (hψ.mdifferentiableAt (by simp)) (hg q) hgψ
  have hinj : Function.Injective ψ := Function.LeftInverse.injective hgψ
  exact isFibreChart_or_isFibreChart_mirror (thickenedOrientation o)
    (by rw [Module.finrank_prod, hE, Module.finrank_self]) (p := Prod.fst) het hψ hbij hinj
    (fun q => by
      have h : ψ q ∈ (I.interior F) ×ˢ (𝓘(ℝ, ℝ).interior ℝ) :=
        ⟨heint _ (hsrc _), BoundarylessManifold.isInteriorPoint⟩
      rw [← ModelWithCorners.interior_prod] at h
      exact h)
    (fun q => rfl)
    (fun y _ hy => ⟨!₂[e y.1 0, e y.1 1, y.2], by
      change (e.symm !₂[(!₂[e y.1 0, e y.1 1, y.2] : EuclideanSpace ℝ (Fin 3)) 0,
        (!₂[e y.1 0, e y.1 1, y.2] : EuclideanSpace ℝ (Fin 3)) 1],
        (!₂[e y.1 0, e y.1 1, y.2] : EuclideanSpace ℝ (Fin 3)) 2) = y
      have h2 : (!₂[e y.1 0, e y.1 1] : EuclideanSpace ℝ (Fin 2)) = e y.1 := by
        ext i
        fin_cases i <;> simp
      refine Prod.ext ?_ (by simp)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [h2, e.left_inv hy]⟩)

/-- **The thickened surface is fibred.**  The thickened surface `F × ℝ` of an oriented surface
`F` is fibred over `F` by the first projection. -/
theorem isFibred_fst (hE : Module.finrank ℝ E = 2) (o : Manifold.Orientation I F) :
    IsFibred (thickenedOrientation o) (Prod.fst : F × ℝ → F) := by
  intro x hx
  have hx1 : I.IsInteriorPoint x.1 := by
    have h : x ∈ (I.prod 𝓘(ℝ, ℝ)).interior (F × ℝ) := hx
    rw [ModelWithCorners.interior_prod] at h
    exact h.1
  obtain ⟨L⟩ : Nonempty (EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by
      rw [finrank_euclideanSpace_fin, hE])
  obtain ⟨e, hxe, -, -, het, hes, hesymm, heint⟩ :=
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint L hx1 Filter.univ_mem
  rcases isFibreChart_fst_or_isFibreChart_mirror hE o het hes hesymm heint with h | h
  · exact ⟨_, _, h, hxe⟩
  · exact ⟨_, _, h, hxe⟩

end Thickened

/-! ### `I`-bundles -/

/-- The level `(1 + z / √(1 + z²)) / 2` of the unit interval at the height `z`: a smooth
increasing map of the line onto the open unit interval. -/
def heightLevel (z : ℝ) : unitInterval :=
  ⟨(1 + OpenPartialHomeomorph.univUnitBall z) / 2, by
    have h : (OpenPartialHomeomorph.univUnitBall z : ℝ) ∈ Metric.ball (0 : ℝ) 1 :=
      OpenPartialHomeomorph.univUnitBall.map_source (mem_univ z)
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at h
    constructor <;> linarith [h.1, h.2]⟩

/-- The value of the level at the height `z`. -/
theorem coe_heightLevel (z : ℝ) :
    (heightLevel z : ℝ) = (1 + OpenPartialHomeomorph.univUnitBall z) / 2 :=
  rfl

/-- The levels of the heights lie strictly between `0` and `1`. -/
theorem heightLevel_mem_Ioo (z : ℝ) : (heightLevel z : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have h : (OpenPartialHomeomorph.univUnitBall z : ℝ) ∈ Metric.ball (0 : ℝ) 1 :=
    OpenPartialHomeomorph.univUnitBall.map_source (mem_univ z)
  rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt] at h
  rw [coe_heightLevel]
  constructor <;> linarith [h.1, h.2]

/-- The height of a level of the unit interval: the inverse of `Skein.Fibred.heightLevel` on the
open interval. -/
def levelHeight (t : unitInterval) : ℝ :=
  OpenPartialHomeomorph.univUnitBall.symm (2 * (t : ℝ) - 1)

/-- The height of the level of a height is that height. -/
theorem levelHeight_heightLevel (z : ℝ) : levelHeight (heightLevel z) = z := by
  unfold levelHeight
  rw [coe_heightLevel, mul_div_cancel₀ _ (two_ne_zero' ℝ), add_sub_cancel_left]
  exact OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ z)

/-- The level of the height of a level strictly between `0` and `1` is that level. -/
theorem heightLevel_levelHeight {t : unitInterval} (ht : (t : ℝ) ∈ Ioo (0 : ℝ) 1) :
    heightLevel (levelHeight t) = t := by
  have hmem : 2 * (t : ℝ) - 1 ∈ (OpenPartialHomeomorph.univUnitBall (E := ℝ)).target := by
    rw [OpenPartialHomeomorph.univUnitBall_target, mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  refine Subtype.ext ?_
  rw [coe_heightLevel]
  unfold levelHeight
  rw [OpenPartialHomeomorph.univUnitBall.right_inv hmem]
  ring

/-- The levels depend smoothly on the height. -/
theorem contMDiff_heightLevel : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 1) ∞ heightLevel := by
  have h1 : ContDiff ℝ ∞ fun z : ℝ => (1 + (OpenPartialHomeomorph.univUnitBall z : ℝ)) / 2 :=
    (contDiff_const.add OpenPartialHomeomorph.contDiff_univUnitBall).div_const 2
  rw [contMDiff_iff_comp_subtypeVal_Icc]
  exact ⟨h1.continuous.subtype_mk _, h1.contMDiff⟩

/-- The height depends smoothly on the level, at the levels of the heights. -/
theorem contMDiffAt_levelHeight (z : ℝ) :
    ContMDiffAt (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ levelHeight (heightLevel z) := by
  have hmem : 2 * (heightLevel z : ℝ) - 1 ∈ Metric.ball (0 : ℝ) 1 := by
    have h := heightLevel_mem_Ioo z
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [h.1, h.2]
  have h1 : ContDiffAt ℝ ∞ (OpenPartialHomeomorph.univUnitBall.symm : ℝ → ℝ)
      (2 * (heightLevel z : ℝ) - 1) :=
    OpenPartialHomeomorph.contDiffOn_univUnitBall_symm.contDiffAt
      (Metric.isOpen_ball.mem_nhds hmem)
  have h2 : ContDiffAt ℝ ∞ (fun s : ℝ => 2 * s - 1) (heightLevel z : ℝ) :=
    ((contDiff_const.mul contDiff_id).sub contDiff_const).contDiffAt
  have h3 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun s : ℝ => (OpenPartialHomeomorph.univUnitBall.symm (2 * s - 1) : ℝ))
      (heightLevel z : ℝ) :=
    (h1.comp (heightLevel z : ℝ) h2).contMDiffAt
  exact h3.comp (heightLevel z) contMDiff_subtypeVal_Icc.contMDiffAt

/-- The interior points of the unit interval are the levels strictly between `0` and `1`. -/
theorem isInteriorPoint_unitInterval_iff {t : unitInterval} :
    (𝓡∂ 1).IsInteriorPoint t ↔ (t : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨fun h => ?_, fun h => Icc_isInteriorPoint_interior h⟩
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint] at h
  have hb : t ∉ (𝓡∂ 1).boundary unitInterval := h
  rw [boundary_Icc] at hb
  rcases Set.eq_endpoints_or_mem_Ioo_of_mem_Icc t.2 with h0 | h1 | h2
  · exact absurd (Or.inl (Subtype.ext h0)) hb
  · exact absurd (Or.inr (Subtype.ext h1)) hb
  · exact h2

section IBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [ChartedSpace H' F] [IsManifold J ∞ F] {p : M → F}

omit [IsManifold I ∞ M] [IsManifold J ∞ F] in
/-- In a smooth local trivialisation of a bundle of intervals, the interior points of the total
space are the points over interior points of the base at a level strictly between `0` and
`1`. -/
theorem isInteriorPoint_iff_of_trivialization {T : Bundle.Trivialization unitInterval p}
    (hT : ContMDiffOn I (J.prod (𝓡∂ 1)) ∞ T T.source)
    (hTs : ContMDiffOn (J.prod (𝓡∂ 1)) I ∞ T.toOpenPartialHomeomorph.symm T.target) {x : M}
    (hx : x ∈ T.source) :
    I.IsInteriorPoint x ↔ J.IsInteriorPoint (p x) ∧ ((T x).2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  have hloc : IsLocalDiffeomorphAt I (J.prod (𝓡∂ 1)) ∞ T x :=
    ⟨{ toPartialEquiv := T.toPartialEquiv
       open_source := T.open_source
       open_target := T.open_target
       contMDiffOn_toFun := hT
       contMDiffOn_invFun := hTs }, hx, fun _ _ => rfl⟩
  rw [hloc.isInteriorPoint_iff (by simp)]
  have h : (J.prod (𝓡∂ 1)).IsInteriorPoint (T x) ↔
      T x ∈ (J.interior F) ×ˢ ((𝓡∂ 1).interior unitInterval) := by
    rw [← ModelWithCorners.interior_prod]
    rfl
  rw [h, mem_prod, T.coe_fst hx]
  exact and_congr Iff.rfl isInteriorPoint_unitInterval_iff

/-- **`I`-bundles are fibred.**  An oriented three-manifold which is a smooth `I`-bundle over a
surface is fibred over the surface by the bundle projection. -/
theorem isFibred_of_isIBundleWithZeroSection (hE : Module.finrank ℝ E = 3)
    (hE' : Module.finrank ℝ E' = 2) {s : F → M}
    (hps : Manifold.IsIBundleWithZeroSection I J p s) (o : Manifold.Orientation I M) :
    IsFibred o p := by
  intro x₀ hx₀
  have hfinE : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have hfinE' : FiniteDimensional ℝ E' := Module.finite_of_finrank_pos (by omega)
  obtain ⟨T, hbT, hT, hTs, -⟩ := hps (p x₀)
  have hx₀s : x₀ ∈ T.source := T.mem_source.2 hbT
  have hb : J.IsInteriorPoint (p x₀) :=
    ((isInteriorPoint_iff_of_trivialization hT hTs hx₀s).1 hx₀).1
  obtain ⟨L⟩ : Nonempty (EuclideanSpace ℝ (Fin 2) ≃L[ℝ] E') :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by
      rw [finrank_euclideanSpace_fin, hE'])
  obtain ⟨e, hbe, -, heU, het, hes, hesymm, heint⟩ :=
    Manifold.exists_openPartialHomeomorph_of_isInteriorPoint L hb
      (T.open_baseSet.mem_nhds hbT)
  have hsrc : ∀ v, e.symm v ∈ e.source := fun v => e.map_target (by rw [het]; exact mem_univ v)
  -- the chart: the base chart and the height, through the trivialisation
  set w : EuclideanSpace ℝ (Fin 3) → F × unitInterval := fun q =>
    (e.symm !₂[q 0, q 1], heightLevel (q 2)) with hw_def
  have hw : ∀ q, w q ∈ T.target := fun q => T.mem_target.2 (heU (hsrc _))
  set ψ : EuclideanSpace ℝ (Fin 3) → M := fun q => T.toOpenPartialHomeomorph.symm (w q)
    with hψ_def
  have hwsm : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (J.prod (𝓡∂ 1)) ∞ w :=
    (hesymm.comp planeCoordinates.contDiff.contMDiff).prodMk
      (contMDiff_heightLevel.comp
        (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contMDiff)
  have hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ := hTs.comp_contMDiff hwsm hw
  have hψs : ∀ q, ψ q ∈ T.source := fun q => T.toOpenPartialHomeomorph.map_target (hw q)
  have hTψ : ∀ q, T (ψ q) = w q := fun q => T.apply_symm_apply (hw q)
  -- a smooth left inverse
  set g : M → EuclideanSpace ℝ (Fin 3) := fun x =>
    planeLift (e (T x).1) + heightLift (levelHeight (T x).2) with hg_def
  have hgψ : ∀ q, g (ψ q) = q := by
    intro q
    change planeLift (e (T (ψ q)).1) + heightLift (levelHeight (T (ψ q)).2) = q
    rw [hTψ q]
    change planeLift (e (e.symm !₂[q 0, q 1])) + heightLift (levelHeight (heightLevel (q 2))) = q
    rw [e.right_inv (by rw [het]; exact mem_univ _), levelHeight_heightLevel,
      planeLift_add_heightLift]
  have hg : ∀ q, MDifferentiableAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) g (ψ q) := by
    intro q
    have hTat : ContMDiffAt I (J.prod (𝓡∂ 1)) ∞ T (ψ q) :=
      hT.contMDiffAt (T.open_source.mem_nhds (hψs q))
    have h1 : ContMDiffAt I J ∞ (fun x => (T x).1) (ψ q) := contMDiffAt_fst.comp (ψ q) hTat
    have h1' : ContMDiffAt I (𝓡∂ 1) ∞ (fun x => (T x).2) (ψ q) :=
      contMDiffAt_snd.comp (ψ q) hTat
    have h2 : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ e (T (ψ q)).1 := by
      rw [hTψ q]
      exact hes.contMDiffAt (e.open_source.mem_nhds (hsrc _))
    have h3 : ContMDiffAt (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ levelHeight (T (ψ q)).2 := by
      rw [hTψ q]
      exact contMDiffAt_levelHeight (q 2)
    have h4 : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun x => planeLift (e (T x).1)) (ψ q) :=
      planeLift.contDiff.contMDiff.contMDiffAt.comp (ψ q) (h2.comp (ψ q) h1)
    have h3' : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x => levelHeight (T x).2) (ψ q) :=
      ContMDiffAt.comp (g := levelHeight) (f := fun x => (T x).2) (ψ q) h3 h1'
    have h5 : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
        (fun x => heightLift (levelHeight (T x).2)) (ψ q) :=
      heightLift.contDiff.contMDiff.contMDiffAt.comp (ψ q) h3'
    exact (h4.add h5).mdifferentiableAt (by simp)
  have hbij : ∀ q, Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ψ q) :=
    fun q => bijective_mfderiv_of_leftInverse (by rw [finrank_euclideanSpace_fin, hE])
      (hψ.mdifferentiableAt (by simp)) (hg q) hgψ
  have hinj : Function.Injective ψ := Function.LeftInverse.injective hgψ
  have hproj : ∀ q, p (ψ q) = e.symm !₂[q 0, q 1] := fun q => T.proj_symm_apply (hw q)
  obtain ⟨e', ψ', h', hs'⟩ := exists_isFibreChart o hE het hψ hbij hinj
    (fun q => (isInteriorPoint_iff_of_trivialization hT hTs (hψs q)).2 ⟨by
      rw [hproj q]
      exact heint _ (hsrc _), by
      rw [hTψ q]
      exact heightLevel_mem_Ioo (q 2)⟩)
    hproj
    (fun x hx hpx => by
      have hxs : x ∈ T.source := T.mem_source.2 (heU hpx)
      have hlev := ((isInteriorPoint_iff_of_trivialization hT hTs hxs).1 hx).2
      refine ⟨!₂[e (p x) 0, e (p x) 1, levelHeight (T x).2], ?_⟩
      have h2 : (!₂[e (p x) 0, e (p x) 1] : EuclideanSpace ℝ (Fin 2)) = e (p x) := by
        ext i
        fin_cases i <;> simp
      have h3 : w !₂[e (p x) 0, e (p x) 1, levelHeight (T x).2] = T x := by
        rw [← T.mk_proj_snd hxs, hw_def]
        refine Prod.ext ?_ ?_
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          rw [h2, e.left_inv hpx]
        · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
          exact heightLevel_levelHeight hlev
      change T.toOpenPartialHomeomorph.symm (w !₂[e (p x) 0, e (p x) 1, levelHeight (T x).2]) = x
      rw [h3]
      exact T.toOpenPartialHomeomorph.left_inv hxs)
  exact ⟨e', ψ', h', by rw [hs']; exact hbe⟩

end IBundle

end Skein.Fibred
