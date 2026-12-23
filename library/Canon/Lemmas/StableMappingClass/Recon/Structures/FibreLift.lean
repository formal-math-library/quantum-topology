/-
Maps to the fibres of a ball family lifted to the curves.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Family.FibreSlice
import Canon.Lemmas.StableMappingClass.Recon.Framed.MetricCurves
import Canon.Lemmas.StableMappingClass.Recon.Structures.SlicePositive

/-!
# Maps into fibres and maps to curves

A map of a surface into a fibre of a ball family is a map to the curve of that fibre followed by
the inclusion.  It is positive exactly when the map to the curve is positive in the charts of the
curve.  A trivialisation of the family carries a positive diffeomorphism onto the central curve to
positive maps onto all fibres over its base.

## Main results

* `StableMappingClass.Recon.mfderiv_comp_eq_curveDeriv_comp`: functions holomorphic on a curve.
* `StableMappingClass.Recon.isPositiveSlice_incl_comp_iff`: positivity in the charts of the curve.
* `StableMappingClass.Recon.FibreTrivialisation.isPositiveSlice`: along a trivialisation.
-/

open Set Metric Filter Topology Function Complex StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

/-- A complex linear map of `ℂ` as a real one has the square norm of its factor as
determinant. -/
theorem det_restrictScalars_line (a : ℂ →L[ℂ] ℂ) :
    (a.restrictScalars ℝ).det = normSq (a 1) := by
  have h : a.restrictScalars ℝ = ContinuousLinearMap.mul ℝ ℂ (a 1) := by
    ext1 z
    change a z = a 1 * z
    conv_lhs => rw [← mul_one z, ← smul_eq_mul, map_smul, smul_eq_mul, mul_comm]
  rw [h, det_mulCLM]

variable {X : Type} [TopologicalSpace X] [ChartedSpace Plane X] [IsManifold (𝓡 2) ∞ X]
  {R : Type*} [TopologicalSpace R] [ChartedSpace ℂ R] {f : X → R} {x : X}

omit [IsManifold (𝓡 2) ∞ X] in
/-- A function holomorphic on a curve, composed with a map to it, differentiates by its complex
differential after the map read in the preferred chart. -/
theorem mfderiv_comp_eq_curveDeriv_comp (hfc : ContinuousAt f x)
    (hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (chartAt ℂ (f x) ∘ f) x) {F : R → ℂ}
    (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F (f x)) :
    (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (F ∘ f) x : Plane →L[ℝ] ℂ) =
      ((curveDeriv F (f x)).restrictScalars ℝ).comp
      (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (chartAt ℂ (f x) ∘ f) x) := by
  set ψ := chartAt ℂ (f x) with hψ
  have hx : f x ∈ ψ.source := mem_chart_source ℂ (f x)
  have hd : DifferentiableAt ℂ (F ∘ ψ.symm) (ψ (f x)) := by
    simpa [mdifferentiableAt_iff, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
      differentiableWithinAt_univ, hψ] using ((mdifferentiableAt_iff F (f x)).1 hF).2
  have hL : curveDeriv F (f x) = fderiv ℂ (F ∘ ψ.symm) (ψ (f x)) := by
    rw [curveDeriv, hF.mfderiv]
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
      modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    rfl
  have hev : F ∘ f =ᶠ[𝓝 x] (F ∘ ψ.symm) ∘ (ψ ∘ f) := by
    filter_upwards [hfc.preimage_mem_nhds (ψ.open_source.mem_nhds hx)] with y hy
    simp [ψ.left_inv hy]
  rw [hev.mfderiv_eq, mfderiv_comp x (hd.restrictScalars ℝ).mdifferentiableAt hf, mfderiv_eq_fderiv]
  refine congrArg (fun L : ℂ →L[ℝ] ℂ => L.comp (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (ψ ∘ f) x)) ?_
  rw [hL]
  exact hd.fderiv_restrictScalars ℝ

variable (o : Manifold.Orientation (𝓡 2) X)

/-- The determinant of such a composite. -/
theorem det_coordDeriv_comp (hfc : ContinuousAt f x)
    (hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (chartAt ℂ (f x) ∘ f) x) {F : R → ℂ}
    (hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F (f x)) :
    (coordDeriv o (F ∘ f) x).det =
      normSq (curveDeriv F (f x) 1) * (coordDeriv o (chartAt ℂ (f x) ∘ f) x).det := by
  rw [coordDeriv, mfderiv_comp_eq_curveDeriv_comp hfc hf hF, ← det_restrictScalars_line]
  exact LinearMap.det_comp ((curveDeriv F (f x)).restrictScalars ℝ : ℂ →ₗ[ℝ] ℂ)
    (coordDeriv o (chartAt ℂ (f x) ∘ f) x : ℂ →ₗ[ℝ] ℂ)

variable {g n d : ℕ} {B : BallFamilyData g n d} {b : BallBase d}

omit [IsManifold (𝓡 2) ∞ X] in
/-- The lift to the curve of a differentiable map into its fibre is differentiable. -/
theorem mdifferentiableAt_fibreLift {E : X → (B.curve b).carrier}
    (hη : MDifferentiableAt (𝓡 2) 𝓘(ℝ, Fin (d + 1) → ℂ) (B.incl b ∘ E) x) :
    ContinuousAt E x ∧
      MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (chartAt ℂ (E x) ∘ E) x := by
  obtain ⟨hincl, hinj, himm, hrange, -⟩ := B.isFibre_incl b
  have : CompactSpace (B.curve b).carrier := (B.curve b).compactSpace
  have : Nonempty (B.curve b).carrier := ⟨E x⟩
  have hc : ContinuousAt E x :=
    (hincl.continuous.isClosedEmbedding hinj).isInducing.continuousAt_iff.2 hη.continuousAt
  obtain ⟨Φ, hΦ, hxΦ⟩ := exists_isFibredChartAt B (B.incl b (E x))
  obtain ⟨ψ, hψ, hψs, hψv, -, -⟩ := exists_sliceChart (b₀ := (0 : Fin d → ℂ))
    hΦ.mdifferentiableOn hΦ.mdifferentiableOn_symm (fun y hy => by simp [hΦ.snd_eq y hy])
    hincl hinj himm hrange
  have hxψ : E x ∈ ψ.source := by rwa [hψs, mem_preimage]
  have hE : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) (fun y => (Φ (B.incl b (E y))).1) x :=
    (contDiff_fst.contMDiff (n := 1)).mdifferentiableAt one_ne_zero |>.comp x
      (((hΦ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hxΦ)).mdifferentiableAt
        (by simp)).comp x hη)
  have hG : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ (E x) ∘ ψ.symm) (ψ (E x)) := by
    have h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ (E x) ∘ ψ.symm) (ψ (E x)) :=
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ (E x))
        ((ψ.left_inv hxψ).symm ▸ mem_chart_source ℂ (E x))).comp _
        (((contMDiffOn_symm_of_mem_maximalAtlas hψ).mdifferentiableOn (by simp)).mdifferentiableAt
          (ψ.open_target.mem_nhds (ψ.map_source hxψ)))
    exact (h.differentiableAt.restrictScalars ℝ).mdifferentiableAt
  refine ⟨hc, ?_⟩
  refine (hG.comp_of_eq x hE (hψv _).symm).congr_of_eventuallyEq ?_
  filter_upwards [hc.preimage_mem_nhds (ψ.open_source.mem_nhds hxψ)] with y hy
  change chartAt ℂ (E x) (E y) = chartAt ℂ (E x) (ψ.symm (Φ (B.incl b (E y))).1)
  rw [← hψv, ψ.left_inv hy]

omit [IsManifold (𝓡 2) ∞ X] in
/-- The lift to the curve of a smooth map into its fibre is smooth. -/
theorem contMDiff_fibreLift {E : X → (B.curve b).carrier}
    (hη : ContMDiff (𝓡 2) 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ (B.incl b ∘ E)) :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ E := fun x => by
  obtain ⟨hincl, hinj, himm, hrange, -⟩ := B.isFibre_incl b
  have : CompactSpace (B.curve b).carrier := (B.curve b).compactSpace
  have : Nonempty (B.curve b).carrier := ⟨E x⟩
  have hc : ContinuousAt E x :=
    (hincl.continuous.isClosedEmbedding hinj).isInducing.continuousAt_iff.2 (hη x).continuousAt
  obtain ⟨Φ, hΦ, hxΦ⟩ := exists_isFibredChartAt B (B.incl b (E x))
  obtain ⟨ψ, hψ, hψs, hψv, -, -⟩ := exists_sliceChart (b₀ := (0 : Fin d → ℂ))
    hΦ.mdifferentiableOn hΦ.mdifferentiableOn_symm (fun y hy => by simp [hΦ.snd_eq y hy])
    hincl hinj himm hrange
  have hxψ : E x ∈ ψ.source := by rwa [hψs, mem_preimage]
  have hsymm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ.symm (Φ (B.incl b (E x))).1 := by
    rw [← hψv]
    exact (contMDiffOn_real_of_mdifferentiableOn ψ.open_target
      ((contMDiffOn_symm_of_mem_maximalAtlas hψ).mdifferentiableOn (by simp))).contMDiffAt
        (ψ.open_target.mem_nhds (ψ.map_source hxψ))
  refine (hsymm.comp x (contDiff_fst.contMDiff.contMDiffAt.comp x
    ((hΦ.contMDiffOn.contMDiffAt (Φ.open_source.mem_nhds hxΦ)).comp x (hη x))))
      |>.congr_of_eventuallyEq ?_
  filter_upwards [hc.preimage_mem_nhds (ψ.open_source.mem_nhds hxψ)] with y hy
  change E y = ψ.symm (Φ (B.incl b (E y))).1
  rw [← hψv, ψ.left_inv hy]

/-- **An immersion into a fibre is positive exactly when its lift is.** -/
theorem isPositiveSlice_incl_comp_iff {E : X → (B.curve b).carrier}
    (hη : ∀ x, MDifferentiableAt (𝓡 2) 𝓘(ℝ, Fin (d + 1) → ℂ) (B.incl b ∘ E) x)
    (himm : ∀ x, Injective (mfderiv (𝓡 2) 𝓘(ℝ, Fin (d + 1) → ℂ) (B.incl b ∘ E) x)) :
    IsPositiveSlice o (B.incl b ∘ E) ↔
      ∀ x, 0 < (coordDeriv o (chartAt ℂ (E x) ∘ E) x).det := by
  refine forall_congr' fun x => ?_
  obtain ⟨hΦ, hxΦ⟩ := fibredChartAt_spec (B := B) (B.incl b (E x))
  obtain ⟨hc, hd⟩ := mdifferentiableAt_fibreLift (hη x)
  have hF : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ)
      (fun y => (fibredChartAt B (B.incl b (E x)) (B.incl b y)).1) (E x) :=
    (differentiable_fst.differentiableAt.mdifferentiableAt).comp (E x)
      ((hΦ.mdifferentiableOn.mdifferentiableAt
        ((fibredChartAt B (B.incl b (E x))).open_source.mem_nhds hxΦ)).comp (E x)
        ((B.isFibre_incl b).1 (E x)))
  have hdet := det_coordDeriv_comp o hc hd hF
  have hb : ∀ x', B.proj ((B.incl b ∘ E) x') = b := fun x' =>
    (B.isFibre_incl b).2.2.2.1.subset (mem_range_self (E x'))
  have hbij := (sliceDeriv_spec hΦ hb (hη x) (himm x) hxΦ).1
  have hne : (coordDeriv o (fun x' =>
      (fibredChartAt B (B.incl b (E x)) (B.incl b (E x'))).1) x).det ≠ 0 :=
    (LinearEquiv.ofBijective
      (coordDeriv o (fun x' =>
        (fibredChartAt B (B.incl b (E x)) (B.incl b (E x'))).1) x).toLinearMap
      (hbij.comp (orientedModel o x).symm.bijective)).isUnit_det'.ne_zero
  change 0 < (coordDeriv o (fun x' =>
      (fibredChartAt B (B.incl b (E x)) (B.incl b (E x'))).1) x).det ↔ _
  refine (iff_of_eq (congrArg (fun t => (0 : ℝ) < t) hdet)).trans (mul_pos_iff_of_pos_left ?_)
  exact (normSq_nonneg _).lt_of_ne fun h => hne (hdet.trans (by rw [← h, zero_mul]))

namespace FibreTrivialisation

variable {b₀ : BallBase d} (T : FibreTrivialisation B b₀)
  {f : X → (B.curve b₀).carrier} {f' : (B.curve b₀).carrier → X}
  (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f) (hf' : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ f')
  (hleft : ∀ x, f' (f x) = x)

include hf hf' hleft in
omit [IsManifold (𝓡 2) ∞ X] in
/-- A trivialisation followed after a diffeomorphism onto the central curve is an immersion. -/
theorem injective_mfderiv_comp {b' : Fin d → ℂ} (hb' : b' ∈ T.base) (x : X) :
    Injective (mfderiv (𝓡 2) 𝓘(ℝ, Fin (d + 1) → ℂ) (fun x => T.map (f x, b')) x) := by
  have h1 : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) f x := hf.mdifferentiable (by simp) x
  have h2 : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) f' (f x) := hf'.mdifferentiable (by simp) _
  have hc := mfderiv_comp x h2 h1
  rw [show f' ∘ f = id from funext hleft, mfderiv_id] at hc
  have hfi : Injective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) f x) := fun u v h =>
    (DFunLike.congr_fun hc u).trans ((congrArg _ h).trans (DFunLike.congr_fun hc v).symm)
  rw [show (fun x => T.map (f x, b')) = (fun y => T.map (y, b')) ∘ f from rfl,
    mfderiv_comp x ((T.contMDiff_slice hb' _).mdifferentiableAt (by simp)) h1]
  exact (T.injective_mfderiv hb' (f x)).comp hfi

include hf hf' hleft in
/-- **A trivialisation carries a positive diffeomorphism onto the central curve to positive maps
onto every fibre over its base.** -/
theorem isPositiveSlice (hdet : ∀ x, 0 < (coordDeriv o (chartAt ℂ (f x) ∘ f) x).det)
    {b' : Fin d → ℂ} (hb' : b' ∈ T.base) : IsPositiveSlice o fun x => T.map (f x, b') := by
  refine isPositiveSlice_of_isPreconnected (H := fun q : (Fin d → ℂ) × X => T.map (f q.2, q.1))
    (c := id) T.isOpen_base T.isPreconnected_base
    (T.contMDiffOn_map.comp ((hf.comp contMDiff_snd).prodMk contMDiff_fst).contMDiffOn
      fun q hq => ⟨trivial, hq.1⟩)
    (fun p hp x => T.proj_map (f x) p hp)
    (fun p hp x => T.injective_mfderiv_comp hf hf' hleft hp x) T.mem_base ?_ hb'
  have h : (fun x => T.map (f x, (b₀ : Fin d → ℂ))) = B.incl b₀ ∘ f :=
    funext fun x => T.map_centre (f x)
  change IsPositiveSlice o fun x => T.map (f x, (b₀ : Fin d → ℂ))
  rw [h]
  refine (isPositiveSlice_incl_comp_iff o (fun x => ?_) fun x => ?_).2 hdet
  · exact h ▸ (((T.contMDiff_slice T.mem_base).comp hf).mdifferentiable (by simp) x)
  · exact h ▸ T.injective_mfderiv_comp hf hf' hleft T.mem_base x

end FibreTrivialisation

end StableMappingClass.Recon
