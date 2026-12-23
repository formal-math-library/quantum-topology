/-
The framing of the result of a surgery along parallels, extended over the new solid tori.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold3.KKT.Universality.Framing.Regluing
import Canon.Lemmas.Manifold3.KKT.Universality.Framing.Turn
import Canon.Manifold.Propagator

/-!
# The framing of a surgered manifold

Fields of positive endomorphisms on the new solid tori which agree with a carried framing outside
a tube of radius `ρ < 1` extend that framing over the result of the surgery.  If the framing of
the old manifold is standard at a point away from the solid tori, so is the extended one.

## Main definitions and results

* `Manifold3.KKT.IsTubeExtension`: such fields.
* `Manifold3.ParallelGluing.extendFraming`: the framing.
* `Manifold3.ParallelGluing.isStandardAtInfinity_extendFraming`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Module Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold3

open Manifold

private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

private abbrev V₃ : Type := ℝ × ℂ


namespace KKT

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The field `F` on the open unit new solid torus is smooth, periodic along the core, of positive
determinant and agrees with the carried framing at radius at least `ρ`. -/
structure IsTubeExtension (κ : V₃ → M) (σ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (ρ : ℝ)
    (F : V₃ → V₃ →L[ℝ] V₃) : Prop where
  /-- The field is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ F {x | ‖x.2‖ < 1}
  /-- The field is periodic. -/
  periodic : ∀ (t : ℝ) (w : ℂ), F (t + 2 * Real.pi, w) = F (t, w)
  /-- The field is positive. -/
  det_pos : ∀ x : V₃, ‖x.2‖ < 1 → 0 < (F x).det
  /-- The field agrees outside the tube. -/
  eq_glued : ∀ x : V₃, ρ ≤ ‖x.2‖ → ‖x.2‖ < 1 → F x = gluedCoefficient κ σ x

end KKT

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {ι : Type*} {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oM : Manifold.Orientation (𝓡 3) M} {κ : ι → ℝ × ℂ → M} {I : Set ι}
  {oN : Manifold.Orientation (𝓡 3) N}

namespace ParallelGluing

open KKT

variable (G : ParallelGluing oM κ I oN)

open Classical in
/-- The framing carried to the result of the surgery, with the fields `F c` on the open unit new
solid tori. -/
def extendFraming (σ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (F : ι → V₃ → V₃ →L[ℝ] V₃)
    (y : N) : E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) y :=
  if h : ∃ q : ι × V₃, q.1 ∈ I ∧ ‖q.2.2‖ < 1 ∧ G.tube q.1 q.2 = y then
    frameOfLinear ((show V₃ →L[ℝ] E₃ from
      mfderiv 𝓘(ℝ, V₃) (𝓡 3) (G.tube h.choose.1) h.choose.2).toLinearMap ∘ₗ
        (F h.choose.1 h.choose.2).toLinearMap ∘ₗ
        (Gauge.tubeCoord : E₃ →L[ℝ] V₃).toLinearMap)
  else G.pushFraming σ y

/-- The new solid tori have the same differential at congruent points. -/
theorem mfderiv_tube_add {c : ι} (hc : c ∈ I) (k : ℤ) (x : V₃) (v : V₃) :
    (mfderiv 𝓘(ℝ, V₃) (𝓡 3) (G.tube c) (x.1 + k * (2 * Real.pi), x.2) v : E₃) =
      mfderiv 𝓘(ℝ, V₃) (𝓡 3) (G.tube c) x v := by
  let s : V₃ → V₃ := fun z => (z.1 + k * (2 * Real.pi), z.2)
  have hs : HasFDerivAt s (ContinuousLinearMap.id ℝ V₃) x :=
    (hasFDerivAt_id x).add_const ((k * (2 * Real.pi) : ℝ), (0 : ℂ)) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun z => by simp [s, Prod.ext_iff])
  have h : G.tube c ∘ s = G.tube c := funext fun z => G.tube_add_int_mul hc z.1 z.2 k
  conv_rhs => rw [← h, mfderiv_comp x ((G.contMDiff_tube c hc).mdifferentiableAt (by simp))
    hs.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hs.fderiv]
  rfl

variable {σ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {F : ι → V₃ → V₃ →L[ℝ] V₃} {ρ : ℝ}

/-- The extended framing in a new solid torus. -/
theorem extendFraming_tube (hF : ∀ c ∈ I, IsTubeExtension (κ c) σ ρ (F c)) {c : ι} (hc : c ∈ I)
    {x : V₃} (hx : ‖x.2‖ < 1) (v : E₃) :
    (G.extendFraming σ F (G.tube c x) v : E₃) =
      mfderiv 𝓘(ℝ, V₃) (𝓡 3) (G.tube c) x (F c x (Gauge.tubeCoord v)) := by
  have h : ∃ q : ι × V₃, q.1 ∈ I ∧ ‖q.2.2‖ < 1 ∧ G.tube q.1 q.2 = G.tube c x :=
    ⟨(c, x), hc, hx, rfl⟩
  have e : G.extendFraming σ F (G.tube c x) = frameOfLinear ((show V₃ →L[ℝ] E₃ from
      mfderiv 𝓘(ℝ, V₃) (𝓡 3) (G.tube h.choose.1) h.choose.2).toLinearMap ∘ₗ
        (F h.choose.1 h.choose.2).toLinearMap ∘ₗ
        (Gauge.tubeCoord : E₃ →L[ℝ] V₃).toLinearMap) := dif_pos h
  obtain ⟨hcI, -, heq⟩ := h.choose_spec
  generalize h.choose = q at hcI heq e
  obtain ⟨c₀, t₀, w₀⟩ := q
  obtain ⟨rfl, rfl, k, hk⟩ := G.tube_injective _ hcI c hc t₀ x.1 w₀ x.2 heq
  refine (congrArg (fun L : E₃ ≃ₗ[ℝ] E₃ => (L v : E₃)) e).trans ?_
  refine (frameOfLinear_apply ?_ v).trans ?_
  · have hb : Bijective (F c₀ (t₀, x.2)) :=
      (LinearMap.equivOfDetNeZero (F c₀ (t₀, x.2)).toLinearMap
        ((hF _ hcI).det_pos (t₀, x.2) hx).ne').bijective
    exact (G.bijective_mfderiv_tube hcI _).comp (hb.comp Gauge.tubeCoord.bijective)
  have hF' : F c₀ (t₀, x.2) = F c₀ x := by
    have hp := (show Function.Periodic (fun t => F c₀ (t, x.2)) (2 * Real.pi) from
      fun t => (hF _ hcI).periodic t x.2).int_mul k x.1
    rw [show t₀ = x.1 + k * (2 * Real.pi) by linarith]
    exact hp
  show mfderiv 𝓘(ℝ, V₃) (𝓡 3) (G.tube c₀) (t₀, x.2) (F c₀ (t₀, x.2) (Gauge.tubeCoord v)) = _
  rw [hF', show t₀ = x.1 + k * (2 * Real.pi) by linarith]
  exact G.mfderiv_tube_add hc k x _

/-- Outside the small old solid tori the extended framing is the carried one. -/
theorem extendFraming_map (hF : ∀ c ∈ I, IsTubeExtension (κ c) σ ρ (F c)) {x : M}
    (hx : x ∉ coresOn κ I) (hfar : ∀ c ∈ I, ∀ θ : ℝ, ∀ z : ℂ, ‖z‖ < ρ → κ c (θ, z) ≠ x) :
    G.extendFraming σ F (G.map x) = G.pushFraming σ (G.map x) := by
  by_cases h : ∃ q : ι × V₃, q.1 ∈ I ∧ ‖q.2.2‖ < 1 ∧ G.tube q.1 q.2 = G.map x
  · obtain ⟨⟨c, t, w⟩, hc, hw1, hq⟩ := h
    have hw : w ≠ 0 := fun e => G.tube_notMem c hc t (by
      rw [← e]; exact ⟨x, hx, hq.symm⟩)
    obtain ⟨u, θ, hwe, -, hu, hnm, he⟩ := G.exists_old_eq hc t hw
    have hxe := G.injOn_map hx hnm (hq.symm.trans he)
    have hρ : ρ ≤ ‖w‖ := by
      by_contra hlt
      refine hfar c hc θ _ ?_ hxe.symm
      rw [Complex.norm_exp]
      simpa [hu, Real.exp_log (norm_pos_iff.2 hw)] using not_le.1 hlt
    refine LinearEquiv.ext fun v => ?_
    rw [← hq]
    refine (G.extendFraming_tube hF hc hw1 v).trans ?_
    rw [(hF c hc).eq_glued (t, w) hρ hw1, ← G.frameCoefficient_tube_eq σ hc t hw,
      mfderiv_frameCoefficient (G.bijective_mfderiv_tube hc _), Gauge.tubeCoord.symm_apply_apply]
  · exact dif_neg h

/-- The carried framing is smooth on the image of the set where the framing is. -/
theorem contMDiffAt_pushFraming {U : Set M} (hU : IsOpen U)
    (hσ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => σ p (EuclideanSpace.single i 1)) U) {x : M}
    (hxU : x ∈ U) (hx : x ∉ coresOn κ I) (i : Fin 3) :
    ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞ (fun y =>
      (⟨y, G.pushFraming σ y (EuclideanSpace.single i 1)⟩ : TangentBundle (𝓡 3) N)) (G.map x) := by
  have hopen := G.isClosed_cores.isOpen_compl.mem_nhds hx
  have ht : ContMDiffOn (𝓡 3).tangent (𝓡 3).tangent ∞
      (tangentMapWithin (𝓡 3) (𝓡 3) G.map (coresOn κ I)ᶜ)
      (Bundle.TotalSpace.proj ⁻¹' (coresOn κ I)ᶜ) :=
    G.contMDiffOn_map.contMDiffOn_tangentMapWithin (by simp)
      G.isClosed_cores.isOpen_compl.uniqueMDiffOn
  refine Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) (G.contMDiffAt_map hx)
    (G.bijective_mfderiv_map hx)
    (f' := fun z => tangentMapWithin (𝓡 3) (𝓡 3) G.map (coresOn κ I)ᶜ
      ⟨z, σ z (EuclideanSpace.single i 1)⟩) ?_ ?_
  · exact ((ht.comp ((hσ.contMDiffOn i).mono inter_subset_left) fun z hz => hz.2) x
      ⟨hxU, hx⟩).contMDiffAt (inter_mem (hU.mem_nhds hxU) hopen)
  · filter_upwards [hopen] with z hz
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ((G.pushFraming_map σ hz _).trans ?_))
    show _ = mfderivWithin (𝓡 3) (𝓡 3) G.map (coresOn κ I)ᶜ z _
    rw [mfderivWithin_of_mem_nhds (G.isClosed_cores.isOpen_compl.mem_nhds hz)]

/-- The carried framing is positive. -/
theorem orientation_pushFraming {x : M} (hx : x ∉ coresOn κ I)
    (hσ : _root_.Orientation.map (Fin (finrank ℝ E₃)) (σ x) ((Orientation.euclidean 3).toFun 0) =
      oM.toFun x) :
    _root_.Orientation.map (Fin (finrank ℝ E₃)) (G.pushFraming σ (G.map x))
      ((Orientation.euclidean 3).toFun 0) = oN.toFun (G.map x) := by
  obtain ⟨A, hA, hAo⟩ := G.preservesAt_map x hx
  replace hAo := (Orientation.reindex_finCongr_self _ _).symm.trans hAo
  have e : G.pushFraming σ (G.map x) = (σ x).trans A :=
    LinearEquiv.ext fun v => (G.pushFraming_map σ hx v).trans (hA _).symm
  rw [e]
  exact (Orientation.map_trans_apply _ _ _).trans ((congrArg _ hσ).trans hAo)

/-- The map is open off the cores. -/
theorem isOpen_image_map {U : Set M} (hU : IsOpen U) (h : ∀ x ∈ U, x ∉ coresOn κ I) :
    IsOpen (G.map '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [← Manifold.map_nhds_eq_of_bijective_mfderiv ((G.contMDiffAt_map (h x hx)).of_le (by simp))
    (G.bijective_mfderiv_map (h x hx))]
  exact image_mem_map (hU.mem_nhds hx)

/-- The carried framing is a frame on the image of the set where the framing is one. -/
theorem isLocalFrameOn_pushFraming {U : Set M} (hU : IsOpen U)
    (hσ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => σ p (EuclideanSpace.single i 1)) U) :
    IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i y => G.pushFraming σ y (EuclideanSpace.single i 1))
      (G.map '' (U \ coresOn κ I)) := by
  have hb : ∀ y, (fun i => G.pushFraming σ y (EuclideanSpace.single i 1)) =
      ⇑((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (G.pushFraming σ y)) := fun y => by
    funext i
    rw [Basis.map_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  refine ⟨fun {y} _ => ?_, fun {y} _ => ?_, fun i y hy => ?_⟩
  · show LinearIndependent ℝ fun i => G.pushFraming σ y (EuclideanSpace.single i 1)
    rw [hb]
    exact ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map _).linearIndependent
  · show ⊤ ≤ Submodule.span ℝ
      (Set.range fun i => G.pushFraming σ y (EuclideanSpace.single i 1))
    rw [hb]
    exact ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map _).span_eq.ge
  · obtain ⟨x, ⟨hxU, hx⟩, rfl⟩ := hy
    exact (G.contMDiffAt_pushFraming hU hσ hxU hx i).contMDiffWithinAt

/-- The extended framing is smooth. -/
theorem contMDiffAt_extendFraming [T2Space N] [Finite ι] {U : Set M} (hU : IsOpen U)
    (hσ : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => σ p (EuclideanSpace.single i 1)) U)
    (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (hF : ∀ c ∈ I, IsTubeExtension (κ c) σ ρ (F c)) {y : N}
    (hy : ∀ x, x ∉ coresOn κ I → G.map x = y → x ∈ U) (i : Fin 3) :
    ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞ (fun y =>
      (⟨y, G.extendFraming σ F y (EuclideanSpace.single i 1)⟩ : TangentBundle (𝓡 3) N)) y := by
  by_cases h : ∃ q : ι × V₃, q.1 ∈ I ∧ ‖q.2.2‖ < 1 ∧ G.tube q.1 q.2 = y
  · obtain ⟨⟨c, x⟩, hc, hx, rfl⟩ := h
    have hnx := (isOpen_lt continuous_snd.norm continuous_const).mem_nhds hx
    have hf' : ContMDiffAt 𝓘(ℝ, V₃) (𝓡 3).tangent ∞ (fun z =>
        tangentMap 𝓘(ℝ, V₃) (𝓡 3) (G.tube c)
          ⟨z, F c z (Gauge.tubeCoord (EuclideanSpace.single i 1))⟩) x :=
      (((G.contMDiff_tube c hc).contMDiff_tangentMap (by simp)).contMDiffAt).comp x
        (contMDiffAt_vectorSpace_iff_contDiffAt.2
          (((hF c hc).contDiffOn.contDiffAt hnx).clm_apply contDiffAt_const))
    refine Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) (G.contMDiff_tube c hc x)
      (G.bijective_mfderiv_tube hc x) hf' ?_
    filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hx] with z hz
    exact Bundle.TotalSpace.ext rfl (heq_of_eq (G.extendFraming_tube hF hc hz _))
  · have hnot : ∀ c ∈ I, ∀ x : V₃, ‖x.2‖ < 1 → G.tube c x ≠ y := fun c hc x hx e =>
      h ⟨(c, x), hc, hx, e⟩
    obtain ⟨x₀, hx₀, rfl⟩ : y ∈ G.map '' (coresOn κ I)ᶜ :=
      (G.cover y).resolve_right fun ⟨c, hc, t, e⟩ => hnot c hc (t, 0) (by simp) e
    let C : Set N := ⋃ c ∈ I, G.tube c '' (Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall (0 : ℂ) ρ)
    have hC : IsClosed C := (I.toFinite.isClosed_biUnion fun c hc =>
      ((isCompact_Icc.prod (isCompact_closedBall _ _)).image
        (G.contMDiff_tube c hc).continuous).isClosed)
    have hmem : ∀ c ∈ I, ∀ t : ℝ, ∀ w : ℂ, ‖w‖ ≤ ρ → G.tube c (t, w) ∈ C := fun c hc t w hw => by
      obtain ⟨t', ht', e⟩ := (show Function.Periodic (fun t => G.tube c (t, w)) (2 * Real.pi) from
        fun t => G.tube_periodic c hc t w).exists_mem_Ico₀ Real.two_pi_pos t
      exact mem_biUnion hc ⟨(t', w), ⟨⟨ht'.1, ht'.2.le⟩, by simpa using hw⟩, e.symm⟩
    have hnC : G.map x₀ ∉ C := by
      rw [mem_iUnion₂]
      rintro ⟨c, hc, z, hz, e⟩
      exact hnot c hc z ((mem_closedBall_zero_iff.1 hz.2).trans_lt hρ) e
    refine (G.contMDiffAt_pushFraming hU hσ (hy x₀ hx₀ rfl) hx₀ i).congr_of_eventuallyEq ?_
    filter_upwards [hC.isOpen_compl.mem_nhds hnC] with z hz
    have e : G.extendFraming σ F z = G.pushFraming σ z := by
      rcases G.cover z with ⟨x', hx', rfl⟩ | ⟨c, hc, t, rfl⟩
      · refine G.extendFraming_map hF hx' fun c hc θ w hw e => hz ?_
        have hw0 : w ≠ 0 := fun e0 => hx' (e ▸ mem_coresOn.2 ⟨c, hc, θ, by rw [e0]⟩)
        have hwe : Complex.exp ((Real.log ‖w‖ : ℝ) - (-w.arg : ℝ) * Complex.I) = w := by
          conv_rhs => rw [← Complex.exp_log hw0]
          congr 1
          rw [Complex.log]
          push_cast
          ring
        rw [← e, ← hwe, G.map_old c hc]
        refine hmem c hc _ _ ?_
        rw [Complex.norm_exp]
        simpa [Real.exp_log (norm_pos_iff.2 hw0)] using hw.le
      · exact absurd (hmem c hc t 0 (by simpa using hρ0)) hz
    simp only [e]

/-- The extended framing is positive. -/
theorem orientation_extendFraming (hF : ∀ c ∈ I, IsTubeExtension (κ c) σ ρ (F c)) {y : N}
    (hy : ∀ x, x ∉ coresOn κ I → G.map x = y →
      _root_.Orientation.map (Fin (finrank ℝ E₃)) (σ x) ((Orientation.euclidean 3).toFun 0) =
        oM.toFun x) :
    _root_.Orientation.map (Fin (finrank ℝ E₃)) (G.extendFraming σ F y)
      ((Orientation.euclidean 3).toFun 0) = oN.toFun y := by
  by_cases h : ∃ q : ι × V₃, q.1 ∈ I ∧ ‖q.2.2‖ < 1 ∧ G.tube q.1 q.2 = y
  · obtain ⟨⟨c, x⟩, hc, hx, rfl⟩ := h
    obtain ⟨A₀, hA, hAo⟩ := G.preserves_tube c hc x
    let A : V₃ ≃ₗ[ℝ] E₃ := A₀
    have hAo : _root_.Orientation.reindex ℝ E₃ (finCongr A.finrank_eq)
        (_root_.Orientation.map (Fin (finrank ℝ V₃)) A stdOrientationRealComplex) =
        oN.toFun (G.tube c x) := hAo
    let D : V₃ ≃ₗ[ℝ] V₃ :=
      LinearMap.equivOfDetNeZero (F c x).toLinearMap ((hF c hc).det_pos x hx).ne'
    have e : Gauge.tubeCoord.symm.toLinearEquiv.trans (G.extendFraming σ F (G.tube c x)) =
        D.trans A := LinearEquiv.ext fun v => by
      refine (G.extendFraming_tube hF hc hx _).trans ?_
      refine (congrArg (fun u : V₃ => (mfderiv 𝓘(ℝ, V₃) (𝓡 3) (G.tube c) x (F c x u) : E₃))
        (Gauge.tubeCoord.apply_symm_apply v)).trans ?_
      exact (hA (F c x v)).symm
    have h1 := Orientation.PreservesAt.reindex_map_trans Gauge.tubeCoord.symm.toLinearEquiv
      (G.extendFraming σ F (G.tube c x)) Gauge.tubeCoord.symm.toLinearEquiv.finrank_eq rfl
      A.finrank_eq stdOrientationRealComplex
    rw [reindex_map_tubeCoord_symm, e, Orientation.reindex_finCongr_self] at h1
    have h2 := Orientation.PreservesAt.reindex_map_trans D A rfl A.finrank_eq A.finrank_eq
      stdOrientationRealComplex
    have hD : _root_.Orientation.map (Fin (finrank ℝ V₃)) D stdOrientationRealComplex =
        stdOrientationRealComplex :=
      (_root_.Orientation.map_eq_iff_det_pos _ D (by simp)).2
        (by simpa [D] using (hF c hc).det_pos x hx)
    rw [Orientation.reindex_finCongr_self (h := rfl), hD] at h2
    exact h1.symm.trans (h2.trans hAo)
  · obtain ⟨x, hx, rfl⟩ : y ∈ G.map '' (coresOn κ I)ᶜ :=
      (G.cover y).resolve_right fun ⟨c, hc, t, e⟩ => h ⟨(c, (t, 0)), hc, by simp, e⟩
    rw [show G.extendFraming σ F (G.map x) = G.pushFraming σ (G.map x) from dif_neg h]
    exact G.orientation_pushFraming hx (hy x hx rfl)

/-- The map carries a parametrisation of a neighbourhood of a point away from the cores. -/
theorem isEndParametrisation_map_comp {e : E₃ → M} (he : IsEndParametrisation oM e)
    (hcore : ∀ w ∈ Metric.ball (0 : E₃) 1, e w ∉ coresOn κ I) :
    IsEndParametrisation oN (G.map ∘ e) := by
  refine ⟨fun w => ?_,
    fun a ha b hb hab => he.2.1 ha hb (G.injOn_map (hcore a ha) (hcore b hb) hab),
    fun w hw => ?_⟩
  · refine IsLocalDiffeomorphAt.comp (𝓡 3) N (he.1 w) (isLocalDiffeomorphAt_of_bijective_mfderiv
      (by simp) BoundarylessManifold.isInteriorPoint ?_ (G.bijective_mfderiv_map (hcore w w.2)))
    filter_upwards [G.isClosed_cores.isOpen_compl.mem_nhds (hcore w w.2)] with z hz using
      G.contMDiffAt_map hz
  · exact ((Orientation.preservesAt_neg_neg_iff).2 (G.preservesAt_map _ (hcore w hw))).comp
      (he.2.2 w hw) ((G.contMDiffAt_map (hcore w hw)).mdifferentiableAt (by simp))
      ((he.1 ⟨w, hw⟩).mdifferentiableAt (by simp))

/-- **The extended framing is standard at infinity.** The framing `σ` need only be given off the
cores and the point at infinity `e 0`; near that point it is standard, and the unit solid tori
avoid the ball of `e`. -/
theorem isStandardAtInfinity_extendFraming [T1Space M] [T2Space N] [Finite ι] {e : E₃ → M} {r : ℝ}
    (he : IsEndParametrisation oM e) (hr : 0 < r) (hr1 : r ≤ 1)
    (hfr : IsLocalFrameOn (𝓡 3) E₃ ∞ (fun i p => σ p (EuclideanSpace.single i 1))
      ({e 0}ᶜ \ coresOn κ I))
    (hpos : ∀ x, x ≠ e 0 → x ∉ coresOn κ I → _root_.Orientation.map (Fin (finrank ℝ E₃)) (σ x)
      ((Orientation.euclidean 3).toFun 0) = oM.toFun x)
    (hstd : ∀ w : E₃, w ≠ 0 → ‖w‖ < r → ∀ v : E₃, σ (e w) v = mfderiv (𝓡 3) (𝓡 3) e w
      (fderiv ℝ (EuclideanGeometry.inversion 0 1) (EuclideanGeometry.inversion 0 1 w) v))
    (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hF : ∀ c ∈ I, IsTubeExtension (κ c) σ ρ (F c))
    (hball : ∀ c ∈ I, ∀ θ : ℝ, ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ w ∈ Metric.ball (0 : E₃) 1,
      κ c (θ, z) ≠ e w) :
    IsStandardAtInfinity oN (G.map ∘ e) r (G.extendFraming σ F) := by
  have hcore : ∀ w ∈ Metric.ball (0 : E₃) 1, e w ∉ coresOn κ I := fun w hw hc => by
    obtain ⟨c, hc, t, ht⟩ := mem_coresOn.1 hc
    exact hball c hc t 0 (by simp) w hw ht
  have h0 := hcore 0 (Metric.mem_ball_self one_pos)
  have hne : ∀ y : N, y ≠ (G.map ∘ e) 0 → ∀ x, x ∉ coresOn κ I → G.map x = y → x ≠ e 0 :=
    fun y hy x hx hxy e0 => hy (by rw [← hxy, e0]; rfl)
  refine ⟨G.isEndParametrisation_map_comp he hcore, hr, hr1, ?_, fun y hy =>
    G.orientation_extendFraming hF fun x hx hxy => hpos x (hne y hy x hx hxy) hx,
    fun w hw hwr v => ?_⟩
  · have hb : ∀ y, (fun i => G.extendFraming σ F y (EuclideanSpace.single i 1)) =
        ⇑((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map (G.extendFraming σ F y)) := fun y => by
      funext i
      rw [Basis.map_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    refine ⟨fun {y} _ => ?_, fun {y} _ => ?_, fun i y hy => ?_⟩
    · show LinearIndependent ℝ fun i => G.extendFraming σ F y (EuclideanSpace.single i 1)
      rw [hb]
      exact ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map _).linearIndependent
    · show ⊤ ≤ Submodule.span ℝ
        (Set.range fun i => G.extendFraming σ F y (EuclideanSpace.single i 1))
      rw [hb]
      exact ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map _).span_eq.ge
    · exact (G.contMDiffAt_extendFraming (isOpen_compl_singleton.sdiff G.isClosed_cores) hfr hρ0 hρ
        hF (fun x hx hxy => ⟨hne y hy x hx hxy, hx⟩) i).contMDiffWithinAt
  · have hwb : w ∈ Metric.ball (0 : E₃) 1 := by simpa using hwr.trans_le hr1
    have he' : G.extendFraming σ F (G.map (e w)) = G.pushFraming σ (G.map (e w)) :=
      G.extendFraming_map hF (hcore w hwb) fun c hc θ z hz =>
        hball c hc θ z (hz.trans hρ).le w hwb
    show G.extendFraming σ F (G.map (e w)) v = _
    rw [he', mfderiv_comp w ((G.contMDiffAt_map (hcore w hwb)).mdifferentiableAt (by simp))
      ((he.1 ⟨w, hwb⟩).mdifferentiableAt (by simp))]
    refine (G.pushFraming_map σ (hcore w hwb) v).trans ?_
    exact congrArg (fun u : E₃ => (mfderiv (𝓡 3) (𝓡 3) G.map (e w) u : E₃)) (hstd w hw hwr v)

end ParallelGluing

end Manifold3

end
