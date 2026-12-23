import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.LevelModel
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BandSide
import Canon.Other.Proofs.Lemmas.Topology.PolarDisc

/-!
# A band of a level surface as a map of an annulus

A band of the surface of a level model, read in polar coordinates with the core on the unit
circle, is a map of an annulus of the plane into the manifold: smooth, injective, with smooth
local left inverses and values in the zero level.

## Main results

* `Canon.Chartwise.LevelModel.exists_curveMap`, `Canon.Chartwise.exists_coreCircle`
-/

noncomputable section

open Set Filter Function Topology Metric
open Complex (orthonormalBasisOneI)
open scoped Manifold ContDiff Real

namespace Canon.Chartwise

/-- Shifting the height of a band gives a band. -/
theorem isAnnularBand_shift {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {b : ℝ × ℝ → S} (hb : IsAnnularBand (𝓡 2) b) :
    IsAnnularBand (𝓡 2) fun q => b (q.1, q.2 - 1) := by
  have hshift : ∀ q : ℝ × ℝ, HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ)
      (fun q : ℝ × ℝ => (q.1, q.2 - 1)) q (ContinuousLinearMap.id ℝ (ℝ × ℝ)) := fun q => by
    have h : HasFDerivAt (fun q : ℝ × ℝ => q - (0, 1)) (ContinuousLinearMap.id ℝ (ℝ × ℝ)) q :=
      (hasFDerivAt_id q).sub_const _
    refine h.hasMFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
    simp [Prod.sub_def]
  refine ⟨hb.contMDiff.comp ((contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)).contMDiff),
    fun x s => hb.periodic x (s - 1), fun p q hpq => ?_, fun q => ?_⟩
  · obtain ⟨h2, k, hk⟩ := hb.injective_mod _ _ hpq
    exact ⟨by simpa using h2, k, hk⟩
  · rw [show (fun q : ℝ × ℝ => b (q.1, q.2 - 1)) = b ∘ fun q : ℝ × ℝ => (q.1, q.2 - 1) from rfl,
      ((hb.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt.comp q (hshift q)).mfderiv]
    exact (hb.bijective_mfderiv _).comp bijective_id

/-- The core of a band as a map of the circle. -/
theorem exists_coreCircle {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {b : ℝ × ℝ → S} (hb : IsAnnularBand (𝓡 2) b) :
    ∃ R : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, S),
      ∀ x, R ⟨turnPolar (x, 1), turnPolar_one_mem_sphere x⟩ = b (x, 0) := by
  refine ⟨⟨fun v => bandPolar (fun q => b (q.1, q.2 - 1)) v, continuous_iff_continuousAt.2
    fun v => ((isAnnularBand_shift hb).contMDiffAt_bandPolar
      (ne_of_mem_sphere v.2 one_ne_zero)).1.continuousAt.comp
      continuous_subtype_val.continuousAt⟩, fun x => ?_⟩
  simp [(isAnnularBand_shift hb).bandPolar_turnPolar (q := (x, (1 : ℝ))) one_pos]

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : ManifoldOrientation (𝓡 3) N} {g : N → ℝ}

/-- A band of the surface of a level model gives a map of an annulus round the unit circle whose
unit circle is the core. -/
theorem LevelModel.exists_curveMap (m : LevelModel o g) {b : ℝ × ℝ → m.surface.carrier}
    (hb : IsAnnularBand (𝓡 2) b) :
    ∃ a : ℂ → N, ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ a {z | ‖z‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2)} ∧
      InjOn a {z | ‖z‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2)} ∧
      (∀ z : ℂ, ‖z‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2) → ∃ P : N → ℂ,
        ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ P (a z) ∧ ∀ᶠ v in 𝓝 z, P (a v) = v) ∧
      (∀ z, g (a z) = 0) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, ∃ x, z = Complex.exp ((2 * π * x : ℝ) * Complex.I)) ∧
      ∀ x : ℝ, a (Complex.exp ((2 * π * x : ℝ) * Complex.I)) = m.collar (b (x, 0), 0) := by
  set b' : ℝ × ℝ → m.surface.carrier := fun q => b (q.1, q.2 - 1)
  have hb' : IsAnnularBand (𝓡 2) b' := isAnnularBand_shift hb
  let ι : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := orthonormalBasisOneI.repr
  have hC : ∀ p, ContMDiffAt (𝓡 2) (𝓡 3) ∞ (fun p => m.collar (p, 0)) p := fun p =>
    m.isLocalDiffeomorph.contMDiff.contMDiffAt.comp p (contMDiffAt_id.prodMk contMDiffAt_const)
  have hne : ∀ {z : ℂ}, ‖z‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2) → ι z ≠ 0 := fun {z} hz h => by
    have := hz.1
    rw [ι.map_eq_zero_iff.1 h, norm_zero] at this
    norm_num at this
  refine ⟨fun z => m.collar (bandPolar b' (ι z), 0), fun z hz => ?_, fun z hz w hw h => ?_,
    fun z hz => ?_, fun z => (m.zero_iff _ 0).2 rfl, fun z hz => ?_, fun x => ?_⟩
  · exact ((hC _).comp z (((hb'.contMDiffAt_bandPolar (hne hz)).1).comp z
      ι.contDiff.contMDiff.contMDiffAt)).contMDiffWithinAt
  · have h1 := congrArg Prod.fst (m.injective h)
    exact ι.injective (hb'.injOn_bandPolar (hne hz) (hne hw) h1)
  · obtain ⟨F, hzF, hF⟩ := m.isLocalDiffeomorph (bandPolar b' (ι z), 0)
    obtain ⟨G, hzG, hG⟩ := hb'.isLocalDiffeomorphAt_bandPolar (hne hz)
    have hv : m.collar (bandPolar b' (ι z), 0) ∈ F.target := hF hzF ▸ F.map_source hzF
    have hFv : F.symm (m.collar (bandPolar b' (ι z), 0)) = (bandPolar b' (ι z), 0) := by
      rw [hF hzF]
      exact F.left_inv hzF
    refine ⟨fun y => ι.symm (G.symm (F.symm y).1), ?_, ?_⟩
    · refine ι.symm.contDiff.contMDiff.contMDiffAt.comp _ (ContMDiffAt.comp _ ?_
        (contMDiffAt_fst.comp _ (F.contMDiffOn_invFun.contMDiffAt (F.open_target.mem_nhds hv))))
      rw [hFv]
      exact G.contMDiffOn_invFun.contMDiffAt (G.open_target.mem_nhds (hG hzG ▸ G.map_source hzG))
    · have hc : ContinuousAt (fun v => (bandPolar b' (ι v), (0 : ℝ))) z :=
        (((hb'.contMDiffAt_bandPolar (hne hz)).1.continuousAt).comp
          ι.continuous.continuousAt).prodMk continuousAt_const
      filter_upwards [hc.preimage_mem_nhds (F.open_source.mem_nhds hzF),
        ι.continuous.continuousAt.preimage_mem_nhds (G.open_source.mem_nhds hzG)] with v hv hv'
      show ι.symm (G.symm (F.symm (m.collar (bandPolar b' (ι v), 0))).1) = v
      rw [hF hv]
      erw [F.left_inv hv]
      change ι.symm (G.symm (bandPolar b' (ι v))) = v
      rw [hG hv']
      erw [G.left_inv hv']
      exact ι.symm_apply_apply v
  · refine ⟨z.arg / (2 * π), ?_⟩
    have h := z.norm_mul_exp_arg_mul_I
    rw [mem_sphere_zero_iff_norm.1 hz, Complex.ofReal_one, one_mul] at h
    rw [mul_div_cancel₀ _ (by positivity : (2 * π : ℝ) ≠ 0)]
    exact h.symm
  · have h : ι (Complex.exp ((2 * π * x : ℝ) * Complex.I)) = turnPolar (x, 1) := by
      simp [ι, turnPolar]
    change m.collar (bandPolar b' (ι _), 0) = _
    rw [h, hb'.bandPolar_turnPolar one_pos]
    simp [b']

end Canon.Chartwise
