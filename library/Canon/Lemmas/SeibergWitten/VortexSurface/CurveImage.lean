/-
Immersed parts of the zeros of a normal section are open.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSetting
import Canon.Lemmas.SeibergWitten.VortexSurface.DiscPoint

/-!
# Immersed parts of a holomorphic curve

The zeros of a normal section are a surface. So an immersion into the zeros is open.

## Main results

* `SeibergWitten.VortexSurface.IsCurveSetting.eventually_mem_image`,
  `SeibergWitten.VortexSurface.IsCurveSetting.eventually_mem_image_of_injective`: near a point of an
  immersed part of the zeros all zeros are in this part.
-/

open Complex Filter Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω : Set (ℝ × Y)}
  {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

/-- Near a point of an immersed part of the zeros all zeros are in this part. -/
theorem IsCurveSetting.eventually_mem_image (hS : IsCurveSetting he u v Ω σ P B d foot R)
    {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℝ × Y}
    (hF : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F U)
    (h0 : ∀ z ∈ U, F z ∈ interior Ω ∧ σ (F z).1 (F z).2 = 0) {z : ℂ} (hz : z ∈ U) {h h' : ℍ[ℝ]}
    (hh : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z (1 : ℂ) = tangentVector e (F z) h)
    (hh' : mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z I = tangentVector e (F z) h')
    (hl : LinearIndependent ℝ ![h, h']) {V : Set ℂ} (hV : V ∈ 𝓝 z) :
    ∀ᶠ x : ℝ × Y in 𝓝 (F z), σ x.1 x.2 = 0 → x ∈ F '' V := by
  have hn1 (y : Y) := dotProduct_direction_self he u (hS.field_ne_zero y)
  have hσ := hS.isNormalSection
  obtain ⟨T, hT0, hTz, -, -, hT⟩ := exists_discCoordinates
    (contMDiff_direction he u hS.contMDiff_field hS.field_ne_zero) hn1 hS.contMDiff
    hS.dotProduct_self hσ.contMDiff hσ.imQ_mul hS.isRetraction hU hF (fun z hz => (h0 z hz).2) hz
    (hσ.mem_regularSet hn1 hS.dotProduct_self (interior_subset (h0 z hz).1) (h0 z hz).2) hh hh' hl
  have h1 : Tendsto (fun x => (T x).1) (𝓝 (F z)) (𝓝 z) := by
    simpa [hTz] using (T.continuousAt hT0).fst.tendsto
  filter_upwards [T.open_source.mem_nhds hT0, h1 hV] with x hx hxV hσx
  obtain ⟨-, -, h2, -⟩ := hT x hx
  rw [hS.isRetraction.eq_self x hσx] at h2
  exact ⟨_, hxV, h2.symm⟩

/-- Near a point of an immersed part of the zeros all zeros are in this part. -/
theorem IsCurveSetting.eventually_mem_image_of_injective
    (hS : IsCurveSetting he u v Ω σ P B d foot R) {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℝ × Y}
    (hF : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ F U)
    (h0 : ∀ z ∈ U, F z ∈ interior Ω ∧ σ (F z).1 (F z).2 = 0) {z : ℂ} (hz : z ∈ U)
    (hi : Function.Injective (mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z)) {V : Set ℂ}
    (hV : V ∈ 𝓝 z) : ∀ᶠ x : ℝ × Y in 𝓝 (F z), σ x.1 x.2 = 0 → x ∈ F '' V := by
  obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3),
    L = mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) F z := ⟨_, rfl⟩
  have hi : Function.Injective L := hL ▸ hi
  obtain ⟨h, hh⟩ := surjective_tangentVector (he := he) (p := F z) (L 1)
  obtain ⟨h', hh'⟩ := surjective_tangentVector (he := he) (p := F z) (L I)
  have hl : LinearIndependent ℝ ![h, h'] := LinearIndependent.pair_iff.2 fun s t hst => by
    have h1 := tangentVector_smul_add_smul (e := e) (F z) s t h h'
    have h2 := tangentVector_smul_add_smul (e := e) (F z) 0 0 h h'
    rw [zero_smul, zero_smul, zero_smul, zero_smul, add_zero, add_zero] at h2
    rw [hst, hh, hh', h2] at h1
    have h2 : s • (1 : ℂ) + t • I = 0 := hi (by
      rw [map_add, map_smul, map_smul, map_zero]
      exact h1.symm)
    exact ⟨by simpa using congrArg re h2, by simpa using congrArg im h2⟩
  rw [hL] at hh hh'
  exact hS.eventually_mem_image hU hF h0 hz hh.symm hh'.symm hl hV

end SeibergWitten.VortexSurface
