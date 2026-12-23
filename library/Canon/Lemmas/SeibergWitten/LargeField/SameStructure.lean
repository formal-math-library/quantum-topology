/-
Solutions for structures that agree over an open set.
-/
import Canon.Lemmas.Manifold.FrameIdentification
import Canon.Lemmas.SeibergWitten.LargeField.PathOn
import Canon.Lemmas.SeibergWitten.LargeField.WindingCount

/-!
# Structures that agree over an open set

The equations at a point depend on the frame, the direction and the perturbation near this point
only.  So if these agree over an open set `U`, then they have the same solutions over `U`, and the
zeros of the spinors over `U` have the same mass and the same two-form.

## Main definition

* `SeibergWitten.LargeField.IsSameOn he he' u u' v v' U`: these structures.

## Main results

* `SeibergWitten.LargeField.IsSameOn.isPathOn`: the solutions.
* `SeibergWitten.LargeField.IsSameOn.mass_eq`: the mass.
* `SeibergWitten.LargeField.IsSameOn.eq_of_isWindingForm`: the two-forms.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Filter Manifold MeasureTheory FurtherProofs.MonopoleKnot EmbeddedContact

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e e' : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}

/-- The frames, the directions of `u` and `u'` and the fields `v` and `v'` agree over the open set
`U`. -/
structure IsSameOn (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (u u' : (x : Y) → TangentSpace (𝓡 3) x) (v v' : Y → Fin 3 → ℝ) (U : Set Y) : Prop where
  isOpen : IsOpen U
  frame_eq (y : Y) (hy : y ∈ U) (k : Fin 3) : e k y = e' k y
  direction_eq (y : Y) (hy : y ∈ U) : direction he u y = direction he' u' y
  field_eq (y : Y) (hy : y ∈ U) : v y = v' y

namespace IsSameOn

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
  {u u' : (x : Y) → TangentSpace (𝓡 3) x} {v v' b : Y → Fin 3 → ℝ} {U : Set Y} {y : Y}
  {r D S : ℝ} {z : ℝ → MonopoleFloer.Field Y}

theorem symm (h : IsSameOn he he' u u' v v' U) : IsSameOn he' he u' u v' v U :=
  ⟨h.isOpen, fun y hy k => (h.frame_eq y hy k).symm, fun y hy => (h.direction_eq y hy).symm,
    fun y hy => (h.field_eq y hy).symm⟩

theorem isFrameIdentification (h : IsSameOn he he' u u' v v' U) :
    IsFrameIdentification e e' (OpenPartialHomeomorph.ofSet U h.isOpen) where
  contMDiffOn := contMDiff_id.contMDiffOn
  contMDiffOn_symm := contMDiff_id.contMDiffOn
  mfderiv_eq y hy k := by
    change mfderiv (𝓡 3) (𝓡 3) id y (e k y) = e' k y
    rw [mfderiv_id, ← h.frame_eq y hy]
    rfl

theorem frameDeriv_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : IsSameOn he he' u u' v v' U) (hy : y ∈ U) (k : Fin 3) {f f' : Y → V}
    (hf : ∀ y ∈ U, f y = f' y) : frameDeriv e k f y = frameDeriv e' k f' y := by
  have h1 : f =ᶠ[𝓝 y] f' := eventually_of_mem (h.isOpen.mem_nhds hy) hf
  rw [frameDeriv, frameDeriv, h1.mfderiv_eq, h.frame_eq y hy]
  rfl

theorem structureFunction_eq (h : IsSameOn he he' u u' v v' U) (hy : y ∈ U) (i j k : Fin 3) :
    structureFunction he i j k y = structureFunction he' i j k y :=
  h.isFrameIdentification.structureFunction_eq (he := he') (he' := he) hy i j k

theorem spinCoeff_eq (h : IsSameOn he he' u u' v v' U) (hy : y ∈ U) (i : Fin 3) :
    spinCoeff he i y = spinCoeff he' i y := by
  simp only [spinCoeff, frameLeviCivitaCoeff, h.structureFunction_eq hy]
  rfl

theorem codifferential_eq (h : IsSameOn he he' u u' v v' U) (hy : y ∈ U) :
    FrameHodge.codifferential he (fun k x => v x k) y =
      FrameHodge.codifferential he' (fun k x => v' x k) y := by
  simp only [FrameHodge.codifferential, frameDivergence, h.structureFunction_eq hy, h.field_eq y hy,
    h.frameDeriv_eq hy _ fun y hy => congrFun (h.field_eq y hy) _]

theorem starCurvature_eq (h : IsSameOn he he' u u' v v' U) (hy : y ∈ U) (a : Y → Fin 3 → ℝ)
    (k : Fin 3) : MonopoleFloer.starCurvature he u a y k =
      MonopoleFloer.starCurvature he' u' a y k := by
  simp only [MonopoleFloer.starCurvature, curvature, h.structureFunction_eq hy, h.direction_eq y hy,
    h.frameDeriv_eq hy _ h.direction_eq, h.frameDeriv_eq hy _ fun _ _ => rfl]

theorem dirac_eq (h : IsSameOn he he' u u' v v' U) (hy : y ∈ U) (a : Fin 3 → ℝ) (φ : ℍ[ℝ])
    (dφ : Fin 3 → ℍ[ℝ]) : dirac he u y a φ dφ = dirac he' u' y a φ dφ := by
  simp only [dirac, spinorDeriv, h.spinCoeff_eq hy, h.direction_eq y hy,
    h.frameDeriv_eq hy _ fun y hy => congrArg imQ (h.direction_eq y hy)]

/-- **Solutions near a point** are solutions for the other structure. -/
theorem isPathAt (h : IsSameOn he he' u u' v v' U) (hy : y ∈ U) {t : ℝ}
    (hz : IsPathAt he u v b r z t y) : IsPathAt he' u' v' b r z t y := by
  have h1 : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), p.2 ∈ U :=
    continuous_snd.continuousAt.eventually_mem (h.isOpen.mem_nhds hy)
  refine ⟨hz.smooth, ?_, ?_⟩
  · filter_upwards [h1, hz.deriv_form] with p hp hz k
    rw [hz, h.starCurvature_eq hp, h.direction_eq _ hp, h.field_eq _ hp]
  · filter_upwards [h1, hz.deriv_spinor] with p hp hz
    rw [hz, h.dirac_eq hp]
    simp only [h.frameDeriv_eq hp _ fun _ _ => rfl]

theorem alphaPath_eq (h : IsSameOn he he' u u' v v' U) (hy : y ∈ U) (t : ℝ) :
    alphaPath he u v z t y = alphaPath he' u' v' z t y := by
  rw [alphaPath, alphaPath, h.direction_eq y hy, h.field_eq y hy]

theorem lineConnection_eq (h : IsSameOn he he' u u' v v' U) (a : ℝ → Y → Fin 3 → ℝ)
    {Φ : ℂ × ℂ → ℝ × Y} (q : ℂ × ℂ → ℍ[ℝ]) {p : ℂ × ℂ} (hp : (Φ p).2 ∈ U) :
    lineConnection he u a Φ q p = lineConnection he' u' a Φ q p := by
  have h1 : he.toBasisAt (mem_univ (Φ p).2) = he'.toBasisAt (mem_univ (Φ p).2) :=
    Module.Basis.eq_of_apply_eq fun k => by
      rw [IsLocalFrameOn.toBasisAt_coe, IsLocalFrameOn.toBasisAt_coe, h.frame_eq _ hp]
  have h2 (k : Fin 3) : leftForm he (some k) (Φ p).2 = leftForm he' (some k) (Φ p).2 := by
    rw [leftForm, leftForm, h.spinCoeff_eq hp]
  have h3 (k : Fin 3) : rightForm he u (a (Φ p).1) (some k) (Φ p).2 =
      rightForm he' u' (a (Φ p).1) (some k) (Φ p).2 := by
    simp only [rightForm, baseConnection, h.direction_eq _ hp,
      h.frameDeriv_eq hp _ fun y hy => congrArg imQ (h.direction_eq y hy)]
  simp only [lineConnection, h1, h2, h3, h.direction_eq _ hp]

/-- **The two-forms** of the zeros agree over `U`. -/
theorem eq_of_isWindingForm [T2Space Y] [CompactSpace Y] (h : IsSameOn he he' u u' v v' U)
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    {τ τ' : ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
    (hτ : IsWindingForm he u v z τ) (hτ' : IsWindingForm he' u' v' z τ') {p : ℝ × Y}
    (hp : p.2 ∈ U) : τ p = τ' p := by
  obtain ⟨Φ, W, hW, hΦ, x, hx, rfl, hs⟩ := exists_surjective_boxDeriv p
  obtain ⟨W', q, hW', hx', hWW, hq, hq1⟩ := exists_line_section hdir hn hv hv1 hW hΦ hx
  have hΦ' := hΦ.mono hWW
  have hW'' : IsOpen (W' ∩ (fun x => (Φ x).2) ⁻¹' U) :=
    (contMDiff_snd.comp_contMDiffOn hΦ').continuousOn.isOpen_inter_preimage hW' h.isOpen
  have h1 := hτ Φ q W' hW' hΦ' hq hq1 x hx'
  have h2 := hτ' Φ q _ hW'' (hΦ'.mono inter_subset_left) (hq.mono inter_subset_left)
    (fun x hx => by
      rw [← h.field_eq _ hx.2, ← h.direction_eq _ hx.2]
      exact hq1 x hx.1) x ⟨hx', hp⟩
  have h3 : boxForm Φ τ x = boxForm Φ τ' x := by
    rw [h1, h2]
    refine windingForm_congr ?_ ?_ <;> filter_upwards [hW''.mem_nhds ⟨hx', hp⟩] with x hx
    · rw [lineCoordinate, lineCoordinate, h.direction_eq _ hx.2, h.alphaPath_eq hx.2]
    · exact h.lineConnection_eq _ q hx.2
  refine ContinuousAlternatingMap.ext fun m => ?_
  choose m' hm' using fun i => hs (m i)
  rw [← funext hm']
  exact congrArg (fun T => T m') h3

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] {K : Set Y}

/-- The volumes of the frames agree over subsets of `U`. -/
theorem restrict_eq (h : IsSameOn he he' u u' v v' U) (hK : K ⊆ U) :
    (frameVolume e).restrict K = (frameVolume e').restrict K := by
  have h1 : (frameVolume e).restrict U = (frameVolume e').restrict U :=
    Measure.map_id.symm.trans h.isFrameIdentification.map_restrict
  rw [← Measure.restrict_restrict_of_subset hK, h1, Measure.restrict_restrict_of_subset hK]

/-- **Solutions over subsets of `U`** are solutions for the other structure. -/
theorem isPathOn (h : IsSameOn he he' u u' v v' U) (hK : K ⊆ U)
    (hz : IsPathOn he u v b r D S K z) : IsPathOn he' u' v' b r D S K z where
  isPathAt t ht y hy := h.isPathAt (hK hy) (hz.isPathAt t ht y hy)
  norm_le := hz.norm_le
  integral_le := by
    have h1 := hz.integral_le
    rwa [h.restrict_eq hK] at h1

/-- **The mass** for the other structure. -/
theorem mass_eq (h : IsSameOn he he' u u' v v' U) (hK : K ⊆ U) :
    mass he u v r z S K = mass he' u' v' r z S K := by
  rw [mass, mass, h.restrict_eq hK]
  congr 1
  refine funext fun t => integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hK (ae_restrict_mem h.isOpen.measurableSet)]
    with y hy
  rw [h.alphaPath_eq hy]

end IsSameOn

end SeibergWitten.LargeField
