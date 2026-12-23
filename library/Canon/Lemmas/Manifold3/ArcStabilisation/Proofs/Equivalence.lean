/-
Stabilisation along an unknotted arc and stabilisation in a chart agree.
-/
import Canon.Lemmas.Manifold3.ArcStabilisation.ArcEnd
import Canon.Lemmas.Manifold3.ArcStabilisation.Chart
import Canon.Lemmas.Manifold3.ArcStabilisation.Proofs.Comparison
import Canon.Lemmas.Manifold3.ArcStabilisation.Proofs.ModelTube
import Canon.Lemmas.Manifold3.ArcStabilisation.Proofs.SplittingFunction

/-!
# The two notions of stabilisation agree

A Heegaard splitting of a closed oriented three-manifold is stabilised by a tube about an unknotted
arc of the second piece.  `Manifold3.IsArcStabilisation` allows every such arc, every closed tubular
neighbourhood of it and every smoothing of the corners, and `Manifold3.IsStabilisation` takes a
round tube in a chart.  Every stabilisation of the second kind is one of the first, and every
stabilisation of the first kind is carried to one of the second by an isotopy.

## Main results

* `Manifold3.IsStabilisation.isArcStabilisation`: stabilisations in charts are stabilisations along
  arcs.
* `Manifold3.IsArcStabilisation.exists_isStabilisation`: the converse, up to isotopy.
* `Manifold3.IsArcStabilisation.isSmoothHeegaardSplitting`: they are splittings of the next genus.
* `Manifold3.IsArcStabilisation.exists_isSurfaceStabilisation`: the same for Heegaard surfaces.
-/

open Set Filter Function Metric Topology
open Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

open ArcStabilisation

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The plane `y = 0` of space. -/
private def flatPlane : ℂ →L[ℝ] E3 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => !₂[z.re, 0, z.im]
      map_add' := fun z w => by ext i; fin_cases i <;> simp
      map_smul' := fun c z => by ext i; fin_cases i <;> simp }

private theorem flatPlane_apply (z : ℂ) : flatPlane z = !₂[z.re, 0, z.im] := rfl

private theorem injective_flatPlane : Injective flatPlane := fun _ _ h =>
  Complex.ext (congrArg (fun q : E3 => q 0) h) (congrArg (fun q : E3 => q 2) h)

/-- The half circle in the plane `y = 0`. -/
private theorem flatPlane_image : flatPlane '' {z | ‖z‖ = 1 ∧ 0 ≤ z.im} = halfCircle := by
  have h : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
  ext q
  constructor
  · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
    exact ⟨rfl, hz', (h z).symm.trans (by rw [hz, one_pow])⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨q 0, q 2⟩, ⟨?_, h2⟩, ?_⟩
    · exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ((h _).trans h3)
    · rw [flatPlane_apply]
      ext i
      fin_cases i <;> simp [h1]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] {H₁ H₂ K₁ K₂ : Set M}

/-- The half circle of a chart is an unknotted arc. -/
theorem isUnknottedArc_of_chart {φ : E3 → M} (hφ : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ φ)
    (hinj : Injective φ) (h₁ : φ ⁻¹' H₁ = {q | q 2 ≤ 0}) (h₂ : φ ⁻¹' H₂ = {q | 0 ≤ q 2}) :
    IsUnknottedArc H₁ H₂ (φ '' halfCircle) := by
  have hs : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (φ ∘ flatPlane) :=
    hφ.contMDiff.comp flatPlane.contDiff.contMDiff
  refine ⟨univ, φ ∘ flatPlane, isOpen_univ, subset_univ _, hs.contMDiffOn,
    (hinj.comp injective_flatPlane).injOn, fun z _ => ?_, fun z hz => ?_, fun z hz => ?_, ?_⟩
  · have h1 := (hφ (flatPlane z)).mfderivToContinuousLinearEquiv_coe (by simp)
    rw [mfderiv_comp z (hφ.contMDiff.mdifferentiableAt (by simp))
      (flatPlane.contDiff.contMDiff.mdifferentiableAt one_ne_zero), mfderiv_eq_fderiv,
      ContinuousLinearMap.fderiv, ← h1]
    exact ((hφ (flatPlane z)).mfderivToContinuousLinearEquiv (by simp)).injective.comp
      injective_flatPlane
  · exact (Set.ext_iff.1 h₂ (flatPlane z)).2 hz.2
  · refine (Set.ext_iff.1 h₁ (flatPlane z)).trans ⟨fun h => le_antisymm h hz.2, fun h => h.le⟩
  · rw [image_comp, flatPlane_image]

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M] {g : ℕ}

/-- **Stabilisations are stabilisations along unknotted arcs.** -/
theorem IsStabilisation.isArcStabilisation (o : Manifold.Orientation (𝓡 3) M)
    (h : IsSmoothHeegaardSplitting g H₁ H₂) (hs : IsStabilisation H₁ H₂ K₁ K₂) :
    IsArcStabilisation H₁ H₂ K₁ K₂ := by
  obtain ⟨φ, χ, hχ, hanti, h0, hz, hφ, hinj, h₁, h₂, rfl, hK₂⟩ := hs
  obtain ⟨f, hf, hf0, hfH, -⟩ := exists_splittingFunction o h
  exact ⟨_, _, _, isUnknottedArc_of_chart hφ hinj h₁ h₂, isArcTube_of_chart hφ hinj h₁,
    isSmoothedSum_of_chart hφ hinj h₁ hf hf0 hfH hχ hanti h0 hz, hK₂⟩

/-- **Every stabilisation along an unknotted arc is one in a chart**, up to an isotopy. -/
theorem IsArcStabilisation.exists_isStabilisation (o : Manifold.Orientation (𝓡 3) M)
    (h : IsSmoothHeegaardSplitting g H₁ H₂) (hs : IsArcStabilisation H₁ H₂ K₁ K₂) :
    ∃ L₁ L₂, IsStabilisation H₁ H₂ L₁ L₂ ∧ ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      IsCompactlySupportedIsotopy (𝓡 3) ψ ∧ ψ 1 '' L₁ = K₁ ∧ ψ 1 '' L₂ = K₂ := by
  obtain ⟨A, O, n, ⟨V, d, hV, hdV, hd, hdi, himm, hd₂, hd₁, hA⟩, hn, hK, hK₂⟩ := hs
  obtain ⟨f, hf, hf0, hf₁, hf₂⟩ := exists_splittingFunction o h
  have hfd : ∀ z ∈ halfDisc, 0 ≤ f (d z) := fun z hz => (hf₂ _).2 (hd₂ hz)
  obtain ⟨φ, hφ, hinj, h₁, h₂, hφd⟩ := exists_chart o hf hf0 hV hdV hd hdi himm
    (fun z hz hz' => (hfd z hz).lt_of_ne fun h0 => hz'.ne' ((hd₁ z hz).1 ((hf₁ _).1 h0.ge)))
    (fun z hz hz' => ((hf₁ _).2 ((hd₁ z hz).2 hz')).antisymm (hfd z hz))
    fun z hz hz' => fderiv_pos_of_end hf hf0 hf₁ hn hV hdV hd himm hd₁ hA hz hz'
  have hH₁ : φ ⁻¹' H₁ = {q | q 2 ≤ 0} := ext fun q => (hf₁ _).symm.trans (h₁ q)
  have hH₂ : φ ⁻¹' H₂ = {q | 0 ≤ q 2} := ext fun q => (hf₂ _).symm.trans (h₂ q)
  have hAφ : φ '' halfCircle = A := by
    rw [← flatPlane_image, image_image, ← hA]
    refine image_congr fun z hz => hφd _ rfl hz.2 ?_
    have h3 : flatPlane z ∈ halfCircle := flatPlane_image ▸ mem_image_of_mem _ hz
    exact h3.2.2
  obtain ⟨hχ, hanti, h0, hz⟩ := Bridge.HeegaardStable.standardProfile_spec
  have hL := isSmoothedSum_of_chart hφ hinj hH₁ hf hf0 hf₁ hχ hanti h0 hz
  obtain ⟨ψ, hψ, hψ₁⟩ := isotopicSets_of_isArcTube hf hf0 hf₁
    (hAφ ▸ isArcTube_of_chart hφ hinj hH₁) hL hn hK
  refine ⟨_, _, ⟨φ, _, hχ, hanti, h0, hz, hφ, hinj, hH₁, hH₂, rfl, rfl⟩, ψ, hψ, hψ₁, ?_⟩
  rw [hK₂, ← hψ₁, ← image_compl_eq (f := ψ 1) (ψ 1).bijective]
  exact (ψ 1).toHomeomorph.image_closure _

/-- A stabilisation along an unknotted arc of a smooth splitting of genus `g` is one of genus
`g + 1`. -/
theorem IsArcStabilisation.isSmoothHeegaardSplitting (o : Manifold.Orientation (𝓡 3) M)
    (h : IsSmoothHeegaardSplitting g H₁ H₂) (hs : IsArcStabilisation H₁ H₂ K₁ K₂) :
    IsSmoothHeegaardSplitting (g + 1) K₁ K₂ := by
  obtain ⟨L₁, L₂, hL, ψ, -, rfl, rfl⟩ := hs.exists_isStabilisation o h
  exact (Bridge.isSmoothHeegaardSplitting_of_isStabilisation o h hL).image (ψ 1)

/-- The surface of a stabilisation along an unknotted arc is isotopic to a stabilisation of the
surface of the splitting. -/
theorem IsArcStabilisation.exists_isSurfaceStabilisation (o : Manifold.Orientation (𝓡 3) M)
    (h : IsSmoothHeegaardSplitting g H₁ H₂) (hs : IsArcStabilisation H₁ H₂ K₁ K₂) :
    ∃ T, IsSurfaceStabilisation (H₁ ∩ H₂) T ∧ IsotopicSets (𝓡 3) T (K₁ ∩ K₂) := by
  obtain ⟨L₁, L₂, hL, ψ, hψ, rfl, rfl⟩ := hs.exists_isStabilisation o h
  exact ⟨L₁ ∩ L₂, ⟨g, H₁, H₂, L₁, L₂, h, rfl, hL, rfl⟩, ψ, hψ, image_inter (ψ 1).injective⟩

end Manifold3
