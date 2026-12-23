/-
Fields without zeros on compact parts of a surface without compact components.
-/
import Canon.Lemmas.FloerAnalysis.HS.CircleBand
import Canon.Lemmas.HeegaardFloer.SmoothEmbedding
import Canon.Lemmas.Manifold.NoncriticalFunction

/-!
# Fields without zeros on compact parts of an open surface

On a Riemann surface without compact components every compact set has an open neighbourhood with
a continuous field without zeros: a smooth function without critical points on the set has a
complex linear differential, and the field is the vector on which it is `1`.

## Main results

* `Sutured.CountedSpinc.exists_noncriticalFunction`.
* `Sutured.CountedSpinc.exists_continuousOn_field_of_contMDiff`.
* `Sutured.CountedSpinc.exists_continuousOn_field`.
-/

open Set Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.CountedSpinc

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

omit [RiemannSurface S] in
/-- A non-empty open set of a Riemann surface is infinite. -/
theorem infinite_of_isOpen_surface {U : Set S} (hU : IsOpen U) {x : S} (hx : x ∈ U) :
    U.Infinite := by
  set φ := chartAt ℂ x
  have hO : IsOpen (φ '' (U ∩ φ.source)) :=
    φ.isOpen_image_of_subset_source (hU.inter φ.open_source) inter_subset_right
  have : (𝓝[≠] (φ x)).NeBot := Module.punctured_nhds_neBot ℝ ℂ (φ x)
  exact fun hfin => infinite_of_mem_nhds (φ x)
    (hO.mem_nhds ⟨x, ⟨hx, mem_chart_source ℂ x⟩, rfl⟩) ((hfin.inter_of_left _).image φ)

/-- On a Riemann surface without compact components every compact set has a smooth function
without critical points on it. -/
theorem exists_noncriticalFunction (hS : ∀ p : S, ¬ IsCompact (connectedComponent p)) {K : Set S}
    (hK : IsCompact K) :
    ∃ F : S → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ F ∧ ∀ z ∈ K, ¬ IsCriticalPoint 𝓘(ℝ, ℂ) F z := by
  classical
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have : LocallyConnectedSpace S := ChartedSpace.locallyConnectedSpace ℂ S
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  have hint : ∀ z : S, 𝓘(ℝ, ℂ).IsInteriorPoint z := fun z =>
    BoundarylessManifold.isInteriorPoint' z
  -- one function for every component
  have key : ∀ C : ConnectedComponents S, ∃ F : S → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ F ∧
      ∀ z ∈ K, (z : ConnectedComponents S) = C → ¬ IsCriticalPoint 𝓘(ℝ, ℂ) F z := by
    intro C
    obtain ⟨x₀, rfl⟩ := ConnectedComponents.surjective_coe C
    set U := connectedComponent x₀ with hUdef
    have hUK : IsCompact (K ∩ U) := hK.inter_right isClosed_connectedComponent
    obtain ⟨x₁, hx₁, hx₁K⟩ : ∃ x₁ ∈ U, x₁ ∉ K := by
      by_contra h
      push Not at h
      exact hS x₀ (hK.of_isClosed_subset isClosed_connectedComponent h)
    obtain ⟨W, hW, hWc, hKW, hWk, hWU⟩ := exists_isCompact_isPreconnected_superset_of_isOpen
      isOpen_connectedComponent isPreconnected_connectedComponent (hUK.insert x₁)
      (insert_subset hx₁ inter_subset_right) mem_connectedComponent
    obtain ⟨F, hF, -, -, hgood⟩ := BordismPresentation.exists_contMDiff_forall_nondegenerate
      (f₀ := fun _ : S => (0 : ℝ)) contMDiff_const (Z₀ := ∅) isCompact_empty
      (fun z hz => absurd hz (notMem_empty z)) (fun z hz => absurd hz (notMem_empty z)) hWk
      (fun z _ => hint z) isClosed_empty (disjoint_empty _) one_pos
    set A : Set S := W ∩ {z | IsCriticalPoint 𝓘(ℝ, ℂ) F z}
    have hA : A.Finite := (BordismPresentation.finite_setOf_isCriticalPoint_inter hF hWk
      fun z hz => hgood z (Or.inr hz)).subset (inter_subset_inter_left _ subset_closure)
    have : Finite A := hA.to_subtype
    have hroom : (W \ K).Infinite := infinite_of_isOpen_surface (hW.sdiff hK.isClosed)
      ⟨hKW (mem_insert _ _), hx₁K⟩
    obtain ⟨t, ht, htA⟩ := hroom.exists_subset_card_eq hA.toFinset.card
    let y : A → S := fun a => (Finset.equivOfCardEq htA.symm ⟨a, hA.mem_toFinset.2 a.2⟩ : S)
    have hy : ∀ a, y a ∈ W \ K := fun a => ht (Finset.coe_mem _)
    have hyinj : Function.Injective y := fun a b h => Subtype.ext <| congrArg
      (Subtype.val : hA.toFinset → S) ((Finset.equivOfCardEq htA.symm).injective (Subtype.ext h))
    obtain ⟨φ, hφ, hφW, -, -⟩ := exists_diffeomorph_forall_apply_eq_of_isPreconnected
      (I := 𝓘(ℝ, ℂ)) (by rw [Complex.finrank_real_complex]; norm_num) hW hWc
      (fun z _ => hint z) hyinj Subtype.val_injective (fun a => (hy a).1) (fun a => a.2.1)
    refine ⟨F ∘ φ, hF.comp φ.contMDiff, fun z hzK hzC hcrit => ?_⟩
    have hzU : z ∈ U := by
      rw [hUdef, ← connectedComponent_eq_iff_mem]
      exact ConnectedComponents.coe_eq_coe.1 hzC
    have hzW : φ z ∈ W := by
      by_contra h
      exact h (by rw [φ.injective (hφW (φ z) h)]; exact hKW (mem_insert_of_mem _ ⟨hzK, hzU⟩))
    have hc : IsCriticalPoint 𝓘(ℝ, ℂ) F (φ z) := by
      refine ⟨(hF _).mdifferentiableAt (by simp), ContinuousLinearMap.ext fun v => ?_⟩
      obtain ⟨v', rfl⟩ := (φ.mfderivToContinuousLinearEquiv (by simp) z).surjective v
      have h := mfderiv_comp z ((hF (φ z)).mdifferentiableAt (by simp))
        ((φ.contMDiff z).mdifferentiableAt (by simp))
      rw [hcrit.2] at h
      exact (DFunLike.congr_fun h v').symm
    have hyz : y ⟨φ z, hzW, hc⟩ = z := φ.injective (hφ _)
    exact (hy ⟨φ z, hzW, hc⟩).2 (by rw [hyz]; exact hzK)
  choose G hG hGK using key
  have hloc : ∀ z : S, (fun w : S => G (w : ConnectedComponents S) w) =ᶠ[𝓝 z]
      G (z : ConnectedComponents S) := fun z => by
    filter_upwards [isOpen_connectedComponent.mem_nhds mem_connectedComponent] with w hw
    rw [ConnectedComponents.coe_eq_coe.2 (connectedComponent_eq hw).symm]
  refine ⟨fun w => G (w : ConnectedComponents S) w, fun z => ?_, fun z hz hcrit => ?_⟩
  · exact (hG _ z).congr_of_eventuallyEq (hloc z)
  · refine hGK _ z hz rfl ⟨(hG _ z).mdifferentiableAt (by simp), ?_⟩
    rw [← (hloc z).mfderiv_eq]
    exact hcrit.2

/-- **The field of a function.**  Where the differential of a smooth function is not zero there is
a continuous field without zeros: the vector on which the complex linear differential is `1`. -/
theorem exists_continuousOn_field_of_contMDiff {F : S → ℝ}
    (hF : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ F) :
    ∃ (W : Set S) (ξ : S → ℂ), IsOpen W ∧ {p | ¬ IsCriticalPoint 𝓘(ℝ, ℂ) F p} ⊆ W ∧
      (∀ p ∈ W, ξ p ≠ 0) ∧
      ∀ z : ℂ, ContinuousOn (fun p => (⟨p, (z * ξ p : ℂ)⟩ : TangentBundle 𝓘(ℝ, ℂ) S)) W := by
  classical
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  -- the complex number `om` with `dF (u) = re (om u)` in the chart at the point
  let dF : S → ℂ →L[ℝ] ℝ := fun p => mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) F p
  set om : S → ℂ := fun p => (dF p 1 : ℂ) - (dF p Complex.I : ℂ) * Complex.I with hom
  have hom0 : ∀ p, om p = 0 ↔ IsCriticalPoint 𝓘(ℝ, ℂ) F p := fun p => by
    constructor
    · intro h
      have h1 : dF p 1 = 0 := by simpa [hom] using congrArg Complex.re h
      have h2 : dF p Complex.I = 0 := by simpa [hom] using congrArg Complex.im h
      refine ⟨(hF p).mdifferentiableAt (by simp), ?_⟩
      show dF p = 0
      refine ContinuousLinearMap.ext fun u => ?_
      rw [show u = u.re • (1 : ℂ) + u.im • Complex.I by simp [Complex.re_add_im], map_add,
        map_smul, map_smul, h1, h2]
      simp
    · intro h
      have h' : dF p = 0 := h.2
      simp [hom, h']
  set W : Set S := {p | om p ≠ 0}
  have hWo : IsOpen W := by
    have hW : W = {p | IsCriticalPoint 𝓘(ℝ, ℂ) F p}ᶜ :=
      Set.ext fun p => (hom0 p).not
    rw [hW]
    exact (Manifold.isClosed_setOf_isCriticalPoint (hF.of_le (by simp))).isOpen_compl
  refine ⟨W, fun p => (om p)⁻¹, hWo, fun p hp h => hp ((hom0 p).1 h),
    fun p hp => inv_ne_zero hp, fun z q hq => ?_⟩
  refine (FiberBundle.continuousWithinAt_totalSpace _ _).2 ⟨continuousWithinAt_id, ?_⟩
  -- read in the chart at `q`
  set φ := chartAt ℂ q
  set g : ℂ → ℝ := F ∘ φ.symm
  set Ω : S → ℂ := fun p => (fderiv ℝ g (φ p) 1 : ℂ) - (fderiv ℝ g (φ p) Complex.I : ℂ) * Complex.I
  have hΩc : ContinuousAt Ω q := by
    have h1 : ContDiffAt ℝ ∞ g (φ q) := by
      have := (contMDiffAt_iff.1 (hF q)).2
      simpa [g, φ, Function.comp_def, contDiffWithinAt_univ, chartAt_self_eq] using this
    have h2 : ContinuousAt (fderiv ℝ g) (φ q) :=
      (h1.fderiv_right (m := 0) (by simp)).continuousAt
    have h3 : ContinuousAt (fun p => fderiv ℝ g (φ p)) q :=
      h2.comp (φ.continuousAt (mem_chart_source ℂ q))
    exact (Complex.continuous_ofReal.continuousAt.comp (h3.clm_apply continuousAt_const)).sub
      ((Complex.continuous_ofReal.continuousAt.comp
        (h3.clm_apply continuousAt_const)).mul continuousAt_const)
  have hread : ∀ᶠ p in 𝓝 q, om p = Ω p * tangentCoordChange 𝓘(ℂ) p q p 1 ∧
      (p ∈ φ.source) := by
    filter_upwards [φ.open_source.mem_nhds (mem_chart_source ℂ q)] with p (hp : p ∈ φ.source)
    show _ ∧ p ∈ φ.source
    refine ⟨?_, hp⟩
    set c := tangentCoordChange 𝓘(ℂ) p q p 1
    have hpq : p ∈ (extChartAt 𝓘(ℝ, ℂ) p).source ∩ (extChartAt 𝓘(ℝ, ℂ) q).source := by
      simpa [φ] using hp
    have hd : ∀ u : ℂ, dF p u = fderiv ℝ g (φ p) (u * c) := by
      intro u
      have hT := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, ℂ)) hpq
      simp only [mfld_simps, hasFDerivWithinAt_univ] at hT
      have hg : DifferentiableAt ℝ g (φ p) := by
        have := (contMDiffAt_iff_of_mem_source (x := q) (y := F p) hp (mem_chart_source _ _)).1
          (hF p)
        have h2 : ContDiffAt ℝ ∞ g (φ p) := by
          simpa [g, φ, Function.comp_def, contDiffWithinAt_univ, chartAt_self_eq] using this.2
        exact h2.differentiableAt (by simp)
      have h1 := HasFDerivAt.comp (g := g) ((chartAt ℂ p) p)
        (by simpa [φ, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)] using hg.hasFDerivAt) hT
      have hev : g ∘ (φ ∘ (chartAt ℂ p).symm) =ᶠ[𝓝 ((chartAt ℂ p) p)]
          F ∘ (chartAt ℂ p).symm := by
        filter_upwards [((chartAt ℂ p).continuousAt_symm (mem_chart_target ℂ p)).preimage_mem_nhds
          (φ.open_source.mem_nhds (by simpa [(chartAt ℂ p).left_inv (mem_chart_source ℂ p)]
            using hp))] with w hw
        simp [g, φ.left_inv hw]
      have h3 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) F p (fderiv ℝ g (φ p) ∘L
          tangentCoordChange 𝓘(ℝ, ℂ) p q p) := by
        refine ⟨(hF p).continuousAt, ?_⟩
        have h4 := (h1.congr_of_eventuallyEq hev.symm).hasFDerivWithinAt (s := univ)
        simp only [writtenInExtChartAt, Function.comp_def, chartAt_self_eq, mfld_simps] at h4 ⊢
        exact h4
      rw [show dF p = _ from h3.mfderiv]
      exact congrArg _ (FloerAnalysis.tangentCoordChange_eq_mul hpq u)
    have hlin : ∀ u : ℂ, (fderiv ℝ g (φ p) u : ℝ) = (Ω p * u).re := fun u => by
      have key : fderiv ℝ g (φ p) u =
          u.re * fderiv ℝ g (φ p) 1 + u.im * fderiv ℝ g (φ p) Complex.I := by
        rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
        exact congrArg _ (by simp [Complex.re_add_im])
      rw [key]
      simp [Ω]
      ring
    show om p = Ω p * c
    simp only [hom]
    erw [hd, hd, hlin, hlin]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring
  refine (ContinuousAt.congr (f := fun p => z / Ω p) (continuousAt_const.div hΩc ?_)
    ?_).continuousWithinAt
  · intro h
    obtain ⟨h1, -⟩ := hread.self_of_nhds
    exact hq (by rw [h1, h, zero_mul])
  · filter_upwards [hread, hWo.mem_nhds hq] with p ⟨h1, hp⟩ hpW
    have hpq : p ∈ (extChartAt 𝓘(ℝ, ℂ) p).source ∩ (extChartAt 𝓘(ℝ, ℂ) q).source := by
      simpa [φ] using hp
    have hc : tangentCoordChange 𝓘(ℂ) p q p 1 ≠ 0 := fun h => hpW (by rw [h1, h, mul_zero])
    simp only [TangentBundle.trivializationAt_apply]
    have h2 : ∀ u : ℂ, tangentCoordChange 𝓘(ℝ, ℂ) p q p u = u * tangentCoordChange 𝓘(ℂ) p q p 1 :=
      fun u => FloerAnalysis.tangentCoordChange_eq_mul hpq u
    refine Eq.trans ?_ (h2 (z * (om p)⁻¹)).symm
    rw [h1]
    field_simp

/-- **A field without zeros near a compact set.**  On a Riemann surface without compact
components every compact set has an open neighbourhood with a continuous field without zeros. -/
theorem exists_continuousOn_field (hS : ∀ p : S, ¬ IsCompact (connectedComponent p)) {K : Set S}
    (hK : IsCompact K) :
    ∃ (W : Set S) (ξ : S → ℂ), IsOpen W ∧ K ⊆ W ∧
      (∀ p ∈ W, ξ p ≠ 0) ∧
      ∀ z : ℂ, ContinuousOn (fun p => (⟨p, (z * ξ p : ℂ)⟩ : TangentBundle 𝓘(ℝ, ℂ) S)) W := by
  obtain ⟨F, hF, hFK⟩ := exists_noncriticalFunction hS hK
  obtain ⟨W, ξ, hW, hFW, h⟩ := exists_continuousOn_field_of_contMDiff hF
  exact ⟨W, ξ, hW, fun p hp => hFW (hFK p hp), h⟩

end Sutured.CountedSpinc
