/-
A disc in a Riemann surface becomes a holomorphic coordinate on a compact set by an isotopy.
-/
import Canon.Lemmas.FloerAnalysis.BP.DiscIsotopy
import Canon.Lemmas.FloerAnalysis.CLS.MovingPointDisk
import Canon.Lemmas.FloerAnalysis.LINK.FreePair
import Canon.Lemmas.FloerAnalysis.MOV.PlaneGerms
import Canon.Lemmas.Manifold.FiniteSetChart
import Canon.Lemmas.Manifold.GermExtension

/-!
# Flattening a disc

A compact set in a convex disc is shrunk to a small neighbourhood of a point by an isotopy in the
disc.  There the disc agrees with a holomorphic one after a second isotopy, so a rescaled
holomorphic coordinate takes the moved disc back to the plane.

## Main results

* `RefinedNotions.exists_flattening`: the isotopy and the coordinate.
-/

open Set Filter Topology Metric FloerAnalysis
open FloerAnalysis.Isotopy (AmbientIsotopy)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions

/-- A compact set in a convex open set of the plane is shrunk towards a point of the set. -/
theorem exists_supportedFamily_shrink {V R : Set ℂ} (hV : IsOpen V) (hconv : Convex ℝ V)
    (hR : IsCompact R) (hRV : R ⊆ V) {c : ℂ} (hc : c ∈ V) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    ∃ Θ : ℝ → ℂ → ℂ, Manifold.IsSupportedFamily V Θ ∧
      ∀ᶠ z in 𝓝ˢ R, Θ 1 z = c + t • (z - c) := by
  set f : ℝ → ℂ → ℂ := fun s z => c + (1 - s * (1 - t)) • (z - c) with hf
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < 1 - s * (1 - t) ∧ 1 - s * (1 - t) ≤ 1 := fun s hs =>
    ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
  have hder : ∀ s z, HasFDerivAt (f s) ((1 - s * (1 - t)) • ContinuousLinearMap.id ℝ ℂ) z :=
    fun s z => (((hasFDerivAt_id z).sub_const c).const_smul (1 - s * (1 - t))).const_add c
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, Function.Injective (f s) := fun s hs x y e =>
    sub_left_injective (smul_right_injective ℂ (hpos s hs).1.ne' (add_left_cancel e))
  have hbij : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ R, Function.Bijective (fderiv ℝ (f s) z) :=
    fun s hs z _ => by
      rw [(hder s z).fderiv]
      exact ⟨smul_right_injective ℂ (hpos s hs).1.ne', fun w =>
        ⟨(1 - s * (1 - t))⁻¹ • w, smul_inv_smul₀ (hpos s hs).1.ne' w⟩⟩
  have hmaps : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ R, f s z ∈ V ∨ z ∈ (∅ : Set ℂ) := fun s hs z hz => by
    have h := hconv hc (hRV hz) (sub_nonneg.2 (hpos s hs).2) (hpos s hs).1.le (by ring)
    refine Or.inl (mem_of_eq_of_mem ?_ h)
    simp only [hf, smul_sub, sub_smul, one_smul]
    ring
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ, -, h⟩ := Manifold.exists_supportedFamily_extending hR isOpen_univ
    (subset_univ R) (f := f) (by fun_prop) (fun z _ => by simp [hf]) hV isOpen_empty
    (fun s z hz => absurd hz.1 (notMem_empty z)) (fun s hs => (hinj s hs).injOn) hbij hmaps
  refine ⟨Θ, hΘ, h.mono fun z hz => ?_⟩
  rw [hz 1, hτ, hf]
  simp

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **A disc is flattened** on a compact set: after an isotopy inside the disc a holomorphic
coordinate of the surface takes it back to the plane. -/
theorem exists_flattening {ψ : ℂ → S} {V R : Set ℂ} (hψ : BP.IsDisc ψ V) (hconv : Convex ℝ V)
    (hR : IsCompact R) (hRV : R ⊆ V) {c : ℂ} (hc : c ∈ V) :
    ∃ A : AmbientIsotopy 𝓘(ℝ, ℂ) (ψ '' V)ᶜ, ∃ χ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ∀ᶠ z in 𝓝ˢ R, A.map 1 (ψ z) ∈ χ.source ∧ χ (A.map 1 (ψ z)) = z := by
  have hman : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  set κ := chartAt ℂ (ψ c)
  set q : ℂ := κ (ψ c)
  have hκm : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := IsManifold.chart_mem_maximalAtlas _
  have hsrc : ψ c ∈ κ.source := mem_chart_source ℂ _
  have hcont : ContinuousAt (fun v : ℂ => ψ (c + v)) 0 :=
    ContinuousAt.comp_of_eq (hψ.contMDiffOn.continuousOn.continuousAt (hψ.isOpen.mem_nhds hc))
      (by fun_prop) (add_zero c)
  have hnear : ∀ᶠ v in 𝓝 (0 : ℂ), c + v ∈ V ∧ ψ (c + v) ∈ κ.source :=
    (Continuous.continuousAt (by fun_prop) |>.eventually_mem
      (hψ.isOpen.mem_nhds (by rwa [add_zero]))).and
      (hcont.eventually_mem (κ.open_source.mem_nhds (by rwa [add_zero])))
  -- the disc read in the chart
  have hread : ∀ᶠ v in 𝓝 (0 : ℂ), ContDiffAt ℝ ∞ (fun v => κ (ψ (c + v))) v := by
    filter_upwards [hnear] with v hv
    have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun v => ψ (c + v)) v :=
      (hψ.contMDiffOn.contMDiffAt (hψ.isOpen.mem_nhds hv.1)).comp v
        (contDiff_const.add contDiff_id).contMDiff.contMDiffAt
    exact (((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞)).contMDiffAt
      (κ.open_source.mem_nhds hv.2)).comp v h1).contDiffAt
  have hdet : 0 < (fderiv ℝ (fun v => κ (ψ (c + v))) 0).det := by
    obtain ⟨h1, h2⟩ := MovingPoint.hasFDerivAt_read hψ.isImmersedDisc hc
    rw [fderiv_comp_add_left (f := fun z => κ (ψ z)), add_zero, h1.fderiv]
    exact h2
  -- a disc of the chart inside the given one
  have hopen : IsOpen (κ.target ∩ κ.symm ⁻¹' (ψ '' V)) :=
    κ.symm.isOpen_inter_preimage (hψ.isOpen_image hψ.isOpen subset_rfl)
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 hopen q
    ⟨κ.map_source hsrc, by simpa [q, κ.left_inv hsrc] using mem_image_of_mem ψ hc⟩
  obtain ⟨T, hT, hTe⟩ := MOV.exists_supportedFamily_translationGerm isOpen_ball
    (convex_ball q r).isPreconnected hread hdet (by simpa [q] using hr) (mem_ball_self hr)
  have hφ : BP.IsDisc κ.symm κ.target := by simpa using Link.isDisc_chart_symm hκm 0 one_ne_zero
  obtain ⟨A₂, hA₂⟩ := hφ.exists_ambientIsotopy (fun z hz => (hrsub hz).1) hT
  have hsub : (ψ '' V)ᶜ ⊆ (κ.symm '' ball q r)ᶜ :=
    compl_subset_compl.2 (image_subset_iff.2 fun z hz => (hrsub hz).2)
  -- the shrinking
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.eventually_nhds_iff_ball.1 (hnear.and (hTe.and
    ((Continuous.continuousAt (by fun_prop) : ContinuousAt (fun v => q + v) 0).eventually_mem
      (κ.open_target.mem_nhds (by simpa using κ.map_source hsrc)))))
  obtain ⟨M, hM, hRM⟩ := (hR.isBounded.subset_ball_lt 0 c)
  have ht : 0 < ρ / (M + ρ) := by positivity
  obtain ⟨Θ, hΘ, hΘe⟩ := exists_supportedFamily_shrink hψ.isOpen hconv hR hRV hc ht
    ((div_le_one (by positivity)).2 (by linarith))
  obtain ⟨A₁, hA₁⟩ := hψ.exists_ambientIsotopy subset_rfl hΘ
  obtain ⟨A, hA⟩ := A₁.exists_trans subset_rfl (A₂.restrict hsub)
  have ht' : ((ρ / (M + ρ) : ℝ) : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2 ht.ne')
  set a : ℂ ≃ₜ ℂ := ((Homeomorph.addRight (-q)).trans (Homeomorph.mulLeft₀ _ ht')).trans
    (Homeomorph.addLeft c)
  refine ⟨A, κ ≫ₕ a.toOpenPartialHomeomorph,
    StructureGroupoid.trans_mem_maximalAtlas hκm ?_, ?_⟩
  · rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    constructor
    · exact (contDiff_const.add (contDiff_const.mul (contDiff_id.add contDiff_const))).contDiffOn
    · exact ((contDiff_const.mul (contDiff_const.add contDiff_id)).add contDiff_const).contDiffOn
  filter_upwards [hΘe, (hψ.isOpen.mem_nhdsSet.2 hRV), isOpen_ball.mem_nhdsSet.2 hRM]
    with z hz hzV hzM
  have hv : (ρ / (M + ρ)) • (z - c) ∈ ball (0 : ℂ) ρ := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.le, div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity)]
    nlinarith [mem_ball_iff_norm.1 hzM]
  obtain ⟨⟨-, h2⟩, h3, h4⟩ := hρsub _ hv
  have h5 : A.map 1 (ψ z) = κ.symm (q + (ρ / (M + ρ)) • (z - c)) := by
    refine (hA _).1.trans ?_
    rw [hA₁ 1 z hzV, hz, ← κ.left_inv h2]
    exact (hA₂ 1 _ (κ.map_source h2)).trans (by rw [h3])
  have h6 : A.map 1 (ψ z) ∈ κ.source := h5 ▸ κ.map_target h4
  refine ⟨by simpa using h6, ?_⟩
  show c + ((ρ / (M + ρ) : ℝ) : ℂ)⁻¹ * (κ (A.map 1 (ψ z)) + -q) = z
  rw [h5, κ.right_inv h4, add_neg_cancel_comm, Complex.real_smul,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.2 ht.ne'), add_sub_cancel]

end RefinedNotions
