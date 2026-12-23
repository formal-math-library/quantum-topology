/-
Coordinates at a point inside a band in which the height is the last coordinate.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.BandSide

/-!
# The levels beside a band

Near a point inside a band at which the height is regular in the manifold the height is the last
of three coordinates whose first two are those of the band, so the band is the graph of its own
height and each level is a plane. What lies above the band is on one side of it, and so is what
lies below.

## Main results

* `Manifold3.SeifertIsotopy.exists_levelHalves`
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M} {h : M → ℝ}

/-- **Coordinates at a point inside a band with the height as the last one**, in which the band is
the graph of its height. -/
theorem exists_levelHalves (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (B : IsBandMap γ α a)
    {z₀ : ℝ × ℝ} (hz₀ : |z₀.1| < 1) (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (a z₀) ≠ 0) :
    ∃ E : OpenPartialHomeomorph ((ℝ × ℝ) × ℝ) M, (z₀, h (a z₀)) ∈ E.source ∧
      (∀ p ∈ E.source, h (E p) = p.2) ∧ (∀ p ∈ E.source, p.2 = h (a p.1) → E p = a p.1) ∧
      (∀ p ∈ E.source, E p ∈ a '' strip → p.2 = h (a p.1)) ∧
      ∀ p ∈ E.source, E p ∉ range γ := by
  classical
  set φ := extChartAt (𝓡 3) (a z₀) with hφ
  set A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) a z₀
  set dF : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (a z₀)
  have hA : Injective A := B.immersed z₀ hz₀.le
  -- a direction across the band which crosses the levels
  obtain ⟨v, hvA, hvF⟩ : ∃ v, v ∉ LinearMap.range A.toLinearMap ∧ dF v ≠ 0 := by
    obtain ⟨v₁, hv₁⟩ : ∃ v, v ∉ LinearMap.range A.toLinearMap := by
      by_contra! hall
      have h2 := LinearMap.finrank_range_of_inj (f := A.toLinearMap) hA
      rw [show LinearMap.range A.toLinearMap = ⊤ from Submodule.eq_top_iff'.2 hall,
        finrank_top] at h2
      simp at h2
    obtain ⟨v₂, hv₂⟩ : ∃ v, dF v ≠ 0 := by
      by_contra! hne
      exact hreg (ContinuousLinearMap.ext hne)
    by_cases h1 : dF v₁ = 0
    · by_cases h2 : v₂ ∈ LinearMap.range A.toLinearMap
      · exact ⟨v₂ + v₁, fun h3 => hv₁ (by simpa using Submodule.sub_mem _ h3 h2),
          by rwa [map_add, h1, add_zero]⟩
      · exact ⟨v₂, h2, hv₂⟩
    · exact ⟨v₁, hv₁, h1⟩
  set D : (ℝ × ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    A.coprod (ContinuousLinearMap.toSpanSingleton ℝ v)
  have hD : Injective D := (injective_iff_map_eq_zero _).2 fun u hu => by
    have hu' : A u.1 + u.2 • v = 0 := hu
    have h2 : u.2 = 0 := by_contra fun hne => hvA ⟨-(u.2⁻¹) • u.1, by
      show A (-(u.2⁻¹) • u.1) = v
      rw [map_smul, eq_neg_of_add_eq_zero_left hu', smul_neg, neg_smul, neg_neg,
        inv_smul_smul₀ hne]⟩
    rw [h2, zero_smul, add_zero] at hu'
    exact Prod.ext (hA (hu'.trans (map_zero A).symm)) h2
  let L : ((ℝ × ℝ) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (LinearEquiv.ofBijective D.toLinearMap ⟨hD,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hD⟩)
      |>.toContinuousLinearEquiv
  set K₁ : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ :=
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).prod (dF.comp D)
  have hK : Injective K₁ := (injective_iff_map_eq_zero _).2 fun u hu => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hu
    have h1' : u.1 = 0 := h1
    have h2' : dF (A u.1 + u.2 • v) = 0 := h2
    rw [h1', map_zero, zero_add, map_smul, smul_eq_mul] at h2'
    exact Prod.ext h1' ((mul_eq_zero.1 h2').resolve_right hvF)
  let K : ((ℝ × ℝ) × ℝ) ≃L[ℝ] (ℝ × ℝ) × ℝ :=
    (LinearEquiv.ofBijective K₁.toLinearMap ⟨hK, LinearMap.surjective_of_injective hK⟩)
      |>.toContinuousLinearEquiv
  -- the band and the height in the chart
  have hg : HasStrictFDerivAt (fun z => φ (a z)) A z₀ := by
    have hsm : ContDiffAt ℝ ∞ (fun z => φ (a z)) z₀ := contMDiffAt_iff_contDiffAt.1
      (contMDiffAt_extChartAt.comp z₀ (B.smooth z₀))
    have h2 := hsm.hasStrictFDerivAt (by simp)
    have h4 := ((B.smooth.mdifferentiable (by simp)) z₀).hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, ModelWithCorners.range_eq_univ, id_eq, comp_id] at h4
    have h5 : HasFDerivWithinAt (fun z => φ (a z)) A univ z₀ := h4
    rwa [(hasFDerivWithinAt_univ.1 h5).fderiv] at h2
  have hF : HasStrictFDerivAt (h ∘ φ.symm) dF (φ (a z₀)) := by
    have hsm : ContDiffAt ℝ ∞ (h ∘ φ.symm) (φ (a z₀)) := contMDiffAt_iff_contDiffAt.1
      ((hh _).comp _ ((contMDiffOn_extChartAt_symm (a z₀)).contMDiffAt
        (extChartAt_target_mem_nhds (a z₀))))
    have h2 := hsm.hasStrictFDerivAt (by simp)
    have h4 := ((hh.mdifferentiable (by simp)) (a z₀)).hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      ModelWithCorners.range_eq_univ] at h4
    have h5 : HasFDerivWithinAt (h ∘ φ.symm) dF univ (φ (a z₀)) := h4
    rwa [(hasFDerivWithinAt_univ.1 h5).fderiv] at h2
  set f : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => φ (a p.1) + p.2 • v
  have hf : HasStrictFDerivAt f (L : (ℝ × ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (z₀, 0) := by
    have h1 := hg.comp ((z₀, (0 : ℝ)) : (ℝ × ℝ) × ℝ) (hasStrictFDerivAt_fst (𝕜 := ℝ)
      (p := ((z₀, (0 : ℝ)) : (ℝ × ℝ) × ℝ)))
    have h2 := (hasStrictFDerivAt_snd (p := ((z₀, (0 : ℝ)) : (ℝ × ℝ) × ℝ)) (𝕜 := ℝ)).smul_const v
    refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
    rfl
  set k : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun p => (p.1, (h ∘ φ.symm) (f p))
  have hk : HasStrictFDerivAt k (K : (ℝ × ℝ) × ℝ →L[ℝ] (ℝ × ℝ) × ℝ) (z₀, 0) := by
    have h0 : HasStrictFDerivAt (h ∘ φ.symm) dF (f (z₀, 0)) := by simpa [f] using hF
    refine (hasStrictFDerivAt_fst.prodMk (h0.comp _ hf)).congr_fderiv
      (ContinuousLinearMap.ext fun u => ?_)
    rfl
  let C : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)) :=
    { toPartialEquiv := φ
      open_source := isOpen_extChartAt_source _
      open_target := isOpen_extChartAt_target _
      continuousOn_toFun := continuousOn_extChartAt _
      continuousOn_invFun := continuousOn_extChartAt_symm _ }
  set k' := hk.toOpenPartialHomeomorph k
  set E₀ := k'.symm.trans ((hf.toOpenPartialHomeomorph f).trans C.symm) with hE₀
  have hkz : ∀ z, a z ∈ φ.source → k (z, 0) = (z, h (a z)) := fun z hz => by
    simp only [k, f, comp_apply, zero_smul, add_zero, φ.left_inv hz]
  have hgraph : ∀ p : (ℝ × ℝ) × ℝ, a p.1 ∈ φ.source → (p.1, (0 : ℝ)) ∈ k'.source →
      p.2 = h (a p.1) → E₀ p = a p.1 := fun p hs hks hp => by
    have hkp : k' (p.1, 0) = p := (hkz p.1 hs).trans (Prod.ext rfl hp.symm)
    show φ.symm (f (k'.symm p)) = a p.1
    rw [← hkp, k'.left_inv hks]
    simp only [f, zero_smul, add_zero, hkp, φ.left_inv hs]
  have hheight : ∀ p ∈ E₀.source, h (E₀ p) = p.2 := fun p hp => by
    have h1 : k' (k'.symm p) = p := k'.right_inv hp.1
    exact congrArg Prod.snd h1
  have hx₀ : a z₀ ∈ φ.source := mem_extChartAt_source _
  have hks₀ : (z₀, (0 : ℝ)) ∈ k'.source := hk.mem_toOpenPartialHomeomorph_source
  have hmem0 : (z₀, h (a z₀)) ∈ E₀.source := by
    have h1 : k' (z₀, 0) = (z₀, h (a z₀)) := hkz z₀ hx₀
    rw [← h1]
    refine ⟨k'.map_source hks₀, ?_⟩
    show k'.symm (k' (z₀, 0)) ∈ ((hf.toOpenPartialHomeomorph f).trans C.symm).source
    rw [k'.left_inv hks₀]
    refine ⟨hf.mem_toOpenPartialHomeomorph_source, ?_⟩
    show f (z₀, 0) ∈ φ.target
    simp only [f, zero_smul, add_zero]
    exact φ.map_source hx₀
  -- the other points of the band
  obtain ⟨e, hes, hex, hezero, -, heband⟩ := exists_band_halves B hz₀
  have hc : Continuous fun z : ℝ × ℝ => (z, h (a z)) :=
    continuous_id.prodMk (hh.continuous.comp B.smooth.continuous)
  set W : Set (ℝ × ℝ) := {z | |z.1| < 1} ∩ a ⁻¹' φ.source ∩
    (fun z => (z, (0 : ℝ))) ⁻¹' k'.source ∩ (fun z => (z, h (a z))) ⁻¹' E₀.source
  have hW : IsOpen W := (((isOpen_lt continuous_fst.abs continuous_const).inter
    ((isOpen_extChartAt_source _).preimage B.smooth.continuous)).inter
      (k'.open_source.preimage (by fun_prop))).inter (E₀.open_source.preimage hc)
  have hz₀W : z₀ ∈ W := ⟨⟨⟨hz₀, hx₀⟩, hks₀⟩, hmem0⟩
  set T : Set M := e.target ∩ e.symm ⁻¹' (Prod.fst ⁻¹' W)
  have hT : IsOpen T :=
    e.continuousOn_symm.isOpen_inter_preimage e.open_target (hW.preimage continuous_fst)
  set O : Set ((ℝ × ℝ) × ℝ) := E₀.source ∩ E₀ ⁻¹' T ∩ Prod.fst ⁻¹' W
  have hO : IsOpen O :=
    (E₀.continuousOn.isOpen_inter_preimage E₀.open_source hT).inter (hW.preimage continuous_fst)
  have hon : ∀ p ∈ O, p.2 = h (a p.1) → E₀ p = a p.1 := fun p hp =>
    hgraph p hp.2.1.1.2 hp.2.1.2
  have hband : ∀ p ∈ O, E₀ p ∈ a '' strip → p.2 = h (a p.1) := fun p hp hpb => by
    set q := e.symm (E₀ p)
    have hqs : q ∈ e.source := e.map_target hp.1.2.1
    have hq2 : q.2 = 0 := heband q hqs (by rwa [e.right_inv hp.1.2.1])
    have hqW : q.1 ∈ W := hp.1.2.2
    have h1 : E₀ p = E₀ (q.1, h (a q.1)) := by
      rw [hgraph (q.1, h (a q.1)) hqW.1.1.2 hqW.1.2 rfl, ← hezero q hqs hq2, e.right_inv hp.1.2.1]
    have h2 := E₀.injOn hp.1.1 hqW.2 h1
    rw [h2]
  refine ⟨E₀.restrOpen O hO, ⟨hmem0, ⟨hmem0, ?_⟩, hz₀W⟩, fun p hp => hheight p hp.1,
    fun p hp => hon p hp.2, fun p hp => hband p hp.2, ?_⟩
  · show E₀ (z₀, h (a z₀)) ∈ T
    rw [hgraph (z₀, h (a z₀)) hx₀ hks₀ rfl]
    have h1 : e.symm (a z₀) = (z₀, 0) := by rw [← hex, e.left_inv hes]
    exact ⟨hex ▸ e.map_source hes, by rw [mem_preimage, h1]; exact hz₀W⟩
  · rintro p ⟨-, hp⟩ ⟨s, hs⟩
    have hb : E₀ p ∈ a '' strip := by
      refine ⟨(-1, s / α), by simp [strip], ?_⟩
      rw [B.left_edge, mul_div_cancel₀ _ (by exact_mod_cast (by have := B.two_le; omega : α ≠ 0))]
      exact hs
    refine B.interior_off p.1 hp.2.1.1.1 ⟨s, ?_⟩
    rw [hs, ← hon p hp (hband p hp hb)]
    rfl

end Manifold3.SeifertIsotopy

end
