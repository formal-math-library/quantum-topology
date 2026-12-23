/-
The mass of solutions near the closed pages of a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageChart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.UnitField
import Canon.Lemmas.SeibergWitten.LargeField.FlowMass
import Canon.Lemmas.SeibergWitten.LargeField.SameStructure

/-!
# The mass near closed pages

For solutions over an open set that contains closed pages of the field of a plug, the mass near all
these pages is bounded by the mass near one of them: the field moves the pages into each other.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.exists_mass_le_page`
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric Set Topology
open SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug.PlugField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ} {thin : Set (S × ℝ)}
  {F : PlugField o ι a b c thin T L} {f : OpenPartialHomeomorph (ℂ × ℝ) M} {A : Set M} {s t : ℝ}
  (hf : F.IsPageChart A s t f) {v : M → Fin 3 → ℝ} (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v)
  (hv1 : ∀ y, v y ⬝ᵥ v y = 1) {U : Set M} (hU : IsOpen U) (hvF : ∀ y ∈ U, v y = F.field y)
  {u : (x : M) → TangentSpace (𝓡 3) x}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction F.isFrame u))
  (hn : ∀ y, direction F.isFrame u y ⬝ᵥ direction F.isFrame u y = 1)

omit [MeasurableSpace M] [BorelSpace M] in
include hvF hU in
theorem codifferential_eq_zero_of_eq (y : M) (hy : y ∈ U) :
    FrameHodge.codifferential F.isFrame (fun k x => v x k) y = 0 :=
  (IsSameOn.codifferential_eq (he := F.isFrame) (he' := F.isFrame) (u := fun _ => 0)
    (u' := fun _ => 0) ⟨hU, fun _ _ _ => rfl, fun _ _ => rfl, hvF⟩ hy).trans
      (F.codifferential_eq_zero y)

include hf hv hv1 hU hvF hdir hn in
/-- The mass near a point of a page is bounded by the mass near the time `3`. -/
theorem exists_mass_le_page_nhds {p : ℂ × ℝ} (hpU : ∀ τ ∈ uIcc 0 p.2, f (p.1, τ) ∈ U)
    (D R : ℝ) : ∃ N ∈ 𝓝 (f p), ∃ C, 0 < C ∧
      ∀ r, C ≤ r → ∀ z, MonopoleFloer.IsSmoothFamily z →
        (∀ R, IsPathOn F.isFrame u v 0 r D R U z) →
        mass F.isFrame u v r z 1 (F.slab (11 / 4) (13 / 4) ∩ U) ≤ D →
          mass F.isFrame u v r z R N ≤ C := by
  have hv0 := codifferential_eq_zero_of_eq (F := F) hU hvF
  have hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (0 : M → Fin 3 → ℝ) := contMDiff_const
  have hb0 (y : M) : FrameHodge.codifferential F.isFrame (fun k x => (0 : M → Fin 3 → ℝ) x k) y =
      0 := by
    simp [FrameHodge.codifferential, FrameHodge.frameDeriv_constant]
  -- the mass near the time `3`
  let O : Set M := f.target ∩ f.symm ⁻¹' {q | |q.2| < 1 / 4} ∩ U
  have hO : IsOpen O := (f.symm.isOpen_inter_preimage
    (isOpen_lt continuous_snd.abs continuous_const)).inter hU
  have hOs : O ⊆ F.slab (11 / 4) (13 / 4) ∩ U := fun x ⟨⟨hx, hx'⟩, hxU⟩ => by
    refine ⟨mem_iUnion₂.2 ⟨(f.symm x).2 + 3, ?_, ?_⟩, hxU⟩
    · have h1 : |(f.symm x).2| < 1 / 4 := hx'
      have h2 := abs_lt.1 h1
      constructor <;> linarith
    · have h1 := hf.winding_apply _ (f.map_target hx)
      rw [f.right_inv hx] at h1
      exact mem_slice h1
  have h0 : (p.1, (0 : ℝ)) ∈ f.source := hf.source_eq ▸ ⟨mem_univ _, hf.zero_mem⟩
  have hy₀ : f (p.1, 0) ∈ O := ⟨⟨f.map_source h0, by simp [f.left_inv h0]⟩, hpU 0 left_mem_uIcc⟩
  obtain ⟨K₁, hK₁, hyK₁, hK₁O⟩ := exists_compact_subset hO hy₀
  obtain ⟨C₁, hC₁, h₁⟩ := exists_mass_le_of_time (he := F.isFrame) hdir hn hv hv1 hb hO
    (fun y hy => hv0 y hy.2) (fun y _ => hb0 y) hK₁ hK₁O D (S := 4) one_pos (by norm_num)
  -- the mass along the line
  have hγ : IsMIntegralCurveOn (fun u => f (p.1, u)) (fun x => ∑ k, v x k • F.frame k x)
      (uIcc 0 p.2) := fun τ hτ => by
    have h2 := (hf.isTrajectory p.1 τ).hasMFDerivWithinAt (s := uIcc 0 p.2)
    simp only [hvF _ (hpU τ hτ)]
    exact h2
  obtain ⟨C₂, hC₂, W, hW, h₂⟩ := exists_mass_le_of_isMIntegralCurveOn (he := F.isFrame) hdir hn hv
    hv1 hb hU hv0 (fun y _ => hb0 y) hγ hpU (mem_interior_iff_mem_nhds.1 hyK₁) (max D C₁)
  -- the mass at other times
  obtain ⟨K₂, hK₂, hyK₂, hK₂O⟩ := exists_compact_subset (isOpen_interior.inter hU)
    (⟨mem_interior_iff_mem_nhds.2 hW, hpU _ right_mem_uIcc⟩ : f p ∈ interior W ∩ U)
  obtain ⟨C₃, hC₃, h₃⟩ := exists_mass_le_of_time (he := F.isFrame) hdir hn hv hv1 hb
    (isOpen_interior.inter hU) (fun y hy => hv0 y hy.2) (fun y _ => hb0 y) hK₂ hK₂O (max D C₂)
    (S := max (R + 1) 2) one_pos (by simp)
  refine ⟨K₂, mem_interior_iff_mem_nhds.1 hyK₂, C₁ + C₂ + C₃, by positivity,
    fun r hr z hzs hz hm => ?_⟩
  have hr0 : 0 ≤ r := by linarith
  have m₁ := h₁ r (by linarith) z ((hz 4).mono hr0 le_rfl inter_subset_right le_rfl (by norm_num))
    ((mass_mono hdir hv hzs hr0 hOs le_rfl one_pos.le).trans hm)
  norm_num at m₁
  have m₂ := h₂ r (by linarith) z ((hz 3).mono hr0 (le_max_left _ _) subset_rfl le_rfl
    (by norm_num)) (m₁.trans (le_max_right _ _))
  have m₃ := h₃ r (by linarith) z ((hz _).mono hr0 (le_max_left _ _) inter_subset_right le_rfl
    (by positivity)) ((mass_mono hdir hv hzs hr0 (inter_subset_left.trans interior_subset) le_rfl
      one_pos.le).trans (m₂.trans (le_max_right _ _)))
  refine ((mass_mono hdir hv hzs hr0 subset_rfl ?_ ?_).trans m₃).trans (by linarith)
  · linarith [le_max_left (R + 1) 2]
  · linarith [le_max_right (R + 1) 2]

include hf hv hv1 hU hvF hdir hn in
/-- **The mass near the pages** is bounded by the mass near the time `3`. -/
theorem exists_mass_le_page {K : Set (ℂ × ℝ)} (hK : IsCompact K) (hKf : K ⊆ f.source)
    (hKU : ∀ p ∈ K, ∀ τ ∈ uIcc 0 p.2, f (p.1, τ) ∈ U) (D : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∃ N, IsOpen N ∧ MapsTo f K N ∧ ∃ C, 0 < C ∧
      ∀ r, C ≤ r → ∀ z, MonopoleFloer.IsSmoothFamily z →
        (∀ R, IsPathOn F.isFrame u v 0 r D R U z) →
        mass F.isFrame u v r z 1 (F.slab (11 / 4) (13 / 4) ∩ U) ≤ D →
          mass F.isFrame u v r z R N ≤ C := by
  refine hK.induction_on ⟨∅, isOpen_empty, mapsTo_empty _ _, 1, one_pos, fun r _ z _ _ _ => ?_⟩
    ?_ ?_ fun p hp => ?_
  · simp [mass]
  · rintro K₁ K₂ hK ⟨N, hN, hK₂, h⟩
    exact ⟨N, hN, hK₂.mono_left hK, h⟩
  · rintro K₁ K₂ ⟨N₁, hN₁, hK₁, C₁, hC₁, h₁⟩ ⟨N₂, hN₂, hK₂, C₂, hC₂, h₂⟩
    refine ⟨N₁ ∪ N₂, hN₁.union hN₂, hK₁.union_union hK₂, C₁ + C₂, by positivity,
      fun r hr z hzs hz hm => ?_⟩
    exact (integral_union_le (he := F.isFrame) (continuous_const.mul (continuous_const.sub
      ((isSmoothFunctionFamily_alphaPath hdir hv hzs).continuous.norm.pow 2)).abs)
        (fun _ => mul_nonneg (by linarith) (abs_nonneg _)) hR).trans
          (add_le_add (h₁ r (by linarith) z hzs hz hm) (h₂ r (by linarith) z hzs hz hm))
  · obtain ⟨N, hN, C, hC, h⟩ := exists_mass_le_page_nhds hf hv hv1 hU hvF hdir hn (hKU p hp) D R
    refine ⟨f.source ∩ f ⁻¹' interior N, mem_nhdsWithin_of_mem_nhds
      ((f.isOpen_inter_preimage isOpen_interior).mem_nhds ⟨hKf hp, mem_interior_iff_mem_nhds.2 hN⟩),
      interior N, isOpen_interior, fun q hq => hq.2, C, hC, fun r hr z hzs hz hm => ?_⟩
    exact (mass_mono hdir hv hzs (hC.le.trans hr) interior_subset le_rfl hR).trans
      (h r hr z hzs hz hm)

end SeibergWitten.HeegaardPlug.PlugField
