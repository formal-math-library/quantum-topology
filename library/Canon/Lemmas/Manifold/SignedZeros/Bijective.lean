/-
The number of zeros of a map on a diffeomorphic manifold.
-/
import Canon.Lemmas.Manifold.SignedZeros.Homotopy

/-!
# Numbers of zeros on diffeomorphic manifolds

Diffeomorphisms that preserve the orientation do not change the number of zeros of a map, counted
with signs.

## Main results

* `SignedZeros.HasZeroNumber.of_comp`: maps composed with a diffeomorphism.
-/

open Filter Set Topology
open scoped ContDiff

noncomputable section

namespace SignedZeros

variable {X X' E : Type*} [TopologicalSpace X] [TopologicalSpace X'] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {κ : X → OpenPartialHomeomorph X E} {κ' : X' → OpenPartialHomeomorph X' E}
  {V : Set X} {V' : Set X'} {Φ : X' → X} {f G : X → E} {n : ℤ} {r : X'}

variable (κ κ' Φ) in
/-- The map `Φ` in the charts at `r` and `Φ r`. -/
def inCharts (r : X') : E → E := κ (Φ r) ∘ Φ ∘ (κ' r).symm

omit [NormedSpace ℝ E] in
/-- A map composed with another one, in charts. -/
theorem comp_comp_symm_eventuallyEq (hκ : Φ r ∈ (κ (Φ r)).source) (hκ' : r ∈ (κ' r).source)
    (hΦ : ContinuousAt Φ r) :
    (G ∘ Φ) ∘ (κ' r).symm =ᶠ[𝓝 (κ' r r)] (G ∘ (κ (Φ r)).symm) ∘ inCharts κ κ' Φ r := by
  filter_upwards [((κ' r).tendsto_symm hκ').eventually
    (hΦ.eventually_mem ((κ (Φ r)).open_source.mem_nhds hκ))] with p hp
  simp [inCharts, (κ (Φ r)).left_inv hp]

/-- **The number of zeros** of a map that is composed with a diffeomorphism. -/
theorem HasZeroNumber.of_comp (h : HasZeroNumber κ' V' (f ∘ Φ) n) (hκ : IsOrientedAtlas κ)
    (hκ' : IsOrientedAtlas κ') (hΦ : BijOn Φ V' V) (hn : ∀ r ∈ V', map Φ (𝓝 r) = 𝓝 (Φ r))
    (hd : ∀ r ∈ V', ContDiffAt ℝ ∞ (inCharts κ κ' Φ r) (κ' r r) ∧
      0 < (fderiv ℝ (inCharts κ κ' Φ r) (κ' r r)).det) : HasZeroNumber κ V f n := by
  obtain ⟨K, ε, hK, hKV, hz, hε, hK'⟩ := h
  have hc (r : X') (hr : r ∈ V') : ContinuousAt Φ r := (hn r hr).le
  have hp (r : X') : inCharts κ κ' Φ r (κ' r r) = κ (Φ r) (Φ r) := by
    simp [inCharts, (κ' r).left_inv (hκ'.mem_source r)]
  have he (G : X → E) (r : X') (hr : r ∈ V') := comp_comp_symm_eventuallyEq (G := G)
    (hκ.mem_source (Φ r)) (hκ'.mem_source r) (hc r hr)
  have hs (G : X → E) (r : X') (hr : r ∈ V') (hG : SmoothAt κ G (Φ r)) :
      SmoothAt κ' (G ∘ Φ) r ∧ jacobianSign κ' (G ∘ Φ) r = jacobianSign κ G (Φ r) := by
    have h1 : ContDiffAt ℝ ∞ (G ∘ (κ (Φ r)).symm) (inCharts κ κ' Φ r (κ' r r)) := by rwa [hp]
    refine ⟨(h1.comp _ (hd r hr).1).congr_of_eventuallyEq (he G r hr), ?_⟩
    rw [jacobianSign, (he G r hr).fderiv_eq, fderiv_comp _ (h1.differentiableAt (by simp))
      ((hd r hr).1.differentiableAt (by simp)), hp, jacobianSign]
    refine (congrArg (fun x : ℝ => (SignType.sign x : ℤ)) (map_mul LinearMap.det _ _)).trans ?_
    rw [sign_mul, sign_pos (hd r hr).2, mul_one]
  refine ⟨Φ '' K, ε, hK.image_of_continuousOn fun r hr => (hc r (hKV hr)).continuousWithinAt,
    (image_mono hKV).trans hΦ.mapsTo.image_subset, fun x hx h0 => ?_, hε, fun G hG hGr hGf => ?_⟩
  · obtain ⟨r, hr, rfl⟩ := hΦ.surjOn hx
    rw [mem_interior_iff_mem_nhds, ← hn r hr]
    exact image_mem_map (mem_interior_iff_mem_nhds.1 (hz r hr h0))
  · have hGK (r : X') (hr : r ∈ K) := hs G r (hKV hr) (hG _ (mem_image_of_mem Φ hr))
    rw [← hK' (G ∘ Φ) (fun r hr => (hGK r hr).1) (fun r hr h0 => ?_) fun r hr =>
      hGf _ (mem_image_of_mem Φ hr)]
    · have h1 : BijOn Φ (K ∩ (G ∘ Φ) ⁻¹' {0}) (Φ '' K ∩ G ⁻¹' {0}) :=
        ⟨fun r hr => ⟨mem_image_of_mem Φ hr.1, hr.2⟩, hΦ.injOn.mono fun r hr => hKV hr.1, by
          rintro _ ⟨⟨r, hr, rfl⟩, h0⟩
          exact ⟨r, ⟨hr, h0⟩, rfl⟩⟩
      exact (finsum_mem_eq_of_bijOn Φ h1 fun r hr => (hGK r hr.1).2).symm
    · rw [(hGK r hr).2]
      exact hGr _ (mem_image_of_mem Φ hr) h0

end SignedZeros
