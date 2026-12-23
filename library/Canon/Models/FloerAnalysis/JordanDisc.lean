/-
The Riemann map of a closed Jordan domain.
-/
import Canon.Models.Given_fb98a9a5
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# Closed Jordan domains

The planar Riemann mapping and Carathéodory theorems for the image of a convex body under an
injective continuous map into the plane.

## Main results

* `FloerAnalysis.continuousOn_invFunOn`: the inverse on a compact set is continuous.
* `FloerAnalysis.exists_riemann_of_convex`: the closed Jordan domain is the closed disc,
  biholomorphically inside.
-/

open Complex Metric Topology Filter Set

namespace FloerAnalysis

/-- An inverse on the image of a continuous injective map of a compact set is continuous. -/
theorem continuousOn_invFunOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    [Nonempty X] {K : Set X} {f : X → Y} (hK : IsCompact K) (hf : ContinuousOn f K)
    (hi : InjOn f K) : ContinuousOn (Function.invFunOn f K) (f '' K) := by
  refine continuousOn_iff_isClosed.2 fun C hC => ⟨f '' (K ∩ C),
    ((hK.inter_right hC).image_of_continuousOn (hf.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, x, hx, rfl⟩
    exact ⟨⟨x, ⟨hx, by simpa [hi.leftInvOn_invFunOn hx] using hy⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, ⟨hx, hxC⟩, rfl⟩, -⟩
    exact ⟨by simpa [hi.leftInvOn_invFunOn hx] using hxC, x, hx, rfl⟩

/-- **The closed Jordan domain**: the image of a convex body under an injective continuous map
into the plane with open image of its interior is mapped homeomorphically onto the closed unit disc,
biholomorphically inside. -/
theorem exists_riemann_of_convex {K : Set ℂ} (hKc : Convex ℝ K) (hK : IsCompact K)
    (hne : (interior K).Nonempty) {γ : ℂ → ℂ} (hγ : ContinuousOn γ K) (hinj : InjOn γ K)
    (ho : IsOpen (γ '' interior K)) :
    ∃ Ψ Φ : ℂ → ℂ, ContinuousOn Ψ (γ '' K) ∧ ContinuousOn Φ (closedBall 0 1) ∧
      (∀ z ∈ γ '' K, Ψ z ∈ closedBall (0 : ℂ) 1 ∧ Φ (Ψ z) = z) ∧
      (∀ w ∈ closedBall (0 : ℂ) 1, Φ w ∈ γ '' K ∧ Ψ (Φ w) = w) ∧
      (∀ z ∈ γ '' interior K, ‖Ψ z‖ < 1) ∧ (∀ z ∈ γ '' frontier K, ‖Ψ z‖ = 1) ∧
      DifferentiableOn ℂ Ψ (γ '' interior K) ∧ DifferentiableOn ℂ Φ (ball 0 1) := by
  obtain ⟨h, hi, hc, hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hKc hne
    hK.isBounded
  rw [hK.isClosed.closure_eq] at hc
  have hsph : ∀ u : Circle, h.symm u ∈ frontier K := fun u => by
    have : (u : ℂ) ∈ h '' frontier K := by rw [hf]; simp [Circle.norm_coe]
    obtain ⟨x, hx, hxu⟩ := this
    rwa [← hxu, h.symm_apply_apply]
  have hfK : frontier K ⊆ K := hK.isClosed.frontier_subset
  set c : Circle → ℂ := fun u => γ (h.symm u)
  have hcc : Continuous c := hγ.comp_continuous (h.symm.continuous.comp continuous_subtype_val)
    fun u => hfK (hsph u)
  have hci : Function.Injective c := fun u v e =>
    Subtype.ext (h.symm.injective (hinj (hfK (hsph u)) (hfK (hsph v)) e))
  have hrange : range c = γ '' frontier K := by
    ext z
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨_, hsph u, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      have : h x ∈ sphere (0 : ℂ) 1 := hf ▸ mem_image_of_mem h hx
      exact ⟨⟨h x, by simpa [Submonoid.unitSphere] using this⟩, by simp [c]⟩
  obtain ⟨x₀, hx₀⟩ := hne
  set C := γ '' interior K
  have hdisj : ∀ z ∈ C, z ∉ range c := by
    rintro _ ⟨x, hx, rfl⟩ h'
    rw [hrange] at h'
    obtain ⟨y, hy, hxy⟩ := h'
    exact hy.2 (hinj (hfK hy) (interior_subset hx) hxy ▸ hx)
  have ha : γ x₀ ∉ range c := hdisj _ ⟨x₀, hx₀, rfl⟩
  have hCc : IsPreconnected C :=
    hKc.interior.isPreconnected.image _ (hγ.mono interior_subset)
  have hKim : IsCompact (γ '' K) := hK.image_of_continuousOn hγ
  have hsplit : ∀ z ∈ γ '' K, z ∈ C ∪ range c := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxi : x ∈ interior K
    · exact Or.inl ⟨x, hxi, rfl⟩
    · exact Or.inr (hrange ▸ ⟨x, ⟨subset_closure hx, hxi⟩, rfl⟩)
  have hcomp : Given_fb98a9a5.JS.comp c (γ x₀) = C := by
    refine Subset.antisymm (fun z hz => ?_)
      (hCc.subset_connectedComponentIn ⟨x₀, hx₀, rfl⟩ fun z hz => hdisj z hz)
    by_contra hzC
    obtain ⟨v, hv, hv1, hv2⟩ := isPreconnected_connectedComponentIn C (γ '' K)ᶜ ho
      hKim.isClosed.isOpen_compl
      (fun v hv => (em (v ∈ γ '' K)).imp (fun hvK => (hsplit v hvK).resolve_right
        (connectedComponentIn_subset _ _ hv)) id)
      ⟨γ x₀, mem_connectedComponentIn ha, x₀, hx₀, rfl⟩
      ⟨z, hz, fun hzK => hzC ((hsplit z hzK).resolve_right
        (connectedComponentIn_subset _ _ hz))⟩
    exact hv2 (image_mono interior_subset hv1)
  have hbd : Bornology.IsBounded (Given_fb98a9a5.JS.comp c (γ x₀)) := by
    rw [hcomp]; exact hKim.isBounded.subset (image_mono interior_subset)
  obtain ⟨f, ⟨hfd, hfi, hfm, hfa, hfd'⟩, hfim⟩ := Given_fb98a9a5.JS.riemann_map hcc hci ha hbd
  have D : Given_fb98a9a5.JS.RData c (γ x₀) f
      (Function.invFunOn f (Given_fb98a9a5.JS.comp c (γ x₀))) :=
    ⟨hcc, hci, ha, hbd, hfd, hfi, hfim, hfa, hfd', rfl⟩
  set Ψ := Given_fb98a9a5.JS.Ψ c (γ x₀) f
  have hclC : closure (Given_fb98a9a5.JS.comp c (γ x₀)) = γ '' K := by
    rw [D.hcl, hcomp, hrange, ← image_union, ← closure_eq_interior_union_frontier,
      hK.isClosed.closure_eq]
  have hΨc : ContinuousOn Ψ (γ '' K) := hclC ▸ D.hΨc
  have hΨi : InjOn Ψ (γ '' K) := hclC ▸ D.hΨinj
  have hle : ∀ z ∈ γ '' K, Ψ z ∈ closedBall (0 : ℂ) 1 := fun z hz => by
    rw [mem_closedBall_zero_iff]; exact D.hΨle (hclC ▸ hz)
  have hsurj : closedBall (0 : ℂ) 1 ⊆ Ψ '' (γ '' K) := by
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    refine closure_minimal (fun w hw => ?_) (hKim.image_of_continuousOn hΨc).isClosed
    exact ⟨_, hclC ▸ subset_closure (D.hφU hw), by
      rw [show Ψ = Given_fb98a9a5.JS.Ψ c (γ x₀) f from rfl, D.hΨU (D.hφU hw), D.hfφ hw]⟩
  set Φ := Function.invFunOn Ψ (γ '' K)
  have hΦΨ : ∀ z ∈ γ '' K, Φ (Ψ z) = z := fun z hz => hΨi.leftInvOn_invFunOn hz
  have hΨΦ : ∀ w ∈ closedBall (0 : ℂ) 1, Φ w ∈ γ '' K ∧ Ψ (Φ w) = w := fun w hw =>
    ⟨Function.invFunOn_mem (hsurj hw), Function.invFunOn_eq (hsurj hw)⟩
  refine ⟨Ψ, Φ, hΨc, (continuousOn_invFunOn hKim hΨc hΨi).mono hsurj,
    fun z hz => ⟨hle z hz, hΦΨ z hz⟩, hΨΦ, fun z hz => ?_, fun z hz => D.hΨJ (hrange ▸ hz), ?_,
    D.hφdiff.congr fun w hw => ?_⟩
  · rw [show Ψ = Given_fb98a9a5.JS.Ψ c (γ x₀) f from rfl, D.hΨU (hcomp ▸ hz)]
    exact D.hfn (hcomp ▸ hz)
  · exact (hcomp ▸ hfd).congr fun z hz => D.hΨU (hcomp ▸ hz)
  · refine hΨi (hΨΦ w (ball_subset_closedBall hw)).1 (hclC ▸ subset_closure (D.hφU hw)) ?_
    rw [(hΨΦ w (ball_subset_closedBall hw)).2]
    exact ((D.hΨU (D.hφU hw)).trans (D.hfφ hw)).symm

end FloerAnalysis
