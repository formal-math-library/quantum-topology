import Canon.Lemmas.Complex.InverseHolomorphic
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# The inverse of a holomorphic homeomorphism of Riemann surfaces is holomorphic

A holomorphic bijection between open subsets of complex manifolds of dimension one whose inverse
is continuous has a holomorphic inverse: this is the statement for plane domains, read in charts.
-/

noncomputable section

namespace RiemannSurfaceInverse

open Set
open scoped Manifold Topology

variable {M N : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
  [TopologicalSpace N] [ChartedSpace ℂ N] [IsManifold 𝓘(ℂ) 1 N]

/-- A holomorphic bijection `Φ` of an open set `U` of a complex manifold of dimension one onto an
open set `V` of another whose inverse `Ψ` is continuous on `V` has a holomorphic inverse. -/
theorem mdifferentiableOn_of_bijOn_of_invOn {U : Set M} {V : Set N} {Φ : M → N} {Ψ : N → M}
    (hU : IsOpen U) (hV : IsOpen V) (hΦ : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Φ U) (hb : BijOn Φ U V)
    (hinv : InvOn Ψ Φ U V) (hΨ : ContinuousOn Ψ V) : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Ψ V := by
  intro y hy
  -- the part `W` of `V` around `y` where the charts at `y` and at `Ψ y` can be used
  have hW : IsOpen ((V ∩ Ψ ⁻¹' (chartAt ℂ (Ψ y)).source) ∩ (chartAt ℂ y).source) :=
    (hΨ.isOpen_inter_preimage hV (chartAt ℂ (Ψ y)).open_source).inter (chartAt ℂ y).open_source
  set W := (V ∩ Ψ ⁻¹' (chartAt ℂ (Ψ y)).source) ∩ (chartAt ℂ y).source with hWdef
  have hyW : y ∈ W := ⟨⟨hy, mem_chart_source ℂ (Ψ y)⟩, mem_chart_source ℂ y⟩
  have hWV : W ⊆ V := fun x hx => hx.1.1
  have hWφ : W ⊆ (chartAt ℂ y).source := fun x hx => hx.2
  have hWψ : MapsTo Ψ W (chartAt ℂ (Ψ y)).source := fun x hx => hx.1.2
  have hΨU : MapsTo Ψ W U := fun w hw => by
    obtain ⟨x, hx, rfl⟩ := hb.surjOn (hWV hw)
    rw [hinv.1 hx]
    exact hx
  have hΦΨ : ∀ w ∈ W, Φ (Ψ w) = w := fun w hw => hinv.2 (hWV hw)
  -- the image `A` of `W` in `U` is open
  have hA : Ψ '' W = U ∩ Φ ⁻¹' W := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨hΨU hw, by rw [mem_preimage, hΦΨ w hw]; exact hw⟩
    · rintro ⟨hxU, hxW⟩
      exact ⟨Φ x, hxW, hinv.1 hxU⟩
  have hAopen : IsOpen (Ψ '' W) := by
    rw [hA]
    exact hΦ.continuousOn.isOpen_inter_preimage hU hW
  have hAU : Ψ '' W ⊆ U := by
    rw [hA]
    exact inter_subset_left
  have hAψ : Ψ '' W ⊆ (chartAt ℂ (Ψ y)).source := by
    rintro _ ⟨w, hw, rfl⟩
    exact hWψ hw
  have hAφ : MapsTo Φ (Ψ '' W) (chartAt ℂ y).source := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hΦΨ w hw]
    exact hWφ hw
  -- `Φ` and `Ψ` read in the charts
  have hf := (mdifferentiableOn_iff_of_mem_maximalAtlas' (IsManifold.chart_mem_maximalAtlas (Ψ y))
    (IsManifold.chart_mem_maximalAtlas y) hAψ hAφ).1 (hΦ.mono hAU)
  simp only [mfld_simps] at hf
  have hU' : IsOpen (chartAt ℂ (Ψ y) '' (Ψ '' W)) :=
    (chartAt ℂ (Ψ y)).isOpen_image_of_subset_source hAopen hAψ
  have hV' : IsOpen (chartAt ℂ y '' W) := (chartAt ℂ y).isOpen_image_of_subset_source hW hWφ
  have hvalf : ∀ w ∈ W, (chartAt ℂ y ∘ Φ ∘ (chartAt ℂ (Ψ y)).symm) (chartAt ℂ (Ψ y) (Ψ w)) =
      chartAt ℂ y w := fun w hw => by
    simp only [Function.comp_apply, (chartAt ℂ (Ψ y)).left_inv (hWψ hw), hΦΨ w hw]
  have hvalg : ∀ w ∈ W, (chartAt ℂ (Ψ y) ∘ Ψ ∘ (chartAt ℂ y).symm) (chartAt ℂ y w) =
      chartAt ℂ (Ψ y) (Ψ w) := fun w hw => by
    simp only [Function.comp_apply, (chartAt ℂ y).left_inv (hWφ hw)]
  have hmapf : MapsTo (chartAt ℂ y ∘ Φ ∘ (chartAt ℂ (Ψ y)).symm) (chartAt ℂ (Ψ y) '' (Ψ '' W))
      (chartAt ℂ y '' W) := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rw [hvalf w hw]
    exact mem_image_of_mem _ hw
  have hmapg : MapsTo (chartAt ℂ (Ψ y) ∘ Ψ ∘ (chartAt ℂ y).symm) (chartAt ℂ y '' W)
      (chartAt ℂ (Ψ y) '' (Ψ '' W)) := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hvalg w hw]
    exact mem_image_of_mem _ (mem_image_of_mem _ hw)
  have hinv' : InvOn (chartAt ℂ (Ψ y) ∘ Ψ ∘ (chartAt ℂ y).symm)
      (chartAt ℂ y ∘ Φ ∘ (chartAt ℂ (Ψ y)).symm) (chartAt ℂ (Ψ y) '' (Ψ '' W))
      (chartAt ℂ y '' W) := by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rw [hvalf w hw, hvalg w hw]
    · rintro _ ⟨w, hw, rfl⟩
      rw [hvalg w hw, hvalf w hw]
  have hcont : ContinuousOn (chartAt ℂ (Ψ y) ∘ Ψ ∘ (chartAt ℂ y).symm) (chartAt ℂ y '' W) := by
    have h1 : ContinuousOn (chartAt ℂ y).symm (chartAt ℂ y '' W) :=
      (chartAt ℂ y).continuousOn_symm.mono (image_subset_iff.2 fun w hw =>
        (chartAt ℂ y).map_source (hWφ hw))
    have h2 : MapsTo (chartAt ℂ y).symm (chartAt ℂ y '' W) W := by
      rintro _ ⟨w, hw, rfl⟩
      rw [(chartAt ℂ y).left_inv (hWφ hw)]
      exact hw
    exact ((chartAt ℂ (Ψ y)).continuousOn.comp (hΨ.mono hWV) hWψ).comp h1 h2
  have hg := Complex.differentiableOn_of_bijOn_of_invOn hU' hV' hf
    (hinv'.bijOn hmapf hmapg) hinv' hcont
  -- back to the manifolds
  have hΨW : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Ψ W :=
    (mdifferentiableOn_iff_of_mem_maximalAtlas' (IsManifold.chart_mem_maximalAtlas y)
      (IsManifold.chart_mem_maximalAtlas (Ψ y)) hWφ hWψ).2 (by simpa only [mfld_simps] using hg)
  exact ((hΨW y hyW).mdifferentiableAt (hW.mem_nhds hyW)).mdifferentiableWithinAt

end RiemannSurfaceInverse
