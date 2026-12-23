/-
A cube relation in the thickened square, seen in a cube that is affine near one of its points,
for the value of skein relations over the square.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.AffineBox
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.GermMotion
import Canon.Lemmas.RibbonGraph.Surface.Locality.CubePicture

/-!
# Cubes affine at a point

Diagrams over the square pictured in a cube by figures that keep away from one face of it are
pictured by the same figures in a cube that is, near a point by that face, an axis parallel
affine map: a motion supported in the empty part of the cube straightens the germ there.

## Main statements

* `RibbonGraphB.SurfaceDiagram.IsCubePicture.exists_eq_affineBox_near`
-/

open CategoryTheory MonoidalCategory Set Filter TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB.SurfaceDiagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X Y : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C} {n : ℕ} {F : Fin n → Figure C}
  {T : Fin n → SurfaceDiagram openSquareOpens X Y} {ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ}

/-- A map of space, read in the thickened plane, is smooth when it is smooth. -/
theorem contMDiff_spaceConj {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hg : ContDiff ℝ ∞ g) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : (ℝ × ℝ) × ℝ => surfacePt (g (spacePt q))) :=
  ((contMDiff_plane_deformation_iff (H := fun _ q => surfacePt (g (spacePt q)))).2
    (contDiff_surfacePt.comp (hg.comp (contDiff_spacePt.comp contDiff_snd)))).comp
    ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)

/-- **A cube affine at a point.** If the figures in a picture keep further than `η` from the face
`x = 0` of the cube, the diagrams are pictured by them in a cube that is an affine box of size
one near the point `(η / 2, 1 / 2, 1 / 2)`. -/
theorem IsCubePicture.exists_eq_affineBox_near (h : IsCubePicture ε F T) {η : ℝ} (hη : 0 < η)
    (hη1 : η ≤ 1) (hF1 : ∀ i, ∀ z ∈ (F i).1, z.1 ∈ Icc (0 : ℝ × ℝ × ℝ) 1 ∧ η ≤ z.1.1)
    (hF2 : ∀ i, ∀ w ∈ (F i).2, ∀ q, w.1 q ∈ Icc (0 : ℝ × ℝ × ℝ) 1 ∧ η ≤ (w.1 q).1) :
    ∃ (ε' : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ) (c : (ℝ × ℝ) × ℝ), IsCubePicture ε' F T ∧
      ε' =ᶠ[𝓝 (η / 2, 1 / 2, 1 / 2)] affineBox c 1 := by
  set x₀ : ℝ × ℝ × ℝ := (η / 2, 1 / 2, 1 / 2) with hx₀
  have hx₀o : x₀ ∈ openCube := by
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> simp only [hx₀] <;> linarith
  set f : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := spacePt ∘ ε with hfdef
  have hf : ContDiff ℝ ∞ f :=
    contDiff_spacePt.comp ((contMDiff_iff_contDiff.1 h.cube.1).prodMk h.cube.2.1)
  have hfd : ∀ v, fderiv ℝ f x₀ v = spaceDeriv ε x₀ v := fun v =>
    (spaceDeriv_plane (hf.differentiable (by simp) x₀) v).symm
  -- the empty part of the cube
  set Kη : Set ((ℝ × ℝ) × ℝ) := ε '' (Icc (0 : ℝ × ℝ × ℝ) 1 ∩ {x | η ≤ x.1}) with hKη
  set W : Set ((ℝ × ℝ) × ℝ) := ε '' openCube \ Kη with hW
  have hKηc : IsClosed Kη := ((isCompact_Icc.inter_right
    (isClosed_le continuous_const continuous_fst)).image h.cube.contMDiff.continuous).isClosed
  have hmemW : ε x₀ ∈ W := ⟨mem_image_of_mem ε hx₀o, fun ⟨x, ⟨hx, hxη⟩, e⟩ => by
    have e' := h.cube.2.2.1 hx (openCube_subset_Icc hx₀o) e
    have hxη : η ≤ x.1 := hxη
    simp only [e', hx₀] at hxη
    linarith⟩
  have hO : surfacePt ⁻¹' W ∈ 𝓝 (f x₀) :=
    ((h.cube.isOpen_image.sdiff hKηc).preimage contDiff_surfacePt.continuous).mem_nhds hmemW
  let L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
    ((2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  obtain ⟨G, K, hG, hKc, hKO, -, hid, hinj, hdet, hlin⟩ := exists_motion_eq_affine_near hf
    (x₀ := x₀) (by simp only [hfd]; exact (h.cube.2.2.2 _ (openCube_subset_Icc hx₀o)).2.2) L
    (by simp [L, det3]) hO
  set g := G 1 with hgdef
  have hgc : ContDiff ℝ ∞ g := hG.comp (contDiff_const.prodMk contDiff_id)
  set Θ : (ℝ × ℝ) × ℝ → (ℝ × ℝ) × ℝ := fun q => surfacePt (g (spacePt q)) with hΘdef
  have hΘinj : Function.Injective Θ := fun p q e =>
    congrArg surfacePt (hinj 1 (congrArg spacePt e))
  -- the motion keeps the diagrams
  have hfix : ∀ y ∉ W, ∀ᶠ q in 𝓝 y, Θ q = q := fun y hy =>
    eventually_of_mem ((hKc.isClosed.isOpen_compl.preimage
      contDiff_spacePt.continuous).mem_nhds fun hyK => hy (hKO hyK)) fun q hq => by
      show surfacePt (g (spacePt q)) = q
      rw [hgdef, hid 1 _ hq]
      rfl
  have hT1 : ∀ i, ∀ z ∈ (T i).figure.1, z.1 ∉ W := fun i z hz hzW => by
    have hz' : z ∈ ((T i).figure.inside (ε '' Icc 0 1)).1 :=
      ⟨hz, image_mono openCube_subset_Icc hzW.1⟩
    rw [h.inside_eq i] at hz'
    obtain ⟨d, hd, rfl⟩ := hz'
    exact hzW.2 ⟨d.1, hF1 i d hd, rfl⟩
  have hT2 : ∀ i, ∀ w ∈ (T i).figure.2, ∀ q, w.1 q ∉ W := fun i w hw q hqW => by
    have hw' : w ∈ ((T i).figure.inside (ε '' Icc 0 1)).2 :=
      ⟨hw, _, ⟨q, rfl⟩, image_mono openCube_subset_Icc hqW.1⟩
    rw [h.inside_eq i] at hw'
    obtain ⟨v, hv, rfl⟩ := hw'
    exact hqW.2 ⟨v.1 q, hF2 i v hv q, rfl⟩
  have hmap : ∀ i, (T i).figure.mapSpace Θ = (T i).figure := fun i => by
    refine Prod.ext ?_ ?_
    · refine (image_congr fun z hz => ?_).trans (image_id _)
      have e := hfix _ (hT1 i z hz)
      simp only [spaceMapDeriv_of_eventually_eq_id e, e.self_of_nhds, id]
    · refine Eq.trans (image_congr (g := id) fun w hw => ?_) (image_id _)
      exact Prod.ext (funext fun q => (hfix _ (hT2 i w hw q)).self_of_nhds) rfl
  refine ⟨Θ ∘ ε, ((((ε x₀).1.1 - 2 * (x₀.1 - 1 / 2)), (ε x₀).1.2 - (x₀.2.1 - 1 / 2)),
    (ε x₀).2 - (x₀.2.2 - 1 / 2)), h.of_figure ?_ hΘinj (subset_univ _) ?_
      (fun i => by rw [SurfaceFigure.inside_univ, hmap i]), ?_⟩
  · exact (contMDiff_spaceConj hgc).mdifferentiable (by simp)
  · refine h.cube.comp_space (contMDiff_spaceConj hgc) hΘinj.injOn (fun y _ => ?_) fun y hy => ?_
    · obtain ⟨x, rfl⟩ : ∃ x, surfacePt x = y := ⟨spacePt y, rfl⟩
      simp only [Θ, spaceMapDeriv_plane (hgc.differentiable (by simp) x)]
      exact hdet 1 x
    · by_cases hyW : y ∈ W
      · have hw : Θ y ∈ W := by
          by_contra hn
          exact hn ((hΘinj (hfix _ hn).self_of_nhds).symm ▸ hyW)
        have := h.cube.image_subset hw.1
        exact ⟨this.1, Ioo_subset_Icc_self this.2⟩
      · rw [(hfix y hyW).self_of_nhds]
        obtain ⟨x, hx, rfl⟩ := hy
        exact ⟨(h.cube.2.2.2 x hx).1, (h.cube.2.2.2 x hx).2.1⟩
  · filter_upwards [hlin] with x hx
    show surfacePt (g (f x)) = _
    rw [hx]
    ext <;> simp [surfacePt, affineBox, f, spacePt, L] <;> ring

end RibbonGraphB.SurfaceDiagram

end
