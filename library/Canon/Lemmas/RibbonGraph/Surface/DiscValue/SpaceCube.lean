/-
Substitution in a cube of space.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.PictureValue
import Canon.Lemmas.RibbonGraph.Surface.SkeinPlane

/-!
# Substitution in a cube of space

Diagrams over the square that agree outside the image of the cube under an orientation preserving
embedding into the cube, and consist inside it of parts of equal value, have equal values.  The
conditions are on figures in space.

* `RibbonGraphB.Diagram.presentedVal_eq_of_isSpaceCube`: the statement for an embedded cube.
* `RibbonGraphB.Diagram.presentedVal_eq_of_spaceCube`: the same, with the embedding spelt out.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe w₀ u₀

noncomputable section

namespace RibbonGraphB.Diagram

variable {V : Type u₀} [Category.{w₀} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V] {θ : 𝟭 V ≅ 𝟭 V}

/-- **Replacing the contents of an embedded cube.**  Two diagrams that agree outside the image of
the cube and consist in it of parts of equal values have equal values. -/
theorem presentedVal_eq_of_isSpaceCube (hθ : TensorCat.IsRibbon θ)
    {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : Differentiable ℝ Φ)
    (hcube : IsSurfaceCube openSquareOpens (surfacePt ∘ Φ))
    {A B X Y : Boundary V} (hA : A.IsCentred)
    (hB : B.IsCentred) (hX : X.IsCentred) (hY : Y.IsCentred) (T : Fin 2 → Diagram A B)
    (E : Fin 2 → Diagram X Y)
    (hin : ∀ i, {z | z ∈ (T i).figure.1 ∧ z.1 ∈ Φ '' Icc 0 1} = ((E i).figure.map Φ).1 ∧
      {w | w ∈ (T i).figure.2 ∧ (range w.1 ∩ Φ '' Icc 0 1).Nonempty} =
        ((E i).figure.map Φ).2)
    (hout : ∀ i j, ∀ z ∈ (T i).figure.1, z.1 ∉ Φ '' Icc 0 1 → z ∈ (T j).figure.1)
    (hout' : ∀ i j, ∀ w ∈ (T i).figure.2, Disjoint (range w.1) (Φ '' Icc 0 1) →
      w ∈ (T j).figure.2)
    (hE : (E 0).presentedVal hθ hX hY = (E 1).presentedVal hθ hX hY) :
    (T 0).presentedVal hθ hA hB = (T 1).presentedVal hθ hA hB := by
  have hd : ∀ x w, spaceDeriv (M := ℝ × ℝ) (surfacePt ∘ Φ) x w = fderiv ℝ Φ x w := fun x w =>
    spaceDeriv_plane (hΦ x) w
  refine Diagram.presentedVal_eq_of_isCubePicture hθ hA hB hX hY T E
    ⟨hcube, fun i => ?_, fun i j => ?_⟩ hE
  · have e : (E i).figure.push (M := ℝ × ℝ) (surfacePt ∘ Φ) =
        ((E i).figure.map Φ).toSurface := by
      refine Prod.ext ?_ ?_
      · simp only [Figure.push, Figure.toSurface, Figure.map, image_image, hd]
        rfl
      · simp only [Figure.push, Figure.toSurface, Figure.map, image_image]
        rfl
    rw [e, Diagram.figure_toSurface, image_comp]
    refine Prod.ext ?_ ?_
    · simp only [SurfaceFigure.inside, Figure.toSurface, ← (hin i).1]
      ext z
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hK⟩
        exact ⟨z, ⟨hz, surfacePt_injective.mem_set_image.1 hK⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hK⟩, rfl⟩
        exact ⟨⟨z, hz, rfl⟩, mem_image_of_mem _ hK⟩
    · simp only [SurfaceFigure.inside, Figure.toSurface, ← (hin i).2]
      ext w
      constructor
      · rintro ⟨⟨w, hw, rfl⟩, _, ⟨q, rfl⟩, hK⟩
        exact ⟨w, ⟨hw, _, ⟨q, rfl⟩, surfacePt_injective.mem_set_image.1 hK⟩, rfl⟩
      · rintro ⟨w, ⟨hw, _, ⟨q, rfl⟩, hK⟩, rfl⟩
        exact ⟨⟨w, hw, rfl⟩, _, ⟨q, rfl⟩, mem_image_of_mem _ hK⟩
  · have key : ∀ a b, ((T a).toSurface.figure.outside ((surfacePt ∘ Φ) '' Icc 0 1)).1 ⊆
          ((T b).toSurface.figure.outside ((surfacePt ∘ Φ) '' Icc 0 1)).1 ∧
        ((T a).toSurface.figure.outside ((surfacePt ∘ Φ) '' Icc 0 1)).2 ⊆
          ((T b).toSurface.figure.outside ((surfacePt ∘ Φ) '' Icc 0 1)).2 := by
      intro a b
      simp only [Diagram.figure_toSurface, SurfaceFigure.outside, Figure.toSurface, image_comp]
      refine ⟨?_, ?_⟩
      · rintro _ ⟨⟨z, hz, rfl⟩, hK⟩
        exact ⟨⟨z, hout a b z hz fun h => hK (mem_image_of_mem _ h), rfl⟩, hK⟩
      · rintro _ ⟨⟨w, hw, rfl⟩, hK⟩
        refine ⟨⟨w, hout' a b w hw (disjoint_left.2 ?_), rfl⟩, hK⟩
        rintro _ ⟨q, rfl⟩ h
        exact disjoint_left.1 hK (mem_range_self q) (mem_image_of_mem _ h)
    exact Prod.ext ((key i j).1.antisymm (key j i).1) ((key i j).2.antisymm (key j i).2)

/-- **Replacing the contents of a cube of space.**  Two diagrams that agree outside an embedded
cube and consist in it of parts of equal values have equal values. -/
theorem presentedVal_eq_of_spaceCube (hθ : TensorCat.IsRibbon θ)
    {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hinj : InjOn Φ (Icc 0 1))
    (hmem : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      ((Φ x).1, (Φ x).2.1) ∈ openSquare ∧ (Φ x).2.2 ∈ Icc (0 : ℝ) 1)
    (hdet : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      0 < det3 (fderiv ℝ Φ x (1, 0, 0)) (fderiv ℝ Φ x (0, 1, 0)) (fderiv ℝ Φ x (0, 0, 1)))
    {A B X Y : Boundary V} (hA : A.IsCentred)
    (hB : B.IsCentred) (hX : X.IsCentred) (hY : Y.IsCentred) (T : Fin 2 → Diagram A B)
    (E : Fin 2 → Diagram X Y)
    (hin : ∀ i, {z | z ∈ (T i).figure.1 ∧ z.1 ∈ Φ '' Icc 0 1} = ((E i).figure.map Φ).1 ∧
      {w | w ∈ (T i).figure.2 ∧ (range w.1 ∩ Φ '' Icc 0 1).Nonempty} =
        ((E i).figure.map Φ).2)
    (hout : ∀ i j, ∀ z ∈ (T i).figure.1, z.1 ∉ Φ '' Icc 0 1 → z ∈ (T j).figure.1)
    (hout' : ∀ i j, ∀ w ∈ (T i).figure.2, Disjoint (range w.1) (Φ '' Icc 0 1) →
      w ∈ (T j).figure.2)
    (hE : (E 0).presentedVal hθ hX hY = (E 1).presentedVal hθ hX hY) :
    (T 0).presentedVal hθ hA hB = (T 1).presentedVal hθ hA hB := by
  have hd : ∀ x w, spaceDeriv (M := ℝ × ℝ) (surfacePt ∘ Φ) x w = fderiv ℝ Φ x w := fun x w =>
    spaceDeriv_plane (hΦ.differentiable (by simp) x) w
  exact presentedVal_eq_of_isSpaceCube hθ (hΦ.differentiable (by simp))
    ⟨contMDiff_iff_contDiff.2 (hΦ.fst.prodMk hΦ.snd.fst), hΦ.snd.snd,
      fun x hx y hy h => hinj hx hy (surfacePt_injective h),
      fun x hx => ⟨(hmem x hx).1, (hmem x hx).2, by simpa only [hd] using hdet x hx⟩⟩
    hA hB hX hY T E hin hout hout' hE

end RibbonGraphB.Diagram

end
