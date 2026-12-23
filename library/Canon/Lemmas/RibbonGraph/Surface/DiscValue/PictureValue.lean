/-
The value of diagrams over the square is determined by the values of their parts in a cube.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedEvaluation
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.AffinePicture
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.FreeBand
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.SlabBand
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.SlabTensor
import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Substitution in a cube

Diagrams over the square that agree outside an embedded cube and consist inside it of parts
between centred boundaries are valued through these parts, linearly: a combination of them
vanishes as soon as the same combination of the values of the parts does. The parts need not be
drawings of expressions in elementary graphs, as in
`RibbonGraphB.Diagram.sum_presentedVal_eq_zero_of_isCubeRelation`.

* `RibbonGraphB.Diagram.exists_presentedVal_eq_of_isCubePicture`: the values through the parts.
* `RibbonGraphB.Diagram.sum_presentedVal_eq_zero_of_isCubePicture`: the statement for
  combinations.
* `RibbonGraphB.Diagram.presentedVal_eq_of_isCubePicture`: parts of equal value give diagrams of
  equal value.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace
open scoped ContDiff

universe w v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V] {k : Type w} [CommRing k]
  [Linear k V] [MonoidalLinear k V] {θ : 𝟭 V ≅ 𝟭 V}

open Boundary in
omit [Linear k V] [MonoidalLinear k V] in
/-- **The values of a picture in a cube.** If the diagrams `T i` over the square agree outside
the image of a cube and consist inside it of the parts `E i`, then their values are the values of
the parts, whiskered by one object, between two fixed morphisms. -/
theorem exists_presentedVal_eq_of_isCubePicture (hθ : TensorCat.IsRibbon θ)
    {A B X Y : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred) (hX : X.IsCentred)
    (hY : Y.IsCentred) {n : ℕ} (i₀ : Fin n) (T : Fin n → Diagram A B) (E : Fin n → Diagram X Y)
    {ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ}
    (h : SurfaceDiagram.IsCubePicture ε (fun i => (E i).figure) fun i => (T i).toSurface) :
    ∃ (W : V) (a : A.evalObj ⟶ W ⊗ X.evalObj) (b : W ⊗ Y.evalObj ⟶ B.evalObj), ∀ i,
      (T i).presentedVal hθ hA hB = a ≫ W ◁ (E i).presentedVal hθ hX hY ≫ b := by
  have : MonoidalLinear ℤ V :=
    ⟨fun X _ _ r f => (tensorLeft X).map_zsmul, fun r _ _ f X => (tensorRight X).map_zsmul⟩
  obtain ⟨c₀, s, T₁, hs, hT₁, hpic⟩ := exists_affineBox_picture T E h
  obtain ⟨l, u, S₂, hl, hlu, hu, hiso, hpic₂, hfree⟩ := hpic.exists_free_band
    (fun i w hw q => by obtain ⟨d, rfl⟩ := hw; exact (E i).plaque_mem_openCube d q q.2) i₀
    (show c₀.2 < c₀.2 + s / 4 by linarith)
  choose T₂ hT₂ using fun i => Diagram.surfaceEquiv.surjective (S₂ i)
  obtain rfl : S₂ = fun i => (T₂ i).toSurface := funext fun i => (hT₂ i).symm
  obtain ⟨Q, hc₀, hQ, hband⟩ := hpic₂.exists_slab ℤ T₂ E i₀ hs hl hlu hu hfree
  obtain ⟨P, F, s₀, hP, hF, hs₀, htensor⟩ := exists_stackHom_tensor_of_slab ℤ Q hc₀ hQ
  obtain ⟨σ, hσ, A', B', p, q, S, hA', hB', hS, T₃, hT₃, hTS⟩ := hband s₀ hs₀
  obtain ⟨H, a, b, hH, hSH⟩ := htensor σ hσ E S hA' hB' hS
  have hev := isCentredEvaluation_presentedVal hθ
  refine ⟨P.evalObj, hev.evalHom ℤ hA (hP.tensor hX) (RibbonCat.stackHom ℤ p a) ≫
      (evalObjTensor P X).inv, (evalObjTensor P Y).hom ≫
        hev.evalHom ℤ (hP.tensor hY) hB (RibbonCat.stackHom ℤ b q), fun i => ?_⟩
  have h₁ : (T i).presentedVal hθ hA hB = (T₃ i).presentedVal hθ hA hB := by
    rw [(hT₁ i).presentedVal_eq hθ hA hB, ← (hT₃ i).presentedVal_eq hθ hA hB,
      ← hev.evalHom_toHom ℤ hA hB (T₁ i), ← hev.evalHom_toHom ℤ hA hB (T₂ i)]
    refine congrArg _ (congrArg (fun x => Finsupp.single x (1 : ℤ)) (Quot.sound ?_))
    exact isomorphic_of_toSurface (hiso i)
  have h₂ : (T₃ i).toHom ℤ = RibbonCat.stackHom ℤ (RibbonCat.stackHom ℤ p a)
      (RibbonCat.stackHom ℤ ((H i).toHom ℤ) (RibbonCat.stackHom ℤ b q)) := by
    rw [hTS i, hSH i]
    simp only [RibbonCat.stackHom_assoc]
  rw [h₁, ← hev.evalHom_toHom ℤ hA hB (T₃ i), h₂,
    hev.evalHom_stackHom ℤ hA (hP.tensor hX) hB, hev.evalHom_stackHom ℤ (hP.tensor hX)
      (hP.tensor hY) hB, hev.evalHom_toHom,
    hev.tensorLeft hP hX hY (hP.tensor hX) (hP.tensor hY) hF (hH i)]
  simp only [Category.assoc]

/-- **Substitution in a cube.** Let the diagrams `T i` over the square agree outside the image of
a cube and consist inside it of the parts `E i` between centred boundaries.  If a combination of
the values of the parts vanishes, so does that of the values of the diagrams. -/
theorem sum_presentedVal_eq_zero_of_isCubePicture (hθ : TensorCat.IsRibbon θ)
    {A B X Y : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred) (hX : X.IsCentred)
    (hY : Y.IsCentred) {n : ℕ} (c : Fin n → k) (T : Fin n → Diagram A B)
    (E : Fin n → Diagram X Y) {ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ}
    (h : SurfaceDiagram.IsCubePicture ε (fun i => (E i).figure) fun i => (T i).toSurface)
    (hsum : ∑ i, c i • (E i).presentedVal hθ hX hY = 0) :
    ∑ i, c i • (T i).presentedVal hθ hA hB = 0 := by
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₀⟩⟩
  · rw [Finset.univ_eq_empty, Finset.sum_empty]
  obtain ⟨W, a, b, key⟩ := exists_presentedVal_eq_of_isCubePicture hθ hA hB hX hY i₀ T E h
  let φ : (X.evalObj ⟶ Y.evalObj) →ₗ[k] (A.evalObj ⟶ B.evalObj) :=
    { toFun := fun g => a ≫ W ◁ g ≫ b
      map_add' := fun g g' => by simp
      map_smul' := fun r g => by simp }
  calc ∑ i, c i • (T i).presentedVal hθ hA hB
        = φ (∑ i, c i • (E i).presentedVal hθ hX hY) := by
          simp only [map_sum, map_smul, key]
          rfl
    _ = 0 := by rw [hsum, map_zero]

/-- **Replacing a part by one of the same value.** Two diagrams over the square that agree
outside a cube and have inside it parts of equal value have equal values. -/
theorem presentedVal_eq_of_isCubePicture (hθ : TensorCat.IsRibbon θ) {A B X Y : Boundary V}
    (hA : A.IsCentred) (hB : B.IsCentred) (hX : X.IsCentred) (hY : Y.IsCentred)
    (T : Fin 2 → Diagram A B) (E : Fin 2 → Diagram X Y) {ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ}
    (h : SurfaceDiagram.IsCubePicture ε (fun i => (E i).figure) fun i => (T i).toSurface)
    (hE : (E 0).presentedVal hθ hX hY = (E 1).presentedVal hθ hX hY) :
    (T 0).presentedVal hθ hA hB = (T 1).presentedVal hθ hA hB := by
  have : MonoidalLinear ℤ V :=
    ⟨fun X _ _ r f => (tensorLeft X).map_zsmul, fun r _ _ f X => (tensorRight X).map_zsmul⟩
  have h0 := sum_presentedVal_eq_zero_of_isCubePicture (k := ℤ) hθ hA hB hX hY ![1, -1] T E h
    (by simp [Fin.sum_univ_two, hE])
  simpa [Fin.sum_univ_two, add_neg_eq_zero] using h0

end RibbonGraphB.Diagram

end
