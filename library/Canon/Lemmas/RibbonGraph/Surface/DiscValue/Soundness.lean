/-
The soundness of the value of ribbon diagrams for the relations of the skein category of the
square, after Cooke, Excision of skein categories and factorisation homology, Definition 1.8.
-/
import Canon.Lemmas.RibbonGraph.Eval.Drawing.Value
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.AffinePicture
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.BandFigure
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.CubeSqueeze
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.FreeBand
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.LinearCube
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.PlaneColours
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.SlabBand
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.SlabTensor
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.SlabValue

/-!
# The value respects the relations in cubes

A combination of diagrams over the square that vanishes in a cube has vanishing value: the cube
is squeezed to a small affine box, the box and the vertical ribbons beside it are cut out as a
slab, and the value is multiplicative and takes its values of drawings on the part in the box.

* `RibbonGraphB.Diagram.exists_affineBox_picture`: the squeeze to an affine box.
* `RibbonGraphB.Diagram.sum_presentedVal_eq_zero_of_isCubeRelation`: the soundness.
* `RibbonGraphB.SkeinCat.isEquivalence_pointCoupon_of_isRibbon`: the colours are the skein
  category of the plane.
-/

open CategoryTheory MonoidalCategory Set Filter TopologicalSpace
open scoped ContDiff Topology Manifold

universe w v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V] {k : Type w} [CommRing k]
  [Linear k V] [MonoidalLinear k V] {θ : 𝟭 V ≅ 𝟭 V}

/-- **The value respects the relations in cubes**: a combination of diagrams over the square
between centred boundaries that vanishes in a cube has vanishing value. -/
theorem sum_presentedVal_eq_zero_of_isCubeRelation (hθ : TensorCat.IsRibbon θ)
    {A B : Boundary V} (hA : A.IsCentred) (hB : B.IsCentred) {n : ℕ} (c : Fin n → k)
    (T : Fin n → Diagram A B)
    (h : SurfaceDiagram.IsCubeRelation k θ c fun i => (T i).toSurface) :
    ∑ i, c i • (T i).presentedVal hθ hA hB = 0 := by
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₀⟩⟩
  · rw [Finset.univ_eq_empty, Finset.sum_empty]
  obtain ⟨-, ε, X, Y, D, hcube, hpart, hout, hsum⟩ := h
  choose E E' hdef hfig hin using hpart
  obtain ⟨c₀, s, T₁, hs, hT₁, hpic⟩ := exists_affineBox_picture T E ⟨hcube, hin, hout⟩
  obtain ⟨l, u, S₂, hl, hlu, hu, hiso, hpic₂, hfree⟩ := hpic.exists_free_band
    (fun i w hw q => by obtain ⟨d, rfl⟩ := hw; exact (E i).plaque_mem_openCube d q q.2) i₀
    (show c₀.2 < c₀.2 + s / 4 by linarith)
  choose T₂ hT₂ using fun i => Diagram.surfaceEquiv.surjective (S₂ i)
  obtain rfl : S₂ = fun i => (T₂ i).toSurface := funext fun i => (hT₂ i).symm
  obtain ⟨Q, hc₀, hQ, hband⟩ := hpic₂.exists_slab k T₂ E i₀ hs hl hlu hu hfree
  obtain ⟨P, F, s₀, hP, hF, hs₀, htensor⟩ := exists_stackHom_tensor_of_slab k Q hc₀ hQ
  obtain ⟨σ, hσ, A', B', p, q, S, hA', hB', hS, T₃, hT₃, hTS⟩ := hband s₀ hs₀
  obtain ⟨H, a, b, hH, hSH⟩ := htensor σ hσ E S hA' hB' hS
  have hev := isCentredEvaluation_presentedVal hθ
  have hval : ∀ i, (T i).presentedVal hθ hA hB = (T₃ i).presentedVal hθ hA hB := fun i => by
    rw [(hT₁ i).presentedVal_eq hθ hA hB, ← (hT₃ i).presentedVal_eq hθ hA hB,
      ← hev.evalHom_toHom k hA hB (T₁ i), ← hev.evalHom_toHom k hA hB (T₂ i)]
    refine congrArg _ (congrArg (fun x => Finsupp.single x (1 : k)) (Quot.sound ?_))
    exact isomorphic_of_toSurface (hiso i)
  simp only [hval]
  refine sum_presentedVal_eq_zero_of_slab hθ (RibbonDiagramB.hasValue_presentedVal hθ) hA hB hP c
    T₃ D E E' hdef hfig hF H hH (RibbonCat.stackHom k p a) (RibbonCat.stackHom k b q)
    (fun i => ?_) hsum
  rw [hTS i, hSH i]
  simp only [RibbonCat.stackHom_assoc]

end RibbonGraphB.Diagram

namespace RibbonGraphB.SkeinCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Colours are the skein category of the plane**: points and coupons identify a ribbon
category with the skein category of the plane in its colours. -/
theorem isEquivalence_pointCoupon_of_isRibbon (hθ : TensorCat.IsRibbon θ) :
    (pointCoupon k θ hθ).IsEquivalence :=
  isEquivalence_pointCoupon_of_sound k hθ fun c _ _ hA hB T h =>
    Diagram.sum_presentedVal_eq_zero_of_isCubeRelation hθ hA hB c T h

end RibbonGraphB.SkeinCat

end
