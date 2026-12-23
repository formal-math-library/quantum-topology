/-
Juxtapositions of ribbon diagrams without coupons and tensor products of their framed tangles.
-/
import Canon.Lemmas.RibbonGraph.TangleBridge.Ends
import Canon.Lemmas.RibbonGraph.Juxtaposition
import Canon.Lemmas.Tangle.FramedTensorIsotopy
import Canon.Lemmas.Tangle.FramedXShear
import Canon.Lemmas.Tangle.ProductFreeIsotopy
import Canon.RibbonGraph.Monoidal

/-!
# Diagrams without coupons as framed tangles: juxtapositions

The tangles of the juxtaposition of two ribbon diagrams without coupons between centred
boundaries are the tensor products of the tangles of the two diagrams, after a rescaling of the
box of width `2`; so the class of the juxtaposition is a tensor product of the classes of the
two diagrams.

* `RibbonGraphB.Diagram.IsTensor.isTensor_tangleClass`: the class of a juxtaposition is a tensor
  product.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

namespace Diagram

/-- The rescaling of the box of width `2` onto the box of width `1`, with its derivative. -/
def halveWidth (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  ((1 / 2 * q.1.1, q.1.2.1, q.1.2.2), (1 / 2 * q.2.1, q.2.2.1, q.2.2.2))

/-- The rule by which a rescaling of a framed tangle moves points and vectors, for the
rescaling of the box of width `2` onto the box of width `1`. -/
theorem rescale_rule_eq_halveWidth :
    (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
      (((fun x : ℝ => 1 / 2 * x) q.1.1, q.1.2.1, (fun z : ℝ => z) q.1.2.2),
        (deriv (fun x : ℝ => 1 / 2 * x) q.1.1 * q.2.1, q.2.2.1,
          deriv (fun z : ℝ => z) q.1.2.2 * q.2.2.2))) = halveWidth := by
  funext q
  have h1 : deriv (fun z : ℝ => z) q.1.2.2 = 1 := deriv_id _
  have h2 : deriv (fun x : ℝ => 1 / 2 * x) q.1.1 = 1 / 2 := by
    simp
  rw [h1, h2, one_mul]
  rfl

/-- Halving the width of the box carries a rotated point and vector to the rotated images of
the point and the vector under the retraction of the cube onto its half `y < 1 / 2`. -/
theorem halveWidth_toBox (p v : ℝ × ℝ × ℝ) :
    halveWidth (toBox p, toBoxL v) =
      (toBox (Block.tube (fun _ => Block.lHalf) p), toBoxL (Block.lHalf.linTube v)) := by
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp only [halveWidth, toBox, toBoxL_apply, Block.tube, Block.lHalf, Block.app_rect,
      Block.linTube_apply, Block.lin_rect] <;> ring

/-- Halving the width of the box carries a rotated point moved to the right by `1`, and a
rotated vector, to the rotated images of the point and the vector under the retraction of the
cube onto its half `y > 1 / 2`. -/
theorem halveWidth_toBox_add (p v : ℝ × ℝ × ℝ) :
    halveWidth (toBox p + (1, 0, 0), toBoxL v) =
      (toBox (Block.tube (fun _ => Block.rHalf) p), toBoxL (Block.rHalf.linTube v)) := by
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    simp only [halveWidth, toBox, toBoxL_apply, Block.tube, Block.rHalf, Block.app_rect,
      Block.linTube_apply, Block.lin_rect, Prod.mk_add_mk, add_zero] <;> ring

variable {A B A' B' : Boundary C}

/-- The ribbons of a juxtaposition: the figure of the first diagram retracted into the half
`y < 1 / 2` of the cube and the figure of the second retracted into the half `y > 1 / 2`. -/
theorem IsTensor.figure_fst {F : Diagram A B} {G : Diagram A' B'}
    {H : Diagram (A.tensor A') (B.tensor B')} (hT : F.IsTensor G H) :
    H.figure.1 =
      (fun z => (Block.tube (fun _ => Block.lHalf) z.1, Block.lHalf.linTube z.2.1,
        Block.lHalf.linTube z.2.2.1, z.2.2.2)) '' F.figure.1 ∪
      (fun z => (Block.tube (fun _ => Block.rHalf) z.1, Block.rHalf.linTube z.2.1,
        Block.rHalf.linTube z.2.2.1, z.2.2.2)) '' G.figure.1 := by
  rw [hT]
  show (F.figure.map _).1 ∪ (G.figure.map _).1 = _
  simp only [Figure.map, Block.fderiv_tube_const]

/-- A juxtaposition of two diagrams without coupons has no coupons. -/
theorem IsTensor.coupons_eq_zero {F : Diagram A B} {G : Diagram A' B'}
    {H : Diagram (A.tensor A') (B.tensor B')} (hT : F.IsTensor G H)
    (hF : F.graph.coupons = 0) (hG : G.graph.coupons = 0) : H.graph.coupons = 0 := by
  rw [coupons_eq_zero_iff_figure] at hF hG ⊢
  rw [hT]
  show (F.figure.map _).2 ∪ (G.figure.map _).2 = ∅
  simp only [Figure.map, hF, hG, image_empty, union_empty]

/-- **A tensor product of the tangles of two diagrams is a tangle of their juxtaposition**,
after the rescaling of the box of width `2` onto the box of width `1`: if `T₁` is a tangle of
the diagram `F`, `T₂` a tangle of the diagram `G`, and `U` is `T₁` with `T₂` placed to its
right, then the rescaled `U` is a tangle of every juxtaposition of `F` and `G`. -/
theorem IsTensor.isTangle_rescale {F : Diagram A B} {G : Diagram A' B'}
    {H : Diagram (A.tensor A') (B.tensor B')} (hT : F.IsTensor G H) {a₁ c₁ a₂ c₂ a c : ℕ}
    {T₁ : FramedTangleB a₁ c₁} {T₂ : FramedTangleB a₂ c₂} {U : FramedTangleB a c}
    (h₁ : F.IsTangle T₁) (h₂ : G.IsTangle T₂) (hU : T₁.IsTensor T₂ U) :
    H.IsTangle (U.rescale (fun x => 1 / 2 * x) (fun z => z)
      (FramedTangleB.isIncrDiffeo_const_mul (by norm_num)) TangleB.isIncrDiffeo_id (mul_zero _)
      rfl) := by
  have hfig := hT.figure_fst
  refine ⟨?_, ?_, ?_, ?_⟩
  · show 1 / 2 * U.width = 1
    rw [hU.1.2.2.1, h₁.1, h₂.1]
    norm_num
  · show U.height = 1
    rw [hU.1.2.1, h₁.2.1]
  · show (U.toTangleB.rescale (fun x => 1 / 2 * x) (fun z => z)
      (FramedTangleB.isIncrDiffeo_const_mul (by norm_num)) TangleB.isIncrDiffeo_id (mul_zero _)
      rfl).orientedCarrier = _
    rw [TangleB.orientedCarrier_rescale, rescale_rule_eq_halveWidth, hU.1.2.2.2, h₁.2.2.1,
      h₂.2.2.1, h₁.1, hfig]
    simp only [image_union, image_image]
    congr 1
    · refine image_congr fun z _ => ?_
      rw [← map_neg, halveWidth_toBox, map_neg, map_neg]
    · refine image_congr fun z _ => ?_
      rw [← map_neg, halveWidth_toBox_add, map_neg, map_neg]
  · intro q hq
    rw [FramedTangleB.framing_rescale, rescale_rule_eq_halveWidth, hU.2, h₁.1] at hq
    obtain ⟨q₀, hq₀ | ⟨q₁, hq₁, rfl⟩, rfl⟩ := hq
    · obtain ⟨z, hz, rfl⟩ := h₁.2.2.2 q₀ hq₀
      refine ⟨(Block.tube (fun _ => Block.lHalf) z.1, Block.lHalf.linTube z.2.1,
        Block.lHalf.linTube z.2.2.1, z.2.2.2), ?_, halveWidth_toBox _ _⟩
      rw [hfig]
      exact Or.inl ⟨z, hz, rfl⟩
    · obtain ⟨z, hz, rfl⟩ := h₂.2.2.2 q₁ hq₁
      refine ⟨(Block.tube (fun _ => Block.rHalf) z.1, Block.rHalf.linTube z.2.1,
        Block.rHalf.linTube z.2.2.1, z.2.2.2), ?_, halveWidth_toBox_add _ _⟩
      rw [hfig]
      exact Or.inr ⟨z, hz, rfl⟩

/-- **The class of a juxtaposition is a tensor product.** If the diagram `H` is the
juxtaposition of the diagrams `F` and `G`, all without coupons and between centred boundaries,
then the class of the tangles of `H` is a tensor product of the classes of `F` and of `G`. -/
theorem IsTensor.isTensor_tangleClass {F : Diagram A B} {G : Diagram A' B'}
    {H : Diagram (A.tensor A') (B.tensor B')} (hT : F.IsTensor G H)
    (hF : F.graph.coupons = 0) (hG : G.graph.coupons = 0) (hH : H.graph.coupons = 0)
    (hA : A.IsCentred) (hB : B.IsCentred) (hA' : A'.IsCentred) (hB' : B'.IsCentred) :
    (F.tangleClass hF hA hB).IsTensor (G.tangleClass hG hA' hB')
      (H.tangleClass hH (hA.tensor hA') (hB.tensor hB')) := by
  have h₁ := F.isTangle_tangle hF hA hB
  have h₂ := G.isTangle_tangle hG hA' hB'
  have hU := FramedTangleB.isTensor_tensor (F.tangle hF hA hB) (G.tangle hG hA' hB')
    (h₁.2.1.trans h₂.2.1.symm)
  have hR := hT.isTangle_rescale h₁ h₂ hU
  have hcl : (H.tangleClass hH (hA.tensor hA') (hB.tensor hB')).IsClassOf
      (FramedTangleB.tensor (F.tangle hF hA hB) (G.tangle hG hA' hB')
        (h₁.2.1.trans h₂.2.1.symm)) :=
    (hR.isClassOf hH (hA.tensor hA') (hB.tensor hB')).of_freeEndIsotopic
      (FramedTangleB.isotopic_rescale _ _ _ _ _).symm.freeEndIsotopic
  exact ⟨_, _, _, _, _, _, _, _, _, h₁.isClassOf hF hA hB, h₂.isClassOf hG hA' hB', hcl, hU⟩

end Diagram

end RibbonGraphB

end
