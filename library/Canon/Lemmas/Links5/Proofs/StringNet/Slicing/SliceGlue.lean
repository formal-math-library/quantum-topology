/-
The value of a picture with a slice below it.
-/
import Canon.Lemmas.FurtherTheorems.AnnularNets.Heights
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.LegKeys

/-!
# A slice below a picture

A graph all of whose legs leave the square through the bottom has as value a morphism from the unit
to the product of their line. When the lower half of the square is a slice, the value is that of
the upper half, followed by the morphism of the slice.

## Main definitions and results

* `Links5.StringNet.IsBottomValue`: the value on the bottom.
* `Links5.StringNet.IsBottomValue.slice`: a slice below a picture.
-/

open CategoryTheory MonoidalCategory Autonomous Set
open scoped Manifold

namespace Links5.StringNet

open BordismPresentation.StringNet BordismPresentation.StringNets FurtherTheorems.AnnularNets

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {S : Type s}

/-- All legs of the graph in the square are on the bottom, and it has the value `c`. -/
def IsBottomValue (G : GraphData C S) (h : ℂ → S) (L : List (C × Bool)) (c : 𝟙_ C ⟶ lineObj L) :
    Prop :=
  IsSquareValue G h L [] [] [] (c ≫ castLine (by simp))

/-- The value of a slice whose event is the morphism `F` from the line above to the line below. -/
def sliceValue {T B : List (C × Bool)} (F : lineObj T ⟶ lineObj B) :
    𝟙_ C ⟶ lineObj (B ++ ([] ++ (oppositeLine T ++ []))) :=
  (linePairing.cup (oppositeLine T) ≫ castLine (show revFlip opposite (oppositeLine T) ++
      oppositeLine T = T ++ ([] ++ (oppositeLine T ++ [])) by
    simp [revFlip, Function.comp_def, opposite_opposite])) ≫
    inWord (o := lineLetter) [] ([] ++ (oppositeLine T ++ [])) rfl rfl F

/-- The value of a slice whose event is a morphism between the lines `l` and `r`. -/
theorem sliceValue_inWord {l r X Z T B : List (C × Bool)} (hT : T = l ++ (X ++ r))
    (hB : B = l ++ (Z ++ r)) (f : lineObj X ⟶ lineObj Z) {L : List (C × Bool)}
    (e₁ : revFlip opposite (revFlip opposite T) ++ revFlip opposite T =
      l ++ (X ++ (r ++ revFlip opposite T)))
    (e₂ : L = l ++ (Z ++ (r ++ revFlip opposite T))) :
    HEq (sliceValue (inWord (o := lineLetter) l r hT hB f))
      (linePairing.cup (revFlip opposite T) ≫
        inWord (o := lineLetter) l (r ++ revFlip opposite T) e₁ e₂ f) := by
  rw [sliceValue, castLine_eq, Category.assoc, castIso_comp_inWord, inWord_nest]
  have eL : L = B ++ ([] ++ (oppositeLine T ++ [])) := by
    rw [e₂, hB]
    simp [revFlip]
  have eW : r ++ revFlip opposite T = r ++ ([] ++ (oppositeLine T ++ [])) := by simp [revFlip]
  subst eL
  refine heq_of_eq (congrArg (linePairing.cup (revFlip opposite T) ≫ ·) ?_)
  exact eq_of_heq (inWord_heq _ _ rfl rfl rfl eW.symm _ _ _ _ f)

omit [PivotalCategoryB C] in
/-- A value followed by a morphism on all its legs. -/
theorem comp_inWord_whole_heq {T B W L : List (C × Bool)} (hW : W = []) {x : 𝟙_ C ⟶ lineObj L}
    {c : 𝟙_ C ⟶ lineObj T} (hx : HEq x c) (F : lineObj T ⟶ lineObj B) (h : L = [] ++ (T ++ W))
    {M : List (C × Bool)} (h' : M = [] ++ (B ++ W)) :
    HEq (x ≫ inWord (o := lineLetter) [] W h h' F) (c ≫ F) := by
  subst hW
  obtain rfl : L = T := by simpa using h
  obtain rfl : M = B := by simpa using h'
  obtain rfl := eq_of_heq hx
  rw [inWord_whole]
  simp

variable [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S} {U U' : Set S} {h : ℂ → S}

/-- **A slice below a picture.** -/
theorem IsBottomValue.slice (G : ColouredGraph C σ U') (hd : IsEmbeddedDisc σ U h)
    {T B : List (C × Bool)} {F : lineObj T ⟶ lineObj B} {c : 𝟙_ C ⟶ lineObj T}
    (H₁ : IsSquareValue G.toGraphData (h ∘ stretchIm (1 / 2) 0) B [] (oppositeLine T) []
      (sliceValue F))
    (H₂ : IsBottomValue G.toGraphData (h ∘ stretchIm (1 / 2) (1 / 2)) T c) :
    IsBottomValue G.toGraphData h B (c ≫ F) := by
  have hq : IsEmbeddedDisc σ U (h ∘ quarterTurn) := by
    refine isEmbeddedDisc_comp_affine hd quarterTurn (by rw [det_quarterTurn]; norm_num)
      fun z hz => ?_
    rw [quarterTurn_apply]
    exact ⟨⟨sub_nonneg.2 hz.2.2, sub_le_self _ hz.2.1⟩, hz.1⟩
  have e2 : (1 - 1 / 2 : ℝ) = 1 / 2 := by norm_num
  obtain ⟨eX, H⟩ := IsSquareValue.vcomp G hq (y₀ := 1 / 2) (by norm_num) (by norm_num) H₁
    (by rw [e2]; exact H₂)
  refine isSquareValue_congr H rfl rfl rfl rfl ?_
  rw [sliceValue, vGlue_bottom]
  exact (comp_inWord_whole_heq (by simp) ((vGlue_parallel_left _ _ _).trans
    (comp_castLine_heq _ _)) F _ _).trans (comp_castLine_heq _ _).symm

end Links5.StringNet
