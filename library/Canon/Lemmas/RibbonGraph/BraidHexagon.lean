/-
The hexagon identities for the braiding of the category of coloured ribbon diagrams over the
square (Cooke, Excision of skein categories and factorisation homology, Remark 1.7).
-/
import Canon.Lemmas.RibbonGraph.BraidHom
import Canon.Lemmas.RibbonGraph.MonoidalStructure
import Canon.Lemmas.RibbonGraph.TubePoints

/-!
# The hexagon identities for the braiding of ribbon diagrams

The associators, the braidings and their juxtapositions with identities are all morphisms given
by paths of block configurations of the three tensor factors, and the two sides of each hexagon
identity are given by homotopic paths.

## Main results

* `RibbonGraphB.RibbonCat.stackHom_pathHom_concat`: the composite of the morphisms given by two
  paths of block configurations is the morphism given by their concatenation.
* `RibbonGraphB.RibbonCat.hexagon_forward`: the first hexagon identity, for the associators.
* `RibbonGraphB.RibbonCat.hexagon_reverse`: the second hexagon identity, for the inverse
  associators.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable (k : Type w) [CommRing k]

namespace RibbonCat

open Block

/-! ### Composites of morphisms given by paths -/

section Concat

variable {κ : Type} [Fintype κ] {A : κ → Boundary C} {P Q P₁ P₂ P₃ P₄ P₅ P₆ : ℝ → κ → Block}
  {X Y Z X₀ X₁ X₂ X₃ Y₁ Y₂ : Boundary C}

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points at the start of a concatenation of two paths of block configurations. -/
theorem pts_concat_zero (hQ : IsPath Q)
    (hX : X.pts = ⋃ j, Boundary.movePt (P 0 j) '' (A j).pts) :
    X.pts = ⋃ j, Boundary.movePt (concat P Q 0 j) '' (A j).pts := by
  rw [concat_zero P hQ]
  exact hX

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points at the end of a concatenation of two paths of block configurations. -/
theorem pts_concat_one (hP : IsPath P) (hPQ : P 1 = Q 0)
    (hZ : Z.pts = ⋃ j, Boundary.movePt (Q 1 j) '' (A j).pts) :
    Z.pts = ⋃ j, Boundary.movePt (concat P Q 1 j) '' (A j).pts := by
  rw [concat_one hP hPQ]
  exact hZ

/-- The composite of the morphisms given by two paths of block configurations is the morphism
given by their concatenation. -/
theorem stackHom_pathHom_concat (hP : IsPath P) (hQ : IsPath Q) (hPQ : P 1 = Q 0)
    (hX : X.pts = ⋃ j, Boundary.movePt (P 0 j) '' (A j).pts)
    (hY : Y.pts = ⋃ j, Boundary.movePt (P 1 j) '' (A j).pts)
    (hY' : Y.pts = ⋃ j, Boundary.movePt (Q 0 j) '' (A j).pts)
    (hZ : Z.pts = ⋃ j, Boundary.movePt (Q 1 j) '' (A j).pts) :
    stackHom k (pathHom k A hP hX hY) (pathHom k A hQ hY' hZ) =
      pathHom k A (hP.concat hQ hPQ) (pts_concat_zero hQ hX) (pts_concat_one hP hPQ hZ) :=
  stackHom_pathHom k hP hQ _ hPQ (Homotopic.refl _) _ _ _ _ _ _

/-- Two composites of three morphisms given by paths of block configurations over the same
family of objects are equal when the concatenations of the paths are homotopic. -/
theorem stackHom_stackHom_pathHom_eq (hP₁ : IsPath P₁) (hP₂ : IsPath P₂) (hP₃ : IsPath P₃)
    (hP₄ : IsPath P₄) (hP₅ : IsPath P₅) (hP₆ : IsPath P₆) (h₁₂ : P₁ 1 = P₂ 0)
    (h₂₃ : P₂ 1 = P₃ 0) (h₄₅ : P₄ 1 = P₅ 0) (h₅₆ : P₅ 1 = P₆ 0)
    (h : Homotopic (concat P₁ (concat P₂ P₃)) (concat P₄ (concat P₅ P₆)))
    (a₁ : X₀.pts = ⋃ j, Boundary.movePt (P₁ 0 j) '' (A j).pts)
    (b₁ : X₁.pts = ⋃ j, Boundary.movePt (P₁ 1 j) '' (A j).pts)
    (a₂ : X₁.pts = ⋃ j, Boundary.movePt (P₂ 0 j) '' (A j).pts)
    (b₂ : X₂.pts = ⋃ j, Boundary.movePt (P₂ 1 j) '' (A j).pts)
    (a₃ : X₂.pts = ⋃ j, Boundary.movePt (P₃ 0 j) '' (A j).pts)
    (b₃ : X₃.pts = ⋃ j, Boundary.movePt (P₃ 1 j) '' (A j).pts)
    (a₄ : X₀.pts = ⋃ j, Boundary.movePt (P₄ 0 j) '' (A j).pts)
    (b₄ : Y₁.pts = ⋃ j, Boundary.movePt (P₄ 1 j) '' (A j).pts)
    (a₅ : Y₁.pts = ⋃ j, Boundary.movePt (P₅ 0 j) '' (A j).pts)
    (b₅ : Y₂.pts = ⋃ j, Boundary.movePt (P₅ 1 j) '' (A j).pts)
    (a₆ : Y₂.pts = ⋃ j, Boundary.movePt (P₆ 0 j) '' (A j).pts)
    (b₆ : X₃.pts = ⋃ j, Boundary.movePt (P₆ 1 j) '' (A j).pts) :
    stackHom k (pathHom k A hP₁ a₁ b₁)
        (stackHom k (pathHom k A hP₂ a₂ b₂) (pathHom k A hP₃ a₃ b₃)) =
      stackHom k (pathHom k A hP₄ a₄ b₄)
        (stackHom k (pathHom k A hP₅ a₅ b₅) (pathHom k A hP₆ a₆ b₆)) := by
  rw [stackHom_pathHom_concat k hP₂ hP₃ h₂₃, stackHom_pathHom_concat k hP₅ hP₆ h₅₆,
    stackHom_pathHom_concat k hP₁ (hP₂.concat hP₃ h₂₃) (h₁₂.trans (concat_zero P₂ hP₃).symm),
    stackHom_pathHom_concat k hP₄ (hP₅.concat hP₆ h₅₆) (h₄₅.trans (concat_zero P₅ hP₆).symm)]
  exact pathHom_congr k _ _ h _ _ _ _

end Concat

/-! ### The forward hexagon -/

/-- The braiding of `A` with `B ⊗ D` is the morphism given by the path of the three factors
in which `A` crosses through the front half of the square and `B` and `D` cross together
through the back half. -/
theorem exists_pathHom_hexagon_forward₂ (A B D : Boundary C) :
    ∃ hX hY, braidHom k A (B.tensor D) =
      pathHom k ![A, B, D] isPath_hexagon_forward₂ hX hY := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← iSup_eq_iUnion, iSup_fin_three]
    simp [Boundary.tensor, image_union, Boundary.image_movePt_comp, cross_zero, union_comm,
      union_left_comm]
  · rw [← iSup_eq_iUnion, iSup_fin_three]
    simp [Boundary.tensor, image_union, Boundary.image_movePt_comp, cross_one, union_comm,
      union_left_comm]
  · refine pathHom_eq_of_figure k _ _ _ _ _ _ ?_
    rw [iSup_fin_two, iSup_fin_three]
    show A.tubeFigure (cross front lHalf rHalf) ⊔
        (B.tensor D).tubeFigure (cross back rHalf lHalf) =
      A.tubeFigure (cross front lHalf rHalf) ⊔
        B.tubeFigure (fun t => (cross back rHalf lHalf t).comp lHalf) ⊔
        D.tubeFigure (fun t => (cross back rHalf lHalf t).comp rHalf)
    rw [Boundary.tubeFigure_tensor B D (isResting_cross _ _ _).1, sup_assoc]

/-- The associator of `B`, `D` and `A` is the morphism given by the straight slides of the
three factors, taken in the order `A`, `B`, `D`. -/
theorem exists_pathHom_hexagon_forward₃ (A B D : Boundary C) :
    ∃ hX hY, assocHom k B D A = pathHom k ![A, B, D] isPath_hexagon_forward₃ hX hY := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← iSup_eq_iUnion, iSup_fin_three]
    simp [Boundary.tensor, image_union, Boundary.image_movePt_comp, slide_zero, union_comm,
      union_left_comm]
  · rw [← iSup_eq_iUnion, iSup_fin_three]
    simp [Boundary.tensor, image_union, Boundary.image_movePt_comp, slide_one, union_comm,
      union_left_comm]
  · unfold assocHom slideHom
    refine pathHom_eq_of_figure k _ _ _ _ _ _ ?_
    rw [iSup_fin_three, iSup_fin_three]
    exact (sup_comm _ _).trans (sup_assoc _ _ _).symm

/-- The braiding of `A` and `B` beside the identity of `D` is the morphism given by the path
of the three factors in which `A` and `B` cross inside the half `y < 1 / 2` of the square and
`D` rests in the other half. -/
theorem exists_pathHom_hexagon_forward₄ (A B D : Boundary C) :
    ∃ hX hY, tensorHom k (braidHom k A B) (idHom k D) =
      pathHom k ![A, B, D] isPath_hexagon_forward₄ hX hY := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← iSup_eq_iUnion, iSup_fin_three]
    simp [Boundary.tensor, image_union, Boundary.image_movePt_comp, cross_zero, union_comm,
      union_left_comm]
  · rw [← iSup_eq_iUnion, iSup_fin_three]
    simp [Boundary.tensor, image_union, Boundary.image_movePt_comp, cross_one, union_comm,
      union_left_comm]
  · rw [← pathHom_const k (A := fun _ : Fin 1 => D) (c := fun _ => one) isConfig_one
      D.pts_eq_iUnion_one]
    unfold braidHom
    apply tensorHom_pathHom
    rw [iSup_fin_three, iSup_fin_two, iSup_const, Figure.map_sup]
    show A.tubeFigure (fun t => lHalf.comp (cross front lHalf rHalf t)) ⊔
        B.tubeFigure (fun t => lHalf.comp (cross back rHalf lHalf t)) ⊔
        D.tubeFigure (fun _ => rHalf) =
      (A.tubeFigure (cross front lHalf rHalf)).map (tube fun _ => lHalf) ⊔
        (B.tubeFigure (cross back rHalf lHalf)).map (tube fun _ => lHalf) ⊔
        (D.tubeFigure fun _ => one).map (tube fun _ => rHalf)
    rw [Boundary.tubeFigure_map_tube A contDiff_const (isResting_cross _ _ _).1,
      Boundary.tubeFigure_map_tube B contDiff_const (isResting_cross _ _ _).1,
      Boundary.tubeFigure_map_tube D contDiff_const contDiff_const, comp_one]

/-- The associator of `B`, `A` and `D` is the morphism given by the straight slides of the
three factors, taken in the order `A`, `B`, `D`. -/
theorem exists_pathHom_hexagon_forward₅ (A B D : Boundary C) :
    ∃ hX hY, assocHom k B A D = pathHom k ![A, B, D] isPath_hexagon_forward₅ hX hY := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← iSup_eq_iUnion, iSup_fin_three]
    simp [Boundary.tensor, image_union, Boundary.image_movePt_comp, slide_zero, union_comm,
      union_left_comm]
  · rw [← iSup_eq_iUnion, iSup_fin_three]
    simp [Boundary.tensor, image_union, Boundary.image_movePt_comp, slide_one, union_comm,
      union_left_comm]
  · unfold assocHom slideHom
    refine pathHom_eq_of_figure k _ _ _ _ _ _ ?_
    rw [iSup_fin_three, iSup_fin_three]
    exact congrArg₂ (· ⊔ ·) (sup_comm _ _) rfl

/-- The identity of `B` beside the braiding of `A` and `D` is the morphism given by the path
of the three factors in which `B` rests in the half `y < 1 / 2` of the square and `A` and `D`
cross inside the other half. -/
theorem exists_pathHom_hexagon_forward₆ (A B D : Boundary C) :
    ∃ hX hY, tensorHom k (idHom k B) (braidHom k A D) =
      pathHom k ![A, B, D] isPath_hexagon_forward₆ hX hY := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← iSup_eq_iUnion, iSup_fin_three]
    simp [Boundary.tensor, image_union, Boundary.image_movePt_comp, cross_zero, union_comm,
      union_left_comm]
  · rw [← iSup_eq_iUnion, iSup_fin_three]
    simp [Boundary.tensor, image_union, Boundary.image_movePt_comp, cross_one, union_comm,
      union_left_comm]
  · rw [← pathHom_const k (A := fun _ : Fin 1 => B) (c := fun _ => one) isConfig_one
      B.pts_eq_iUnion_one]
    unfold braidHom
    apply tensorHom_pathHom
    rw [iSup_fin_three, iSup_fin_two, iSup_const, Figure.map_sup]
    show A.tubeFigure (fun t => rHalf.comp (cross front lHalf rHalf t)) ⊔
        B.tubeFigure (fun _ => lHalf) ⊔
        D.tubeFigure (fun t => rHalf.comp (cross back rHalf lHalf t)) =
      (B.tubeFigure fun _ => one).map (tube fun _ => lHalf) ⊔
        ((A.tubeFigure (cross front lHalf rHalf)).map (tube fun _ => rHalf) ⊔
          (D.tubeFigure (cross back rHalf lHalf)).map (tube fun _ => rHalf))
    rw [Boundary.tubeFigure_map_tube A contDiff_const (isResting_cross _ _ _).1,
      Boundary.tubeFigure_map_tube D contDiff_const (isResting_cross _ _ _).1,
      Boundary.tubeFigure_map_tube B contDiff_const contDiff_const, comp_one, sup_assoc,
      sup_left_comm]

/-- **The first hexagon identity.** The associator of `A`, `B` and `D`, followed by the braiding
of `A` with `B ⊗ D` and the associator of `B`, `D` and `A`, is the braiding of `A` and `B` beside
the identity of `D`, followed by the associator of `B`, `A` and `D` and the identity of `B`
beside the braiding of `A` and `D`. -/
theorem hexagon_forward (A B D : Boundary C) :
    stackHom k (assocHom k A B D)
        (stackHom k (braidHom k A (B.tensor D)) (assocHom k B D A)) =
      stackHom k (tensorHom k (braidHom k A B) (idHom k D))
        (stackHom k (assocHom k B A D) (tensorHom k (idHom k B) (braidHom k A D))) := by
  obtain ⟨a₂, b₂, e₂⟩ := exists_pathHom_hexagon_forward₂ k A B D
  obtain ⟨a₃, b₃, e₃⟩ := exists_pathHom_hexagon_forward₃ k A B D
  obtain ⟨a₄, b₄, e₄⟩ := exists_pathHom_hexagon_forward₄ k A B D
  obtain ⟨a₅, b₅, e₅⟩ := exists_pathHom_hexagon_forward₅ k A B D
  obtain ⟨a₆, b₆, e₆⟩ := exists_pathHom_hexagon_forward₆ k A B D
  rw [e₂, e₃, e₄, e₅, e₆]
  unfold assocHom slideHom
  refine stackHom_stackHom_pathHom_eq k _ isPath_hexagon_forward₂ isPath_hexagon_forward₃
    isPath_hexagon_forward₄ isPath_hexagon_forward₅ isPath_hexagon_forward₆ ?_ ?_ ?_ ?_
    hexagon_forward_homotopic _ _ _ _ _ _ _ _ _ _ _ _
  · funext j
    fin_cases j <;> simp [slide_one, cross_zero]
  · simp [cross_one, slide_zero]
  · simp [cross_one, slide_zero]
  · simp [slide_one, cross_zero]

/-! ### The reverse hexagon -/

/-- The braiding of `A ⊗ B` with `D` is the morphism given by the path of the three factors
in which `A` and `B` cross together through the front half of the square and `D` crosses
through the back half. -/
theorem exists_pathHom_hexagon_reverse₂ (A B D : Boundary C) :
    ∃ hX hY, braidHom k (A.tensor B) D =
      pathHom k ![A, B, D] isPath_hexagon_reverse₂ hX hY := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← iSup_eq_iUnion, iSup_fin_three]
    simp [Boundary.tensor, image_union, Boundary.image_movePt_comp, cross_zero, union_comm,
      union_left_comm]
  · rw [← iSup_eq_iUnion, iSup_fin_three]
    simp [Boundary.tensor, image_union, Boundary.image_movePt_comp, cross_one, union_comm]
  · refine pathHom_eq_of_figure k _ _ _ _ _ _ ?_
    rw [iSup_fin_two, iSup_fin_three]
    show (A.tensor B).tubeFigure (cross front lHalf rHalf) ⊔
        D.tubeFigure (cross back rHalf lHalf) =
      A.tubeFigure (fun t => (cross front lHalf rHalf t).comp lHalf) ⊔
        B.tubeFigure (fun t => (cross front lHalf rHalf t).comp rHalf) ⊔
        D.tubeFigure (cross back rHalf lHalf)
    rw [Boundary.tubeFigure_tensor A B (isResting_cross _ _ _).1]

/-- The inverse associator of `D`, `A` and `B` is the morphism given by the straight slides of
the three factors, taken in the order `A`, `B`, `D`. -/
theorem exists_pathHom_hexagon_reverse₃ (A B D : Boundary C) :
    ∃ hX hY, assocInvHom k D A B = pathHom k ![A, B, D] isPath_hexagon_reverse₃ hX hY := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← iSup_eq_iUnion, iSup_fin_three]
    simp [Boundary.tensor, image_union, Boundary.image_movePt_comp, slide_zero, union_comm]
  · rw [← iSup_eq_iUnion, iSup_fin_three]
    simp [Boundary.tensor, image_union, Boundary.image_movePt_comp, slide_one, union_comm,
      union_left_comm]
  · unfold assocInvHom slideHom
    refine pathHom_eq_of_figure k _ _ _ _ _ _ ?_
    rw [iSup_fin_three, iSup_fin_three]
    exact (sup_assoc _ _ _).trans (sup_comm _ _)

/-- The identity of `A` beside the braiding of `B` and `D` is the morphism given by the path
of the three factors in which `A` rests in the half `y < 1 / 2` of the square and `B` and `D`
cross inside the other half. -/
theorem exists_pathHom_hexagon_reverse₄ (A B D : Boundary C) :
    ∃ hX hY, tensorHom k (idHom k A) (braidHom k B D) =
      pathHom k ![A, B, D] isPath_hexagon_reverse₄ hX hY := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← iSup_eq_iUnion, iSup_fin_three]
    simp [Boundary.tensor, image_union, Boundary.image_movePt_comp, cross_zero, union_comm,
      union_left_comm]
  · rw [← iSup_eq_iUnion, iSup_fin_three]
    simp [Boundary.tensor, image_union, Boundary.image_movePt_comp, cross_one, union_comm,
      union_left_comm]
  · rw [← pathHom_const k (A := fun _ : Fin 1 => A) (c := fun _ => one) isConfig_one
      A.pts_eq_iUnion_one]
    unfold braidHom
    apply tensorHom_pathHom
    rw [iSup_fin_three, iSup_fin_two, iSup_const, Figure.map_sup]
    show A.tubeFigure (fun _ => lHalf) ⊔
        B.tubeFigure (fun t => rHalf.comp (cross front lHalf rHalf t)) ⊔
        D.tubeFigure (fun t => rHalf.comp (cross back rHalf lHalf t)) =
      (A.tubeFigure fun _ => one).map (tube fun _ => lHalf) ⊔
        ((B.tubeFigure (cross front lHalf rHalf)).map (tube fun _ => rHalf) ⊔
          (D.tubeFigure (cross back rHalf lHalf)).map (tube fun _ => rHalf))
    rw [Boundary.tubeFigure_map_tube B contDiff_const (isResting_cross _ _ _).1,
      Boundary.tubeFigure_map_tube D contDiff_const (isResting_cross _ _ _).1,
      Boundary.tubeFigure_map_tube A contDiff_const contDiff_const, comp_one, sup_assoc]

/-- The inverse associator of `A`, `D` and `B` is the morphism given by the straight slides of
the three factors, taken in the order `A`, `B`, `D`. -/
theorem exists_pathHom_hexagon_reverse₅ (A B D : Boundary C) :
    ∃ hX hY, assocInvHom k A D B = pathHom k ![A, B, D] isPath_hexagon_reverse₅ hX hY := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← iSup_eq_iUnion, iSup_fin_three]
    simp [Boundary.tensor, image_union, Boundary.image_movePt_comp, slide_zero, union_comm,
      union_left_comm]
  · rw [← iSup_eq_iUnion, iSup_fin_three]
    simp [Boundary.tensor, image_union, Boundary.image_movePt_comp, slide_one, union_comm,
      union_left_comm]
  · unfold assocInvHom slideHom
    refine pathHom_eq_of_figure k _ _ _ _ _ _ ?_
    rw [iSup_fin_three, iSup_fin_three]
    exact sup_right_comm _ _ _

/-- The braiding of `A` and `D` beside the identity of `B` is the morphism given by the path
of the three factors in which `A` and `D` cross inside the half `y < 1 / 2` of the square and
`B` rests in the other half. -/
theorem exists_pathHom_hexagon_reverse₆ (A B D : Boundary C) :
    ∃ hX hY, tensorHom k (braidHom k A D) (idHom k B) =
      pathHom k ![A, B, D] isPath_hexagon_reverse₆ hX hY := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← iSup_eq_iUnion, iSup_fin_three]
    simp [Boundary.tensor, image_union, Boundary.image_movePt_comp, cross_zero, union_comm,
      union_left_comm]
  · rw [← iSup_eq_iUnion, iSup_fin_three]
    simp [Boundary.tensor, image_union, Boundary.image_movePt_comp, cross_one, union_comm,
      union_left_comm]
  · rw [← pathHom_const k (A := fun _ : Fin 1 => B) (c := fun _ => one) isConfig_one
      B.pts_eq_iUnion_one]
    unfold braidHom
    apply tensorHom_pathHom
    rw [iSup_fin_three, iSup_fin_two, iSup_const, Figure.map_sup]
    show A.tubeFigure (fun t => lHalf.comp (cross front lHalf rHalf t)) ⊔
        B.tubeFigure (fun _ => rHalf) ⊔
        D.tubeFigure (fun t => lHalf.comp (cross back rHalf lHalf t)) =
      (A.tubeFigure (cross front lHalf rHalf)).map (tube fun _ => lHalf) ⊔
        (D.tubeFigure (cross back rHalf lHalf)).map (tube fun _ => lHalf) ⊔
        (B.tubeFigure fun _ => one).map (tube fun _ => rHalf)
    rw [Boundary.tubeFigure_map_tube A contDiff_const (isResting_cross _ _ _).1,
      Boundary.tubeFigure_map_tube D contDiff_const (isResting_cross _ _ _).1,
      Boundary.tubeFigure_map_tube B contDiff_const contDiff_const, comp_one, sup_right_comm]

/-- **The second hexagon identity.** The inverse associator of `A`, `B` and `D`, followed by the
braiding of `A ⊗ B` with `D` and the inverse associator of `D`, `A` and `B`, is the identity of
`A` beside the braiding of `B` and `D`, followed by the inverse associator of `A`, `D` and `B`
and the braiding of `A` and `D` beside the identity of `B`. -/
theorem hexagon_reverse (A B D : Boundary C) :
    stackHom k (assocInvHom k A B D)
        (stackHom k (braidHom k (A.tensor B) D) (assocInvHom k D A B)) =
      stackHom k (tensorHom k (idHom k A) (braidHom k B D))
        (stackHom k (assocInvHom k A D B) (tensorHom k (braidHom k A D) (idHom k B))) := by
  obtain ⟨a₂, b₂, e₂⟩ := exists_pathHom_hexagon_reverse₂ k A B D
  obtain ⟨a₃, b₃, e₃⟩ := exists_pathHom_hexagon_reverse₃ k A B D
  obtain ⟨a₄, b₄, e₄⟩ := exists_pathHom_hexagon_reverse₄ k A B D
  obtain ⟨a₅, b₅, e₅⟩ := exists_pathHom_hexagon_reverse₅ k A B D
  obtain ⟨a₆, b₆, e₆⟩ := exists_pathHom_hexagon_reverse₆ k A B D
  rw [e₂, e₃, e₄, e₅, e₆]
  unfold assocInvHom slideHom
  refine stackHom_stackHom_pathHom_eq k _ isPath_hexagon_reverse₂ isPath_hexagon_reverse₃
    isPath_hexagon_reverse₄ isPath_hexagon_reverse₅ isPath_hexagon_reverse₆ ?_ ?_ ?_ ?_
    hexagon_reverse_homotopic _ _ _ _ _ _ _ _ _ _ _ _
  · funext j
    fin_cases j <;> simp [slide_one, cross_zero]
  · simp [cross_one, slide_zero]
  · simp [cross_one, slide_zero]
  · simp [slide_one, cross_zero]

end RibbonCat

end RibbonGraphB

end
