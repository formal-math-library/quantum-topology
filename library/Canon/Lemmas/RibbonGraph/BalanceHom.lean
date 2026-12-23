/-
The twist of a tensor product of ribbon diagrams over the square: the double braiding followed
by the juxtaposition of the twists (Cooke, Excision of skein categories and factorisation
homology, Remark 1.7).
-/
import Canon.Lemmas.RibbonGraph.BraidHexagon
import Canon.Lemmas.RibbonGraph.TwistHom

/-!
# The twist of a tensor product

The twist of `A ⊗ B`, the two braidings of `A` and `B` and the juxtaposition of the twists of
`A` and `B` are morphisms given by paths of block configurations of the two tensor factors.
Hence the twist of `A ⊗ B` is the double braiding followed by the juxtaposition of the twists
as soon as the corresponding paths of two blocks are homotopic.

## Main results

* `RibbonGraphB.Block.isPath_fullTurn_comp_halves`, `RibbonGraphB.Block.isPath_cross_swap`,
  `RibbonGraphB.Block.isPath_halves_comp_fullTurn`: the three paths of two blocks are paths of
  block configurations.
* `RibbonGraphB.RibbonCat.twistHom_tensor_of_homotopic`: the twist of a tensor product, from a
  homotopy of paths of two blocks.
-/

open CategoryTheory MonoidalCategory Set
open scoped ContDiff

universe w v u

noncomputable section

namespace RibbonGraphB

namespace Block

/-- The two halves of the square carried along the full turn of the square form a path of block
configurations. -/
theorem isPath_fullTurn_comp_halves :
    IsPath fun t => ![(fullTurn t).comp lHalf, (fullTurn t).comp rHalf] := by
  obtain ⟨δ, hδ, h0, h1⟩ := isPath_fullTurn.const_near
  refine ⟨contDiff_pi.2 fun j => ?_, fun t => ?_, ⟨δ, hδ, fun t ht => ?_, fun t ht => ?_⟩⟩
  · fin_cases j
    · exact contDiff_comp contDiff_fullTurn contDiff_const
    · exact contDiff_comp contDiff_fullTurn contDiff_const
  · have h := ((isPath_fullTurn.isConfig t).sigma (κ := fun _ => Fin 2)
      (d := fun _ => ![lHalf, rHalf]) fun _ => isConfig_halves).comp_injective
      (f := fun j : Fin 2 => (⟨0, j⟩ : Σ _ : Fin 1, Fin 2)) (fun i j hij => by simpa using hij)
    convert h using 1
    funext j
    fin_cases j <;> rfl
  · have e : fullTurn t = fullTurn 0 := congrFun (h0 t ht) 0
    simp only [e]
  · have e : fullTurn t = fullTurn 1 := congrFun (h1 t ht) 0
    simp only [e]

/-- The two tensor factors crossing back, the second through the front half of the square and
the first through the back half, form a path of block configurations. -/
theorem isPath_cross_swap :
    IsPath fun t => ![cross back rHalf lHalf t, cross front lHalf rHalf t] := by
  refine isPath_of_isResting (fun j => ?_) fun t => ?_
  · fin_cases j
    exacts [isResting_cross _ _ _, isResting_cross _ _ _]
  · have h := (isPath_cross.isConfig t).comp_injective (f := ![1, 0]) (by decide)
    convert h using 1
    funext j
    fin_cases j <;> rfl

/-- The full turns of the two halves of the square, each inside its half, form a path of block
configurations. -/
theorem isPath_halves_comp_fullTurn :
    IsPath fun t => ![lHalf.comp (fullTurn t), rHalf.comp (fullTurn t)] := by
  obtain ⟨δ, hδ, h0, h1⟩ := isPath_fullTurn.const_near
  refine ⟨contDiff_pi.2 fun j => ?_, fun t => ?_, ⟨δ, hδ, fun t ht => ?_, fun t ht => ?_⟩⟩
  · fin_cases j
    · exact contDiff_comp contDiff_const contDiff_fullTurn
    · exact contDiff_comp contDiff_const contDiff_fullTurn
  · have h := (isConfig_halves.sigma (κ := fun _ => Fin 1) (d := fun _ _ => fullTurn t)
      fun _ => isPath_fullTurn.isConfig t).comp_injective
      (f := fun j : Fin 2 => (⟨j, 0⟩ : Σ _ : Fin 2, Fin 1)) (fun i j hij => by simpa using hij)
    convert h using 1
    funext j
    fin_cases j <;> rfl
  · have e : fullTurn t = fullTurn 0 := congrFun (h0 t ht) 0
    simp only [e]
  · have e : fullTurn t = fullTurn 1 := congrFun (h1 t ht) 0
    simp only [e]

end Block

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable (k : Type w) [CommRing k]

namespace RibbonCat

open Block

/-- The twist of `A ⊗ B` is the morphism given by the path of the two factors in which both
are carried along the full turn of the square. -/
theorem exists_pathHom_twistHom_tensor (A B : Boundary C) :
    ∃ hX hY, twistHom k (A.tensor B) = pathHom k ![A, B] isPath_fullTurn_comp_halves hX hY := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [fullTurn_zero, one_comp]
    exact Boundary.tensor_pts_eq_iUnion A B
  · simp only [fullTurn_one, one_comp]
    exact Boundary.tensor_pts_eq_iUnion A B
  · unfold twistHom
    refine pathHom_eq_of_figure k _ _ _ _ _ _ ?_
    rw [iSup_const, iSup_fin_two]
    exact Boundary.tubeFigure_tensor A B contDiff_fullTurn

/-- The braiding of `B` and `A` is the morphism given by the crossing of the two factors taken
in the order `A`, `B`. -/
theorem exists_pathHom_braidHom_swap (A B : Boundary C) :
    ∃ hX hY, braidHom k B A = pathHom k ![A, B] isPath_cross_swap hX hY := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [cross_zero]
    exact Boundary.tensor_pts_eq_iUnion' A B
  · simp only [cross_one]
    exact Boundary.tensor_pts_eq_iUnion A B
  · unfold braidHom
    refine pathHom_eq_of_figure k _ _ _ _ _ _ ?_
    rw [iSup_fin_two, iSup_fin_two]
    exact sup_comm _ _

/-- The juxtaposition of the twists of `A` and `B` is the morphism given by the path of the two
factors in which each makes a full turn inside its half of the square. -/
theorem exists_pathHom_tensorHom_twistHom (A B : Boundary C) :
    ∃ hX hY, tensorHom k (twistHom k A) (twistHom k B) =
      pathHom k ![A, B] isPath_halves_comp_fullTurn hX hY := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [fullTurn_zero, comp_one]
    exact Boundary.tensor_pts_eq_iUnion A B
  · simp only [fullTurn_one, comp_one]
    exact Boundary.tensor_pts_eq_iUnion A B
  · unfold twistHom
    apply tensorHom_pathHom
    rw [iSup_fin_two, iSup_const, iSup_const]
    show A.tubeFigure (fun t => lHalf.comp (fullTurn t)) ⊔
        B.tubeFigure (fun t => rHalf.comp (fullTurn t)) =
      (A.tubeFigure fullTurn).map (tube fun _ => lHalf) ⊔
        (B.tubeFigure fullTurn).map (tube fun _ => rHalf)
    rw [Boundary.tubeFigure_map_tube A contDiff_const contDiff_fullTurn,
      Boundary.tubeFigure_map_tube B contDiff_const contDiff_fullTurn]

/-- The twist of a tensor product is the double braiding followed by the juxtaposition of the
twists, as soon as the full turn of the square, followed on its two halves, is homotopic to the
two halves crossing twice followed by a full turn inside each half. -/
theorem twistHom_tensor_of_homotopic (A B : Boundary C)
    (h : Homotopic (fun t => ![(fullTurn t).comp lHalf, (fullTurn t).comp rHalf])
      (concat (fun t => ![cross front lHalf rHalf t, cross back rHalf lHalf t])
        (concat (fun t => ![cross back rHalf lHalf t, cross front lHalf rHalf t])
          (fun t => ![lHalf.comp (fullTurn t), rHalf.comp (fullTurn t)])))) :
    twistHom k (A.tensor B) = stackHom k (braidHom k A B)
      (stackHom k (braidHom k B A) (tensorHom k (twistHom k A) (twistHom k B))) := by
  obtain ⟨a₁, b₁, e₁⟩ := exists_pathHom_twistHom_tensor k A B
  obtain ⟨a₃, b₃, e₃⟩ := exists_pathHom_braidHom_swap k A B
  obtain ⟨a₄, b₄, e₄⟩ := exists_pathHom_tensorHom_twistHom k A B
  have g₃ : (fun t => ![cross back rHalf lHalf t, cross front lHalf rHalf t]) 1 =
      (fun t => ![lHalf.comp (fullTurn t), rHalf.comp (fullTurn t)]) 0 := by
    simp [cross_one, fullTurn_zero]
  have g₂ : (fun t => ![cross front lHalf rHalf t, cross back rHalf lHalf t]) 1 =
      concat (fun t => ![cross back rHalf lHalf t, cross front lHalf rHalf t])
        (fun t => ![lHalf.comp (fullTurn t), rHalf.comp (fullTurn t)]) 0 := by
    rw [concat_zero _ isPath_halves_comp_fullTurn]
    simp [cross_one, cross_zero]
  rw [e₁, e₃, e₄]
  unfold braidHom
  rw [stackHom_pathHom_concat k isPath_cross_swap isPath_halves_comp_fullTurn g₃,
    stackHom_pathHom_concat k isPath_cross
      (isPath_cross_swap.concat isPath_halves_comp_fullTurn g₃) g₂]
  exact pathHom_congr k _ _ h _ _ _ _

end RibbonCat

end RibbonGraphB

end
