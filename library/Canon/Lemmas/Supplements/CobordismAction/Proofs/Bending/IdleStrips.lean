import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.HalfAnnuli
import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.PictureTheories
import Canon.Lemmas.Supplements.CobordismAction.Proofs.HalfTurn

/-!
# The annulus is invertible

The square of the distance from an axis has no critical points away from it. So theories of framed
bordisms invert every part of the annulus, as a cell of the second direction.

## Main results

* `Supplements.FlatTuple.IsIdle.isIso_chain`: theories invert idle bordisms.
* `Supplements.isIso_pointValue_strip`: the second part of the annulus.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherFusion CobordismLow
open HigherCat (NUpleSimplicialSpace HoArrow SegalGamma IsSymmetricMonoidalComplete)
open CobordismLow.DimensionTwo.DualPart (cellIndex)
open FusionFieldTheory (appendIndex)
open Canon (mapSpace)

noncomputable section

namespace Supplements

variable {q : SimplexCategory} {m n : ℕ}

/-- The plane of framed bordisms with a chain. -/
abbrev bordChains (q : SimplexCategory) (m : ℕ) : NUpleSimplicialSpace.{0} 2 :=
  (appendIndex q).op ⋙ (PBordFrGamma 3 3).obj m

/-- Flat bordisms whose times from the second direction on are independent everywhere are idle in
the second direction. -/
theorem FlatTuple.IsIdle.isIdle_chain {J : Cell} {r : ℕ}
    {X : FlatTuple J m (fun i => ((appendIndex q).obj (cellIndex 1 1) i).len) 0 r}
    (hX : X.IsIdle 1) :
    CobordismSingularities.IsIdle ((NUpleSimplicialSpace.cells 1 (bordChains q m)) _⦋1⦌)
      X.framed := by
  let t : cellIndex 1 1 ⟶ cellIndex 1 1 := (HigherCat.cellIndexFunctor 1 2).map
    ((𝟙 ⦋1⦌, SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) :
      ((⦋1⦌, ⦋1⦌) : SimplexCategory × SimplexCategory) ⟶ (⦋1⦌, ⦋1⦌))
  obtain ⟨p, hp₀, hp₁⟩ := X.exists_edge (fun i => ((appendIndex q).map t i).toOrderHom)
    fun i => match i with
      | 0 => .inl rfl
      | 1 => .inr hX
      | 2 => .inl rfl
  refine ⟨(((NUpleSimplicialSpace.cells 1 (bordChains q m)) _⦋1⦌).map
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (.op ⦋0⦌) X.framed, ?_⟩
  have h := π₀_mk_eq_of_path (P := .op ((appendIndex q).obj (cellIndex 1 1))) p
  rw [hp₀, hp₁] at h
  refine h.trans (congrArg SSet.π₀.mk ?_)
  exact congrArg (fun f => f.app (.op ⦋0⦌) X.framed)
    (((NUpleSimplicialSpace.cells 1 (bordChains q m)) _⦋1⦌).map_comp
      (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op (SimplexCategory.σ (0 : Fin 1)).op)

/-- **Theories invert flat bordisms that are idle in the second direction.** -/
theorem FlatTuple.IsIdle.isIso_chain {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hC : IsSymmetricMonoidalComplete C) (f : PBordFrGamma 3 3 ⟶ Functor.curry.obj (Local.model C))
    {J : Cell} {r : ℕ}
    {X : FlatTuple J 1 (fun i => ((appendIndex q).obj (cellIndex 1 1) i).len) 0 r}
    (hX : X.IsIdle 1) :
    (HoArrow.ofEdge (X := (NUpleSimplicialSpace.cells 1 (chainPlane q ⋙ Local.model C)) _⦋1⦌)
      (((f.app (1 : ℕ)).app (.op ((appendIndex q).obj (cellIndex 1 1)))).app (.op ⦋0⦌)
        X.framed)).IsIso := by
  let φ : bordChains q 1 ⟶ chainPlane q ⋙ Local.model C :=
    Functor.whiskerLeft (appendIndex q).op (f.app (1 : ℕ))
  let ψ : (NUpleSimplicialSpace.cells 1 (bordChains q 1)) _⦋1⦌ ⟶
      (NUpleSimplicialSpace.cells 1 (chainPlane q ⋙ Local.model C)) _⦋1⦌ :=
    (Functor.curry.map (Functor.whiskerLeft (prodOpEquiv SimplexCategory).inverse
      (Functor.whiskerLeft (HigherCat.cellIndexFunctor 1 2).op φ))).app (.op ⦋1⦌)
  exact (hX.isIdle_chain.map ψ).isIso ((isPlane_chainPlane hC q).isSegalSpace_row (.op ⦋1⦌))

/-- Over the annulus the last two times are independent. -/
theorem isIdle_slabTuple_round {l : ℕ} {k : Fin 3 → ℕ}
    {g : ∀ i, Fin (k i + 1) →o Fin (roundLength n i + 1)} (hr : IsRoundSelection g)
    (hg : g 1 0 ≠ (0 : Fin 3)) :
    (slabTuple (isTimeMap_round_univ (l := l) hr) monotone_bot_top missesPlanes_bot_top).IsIdle
      1 := fun p hp w => by
  have hp : 0 < p.1 0 ^ 2 + p.1 1 ^ 2 := by linarith [half_lt_of_ne_zero hg hp.2]
  refine ⟨![w 1 / (2 * (p.1 0 ^ 2 + p.1 1 ^ 2)) * p.1 0,
    w 1 / (2 * (p.1 0 ^ 2 + p.1 1 ^ 2)) * p.1 1, w 2], fun j hj => ?_⟩
  refine (congrFun (fderiv_roundTime _ _) j).trans ?_
  match j with
  | 0 => exact absurd hj (by decide)
  | 1 =>
    change 2 * p.1 0 * (w 1 / (2 * (p.1 0 ^ 2 + p.1 1 ^ 2)) * p.1 0) +
      2 * p.1 1 * (w 1 / (2 * (p.1 0 ^ 2 + p.1 1 ^ 2)) * p.1 1) = w 1
    linear_combination div_mul_cancel₀ (w 1) (mul_pos two_pos hp).ne'
  | 2 => rfl

/-- **The second part of the annulus is invertible** in every theory. -/
theorem isIso_pointValue_strip {len : Fin 3 → ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (hC : IsSymmetricMonoidalComplete C)
    (z : (mapSpace (baseDiagram len) (Local.model C)) _⦋0⦌) :
    (HoArrow.ofEdge (X := (NUpleSimplicialSpace.cells 1
      (chainPlane ⦋len 2⦌ ⋙ Local.model C)) _⦋1⦌)
        (pointValue z (planeCell isRoundPair_strip))).IsIso := by
  obtain ⟨f, hf⟩ := exists_theory_pointValue_eq (J := PictureCell.mk (Cell.standard len)) z
  have h := isIdle_slabTuple_round (l := 0) (isRoundPair_strip.isRoundSelection (len := len))
    (by decide : (annulusEnds 0 : Fin 3) ≠ 0)
  refine (congrArg (fun e => (HoArrow.ofEdge (X := (NUpleSimplicialSpace.cells 1
    (chainPlane ⦋len 2⦌ ⋙ Local.model C)) _⦋1⦌) e).IsIso) ?_).mp (h.isIso_chain hC f)
  exact (congrArg _ (framed_slabTuple_eq_roundPlane _)).trans (hf _ _ _)

end Supplements
