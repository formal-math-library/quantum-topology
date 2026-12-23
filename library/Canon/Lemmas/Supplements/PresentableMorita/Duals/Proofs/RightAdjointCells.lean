import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.FamilySegal
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.RightAdjoints
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.UnderlyingAdjoints
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.LastDirection

/-!
# Right adjoints of cells from right adjoints of arrows

A map from composite algebras to algebras with points sends the cells between 1-morphisms of a set
to cells with right adjoints, if it sends them to arrows with right adjoints.

## Main results

* `Supplements.PointedMorita.hasRightAdjointCells_of_arrows`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge CobordismLurie InfinityCat

noncomputable section

namespace Supplements.PointedMorita

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} {n : ℕ} (P : PointedMorita q w n)
  (h : IsPointing q w) (hn : 1 ≤ n)

include h hn

/-- **Right adjoints of cells** of the underlying fold Segal spaces come from right adjoints of
arrows. -/
theorem hasRightAdjointCells_of_arrows {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
    (F : A ⟶ P.pointed) {κ : Fin (n + 1) → SimplexCategory}
    {R : Set (SSet.π₀ ((A.obj (1 : ℕ)).obj (op κ)))}
    (H : ∀ x : levelPoint (((underlyingSegal (n + 1)).obj (A.obj (1 : ℕ))).cells n) 1,
      (∀ t, SSet.π₀.mk (cellFace (A.obj (1 : ℕ)) t
        (mapPoint (Bridge.cellsMap n ((underlyingSegalCounit (n + 1)).app (A.obj (1 : ℕ))))
          x)) ∈ R) →
      HasRightAdjointArrow (Φ := lastFamily (P.pointed.obj (1 : ℕ)))
        (mapPoint (Bridge.cellsMap n (F.app (1 : ℕ)))
          (mapPoint (Bridge.cellsMap n ((underlyingSegalCounit (n + 1)).app (A.obj (1 : ℕ)))) x))) :
    HasRightAdjointCells n (Functor.whiskerRight F (underlyingSegal (n + 1))) R := by
  intro x hx
  obtain ⟨a, -, -⟩ := P.exists_iso_liftedAlgebras h hn
  have hY : IsNUpleSegal (P.pointed.obj (1 : ℕ)) :=
    (h.isMonoidalFibration.isNUpleSegal_liftedAlgebras hn (1 : ℕ)).of_iso (a.app (1 : ℕ)).symm
  obtain ⟨e, -, he, -⟩ := P.exists_chains_iso h hn (1 : ℕ)
  refine exists_unitCounitCellOf_underlyingSegal (by omega) hY
    (fun K => P.isCompleteSegalSpace_slice_last h (1 : ℕ) _) e.hom (he 1) _ ?_
  refine (congrArg (HasRightAdjointArrow (Φ := lastFamily (P.pointed.obj (1 : ℕ)))) ?_).mpr (H x hx)
  exact congrArg (fun f => mapPoint (Bridge.cellsMap n f) x)
    ((underlyingSegalCounit (n + 1)).naturality (F.app (1 : ℕ)))

end Supplements.PointedMorita

end
