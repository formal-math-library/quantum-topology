/-
The value at two elements of a simplicial space on finite sets that glues.
-/
import Canon.Lemmas.HigherCat.HomotopyPullbackComparison
import Canon.Lemmas.HigherCat.PathSpace
import Canon.Lemmas.FurtherProofs.SimplicialSpaces.Proofs.Gluing

/-!
# Values at two elements are path spaces

Let `A` be a functor from finite sets with all maps to simplicial sets whose values at sets with one
common element glue up to homotopy, and `B` and `W` Kan complexes that stand for `A {0}` and the
realisation of `A`. Then `A {0, 1}` is the space of paths in `W` between points of `B`.

## Main results

* `RefinedNotions.WittSpace.exists_isWeakEquivalence_hoPullback`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HomotopicalAlgebra SSet.modelCategoryQuillen
open FurtherProofs FurtherProofs.FiniteSets
open CobordismSingularities.Pullback
open CobordismProgram.Bisimplicial (diag vertexToDiag)

namespace RefinedNotions.WittSpace

variable (A : FiniteSetsᵒᵖ ⥤ SSet.{u}) (S : FiniteSets)

/-- The index moves where `t` is one. -/
theorem push_first {m : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{u}).obj m)
    (i : Fin (m.unop.len + 1)) : push S t (first (ofSimplex.obj m.unop) S i) =
      if SSet.stdSimplex.asOrderHom t i = 0 then first (ofSimplex.obj m.unop) S i
        else second (ofSimplex.obj m.unop) S 0 :=
  desc_first _ _ _

/-- The path from the restriction to the simplicial index to the value at an element of `S`: where
`t` is one, the index has moved to that element. -/
def movedIndex : Δ[1] ⊗ diag.obj ((joinFunctor S).op ⋙ A) ⟶ realisation A where
  app m := ↾fun z => (A.map (first (ofSimplex.obj m.unop) S ≫ push S z.1).op).app m z.2
  naturality m m' θ := by
    ext ⟨t, x⟩
    refine (NatTrans.naturality_apply (A.map _) θ _).trans (congrArg ((A.obj _).map θ) ?_)
    refine (map_map_apply A _ (extend S (ofSimplex.map θ.unop)) m x).trans
      (.trans ?_ (map_map_apply A _ _ m x).symm)
    refine congrArg (fun g => (A.map (Quiver.Hom.op g)).app m x)
      ((congrArg (first _ S ≫ ·) (push_naturality S θ t)).trans ?_)
    exact funext fun i => congrArg (push S t) (extend_first _ i)

/-- At the start the index has not moved. -/
theorem incl_zero_movedIndex :
    pathSpace.incl _ 0 ≫ movedIndex A S = diag.map (restrictFirst A S) := by
  ext m x
  exact congrArg (fun g => (A.map (Quiver.Hom.op g)).app m x)
    (funext fun i => (push_first S _ i).trans (if_pos rfl))

/-- At the end the index is the first element of `S`. -/
theorem incl_one_movedIndex : pathSpace.incl _ 1 ≫ movedIndex A S =
    restrictSecond A S ≫ A.map (point 0).op ≫ ofPoint A := by
  ext m x
  refine .trans ?_ (((congrArg _ (map_map_apply A _ _ m x)).trans (map_map_apply A _ _ m x))).symm
  exact congrArg (fun g => (A.map (Quiver.Hom.op g)).app m x)
    (funext fun i => (push_first S _ i).trans
      (if_neg (show ¬(1 : Fin 2) = 0 by decide)))

variable {A} {B W : SSet.{u}} {v : A.obj (op ⟨0⟩) ⟶ B} {w : realisation A ⟶ W} {Br : B ⟶ W}
  [SSet.KanComplex B] [SSet.KanComplex W]

/-- **Values at two elements are path spaces**: a simplex of `A {0, 1}` is a path in the realisation
between points of `A {0}`. -/
theorem exists_isWeakEquivalence_hoPullback (hA : GluesUpToHomotopy A) (hv : IsWeakEquivalence v)
    (hw : IsWeakEquivalence w) (h : v ≫ Br = ofPoint A ≫ w) :
    ∃ f : A.obj (op ⟨1⟩) ⟶ hoPullback Br Br, IsWeakEquivalence f ∧
      f ≫ hoPullback.fst Br Br = A.map (point (S := ⟨1⟩) 0).op ≫ v ∧
      f ≫ hoPullback.snd Br Br = A.map (point (S := ⟨1⟩) 1).op ≫ v := by
  suffices ∀ g, Br ≫ 𝟙 W = g → ∃ f : A.obj (op ⟨1⟩) ⟶ hoPullback g Br, IsWeakEquivalence f ∧
      f ≫ hoPullback.fst g Br = A.map (point (S := ⟨1⟩) 0).op ≫ v ∧
      f ≫ hoPullback.snd g Br = A.map (point (S := ⟨1⟩) 1).op ≫ v from this _ (Category.comp_id _)
  rintro _ rfl
  let δ : diag.obj ((joinFunctor ⟨0⟩).op ⋙ A) ⟶ hoPullback (𝟙 W) Br :=
    hoPullback.mk (diag.map (restrictFirst A ⟨0⟩) ≫ w) (restrictSecond A ⟨0⟩ ≫ v)
      (MonoidalClosed.curry (movedIndex A ⟨0⟩ ≫ w))
      (by
        rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, ← Category.assoc,
          incl_zero_movedIndex, Category.comp_id])
      (by
        have e : A.map (point (S := ⟨0⟩) 0).op = 𝟙 _ := (congrArg A.map (Quiver.Hom.unop_inj
          (funext fun i => Subsingleton.elim (α := Fin 1) _ i))).trans (A.map_id _)
        rw [pathSpace.comp_ev, MonoidalClosed.uncurry_curry, ← Category.assoc (pathSpace.incl _ 1),
          incl_one_movedIndex, e, Category.id_comp, Category.assoc, Category.assoc, h])
  have hδ : IsWeakEquivalence δ := by
    refine IsWeakEquivalence.of_comp_right (g := hoPullback.snd (𝟙 W) Br) ?_ ?_
    · refine (isWeakEquivalence_hoPullback_lift_id_left Br).of_comp_left ?_
      rw [hoPullback.lift_snd]
      exact isWeakEquivalence_id _
    · rw [hoPullback.mk_snd]
      exact (isWeakEquivalence_restrictSecond A ⟨0⟩).comp hv
  obtain ⟨t, ht, top⟩ : ∃ t : A.obj (op ⟨1⟩) ⟶ diag.obj ((joinFunctor ⟨0⟩).op ⋙ A),
      t ≫ restrictSecond A ⟨0⟩ = A.map (point (S := ⟨1⟩) 1).op ∧
      IsHomotopyPullback t (A.map (point (S := ⟨1⟩) 0).op) (diag.map (restrictFirst A ⟨0⟩))
        (ofPoint A) := by
    refine ⟨vertexToDiag ((joinFunctor ⟨0⟩).op ⋙ A), ?_, ?_⟩
    · ext m x
      refine (map_map_apply A _ _ m x).trans
        (congrArg (fun g => (A.map (Quiver.Hom.op g)).app m x) (funext fun i => ?_))
      refine (extend_second (T := ⟨0⟩) _ i).trans ?_
      exact congrArg (second ⟨0⟩ ⟨0⟩) (Subsingleton.elim (α := Fin 1) i 0)
    · have e : first ⟨0⟩ ⟨0⟩ = point (S := ⟨1⟩) 0 :=
        funext fun i => congrArg (first ⟨0⟩ ⟨0⟩) (Subsingleton.elim (α := Fin 1) i 0)
      rw [← e]
      exact hA.isHomotopyPullback_vertexToDiag ⟨0⟩
  have := fibration_hoPullback_fst (𝟙 W) Br
  have := kanComplex_hoPullback (𝟙 W) Br
  have sq := isPullback_hoPullback_map_fst Br (𝟙 W) Br
  have hδf : δ ≫ hoPullback.fst (𝟙 W) Br = diag.map (restrictFirst A ⟨0⟩) ≫ w :=
    hoPullback.mk_fst _ _ _ _ _
  have hc : (t ≫ δ) ≫ hoPullback.fst (𝟙 W) Br = (A.map (point (S := ⟨1⟩) 0).op ≫ v) ≫ Br := by
    rw [Category.assoc, hδf, Category.assoc, h, ← Category.assoc, top.1, Category.assoc]
  refine ⟨sq.lift _ _ hc, top.isWeakEquivalence_of_map
    (isHomotopyPullback_of_isPullback_of_fibration_left sq) hδ hv hw (sq.lift_fst _ _ hc).symm
      (sq.lift_snd _ _ hc).symm hδf.symm h.symm, sq.lift_snd _ _ hc, ?_⟩
  have hs := congrArg (· ≫ hoPullback.snd (𝟙 W) Br) (sq.lift_fst _ _ hc)
  simp only [Category.assoc, hoPullback.map_snd, Category.comp_id] at hs
  rw [hs, hoPullback.mk_snd, ← Category.assoc, ht]

end RefinedNotions.WittSpace
