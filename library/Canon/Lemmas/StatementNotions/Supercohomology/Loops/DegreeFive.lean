import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.UliftFibration
import Canon.Lemmas.StatementNotions.Supercohomology.Loops.ContractibleSquare
import Canon.Lemmas.StatementNotions.Supercohomology.NaturalSum

/-!
# A superspace of degree five for supercohomology

The superspace `Σ⁴SH` has a delooping if it is the fibre product of two contractible superspaces
over a Kan complex.  The classes of maps to it are then loops at constant maps, and the composition
of loops is a natural operation on supercohomology classes with a unit.  Every such operation is
isomorphic to the sum.

## Main results

* `StatementNotions.nonempty_delooping_supercohomologyFour`: the delooping.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherFusion HomotopicalAlgebra SatakeTheory.AnimatedEquivalence
open scoped SSet.modelCategoryQuillen

namespace StatementNotions

instance {X : Superspace.{0}} [SSet.KanComplex X.X] : SSet.KanComplex (Superspace.lift.obj X).X :=
  CobordismGeneral.Localisation.kanComplex_ulift X.X

/-- A contractible superspace is contractible in the next universe. -/
theorem isWeakEquivalence_toUnit_lift {D : Superspace.{0}} (hD : IsWeakEquivalence (toUnit D.X)) :
    IsWeakEquivalence (toUnit (Superspace.lift.obj D).X) := by
  let P := SSet.uliftFunctor.{1, 0}.obj (𝟙_ SSet.{0})
  have (n : SimplexCategoryᵒᵖ) : Subsingleton (P.obj n) :=
    inferInstanceAs (Subsingleton (ULift PUnit))
  have := isIso_toUnit_of_subsingleton (X := P) ⟨⟨⟩⟩
  exact (isWeakEquivalence_toUnit_iff (isWeakEquivalence_uliftFunctor_map hD)).2
    (isWeakEquivalence_of_isIso _)

/-- **Supercohomology has a superspace of degree five** if `Σ⁴SH` is the fibre product of two
contractible superspaces, one of them fibred, over some Kan complex. -/
theorem nonempty_delooping_supercohomologyFour {D Z W : Superspace.{0}} [SSet.KanComplex D.X]
    [SSet.KanComplex Z.X] [SSet.KanComplex W.X] {f : supercohomologySpace ⟶ D}
    {g : supercohomologySpace ⟶ Z} {p : D ⟶ W} {z : Z ⟶ W} [Fibration p.hom]
    (h : IsPullback f.hom g.hom p.hom z.hom) (hD : IsWeakEquivalence (toUnit D.X))
    (hZ : IsWeakEquivalence (toUnit Z.X)) :
    Nonempty (Delooping (supercohomologyFour ⋙ AddCommGrpCat.uliftFunctor.{1, 0})) := by
  have h' : IsPullback (Superspace.lift.map f).hom (Superspace.lift.map g).hom
    (Superspace.lift.map p).hom (Superspace.lift.map z).hom :=
    .of_forall_isPullback_app fun n => (h.app n).map CategoryTheory.uliftFunctor.{1, 0}
  have : Fibration (Superspace.lift.map p).hom := fibration_uliftFunctor_map p.hom
  have hc : Superspace.lift.map f ≫ Superspace.lift.map p =
    Superspace.lift.map g ≫ Superspace.lift.map z := Mod.Hom.ext h'.w
  obtain ⟨V, _, o, e, he⟩ := exists_equiv_aut_constMap hc
    (isWeakEquivalence_lift_mapSpacePost hc h') (isWeakEquivalence_toUnit_lift hD)
    (isWeakEquivalence_toUnit_lift hZ) (Superspace.raiseMap (zeroMap _))
  obtain ⟨l, hl⟩ := Superspace.exists_equiv_lift supercohomologySpace
  let E (X : Superspace.{0}) := (l X).trans (e (Superspace.lift.obj X))
  have hE {X Y : Superspace.{0}} (φ : X ⟶ Y) (a) :
      E X (SSet.mapπ₀ (Superspace.mapSpacePre φ supercohomologySpace) a) =
        (mapCatPre (Superspace.lift.map φ) V).mapAut (constMap o _) (E Y a) :=
    (congrArg (e _) (hl φ a)).trans (he _ _)
  obtain ⟨θ, hθ, hθ'⟩ := exists_equiv_sum (m := fun X a b => (E X).symm (E X a * E X b))
    (fun {X Y} φ a b => by
      rw [Equiv.symm_apply_eq, hE, hE, hE, Equiv.apply_symm_apply, map_mul]
      rfl)
    (u := fun X => (E X).symm 1) (fun {X Y} φ => by
      rw [Equiv.eq_symm_apply, hE, Equiv.apply_symm_apply, map_one]
      rfl)
    (fun X a => by simp) fun X a => by simp
  have hadd (X) (a b) : E X ((θ X).symm (a + b)) = E X ((θ X).symm a) * E X ((θ X).symm b) := by
    rw [← Equiv.eq_symm_apply, Equiv.symm_apply_eq, hθ']
    simp
  have hmap {X Y : Superspace.{0}} (φ : X ⟶ Y) (a) :
      (θ X).symm (SSet.mapπ₀ (Superspace.mapSpacePre φ supercohomologySpace) a) =
        SSet.mapπ₀ (Superspace.mapSpacePre φ supercohomologySpace) ((θ Y).symm a) := by
    rw [Equiv.symm_apply_eq, hθ, Equiv.apply_symm_apply]
  exact ⟨{
    space := V
    zero := o
    loops := fun X => .mk' (Equiv.ulift.trans ((θ X).symm.trans ((E X).trans Additive.ofMul)))
      fun a b => congrArg Additive.ofMul (hadd X a.down b.down)
    loops_map := fun {X Y} φ a =>
      congrArg Additive.ofMul ((congrArg (E X) (hmap φ a.down)).trans (hE φ _)) }⟩

end StatementNotions
