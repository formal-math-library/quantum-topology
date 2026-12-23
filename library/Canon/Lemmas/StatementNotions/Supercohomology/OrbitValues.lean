import Canon.Lemmas.StatementNotions.Supercohomology.FreeOrbit
import Canon.Lemmas.StatementNotions.Supercohomology.ReachedComponents

/-!
# Classes of maps on orbits

The orbits in a superspace `X` are the maps to it from `Bℤ/2` with its action on itself, one for
each vertex.  Two classes of maps from `X` to a Kan complex have their values in the same components
if and only if they agree on all orbits.

* `StatementNotions.values_eq_iff`: this comparison.
-/

open CategoryTheory Simplicial Opposite HigherCat HigherFusion

universe u

namespace StatementNotions

/-- The class of a map from a free orbit is determined by the component of its value. -/
theorem FreeOrbit.ext_values {X Y : Superspace.{u}} [SSet.KanComplex Y.X] (o : FreeOrbit X)
    {a b : SSet.π₀ (Superspace.mapSpace X Y)}
    (h : Superspace.values a (fun _ => oneApp BZTwo.X _, o.vertex) =
      Superspace.values b (fun _ => oneApp BZTwo.X _, o.vertex)) : a = b := by
  have key (a : SSet.π₀ (Superspace.mapSpace X Y)) : SSet.mapπ₀ o.orbitMap
      (Superspace.values a (fun _ => oneApp BZTwo.X _, o.vertex)) = a := by
    induction a with | mk a
    exact o.mapπ₀_orbitMap_mk a
  rw [← key a, h, key]

/-- The group `Bℤ/2` with its action on itself, in the next universe, is a free orbit. -/
noncomputable def freeOrbitRegular :
    FreeOrbit (Superspace.lift.obj (Mod.regular BZTwo.{u}.X)) where
  vertex := ⟨oneApp BZTwo.X _⟩
  back :=
    { app := fun _ => ↾fun z => z.down ⋙ ParityCat.raise
      naturality := fun _ _ _ => rfl }
  back_smul _ _ := rfl
  smul_back x := congrArg ULift.up (mulApp_self x.down)

variable {X : Superspace.{u}}

/-- The orbit of a vertex. -/
noncomputable def orbit (x : X.X _⦋0⦌) : Mod.regular BZTwo.{u}.X ⟶ X where
  hom :=
    { app := fun n => ↾fun z => smulApp BZTwo.X X.X z (X.X.map (n.unop.const ⦋0⦌ 0).op x)
      naturality := fun n m θ => by
        ext z
        refine Eq.trans ?_ (map_smulApp BZTwo.X X.X θ z _).symm
        exact congrArg (smulApp BZTwo.X X.X _)
          (Functor.map_comp_apply X.X (n.unop.const ⦋0⦌ 0).op θ x) }
  isModHom := (isModHom_iff_smulApp _ _ _ _).2 fun _ _ _ => mulApp_smulApp _ _ _ _ _

/-- **Classes have their values in the same components** if and only if they agree on orbits. -/
theorem values_eq_iff {K : Superspace.{u + 1}} [SSet.KanComplex K.X]
    {a b : SSet.π₀ (Superspace.mapSpace (Superspace.lift.obj X) K)} :
    Superspace.values a = Superspace.values b ↔ ∀ o : Mod.regular BZTwo.{u}.X ⟶ X,
      SSet.mapπ₀ (Superspace.mapSpacePre (Superspace.lift.map o) K) a =
        SSet.mapπ₀ (Superspace.mapSpacePre (Superspace.lift.map o) K) b := by
  have hv (o : Mod.regular BZTwo.{u}.X ⟶ X) (e)
      (a : SSet.π₀ (Superspace.mapSpace (Superspace.lift.obj X) K)) :=
    Superspace.values_pre (Superspace.lift.map o) a (e, freeOrbitRegular.vertex)
  refine ⟨fun h o => freeOrbitRegular.ext_values ?_, fun h => funext fun ⟨e, x⟩ => ?_⟩
  · exact (hv o _ a).trans ((congrFun h _).trans (hv o _ b).symm)
  · have hx : (Superspace.lift.map (orbit x.down)).hom.app _ freeOrbitRegular.vertex = x := by
      refine congrArg ULift.up ((oneApp_smulApp BZTwo.X X.X _).trans ?_)
      rw [Subsingleton.elim (SimplexCategory.const _ _ _) (𝟙 _), op_id, Functor.map_id_apply]
    have := (hv (orbit x.down) e a).symm.trans
      ((congrArg (Superspace.values · _) (h (orbit x.down))).trans (hv (orbit x.down) e b))
    rwa [hx] at this

end StatementNotions
