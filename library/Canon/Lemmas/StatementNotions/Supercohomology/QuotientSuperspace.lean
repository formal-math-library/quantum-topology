import Canon.Lemmas.StatementNotions.Supercohomology.SimplicialSuperspaces

/-!
# Quotients of superspaces

## Main definitions

* `HigherFusion.Superspace.Congruence`: equivalence relations that respect the structure of a
  superspace.
* `HigherFusion.Superspace.Congruence.quotient`: the quotient by one.
-/

universe u

open CategoryTheory HigherCat

namespace HigherFusion.Superspace

/-- An equivalence relation on the simplices of a superspace that its structure respects. -/
structure Congruence (X : Superspace.{u}) where
  /-- The relation. -/
  setoid (n : SimplexCategoryᵒᵖ) : Setoid (X.X.obj n)
  map {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) {x y : X.X.obj m} :
    (setoid m).r x y → (setoid n).r (X.X.map θ x) (X.X.map θ y)
  smul {n : SimplexCategoryᵒᵖ} (z : BZTwo.{u}.X.obj n) {x y : X.X.obj n} :
    (setoid n).r x y → (setoid n).r (smulApp BZTwo.X X.X z x) (smulApp BZTwo.X X.X z y)

namespace Congruence

variable {X Y : Superspace.{u}} (r : X.Congruence)

/-- The quotient by an equivalence relation. -/
noncomputable def quotient : Superspace.{u} where
  X :=
    { obj n := Quotient (r.setoid n)
      map θ := ↾Quotient.map (X.X.map θ) fun _ _ => r.map θ
      map_id n := by
        ext ⟨x⟩
        exact congrArg (Quotient.mk _) (Functor.map_id_apply X.X n x)
      map_comp θ η := by
        ext ⟨x⟩
        exact congrArg (Quotient.mk _) (Functor.map_comp_apply X.X θ η x) }
  mod :=
    { smul :=
        { app := fun n => ↾fun x =>
            Quotient.map (smulApp BZTwo.X X.X x.1) (fun _ _ => r.smul x.1) x.2
          naturality := fun m n θ => by
            ext ⟨z, ⟨x⟩⟩
            exact congrArg (Quotient.mk _) (map_smulApp BZTwo.X X.X θ z x).symm }
      one_smul := by
        ext n ⟨_, ⟨x⟩⟩
        exact congrArg (Quotient.mk _) (oneApp_smulApp BZTwo.X X.X x)
      mul_smul := by
        ext n ⟨⟨z, z'⟩, ⟨x⟩⟩
        exact congrArg (Quotient.mk _) (mulApp_smulApp BZTwo.X X.X z z' x) }

/-- The projection to the quotient. -/
noncomputable def toQuotient : X ⟶ r.quotient where
  hom := { app := fun n => ↾Quotient.mk (r.setoid n) }
  isModHom := (isModHom_iff_smulApp _ _ _ _).2 fun n z x => rfl

/-- A map from the quotient. -/
noncomputable def desc (f : X ⟶ Y)
    (h : ∀ {n} {x y : X.X.obj n}, (r.setoid n).r x y → f.hom.app n x = f.hom.app n y) :
    r.quotient ⟶ Y where
  hom :=
    { app := fun n => ↾Quotient.lift (f.hom.app n) fun _ _ => h
      naturality := fun m n θ => by
        ext ⟨x⟩
        exact NatTrans.naturality_apply f.hom θ x }
  isModHom := (isModHom_iff_smulApp _ _ _ _).2 fun n z x => by
    induction x using Quotient.inductionOn with | h x
    exact hom_smulApp f z x

end Congruence

end HigherFusion.Superspace
