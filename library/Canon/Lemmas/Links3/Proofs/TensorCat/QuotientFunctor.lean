import Canon.Lemmas.SharedLemmasB.Proofs.Spherical
import Canon.Lemmas.TensorCat.NegligibleQuotient
import Canon.Lemmas.TensorCat.QuotientLift
import Canon.Other.Proofs.Lemmas.Category.NegligibleQuotient.Functor

/-!
# The monoidal functor to the quotient by negligible morphisms

The proofs divide a ribbon category by its negligible morphisms directly and give the quotient
functor a monoidal structure, `Canon.NegligibleQuotient.functorCoreMonoidal`.  The official notion
is the quotient monoidal functor of a tensor ideal, here of the ideal of negligible morphisms.  The
two quotients are isomorphic, and the isomorphism carries one monoidal functor to the other.

## Main results

* `Published3.Links.QuotientFunctor.mem_negligible_iff`: the ideal consists of the negligible
  morphisms of the proofs.
* `Published3.Links.QuotientFunctor.exists_monoidal_equivalence`: the two quotient monoidal functors
  agree.
-/

open CategoryTheory MonoidalCategory

namespace Published3.Links.QuotientFunctor

universe v u

variable (k : Type*) [Field k] (T : Type u) [Category.{v} T] [Preadditive T] [Linear k T]
  [MonoidalCategory T] [MonoidalPreadditive T] [MonoidalLinear k T] [BraidedCategory T]
  [RightRigidCategory T] [Canon.RibbonCategory T]

/-- The pivotal structure of a ribbon category: the twist followed by the Drinfeld isomorphism, as
an official pivotal structure. -/
@[instance_reducible]
noncomputable def pivotal : PivotalCategoryB T :=
  (SharedLemmasB.Spherical.pivotalEquiv T).symm inferInstance

attribute [local instance] pivotal

omit [Preadditive T] [MonoidalPreadditive T] in
/-- A ribbon category is spherical. -/
theorem isSpherical : CategoryTheory.IsSpherical T :=
  (SharedLemmasB.Spherical.isSpherical_iff (pivotal T)).1 Canon.RibbonCategory.isSpherical

variable {T} in
/-- The negligible morphisms of a ribbon category are the members of its negligible ideal. -/
theorem mem_negligible_iff {X Y : T} (f : X ⟶ Y) :
    f ∈ (TensorIdeal.negligible k T).hom X Y ↔ Canon.IsNegligible f := by
  have := isSpherical T
  rw [TensorIdeal.mem_negligible_iff_forall_leftTrace_comp_eq_zero]
  refine forall_congr' fun g => iff_of_eq (congrArg (· = 0) ?_)
  rw [PivotalCategoryB.leftTrace_comp_comm, CategoryTheory.IsSpherical.leftTrace_eq_rightTrace]
  rfl

/-- **Quotient monoidal functors.**  The official quotient of a linear ribbon category by its
negligible ideal is isomorphic to the quotient of the proofs, by a linear monoidal functor `F` that
is bijective on objects.  The official quotient monoidal functor followed by `F` is the one of the
proofs, with the same monoidal structure: the identities are a monoidal isomorphism between them. -/
theorem exists_monoidal_equivalence :
    let Q := (TensorIdeal.negligible k T).quotientMonoidalFunctor
    let _ := Q.2
    let _ := (Canon.NegligibleQuotient.functorCoreMonoidal (T := T)).toMonoidal
    ∃ (F : (TensorIdeal.negligible k T).Quotient ⥤ Canon.NegligibleQuotient T) (_ : F.Monoidal)
      (h : Q.1 ⋙ F = Canon.NegligibleQuotient.functor T),
      F.Additive ∧ F.Linear k ∧ F.IsEquivalence ∧ Function.Bijective F.obj ∧
        NatTrans.IsMonoidal (eqToHom h) := by
  intro Q _ _
  let I := TensorIdeal.negligible k T
  let G := Canon.NegligibleQuotient.functor T
  have : G.Linear k := Canon.NegligibleQuotient.functor_linear k
  have h {X Y : T} (f : X ⟶ Y) : f ∈ I.hom X Y ↔ G.map f = 0 := by
    rw [mem_negligible_iff, ← G.map_zero, Canon.NegligibleQuotient.map_eq_map_iff, sub_zero]
  let _ := I.liftMonoidal G fun f => (h f).1
  refine ⟨I.lift G fun f => (h f).1, inferInstance, I.quotientFunctor_comp_lift G _,
    inferInstance, inferInstance, I.lift_isEquivalence G _ (fun f => (h f).2)
      (fun g => G.map_surjective g) fun Y => ⟨Y.as, ⟨Iso.refl _⟩⟩,
    ⟨fun X Y h => ?_, fun Y => ⟨I.quotientFunctor.obj Y.as, rfl⟩⟩, ?_⟩
  · exact congrArg (fun Z : Canon.NegligibleQuotient T => I.quotientFunctor.obj Z.as) h
  · refine NatTrans.IsMonoidal.mk ?_ fun X Y => ?_
    · rw [eqToHom_app]
      refine (Category.comp_id _).trans ?_
      rw [Functor.LaxMonoidal.comp_ε]
      exact (Category.comp_id _).trans rfl
    · rw [eqToHom_app, eqToHom_app, eqToHom_app]
      refine (Category.comp_id _).trans ?_
      rw [Functor.LaxMonoidal.comp_μ]
      refine (Category.comp_id _).trans ?_
      refine Eq.trans ?_ (congrArg (· ≫ _) (id_tensorHom_id _ _)).symm
      exact (Category.id_comp _).symm

end Published3.Links.QuotientFunctor
