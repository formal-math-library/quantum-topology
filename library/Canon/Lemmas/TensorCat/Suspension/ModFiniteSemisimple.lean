/-
Finite semisimple module categories form a finite semisimple 2-category.
-/
import Canon.Lemmas.Bicategory.SimpleObjectFiniteness.Finite
import Canon.Lemmas.TensorCat.Suspension.ModAdjoints
import Canon.Lemmas.TensorCat.Suspension.ModDirectSums
import Canon.Lemmas.TensorCat.Suspension.ModHoms
import Canon.Lemmas.TensorCat.Suspension.ModSplitting
import Canon.Lemmas.TensorCat.Suspension.UnitObject

/-!
# The 2-category of finite semisimple module categories is finite semisimple

Over an algebraically closed field of characteristic zero the finite semisimple right module
categories of a multifusion category form a finite semisimple 2-category
(`CategoryTheory.SemisimpleModuleCat.isFiniteSemisimpleTwoCategory`).

Route: every object with a non-zero identity receives a non-zero module functor from the regular
module category, the action on a non-zero object, so there are finitely many simple objects by
`CategoryTheory.Bicategory.finite_equivalenceClasses_of_forall_exists_hom`.
-/

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory MonoidalRightAction Limits

open scoped MonoidalRightAction

namespace CategoryTheory.SemisimpleModuleCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] (A : Type (max u v)) [Category.{v} A]
  [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  [TensorCat.IsMultifusion k A]

omit [IsAlgClosed k] [CharZero k] in
/-- An object with non-zero identity receives a non-zero 1-morphism from the regular module
category. -/
theorem exists_hom_from_regular (b : SemisimpleModuleCat.{v, max u v} k A) (hb : ¬ IsZero (𝟙 b)) :
    haveI : TensorCat.IsSemisimple A := TensorCat.IsMultifusion.toIsSemisimple (k := k)
    ∃ f : TensorCat.Suspension.regular k A ⟶ b, ¬ IsZero f := by
  have : TensorCat.IsSemisimple A := TensorCat.IsMultifusion.toIsSemisimple (k := k)
  obtain ⟨m, hm⟩ : ∃ m : b.carrier, ¬ IsZero m := by
    by_contra! hall
    exact hb ((IsZero.iff_id_eq_zero _).2 (hom₂_ext fun m => (hall m).eq_of_src _ _))
  let _ := (TensorCat.Suspension.regular k A).action
  let lin : (actionLeft A m).RightLinear A :=
    { μᵣ := fun x a => (αᵣ m x a).inv
      δᵣ := fun x a => (αᵣ m x a).hom
      μᵣ_comp_δᵣ := fun x a => (αᵣ m x a).inv_hom_id
      δᵣ_comp_μᵣ := fun x a => (αᵣ m x a).hom_inv_id
      μᵣ_naturality_left := fun f a => by
        change (m ⊴ᵣ f) ⊵ᵣ a ≫ (αᵣ m _ a).inv = (αᵣ m _ a).inv ≫ m ⊴ᵣ (f ▷ a)
        simp
      μᵣ_naturality_right := fun x {a a'} g => by
        change (m ⊙ᵣ x) ⊴ᵣ g ≫ (αᵣ m x a').inv = (αᵣ m x a).inv ≫ m ⊴ᵣ (x ◁ g)
        simp
      δᵣ_naturality_left := fun f a => by
        change m ⊴ᵣ (f ▷ a) ≫ (αᵣ m _ a).hom = (αᵣ m _ a).hom ≫ (m ⊴ᵣ f) ⊵ᵣ a
        simp
      δᵣ_naturality_right := fun x {a a'} g => by
        change m ⊴ᵣ (x ◁ g) ≫ (αᵣ m x a').hom = (αᵣ m x a).hom ≫ (m ⊙ᵣ x) ⊴ᵣ g
        simp
      μᵣ_associativity := fun x a a' => by
        change (αᵣ m x (a ⊗ a')).inv ≫ m ⊴ᵣ (α_ x a a').inv =
          (αᵣ (m ⊙ᵣ x) a a').hom ≫ (αᵣ m x a).inv ⊵ᵣ a' ≫ (αᵣ m (x ⊗ a) a').inv
        rw [Iso.inv_comp_eq, ← cancel_epi (m ⊴ᵣ (α_ x a a').hom), actionHomRight_hom_inv,
          reassoc_of% (MonoidalRightAction.actionHom_associator x a a' m),
          hom_inv_actionHomLeft_assoc, Iso.hom_inv_id]
      μᵣ_unitality := fun x => by
        change (ρᵣ (m ⊙ᵣ x)).hom = (αᵣ m x (𝟙_ A)).inv ≫ m ⊴ᵣ (ρ_ x).hom
        simp
      δᵣ_associativity := fun x a a' => by
        change (αᵣ m x (a ⊗ a')).hom ≫ (αᵣ (m ⊙ᵣ x) a a').hom =
          m ⊴ᵣ (α_ x a a').inv ≫ (αᵣ m (x ⊗ a) a').hom ≫ (αᵣ m x a).hom ⊵ᵣ a'
        simp [← cancel_epi (m ⊴ᵣ (α_ x a a').hom)]
      δᵣ_unitality_inv := fun x => by
        change (ρᵣ (m ⊙ᵣ x)).inv = m ⊴ᵣ (ρ_ x).inv ≫ (αᵣ m x (𝟙_ A)).hom
        rw [← cancel_epi (ρᵣ[A] (m ⊙ᵣ x)).hom, Iso.hom_inv_id, ← cancel_epi (αᵣ m x (𝟙_ A)).hom,
          ← MonoidalRightAction.actionHom_rightUnitor_assoc,
          actionHomRight_hom_inv_assoc, Category.comp_id] }
  have : (actionLeft A m).Additive :=
    ⟨fun {x y f g} => IsLinearRightAction.actionHomRight_add (k := k) m f g⟩
  have : (actionLeft A m).Linear k :=
    ⟨fun f r => IsLinearRightAction.actionHomRight_smul r m f⟩
  let F : TensorCat.Suspension.regular k A ⟶ b :=
    { functor := actionLeft A m
      rightLinear := lin
      isRightExactLinear := ⟨inferInstance, inferInstance,
        TensorCat.preservesFiniteColimits_of_isSemisimple_of_isLocallyFinite k _⟩ }
  refine ⟨F, fun h0 => hm ?_⟩
  have h := congrArg (fun t : F ⟶ F => t.1.app (𝟙_ A)) ((IsZero.iff_id_eq_zero _).1 h0)
  exact IsZero.of_iso ((IsZero.iff_id_eq_zero (m ⊙ᵣ 𝟙_ A)).2 h) (ρᵣ m).symm

/-- Over an algebraically closed field of characteristic zero those module categories of a multifusion
category which are finite semisimple form a finite semisimple 2-category. -/
theorem isFiniteSemisimpleTwoCategory :
    haveI := locallyLinear.{v, max u v} (k := k) (A := A)
    Bicategory.IsFiniteSemisimpleTwoCategory (SemisimpleModuleCat.{v, max u v} k A) k := by
  have := locallyLinear.{v, max u v} (k := k) (A := A)
  have : TensorCat.IsSemisimple A := TensorCat.IsMultifusion.toIsSemisimple (k := k)
  have hbi : ∀ M N : SemisimpleModuleCat.{v, max u v} k A, HasFiniteBiproducts (M ⟶ N) :=
    fun M N =>
      haveI := (isFiniteAbelian_and_isSemisimple_hom M N).1
      TensorCat.IsLocallyFinite.hasFiniteBiproducts k (M ⟶ N)
  refine ⟨linearIsFiniteSemisimple_hom, fun F => hasAdjoints F, hasFiniteDirectSums k A hbi,
    separableMonadsSplit k A, ?_⟩
  exact Bicategory.finite_equivalenceClasses_of_forall_exists_hom
    linearIsFiniteSemisimple_hom (fun F => hasAdjoints F) (TensorCat.Suspension.regular k A)
    fun b hb => exists_hom_from_regular k A b (Simple.not_isZero (𝟙 b))

end CategoryTheory.SemisimpleModuleCat
