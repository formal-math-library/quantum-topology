/-
The semisimple quotient of the tilting modules, from the criterion for the quantum dimension.
-/
import Canon.Lemmas.Tilting.Fusion.Recognition
import Canon.Lemmas.Tilting.Spherical
import Canon.Lemmas.Tilting.General.Indecomposable
import Canon.Lemmas.Tilting.General.HighestWeightIso

/-!
# The semisimple quotient of the tilting modules: the assembly

Let `C` be a Cartan datum of finite type and `ζ` a nonzero complex number.  The category of
tilting modules of the restricted quantum group at `ζ` is spherical
(`Tilting.isSpherical_isTilting`), additive and idempotent complete, and every tilting module
without idempotents is an indecomposable tilting module of a dominant highest weight
(`Tilting.exists_isIndecomposableTilting_of_isFiniteType`), determined by that weight up to
isomorphism (`Tilting.nonempty_iso_of_isIndecomposableTilting_of_isFiniteType`).

`Tilting.isFusion_quotient_negligible_of_forall_dim_ne_zero_iff` draws the structure of the
quotient by the negligible morphisms from one hypothesis, a criterion for the quantum
dimension: a finite set `A` of dominant weights such that an indecomposable tilting module of
highest weight `x` exists for every dominant `x` and has nonzero dimension exactly when `x`
belongs to `A`.  Then the quotient is a fusion category
(`Tilting.isFusion_quotient_negligible_of_finite`) whose simple objects are the classes of the
indecomposable tilting modules with highest weight in `A`, without repetition
(`Tilting.simple_quotient_obj`, `Tilting.nonempty_iso_of_nonempty_iso_quotient_obj`,
`Tilting.exists_iso_quotient_obj_of_simple`, `Tilting.eq_of_isIndecomposableTilting_of_iso`).
For a root of unity `A` is the Weyl alcove, by Andersen's criterion.
-/

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- **The semisimple quotient of the tilting modules, from the criterion for the quantum
dimension.**  Let `C` be a Cartan datum of finite type and `ζ` a nonzero complex number, and
let `A` be a finite set of dominant weights such that for every dominant weight `x` there is an
indecomposable tilting module of highest weight `x`, and such a module has nonzero dimension
exactly when `x` belongs to `A`.  Then the tilting modules form a spherical category, its
quotient by the negligible morphisms is spherical and is a fusion category, and the simple
objects of the quotient are, up to isomorphism and without repetition, the classes of the
indecomposable tilting modules with highest weight in `A`. -/
theorem isFusion_quotient_negligible_of_forall_dim_ne_zero_iff [Fact C.IsFiniteType] (ζ : ℂˣ)
    [Fact (∀ M, isTilting C ζ M → isTilting C ζ Mᘁ)] [(isTilting C ζ).IsMonoidal]
    {A : Set (I → ℤ)} (hA : A.Finite) (hdom : ∀ x ∈ A, C.IsDominant x)
    (h : ∀ x : I → ℤ, C.IsDominant x →
      (∃ T : (isTilting C ζ).FullSubcategory, IsIndecomposableTilting C ζ x T.obj) ∧
      ∀ T : (isTilting C ζ).FullSubcategory, IsIndecomposableTilting C ζ x T.obj →
        (PivotalCategoryB.dim T ≠ 0 ↔ x ∈ A)) :
    IsSpherical (isTilting C ζ).FullSubcategory ∧
      IsSpherical (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient ∧
      TensorCat.IsFusion ℂ (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient ∧
      (∀ x ∈ A,
        (∃ T : (isTilting C ζ).FullSubcategory, IsIndecomposableTilting C ζ x T.obj) ∧
        ∀ T : (isTilting C ζ).FullSubcategory, IsIndecomposableTilting C ζ x T.obj →
          Simple ((TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T)) ∧
      (∀ x ∈ A, ∀ y ∈ A, ∀ T T' : (isTilting C ζ).FullSubcategory,
        IsIndecomposableTilting C ζ x T.obj → IsIndecomposableTilting C ζ y T'.obj →
        Nonempty ((TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T ≅
          (TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T') →
        x = y) ∧
      ∀ X : (TensorIdeal.negligible ℂ (isTilting C ζ).FullSubcategory).Quotient, Simple X →
        ∃ x ∈ A, ∃ T : (isTilting C ζ).FullSubcategory,
          IsIndecomposableTilting C ζ x T.obj ∧ Nonempty (X ≅ (TensorIdeal.negligible ℂ
            (isTilting C ζ).FullSubcategory).quotientMonoidalFunctor.1.obj T) := by
  have hC : C.IsFiniteType := Fact.out
  have hS : IsSpherical (isTilting C ζ).FullSubcategory := isSpherical_isTilting C ζ
  -- an indecomposable tilting module has a dominant highest weight
  have hhw : ∀ T : (isTilting C ζ).FullSubcategory,
      (Nontrivial T.obj.V ∧ ∀ e : T.obj ⟶ T.obj, e ≫ e = e → e = 0 ∨ e = 𝟙 T.obj) →
      ∃ x : I → ℤ, IsIndecomposableTilting C ζ x T.obj ∧ C.IsDominant x := fun T hT => by
    obtain ⟨x, hx, hxd, -⟩ := exists_isIndecomposableTilting_of_isFiniteType C ζ hC
      T.property hT.1 hT.2
    exact ⟨x, hx, hxd⟩
  refine ⟨hS, TensorIdeal.quotient_isSpherical _, ?_, fun x hx => ⟨(h x (hdom x hx)).1,
    fun T hT => ?_⟩, fun x hx y hy T T' hT hT' hiso => ?_, fun X hX => ?_⟩
  · classical
    choose τ hτ using fun x (hx : C.IsDominant x) => (h x hx).1
    refine isFusion_quotient_negligible_of_finite C ζ
      ⟨(fun x : I → ℤ => if hx : C.IsDominant x then τ x hx else 𝟙_ _) '' A, hA.image _,
        fun T hT hdim => ?_⟩
    obtain ⟨x, hx, hxd⟩ := hhw T hT
    have hxa := ((h x hxd).2 T hx).1 hdim
    obtain ⟨e⟩ := nonempty_iso_of_isIndecomposableTilting_of_isFiniteType C ζ hC hx (hτ x hxd)
    exact ⟨τ x hxd, ⟨x, hxa, dif_pos hxd⟩, ⟨(isTilting C ζ).isoMk e⟩⟩
  · exact simple_quotient_obj C ζ T hT.2.1 (((h x (hdom x hx)).2 T hT).2 hx)
  · obtain ⟨e⟩ := nonempty_iso_of_nonempty_iso_quotient_obj C ζ T T' hT.2.1 hT'.2.1
      (((h x (hdom x hx)).2 T hT).2 hx) hiso
    exact eq_of_isIndecomposableTilting_of_iso C ζ hT hT' ((ObjectProperty.ι _).mapIso e)
  · obtain ⟨T, hT, hdim, hiso⟩ := exists_iso_quotient_obj_of_simple C ζ X hX
    obtain ⟨x, hx, hxd⟩ := hhw T hT
    exact ⟨x, ((h x hxd).2 T hx).1 hdim, T, hx, hiso⟩

end Tilting
