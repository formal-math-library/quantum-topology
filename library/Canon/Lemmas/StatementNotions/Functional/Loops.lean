/-
Endomorphisms of an identity 1-cell through a 1-cell with a two-sided adjoint.
-/
import Canon.Lemmas.StatementNotions.Functional.Normal

/-!
# Endomorphisms through the unit

Let the unit `u : 1 ⟶ P` of a pseudomonoid have an adjoint `r` on both sides.  The composite
`1 ⟶ r ≫ u ⟶ 1` acts on the models of the images of `P`.  If the unit object of a model has scalar
endomorphisms, then it does not act on it by zero.

## Main results

* `StatementNotions.Functional.endHom_ne_zero`: the action on a value of `u`.
* `StatementNotions.Functional.Model.endHom_unit_ne_zero`: the action on the unit object of a model.
-/

open CategoryTheory Bicategory CategoryTheory.FinSemisimpleLinCat
  CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat

universe w₁ v₁ u₁ w v u

noncomputable section

namespace StatementNotions.Functional

/-- For an object `p` whose image under a functor `U` with an adjoint `E` on both sides has scalar
endomorphisms, the composite `U p ⟶ U E U p ⟶ U p` is not zero if `E U p` is a sum of copies
of `p`. -/
theorem unit_comp_counit_ne_zero {k : Type w} [Field k] {C D : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [Category.{v} D] [Preadditive D] [Linear k D] {U : C ⥤ D}
    {E : D ⥤ C} [E.Additive] [E.Linear k] (a : U ⊣ E) (a' : E ⊣ U) {p : C}
    (hp : 𝟙 (E.obj (U.obj p)) ∈ through k p (E.obj (U.obj p))) (hs : IsScalarObject k (U.obj p))
    (h : 𝟙 (U.obj p) ≠ 0) : a'.unit.app (U.obj p) ≫ a.counit.app (U.obj p) ≠ 0 := by
  let η : p ⟶ E.obj (U.obj p) := a.unit.app p
  let ε : U.obj (E.obj (U.obj p)) ⟶ U.obj p := a.counit.app (U.obj p)
  let η' : U.obj p ⟶ U.obj (E.obj (U.obj p)) := a'.unit.app (U.obj p)
  have h₁ : U.map η ≫ ε = 𝟙 _ := a.left_triangle_components p
  have h₂ : η' ≫ U.map (a'.counit.app p) = 𝟙 _ := a'.right_triangle_components p
  obtain ⟨x, hx⟩ : ∃ x : E.obj (U.obj p) ⟶ p, x ≫ η = 𝟙 _ := by
    have h₃ : through k p (E.obj (U.obj p)) ≤
        LinearMap.range (Linear.rightComp k (E.obj (U.obj p)) η) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨x, b, rfl⟩
      obtain ⟨t, ht⟩ := hs ((a.homEquiv _ _).symm b)
      rw [Equiv.symm_apply_eq] at ht
      exact ⟨t • x, by simp [ht, a.homEquiv_unit, E.map_smul, η]⟩
    exact h₃ hp
  intro h₃
  have h₄ : η' = 0 := by
    have h₅ : η' ≫ U.map x ≫ U.map η ≫ ε = 0 := by
      rw [← U.map_comp_assoc, hx, U.map_id, Category.id_comp]
      exact h₃
    rw [h₁, Category.comp_id] at h₅
    rw [← Category.comp_id η', ← U.map_id, ← hx, U.map_comp, ← Category.assoc, h₅, Limits.zero_comp]
  exact h (by rw [← h₂, h₄, Limits.zero_comp])

/-- For a 1-cell `u` with an adjoint `r` on both sides, the composite `1 ⟶ r ≫ u ⟶ 1` does not act
by zero on a value of `u` with scalar endomorphisms. -/
theorem endHom_ne_zero {B : Type u₁} [Bicategory.{w₁, v₁} B] {k : Type w} [Field k]
    (F : Pseudofunctor B (FinSemisimpleLinCat.{w, v, u} k)) {o c : B} {p : F.obj o} {u : o ⟶ c}
    {r : c ⟶ o} (a : Bicategory.Adjunction u r) (a' : Bicategory.Adjunction r u)
    (hp : ∀ y : F.obj o, 𝟙 y ∈ through k p y) (hs : IsScalarObject k (point F p u))
    (h : 𝟙 (point F p u) ≠ 0) : endHom F (a'.unit ≫ a.counit) (point F p u) ≠ 0 := by
  have h₁ := unit_comp_counit_ne_zero (k := k) (functorAdjunction (F.mapAdjunction a))
    (functorAdjunction (F.mapAdjunction a')) (hp _) hs h
  have h₂ : endHom F (a'.unit ≫ a.counit) (point F p u) =
      ((appIso (F.mapId c) (point F p u)).inv ≫ cell F (point F p u) a'.unit ≫
        (pointComp F (point F p u) r u).hom) ≫ (pointComp F (point F p u) r u).inv ≫
          cell F (point F p u) a.counit ≫ (appIso (F.mapId c) (point F p u)).hom := by
    simp [endHom, cell_comp]
  exact fun h₃ => h₁ (h₂.symm.trans h₃)

open MonoidalCategory in
/-- The composite `1 ⟶ r ≫ u ⟶ 1`, for the unit `u` of a pseudomonoid and an adjoint `r` on both
sides, does not act by zero on the unit object of a model if this has scalar endomorphisms. -/
theorem Model.endHom_unit_ne_zero {B : SymMonBicat.{w₁, v₁, u₁}} {k : Type w} [Field k]
    {V : DeligneSymMonBicat.{w, v, u} k} {Z : SymmetricMonoidalHomomorphism B V.toSymMonBicat}
    {P : BalancedPseudomonoid B} {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
    [MonoidalCategory A] [BraidedCategory A] (M : Model Z P A) [M.functor.Full] [M.functor.Faithful]
    [M.functor.Additive] [M.functor.Linear k] {r : P.carrier ⟶ B.monoidal.tensorUnit.unit}
    (a : Bicategory.Adjunction P.one r) (a' : Bicategory.Adjunction r P.one)
    (hs : IsScalarObject k (𝟙_ A)) (h : 𝟙 (𝟙_ A) ≠ 0) :
    endHom (linear Z) (a'.unit ≫ a.counit) (M.functor.obj (𝟙_ A)) ≠ 0 := by
  intro h₁
  refine endHom_ne_zero (linear Z) a a' id_mem_through_generator (fun f => ?_) (fun h₂ => h ?_) ?_
  · obtain ⟨t, ht⟩ := hs (M.functor.preimage (M.unit.hom ≫ f ≫ M.unit.inv))
    refine ⟨t, ?_⟩
    have h₂ := congrArg (fun g => M.unit.inv ≫ M.functor.map g ≫ M.unit.hom) ht
    simpa [M.functor.map_smul] using h₂
  · apply M.functor.map_injective
    rw [M.functor.map_id, M.functor.map_zero, ← M.unit.hom_inv_id, ← Category.id_comp M.unit.inv,
      h₂]
    simp
  · rw [← cancel_epi M.unit.hom, endHom_naturality, h₁]
    simp

end StatementNotions.Functional
