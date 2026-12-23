import Canon.Lemmas.LanglandsSatake.Convolution.ExtAction

/-!
# Inverse images of classes and exact functors

An exact functor identifies the extensions of `V` by `T` with the extensions of the image of `V` by
an object `W`, and another one does so for `T'`. Let a third exact functor relate both, and let it
be surjective on the extensions by `W`. Then the inverse image under a map `T' ⟶ T` is surjective on
the extensions of `V`.

## Main results

* `WebsterWilliamson.Resolution.exists_mk₀_comp_eq`
-/

universe w w₁ w₂

open CategoryTheory Limits Abelian

namespace WebsterWilliamson.Resolution

variable {A D D' : Type*} [Category* A] [Category* D] [Category* D'] [Abelian A] [Abelian D]
  [Abelian D'] [HasExt.{w} A] [HasExt.{w₁} D] [HasExt.{w₂} D'] [EnoughInjectives A] {E : A ⥤ D}
  {P : D ⥤ D'} {E' : A ⥤ D'} [E.Additive] [P.Additive] [E'.Additive] [PreservesFiniteLimits E]
  [PreservesFiniteColimits E] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  [PreservesFiniteLimits E'] [PreservesFiniteColimits E'] (i : E ⋙ P ⟶ E') {T T' V : A} {W : D}
  {u : W ⟶ E.obj T} {u' : P.obj W ⟶ E'.obj T'} {g : T' ⟶ T} {n : ℕ}

/-- The inverse image under a map `g` is surjective on the extensions of `V`, if the inverse image
under the functor `P` is surjective on the corresponding extensions. -/
theorem exists_mk₀_comp_eq [IsIso (i.app V)] (h : u' ≫ E'.map g = P.map u ≫ i.app T)
    (hu : Function.Surjective fun x : Ext T V n ↦
      (Ext.mk₀ u).comp (x.mapExactFunctor E) (zero_add n))
    (hu' : Function.Injective fun x : Ext T' V n ↦
      (Ext.mk₀ u').comp (x.mapExactFunctor E') (zero_add n))
    (hP : Function.Surjective fun x : Ext W (E.obj V) n ↦ x.mapExactFunctor P) (x : Ext T' V n) :
    ∃ y : Ext T V n, (Ext.mk₀ g).comp y (zero_add n) = x := by
  have : PreservesFiniteLimits (E ⋙ P) := comp_preservesFiniteLimits E P
  have : PreservesFiniteColimits (E ⋙ P) := comp_preservesFiniteColimits E P
  let x' := (Ext.mk₀ u').comp (x.mapExactFunctor E') (zero_add n)
  obtain ⟨z, hz⟩ := hP (x'.comp (Ext.mk₀ (inv (i.app V))) (add_zero n))
  obtain ⟨y, rfl⟩ := hu z
  refine ⟨y, hu' ?_⟩
  have h₁ := ExtExternal.mapExactFunctor_naturality i y
  rw [LanglandsSatake.ExtAction.mapExactFunctor_comp_functor E P y] at h₁
  have h₂ : ((((Ext.mk₀ u).comp (y.mapExactFunctor E) (zero_add n)).mapExactFunctor P).comp
      (Ext.mk₀ (i.app V)) (add_zero n)) = x' := by
    refine (congrArg (Ext.comp · (Ext.mk₀ (i.app V)) (add_zero n)) hz).trans ?_
    rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, IsIso.inv_hom_id, Ext.comp_mk₀_id]
  refine Eq.trans ?_ h₂
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  rw [Ext.mk₀_comp_mk₀_assoc, h, Ext.comp_assoc_of_third_deg_zero]
  refine (Ext.mk₀_comp_mk₀_assoc _ _ _).symm.trans ?_
  exact congrArg (Ext.comp (Ext.mk₀ (P.map u)) · (zero_add n)) h₁.symm

end WebsterWilliamson.Resolution
