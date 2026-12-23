import Canon.Lemmas.MainEquivalence.FiniteAction.Truncations

/-!
# Finitely generated groups of maps

A ring acts on an object. The group of maps from another object to it is finitely generated over the
ring if it is a value, in a natural way, of a functor with finitely generated values.

## Main results

* `SatakeTheory.MainEquivalence.exists_finset_closure_eq_top`: generators.
* `SatakeTheory.MainEquivalence.exists_finite_of_natural_addEquiv`: natural equivalences.
-/

universe w

open CategoryTheory

namespace SatakeTheory.MainEquivalence

/-- **Finitely generated modules**, seen by an equivalence. -/
theorem exists_finset_closure_eq_top {A M G : Type*} [Ring A] [AddCommGroup M] [Module A M]
    [Module.Finite A M] [AddCommGroup G] (θ : G ≃+ M) {α : A → G → G}
    (hθ : ∀ a g, θ (α a g) = a • θ g) :
    ∃ s : Finset G, AddSubgroup.closure {g | ∃ f ∈ s, ∃ a, g = α a f} = ⊤ := by
  classical
  obtain ⟨t, ht⟩ := Module.Finite.fg_top (R := A) (M := M)
  refine ⟨t.image θ.symm, eq_top_iff.2 fun g _ => ?_⟩
  have h : ∀ x : M, θ.symm x ∈ AddSubgroup.closure {g | ∃ f ∈ t.image θ.symm, ∃ a, g = α a f} := by
    intro x
    have hx : x ∈ Submodule.span A (t : Set M) := ht ▸ Submodule.mem_top
    refine Submodule.closure_induction (p := fun x _ => θ.symm x ∈ _) ?_ ?_ ?_ hx
    · simp
    · intro x y _ _ hx hy
      rw [map_add]
      exact add_mem hx hy
    · intro a x hx
      refine AddSubgroup.subset_closure ⟨θ.symm x, Finset.mem_image_of_mem _ hx, a, ?_⟩
      rw [AddEquiv.symm_apply_eq, hθ, AddEquiv.apply_symm_apply]
  simpa using h (θ g)

/-- Natural equivalences with a functor that has a finitely generated value. -/
theorem exists_finite_of_natural_addEquiv {C Z : Type*} [Category* C] [Preadditive C]
    [Category* Z] [Preadditive Z] {A : Type*} [CommRing A] {c : Z ⥤ C} {O : C}
    {S S' : Z ⥤ AddCommGrpCat.{w}} [S'.Additive] {T : Z ⥤ Z}
    (h : ∃ φ : ∀ N, (O ⟶ c.obj N) ≃+ S.obj N, ∀ {N N'} (f : N ⟶ N') (x),
      φ N' (x ≫ c.map f) = S.map f (φ N x)) (e : Nonempty (S' ≅ T ⋙ S)) {N : Z}
    {α : A →+* End N} (hf : Module.Finite A (valueModule S' α)) :
    ∃ (M : ModuleCat.{w} A) (_ : Module.Finite A M) (φ : (O ⟶ c.obj (T.obj N)) ≃+ M),
      ∀ a f, φ (f ≫ c.map (T.map (α a))) = a • φ f := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨e⟩ := e
  exact ⟨valueModule S' α, hf, (φ _).trans (e.symm.app N).addCommGroupIsoToAddEquiv, fun a f =>
    (congrArg (e.inv.app N) (hφ (T.map (α a)) f)).trans
      (ConcreteCategory.congr_hom (e.inv.naturality (α a)) (φ _ f))⟩

end SatakeTheory.MainEquivalence
