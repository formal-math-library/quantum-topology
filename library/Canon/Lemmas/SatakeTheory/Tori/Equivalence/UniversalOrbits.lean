import Canon.Lemmas.CategoryTheory.UniversalArrowSquare

/-!
# Equivalences from universal arrows out of generators

A left adjoint `c` is an equivalence if it is bijective on the maps out of objects that detect
isomorphisms, together with their images.  Such objects are the ends of universal arrows out of the
values of left adjoints, for functors `e` whose composites with the right adjoints are jointly
conservative.  So `c` is an equivalence if it extends to functors `Φ` that carry these universal
arrows to universal ones and are bijective on the maps out of these values.

## Main results

* `CategoryTheory.Adjunction.isEquivalence_of_bijective_map`
* `CategoryTheory.Functor.IsUniversalArrowTo.bijective_map`
* `CategoryTheory.Adjunction.isEquivalence_of_isUniversalArrowTo`
-/

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {G : D ⥤ C}

/-- A left adjoint that is bijective on the maps out of objects which detect isomorphisms, as do
their images, is an equivalence. -/
theorem Adjunction.isEquivalence_of_bijective_map (adj : F ⊣ G) {ι : Sort*} {N : ι → C}
    (hN : ∀ {x y : C} (f : x ⟶ y), (∀ i, Function.Bijective fun g : N i ⟶ x => g ≫ f) → IsIso f)
    (hFN : ∀ {x y : D} (f : x ⟶ y),
      (∀ i, Function.Bijective fun g : F.obj (N i) ⟶ x => g ≫ f) → IsIso f)
    (hF : ∀ i x, Function.Bijective fun g : N i ⟶ x => F.map g) : F.IsEquivalence := by
  have h₁ (x : C) : IsIso (adj.unit.app x) := hN _ fun i => by
    have h : (fun g : N i ⟶ x => g ≫ adj.unit.app x) = adj.homEquiv _ _ ∘ fun g => F.map g :=
      funext fun g => by simp [Adjunction.homEquiv_unit]
    exact h ▸ (adj.homEquiv _ _).bijective.comp (hF i x)
  have h₂ (y : D) : IsIso (adj.counit.app y) := hFN _ fun i => by
    have h : (fun g : F.obj (N i) ⟶ _ => g ≫ adj.counit.app y) ∘ (fun g => F.map g) =
        (adj.homEquiv _ _).symm :=
      funext fun g => by simp [Adjunction.homEquiv_counit]
    exact (Function.Bijective.of_comp_iff _ (hF i _)).1 (h ▸ (adj.homEquiv _ _).symm.bijective)
  exact adj.toEquivalence.isEquivalence_functor

/-- A functor in a square that carries a universal arrow to one is bijective on the maps out of its
end, if the functor beside it is bijective on the maps out of its source. -/
theorem Functor.IsUniversalArrowTo.bijective_map {A B : Type*} [Category* A] [Category* B]
    {e : C ⥤ A} {e' : D ⥤ B} {Φ : A ⥤ B} (α : e ⋙ Φ ≅ F ⋙ e') {z : A} {n : C} {u : z ⟶ e.obj n}
    (hu : e.IsUniversalArrowTo u) (hu' : e'.IsUniversalArrowTo (Φ.map u ≫ α.hom.app n)) {s : C}
    (hΦ : Function.Bijective fun g : z ⟶ e.obj s => Φ.map g) :
    Function.Bijective fun g : n ⟶ s => F.map g := by
  have h : (fun g : F.obj n ⟶ F.obj s => (Φ.map u ≫ α.hom.app n) ≫ e'.map g) ∘
      (fun g : n ⟶ s => F.map g) =
        (Iso.refl (Φ.obj z)).homCongr (α.app s) ∘ (fun g => Φ.map g) ∘ fun g => u ≫ e.map g :=
    funext fun g => by
      have := α.hom.naturality g
      dsimp at this
      simp [Iso.homCongr, ← this]
  exact (Function.Bijective.of_comp_iff' (hu' _) _).1
    (h ▸ (Equiv.bijective _).comp (hΦ.comp (hu s)))

/-- A functor `e` and a right adjoint carry an arrow to an isomorphism if it acts bijectively on the
maps out of the ends of universal arrows out of the values of the left adjoint. -/
theorem Adjunction.isIso_map_of_isUniversalArrowTo {A Z : Type*} [Category* A] [Category* Z]
    {e : C ⥤ A} {L : Z ⥤ A} {R : A ⥤ Z} (adj : L ⊣ R) {n : Z → C} {u : ∀ V, L.obj V ⟶ e.obj (n V)}
    (hu : ∀ V, e.IsUniversalArrowTo (u V)) {x y : C} {f : x ⟶ y}
    (hf : ∀ V, Function.Bijective fun g : n V ⟶ x => g ≫ f) : IsIso (R.map (e.map f)) := by
  refine isIso_of_yoneda_map_bijective _ fun V => ?_
  have h : (fun g => g ≫ R.map (e.map f)) ∘ (adj.homEquiv V _) ∘ (fun g => u V ≫ e.map g) =
      (adj.homEquiv V _) ∘ (fun g => u V ≫ e.map g) ∘ fun g => g ≫ f :=
    funext fun g => by simp [Adjunction.homEquiv_naturality_right]
  exact (Function.Bijective.of_comp_iff _ ((adj.homEquiv V _).bijective.comp (hu V x))).1
    (h ▸ (adj.homEquiv V _).bijective.comp ((hu V y).comp (hf V)))

/-- **Equivalences from universal arrows**: a left adjoint `F` is an equivalence if it extends to
functors `Φ i` that carry universal arrows out of the values of left adjoints to universal ones and
are bijective on the maps out of these, and the right adjoints are jointly conservative. -/
theorem Adjunction.isEquivalence_of_isUniversalArrowTo (adj : F ⊣ G) {ι : Type*}
    {A B Z : ι → Type*} [∀ i, Category* (A i)] [∀ i, Category* (B i)] [∀ i, Category* (Z i)]
    {e : ∀ i, C ⥤ A i} {e' : ∀ i, D ⥤ B i} {Φ : ∀ i, A i ⥤ B i} (α : ∀ i, e i ⋙ Φ i ≅ F ⋙ e' i)
    -- the left adjoints
    {L : ∀ i, Z i ⥤ A i} {R : ∀ i, A i ⥤ Z i} (adjR : ∀ i, L i ⊣ R i)
    (hR : ∀ {x y : C} (f : x ⟶ y), (∀ i, IsIso ((R i).map ((e i).map f))) → IsIso f)
    {L' : ∀ i, Z i ⥤ B i} {R' : ∀ i, B i ⥤ Z i} (adjR' : ∀ i, L' i ⊣ R' i)
    (hR' : ∀ {x y : D} (f : x ⟶ y), (∀ i, IsIso ((R' i).map ((e' i).map f))) → IsIso f)
    (hL : ∀ i V, Nonempty ((Φ i).obj ((L i).obj V) ≅ (L' i).obj V))
    -- universal arrows
    (hΦ : ∀ i V s, Function.Bijective fun g : (L i).obj V ⟶ (e i).obj s => (Φ i).map g)
    (hu : ∀ i V, ∃ (n : C) (u : (L i).obj V ⟶ (e i).obj n), (e i).IsUniversalArrowTo u ∧
      (e' i).IsUniversalArrowTo ((Φ i).map u ≫ (α i).hom.app n)) :
    F.IsEquivalence := by
  choose N u hu hu' using hu
  refine adj.isEquivalence_of_bijective_map (N := fun t : Σ i, Z i => N t.1 t.2)
    (fun {x y} f hf => hR f fun i => ?_) (fun {x y} f hf => hR' f fun i => ?_)
    fun t x => (hu _ _).bijective_map (α _) (hu' _ _) (hΦ _ _ _)
  · exact (adjR i).isIso_map_of_isUniversalArrowTo (hu i) fun V => hf ⟨i, V⟩
  · exact (adjR' i).isIso_map_of_isUniversalArrowTo
      (fun V => (Functor.IsUniversalArrowTo.precomp_iff (hL i V).some.inv _).2 (hu' i V))
      fun V => hf ⟨i, V⟩

end CategoryTheory
