import Canon.Lemmas.MainEquivalence.Kunneth.ExteriorSums

/-!
# Sections of exterior products

Let `p` and `w` be the pullbacks from the two factors of a product over a base, and `S` and `A`
those from the base to the factors.  Suppose that base change and the projection formula hold for
their right adjoints.  Then the sections of an exterior product `p N ⊗ w F` are the tensor product
of the sections of `N` and of `F`, and its pushforward to the first factor is `N` tensored with the
sections of `F`.

## Main definitions and results

* `MainEquivalence.toExterior`: the map to the pushforward.
* `MainEquivalence.bijective_tensorArrow_toExterior`: maps to exterior products.
* `MainEquivalence.exteriorSectionsIso`: the sections of exterior products.
-/

noncomputable section

open CategoryTheory Function MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace MainEquivalence

variable {P C Q Z : Type*} [Category* P] [Category* C] [Category* Q] [Category* Z]
  [MonoidalCategory Z] {S : P ⥤ C} {p : C ⥤ Z} {A : P ⥤ Q} {w : Q ⥤ Z} (e : S ⋙ p ≅ A ⋙ w)

/-- Arrows out of a tensor product with the unit. -/
theorem squareHom_rightUnitor [MonoidalCategory Q] [w.Monoidal] {E : P} {F : Q}
    (c : A.obj E ⟶ F) : squareHom e ((ρ_ _).hom ≫ c) =
      p.obj (S.obj E) ◁ η w ≫ (ρ_ (p.obj (S.obj E))).hom ≫ e.hom.app E ≫ w.map c := by
  have hr : μ w (A.obj E) (𝟙_ Q) ≫ w.map (ρ_ _).hom = _ ◁ η w ≫ (ρ_ _).hom := by
    rw [Functor.Monoidal.map_rightUnitor, Functor.Monoidal.μ_δ_assoc]
  have key (x : p.obj (S.obj E) ⟶ w.obj (A.obj E)) : x ▷ w.obj (𝟙_ Q) ≫ μ w _ _ ≫
      w.map ((ρ_ _).hom ≫ c) = p.obj (S.obj E) ◁ η w ≫ (ρ_ _).hom ≫ x ≫ w.map c := by
    rw [w.map_comp, reassoc_of% hr, ← whisker_exchange_assoc, rightUnitor_naturality_assoc]
  exact key (e.hom.app E)

variable [MonoidalCategory C] [p.Monoidal]

/-- Arrows that do not use the second factor, tensored with the image of an object. -/
theorem map_comp_tensorArrow_unit {U N X : C} {W Y : Z} (φ : U ⟶ N ⊗ X) (i : W ⟶ 𝟙_ Z)
    (g : p.obj X ⟶ Y) : p.map φ ▷ W ≫ tensorArrow p N (_ ◁ i ≫ (ρ_ _).hom ≫ g) =
      (_ ◁ i ≫ (ρ_ _).hom) ≫ p.map φ ≫ δ p N X ≫ p.obj N ◁ g := by
  simp only [tensorArrow, whiskerLeft_comp, Category.assoc]
  rw [← associator_naturality_right_assoc, ← rightUnitor_tensor_hom_assoc,
    ← whisker_exchange_assoc, ← whisker_exchange_assoc, rightUnitor_naturality_assoc,
    rightUnitor_naturality_assoc]

variable {ΓA : Q ⥤ P} (adjA : A ⊣ ΓA) {R : Z ⥤ C} (adj : p ⊣ R)

/-- The map from `N ⊗ S (ΓA F)` to the pushforward of the exterior product of `N` and `F`. -/
def toExterior (N : C) (F : Q) : N ⊗ S.obj (ΓA.obj F) ⟶ R.obj (p.obj N ⊗ w.obj F) :=
  N ◁ adjA.exchangeMap adj e.hom F ≫ adj.projectionMap N (w.obj F)

instance (N : C) (F : Q) [IsIso (adjA.exchangeMap adj e.hom F)]
    [IsIso (adj.projectionMap N (w.obj F))] : IsIso (toExterior e adjA adj N F) := by
  unfold toExterior
  infer_instance

/-- It is natural. -/
theorem toExterior_naturality {N N' : C} (f : N ⟶ N') {F F' : Q} (g : F ⟶ F') :
    (f ⊗ₘ S.map (ΓA.map g)) ≫ toExterior e adjA adj N' F' =
      toExterior e adjA adj N F ≫ R.map (p.map f ⊗ₘ w.map g) := by
  rw [toExterior, toExterior, tensorHom_def, tensorHom_def, Category.assoc, Category.assoc,
    ← whiskerLeft_comp_assoc, Adjunction.exchangeMap_naturality, whiskerLeft_comp_assoc,
    adj.projectionMap_naturality_right, ← whisker_exchange_assoc,
    reassoc_of% adj.projectionMap_naturality_left f, ← R.map_comp]

/-- The map to the pushforward as a map from a pullback. -/
theorem homEquiv_symm_toExterior (N : C) (F : Q) :
    (adj.homEquiv _ _).symm (toExterior e adjA adj N F) =
      δ p _ _ ≫ p.obj N ◁ (e.hom.app _ ≫ w.map (adjA.counit.app F)) := by
  rw [toExterior, adj.homEquiv_naturality_left_symm, Adjunction.projectionMap,
    Equiv.symm_apply_apply, ← δ_natural_right_assoc, ← whiskerLeft_comp, ← adj.homEquiv_counit,
    Adjunction.exchangeMap, Equiv.symm_apply_apply]

/-- **Maps to exterior products** of `N` and `F` are those to `N` tensored with the sections
of `F`. -/
theorem bijective_tensorArrow_toExterior [MonoidalCategory Q] [w.Monoidal] (N : C) (F : Q)
    [IsIso (adjA.exchangeMap adj e.hom F)] [IsIso (adj.projectionMap N (w.obj F))] (U : C) :
    Bijective fun φ : U ⟶ N ⊗ S.obj (ΓA.obj F) => p.map φ ▷ w.obj (𝟙_ Q) ≫
      tensorArrow p N (squareHom e ((ρ_ _).hom ≫ adjA.counit.app F)) := by
  let i : p.obj U ⊗ w.obj (𝟙_ Q) ≅ p.obj U :=
    whiskerLeftIso _ (Functor.Monoidal.εIso w).symm ≪≫ ρ_ _
  refine (congrArg Bijective (funext fun φ => ?_)).mp (i.symm.homFromEquiv.bijective.comp
    ((adj.homEquiv _ _).symm.bijective.comp
      (asIso (toExterior e adjA adj N F)).homToEquiv.bijective))
  change i.hom ≫ (adj.homEquiv _ _).symm (φ ≫ toExterior e adjA adj N F) = _
  rw [adj.homEquiv_naturality_left_symm, homEquiv_symm_toExterior, squareHom_rightUnitor,
    map_comp_tensorArrow_unit]
  rfl

variable [MonoidalCategory P] [S.Monoidal] {ΓS : C ⥤ P} (adjS : S ⊣ ΓS)

/-- The projection map is natural in both variables. -/
theorem tensorHom_comp_projectionMapRight {N N' : C} (f : N ⟶ N') {V V' : P} (g : V ⟶ V') :
    (ΓS.map f ⊗ₘ g) ≫ adjS.projectionMapRight N' V' =
      adjS.projectionMapRight N V ≫ ΓS.map (f ⊗ₘ S.map g) := by
  rw [Adjunction.projectionMapRight, Adjunction.projectionMapRight,
    ← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right]
  congr 1
  rw [← Category.assoc, ← δ_natural, Category.assoc, Category.assoc, ← tensorHom_id,
    ← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.comp_id,
    Category.id_comp]
  exact congrArg (fun h => δ S _ _ ≫ (h ⊗ₘ S.map g)) (adjS.counit_naturality f)

/-- **The sections of exterior products** are the tensor products of the sections. -/
def exteriorSectionsIso [∀ N V, IsIso (adjS.projectionMapRight N V)]
    [∀ F, IsIso (adjA.exchangeMap adj e.hom F)] [∀ N F, IsIso (adj.projectionMap N F)] :
    ΓS ⋙ curriedTensor P ⋙ (Functor.whiskeringLeft _ _ _).obj ΓA ≅
      (p ⋙ curriedTensor Z ⋙ (Functor.whiskeringLeft _ _ _).obj w) ⋙
        (Functor.whiskeringRight _ _ _).obj (R ⋙ ΓS) :=
  have h {N N' : C} (f : N ⟶ N') {F F' : Q} (g : F ⟶ F') :
      (ΓS.map f ⊗ₘ ΓA.map g) ≫ adjS.projectionMapRight N' (ΓA.obj F') ≫
        ΓS.map (toExterior e adjA adj N' F') = (adjS.projectionMapRight N (ΓA.obj F) ≫
          ΓS.map (toExterior e adjA adj N F)) ≫ ΓS.map (R.map (p.map f ⊗ₘ w.map g)) := by
    rw [← Category.assoc, tensorHom_comp_projectionMapRight, Category.assoc, ← ΓS.map_comp,
      toExterior_naturality, ΓS.map_comp, Category.assoc]
  NatIso.ofComponents (fun N => NatIso.ofComponents (fun F =>
    asIso (adjS.projectionMapRight N (ΓA.obj F) ≫ ΓS.map (toExterior e adjA adj N F)))
      fun g => by simpa using h (𝟙 N) g) fun f => by
        ext F
        simpa using h f (𝟙 F)

end MainEquivalence

end
