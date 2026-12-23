import Canon.Other.Proofs.Lemmas.Category.SemisimpleExtension
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Products.Associator

/-!
# Extending functors given on pairs and triples

A bilinear functor on pairs of objects extends to the tensor product. The functor on triples that
moves the brackets of `(X ⊠ Y) ⊠ Z` to `X ⊠ (Y ⊠ Z)` is a family in the last variable of such
functors, so it extends as well; on the line and one more variable the projection extends.
-/

universe u

noncomputable section

namespace Canon.SemisimpleLinearCategory

open CategoryTheory Bicategory Limits

variable {k : Type u} [Field k] [IsAlgClosed k]
variable {A B C E : SemisimpleLinearCategory.{u, u, u + 1} k}

/-- A functor on pairs that is linear in each variable extends to the tensor product. -/
theorem exists_pairExtension (Φ : A.carrier × B.carrier ⥤ E.carrier)
    (hl : ∀ X, ((Functor.curry.obj Φ).obj X).Additive ∧ ((Functor.curry.obj Φ).obj X).Linear k)
    (hr : ∀ Y, ((Functor.curry.obj Φ).flip.obj Y).Additive ∧
      ((Functor.curry.obj Φ).flip.obj Y).Linear k) :
    ∃ G : tensor A B ⟶ E,
      Nonempty (Functor.uncurry.obj (boxTimes A B) ⋙ G.functor ≅ Φ) := by
  obtain ⟨G, ⟨t⟩⟩ := exists_extension (Functor.curry.obj Φ) hl hr
  refine ⟨G, ⟨NatIso.ofComponents (fun x => (t.app x.1).app x.2) ?_⟩⟩
  intro x y h
  have h1 := congr_app (t.hom.naturality h.1) x.2
  have h2 := (t.hom.app y.1).naturality h.2
  simp only [NatTrans.comp_app, Functor.comp_map, Functor.whiskeringRight_obj_map,
    Functor.whiskeringRight_obj_obj, Functor.whiskerRight_app, Functor.comp_obj,
    Functor.curry_obj_obj_map, Functor.curry_obj_map_app] at h1 h2
  change G.functor.map (((boxTimes A B).map h.1).app x.2 ≫ ((boxTimes A B).obj y.1).map h.2) ≫
    (t.hom.app y.1).app y.2 = (t.hom.app x.1).app x.2 ≫ Φ.map h
  rw [Functor.map_comp, Category.assoc, h2, reassoc_of% h1, ← Φ.map_comp]
  congr 2
  exact Prod.ext (Category.comp_id _) (Category.id_comp _)

/-- The bifunctor `X, Y ↦ X ⊠ Y` is linear in each variable. -/
theorem linear_uncurry_boxTimes (A B : SemisimpleLinearCategory.{u, u, u + 1} k) :
    (∀ X, ((boxTimes A B).obj X).Additive ∧ ((boxTimes A B).obj X).Linear k) ∧
      ∀ Y, ((boxTimes A B).flip.obj Y).Additive ∧ ((boxTimes A B).flip.obj Y).Linear k :=
  ⟨fun X => ⟨((isRightExactBilinear_boxTimes A B).rightExactLinear_left X).additive,
      ((isRightExactBilinear_boxTimes A B).rightExactLinear_left X).linear⟩,
    fun Y => ⟨((isRightExactBilinear_boxTimes A B).rightExactLinear_right Y).additive,
      ((isRightExactBilinear_boxTimes A B).rightExactLinear_right Y).linear⟩⟩

omit [IsAlgClosed k] in
/-- A functor isomorphic to a linear functor is linear. -/
theorem additive_linear_of_iso {P R : Type*} [Category* P] [Category* R] [Preadditive P]
    [Preadditive R] [Linear k P] [Linear k R] {F G : P ⥤ R} (e : F ≅ G)
    (h : F.Additive ∧ F.Linear k) : G.Additive ∧ G.Linear k := by
  obtain ⟨ha, hl⟩ := h
  refine ⟨⟨fun {X Y f g} => ?_⟩, ⟨fun {X Y} f r => ?_⟩⟩
  · rw [← cancel_epi (e.hom.app X), ← e.hom.naturality, F.map_add, Preadditive.add_comp,
      Preadditive.comp_add, e.hom.naturality, e.hom.naturality]
  · rw [← cancel_epi (e.hom.app X), ← e.hom.naturality, F.map_smul, Linear.smul_comp,
      Linear.comp_smul, e.hom.naturality]

/-- The swapped pairs extend to the tensor product. -/
theorem exists_swapExtension (A B : SemisimpleLinearCategory.{u, u, u + 1} k) :
    ∃ G : tensor A B ⟶ tensor B A, Nonempty (Functor.uncurry.obj (boxTimes A B) ⋙ G.functor ≅
      CategoryTheory.Prod.swap A.carrier B.carrier ⋙ Functor.uncurry.obj (boxTimes B A)) :=
  exists_pairExtension _
    (fun X => additive_linear_of_iso (F := (boxTimes B A).flip.obj X)
      (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => by simp)
      ((linear_uncurry_boxTimes B A).2 X))
    fun Y => additive_linear_of_iso (F := (boxTimes B A).obj Y)
      (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => by simp)
      ((linear_uncurry_boxTimes B A).1 Y)

/-- The pairs whose second member is a pair, as a family in the last variable. -/
def reassocFamily (A B C : SemisimpleLinearCategory.{u, u, u + 1} k) :
    C.carrier ⥤ A.carrier × B.carrier ⥤ (tensor A (tensor B C)).carrier where
  obj z := ((𝟭 A.carrier).prod ((boxTimes B C).flip.obj z)) ⋙
    Functor.uncurry.obj (boxTimes A (tensor B C))
  map h :=
    { app := fun p => ((boxTimes A (tensor B C)).obj p.1).map (((boxTimes B C).obj p.2).map h)
      naturality := fun p q f => by simp [← Functor.map_comp] }
  map_id z := by ext p; simp
  map_comp h h' := by ext p; simp

/-- Moving the brackets of a triple extends to the tensor product of three categories. -/
theorem exists_reassocExtension (A B C : SemisimpleLinearCategory.{u, u, u + 1} k) :
    ∃ G : tensor (tensor A B) C ⟶ tensor A (tensor B C),
      Nonempty ((((Presentation.self A).tensor (.self B)).tensor (.self C)).functor ⋙ G.functor ≅
        prod.associator A.carrier B.carrier C.carrier ⋙
          ((Presentation.self A).tensor ((Presentation.self B).tensor (.self C))).functor) := by
  have hext : ∀ z, ∃ G : tensor A B ⟶ tensor A (tensor B C),
      Nonempty (((Presentation.self A).tensor (.self B)).functor ⋙ G.functor ≅
        (reassocFamily A B C).obj z) := fun z => by
    obtain ⟨G, ⟨t⟩⟩ := exists_pairExtension ((reassocFamily A B C).obj z)
      (fun X => additive_linear_of_iso
        (F := (boxTimes B C).flip.obj z ⋙ (boxTimes A (tensor B C)).obj X)
        (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => by simp [reassocFamily]) (by
          obtain ⟨_, _⟩ := (linear_uncurry_boxTimes B C).2 z
          obtain ⟨_, _⟩ := (linear_uncurry_boxTimes A (tensor B C)).1 X
          exact ⟨inferInstance, inferInstance⟩))
      fun Y => additive_linear_of_iso
        (F := (boxTimes A (tensor B C)).flip.obj (((boxTimes B C).flip.obj z).obj Y))
        (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => by simp [reassocFamily])
        ((linear_uncurry_boxTimes A (tensor B C)).2 _)
    exact ⟨G, ⟨t⟩⟩
  obtain ⟨G, ⟨e⟩⟩ := exists_slotExtension ((Presentation.self A).tensor (.self B))
    (reassocFamily A B C) (fun p => by
      obtain ⟨_, _⟩ := (linear_uncurry_boxTimes B C).1 p.2
      obtain ⟨_, _⟩ := (linear_uncurry_boxTimes A (tensor B C)).1 p.1
      exact ⟨inferInstanceAs ((boxTimes B C).obj p.2 ⋙
          (boxTimes A (tensor B C)).obj p.1).Additive,
        inferInstanceAs (((boxTimes B C).obj p.2 ⋙
          (boxTimes A (tensor B C)).obj p.1).Linear k)⟩) hext
  refine ⟨G, ⟨e ≪≫ NatIso.ofComponents (fun _ => Iso.refl _) ?_⟩⟩
  rintro ⟨⟨x, y⟩, z⟩ ⟨⟨x', y'⟩, z'⟩ ⟨⟨f, g⟩, h⟩
  change ((((boxTimes A (tensor B C)).map f).app (((boxTimes B C).obj y).obj z) ≫
      ((boxTimes A (tensor B C)).obj x').map (((boxTimes B C).map g).app z)) ≫
    ((boxTimes A (tensor B C)).obj x').map (((boxTimes B C).obj y').map h)) ≫ 𝟙 _ =
    𝟙 _ ≫ ((boxTimes A (tensor B C)).map f).app (((boxTimes B C).obj y).obj z) ≫
      ((boxTimes A (tensor B C)).obj x').map
        (((boxTimes B C).map g).app z ≫ ((boxTimes B C).obj y').map h)
  simp

/-- The projection from the line and a variable extends to the tensor product with vector
spaces. -/
theorem exists_projectionExtension (A : SemisimpleLinearCategory.{u, u, u + 1} k) :
    ∃ G : tensor (vect k) A ⟶ A,
      Nonempty (((Presentation.line k).tensor (.self A)).functor ⋙ G.functor ≅
        CategoryTheory.Prod.snd UnitLabel.{u} A.carrier) := by
  obtain ⟨G, ⟨e⟩⟩ := exists_slotExtension (Presentation.line k)
    (Functor.const UnitLabel.{u} : A.carrier ⥤ UnitLabel.{u} ⥤ A.carrier)
    (fun _ => ⟨inferInstanceAs (𝟭 A.carrier).Additive, inferInstanceAs ((𝟭 A.carrier).Linear k)⟩)
    fun b => by
      obtain ⟨G, ⟨e⟩⟩ := exists_lineExtension (k := k) b
      exact ⟨G, ⟨NatIso.ofComponents (fun _ => e) fun {_ _} _ => by
        change G.functor.map (𝟙 (vectLine k)) ≫ e.hom = e.hom ≫ 𝟙 b
        simp⟩⟩
  exact ⟨G, ⟨e ≪≫ NatIso.ofComponents (fun _ => Iso.refl _) fun {p q} h => by
    change (𝟙 p.2 ≫ h.2) ≫ 𝟙 q.2 = 𝟙 p.2 ≫ h.2
    simp⟩⟩

end Canon.SemisimpleLinearCategory
