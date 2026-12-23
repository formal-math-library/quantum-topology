import Canon.Lemmas.TensorCat.DualCoend
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# The coend of `X ⊗ X∨` under functors

Let `ι : C ⥤ D` be a functor from a monoidal category with left duals, and let `F` with the
morphisms `i_L : ι (L ⊗ L∨) ⟶ F` be the coend `∫^{X ∈ C} X ⊗ X∨` (`TensorCat.IsDualCoend`).

* `TensorCat.IsDualCoend.comp_of_adjunction`: a left adjoint `E` preserves the coend: `E F`
  with the morphisms `E i_L` is the coend for `ι ⋙ E`.
* `TensorCat.IsDualCoend.existsUnique_endo`: a family of endomorphisms `t_{A,B}` of the objects
  `ι (A ⊗ B∨)` that commutes with the morphisms `f ⊗ B∨` and `A ⊗ f^t` induces exactly one
  endomorphism `Ω` of `F` with `Ω ∘ i_L = i_L ∘ t_{L,L}`.
* `TensorCat.IsDualCoend.existsUnique_whiskerRight_app`: a natural endomorphism `ν` of the
  identity functor induces exactly one endomorphism `N` of `F` with `N ∘ i_L = i_L ∘ (ν_L ⊗ L∨)`.
* `TensorCat.IsDualCoend.whiskerLeft`, `TensorCat.IsDualCoend.whiskerRight`: for a monoidal
  functor `ι`, tensoring with the image of an object of `C` preserves the coend, because the
  object has a dual.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace TensorCat

open CategoryTheory MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [LeftRigidCategory C]
  {D : Type u₂} [Category.{v₂} D] {ι : C ⥤ D} {F : D} {i : ∀ L : C, ι.obj (L ⊗ (ᘁL : C)) ⟶ F}

/-- A left adjoint preserves the coend: if `F` with the morphisms `i_L` is the coend for `ι`
and `E` is a left adjoint, then `E F` with the morphisms `E i_L` is the coend for `ι ⋙ E`. -/
theorem IsDualCoend.comp_of_adjunction (h : IsDualCoend ι F i) {D' : Type u₃} [Category.{v₃} D']
    {E : D ⥤ D'} {G : D' ⥤ D} (adj : E ⊣ G) :
    IsDualCoend (ι ⋙ E) (E.obj F) fun L => E.map (i L) := by
  refine ⟨fun A B f => ?_, fun Z g hg => ?_⟩
  · change E.map (ι.map (f ▷ (ᘁB : C))) ≫ E.map (i B) = E.map (ι.map (A ◁ (ᘁf))) ≫ E.map (i A)
    rw [← E.map_comp, ← E.map_comp, h.1 f]
  · have hg' : IsDinaturalDual ι fun L => (adj.homEquiv _ _) (g L) := fun A B f => by
      have := hg f
      change E.map (ι.map (f ▷ (ᘁB : C))) ≫ g B = E.map (ι.map (A ◁ (ᘁf))) ≫ g A at this
      rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left, this]
    obtain ⟨a, ha, hu⟩ := h.2 _ hg'
    refine ⟨(adj.homEquiv _ _).symm a, fun L => ?_, fun c hc => ?_⟩
    · rw [← adj.homEquiv_naturality_left_symm, ha, Equiv.symm_apply_apply]
    · rw [← hu ((adj.homEquiv _ _) c) fun L => by
        rw [← adj.homEquiv_naturality_left, hc], Equiv.symm_apply_apply]

/-- A family of endomorphisms `t_{A,B}` of the objects `ι (A ⊗ B∨)` that commutes with the
morphisms `f ⊗ B∨` and `A ⊗ f^t`, for every morphism `f : A ⟶ B`, induces exactly one
endomorphism `Ω` of the coend `F` with `Ω ∘ i_L = i_L ∘ t_{L,L}` for every `L`. -/
theorem IsDualCoend.existsUnique_endo (h : IsDualCoend ι F i)
    (t : ∀ A B : C, ι.obj (A ⊗ (ᘁB : C)) ⟶ ι.obj (A ⊗ (ᘁB : C)))
    (ht₁ : ∀ ⦃A B : C⦄ (f : A ⟶ B),
      ι.map (f ▷ (ᘁB : C)) ≫ t B B = t A B ≫ ι.map (f ▷ (ᘁB : C)))
    (ht₂ : ∀ ⦃A B : C⦄ (f : A ⟶ B),
      ι.map (A ◁ (ᘁf)) ≫ t A A = t A B ≫ ι.map (A ◁ (ᘁf))) :
    ∃! Ω : F ⟶ F, ∀ L : C, i L ≫ Ω = t L L ≫ i L := by
  refine h.2 _ fun A B f => ?_
  rw [reassoc_of% ht₁ f, h.1 f, reassoc_of% ht₂ f]

/-- A natural endomorphism `ν` of the identity functor of `C` induces exactly one endomorphism
`N` of the coend `F` with `N ∘ i_L = i_L ∘ (ν_L ⊗ L∨)` for every `L`. -/
theorem IsDualCoend.existsUnique_whiskerRight_app (h : IsDualCoend ι F i) (ν : 𝟭 C ⟶ 𝟭 C) :
    ∃! N : F ⟶ F, ∀ L : C, i L ≫ N = ι.map (ν.app L ▷ (ᘁL : C)) ≫ i L :=
  h.existsUnique_endo (fun A B => ι.map (ν.app A ▷ (ᘁB : C)))
    (fun A B f => by
      have hν : f ≫ ν.app B = ν.app A ≫ f := ν.naturality f
      rw [← ι.map_comp, ← ι.map_comp, ← comp_whiskerRight, ← comp_whiskerRight, hν])
    (fun A B f => by
      rw [← ι.map_comp, ← ι.map_comp, whisker_exchange]
      rfl)

section Monoidal

variable [MonoidalCategory D] [ι.Monoidal]

/-- Tensoring on the left with the image of an object `X` of `C` preserves the coend: `X` has a
dual, so the functor `ι X ⊗ -` is a left adjoint. -/
theorem IsDualCoend.whiskerLeft (h : IsDualCoend ι F i) (X : C) :
    IsDualCoend (ι ⋙ tensorLeft (ι.obj X)) (ι.obj X ⊗ F) fun L => ι.obj X ◁ i L :=
  letI := Functor.Monoidal.mapExactPairing ι (ᘁX : C) X
  h.comp_of_adjunction (tensorLeftAdjunction (ι.obj (ᘁX : C)) (ι.obj X))

/-- Tensoring on the right with the image of an object `X` of a braided category `C` preserves
the coend: the left dual of `X` is also a right dual, so the functor `- ⊗ ι X` is a left
adjoint. -/
theorem IsDualCoend.whiskerRight [BraidedCategory C] (h : IsDualCoend ι F i) (X : C) :
    IsDualCoend (ι ⋙ tensorRight (ι.obj X)) (F ⊗ ι.obj X) fun L => i L ▷ ι.obj X :=
  letI := BraidedCategory.exactPairing_swap (ᘁX : C) X
  letI := Functor.Monoidal.mapExactPairing ι X (ᘁX : C)
  h.comp_of_adjunction (tensorRightAdjunction (ι.obj X) (ι.obj (ᘁX : C)))

end Monoidal

end TensorCat
