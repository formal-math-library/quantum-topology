import Canon.Lemmas.MainEquivalence.Kernels.Proofs.RestrictedLabels
import Canon.Lemmas.MainEquivalence.LinearFunctions.Proofs.PairedSheaves

/-!
# Inverse images of pairs of sheaves

Two maps `τ` and `τ'` from `T` to `B` pull back pairs of sheaves on `B`.  The inverse image of the
product of such a pair along a map `g` to `T` is the product of the inverse images along `g ≫ τ` and
`g ≫ τ'`.

## Main definition

* `MainEquivalence.splitImage`: the inverse image of a product.

## Main results

* `MainEquivalence.map_splitImage_comp`: inverse images of products along composites.
* `MainEquivalence.exists_pairLabels_iso`: inverse images of the products of all pairs.
* `MainEquivalence.exists_pairValue_natTrans`: pairings, where the two maps agree.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral MonoidalCategory SatakeTheory.CoarseFunctor
  SatakeTheory.MainEquivalence Functor.OplaxMonoidal

namespace MainEquivalence

section Products

variable {𝒜 ℬ 𝒞 : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒞] [MonoidalCategory 𝒜]
  [MonoidalCategory ℬ] [MonoidalCategory 𝒞] {G : 𝒜 ⥤ ℬ} {A : ℬ ⥤ 𝒞} {C : 𝒜 ⥤ 𝒞} [G.Monoidal]
  [A.Monoidal] [C.Monoidal] (e : G ⋙ A ⟶ C) [NatTrans.IsMonoidal e]

/-- Products under two functors, one after the other. -/
theorem app_comp_δ_comp {X X' : 𝒜} {S S' : ℬ} {Y Y' : 𝒞} (i : G.obj X ⟶ S) (i' : G.obj X' ⟶ S')
    (j : A.obj S ⟶ Y) (j' : A.obj S' ⟶ Y') {m : C.obj X ⟶ Y} {m' : C.obj X' ⟶ Y'}
    (h : e.app X ≫ m = A.map i ≫ j) (h' : e.app X' ≫ m' = A.map i' ≫ j') :
    e.app (X ⊗ X') ≫ δ C X X' ≫ (m ⊗ₘ m') =
      A.map (δ G X X' ≫ (i ⊗ₘ i')) ≫ δ A S S' ≫ (j ⊗ₘ j') := by
  rw [reassoc_of% NatTrans.IsMonoidal.app_tensor_comp_δ e X X', tensorHom_comp_tensorHom, h, h',
    ← tensorHom_comp_tensorHom, Functor.map_comp, Category.assoc, Functor.OplaxMonoidal.comp_δ,
    Category.assoc, δ_natural_assoc]

end Products

variable {k : Type u} [Field k] [CharZero k] {S T Y B : Prestack k}

/-- **The inverse image of a product** of inverse images. -/
def splitImage {g : S ⟶ T} {τ τ' : T ⟶ B} {σ σ' : S ⟶ B} (h : g ≫ τ = σ) (h' : g ≫ τ' = σ')
    (A A' : sheafColours B) :
    (colourPullback g).obj ((colourPullback τ).obj A ⊗ (colourPullback τ').obj A') ⟶
      (colourPullback σ).obj A ⊗ (colourPullback σ').obj A' :=
  δ (colourPullback g) _ _ ≫ (eqToHom (colourPullback_obj_of_comp h A).symm ⊗ₘ
    eqToHom (colourPullback_obj_of_comp h' A').symm)

instance {g : S ⟶ T} {τ τ' : T ⟶ B} {σ σ' : S ⟶ B} (h : g ≫ τ = σ) (h' : g ≫ τ' = σ')
    (A A' : sheafColours B) : IsIso (splitImage h h' A A') := by
  unfold splitImage
  infer_instance

/-- Inverse images along a composite. -/
theorem exists_colourPullback_iso_of_comp {a : Y ⟶ S} {g : S ⟶ T} {c : Y ⟶ T} (w : a ≫ g = c) :
    ∃ e : colourPullback g ⋙ colourPullback a ≅ colourPullback c, NatTrans.IsMonoidal e.hom ∧
      ∀ M, e.hom.app M = eqToHom (colourPullback_obj_of_comp w M).symm := by
  subst w
  obtain ⟨e, h, he⟩ := exists_colourPullback_comp a g
  exact ⟨e, h, fun M => (he M).choose_spec⟩

/-- **Inverse images of products along a composite**. -/
theorem map_splitImage_comp {a : Y ⟶ S} {g : S ⟶ T} {c : Y ⟶ T} (w : a ≫ g = c) {τ τ' : T ⟶ B}
    {σ σ' : S ⟶ B} (h : g ≫ τ = σ) (h' : g ≫ τ' = σ') {ρ ρ' : Y ⟶ B} (r : a ≫ σ = ρ)
    (r' : a ≫ σ' = ρ') (s : c ≫ τ = ρ) (s' : c ≫ τ' = ρ') (A A' : sheafColours B) :
    (colourPullback a).map (splitImage h h' A A') ≫ splitImage r r' A A' =
      eqToHom (colourPullback_obj_of_comp w _).symm ≫ splitImage s s' A A' := by
  obtain ⟨e, _, he⟩ := exists_colourPullback_iso_of_comp w
  refine (app_comp_δ_comp e.hom _ _ _ _ ?_ ?_).symm.trans (congrArg (· ≫ _) (he _))
  · rw [he, eqToHom_map, eqToHom_trans, eqToHom_trans]
  · rw [he, eqToHom_map, eqToHom_trans, eqToHom_trans]

variable {𝒱 : Type*} [Category* 𝒱] [MonoidalCategory 𝒱] (V : 𝒱 ⥤ sheafColours B)

/-- **Inverse images of the products** of all pairs of labels. -/
theorem exists_pairLabels_iso [V.Monoidal] {g : S ⟶ T} {τ τ' : T ⟶ B} {σ σ' : S ⟶ B}
    (h : g ≫ τ = σ) (h' : g ≫ τ' = σ') :
    ∃ θ : ((V ⋙ colourPullback τ).prod (V ⋙ colourPullback τ') ⋙ MonoidalCategory.tensor _) ⋙
        colourPullback g ≅
          (V ⋙ colourPullback σ).prod (V ⋙ colourPullback σ') ⋙ MonoidalCategory.tensor _,
      NatTrans.IsMonoidal θ.hom ∧
        ∀ U, θ.hom.app U = splitImage h h' (V.obj U.1) (V.obj U.2) := by
  obtain ⟨e, _, he⟩ := exists_colourPullback_iso_of_comp h
  obtain ⟨e', _, he'⟩ := exists_colourPullback_iso_of_comp h'
  let i := Functor.associator V (colourPullback τ) (colourPullback g) ≪≫ Functor.isoWhiskerLeft V e
  let i' := Functor.associator V (colourPullback τ') (colourPullback g) ≪≫
    Functor.isoWhiskerLeft V e'
  have : NatTrans.IsMonoidal i.hom := inferInstanceAs (NatTrans.IsMonoidal
    ((Functor.associator _ _ _).hom ≫ Functor.whiskerLeft V e.hom))
  have : NatTrans.IsMonoidal i'.hom := inferInstanceAs (NatTrans.IsMonoidal
    ((Functor.associator _ _ _).hom ≫ Functor.whiskerLeft V e'.hom))
  refine ⟨Joint.tensorValuesIso (colourPullback g) i i', isMonoidal_tensorValuesIso _ i i',
    fun U => ?_⟩
  simp [Joint.tensorValuesIso, i, i', he, he', splitImage]

/-- **Pairings, where the two maps agree**, are values of the pairings of labels. -/
theorem exists_pairValue_natTrans [BraidedCategory 𝒱] [V.Braided] {g : S ⟶ T} {τ τ' : T ⟶ B}
    {σ : S ⟶ B} (h : g ≫ τ = σ) (h' : g ≫ τ' = σ) :
    ∃ ξ : ((V ⋙ colourPullback τ).prod (V ⋙ colourPullback τ') ⋙ MonoidalCategory.tensor _) ⋙
        colourPullback g ⟶ MonoidalCategory.tensor 𝒱 ⋙ V ⋙ colourPullback σ,
      NatTrans.IsMonoidal ξ ∧ ∀ {U U' : 𝒱} (q : U ⊗ U' ⟶ 𝟙_ 𝒱),
        pairValue V h h' q = ξ.app (U, U') ≫ (V ⋙ colourPullback σ).map q ≫ η _ := by
  obtain ⟨θ, _, hθ⟩ := exists_pairLabels_iso V h h'
  have := isMonoidal_μNatIso (V ⋙ colourPullback σ)
  refine ⟨θ.hom ≫ (Functor.Monoidal.μNatIso (V ⋙ colourPullback σ)).hom, inferInstance,
    fun {U U'} q => ?_⟩
  rw [NatTrans.comp_app, hθ]
  exact (Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm

end MainEquivalence

end
