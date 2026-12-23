import Canon.Other.Proofs.Lemmas.Category.Fusion.SmallModel
import Canon.Other.Proofs.Lemmas.Category.Unitary.Comap
import Canon.Other.Proofs.Lemmas.Category.Unitary.PositiveDefinite

/-!
# Small models of unitary fusion categories

A unitary ribbon fusion category is equivalent to a unitary one in any given universes: by polar
decomposition every object is unitarily isomorphic to the image of a dimension vector, so the
tensor product of the small model can be chosen to commute with the pulled back dagger.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

universe u v v₁ u₁

variable {D : Type u₁} [Category.{v₁} D] [Abelian D] [Linear ℂ D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear ℂ D] [RigidCategory D] [BraidedCategory D]
  [RibbonCategory D] [IsFusionCategory ℂ D]

/-- A unitary ribbon fusion category has a unitary braided equivalent model in any universes, with
modularity and positive dimensions carried over. -/
theorem exists_smallModel_isUnitary (hD : IsUnitary D) :
    ∃ (P : Type u) (_ : Category.{v} P) (_ : Abelian P) (_ : Linear ℂ P) (_ : MonoidalCategory P)
      (_ : MonoidalPreadditive P) (_ : MonoidalLinear ℂ P) (_ : RigidCategory P)
      (_ : IsFusionCategory ℂ P) (_ : BraidedCategory P) (_ : RibbonCategory P)
      (E : D ⥤ P) (_ : E.Braided) (_ : E.Additive) (_ : E.Linear ℂ),
      E.IsEquivalence ∧ (IsModularCategory ℂ D → IsModularCategory ℂ P) ∧
        (HasPositiveDimensions D → HasPositiveDimensions P) ∧ IsUnitary P := by
  obtain ⟨U, hU, -⟩ := hD.exists_isPositiveDefinite
  obtain ⟨m, s, i₀, hs, ⟨ei⟩⟩ := IsFusionCategory.exists_fin_splittingFamily ℂ D
  obtain ⟨n, T, _, _, _⟩ := exists_smallModel_functor.{u, v} (D := D)
  have hw : ∀ Z : D, ∃ w : T.obj (T.objPreimage Z) ≅ Z, U.dagger w.hom = w.inv := fun Z => by
    obtain ⟨w, p, ⟨h₁, h₂⟩, -, -⟩ :=
      U.toMonoidalUnitaryStructure.exists_polar hU (T.objObjPreimageIso Z).hom
    exact ⟨⟨w, U.dagger w, h₁, h₂⟩, rfl⟩
  choose w hw using hw
  let R : D ⥤ GradedVect.SmallModel.{u} ℂ (Fin n) :=
    { obj := T.objPreimage
      map := fun {X Y} f => T.preimage ((w X).hom ≫ f ≫ (w Y).inv)
      map_id := fun X => T.map_injective (by simp)
      map_comp := fun f g => T.map_injective (by simp) }
  let ε' : R ⋙ T ≅ 𝟭 D := NatIso.ofComponents w fun {X Y} f => by
    show T.map (T.preimage _) ≫ (w Y).hom = _
    simp
  let η' : 𝟭 _ ≅ T ⋙ R := NatIso.ofComponents (fun X => T.preimageIso (w (T.obj X)).symm)
    fun {X Y} f => T.map_injective (by
      show T.map (f ≫ T.preimage _) = T.map (T.preimage _ ≫ T.preimage _)
      simp)
  let e := (CategoryTheory.Equivalence.mk T R η' ε').symm
  have : e.inverse.Additive := inferInstanceAs T.Additive
  have : e.inverse.Linear ℂ := inferInstanceAs (T.Linear ℂ)
  obtain ⟨P, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, i, E, j₁, j₂, j₃, hE, hm, hp, G, _, _, _, _, _,
    hG⟩ := exists_smallModel_of_equivalence.{u, v} hs ei e
  refine ⟨P, i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, i, E, j₁, j₂, j₃, hE, hm, hp, ?_⟩
  obtain ⟨hμ, hε⟩ := hG (fun k => U.dagger k.hom = k.inv) fun Z =>
    U.toMonoidalUnitaryStructure.dagger_eq_symm (hw Z)
  exact ⟨U.comap G hμ hε⟩

end Canon

end
