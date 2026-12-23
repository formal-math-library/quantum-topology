import Canon.Lemmas.MainEquivalence.Deformations.Proofs.FullSheaves
import Canon.Lemmas.MainEquivalence.Doubled.OrbitRepresentations
import Canon.Lemmas.MainEquivalence.HighestParts.BoundedRepresentations
import Canon.MainEquivalence.ParabolicLevel

/-!
# Forms on products with highest parts

A one-dimensional representation of the Levi subgroup has an inverse.  So a form on its product with
the sheaf of a representation of the group is a map to the sheaf of this inverse.  If all maps to
sheaves of representations of the Levi subgroup factor over the highest part, the form does so, too.

## Main results

* `CategoryTheory.exists_form_of_exactPairing`: forms on products with objects that have duals.
* `SatakeTheory.MainEquivalence.exists_factor_of_form`: forms that factor over the highest part.
-/

noncomputable section

universe u

open CategoryTheory Limits InfinityCat DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral LanglandsSpectral.RankOne MonoidalCategory SatakeTheory.CoarseFunctor HopfAlgebra
  _root_.MainEquivalence Functor.OplaxMonoidal Functor.LaxMonoidal

namespace CategoryTheory

/-- Forms on a product with a value of a full monoidal functor that factor over another value. -/
theorem exists_form_of_exactPairing {C R : Type*} [Category* C] [MonoidalCategory C]
    [HasZeroMorphisms C] [Category* R] [MonoidalCategory R] [HasZeroMorphisms R] (S : R ⥤ C)
    [S.Monoidal] [S.Full] [S.PreservesZeroMorphisms] {U U' T : R} [ExactPairing U' U] {X₀ V : C}
    (e : X₀ ≅ S.obj U) {t : V ⟶ S.obj T} (ht : ∀ f : V ⟶ S.obj U', ∃ f', f = t ≫ f')
    {φ : X₀ ⊗ V ⟶ 𝟙_ C} (hφ : φ ≠ 0) : ∃ g : U ⊗ T ⟶ 𝟙_ R,
      g ≠ 0 ∧ φ = X₀ ◁ t ≫ e.hom ▷ S.obj T ≫ μ S U T ≫ S.map g ≫ η S := by
  let _ := Functor.Monoidal.mapExactPairing S U' U
  let _ : ExactPairing (S.obj U') X₀ := exactPairingCongrRight e
  obtain ⟨f, hf⟩ := ht ((tensorLeftHomEquiv V (S.obj U') X₀ (𝟙_ C)) φ ≫ (ρ_ _).hom)
  obtain ⟨g, hg⟩ := S.map_surjective
    (δ S U T ≫ e.inv ▷ S.obj T ≫ (tensorLeftHomEquiv _ (S.obj U') X₀ (𝟙_ C)).symm (f ≫ (ρ_ _).inv) ≫
      ε S)
  have h : φ = X₀ ◁ t ≫ e.hom ▷ S.obj T ≫ μ S U T ≫ S.map g ≫ η S := by
    rw [hg]
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, hom_inv_whiskerRight_assoc,
      Functor.Monoidal.ε_η, Category.comp_id]
    rw [← tensorLeftHomEquiv_symm_naturality, ← reassoc_of% hf, Iso.hom_inv_id, Category.comp_id,
      Equiv.symm_apply_apply]
  refine ⟨g, fun hg₀ => hφ ?_, h⟩
  rw [h, hg₀, S.map_zero, zero_comp, comp_zero, comp_zero, comp_zero]

end CategoryTheory

namespace SatakeTheory.MainEquivalence

attribute [local instance] preadditiveColours

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {H B : Type u} [CommRing H]
  [HopfAlgebra k H] [CommRing B] [HopfAlgebra k B] {ψ : H →ₐc[k] AddMonoidAlgebra k ℤ}
  {j : H →ₐc[k] B} {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ}
  {BG BM : Prestack k} {η : classifyingPoints k H ⟶ BG.obj} {ηM : classifyingPoints k B ⟶ BM.obj}
  {b : BM ⟶ BG} {G G' : _} (hG : IsRealisation η G) (hG' : IsRealisation ηM G')
  (D₀ : HighestPart ψ j)

/-- **A form on a character times the sheaf of a representation** whose highest part is a line is an
isomorphism on this part. -/
theorem exists_factor_of_form [Algebra.FiniteType k B]
    {τ : ((levelRepresentations ψ).ι ⋙ FDComod.corestrict (graphHom (.id k H) 1).toCoalgHom ⋙
      hG.sheaves) ⋙ colourPullback b ⟶ D₀.functor ⋙ hG'.sheaves}
    (hτ : ∀ (W : (levelRepresentations ψ).FullSubcategory) {n : ℤ} {U : FDComod.{u, u} k B},
      HasWeight (degreeCocharacter k H) n W.obj → HasWeight ζ n U →
        ∀ f : (((levelRepresentations ψ).ι ⋙ FDComod.corestrict
          (graphHom (.id k H) 1).toCoalgHom ⋙ hG.sheaves) ⋙ colourPullback b).obj W ⟶
            hG'.sheaves.obj U, ∃ f', f = τ.app W ≫ f')
    {X₀ : ColoursQCoh hm BM} {U : FDComod.{u, u} k B} (e : X₀ ≅ hG'.sheaves.obj U) {n : ℤ}
    (hU : Module.finrank k U = 1) (hU' : HasWeight ζ (-n) U)
    {W : (levelRepresentations ψ).FullSubcategory} (hW : HasWeight (degreeCocharacter k H) n W.obj)
    (hW' : Module.finrank k (D₀.functor.obj W) = 1)
    {φ : X₀ ⊗ (pullbackColourMap hm b).obj (hG.sheaves.obj ((FDComod.corestrict
      (graphHom (.id k H) 1).toCoalgHom).obj W.obj)) ⟶ 𝟙_ _} (hφ : φ ≠ 0) :
    ∃ φ' : X₀ ⊗ (D₀.functor ⋙ hG'.sheaves).obj W ≅ 𝟙_ _, φ = X₀ ◁ τ.app W ≫ φ'.hom := by
  have := hG'.full_sheaves
  have hz (I : HasZeroMorphisms (sheafColours BM)) : hG'.sheaves.PreservesZeroMorphisms := by
    obtain rfl : I = @Preadditive.preadditiveHasZeroMorphisms _ _ (additiveColours BM) :=
      Subsingleton.elim _ _
    have := hG'.additive_sheaves
    infer_instance
  obtain ⟨U', p, hp⟩ := exists_exactPairing_weightSpace_eq_top (ζ := ζ) (V := U) (a := -n)
    (eq_top_iff.2 fun u _ => hU' u)
  let _ := BraidedCategory.exactPairing_swap U U'
  obtain ⟨g, hg₀, hg⟩ := exists_form_of_exactPairing (C := ColoursQCoh hm BM) hG'.sheaves e
    (U' := U') (t := τ.app W) (hτ W hW fun u =>
      (neg_neg n ▸ hp ▸ Submodule.mem_top : u ∈ FDComod.weightSpace ζ U' n)) hφ
  have := FDComod.simple_of_finrank_eq_one (U ⊗ D₀.functor.obj W)
    (by rw [FDComod.finrank_tensorObj, hU, hW'])
  have := isIso_of_hom_simple hg₀
  exact ⟨whiskerRightIso e _ ≪≫ Functor.Monoidal.μIso hG'.sheaves U (D₀.functor.obj W) ≪≫
    hG'.sheaves.mapIso (asIso g) ≪≫ (Functor.Monoidal.εIso hG'.sheaves).symm, hg⟩

end SatakeTheory.MainEquivalence

end
