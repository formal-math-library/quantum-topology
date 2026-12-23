/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.ExternalProducts.HomComparison

/-!
# Maps to sums of external products

Let `I_i` be finitely many coherent D-modules on `Y` without maps between them other than the
scalars, `K` a D-module on `X × Y` and `E_i ⊠ I_i ⟶ K` universal maps from external products with
the `I_i`. By the Künneth formula the map to `K` from the sum of the `E_i ⊠ I_i` is bijective on the
maps from the external products of coherent modules on `X` with the `I_i`.

## Main results

* `SatakeTheory.bijective_comp_sigma_desc`
-/

noncomputable section

universe w v u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsSatake

open scoped TensorProduct

namespace SatakeTheory

/-- An object with no maps to the other terms of a finite coproduct maps to the coproduct through
the remaining one. -/
theorem bijective_comp_sigma_ι {C : Type u} [Category.{v} C] [Preadditive C] {ι : Type w} [Finite ι]
    {A : C} (S : ι → C) [HasCoproduct S] (i : ι) (h : ∀ j, j ≠ i → ∀ g : A ⟶ S j, g = 0) :
    Function.Bijective fun g : A ⟶ S i => g ≫ Sigma.ι S i := by
  classical
  have := Fintype.ofFinite ι
  have hid : ∑ j, Sigma.π S j ≫ Sigma.ι S j = 𝟙 (∐ S) := Sigma.hom_ext _ _ fun j => by
    rw [Preadditive.comp_sum, Finset.sum_eq_single j, Sigma.ι_π_eq_id_assoc, Category.comp_id]
    · exact fun l _ hl => by rw [Sigma.ι_π_of_ne_assoc _ hl.symm, zero_comp]
    · exact fun hj => absurd (Finset.mem_univ j) hj
  refine ⟨fun g g' hg => by simpa using congrArg (· ≫ Sigma.π S i) hg,
    fun g => ⟨g ≫ Sigma.π S i, ?_⟩⟩
  refine Eq.trans ?_ ((congrArg (g ≫ ·) hid).trans (Category.comp_id g))
  simp only [Preadditive.comp_sum]
  rw [Finset.sum_eq_single i, Category.assoc]
  · exact fun j _ hj => by rw [← Category.assoc, h j hj (g ≫ Sigma.π S j), zero_comp]
  · exact fun hj => absurd (Finset.mem_univ i) hj

attribute [local instance] sectionsAlgebra smooth_prod

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [Smooth Y.hom] [QuasiCompact X.hom] [QuasiCompact Y.hom]
  {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N N' : SheafOfModules.{u} (differentialOperatorSheaf Y)}

/-- If the endomorphisms of `N` are the scalars the maps `M ⊠ N ⟶ M' ⊠ N` are those of the first
factor. -/
theorem bijective_externalProduct_map (hM : IsCoherentDModule M) (hN : IsCoherentDModule N)
    (hM' : isQuasicoherentDModule X M') (hk : ∀ f : N ⟶ N, ∃ r : k, f = r • 𝟙 N)
    (h0 : ¬ IsZero N) :
    Function.Bijective fun f : M ⟶ M' => ((externalProduct X Y).map f).app N := by
  obtain ⟨e, he⟩ := exists_linearEquiv_externalProduct_hom hM hN hM' hN.1
  let i : k ≃ₗ[k] (N ⟶ N) := LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (𝟙 N))
    ⟨smul_left_injective k fun h => h0 ((IsZero.iff_id_eq_zero N).2 h), fun f =>
      (hk f).imp fun r hr => hr.symm⟩
  let j := ((TensorProduct.rid k (M ⟶ M')).symm.trans
    (TensorProduct.congr (LinearEquiv.refl k _) i)).trans e
  refine (congrArg Function.Bijective (funext fun f => ?_)).mp j.bijective
  refine (congrArg (fun g => e (f ⊗ₜ g)) (one_smul k (𝟙 N))).trans ((he f (𝟙 N)).trans ?_)
  rw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- If there are no maps from `N` to `N'` there are none from `M ⊠ N` to `M' ⊠ N'`. -/
theorem externalProduct_hom_eq_zero (hM : IsCoherentDModule M) (hN : IsCoherentDModule N)
    (hM' : isQuasicoherentDModule X M') (hN' : isQuasicoherentDModule Y N')
    (h0 : ∀ f : N ⟶ N', f = 0)
    (g : ((externalProduct X Y).obj M).obj N ⟶ ((externalProduct X Y).obj M').obj N') : g = 0 := by
  obtain ⟨e, he⟩ := exists_linearEquiv_externalProduct_hom hM hN hM' hN'
  have : Subsingleton (N ⟶ N') := ⟨fun f f' => (h0 f).trans (h0 f').symm⟩
  rw [← e.apply_symm_apply g, Subsingleton.elim (e.symm g) 0, map_zero]

variable {ι : Type w} [Finite ι] {I : ι → SheafOfModules.{u} (differentialOperatorSheaf Y)}
  (hI : ∀ i, IsCoherentDModule (I i)) (h0 : ∀ i j, i ≠ j → ∀ f : I i ⟶ I j, f = 0)
  (hk : ∀ i, ∀ f : I i ⟶ I i, ∃ r : k, f = r • 𝟙 (I i)) (hz : ∀ i, ¬ IsZero (I i))

include hI h0 hk hz in
/-- **The map from the sum of the external products is bijective on the maps from external
products with the same modules.** -/
theorem bijective_comp_sigma_desc {K : SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y))}
    {E : ι → DModule X} (v : ∀ i, ((externalProduct X Y).obj (E i).obj).obj (I i) ⟶ K) (i : ι)
    (hM : IsCoherentDModule M) (h : Function.Bijective fun f : M ⟶ (E i).obj =>
      ((externalProduct X Y).map f).app (I i) ≫ v i) :
    Function.Bijective fun g : ((externalProduct X Y).obj M).obj (I i) ⟶
        ∐ fun j => ((externalProduct X Y).obj (E j).obj).obj (I j) => g ≫ Sigma.desc v := by
  have h1 := bijective_externalProduct_map hM (hI i) (E i).property (hk i) (hz i)
  have h2 := bijective_comp_sigma_ι (A := ((externalProduct X Y).obj M).obj (I i))
    (fun j => ((externalProduct X Y).obj (E j).obj).obj (I j)) i
    fun j hj => externalProduct_hom_eq_zero hM (hI i) (E j).property (hI j).1 (h0 i j hj.symm)
  refine (Function.Bijective.of_comp_iff _ (h2.comp h1)).1
    ((congrArg Function.Bijective (funext fun f => ?_)).mp h)
  simp only [Function.comp_apply, Category.assoc, Sigma.ι_desc]

end SatakeTheory
