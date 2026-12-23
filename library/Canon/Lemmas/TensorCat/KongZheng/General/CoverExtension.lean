/-
Natural transformations out of right exact functors, read on a projective generator.
-/
import Canon.Lemmas.TensorCat.FiniteCoend.Generator

/-!
# Natural transformations read on a projective generator

Let `G` be a projective object of an abelian category such that every object is a quotient of a
finite direct sum of copies of `G`. A natural transformation out of a right exact functor is
determined by its component at `G`, which can be any morphism that commutes with the endomorphisms
of `G`.

* `FurtherNotions.Covers.existsUnique_natTrans`: functors of one variable.
* `FurtherNotions.Covers.existsUnique_natTrans₂`: functors of two variables.
-/

namespace FurtherNotions.Covers

open CategoryTheory CategoryTheory.Limits

universe v u v₁ u₁ v₂ u₂

attribute [local instance] Abelian.hasFiniteBiproducts

variable {C : Type u} [Category.{v} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Preadditive D]
  {G : C} (hG : Covers G)

include hG

/-- Morphisms out of a value of a right exact functor agree if they agree after the morphisms
out of `G`. -/
theorem hom_ext_map (Φ : C ⥤ D) [Φ.Additive] [PreservesFiniteColimits Φ] {X : C} {Y : D}
    {f g : Φ.obj X ⟶ Y} (h : ∀ s : G ⟶ X, Φ.map s ≫ f = Φ.map s ≫ g) : f = g := by
  obtain ⟨n, s, hs⟩ := hG X
  rw [← cancel_epi (Φ.map (biproduct.desc s)), biproduct.desc_eq, Φ.map_sum, Preadditive.sum_comp,
    Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i _ => by
    rw [Φ.map_comp, Category.assoc, Category.assoc, h]

variable [Projective G]

/-- **Extension from a generator.** -/
theorem existsUnique_natTrans (Φ Ψ : C ⥤ D) [Φ.Additive] [PreservesFiniteColimits Φ] [Ψ.Additive]
    {φ : Φ.obj G ⟶ Ψ.obj G} (hφ : ∀ r : G ⟶ G, Φ.map r ≫ φ = φ ≫ Ψ.map r) :
    ∃! α : Φ ⟶ Ψ, α.app G = φ := by
  have ex : ∀ X : C, ∃ a : Φ.obj X ⟶ Ψ.obj X, ∀ s : G ⟶ X, Φ.map s ≫ a = φ ≫ Ψ.map s := by
    intro X
    obtain ⟨n, s, hs⟩ := hG X
    let q := biproduct.desc s
    let t : Φ.obj (⨁ fun _ : Fin n => G) ⟶ Ψ.obj X :=
      ∑ i, Φ.map (biproduct.π _ i) ≫ φ ≫ Ψ.map (s i)
    have ht : ∀ r : G ⟶ ⨁ fun _ : Fin n => G, Φ.map r ≫ t = φ ≫ Ψ.map (r ≫ q) := fun r => by
      have hq : q = ∑ i, biproduct.π _ i ≫ s i := biproduct.desc_eq
      simp only [t, hq, Preadditive.comp_sum, Ψ.map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Φ.map_comp_assoc, reassoc_of% (hφ _), ← Ψ.map_comp, Category.assoc]
    have hk : Φ.map (kernel.ι q) ≫ t = 0 := hG.hom_ext_map Φ fun r => by
      rw [← Φ.map_comp_assoc, ht, Category.assoc, kernel.condition, comp_zero, Ψ.map_zero,
        comp_zero, comp_zero]
    have hc := CokernelCofork.mapIsColimit _
      (Abelian.epiIsCokernelOfKernel _ (kernelIsKernel q)) Φ
    obtain ⟨a, ha⟩ : ∃ a : Φ.obj X ⟶ Ψ.obj X, Φ.map q ≫ a = t :=
      ⟨hc.desc (CokernelCofork.ofπ t hk), hc.fac _ WalkingParallelPair.one⟩
    refine ⟨a, fun r => ?_⟩
    rw [← Projective.factorThru_comp r q, Φ.map_comp, Category.assoc, ha, ht]
  choose a ha using ex
  have haG : a G = φ := by simpa using ha G (𝟙 G)
  refine ⟨{ app := a, naturality := fun X Y f => hG.hom_ext_map Φ fun s => ?_ }, haG,
    fun β hβ => ?_⟩
  · rw [← Φ.map_comp_assoc, ha, reassoc_of% (ha X s), Ψ.map_comp]
  · ext X
    exact hG.hom_ext_map Φ fun s => by rw [β.naturality, hβ, ha]

/-- **Extension from a pair of generators.** -/
theorem existsUnique_natTrans₂ {C' : Type u₁} [Category.{v₁} C'] [Abelian C'] {G' : C'}
    (hG' : Covers G') [Projective G'] (Φ Ψ : C ⥤ C' ⥤ D)
    (hΦ : ∀ Y, (Φ.flip.obj Y).Additive ∧ PreservesFiniteColimits (Φ.flip.obj Y))
    (hΦ' : ∀ X, (Φ.obj X).Additive ∧ PreservesFiniteColimits (Φ.obj X))
    (hΨ : ∀ Y, (Ψ.flip.obj Y).Additive) (hΨ' : ∀ X, (Ψ.obj X).Additive)
    {φ : (Φ.obj G).obj G' ⟶ (Ψ.obj G).obj G'}
    (hφ : ∀ r : G ⟶ G, (Φ.map r).app G' ≫ φ = φ ≫ (Ψ.map r).app G')
    (hφ' : ∀ r : G' ⟶ G', (Φ.obj G).map r ≫ φ = φ ≫ (Ψ.obj G).map r) :
    ∃! α : Φ ⟶ Ψ, (α.app G).app G' = φ := by
  have h₁ := fun Y => (hΦ Y).1
  have h₂ := fun Y => (hΦ Y).2
  have h₃ := fun X => (hΦ' X).1
  have h₄ := fun X => (hΦ' X).2
  obtain ⟨β, hβ, hu⟩ := hG.existsUnique_natTrans (Φ.flip.obj G') (Ψ.flip.obj G') hφ
  have hβ' : ∀ (X : C) (r : G' ⟶ G'),
      (Φ.obj X).map r ≫ β.app X = β.app X ≫ (Ψ.obj X).map r := fun X r =>
    hG.hom_ext_map (Φ.flip.obj G') fun s => by
      have hs := β.naturality s
      simp only [Functor.flip_obj_map, Functor.flip_obj_obj] at hs ⊢
      rw [← NatTrans.naturality_assoc, hs, reassoc_of% hs, hβ, ← NatTrans.naturality,
        reassoc_of% (hφ' r)]
  choose γ hγ hγ' using fun X => hG'.existsUnique_natTrans (Φ.obj X) (Ψ.obj X) (hβ' X)
  refine ⟨{ app := γ, naturality := fun X X' f => ?_ }, ?_, fun α hα => ?_⟩
  · ext Y
    refine hG'.hom_ext_map (Φ.obj X) fun s => ?_
    have hf := β.naturality f
    simp only [Functor.flip_obj_map, Functor.flip_obj_obj] at hf
    rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.naturality_assoc, NatTrans.naturality, hγ,
      NatTrans.naturality_assoc, hγ, reassoc_of% hf, NatTrans.naturality]
  · exact (hγ G).trans hβ
  · ext X : 2
    exact hγ' X _ (NatTrans.congr_app (hu (α.flipApp G') hα) X)

end FurtherNotions.Covers
