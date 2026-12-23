/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.DefectTQFT.GModular.Neutral
import Canon.Lemmas.DrinfeldCenter.FactorizationPivotal
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Product.MergeLaws
import Canon.Lemmas.TensorCat.GCentre.Neutral

/-!
# Products in the degree one part of the `G`-centre of a modular crossed category

In degree `1` the `G`-centre is the Drinfeld centre of the neutral component, a modular category,
so morphisms of products are sums of products of morphisms and every object is a retract of a
sum of products.

## Main results

* `ShortProofs.SurgeryHQFT.mem_prodSpan_degree_one`
* `ShortProofs.SurgeryHQFT.exists_split_prod_degree_one`
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT

universe w w' v u

noncomputable section

namespace ShortProofs.SurgeryHQFT

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  (S : BraidedGCrossed k G C)

/-- The sums of products of morphisms between two products. -/
def prodSpan {U U' Y Y' : C} (hY : S.grading.component 1 Y) (hY' : S.grading.component 1 Y') :
    Submodule k (prodObj S U Y hY ⟶ prodObj S U' Y' hY') :=
  Submodule.span k (Set.range fun p : (U ⟶ U') × (Y ⟶ Y') => prodMap S hY hY' p.1 p.2)

theorem prodMap_mem_prodSpan {U U' Y Y' : C} (hY : S.grading.component 1 Y)
    (hY' : S.grading.component 1 Y') (f : U ⟶ U') (g : Y ⟶ Y') :
    prodMap S hY hY' f g ∈ prodSpan S hY hY' :=
  Submodule.subset_span ⟨(f, g), rfl⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A product of morphisms passes the swap of the factors. -/
theorem tensor_neutralSwap {A A' B B' : C} (hB : S.grading.component 1 B)
    (hB' : S.grading.component 1 B') (f : A ⟶ A') (g : B ⟶ B') :
    (ofNeutralMap S hB hB' g ⊗ₘ ofCrossedMap S f) ≫ (neutralSwap S A' hB').hom =
      (neutralSwap S A hB).hom ≫ prodMap S hB hB' f g := by
  refine Grading.GCentre.hom_ext ?_
  change (g ⊗ₘ f) ≫ (S.trivialBraiding B' hB' A').hom =
    (S.trivialBraiding B hB A).hom ≫ (f ⊗ₘ g)
  rw [MonoidalCategory.tensorHom_def g, MonoidalCategory.tensorHom_def f, Category.assoc,
    S.trivialBraiding_naturality_right B' hB' f,
    reassoc_of% S.trivialBraiding_naturality_left hB hB' g A, whisker_exchange]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
theorem component_one_tensor {A B : C} (hA : S.grading.component 1 A)
    (hB : S.grading.component 1 B) : S.grading.component 1 (A ⊗ B) := by
  simpa using S.grading.tensor_mem hA hB

variable [IsAlgClosed k] [RightRigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  (hS : S.IsGModular)

include hS in
/-- The Drinfeld centre of the neutral component is the product of its two copies. -/
theorem isDeligneProduct_neutral :
    letI := GModular.neutralBraided S
    IsDeligneProduct k
      ((DrinfeldCenter.ofBraided (S.grading.component 1).FullSubcategory).prod
          (DrinfeldCenter.ofReverseBraided (S.grading.component 1).FullSubcategory) ⋙
        tensor (DrinfeldCenter (S.grading.component 1).FullSubcategory)) := by
  let _ := GModular.neutralBraided S
  let _ := S.grading.componentRigid
  let _ := (S.grading.component 1).pivotalFullSubcategory fun _ h => S.grading.rightDual_mem h
  have : IsSpherical (S.grading.component 1).FullSubcategory :=
    (S.grading.component 1).isSpherical_fullSubcategory fun _ h => S.grading.rightDual_mem h
  exact DrinfeldCenter.isDeligneProduct_ofBraided_ofReverseBraided_of_pivotalTwist
    (GModular.isModular_neutral hS)

variable {S}

include hS in
/-- In degree `1` every morphism of products is a sum of products of morphisms. -/
theorem mem_prodSpan_degree_one {A A' B B' : C} (hA : S.grading.component 1 A)
    (hA' : S.grading.component 1 A') (hB : S.grading.component 1 B)
    (hB' : S.grading.component 1 B') (F : prodObj S A B hB ⟶ prodObj S A' B' hB') :
    F ∈ prodSpan S hB hB' := by
  let _ := GModular.neutralBraided S
  obtain ⟨e, he⟩ := (isDeligneProduct_neutral S hS).exists_homEquiv
    (⟨B, hB⟩ : (S.grading.component 1).FullSubcategory) ⟨B', hB'⟩ ⟨A, hA⟩ ⟨A', hA'⟩
  have hm := component_one_tensor S hB hA
  have hm' := component_one_tensor S hB' hA'
  let F₀ := (neutralSwap S A hB).hom ≫ F ≫ (neutralSwap S A' hB').inv
  let Φ : ∀ t, ofNeutral S B hB ⊗ ofCrossed S A ⟶ ofNeutral S B' hB' ⊗ ofCrossed S A' := fun t =>
    Grading.GCentre.ofCenterHom (A := ofNeutral S B hB ⊗ ofCrossed S A)
      (B := ofNeutral S B' hB' ⊗ ofCrossed S A') (hA := hm) (hB := hm') (e t)
  obtain ⟨t, ht⟩ := e.surjective (Grading.GCentre.toCenterHom hm hm' F₀)
  have hF : Φ t = F₀ := by
    refine Grading.GCentre.hom_ext ?_
    change ((DrinfeldCenter.forget _).map (e t)).hom = _
    rw [ht]
    rfl
  have key : ∀ t, (neutralSwap S A hB).inv ≫ Φ t ≫ (neutralSwap S A' hB').hom ∈
      prodSpan S hB hB' := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero =>
      have h0 : Φ 0 = 0 := Grading.GCentre.hom_ext (by
        change ((DrinfeldCenter.forget _).map (e 0)).hom = 0
        rw [map_zero]
        rfl)
      rw [h0]
      simp only [Limits.zero_comp, Limits.comp_zero]
      exact Submodule.zero_mem _
    | tmul g f =>
      have h1 : Φ (g ⊗ₜ f) = ofNeutralMap S hB hB' g.hom ⊗ₘ ofCrossedMap S f.hom :=
        Grading.GCentre.hom_ext (by
          change ((DrinfeldCenter.forget _).map (e (g ⊗ₜ f))).hom = g.hom ⊗ₘ f.hom
          rw [he]
          rfl)
      rw [h1]
      erw [tensor_neutralSwap, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      exact prodMap_mem_prodSpan S hB hB' f.hom g.hom
    | add t t' h h' =>
      have h2 : Φ (t + t') = Φ t + Φ t' := Grading.GCentre.hom_ext (by
        change ((DrinfeldCenter.forget _).map (e (t + t'))).hom = _
        rw [map_add]
        rfl)
      rw [h2, Preadditive.add_comp, Preadditive.comp_add]
      exact Submodule.add_mem _ h h'
  have := key t
  rwa [hF, show (neutralSwap S A hB).inv ≫ F₀ ≫ (neutralSwap S A' hB').hom = F by
    simp only [F₀, Category.assoc, Iso.inv_hom_id_assoc]
    exact (Category.assoc _ _ _).trans
      ((congrArg (F ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id F))]
    at this

include hS in
/-- Every object of degree `1` of the `G`-centre splits through products. -/
theorem exists_split_prod_degree_one (Z : S.grading.GCentre) (hZ : S.grading.component 1 Z.1) :
    ∃ (n : ℕ) (A B : Fin n → C) (_ : ∀ i, S.grading.component 1 (A i))
      (hB : ∀ i, S.grading.component 1 (B i))
      (p : ∀ i, Z ⟶ prodObj S (A i) (B i) (hB i)) (q : ∀ i, prodObj S (A i) (B i) (hB i) ⟶ Z),
      ∑ i, (p i).f ≫ (q i).f = 𝟙 Z.1 := by
  let _ := GModular.neutralBraided S
  obtain ⟨n, Y, X, b, ⟨hb⟩, ⟨e⟩⟩ :=
    (isDeligneProduct_neutral S hS).exists_biproduct (Grading.GCentre.toCenter Z hZ)
  refine ⟨n, fun i => (X i).obj, fun i => (Y i).obj, fun i => (X i).property,
    fun i => (Y i).property, fun i => ?_, fun i => ?_, ?_⟩
  · exact Grading.GCentre.ofCenterHom (A := Z)
      (B := ofNeutral S (Y i).obj (Y i).property ⊗ ofCrossed S (X i).obj) (hA := hZ)
      (hB := component_one_tensor S (Y i).property (X i).property)
      (e.inv ≫ b.π i) ≫ (neutralSwap S (X i).obj (Y i).property).hom
  · exact (neutralSwap S (X i).obj (Y i).property).inv ≫ Grading.GCentre.ofCenterHom
      (A := ofNeutral S (Y i).obj (Y i).property ⊗ ofCrossed S (X i).obj) (B := Z)
      (hA := component_one_tensor S (Y i).property (X i).property) (hB := hZ)
      (b.ι i ≫ e.hom)
  · have htot : ∑ i, (e.inv ≫ b.π i) ≫ b.ι i ≫ e.hom = 𝟙 (Grading.GCentre.toCenter Z hZ) := by
      calc _ = e.inv ≫ (∑ i, b.π i ≫ b.ι i) ≫ e.hom := by
            simp [Preadditive.sum_comp, Preadditive.comp_sum]
        _ = _ := by rw [IsBilimit.total hb]; simp
    have h := congrArg (fun f => (S.grading.component 1).ι.map
      ((DrinfeldCenter.forget (S.grading.component 1).FullSubcategory).map f)) htot
    simp only [Functor.map_sum] at h
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
    change (_ ≫ (S.trivialBraiding (Y i).obj (Y i).property (X i).obj).hom) ≫
      (S.trivialBraiding (Y i).obj (Y i).property (X i).obj).inv ≫ _ = _
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (Iso.hom_inv_id _)).trans (Category.id_comp _)))).trans ?_)
    simp only [Functor.map_comp]
    rfl

end ShortProofs.SurgeryHQFT

end
