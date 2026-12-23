import Canon.Lemmas.Comodule.GradingTwist
import Canon.Lemmas.MainEquivalence.HighestParts.SummedTensorators
import Canon.Lemmas.SatakeTheory.Unique.MonoidalOfTensorator
import Canon.Lemmas.SatakeTheory.Unique.SimpleScalars
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# Products given on representations of one weight

Let irreducible representations have one weight for a grading.  Natural automorphisms of the tensor
products, one for each weight of the first factor, that are associative on representations of one
weight, change the products of a monoidal functor.

## Main definitions

* `MainEquivalence.pureRepresentations`: the representations of one weight.
* `MainEquivalence.ofPure`: their inclusion as a monoidal functor.

## Main result

* `MainEquivalence.exists_coreMonoidal_of_weights`: the new products.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory FDComod Functor.LaxMonoidal
open scoped TensorProduct

namespace MainEquivalence

variable {k A : Type u} [Field k] [CommRing A] [Bialgebra k A] {X : Type*} [AddCommGroup X]
  {ζ : A →ₐc[k] AddMonoidAlgebra k X}

variable (ζ) in
/-- The representations of one weight, with this weight. -/
abbrev pureRepresentations : ObjectProperty (Discrete X × FDComod.{u, u} k A) :=
  fun p => weightSpace ζ p.2 p.1.as = ⊤

instance : (pureRepresentations ζ).IsMonoidal where
  prop_unit := Submodule.eq_top_iff'.2 fun c => mem_weightSpace_unitObj ζ c
  prop_tensor p q hp hq := Submodule.eq_top_iff'.2 fun (v : p.2 ⊗[k] q.2) => by
    induction v using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | add v w hv hw => exact add_mem hv hw
    | tmul v w =>
      exact tmul_mem_weightSpace_tensorObj ζ (hp ▸ Submodule.mem_top : v ∈ weightSpace ζ p.2 _)
        (hq ▸ Submodule.mem_top : w ∈ weightSpace ζ q.2 _)

variable (ζ) in
/-- The representations of one weight as representations. -/
def ofPure : (pureRepresentations ζ).FullSubcategory ⥤ FDComod.{u, u} k A :=
  (pureRepresentations ζ).ι ⋙ CategoryTheory.Prod.snd _ _

instance : (ofPure ζ).Monoidal := Functor.CoreMonoidal.toMonoidal
  { εIso := Iso.refl _
    μIso := fun _ _ => Iso.refl _
    μIso_hom_natural_left := fun f r => by
      change (ofPure ζ).map f ▷ (ofPure ζ).obj r ≫ 𝟙 _ = 𝟙 _ ≫ (ofPure ζ).map f ▷ (ofPure ζ).obj r
      simp
    μIso_hom_natural_right := fun r f => by
      change (ofPure ζ).obj r ◁ (ofPure ζ).map f ≫ 𝟙 _ = 𝟙 _ ≫ (ofPure ζ).obj r ◁ (ofPure ζ).map f
      simp
    associativity := fun p q r => by
      change 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (α_ ((ofPure ζ).obj p) _ _).hom = (α_ _ _ _).hom ≫ _ ◁ 𝟙 _ ≫ 𝟙 _
      simp
    left_unitality := fun p => by
      change (λ_ ((ofPure ζ).obj p)).hom = 𝟙 _ ▷ _ ≫ 𝟙 _ ≫ (λ_ ((ofPure ζ).obj p)).hom
      simp
    right_unitality := fun p => by
      change (ρ_ ((ofPure ζ).obj p)).hom = _ ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ ((ofPure ζ).obj p)).hom
      simp }

/-- Maps between representations of different weights are zero. -/
theorem eq_zero_of_weightSpace_eq_top {V W : FDComod k A} {x y : X} (hV : weightSpace ζ V x = ⊤)
    (hW : weightSpace ζ W y = ⊤) (h : x ≠ y) (f : V ⟶ W) : f = 0 := by
  classical
  refine hom_ext (LinearMap.ext fun v => ?_)
  have h₁ := LinearMap.congr_fun (act_comm (weightFunctional ζ x) f) v
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    act_weightFunctional_eq ζ V (hV ▸ Submodule.mem_top : v ∈ weightSpace ζ V x), if_pos rfl,
    act_weightFunctional_eq ζ W (hW ▸ Submodule.mem_top : _ ∈ weightSpace ζ W y),
    if_neg h.symm] at h₁
  exact h₁

/-- Maps between representations of one weight are zero or keep the weight. -/
theorem eq_zero_or_exists_ofPure_map {p q : (pureRepresentations ζ).FullSubcategory}
    (f : (ofPure ζ).obj p ⟶ (ofPure ζ).obj q) : f = 0 ∨ ∃ g, (ofPure ζ).map g = f := by
  obtain ⟨⟨⟨x⟩, V⟩, hV⟩ := p
  obtain ⟨⟨⟨y⟩, W⟩, hW⟩ := q
  rcases eq_or_ne x y with rfl | h
  · exact .inr ⟨ObjectProperty.homMk (𝟙 _, f), rfl⟩
  · exact .inl (eq_zero_of_weightSpace_eq_top hV hW h f)

variable {𝒟 : Type*} [Category* 𝒟] [Preadditive 𝒟] [MonoidalCategory 𝒟] [MonoidalPreadditive 𝒟]
  [TensorCat.IsSemisimple (FDComod k A)]

variable (ζ) in
/-- **Products given on representations of one weight extend** to all representations, if the
irreducible ones have one weight. -/
theorem exists_coreMonoidal_of_weights
    (hζ₀ : ∀ (V : FDComod k A) [Simple V], ∃ x, weightSpace ζ V x = ⊤)
    (ε : X → ∀ V W : FDComod k A, V ⊗ W ≅ V ⊗ W)
    (natural : ∀ x {V V' W W' : FDComod k A} (f : V ⟶ V') (f' : W ⟶ W'),
      (f ⊗ₘ f') ≫ (ε x V' W').hom = (ε x V W).hom ≫ (f ⊗ₘ f'))
    (assoc : ∀ x y (V W Z : FDComod k A), weightSpace ζ V x = ⊤ → weightSpace ζ W y = ⊤ →
      (ε x V W).hom ▷ Z ≫ (ε (x + y) (V ⊗ W) Z).hom ≫ (α_ V W Z).hom =
        (α_ V W Z).hom ≫ V ◁ (ε y W Z).hom ≫ (ε x V (W ⊗ Z)).hom)
    (F : FDComod k A ⥤ 𝒟) [F.Monoidal] [F.Additive] :
    ∃ c : F.CoreMonoidal, ∀ x V W, weightSpace ζ V x = ⊤ →
      (c.μIso V W).hom = μ F V W ≫ F.map (ε x V W).hom := by
  have hE (V : FDComod k A) : ∃ (n : ℕ) (p : Fin n → (pureRepresentations ζ).FullSubcategory)
      (i : ∀ j, (ofPure ζ).obj (p j) ⟶ V) (r : ∀ j, V ⟶ (ofPure ζ).obj (p j)),
        ∑ j, r j ≫ i j = 𝟙 V := by
    obtain ⟨n, S, i, r, hS, h⟩ := SatakeTheory.exists_simple_sum V
    choose x hx using fun j => have := hS j; hζ₀ (S j)
    exact ⟨n, fun j => ⟨(⟨x j⟩, S j), hx j⟩, i, r, h⟩
  obtain ⟨m, natural', assoc', h⟩ := exists_tensorator_of_sums (ofPure ζ) F hE
    eq_zero_or_exists_ofPure_map
    (fun p q => Functor.Monoidal.μIso F p.obj.2 q.obj.2 ≪≫ F.mapIso (ε p.obj.1.as p.obj.2 q.obj.2))
    (fun {p p' q q'} f g => by
      obtain ⟨⟨⟨x⟩, V⟩, hV⟩ := p
      obtain ⟨⟨⟨x'⟩, V'⟩, hV'⟩ := p'
      obtain rfl : x = x' := Discrete.eq_of_hom f.hom.1
      change (F.map f.hom.2 ⊗ₘ F.map g.hom.2) ≫ μ F V' _ ≫ F.map (ε x V' q'.obj.2).hom =
        (μ F V _ ≫ F.map (ε x V q.obj.2).hom) ≫ F.map (f.hom.2 ⊗ₘ g.hom.2)
      rw [μ_natural_assoc, ← F.map_comp, natural, F.map_comp, Category.assoc]) fun p q r => by
    change (μ F p.obj.2 q.obj.2 ≫ F.map (ε p.obj.1.as _ _).hom) ▷ F.obj r.obj.2 ≫
      (μ F (p.obj.2 ⊗ q.obj.2) r.obj.2 ≫ F.map (ε (p.obj.1.as + q.obj.1.as) _ _).hom) ≫
        F.map (α_ p.obj.2 q.obj.2 r.obj.2).hom = (α_ _ _ _).hom ≫
          F.obj p.obj.2 ◁ (μ F q.obj.2 r.obj.2 ≫ F.map (ε q.obj.1.as _ _).hom) ≫
            μ F p.obj.2 (q.obj.2 ⊗ r.obj.2) ≫ F.map (ε p.obj.1.as _ _).hom
    have h := assoc p.obj.1.as q.obj.1.as _ _ r.obj.2 p.property q.property
    rw [comp_whiskerRight, Category.assoc, Category.assoc, μ_natural_left_assoc, ← F.map_comp,
      ← F.map_comp, h]
    simp
  obtain ⟨c, hc⟩ := SatakeTheory.exists_coreMonoidal F m natural' assoc' (Functor.Monoidal.εIso F)
  refine ⟨c, fun x V W hV => ?_⟩
  rw [hc]
  refine Functor.hom_ext_of_sums (F := F ⋙ tensorLeft (F.obj V)) hE fun q i => ?_
  have h₁ : (m V ((ofPure ζ).obj q)).hom = μ F V _ ≫ F.map (ε x V _).hom :=
    ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (F.map_id _).symm)).trans
      (h ⟨(⟨x⟩, V), hV⟩ q)
  have h₂ := natural' (𝟙 V) i
  have h₃ := natural x (𝟙 V) i
  rw [F.map_id, id_tensorHom, id_tensorHom, h₁] at h₂
  rw [id_tensorHom] at h₃
  refine h₂.trans ?_
  rw [Category.assoc, ← F.map_comp, ← h₃, F.map_comp]
  exact (μ_natural_right_assoc F V i _).symm

end MainEquivalence
