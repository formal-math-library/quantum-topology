import Canon.Other.Proofs.Category.Center.QuantumDouble
import Canon.Other.Proofs.Category.Center.Rigid
import Canon.Other.Proofs.Category.MuegerCentre
import Canon.Other.Proofs.Category.Semisimple
import Canon.Other.Proofs.Lemmas.Category.Rigidity.MonoidalFunctorPairing
import Canon.Other.Proofs.Lemmas.Category.Semisimple
import Mathlib.CategoryTheory.Limits.Shapes.Images
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Morphisms between the two images of a braided category in its centre

In a semisimple braided category the image of a morphism from an object crossed by the braiding
to one crossed by the inverse braiding is transparent. So when the Müger centre is trivial such a
morphism factors through the unit, and a morphism between products of the two images is a sum of
products: the functor from the category and its reverse to the centre is full on pairs.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [IsSemisimpleCategory C]

namespace DrinfeldCenter

omit [MonoidalPreadditive C] in
/-- The image of a morphism crossing the braiding to the inverse braiding is transparent. -/
theorem centralizes_image {X Y : C} (g : X ⟶ Y) (U : C)
    (h : g ▷ U ≫ (β_ U Y).inv = (β_ X U).hom ≫ U ◁ g) :
    Centralizes (Abelian.image g) U := by
  let e : X ⟶ Abelian.image g := Abelian.factorThruImage g
  let m : Abelian.image g ⟶ Y := Abelian.image.ι g
  obtain ⟨r₁, hr₁⟩ := exists_retract_of_epi e
  obtain ⟨r₂, hr₂⟩ := exists_retract_of_mono m
  have : IsSplitEpi (e ▷ U) := ⟨⟨⟨r₁.i ▷ U, by
    rw [← comp_whiskerRight, ← hr₁, r₁.retract, id_whiskerRight]⟩⟩⟩
  have : IsSplitMono (m ▷ U) := ⟨⟨⟨r₂.r ▷ U, by
    rw [← comp_whiskerRight, ← hr₂, r₂.retract, id_whiskerRight]⟩⟩⟩
  have hg : g = e ≫ m := (Abelian.image.fac g).symm
  rw [← BraidedCategory.braiding_naturality_left, hg, comp_whiskerRight, Category.assoc,
    Category.assoc, cancel_epi (e ▷ U)] at h
  unfold Centralizes
  rw [← cancel_mono (m ▷ U), Category.assoc, ← BraidedCategory.braiding_naturality_right,
    ← BraidedCategory.braiding_naturality_left_assoc, Category.id_comp, ← reassoc_of% h,
    Iso.inv_hom_id, Category.comp_id]

variable (hC : HasTrivialMuegerCentre C)
include hC

/-- A morphism from the braiding to the inverse braiding factors through the unit. -/
theorem mem_span_comp_unit {X Y : C} (g : (ofBraided C).obj X ⟶ (ofBraidedInv C).obj Y) :
    g.f ∈ Submodule.span k {h | ∃ (φ : X ⟶ 𝟙_ C) (φ' : 𝟙_ C ⟶ Y), φ ≫ φ' = h} := by
  let g' : X ⟶ Y := g.f
  obtain ⟨n, b, ⟨hb⟩, ⟨e⟩⟩ := hC _ fun U _ ↦ centralizes_image g' U (g.comm U)
  change g' ∈ _
  have hg : g' = ∑ i : Fin n, (Abelian.factorThruImage g' ≫ e.hom ≫ b.π i) ≫
      b.ι i ≫ e.inv ≫ Abelian.image.ι g' := by
    simp only [Category.assoc, ← Preadditive.comp_sum]
    simp only [← Category.assoc (b.π _), ← Preadditive.sum_comp, IsBilimit.total hb,
      Category.id_comp, Iso.hom_inv_id_assoc]
    exact (Abelian.image.fac g').symm
  rw [hg]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span ⟨_, _, rfl⟩

variable [RigidCategory C]

/-- A morphism between products of the two images is a sum of products. -/
theorem mem_span_tensorHom {x y x' y' : C}
    (f : (ofBraided C).obj x ⊗ (ofBraidedInv C).obj y ⟶
      (ofBraided C).obj x' ⊗ (ofBraidedInv C).obj y') :
    f.f ∈ Submodule.span k {h | ∃ (ψ : x ⟶ x') (ψ' : y ⟶ y'), ψ ⊗ₘ ψ' = h} := by
  let := mapExactPairing (ofBraided C) x' (x'ᘁ : C)
  let := mapExactPairing (ofBraidedInv C) y (yᘁ : C)
  have hε : (ε_ ((ofBraided C).obj x') ((ofBraided C).obj (x'ᘁ : C))).f = ε_ x' (x'ᘁ : C) := by
    change 𝟙 _ ≫ ε_ x' (x'ᘁ : C) ≫ 𝟙 _ = _
    simp
  have hη : (η_ ((ofBraidedInv C).obj y) ((ofBraidedInv C).obj (yᘁ : C))).f = η_ y (yᘁ : C) := by
    change 𝟙 _ ≫ η_ y (yᘁ : C) ≫ 𝟙 _ = _
    simp
  let g : (ofBraided C).obj ((x'ᘁ : C) ⊗ x) ⟶ (ofBraidedInv C).obj (y' ⊗ (yᘁ : C)) :=
    δ (ofBraided C) (x'ᘁ : C) x ≫ (ρ_ _).inv ≫
      (_ ◁ η_ ((ofBraidedInv C).obj y) ((ofBraidedInv C).obj (yᘁ : C))) ≫ (α_ _ _ _).hom ≫
      _ ◁ ((α_ _ _ _).inv ≫ f ▷ _ ≫ (α_ _ _ _).hom) ≫ (α_ _ _ _).inv ≫
      ε_ ((ofBraided C).obj x') ((ofBraided C).obj (x'ᘁ : C)) ▷ _ ≫ (λ_ _).hom ≫
      μ (ofBraidedInv C) y' (yᘁ : C)
  let fC : x ⊗ y ⟶ x' ⊗ y' := f.f
  let h : (x'ᘁ : C) ⊗ x ⟶ y' ⊗ (yᘁ : C) :=
    𝟙 _ ⊗≫ ((x'ᘁ : C) ⊗ x) ◁ η_ y (yᘁ : C) ⊗≫ (x'ᘁ : C) ◁ fC ▷ (yᘁ : C) ⊗≫
      ε_ x' (x'ᘁ : C) ▷ (y' ⊗ (yᘁ : C)) ⊗≫ 𝟙 _
  have hg : g.f = h := by
    simp only [g, comp_f, whiskerLeft_f, whiskerRight_f, associator_hom_f, associator_inv_f,
      rightUnitor_inv_f, leftUnitor_hom_f, hη, hε]
    change 𝟙 _ ≫ (ρ_ _).inv ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ ≫ 𝟙 _ = h
    simp only [h]
    monoidal
  let R : ((x'ᘁ : C) ⊗ x ⟶ y' ⊗ (yᘁ : C)) →ₗ[k] (x ⊗ y ⟶ x' ⊗ y') :=
    { toFun := fun h => 𝟙 _ ⊗≫ η_ x' (x'ᘁ : C) ▷ (x ⊗ y) ⊗≫ x' ◁ h ▷ y ⊗≫
        (x' ⊗ y') ◁ ε_ y (yᘁ : C) ⊗≫ 𝟙 _
      map_add' := fun a b => by simp [monoidalComp]
      map_smul' := fun r a => by simp [monoidalComp] }
  have hR : R h = fC := by
    calc
      _ = 𝟙 _ ⊗≫ η_ x' (x'ᘁ : C) ▷ (x ⊗ y) ⊗≫
            (x' ⊗ (x'ᘁ : C)) ◁ x ◁ η_ y (yᘁ : C) ▷ y ⊗≫
            (x' ⊗ (x'ᘁ : C)) ◁ fC ▷ ((yᘁ : C) ⊗ y) ⊗≫
            (x' ◁ ε_ x' (x'ᘁ : C) ▷ y') ▷ ((yᘁ : C) ⊗ y) ⊗≫
            (x' ⊗ y') ◁ ε_ y (yᘁ : C) ⊗≫ 𝟙 _ := by
        simp only [R, h, LinearMap.coe_mk, AddHom.coe_mk]; monoidal
      _ = 𝟙 _ ⊗≫ x ◁ η_ y (yᘁ : C) ▷ y ⊗≫
            (η_ x' (x'ᘁ : C) ▷ ((x ⊗ y) ⊗ (yᘁ : C) ⊗ y) ≫
              (x' ⊗ (x'ᘁ : C)) ◁ fC ▷ ((yᘁ : C) ⊗ y)) ⊗≫
            (x' ◁ ε_ x' (x'ᘁ : C) ▷ y') ▷ ((yᘁ : C) ⊗ y) ⊗≫
            (x' ⊗ y') ◁ ε_ y (yᘁ : C) ⊗≫ 𝟙 _ := by
        calc
          _ = 𝟙 _ ⊗≫ (η_ x' (x'ᘁ : C) ▷ (x ⊗ y) ≫
                (x' ⊗ (x'ᘁ : C)) ◁ (x ◁ ((λ_ y).inv ≫ η_ y (yᘁ : C) ▷ y ≫ (α_ _ _ _).hom))) ⊗≫
              (x' ⊗ (x'ᘁ : C)) ◁ fC ▷ ((yᘁ : C) ⊗ y) ⊗≫
              (x' ◁ ε_ x' (x'ᘁ : C) ▷ y') ▷ ((yᘁ : C) ⊗ y) ⊗≫
              (x' ⊗ y') ◁ ε_ y (yᘁ : C) ⊗≫ 𝟙 _ := by monoidal
          _ = _ := by rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ x ◁ η_ y (yᘁ : C) ▷ y ⊗≫ fC ▷ ((yᘁ : C) ⊗ y) ⊗≫
            (η_ x' (x'ᘁ : C) ▷ x' ⊗≫ x' ◁ ε_ x' (x'ᘁ : C)) ▷ (y' ⊗ (yᘁ : C) ⊗ y) ⊗≫
            (x' ⊗ y') ◁ ε_ y (yᘁ : C) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ x ◁ η_ y (yᘁ : C) ▷ y ⊗≫
            (fC ▷ ((yᘁ : C) ⊗ y) ≫ (x' ⊗ y') ◁ ε_ y (yᘁ : C)) ⊗≫ 𝟙 _ := by
        rw [evaluation_coevaluation'']; monoidal
      _ = 𝟙 _ ⊗≫ x ◁ (η_ y (yᘁ : C) ▷ y ⊗≫ y ◁ ε_ y (yᘁ : C)) ⊗≫ fC ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = fC := by rw [evaluation_coevaluation'']; monoidal
  change fC ∈ _
  rw [← hR]
  have hmem : h ∈ Submodule.span k {g' | ∃ (φ : (x'ᘁ : C) ⊗ x ⟶ 𝟙_ C)
      (φ' : 𝟙_ C ⟶ y' ⊗ (yᘁ : C)), φ ≫ φ' = g'} := hg ▸ mem_span_comp_unit k hC g
  have := Submodule.mem_map_of_mem (f := R) hmem
  rw [Submodule.map_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨φ, φ', rfl⟩, rfl⟩
  refine ⟨𝟙 _ ⊗≫ η_ x' (x'ᘁ : C) ▷ x ⊗≫ x' ◁ φ ⊗≫ 𝟙 _,
    𝟙 _ ⊗≫ φ' ▷ y ⊗≫ y' ◁ ε_ y (yᘁ : C) ⊗≫ 𝟙 _, ?_⟩
  simp only [R, LinearMap.coe_mk, AddHom.coe_mk]
  rw [tensorHom_def]
  monoidal

end DrinfeldCenter

end Canon
