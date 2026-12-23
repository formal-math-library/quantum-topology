/-
The structure morphisms of a transparent equivariant object, when the grading is faithful.
-/
import Canon.Lemmas.TensorCat.GCrossed.Nondegenerate.Centralizer
import Canon.TensorCat.Centralizer

/-!
# Transparent equivariant objects for a faithful grading

Let the grading of a braided `G`-crossed fusion category be faithful.  If a sum of unit objects
`Z` of the equivariantization centralizes all equivariant objects, then every morphism from the
unit object to `Z` is equivariant
(`TensorCat.BraidedGCrossed.isHom_unit_of_centralize`), so `Z` is a direct sum of copies of the
unit object of the equivariantization
(`TensorCat.BraidedGCrossed.exists_bicone_of_centralize`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

namespace TensorCat

namespace BraidedGCrossed

variable {k : Type w} [Field k] {G : Type w'} [Group G] [Finite G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]
  (S : BraidedGCrossed k G C) [BraidedCategory (Equivariant S.action)]

include k in
/-- For a faithful grading, every morphism from the unit object to a transparent sum of unit
objects commutes with the structure morphisms. -/
theorem isHom_unit_of_centralize (hβ : S.BraidingRule) (hfaith : S.grading.IsFaithful)
    (Z : Equivariant S.action) (hZU : IsUnitSum Z.obj) (hZ : ∀ Y, Centralize Z Y)
    (f : 𝟙_ C ⟶ Z.obj) : Equivariant.IsHom (𝟙_ (Equivariant S.action)) Z f := by
  intro g
  have := Fintype.ofFinite G
  have := S.grading.monoidalPreadditive
  have : ∀ g, (S.action.F g).Additive := fun g => ⟨fun {_ _ f f'} => S.map_add g f f'⟩
  have := IsLocallyFinite.hasFiniteBiproducts k C
  change (S.action.F g).map f ≫ (Z.u g).hom = η (S.action.F g) ≫ f
  set d : 𝟙_ C ⟶ Z.obj :=
    Functor.LaxMonoidal.ε (S.action.F g) ≫ (S.action.F g).map f ≫ (Z.u g).hom with hd
  suffices hdf : d = f by
    rw [← hdf, hd, Functor.Monoidal.η_ε_assoc]
    simp only [← hd, hdf]
  -- a non-zero object of degree `g`
  obtain ⟨W, hW, hW0⟩ := hfaith g
  obtain ⟨V, ι, π, hself, -, -, -⟩ := Equivariant.exists_induced S.action W
  have hW' : S.grading.component g ((S.action.F 1).obj W) := by
    simpa using S.map_component 1 g W hW
  have hW'0 : ¬ IsZero ((S.action.F 1).obj W) := fun h =>
    hW0 (h.of_iso (S.action.unitIso.app W).symm)
  set W' := (S.action.F 1).obj W with hW'def
  have hZ1 := S.component_one_of_isUnitSum hZU
  have hm := (centralize_iff_val S V Z).mp (hZ V).symm
  rw [braiding_val_of_component_one S hβ Z V hZ1] at hm
  have hc : (S.braiding g W' hW' (𝟙_ C)).hom =
      (ρ_ W').hom ≫ (λ_ W').inv ≫ Functor.LaxMonoidal.ε (S.action.F g) ▷ W' := by
    rw [← reassoc_of% S.braiding_unit_right g W' hW', ← comp_whiskerRight,
      Functor.Monoidal.η_ε, id_whiskerRight, Category.comp_id]
  have key : W' ◁ d = W' ◁ f := by
    have h1 : W' ◁ f ≫ (ι 1 ▷ Z.obj ≫ 𝟙 (V.obj ⊗ Z.obj)) = W' ◁ d ≫ ι 1 ▷ Z.obj := by
      rw [← hm, reassoc_of% hβ V Z g W' hW' (ι 1),
        reassoc_of% S.braiding_naturality_right g W' hW' f, hc]
      simp only [Category.assoc]
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, ← hd,
        ← whisker_exchange_assoc,
        S.trivialBraiding_naturality_left S.grading.unit_mem hZ1 d V.obj,
        trivialBraiding_unit_left, whisker_exchange]
      simp only [Category.assoc]
      rw [← rightUnitor_naturality_assoc]
      monoidal
    rw [Category.comp_id] at h1
    calc W' ◁ d = (W' ◁ d ≫ ι 1 ▷ Z.obj) ≫ π 1 ▷ Z.obj := by
          rw [Category.assoc, ← comp_whiskerRight, hself, id_whiskerRight, Category.comp_id]
      _ = _ := by
          rw [← h1]
          simp only [Category.assoc]
          rw [← comp_whiskerRight, hself, id_whiskerRight, Category.comp_id]
  -- tensoring with a non-zero object is faithful on such morphisms
  have hml := IsMultitensor.monoidalLinear (k := k) (C := C)
  obtain ⟨D⟩ := hZU.nonempty_decomposition k
  have hcoord : ∀ j, (d - f) ≫ D.π j = 0 := by
    intro j
    obtain ⟨a, ha⟩ := exists_eq_smul_id_of_surjective_algebraMap
      (IsTensor.unit_end (k := k) (C := C)).2 ((d - f) ≫ D.π j)
    have h0 : a • 𝟙 (W' ⊗ 𝟙_ C) = 0 := by
      rw [← MonoidalCategory.whiskerLeft_id, ← MonoidalLinear.whiskerLeft_smul]
      erw [← ha]
      rw [MonoidalCategory.whiskerLeft_comp, sub_eq_add_neg,
        MonoidalPreadditive.whiskerLeft_add]
      have hneg : W' ◁ (-f) = -(W' ◁ f) :=
        (tensorLeft W').map_neg
      rw [hneg, key, add_neg_cancel, zero_comp]
    have h00 : 𝟙 (W' ⊗ 𝟙_ C) ≠ 0 := fun h =>
      hW'0 ((IsZero.iff_id_eq_zero _).2 (by
        rw [← (ρ_ W').inv_hom_id, ← Category.id_comp (ρ_ W').hom, h, zero_comp, comp_zero]))
    rw [ha, (smul_eq_zero.mp h0).resolve_right h00, zero_smul]
  rw [← sub_eq_zero, ← D.comp_total (d - f)]
  exact Finset.sum_eq_zero fun j _ => by rw [hcoord, zero_comp]

include k in
/-- For a faithful grading, a transparent sum of unit objects is a direct sum of copies of the
unit object of the equivariantization. -/
theorem exists_bicone_of_centralize [∀ g, (S.action.F g).Additive] (hβ : S.BraidingRule)
    (hfaith : S.grading.IsFaithful) (Z : Equivariant S.action) (hZU : IsUnitSum Z.obj)
    (hZ : ∀ Y, Centralize Z Y) :
    ∃ (n : ℕ) (b : Bicone (fun _ : Fin n => 𝟙_ (Equivariant S.action))),
      Nonempty b.IsBilimit ∧ Nonempty (Z ≅ b.pt) := by
  obtain ⟨D⟩ := hZU.nonempty_decomposition k
  have hι : ∀ j, Equivariant.IsHom (𝟙_ (Equivariant S.action)) Z (D.ι j) := fun j =>
    S.isHom_unit_of_centralize hβ hfaith Z hZU hZ (D.ι j)
  have hπ : ∀ j, Equivariant.IsHom Z (𝟙_ (Equivariant S.action)) (D.π j) := by
    intro j g
    change (S.action.F g).map (D.π j) ≫ η (S.action.F g) = (Z.u g).hom ≫ D.π j
    calc (S.action.F g).map (D.π j) ≫ η (S.action.F g)
        = (∑ i, (S.action.F g).map (D.π i ≫ D.ι i)) ≫ (S.action.F g).map (D.π j) ≫
            η (S.action.F g) := by
          rw [← Functor.map_sum, D.total, CategoryTheory.Functor.map_id, Category.id_comp]
      _ = (∑ i, (S.action.F g).map (D.π i ≫ D.ι i)) ≫ (Z.u g).hom ≫ D.π j := by
          simp only [Preadditive.sum_comp, Functor.map_comp, Category.assoc]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hi : (S.action.F g).map (D.ι i) ≫ (Z.u g).hom = η (S.action.F g) ≫ D.ι i :=
            hι i g
          rw [reassoc_of% hi, ← Functor.map_comp_assoc (S.action.F g) (D.ι i) (D.π j)]
          by_cases h : i = j
          · subst h
            rw [D.ι_π, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
          · rw [D.ι_π_ne i j h, Functor.map_zero, zero_comp, comp_zero, comp_zero, comp_zero]
      _ = _ := by
          rw [← Functor.map_sum, D.total, CategoryTheory.Functor.map_id, Category.id_comp]
  refine ⟨D.n, ⟨Z, fun j => ⟨D.π j, hπ j⟩, fun j => ⟨D.ι j, hι j⟩, fun i j => ?_⟩,
    ⟨isBilimitOfTotal _ ?_⟩, ⟨Iso.refl Z⟩⟩
  · by_cases h : i = j
    · subst h
      rw [dif_pos rfl]
      exact Equivariant.hom_ext (D.ι_π i)
    · rw [dif_neg h]
      exact Equivariant.hom_ext (D.ι_π_ne i j h)
  · refine Equivariant.hom_ext ?_
    change (Equivariant.forget S.action).map (∑ j, _) = _
    rw [Functor.map_sum]
    exact D.total

end BraidedGCrossed

end TensorCat
