import Canon.Lemmas.Ocneanu.GaugeSpace

/-!
# Natural transformations on a semisimple category

A natural transformation between additive functors on a semisimple category over an algebraically
closed field is given by its values on simple objects, which are arbitrary maps that respect
scalars.

## Main results

* `SatakeTheory.existsUnique_natTrans_of_simple`: existence and uniqueness
* `SatakeTheory.exists_natIso_of_simple`: the same for isomorphisms
-/

universe w v u v' u'

open CategoryTheory TensorCat

namespace SatakeTheory

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [IsLocallyFinite k C] [IsSemisimple C] {D : Type u'} [Category.{v'} D]
  [Preadditive D] {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- **Natural transformations are given on simple objects.** -/
theorem existsUnique_natTrans_of_simple (τ : ∀ a : SimpleClass C, F.obj a.out ⟶ G.obj a.out)
    (hτ : ∀ a (r : k), F.map (r • 𝟙 a.out) ≫ τ a = τ a ≫ G.map (r • 𝟙 a.out)) :
    ∃! η : F ⟶ G, ∀ a, η.app a.out = τ a := by
  have hfin := IsLocallyFinite.finite_hom (k := k) (C := C)
  obtain ⟨ab, hab⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  subst hab
  have hτ' {a b : SimpleClass C} (f : a.out ⟶ b.out) : F.map f ≫ τ b = τ a ≫ G.map f := by
    by_cases h : a = b
    · subst h
      obtain ⟨r, rfl⟩ := endomorphism_simple_eq_smul_id k f
      exact hτ a r
    · rw [SimpleClass.homOrthogonal_out.eq_zero h f, F.map_zero, G.map_zero, Limits.zero_comp,
        Limits.comp_zero]
  let d := fun X : C => (nonempty_decomposition_out k X).some
  let K : ∀ X : C, F.obj X ⟶ G.obj X := fun X =>
    ∑ j, F.map ((d X).π j) ≫ τ ((d X).idx j) ≫ G.map ((d X).ι j)
  have hK {a : SimpleClass C} {X : C} (f : a.out ⟶ X) : F.map f ≫ K X = τ a ≫ G.map f := by
    have h (j) : F.map f ≫ F.map ((d X).π j) ≫ τ ((d X).idx j) ≫ G.map ((d X).ι j) =
        τ a ≫ G.map (f ≫ (d X).π j ≫ (d X).ι j) := by
      rw [← F.map_comp_assoc, reassoc_of% hτ' (f ≫ (d X).π j), ← G.map_comp, Category.assoc]
    simp only [K, Preadditive.comp_sum, h]
    rw [← Preadditive.comp_sum, ← G.map_sum, ← Preadditive.comp_sum, (d X).total,
      Category.comp_id]
  refine ⟨⟨K, fun X Y f => ?_⟩, fun a => ?_, fun η h => ?_⟩
  · rw [← Category.id_comp (F.map f ≫ K Y), ← Category.id_comp (K X ≫ G.map f), ← F.map_id,
      ← (d X).total, F.map_sum, Preadditive.sum_comp, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [F.map_comp, Category.assoc]
    rw [← F.map_comp_assoc ((d X).ι j) f, hK, reassoc_of% hK ((d X).ι j), G.map_comp]
  · simpa using hK (𝟙 a.out)
  · refine Ocneanu.natTrans_ext_of_app_out k fun a => (h a).trans ?_
    simpa using (hK (𝟙 a.out)).symm

/-- Functors that agree on simple objects, with the same action of scalars, are isomorphic. -/
theorem exists_natIso_of_simple (τ : ∀ a : SimpleClass C, F.obj a.out ≅ G.obj a.out)
    (hτ : ∀ a (r : k), F.map (r • 𝟙 a.out) ≫ (τ a).hom = (τ a).hom ≫ G.map (r • 𝟙 a.out)) :
    ∃ η : F ≅ G, ∀ a, η.app a.out = τ a := by
  obtain ⟨η, hη, -⟩ := existsUnique_natTrans_of_simple (fun a => (τ a).hom) hτ
  obtain ⟨θ, hθ, -⟩ := existsUnique_natTrans_of_simple (fun a => (τ a).inv) fun a (r : k) => by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hτ]
  refine ⟨⟨η, θ, Ocneanu.natTrans_ext_of_app_out k fun a => ?_,
    Ocneanu.natTrans_ext_of_app_out k fun a => ?_⟩, fun a => Iso.ext (hη a)⟩
  all_goals simp [hη, hθ]

end SatakeTheory
