/-
Braided functors out of braided fusion categories with trivial Müger centre.
-/
import Canon.Lemmas.TensorCat.EssSurjFPdim
import Canon.Lemmas.TensorCat.MugerCenterSimple
import Canon.Lemmas.TensorCat.WittGroup.FullyFaithful

/-!
# Braided functors out of non-degenerate braided fusion categories

A braided linear functor from a braided fusion category with trivial Müger centre is full, as soon
as the endomorphisms of the unit object of the target are the scalars (Drinfeld, Gelaki, Nikshych and
Ostrik, Corollary 3.26).  The field may have any characteristic: a simple object whose image has a
morphism from the unit object is shown to be transparent without taking traces.

## Main results

* `Supplements.TuraevViro.centralize_of_unit_hom`: the object is transparent.
* `Supplements.TuraevViro.full_of_hasTrivialMugerCenter`: the functor is full.
* `Supplements.TuraevViro.isEquivalence_of_rank_eq`: it is an equivalence, when the target has as
  many simple objects.
-/

open CategoryTheory MonoidalCategory TensorCat CategoryTheory.Semisimple
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal

universe w v v₂ u u₂

namespace Supplements.TuraevViro

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {E : Type u₂} [Category.{v₂} E]
  [MonoidalCategory E] (F : C ⥤ E)

/-- The image of the mate of a morphism after a morphism from the unit object. -/
theorem comp_map_mate [F.Monoidal] {a b b' : C} [ExactPairing b b'] (g : 𝟙_ E ⟶ F.obj a) {Z : C}
    (f : a ⊗ b ⟶ Z) : g ≫ F.map (tensorRightHomEquiv a b b' Z f) =
      ε F ≫ F.map (η_ b b') ≫ δ F b b' ≫
        ((λ_ (F.obj b)).inv ≫ g ▷ F.obj b ≫ μ F a b ≫ F.map f) ▷ F.obj b' ≫ μ F Z b' := by
  let τ : ∀ Z : C, F.obj Z ⟶ F.obj (a ⊗ Z) := fun Z =>
    (λ_ (F.obj Z)).inv ≫ g ▷ F.obj Z ≫ μ F a Z
  have hnat : τ (𝟙_ C) ≫ F.map (a ◁ η_ b b') = F.map (η_ b b') ≫ τ (b ⊗ b') := by
    simp only [τ, Category.assoc]
    rw [← μ_natural_right, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
  have hassoc : τ (b ⊗ b') ≫ F.map (α_ a b b').inv =
      δ F b b' ≫ τ b ▷ F.obj b' ≫ μ F (a ⊗ b) b' := by
    simp only [τ, Category.assoc, comp_whiskerRight]
    simp only [Functor.Monoidal.map_associator_inv, Functor.Monoidal.μ_δ_assoc]
    rw [← whisker_exchange_assoc,
      ← leftUnitor_inv_naturality_assoc, associator_inv_naturality_left_assoc,
      leftUnitor_inv_whiskerRight, Category.assoc]
  have hone : τ (𝟙_ C) ≫ F.map (ρ_ a).hom = Functor.OplaxMonoidal.η F ≫ g := by
    simp only [τ, Category.assoc]
    simp only [Functor.Monoidal.map_rightUnitor, Functor.Monoidal.μ_δ_assoc]
    rw [← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, rightUnitor_naturality,
      ← unitors_equal, Iso.inv_hom_id_assoc]
  have hstart : g ≫ F.map (ρ_ a).inv = ε F ≫ τ (𝟙_ C) := by
    rw [← cancel_mono (F.map (ρ_ a).hom)]
    simp only [Category.assoc, hone, Functor.Monoidal.ε_η_assoc, ← F.map_comp, Iso.inv_hom_id,
      F.map_id, Category.comp_id]
  have e : tensorRightHomEquiv a b b' Z f =
      (ρ_ a).inv ≫ a ◁ η_ b b' ≫ (α_ a b b').inv ≫ f ▷ b' := rfl
  rw [e, F.map_comp, F.map_comp, F.map_comp, reassoc_of% hstart, reassoc_of% hnat,
    reassoc_of% hassoc, ← μ_natural_left]
  simp only [τ, comp_whiskerRight, Category.assoc]

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [BraidedCategory C]
  [BraidedCategory E] [Preadditive E] [F.Braided] [F.Additive] [IsFusion k C]

include k in
/-- **A simple object whose image has a nonzero morphism from the unit object** is transparent. -/
theorem centralize_of_unit_hom {a : C} [Simple a] {g : 𝟙_ E ⟶ F.obj a} (hg : g ≠ 0) (b : C) :
    Centralize a b := by
  obtain ⟨_, rfl⟩ := IsLocallyFinite.abelian (k := k) (C := C)
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  let m := Pivotal.monodromy a b
  have hm : (λ_ (F.obj b)).inv ≫ g ▷ F.obj b ≫ μ F a b ≫ F.map m =
      (λ_ (F.obj b)).inv ≫ g ▷ F.obj b ≫ μ F a b ≫ F.map (𝟙 (a ⊗ b)) := by
    have h : μ F a b ≫ F.map m = Pivotal.monodromy (F.obj a) (F.obj b) ≫ μ F a b := by
      simp only [m, Pivotal.monodromy, F.map_comp, Category.assoc]
      rw [Functor.LaxBraided.braided_assoc, Functor.LaxBraided.braided]
    rw [h, ← Category.assoc (g ▷ F.obj b), Pivotal.monodromy_naturality_left,
      show Pivotal.monodromy (𝟙_ E) (F.obj b) = 𝟙 _ from
        Pivotal.monodromy_eq_id_symm _ _ (Pivotal.monodromy_unit_right _), Category.id_comp,
      F.map_id, Category.comp_id]
  set h := tensorRightHomEquiv a b (bᘁ : C) _ m - tensorRightHomEquiv a b (bᘁ : C) _ (𝟙 (a ⊗ b))
  have h₀ : g ≫ F.map h = 0 := by
    rw [F.map_sub, Preadditive.comp_sub, comp_map_mate, comp_map_mate, hm, sub_self]
  by_contra hne
  have h₁ : h ≠ 0 := sub_ne_zero.2 ((tensorRightHomEquiv a b (bᘁ : C) _).injective.ne hne)
  obtain ⟨D⟩ := nonempty_decomposition_out k ((a ⊗ b) ⊗ (bᘁ : C))
  obtain ⟨j, hj⟩ : ∃ j, h ≫ D.π j ≠ 0 := by
    by_contra! hno
    refine h₁ ?_
    rw [← Category.comp_id h, ← D.total, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [← Category.assoc, hno, Limits.zero_comp]
  have := isIso_of_hom_simple hj
  refine hg ?_
  rw [← Category.comp_id g, ← F.map_id, ← IsIso.hom_inv_id (h ≫ D.π j), F.map_comp, F.map_comp,
    Category.assoc, reassoc_of% h₀, Limits.zero_comp]

variable [Linear k E] [F.Linear k]

/-- **A braided linear functor from a non-degenerate braided fusion category is full**, when the
endomorphisms of the unit object of the target are the scalars. -/
theorem full_of_hasTrivialMugerCenter (hC : HasTrivialMugerCenter C)
    (hE : Function.Surjective (algebraMap k (End (𝟙_ E)))) : F.Full := by
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have hs : Simple (𝟙_ C) := simple_unit_of_isSemisimple k
  refine full_of_full_unit F (fun X => ⟨(Xᘁ : C), ⟨inferInstance⟩⟩) fun Z g => ?_
  obtain ⟨D⟩ := nonempty_decomposition_out k Z
  have hj (j) : ∃ h : 𝟙_ C ⟶ (D.idx j).out, F.map h = g ≫ F.map (D.π j) := by
    by_cases h0 : g ≫ F.map (D.π j) = 0
    · exact ⟨0, (F.map_zero _ _).trans h0.symm⟩
    obtain ⟨e⟩ := (hasTrivialMugerCenter_iff_forall_simple k).1 hC _ inferInstance fun Y _ =>
      centralize_of_unit_hom F k (g := ε F ≫ g ≫ F.map (D.π j)) (fun h => h0 (by
        rw [← Functor.Monoidal.η_ε_assoc F (g ≫ F.map (D.π j)), h, Limits.comp_zero])) Y
    obtain ⟨c, hc⟩ := hE (ε F ≫ g ≫ F.map (D.π j ≫ e.hom) ≫ Functor.OplaxMonoidal.η F)
    refine ⟨c • e.inv, ?_⟩
    have h : c • 𝟙 (F.obj (𝟙_ C)) = g ≫ F.map (D.π j ≫ e.hom) := by
      have hc' : c • 𝟙 (𝟙_ E) =
          ε F ≫ g ≫ F.map (D.π j ≫ e.hom) ≫ Functor.OplaxMonoidal.η F := hc
      rw [← Functor.Monoidal.η_ε F, ← Category.id_comp (ε F), ← Linear.comp_smul,
        ← Linear.smul_comp, hc']
      simp
    rw [F.map_smul, ← Category.id_comp (F.map e.inv), ← Linear.smul_comp, h, Category.assoc,
      ← F.map_comp, Category.assoc, e.hom_inv_id, Category.comp_id]
  choose h hh using hj
  refine ⟨∑ j, h j ≫ D.ι j, ?_⟩
  simp only [F.map_sum, F.map_comp, hh, Category.assoc, ← Preadditive.comp_sum]
  rw [← Finset.sum_congr rfl fun j _ => F.map_comp (D.π j) (D.ι j), ← F.map_sum, D.total,
    F.map_id, Category.comp_id]

/-- **A braided linear functor from a non-degenerate braided fusion category to a braided fusion
category with as many simple objects** is an equivalence. -/
theorem isEquivalence_of_rank_eq [IsAlgClosed k] [IsFusion k E] (hC : HasTrivialMugerCenter C)
    (h : rank C = rank E) : F.IsEquivalence := by
  have hE : Function.Bijective (algebraMap k (End (𝟙_ E))) := IsFusion.unit_end
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E)
  have := faithful_of_monoidal k F (id_ne_zero_of_injective_algebraMap hE.1)
  have := full_of_hasTrivialMugerCenter F k hC hE.2
  have : Finite (SimpleClass E) := SimpleClass.finite_of_isFiniteAbelian k E
  have hs := ((SimpleClass.mapOfFull_injective k F).bijective_of_nat_card_le h.ge).2
  have := essSurj_of_forall_essImage_out k F fun a => (SimpleClass.essImage_out_iff k F a).2 (hs a)
  exact {}

end Supplements.TuraevViro
