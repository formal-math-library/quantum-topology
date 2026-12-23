/-
An equivariant object attached to a normal subgroup that contains the degrees of a grading.
-/
import Canon.Lemmas.TensorCat.GCrossed.Nondegenerate.Centralizer
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Coset.Card

/-!
# The permutation object of the cosets of a subgroup

For an action of a finite group `G` on a monoidal category and a subgroup `H`, the sum of copies
of the unit object indexed by `G ⧸ H` is an equivariant object, `G` permuting the summands
(`TensorCat.Equivariant.exists_cosetObject`).  If `H` is normal and contains the degrees of all
non-zero homogeneous objects of a braided `G`-crossed category, this object is transparent in
the equivariantization (`TensorCat.BraidedGCrossed.centralize_cosetObject`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w w' v u

namespace TensorCat

namespace Equivariant

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [HasFiniteBiproducts C] (T : GroupAction G C) [∀ g, (T.F g).Additive]

/-- For a subgroup of finite index the sum of copies of the unit object indexed by the cosets is
an equivariant object on which the group permutes the summands. -/
theorem exists_cosetObject (H : Subgroup G) [Fintype (G ⧸ H)] :
    ∃ (A : Equivariant T) (ι : G ⧸ H → (𝟙_ C ⟶ A.obj)) (π : G ⧸ H → (A.obj ⟶ 𝟙_ C)),
      (∀ q, ι q ≫ π q = 𝟙 _) ∧ (∀ q q', q ≠ q' → ι q ≫ π q' = 0) ∧
        ∑ q, π q ≫ ι q = 𝟙 A.obj ∧
        ∀ g q, (T.F g).map (ι q) ≫ (A.u g).hom = η (T.F g) ≫ ι (g • q) := by
  classical
  let f : G ⧸ H → C := fun _ => 𝟙_ C
  have htot : ∑ q, biproduct.π f q ≫ biproduct.ι f q = 𝟙 (⨁ f) :=
    IsBilimit.total (biproduct.isBilimit f)
  let hom : ∀ g, (T.F g).obj (⨁ f) ⟶ ⨁ f := fun g =>
    ∑ q, (T.F g).map (biproduct.π f q) ≫ η (T.F g) ≫ biproduct.ι f (g • q)
  have hι : ∀ g q, (T.F g).map (biproduct.ι f q) ≫ hom g = η (T.F g) ≫ biproduct.ι f (g • q) := by
    intro g q
    simp only [hom, Preadditive.comp_sum]
    rw [Finset.sum_eq_single q]
    · rw [← Functor.map_comp_assoc, biproduct.ι_π_self, CategoryTheory.Functor.map_id,
        Category.id_comp]
    · intro q' _ hq'
      rw [← Functor.map_comp_assoc, biproduct.ι_π_ne _ (Ne.symm hq'), Functor.map_zero, zero_comp]
    · intro hq
      exact absurd (Finset.mem_univ q) hq
  let inv : ∀ g, ⨁ f ⟶ (T.F g).obj (⨁ f) := fun g =>
    ∑ q, biproduct.π f (g • q) ≫ Functor.LaxMonoidal.ε (T.F g) ≫ (T.F g).map (biproduct.ι f q)
  have hιinv : ∀ g q, biproduct.ι f (g • q) ≫ inv g =
      Functor.LaxMonoidal.ε (T.F g) ≫ (T.F g).map (biproduct.ι f q) := by
    intro g q
    simp only [inv, Preadditive.comp_sum]
    rw [Finset.sum_eq_single q]
    · rw [biproduct.ι_π_self_assoc]
    · intro q' _ hq'
      rw [biproduct.ι_π_ne_assoc _ (fun h => hq' (MulAction.injective g h).symm), zero_comp]
    · intro hq
      exact absurd (Finset.mem_univ q) hq
  refine ⟨
    { obj := ⨁ f
      u := fun g =>
        { hom := hom g
          inv := inv g
          hom_inv_id := Equivariant.map_biproduct_hom_ext (T.F g) f fun q => by
            rw [reassoc_of% hι g q, hιinv g q, Functor.Monoidal.η_ε_assoc, Category.comp_id]
          inv_hom_id := biproduct.hom_ext' _ _ fun q' => by
            obtain ⟨q, rfl⟩ : ∃ q, q' = g • q := ⟨g⁻¹ • q', by simp⟩
            rw [reassoc_of% hιinv g q, hι g q, Functor.Monoidal.ε_η_assoc, Category.comp_id] }
      comm := fun g h => ?_ },
    biproduct.ι f, biproduct.π f, fun q => biproduct.ι_π_self f q,
    fun q q' hq => biproduct.ι_π_ne f hq, htot, hι⟩
  change (T.F g).map (hom h) ≫ hom g = (T.γ g h).hom.app (⨁ f) ≫ hom (g * h)
  refine Equivariant.map_biproduct_hom_ext (T.F h ⋙ T.F g) f fun q => ?_
  have h1 := (T.γ g h).hom.naturality (biproduct.ι f q)
  simp only [Functor.comp_map] at h1 ⊢
  rw [reassoc_of% h1, hι, ← Functor.map_comp_assoc, hι, Functor.map_comp, Category.assoc, hι,
    ← reassoc_of% T.γ_app_unit g h, mul_smul]

end Equivariant

namespace BraidedGCrossed

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  (S : BraidedGCrossed k G C) [BraidedCategory (Equivariant S.action)]

/-- The permutation object of the cosets of a normal subgroup that contains the degrees of the
non-zero homogeneous objects centralizes every equivariant object. -/
theorem centralize_cosetObject (hβ : S.BraidingRule) (H : Subgroup G) [H.Normal]
    [Fintype (G ⧸ H)]
    (hH : ∀ (g : G) (W : C), S.grading.component g W → ¬ IsZero W → g ∈ H)
    {A : Equivariant S.action} (ι : G ⧸ H → (𝟙_ C ⟶ A.obj)) (π : G ⧸ H → (A.obj ⟶ 𝟙_ C))
    (htot : ∑ q, π q ≫ ι q = 𝟙 A.obj)
    (hmap : ∀ g q, (S.action.F g).map (ι q) ≫ (A.u g).hom =
      η (S.action.F g) ≫ ι (g • q))
    (Y : Equivariant S.action) : Centralize A Y := by
  have := S.grading.monoidalPreadditive
  have hA1 : S.grading.component 1 A.obj :=
    S.grading.of_total ι π htot fun _ => S.grading.unit_mem
  refine Centralize.symm ((centralize_iff_val S Y A).mpr ?_)
  rw [braiding_val_of_component_one S hβ A Y hA1]
  obtain ⟨n, d, W, b, hW, ⟨hb⟩, ⟨e⟩⟩ := S.grading.exists_decomposition Y.obj
  have hYtot : ∑ i, (e.hom ≫ b.π i) ≫ (b.ι i ≫ e.inv) = 𝟙 Y.obj := by
    simp only [Category.assoc, ← Preadditive.comp_sum]
    simp only [← Category.assoc (b.π _), ← Preadditive.sum_comp, IsBilimit.total hb]
    simp
  have hpiece : ∀ i q, W i ◁ ι q ≫ (b.ι i ≫ e.inv) ▷ A.obj ≫ (β_ Y A).hom.1 ≫
      (S.trivialBraiding A.obj hA1 Y.obj).hom = W i ◁ ι q ≫ (b.ι i ≫ e.inv) ▷ A.obj := by
    intro i q
    by_cases hz : IsZero (W i)
    · have hi : b.ι i ≫ e.inv = 0 := hz.eq_of_src _ _
      rw [hi, MonoidalPreadditive.zero_whiskerRight, zero_comp]
    · have hq : d i • q = q := by
        induction q using QuotientGroup.induction_on with
        | H x =>
          rw [MulAction.Quotient.smul_mk, QuotientGroup.eq, smul_eq_mul, mul_inv_rev]
          simpa using Subgroup.Normal.conj_mem (inferInstanceAs H.Normal) _
            (H.inv_mem (hH _ _ (hW i) hz)) x⁻¹
      set j := b.ι i ≫ e.inv with hj
      have hc : (S.braiding (d i) (W i) (hW i) (𝟙_ C)).hom ≫
          η (S.action.F (d i)) ▷ W i = (ρ_ (W i)).hom ≫ (λ_ (W i)).inv :=
        S.braiding_unit_right _ _ _
      rw [reassoc_of% hβ Y A (d i) (W i) (hW i) j,
        reassoc_of% S.braiding_naturality_right (d i) (W i) (hW i) (ι q),
        ← comp_whiskerRight_assoc, hmap, hq, comp_whiskerRight, Category.assoc, reassoc_of% hc,
        ← whisker_exchange_assoc,
        S.trivialBraiding_naturality_left S.grading.unit_mem hA1 (ι q) Y.obj,
        trivialBraiding_unit_left, whisker_exchange]
      simp only [Category.assoc]
      rw [← rightUnitor_naturality_assoc]
      monoidal
  suffices h : 𝟙 Y.obj ▷ A.obj ≫ (β_ Y A).hom.1 ≫ (S.trivialBraiding A.obj hA1 Y.obj).hom =
      𝟙 Y.obj ▷ A.obj by
    rw [id_whiskerRight] at h
    exact (Category.id_comp _).symm.trans h
  rw [← hYtot, sum_whiskerRight, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [comp_whiskerRight, Category.assoc]
  congr 1
  rw [← Category.id_comp ((b.ι i ≫ e.inv) ▷ A.obj ≫ _)]
  conv_rhs => rw [← Category.id_comp ((b.ι i ≫ e.inv) ▷ A.obj)]
  rw [← MonoidalCategory.whiskerLeft_id, ← htot, whiskerLeft_sum, Preadditive.sum_comp,
    Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, hpiece]

end BraidedGCrossed

end TensorCat
