import Canon.Lemmas.ModularExtension.ChargedTruncation.Cut
import Canon.Lemmas.SemisimpleAbelian.FullSubcategory
import Canon.Lemmas.SemisimpleAbelian.Fusion
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.SplitSimple
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.CategoryTheory.Linear.Basic

/-!
# The linear structure of the cut category

* `HigherFusion.Truncation.hasFiniteBiproducts_cut`: the cut category has finite biproducts.
* `HigherFusion.Truncation.isFusion_cut`: a monoidal structure on the cut category with bilinear
  tensor product, duals and scalar endomorphisms of the unit makes it a fusion category.
* `HigherFusion.Truncation.simple_cut_iff`: its simple objects are the simple objects of `D ⊕ X`.
-/

universe v u

namespace HigherFusion

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

namespace Truncation

variable {Z : Type u} [Category.{v} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [IsFusion ℂ Z] (T : Truncation Z)

omit [Linear ℂ Z] [IsFusion ℂ Z] in
/-- A finite sum of objects of the cut category is in it. -/
theorem inCut_of_sum {J : Type*} [Fintype J] {a : Z} {b : J → Z} (i : ∀ j, b j ⟶ a)
    (r : ∀ j, a ⟶ b j) (total : ∑ j, r j ≫ i j = 𝟙 a) (hb : ∀ j, T.inCut (b j)) : T.inCut a := by
  unfold inCut at hb ⊢
  calc T.cut.app a = ∑ j, T.cut.app a ≫ r j ≫ i j := by
        rw [← Preadditive.comp_sum, total]; exact (Category.comp_id _).symm
    _ = ∑ j, r j ≫ i j := Finset.sum_congr rfl fun j _ => by
        rw [← reassoc_of% (app_comp T.cut (r j)), hb j]; simp
    _ = 𝟙 a := total

omit [Linear ℂ Z] [IsFusion ℂ Z] in
/-- A retract of an object of the cut category is in it. -/
theorem inCut_of_retract {a b : Z} (i : a ⟶ b) (r : b ⟶ a) (h : i ≫ r = 𝟙 a) (hb : T.inCut b) :
    T.inCut a := by
  unfold inCut at hb ⊢
  calc T.cut.app a = (T.cut.app a ≫ i) ≫ r := by simp [h]
    _ = i ≫ r := by rw [← app_comp, hb]; simp
    _ = 𝟙 a := h

include T in
/-- The cut category has finite biproducts. -/
theorem hasFiniteBiproducts_cut : HasFiniteBiproducts T.Cut := by
  classical
  have := IsLocallyFinite.hasFiniteBiproducts ℂ Z
  refine ⟨fun n => ⟨fun F => ?_⟩⟩
  let b := biproduct.bicone fun j => (F j).obj
  have htot : ∑ j, b.π j ≫ b.ι j = 𝟙 b.pt := IsBilimit.total (biproduct.isBilimit _)
  let c : Bicone F :=
    { pt := ⟨b.pt, T.inCut_of_sum b.ι b.π htot fun j => (F j).property⟩
      π := fun j => InducedCategory.homMk (b.π j)
      ι := fun j => InducedCategory.homMk (b.ι j)
      ι_π := fun j j' => by
        apply InducedCategory.hom_ext
        by_cases h : j = j'
        · subst h
          simp
        · simp [dif_neg h, b.ι_π j j'] }
  refine hasBiproduct_of_total c (InducedCategory.hom_ext ?_)
  exact (map_sum T.inCut.ι.mapAddHom (fun j => c.π j ≫ c.ι j) Finset.univ).trans htot

/-- A simple object of `Z` in the cut category has scalar endomorphisms there. -/
theorem exists_eq_smul_id_cut {a : T.Cut} [Simple a.obj]
    (f : a ⟶ a) : ∃ c : ℂ, f = c • 𝟙 a := by
  obtain ⟨c, hc⟩ := IsLocallyFinite.exists_eq_smul_id_of_simple ℂ a.obj inferInstance f.hom
  exact ⟨c, InducedCategory.hom_ext hc⟩

/-- Every object of the cut category is a sum of simple objects of `Z` in it. -/
theorem exists_bicone_cut (a : T.Cut) :
    ∃ (n : ℕ) (c : Fin n → {q : SimpleClass Z // T.inCut q.out})
      (b : Bicone fun j => (⟨(c j).1.out, (c j).2⟩ : T.Cut)),
      Nonempty b.IsBilimit ∧ Nonempty (a ≅ b.pt) := by
  classical
  obtain ⟨D⟩ := nonempty_decomposition_out ℂ a.obj
  let c : Fin D.n → {q : SimpleClass Z // T.inCut q.out} := fun j =>
    ⟨D.idx j, T.inCut_of_retract _ _ (D.ι_π j) a.property⟩
  let b : Bicone fun j => (⟨(c j).1.out, (c j).2⟩ : T.Cut) :=
    { pt := a
      π := fun j => InducedCategory.homMk (D.π j)
      ι := fun j => InducedCategory.homMk (D.ι j)
      ι_π := fun j j' => by
        apply InducedCategory.hom_ext
        by_cases h : j = j'
        · subst h
          simp [D.ι_π, c]
        · simp [dif_neg h, D.ι_π_ne j j' h] }
  refine ⟨D.n, c, b, ⟨isBilimitOfTotal b (InducedCategory.hom_ext ?_)⟩, ⟨Iso.refl a⟩⟩
  exact (map_sum T.inCut.ι.mapAddHom (fun j => b.π j ≫ b.ι j) Finset.univ).trans D.total

/-- A monoidal structure on the cut category with bilinear tensor product and duals, whose unit
has scalar endomorphisms, makes it a fusion category. -/
theorem isFusion_cut [MonoidalCategory T.Cut] (hrigid : Nonempty (RigidCategory T.Cut))
    (hadd : MonoidalPreadditive T.Cut) (hlin : MonoidalLinear ℂ T.Cut) {u : T.Cut}
    (e : 𝟙_ T.Cut ≅ u) [Simple u.obj] : IsFusion ℂ T.Cut := by
  let _ := IsLocallyFinite.toAbelian ℂ Z
  have : Finite (SimpleClass Z) := SimpleClass.finite_of_isFiniteAbelian ℂ Z
  have := T.hasFiniteBiproducts_cut
  refine SemisimpleAbelian.isFusion_of_split_family ℂ
    (fun q : {q : SimpleClass Z // T.inCut q.out} => (⟨q.1.out, q.2⟩ : T.Cut))
    (fun q f => T.exists_eq_smul_id_cut f) (fun p q hpq f => ?_) T.exists_bicone_cut hrigid hadd
    hlin ?_
  · exact InducedCategory.hom_ext
      (SimpleClass.homOrthogonal_out.eq_zero (fun h => hpq (Subtype.ext h)) f.hom)
  · refine ⟨fun s t h => ?_, fun f => ?_⟩
    · rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, End.one_def] at h
      have h0 : (s • 𝟙 (𝟙_ T.Cut) : 𝟙_ T.Cut ⟶ 𝟙_ T.Cut) = t • 𝟙 (𝟙_ T.Cut) := h
      have h' : s • 𝟙 u = t • 𝟙 u := by
        simpa [Linear.smul_comp, Linear.comp_smul] using
          congrArg (fun m => e.inv ≫ m ≫ e.hom) h0
      exact smul_left_injective ℂ (id_nonzero u.obj) (congrArg (fun m => m.hom) h')
    · obtain ⟨c, hc⟩ := T.exists_eq_smul_id_cut (e.inv ≫ f ≫ e.hom)
      refine ⟨c, ?_⟩
      rw [Algebra.algebraMap_eq_smul_one, End.one_def, ← cancel_epi e.inv, ← cancel_mono e.hom,
        Category.assoc, Category.assoc, hc, Linear.smul_comp, Linear.comp_smul, Category.id_comp,
        Iso.inv_hom_id]

/-- An object of the cut category is simple exactly when it is simple in `Z`. -/
theorem simple_cut_iff (a : T.Cut) : Simple a ↔ Simple a.obj :=
  have : T.inCut.IsStableUnderRetracts :=
    ⟨fun r hb => T.inCut_of_retract r.i r.r r.retract hb⟩
  SemisimpleAbelian.simple_fullSubcategory_iff ℂ T.inCut a

end Truncation

end HigherFusion
