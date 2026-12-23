import Canon.Other.Proofs.Lemmas.Category.Karoubi.Linear
import Canon.Other.Proofs.Lemmas.Category.Mat.Linear
import Canon.Other.Proofs.Lemmas.Category.Split.Semisimple
import Mathlib.CategoryTheory.Idempotents.Biproducts
import Mathlib.CategoryTheory.Preadditive.Mat

/-!
# Splitting families of completions

A family that splits a linear category splits the idempotent completion of its category of formal
finite direct sums.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Idempotents

namespace Canon

universe v u w

attribute [local instance] karoubiLinear Mat_.linear

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {ι : Type w} {s : ι → C}

/-- A splitting family splits the idempotent completion of the category of formal direct sums. -/
theorem IsSplittingFamily.matKaroubi (hs : IsSplittingFamily k s) :
    IsSplittingFamily k fun i => (Mat_.embedding C ⋙ toKaroubi (Mat_ C)).obj (s i) := by
  let E := Mat_.embedding C ⋙ toKaroubi (Mat_ C)
  have : E.Additive := inferInstanceAs (Mat_.embedding _ ⋙ toKaroubi _).Additive
  have : E.Full := inferInstanceAs (Mat_.embedding _ ⋙ toKaroubi _).Full
  have : E.Faithful := inferInstanceAs (Mat_.embedding _ ⋙ toKaroubi _).Faithful
  have : (toKaroubi (Mat_ C)).Linear k := ⟨fun _ _ => Karoubi.hom_ext _ _ rfl⟩
  have : E.Linear k := ⟨fun _ _ => Karoubi.hom_ext _ _ rfl⟩
  refine ⟨fun i j hij f => ?_, fun i f => ?_, fun i h => hs.id_ne_zero i (E.map_injective
    ((E.map_id _).trans (h.trans (E.map_zero _ _).symm))), fun Q => ?_⟩
  · obtain ⟨g, rfl⟩ := E.map_surjective f
    rw [hs.eq_zero i j hij g]
    exact E.map_zero _ _
  · obtain ⟨g, rfl⟩ := E.map_surjective f
    obtain ⟨c, rfl⟩ := hs.exists_smul i g
    exact ⟨c, by rw [E.map_smul, E.map_id]⟩
  · refine id_mem_span_of_retract (Karoubi.decompId_i Q) (Karoubi.decompId_p Q)
      (Karoubi.decompId Q).symm ?_
    let t := fun i => (Mat_.embedding C).obj (s i)
    suffices key : 𝟙 Q.X ∈ Submodule.span k
        {f | ∃ i, ∃ u : Q.X ⟶ t i, ∃ v : t i ⟶ Q.X, u ≫ v = f} from
      id_mem_span_map (toKaroubi _) t (X := Q.X) ⊥ (by simp) (by simpa using key)
    rw [show 𝟙 Q.X = (Mat_.isoBiproductEmbedding Q.X).hom ≫
      (∑ i, biproduct.π (fun i => (Mat_.embedding _).obj (Q.X.X i)) i ≫
        biproduct.ι (fun i => (Mat_.embedding _).obj (Q.X.X i)) i) ≫
          (Mat_.isoBiproductEmbedding Q.X).inv by
      rw [biproduct.total, Category.id_comp, Iso.hom_inv_id], Preadditive.sum_comp,
      Preadditive.comp_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    obtain ⟨m, a, p, q, hX⟩ := hs.exists_sum_eq_id (Q.X.X i)
    have hid : 𝟙 ((Mat_.embedding C).obj (Q.X.X i)) =
        ∑ x, (Mat_.embedding C).map (p x) ≫ (Mat_.embedding C).map (q x) := by
      simp only [← Functor.map_comp, ← Functor.map_sum, hX, CategoryTheory.Functor.map_id]
    rw [Category.assoc,
      ← Category.id_comp (biproduct.ι (fun i => (Mat_.embedding _).obj (Q.X.X i)) i ≫ _), hid]
    simp only [Preadditive.sum_comp, Preadditive.comp_sum]
    refine Submodule.sum_mem _ fun x _ => Submodule.subset_span ?_
    exact ⟨a x,
      (Mat_.isoBiproductEmbedding Q.X).hom ≫
        biproduct.π (fun i => (Mat_.embedding _).obj (Q.X.X i)) i ≫ (Mat_.embedding C).map (p x),
      (Mat_.embedding C).map (q x) ≫ biproduct.ι (fun i => (Mat_.embedding _).obj (Q.X.X i)) i ≫
        (Mat_.isoBiproductEmbedding Q.X).inv,
      by simp only [Category.assoc]⟩

end Canon
