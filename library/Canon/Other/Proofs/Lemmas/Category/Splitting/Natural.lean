import Canon.Other.Proofs.Lemmas.Category.Split.Extension
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.CategoryTheory.NatIso

/-!
# Natural transformations on a splitting family

A natural transformation of linear functors out of a category with a splitting family is
determined by its components at the members of the family, and these components are arbitrary.
-/

open CategoryTheory

namespace Canon.IsSplittingFamily

universe v u w v' u'

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  {ι : Type w} {s : ι → C} (h : IsSplittingFamily k s)
  {D : Type u'} [Category.{v'} D] [Preadditive D] {F G : C ⥤ D} [F.Additive] [G.Additive]

include h

omit [G.Additive] in
/-- Two natural families of morphisms between the values of additive functors agree if they agree
on the family. -/
theorem natural_ext {η η' : ∀ X, F.obj X ⟶ G.obj X}
    (hη : ∀ {X Y : C} (f : X ⟶ Y), F.map f ≫ η Y = η X ≫ G.map f)
    (hη' : ∀ {X Y : C} (f : X ⟶ Y), F.map f ≫ η' Y = η' X ≫ G.map f)
    (hs : ∀ i, η (s i) = η' (s i)) (X : C) : η X = η' X := by
  obtain ⟨n, idx, u, v, huv⟩ := h.exists_sum_eq_id X
  rw [← Category.id_comp (η X), ← Category.id_comp (η' X), ← F.map_id, ← huv, F.map_sum,
    Preadditive.sum_comp, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [F.map_comp, Category.assoc, Category.assoc, hη, hη', hs]

omit [G.Additive] in
/-- A natural transformation is determined by its components at the family. -/
theorem natTrans_ext {η η' : F ⟶ G} (hs : ∀ i, η.app (s i) = η'.app (s i)) : η = η' :=
  NatTrans.ext <| funext <| h.natural_ext (fun f => η.naturality f) (fun f => η'.naturality f) hs

variable [Linear k D] [F.Linear k] [G.Linear k]

/-- Morphisms at the members of the family extend to a natural transformation. -/
theorem exists_natTrans (φ : ∀ i, F.obj (s i) ⟶ G.obj (s i)) :
    ∃ η : F ⟶ G, ∀ i, η.app (s i) = φ i := by
  refine exists_natTrans_of_decomposition (w := s) (fun X => ?_) φ fun i j w => ?_
  · obtain ⟨n, idx, u, v, huv⟩ := h.exists_sum_eq_id X
    exact ⟨Fin n, inferInstance, idx, u, v,
      by simp only [← F.map_comp, ← F.map_sum, huv, F.map_id],
      by simp only [← G.map_comp, ← G.map_sum, huv, G.map_id]⟩
  · by_cases hij : i = j
    · subst hij
      obtain ⟨c, rfl⟩ := h.exists_smul i w
      simp
    · simp [h.eq_zero i j hij w]

/-- Isomorphisms at the members of the family extend to a natural isomorphism. -/
theorem exists_natIso (φ : ∀ i, F.obj (s i) ≅ G.obj (s i)) :
    ∃ η : F ≅ G, ∀ i, η.hom.app (s i) = (φ i).hom := by
  obtain ⟨η, hη⟩ := h.exists_natTrans fun i => (φ i).hom
  obtain ⟨θ, hθ⟩ := h.exists_natTrans (F := G) (G := F) fun i => (φ i).inv
  exact ⟨⟨η, θ, h.natTrans_ext fun i => by simp [hη, hθ],
    h.natTrans_ext fun i => by simp [hη, hθ]⟩, hη⟩

end Canon.IsSplittingFamily
