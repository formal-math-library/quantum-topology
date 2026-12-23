import Canon.HigherFusion.Condensation.Proofs.Truncation.TruncatedMap
import Canon.Lemmas.TensorCat.TC.HomDiscrete

/-!
# The 3-category of finite tensor categories has no morphisms above dimension three

In an `(∞, n + 1)`-category it is enough to know the arrows between representatives of the objects:
if these form n-categories, the `(∞, n + 1)`-category is an (n+1)-category.  So a symmetric monoidal
`(∞, 3)`-category with a presentation as the 3-category of finite tensor categories is a 3-category.

## Main results

* `TensorCat.TCPresentation.isNCategory`: **the 3-category of finite tensor categories is a
  3-category.**
-/

universe u w

open CategoryTheory Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace TensorCat

open HigherFusion.Condensation

/-- An `(∞, n + 1)`-category is an (n+1)-category if the arrows between the objects of a family
form n-categories and every object is equivalent to one of the family. -/
theorem isNCategory_of_forall_isEquivalentObj {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}
    (hX : IsCompleteNFoldSegal X) {ι : Type*} {o : ι → X.Obj}
    (ho : ∀ x, ∃ i, IsEquivalentObj X (o i) x) (h : ∀ i j, IsNCategory (X.homSpace (o i) (o j))) :
    IsNCategory X := by
  refine ⟨hX, fun x y ↦ ?_⟩
  obtain ⟨i, hi⟩ := ho x
  obtain ⟨j, hj⟩ := ho y
  obtain ⟨H, φ, ψ, hH, hφ, hψ⟩ := LabelComparison.exists_span_homSpace hX hi hj
  have hh (a b : X.Obj) := isCompleteNFoldSegal_homSpace hX a b
  exact (isTruncatedMap_id_iff_isNCategory (hh _ _)).1
    (isTruncatedMap_id_map_of_levelwise ψ hH (fun K ↦ (hh _ _).2.1 K.unop) hψ
      (isTruncatedMap_id_of_levelwise φ hH (fun K ↦ (hh _ _).2.1 K.unop) hφ
        ((isTruncatedMap_id_iff_isNCategory (hh _ _)).2 (h i j))))

/-- **The 3-category of finite tensor categories is a 3-category**: it has no morphisms above
dimension three, as between any two 2-morphisms the 3-morphisms form a set, up to homotopy. -/
theorem TCPresentation.isNCategory {k : Type w} [Field k] [PerfectField k]
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (P : TCPresentation k A) :
    IsNCategory (A.obj (1 : ℕ)) :=
  have h {C D} := isCompleteNFoldSegal_homSpace P.complete (P.obj C) (P.obj D)
  have h' {C D} {M N : FinBimodCat k C D} := isCompleteNFoldSegal_homSpace h (P.one M) (P.one N)
  isNCategory_of_forall_isEquivalentObj P.complete P.obj_essSurj fun _ _ ↦
    isNCategory_of_forall_isEquivalentObj h P.one_essSurj fun _ _ ↦
      isNCategory_of_forall_isEquivalentObj h' P.two_essSurj fun f g ↦
        ⟨isCompleteNFoldSegal_homSpace h' _ _,
          (isWeakEquivalence_toComponents_iff_exists _).2 (P.three_discrete f g)⟩

end TensorCat
