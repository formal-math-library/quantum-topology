import Canon.Lemmas.ComparisonTheorems.TCPresentation.CellPart.TwoMorphisms
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.Objects
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Membership.StringTrans
import Canon.Lemmas.HigherCat.Proofs.CompletedPart

/-!
# The sub-3-category of finite tensor categories

The 3-category `C` of finite tensor categories is the completion of a part of the Morita category
`B = Alg₁(Rex_k)` of finitely cocomplete linear categories.  The functor `f` from `C` to `B` that
extends the inclusion of the part makes `C` a sub-3-category of `B`: its objects are the finite
tensor categories, its 1-morphisms are the finite bimodule categories, and it has all the
2-morphisms and all the 3-morphisms of `B` between these.

## Main results

* `ComparisonTheorems.TCPresentation.exists_object_iff`: the objects.
* `ComparisonTheorems.TCPresentation.exists_morphism_iff`: the 1-morphisms.
* `ComparisonTheorems.TCPresentation.isDwyerKanEquivalence_twoMorphisms`: the 2-morphisms and the
  3-morphisms.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat TensorCat

namespace ComparisonTheorems.TCPresentation

open NUpleSimplicialSpace

variable {k : Type w} [Field k] {Y : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1}

variable (ι) in
/-- The inclusion of the part on the finite tensor categories is a union of path components at every
level. -/
theorem isComponentwiseMono_tensorPart (m : SegalGamma)
    (K : (Fin (1 + 1 + 1) → SimplexCategory)ᵒᵖ) :
    IsComponentwiseMono (((tensorPart.inclusion ι).app m).app K) :=
  ⟨(isComponentInclusion_tensorPart ι m K).injective,
    fun L s v h => (isComponentInclusion_tensorPart ι m K).mem_range (m := L.len) s v h⟩

/-- The 1-morphisms of the part on the finite tensor categories are the finite bimodule
categories. -/
theorem mem_range_morphism_iff [PerfectField k] (hι : IsAlgRowsEmbedding (rexProj k) ι)
    {K : Fin (1 + 1 + 1) → SimplexCategory} (hK : (cellIndexFunctor 1 3).obj (⦋1⦌, ⦋0⦌) = K)
    (y : ((Y.obj (1 : ℕ)).obj (op K)) _⦋0⦌) :
    y ∈ Set.range ((((tensorPart.inclusion ι).app (1 : ℕ)).app (op K)).app (op ⦋0⦌)) ↔
      ∃ (D D' : FinTensorCat.{w, w, w + 1} k) (M : FinBimodCat k D D'),
        IsEquivalentToAlgebra ι y (bimoduleAlgebra M) := by
  subst hK
  exact ⟨prop_of_mem_range_morphism, fun ⟨_, _, _, hM⟩ =>
    mem_range_of_bimoduleAlgebra hι (writesLevels_algebraTrans hι) hM⟩

variable {B C : NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)} {f : C ⟶ B}

/-- **The 3-category of finite tensor categories is locally full in the Morita category**: the
functor between them is an equivalence on the spaces of 2-morphisms between two 1-morphisms. -/
theorem isDwyerKanEquivalence_twoMorphisms {m : SegalGamma}
    {i : (underlyingSegal (1 + 1 + 1)).obj (Y.obj m) ⟶ B}
    {j : (underlyingSegal (1 + 1 + 1)).obj ((tensorPart ι).obj m) ⟶ C} (hi : IsCompletion i)
    (hj : IsCompletion j)
    (hf : j ≫ f = (underlyingSegal (1 + 1 + 1)).map ((tensorPart.inclusion ι).app m) ≫ i)
    (x y : C.Obj) (u v : (C.homSpace x y).Obj) :
    IsDwyerKanEquivalence (homSpaceMap (homSpaceMap f x y) u v) := by
  have h : IsFullOnTwoMorphisms (n := 1) ((tensorPart.inclusion ι).app m) :=
    isFullOnTwoMorphisms_cellPart (n := 1) Y _ _ m
  exact h.isDwyerKanEquivalence_of_isCompletion (isComponentwiseMono_tensorPart ι m) hi hj hf
    x y u v

variable [PerfectField k] (hι : IsAlgRowsEmbedding (rexProj k) ι)
  {i : (underlyingSegal (1 + 1 + 1)).obj (Y.obj (1 : ℕ)) ⟶ B}
  {j : (underlyingSegal (1 + 1 + 1)).obj ((tensorPart ι).obj (1 : ℕ)) ⟶ C} (hi : IsCompletion i)
  (hj : IsCompletion j)
  (hf : j ≫ f = (underlyingSegal (1 + 1 + 1)).map ((tensorPart.inclusion ι).app (1 : ℕ)) ≫ i)

include hι hi hj hf

/-- **The objects of the 3-category of finite tensor categories are the finite tensor categories**:
an object `b` of the Morita category comes from it exactly if `b` is a finite tensor category. -/
theorem exists_object_iff (b : B.Obj) : (∃ c, IsEquivalentObj B (objMap f c) b) ↔
    ∃ y : ((underlyingSegal (1 + 1 + 1)).obj (Y.obj (1 : ℕ))).Obj,
      (∃ D : FinTensorCat.{w, w, w + 1} k, @IsEquivalentToAlgebra k _ Y ι (zeroIndex (1 + 1 + 1))
        (objMap ((underlyingSegalCounit (1 + 1 + 1)).app (Y.obj (1 : ℕ))) y) _ (tensorAlgebra D)) ∧
      IsEquivalentObj B (objMap i y) b := by
  have h := mem_range_underlyingSegal_map_iff (1 + 1 + 1) ((tensorPart.inclusion ι).app (1 : ℕ))
    (isComponentwiseMono_tensorPart ι (1 : ℕ)) (op (zeroIndex _)) (op ⦋0⦌)
  constructor
  · rintro ⟨c, hc⟩
    obtain ⟨z, hz⟩ := hj.2.2.1 c
    refine ⟨_, prop_of_mem_range_object ((h _).1 ⟨z, rfl⟩), ?_⟩
    have h' := (IsEquivalentObj.map f hz).trans_of_isNFoldSegal hi.2.1.1 hc
    rwa [← objMap_comp_eq hf] at h'
  · rintro ⟨y, ⟨D, hD⟩, hb⟩
    obtain ⟨z, rfl⟩ := (h y).2 (mem_range_of_tensorAlgebra hι (writesLevels_algebraTrans hι) hD)
    exact ⟨_, (objMap_comp_eq hf z) ▸ hb⟩

/-- **The 1-morphisms of the 3-category of finite tensor categories are the finite bimodule
categories**: a 1-morphism `g` of the Morita category between two finite tensor categories `x` and
`y` comes from it exactly if `g` is a finite bimodule category. -/
theorem exists_morphism_iff
    (x y : ((underlyingSegal (1 + 1 + 1)).obj ((tensorPart ι).obj (1 : ℕ))).Obj)
    (g : (B.homSpace (objMap f (objMap j x)) (objMap f (objMap j y))).Obj) :
    (∃ c, IsEquivalentObj _ (objMap (homSpaceMap f (objMap j x) (objMap j y)) c) g) ↔
      ∃ v : (((underlyingSegal (1 + 1 + 1)).obj (Y.obj (1 : ℕ))).homSpace
          (objMap ((underlyingSegal _).map ((tensorPart.inclusion ι).app (1 : ℕ))) x)
          (objMap ((underlyingSegal _).map ((tensorPart.inclusion ι).app (1 : ℕ))) y)).Obj,
        (∃ (D D' : FinTensorCat.{w, w, w + 1} k) (M : FinBimodCat k D D'), @IsEquivalentToAlgebra
          k _ Y ι ((consFunctor (1 + 1)).obj (⦋1⦌, zeroIndex (1 + 1)))
          ((((underlyingSegalCounit (1 + 1 + 1)).app (Y.obj (1 : ℕ))).app _).app (op ⦋0⦌)
            ((homSpaceFst _ _ _ (zeroIndex (1 + 1))).app (op ⦋0⦌) v)) _ (bimoduleAlgebra M)) ∧
        IsEquivalentObj _
          (objMap (homSpaceMapOfEq i (objMap_comp_eq hf x) (objMap_comp_eq hf y)) v) g :=
  exists_arrow_iff_of_isCompletion (n := 1) (isComponentwiseMono_tensorPart ι (1 : ℕ)) hi hj hf
    (mem_range_morphism_iff hι (funext fun d => by fin_cases d <;> rfl)) x y g

end ComparisonTheorems.TCPresentation
