import Canon.Lemmas.TensorCat.TC.Proofs.SourceLabels
import Canon.Lemmas.TensorCat.TC.Proofs.SubThreeCategory

/-!
# Finite tensor categories in the Morita category

The 3-category of finite tensor categories maps to the Morita category of finitely cocomplete linear
categories.  Its object labelled by a finite tensor category goes to the algebra of this category,
and its 1-morphism labelled by a finite bimodule category to the bimodule of this category.

## Main definitions and results

* `ComparisonTheorems.TCPresentation.IsTensorCatObject`: the objects of the Morita category that are a
  given finite tensor category.
* `ComparisonTheorems.TCPresentation.IsBimodCatArrow`: its 1-morphisms that are a given finite bimodule
  category.
* `ComparisonTheorems.TCPresentation.IsObjectOf.isEquivalentObj_iff`,
  `ComparisonTheorems.TCPresentation.IsMorphismOf.isEquivalentObj_iff`: the images of the labelled objects
  and 1-morphisms.
* `ComparisonTheorems.TCPresentation.IsTC.exists_toMorita`: so the 3-category of finite tensor categories
  maps to the Morita category.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge TensorCat
open HigherCat.NUpleSimplicialSpace (objMap curryMap)
open Supplements (exists_writesStrings)
open TensorCat.TCPresentation (homSpaceArrow)

namespace ComparisonTheorems.TCPresentation

variable {k : Type w} [Field k] {Y B C : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {A : SegalGamma ⥤ NUpleSimplicialSpace.{w} 3} (ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1)
  (i : Y ⋙ underlyingSegal (1 + 1 + 1) ⟶ B)

/-- The object `b` of the Morita category `B`, described by `ι` and `i`, *is the finite tensor
category* `D`: it is equivalent to one that comes from an algebra equivalent to that of `D`. -/
def IsTensorCatObject (D : FinTensorCat.{w, w, w + 1} k) (b : (B.obj (1 : ℕ)).Obj) : Prop :=
  ∃ y : ((underlyingSegal (1 + 1 + 1)).obj (Y.obj (1 : ℕ))).Obj,
    IsEquivalentToAlgebra ι (objMap ((underlyingSegalCounit (1 + 1 + 1)).app (Y.obj (1 : ℕ))) y)
      (tensorAlgebra D) ∧
    IsEquivalentObj (B.obj (1 : ℕ)) (objMap (i.app (1 : ℕ)) y) b

/-- The 1-morphism `g` of the Morita category `B`, described by `ι` and `i`, *is the finite bimodule
category* `M`: it is equivalent to one that comes from a bimodule equivalent to that of `M`. -/
def IsBimodCatArrow {D D' : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k D D')
    (g : ((B.obj (1 : ℕ)).curry _⦋1⦌).Obj) : Prop :=
  ∃ y : (((underlyingSegal (1 + 1 + 1)).obj (Y.obj (1 : ℕ))).obj edgeLevel) _⦋0⦌,
    IsEquivalentToAlgebra ι ((((underlyingSegalCounit (1 + 1 + 1)).app (Y.obj (1 : ℕ))).app
      edgeLevel).app (op ⦋0⦌) y) (bimoduleAlgebra M) ∧
    IsEquivalentObj ((B.obj (1 : ℕ)).curry _⦋1⦌) (((i.app (1 : ℕ)).app edgeLevel).app (op ⦋0⦌) y) g

variable {ι i} {j : tensorPart ι ⋙ underlyingSegal (1 + 1 + 1) ⟶ C}
  {a : A ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w + 2, w} ⟶ C} {f : C ⟶ B}

/-- Let `x` be a cell of the 3-category of finite tensor categories with the algebra `α`.  The cells
of the Morita category in the component of its image are those with the algebra `α`. -/
theorem HasAlgebra.toMorita_iff (hι : IsAlgRowsEmbedding (rexProj k) ι)
    (hf : j ≫ f = Functor.whiskerRight (tensorPart.inclusion ι) (underlyingSegal (1 + 1 + 1)) ≫ i)
    {K : (Fin 3 → SimplexCategory)ᵒᵖ} (hK : IsStringLevel K) {J : Fin 1 → SimplexCategory}
    {α : RexAlgebra.{w} k J} {c : SSet.π₀ ((Y.obj (1 : ℕ)).obj K)}
    (hα : ∀ y : ((Y.obj (1 : ℕ)).obj K) _⦋0⦌, IsEquivalentToAlgebra ι y α ↔ SSet.π₀.mk y = c)
    {R : ((B.obj (1 : ℕ)).obj K) _⦋0⦌ → ((B.obj (1 : ℕ)).obj K) _⦋0⦌ → Prop}
    (hR : ∀ b b', R b b' ↔ SSet.π₀.mk b = SSet.π₀.mk b') {x : ((A.obj (1 : ℕ)).obj K) _⦋0⦌}
    (h : HasAlgebra ι j a x α) (b : ((B.obj (1 : ℕ)).obj K) _⦋0⦌) :
    R ((((a ≫ f).app (1 : ℕ)).app K).app (op ⦋0⦌) (ULift.up x)) b ↔
      ∃ y : (((underlyingSegal (1 + 1 + 1)).obj (Y.obj (1 : ℕ))).obj K) _⦋0⦌,
        IsEquivalentToAlgebra ι ((((underlyingSegalCounit (1 + 1 + 1)).app (Y.obj (1 : ℕ))).app
          K).app (op ⦋0⦌) y) α ∧ R (((i.app (1 : ℕ)).app K).app (op ⦋0⦌) y) b := by
  obtain ⟨z, hz, hx⟩ := h
  let y₀ : (((underlyingSegal (1 + 1 + 1)).obj (Y.obj (1 : ℕ))).obj K) _⦋0⦌ :=
    (((underlyingSegal (1 + 1 + 1)).map ((tensorPart.inclusion ι).app (1 : ℕ))).app K).app
      (op ⦋0⦌) z
  have h₀ : SSet.π₀.mk ((((a ≫ f).app (1 : ℕ)).app K).app (op ⦋0⦌) (ULift.up x)) =
      SSet.π₀.mk (((i.app (1 : ℕ)).app K).app (op ⦋0⦌) y₀) :=
    (SSet.mapπ₀_mk ((f.app (1 : ℕ)).app K) _).symm.trans
      ((congrArg _ hx).trans ((SSet.mapπ₀_mk _ _).trans
        (congrArg (fun t ↦ SSet.π₀.mk (((t.app (1 : ℕ)).app K).app (op ⦋0⦌) z)) hf)))
  have h₁ : IsEquivalentToAlgebra ι ((((underlyingSegalCounit (1 + 1 + 1)).app
      (Y.obj (1 : ℕ))).app K).app (op ⦋0⦌) y₀) α := by
    rwa [show (((underlyingSegalCounit (1 + 1 + 1)).app (Y.obj (1 : ℕ))).app K).app (op ⦋0⦌) y₀ = _
      from congrArg (fun u ↦ (u.app K).app (op ⦋0⦌) z)
        ((underlyingSegalCounit (1 + 1 + 1)).naturality ((tensorPart.inclusion ι).app (1 : ℕ)))]
  simp only [hR, h₀]
  refine ⟨fun h ↦ ⟨y₀, h₁, h⟩, fun ⟨y, hy, h⟩ ↦ Eq.trans ?_ h⟩
  refine (SSet.mapπ₀_mk ((i.app (1 : ℕ)).app K) _).symm.trans
    ((congrArg _ ?_).trans (SSet.mapπ₀_mk _ _))
  refine (isWeakEquivalence_underlyingSegalCounit_app_strings _
    (fun K ↦ kanComplex_of_isAlgRowsEmbedding hι (1 : ℕ) K) K hK).bijective_mapπ₀.1 ?_
  exact (SSet.mapπ₀_mk _ _).trans
    (((hα _).1 h₁).trans (((hα _).1 hy).symm.trans (SSet.mapπ₀_mk _ _).symm))

variable [PerfectField k]

section Images

variable (hι : IsAlgRowsEmbedding (rexProj k) ι) (hi : IsCompletion (i.app (1 : ℕ)))
  (hf : j ≫ f = Functor.whiskerRight (tensorPart.inclusion ι) (underlyingSegal (1 + 1 + 1)) ≫ i)

include hι hi hf

/-- The objects of the Morita category that are equivalent to the image of a finite tensor category
are those that are this category. -/
theorem IsObjectOf.isEquivalentObj_iff {D : FinTensorCat.{w, w, w + 1} k} {x : (A.obj (1 : ℕ)).Obj}
    (h : IsObjectOf ι j a D x) (b : (B.obj (1 : ℕ)).Obj) :
    IsEquivalentObj (B.obj (1 : ℕ)) (objMap ((a ≫ f).app (1 : ℕ)) (ULift.up x)) b ↔
      IsTensorCatObject ι i D b := by
  obtain ⟨U, hU⟩ := exists_writesStrings hι
  exact h.toMorita_iff hι hf rfl (isEquivalentToAlgebra_tensorAlgebra_iff hι hU.writesLevels D)
    (isEquivalentObj_iff_of_isCompleteNFoldSegal hi.2.1) b

/-- The 1-morphisms of the Morita category that are equivalent to the image of a finite bimodule
category are those that are this category. -/
theorem IsMorphismOf.isEquivalentObj_iff {D D' : FinTensorCat.{w, w, w + 1} k}
    {M : FinBimodCat k D D'} {g : ((A.obj (1 : ℕ)).curry _⦋1⦌).Obj} (h : IsMorphismOf ι j a M g)
    (b : ((B.obj (1 : ℕ)).curry _⦋1⦌).Obj) :
    IsEquivalentObj ((B.obj (1 : ℕ)).curry _⦋1⦌)
        ((((a ≫ f).app (1 : ℕ)).app edgeLevel).app (op ⦋0⦌) (ULift.up g)) b ↔
      IsBimodCatArrow ι i M b := by
  obtain ⟨U, hU⟩ := exists_writesStrings hι
  exact h.toMorita_iff hι hf rfl (isEquivalentToAlgebra_bimoduleAlgebra_iff hι hU.writesLevels M)
    (isEquivalentObj_iff_of_isCompleteNFoldSegal
      (BraidedDualizability.BrTensModel.isCompleteNFoldSegal_arrows hi.2.1 _)) b

end Images

/-- **`TC` in the Morita category.** The 3-category of finite tensor categories has a presentation
and a map to the Morita category of finitely cocomplete linear categories such that this map sends
the object labelled by a finite tensor category to this category, an algebra, and the 1-morphism
labelled by a finite bimodule category to this category, a bimodule. -/
theorem IsTC.exists_toMorita (hA : IsTC k A) :
    ∃ (P : TensorCat.TCPresentation k A)
      (Y B : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1))
      (ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1) (i : Y ⋙ underlyingSegal (1 + 1 + 1) ⟶ B)
      (F : A ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{w + 2, w} ⟶ B),
      IsAlgStrongRex k ι i ∧
        (∀ (D : FinTensorCat.{w, w, w + 1} k) (b : (B.obj (1 : ℕ)).Obj),
          IsEquivalentObj (B.obj (1 : ℕ)) (objMap (F.app (1 : ℕ)) (ULift.up (P.obj D))) b ↔
            IsTensorCatObject ι i D b) ∧
        ∀ {D D' : FinTensorCat.{w, w, w + 1} k} (M : FinBimodCat k D D')
          (g : ((B.obj (1 : ℕ)).curry _⦋1⦌).Obj),
          IsEquivalentObj ((B.obj (1 : ℕ)).curry _⦋1⦌) (((F.app (1 : ℕ)).app edgeLevel).app (op ⦋0⦌)
            (ULift.up (objMap (homSpaceArrow _ (P.obj D) (P.obj D')) (P.one M)))) g ↔
              IsBimodCatArrow ι i M g := by
  obtain ⟨P, -, Y, B, T, ι, i, j, f, a, ⟨hi, hj, hf, ha⟩, hobj, hone⟩ := hA.exists_isLabelledTC
  exact ⟨P, Y, B, ι, i, a ≫ f, hi,
    fun D => IsObjectOf.isEquivalentObj_iff hi.1 (hi.2 _) hf (hobj D),
    fun M => IsMorphismOf.isEquivalentObj_iff hi.1 (hi.2 _) hf (hone M)⟩

end ComparisonTheorems.TCPresentation
