/-
The monoidal products of the labelled cells of `BrTens`.
-/
import Canon.PrTensor.Presentation
import Canon.PrTensor.Presentation.Proofs.Invertible.Spaces

/-!
# The monoidal products of labelled cells

When the monoidal product that a functor `A` gives to labelled cells is that of `BrTens`
(`PrTensor.BrTensPresentation.MatchesProduct`), the products of labelled cells in `A` are the cells
labelled by Deligne–Kelly products, and no others.

## Main results

* `PrTensor.BrTensPresentation.MatchesProduct.isTensorObj_iff`
-/

universe u v

namespace PrTensor

open CategoryTheory Bicategory Opposite Simplicial HigherCat HigherCat.NUpleSimplicialSpace
  TensorCat BraidedDualizability.Invertible
open TensorCat.TCPresentation (arrowsFunctor homSpaceArrow)
open BrTensPresentation (arrowsOver MatchesProduct)

/-- In a family of monoidal products the products of the labelled objects are the objects equivalent
to the label of the product. -/
theorem isTensorObj_iff_of_isSymmetricTensorFamily {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} (n + 1)} {T : Type*} {S : T → T → Type*}
    {B : Type*} {l r : B → T} {F G K : T → (A.obj (1 : ℕ)).Obj}
    {Fm : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (F τ) (F τ')).Obj}
    {Gm : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (G τ) (G τ')).Obj}
    {Km : ∀ {τ τ' : T}, S τ τ' → ((A.obj (1 : ℕ)).homSpace (K τ) (K τ')).Obj}
    {Fb : ∀ β : B, ((A.obj (1 : ℕ)).homSpace (G (l β)) (F (r β))).Obj}
    {Gb : ∀ β : B, ((A.obj (1 : ℕ)).homSpace (F (l β)) (G (r β))).Obj}
    {Kb : ∀ β : B, ((A.obj (1 : ℕ)).homSpace (K (l β)) (K (r β))).Obj}
    (h : IsSymmetricTensorFamily A l r F G K Fm Gm Km Fb Gb Kb)
    (hA : IsCompleteNFoldSegal (A.obj (1 : ℕ))) (τ : T) (z : (A.obj (1 : ℕ)).Obj) :
    IsTensorObj A (F τ) (G τ) z ↔ IsEquivalentObj (A.obj (1 : ℕ)) (K τ) z := by
  obtain ⟨hm, t, a, b, c, -⟩ := h
  have hK : IsTensorObj A (F τ) (G τ) (K τ) := ⟨(t τ).as, isEquivalentObj_of_hoCat_iso hA (a τ),
    isEquivalentObj_of_hoCat_iso hA (b τ), isEquivalentObj_of_hoCat_iso hA (c τ)⟩
  refine ⟨isEquivalentObj_of_tensor hm hA hK, fun hz => ?_⟩
  obtain ⟨p, h₁, h₂, h₃⟩ := hK
  exact ⟨p, h₁, h₂, isEquivalentObj_trans_of_isCompleteNFoldSegal hA h₃ hz⟩

variable {k : Type u} [Field k] {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}

/-- **The monoidal product of labelled cells is the Deligne–Kelly product.**  Let the product that
`A` gives to labelled cells be that of `BrTens`, and let `A⟨1⟩` be complete. Then an object is a
monoidal product of the objects labelled by `X` and `X'` if and only if it is equivalent to the
object labelled by `X ⊠ X'`. The same holds for 1-morphisms, labelled by central algebras, for
2-morphisms, labelled by centered bimodule categories, and for 3-morphisms, labelled by functors. -/
theorem BrTensPresentation.MatchesProduct.isTensorObj_iff {obj : S.Obj → (A.obj (1 : ℕ)).Obj}
    {one : ∀ {X Y : S.Obj}, S.One X Y → ((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).Obj}
    {two : ∀ {X Y : S.Obj} {C D : S.One X Y},
      S.Two C D → (((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C) (one D)).Obj}
    {three : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D}, S.Three M N →
      ((((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
        (two M) (two N)).Obj}
    {four : ∀ {X Y : S.Obj} {C D : S.One X Y} {M N : S.Two C D} {f g : S.Three M N}, (f.1 ⟶ g.1) →
      (((((A.obj (1 : ℕ)).homSpace (obj X) (obj Y)).homSpace (one C) (one D)).homSpace
        (two M) (two N)).homSpace (three f) (three g)).Obj}
    (h : MatchesProduct S A obj @one @two @three @four)
    (hA : IsCompleteNFoldSegal (A.obj (1 : ℕ))) :
    (∀ {X X' XX : S.Obj}, BrTensCat.Product X.1 X'.1 XX.1 → ∀ z,
      IsTensorObj A (obj X) (obj X') z ↔ IsEquivalentObj (A.obj (1 : ℕ)) (obj XX) z) ∧
    (∀ {X Y X' Y' XX YY : S.Obj} {PX : BrTensCat.Product X.1 X'.1 XX.1}
      {PY : BrTensCat.Product Y.1 Y'.1 YY.1} {C : S.One X Y} {C' : S.One X' Y'} {CC : S.One XX YY},
      CentralAlg.Product C.1 C'.1 PX PY CC.1 → ∀ z,
        IsTensorObj (A ⋙ arrowsFunctor 3) (objMap (homSpaceArrow _ _ _) (one C))
          (objMap (homSpaceArrow _ _ _) (one C')) z ↔
        IsEquivalentObj ((A ⋙ arrowsFunctor 3).obj (1 : ℕ)) (objMap (homSpaceArrow _ _ _) (one CC))
          z) ∧
    (∀ {X Y X' Y' XX YY : S.Obj} {PX : BrTensCat.Product X.1 X'.1 XX.1}
      {PY : BrTensCat.Product Y.1 Y'.1 YY.1} {C D : S.One X Y} {C' D' : S.One X' Y'}
      {CC DD : S.One XX YY} {PC : CentralAlg.Product C.1 C'.1 PX PY CC.1}
      {PD : CentralAlg.Product D.1 D'.1 PX PY DD.1} {M : S.Two C D} {M' : S.Two C' D'}
      {MM : S.Two CC DD}, CenteredBimod.Product M.1 M'.1 PC PD MM.1 → ∀ z,
        IsTensorObj (A ⋙ arrowsFunctor 3 ⋙ arrowsFunctor 2)
          (objMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) (two M))
          (objMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) (two M')) z ↔
        IsEquivalentObj ((A ⋙ arrowsFunctor 3 ⋙ arrowsFunctor 2).obj (1 : ℕ))
          (objMap (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) (two MM)) z) ∧
    (∀ {X Y X' Y' XX YY : S.Obj} {PX : BrTensCat.Product X.1 X'.1 XX.1}
      {PY : BrTensCat.Product Y.1 Y'.1 YY.1} {C D : S.One X Y} {C' D' : S.One X' Y'}
      {CC DD : S.One XX YY} {PC : CentralAlg.Product C.1 C'.1 PX PY CC.1}
      {PD : CentralAlg.Product D.1 D'.1 PX PY DD.1} {M N : S.Two C D} {M' N' : S.Two C' D'}
      {MM NN : S.Two CC DD} {E : CenteredBimod.Product M.1 M'.1 PC PD MM.1}
      {E' : CenteredBimod.Product N.1 N'.1 PC PD NN.1} {f : S.Three M N} {f' : S.Three M' N'}
      {ff : S.Three MM NN} {e}, BimodCatB.IsProductVia E.toExternalProduct E'.toExternalProduct
          f.1.toHom f'.1.toHom ff.1.toHom e → ∀ z,
        IsTensorObj (A ⋙ arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1)
          (objMap (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _) (three f))
          (objMap (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _)
            (three f')) z ↔
        IsEquivalentObj ((A ⋙ arrowsFunctor 3 ⋙ arrowsFunctor 2 ⋙ arrowsFunctor 1).obj (1 : ℕ))
          (objMap (arrowsOver (arrowsOver (homSpaceArrow (A.obj (1 : ℕ)) _ _) _ _) _ _)
            (three ff)) z) := by
  have curry : ∀ {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 1)}, IsCompleteNFoldSegal X →
      IsCompleteNFoldSegal (X.curry.obj (op ⦋1⦌)) := fun h =>
    ⟨h.1.curry_obj _, fun _ => h.2.1 _, fun i => (h.2.2 i.succ).curry_obj _⟩
  refine ⟨fun T z => isTensorObj_iff_of_isSymmetricTensorFamily h.1 hA ⟨(_, _, _), T⟩ z,
    fun {X Y X' Y' XX YY PX PY C C' CC} T z => ?_,
    fun {X Y X' Y' XX YY PX PY C D C' D' CC DD PC PD M M' MM} T z => ?_,
    fun {X Y X' Y' XX YY PX PY C D C' D' CC DD PC PD M N M' N' MM NN E E' f f' ff e} he z => ?_⟩
  · exact isTensorObj_iff_of_isSymmetricTensorFamily (h.2.1 PX PY) (curry hA) ⟨(C, C', CC), T⟩ z
  · exact isTensorObj_iff_of_isSymmetricTensorFamily (h.2.2.1 PC PD) (curry (curry hA))
      ⟨(M, M', MM), T⟩ z
  · exact isTensorObj_iff_of_isSymmetricTensorFamily (h.2.2.2 E E') (curry (curry (curry hA)))
      ⟨(f, f', ff), e, he⟩ z

end PrTensor
