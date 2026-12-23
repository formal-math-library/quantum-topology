/-
Projective objects in the composite of the zigzag of a duality whose evaluation is semisimple.
-/
import Canon.Lemmas.TensorCat.Dual.UnitProjective
import Canon.Lemmas.TensorCat.SemisimpleSplitEpi
import Canon.TensorCat.TC.Adjunction
import Canon.TensorCat.TC.Product

/-!
# Projective objects in the zigzag composite

Let `C` be a finite tensor category with a dual `D`, with evaluation `ev`, a bimodule category
from `C ⊠ D` to `Vect`, and coevaluation `coev`, from `Vect` to `D ⊠ C`. The first zigzag
presents the identity bimodule category of `C` as the composite `Z` of `I = C ⊠ coev` and
`J = ev ⊠ C` over `W = C ⊠ D ⊠ C`.

If `ev` is a semisimple category, then for all objects `a` of `C`, `u` of `coev` and `p₀` of
`ev` the object `(a ⊠ u) ⊠ (p₀ ⊠ 𝟙)` of `Z` is projective
(`TensorCat.FinTensorCat.projective_zigzag_obj`). Indeed let `P₁ ⟶ 𝟙` be an epimorphism of `C`
from a projective object. The object `p₀` is a retract of `(P₁ ⊠ 𝟙) ⊙ₗ p₀`, because `ev` is
semisimple, and moving `P₁ ⊠ 𝟙` from the right factor to the left one through the balancing
of the composite turns `(a ⊠ u) ⊠ (((P₁ ⊠ 𝟙) ⊙ₗ p₀) ⊠ 𝟙)` into `(a ⊗ P₁) ⊙ₗ z` for an object
`z` of `Z`. Under the equivalence of `Z` with `C` this is the object `(a ⊗ P₁) ⊗ c` of `C`,
which is projective because `C` is rigid.

* `TensorCat.FinBimodCat.isEquivalence_of_equivalence`: an equivalence between two finite
  bimodule categories, in the bicategory of bimodule categories, is an equivalence of the
  underlying categories.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k]

namespace FinBimodCat

/-- An equivalence between two finite bimodule categories, in the bicategory of finite bimodule
categories, right exact bimodule functors and bimodule transformations, is an equivalence of the
underlying categories: the underlying functor of its 1-morphism is an equivalence. -/
theorem isEquivalence_of_equivalence {A B : FinTensorCat.{w, w, w + 1} k}
    {M N : FinBimodCat k A B} (e : Bicategory.Equivalence M N) :
    e.hom.toFunctor.IsEquivalence := by
  let η : 𝟭 M.carrier ≅ e.hom.toFunctor ⋙ e.inv.toFunctor :=
    NatIso.ofComponents
      (fun m =>
        { hom := e.unit.hom.1.app m
          inv := e.unit.inv.1.app m
          hom_inv_id := congrArg (fun t => t.1.app m) e.unit.hom_inv_id
          inv_hom_id := congrArg (fun t => t.1.app m) e.unit.inv_hom_id })
      (fun f => e.unit.hom.1.naturality f)
  let ε : e.inv.toFunctor ⋙ e.hom.toFunctor ≅ 𝟭 N.carrier :=
    NatIso.ofComponents
      (fun n =>
        { hom := e.counit.hom.1.app n
          inv := e.counit.inv.1.app n
          hom_inv_id := congrArg (fun t => t.1.app n) e.counit.hom_inv_id
          inv_hom_id := congrArg (fun t => t.1.app n) e.counit.inv_hom_id })
      (fun f => e.counit.hom.1.naturality f)
  exact (CategoryTheory.Equivalence.mk e.hom.toFunctor e.inv.toFunctor η ε).isEquivalence_functor

end FinBimodCat

namespace FinTensorCat

open FinBimodCat

/-- **Projective objects in the zigzag composite.** Let `C` be a finite tensor category with a
dual `D`, with a semisimple evaluation `ev`, and let `Z` be the composite of `I = C ⊠ coev` and
`J = ev ⊠ C` of the first zigzag, equivalent to the identity bimodule category of `C`. Then for
all objects `a` of `C`, `u` of `coev` and `p₀` of `ev` the object `(a ⊠ u) ⊠ (p₀ ⊠ 𝟙)` of `Z`
is projective. -/
theorem projective_zigzag_obj {C D E E' W : FinTensorCat.{w, w, w + 1} k}
    {P : Product C D E} {P' : Product D C E'} {T : Product C E' W} {T' : Product E C W}
    (hT : Product.IsAssociative P P' T T') {U : Product C (vect k) C} (hU : U.IsRightUnit)
    {U' : Product (vect k) C C} {ev : FinBimodCat k E (vect k)}
    {coev : FinBimodCat k (vect k) E'} {I : FinBimodCat k C W} {J : FinBimodCat k W C}
    {Z : FinBimodCat k C C} (eI : ExternalProduct (regular C) coev U T I)
    (eJ : ExternalProduct ev (regular C) T' U' J) (cZ : Composite I J Z)
    (Φ : Bicategory.Equivalence Z (regular C)) [IsSemisimple ev.carrier] (a : C.carrier)
    (u : coev.carrier) (p₀ : ev.carrier) :
    Projective ((cZ.functor.functor.obj ((eI.functor.obj a).obj u)).obj
      ((eJ.functor.obj p₀).obj (𝟙_ C.carrier))) := by
  obtain ⟨φ, -, -, -⟩ := hT
  obtain ⟨ψ, -, -, -⟩ := hU
  obtain ⟨hC⟩ := C.rigid
  have := C.isFiniteAbelian.enoughProjectives
  -- an epimorphism onto the unit object of `C` from a projective object
  let P₁ : C.carrier := Projective.over (𝟙_ C.carrier)
  let π : P₁ ⟶ 𝟙_ C.carrier := Projective.π _
  let x : E.carrier := P.functor.obj (P₁, 𝟙_ D.carrier)
  -- the epimorphism from `x` onto the unit object of `E`
  let f₀ : x ⟶ 𝟙_ E.carrier :=
    P.functor.map (Prod.mkHom π (𝟙 (𝟙_ D.carrier))) ≫ Functor.OplaxMonoidal.η P.functor
  have hf₀ : Epi f₀ := by
    have hP : PreservesFiniteColimits ((Functor.curry.obj P.functor).flip.obj (𝟙_ D.carrier)) :=
      (P.isDeligneTensorProduct.isRightExactBilinear.2 (𝟙_ D.carrier)).2.2
    have h1 : Epi (((Functor.curry.obj P.functor).flip.obj (𝟙_ D.carrier)).map π) :=
      inferInstance
    have h2 : Epi (P.functor.map (Prod.mkHom π (𝟙 (𝟙_ D.carrier)))) := h1
    exact epi_comp _ _
  -- `p₀` is a retract of `x ⊙ₗ p₀`
  let q : x ⊙ₗ p₀ ⟶ p₀ := f₀ ⊵ₗ p₀ ≫ (λₗ p₀).hom
  have hq : Epi q := by
    have hA : PreservesFiniteColimits
        ((MonoidalLeftAction.curriedAction E.carrier ev.carrier).flip.obj p₀) :=
      (ev.leftAction_bilinear.2 p₀).2.2
    have h1 : Epi
        (((MonoidalLeftAction.curriedAction E.carrier ev.carrier).flip.obj p₀).map f₀) :=
      inferInstance
    have h2 : Epi (f₀ ⊵ₗ p₀) := h1
    exact epi_comp _ _
  have hsplit : IsSplitEpi q := IsSemisimple.isSplitEpi_of_epi_of_isLocallyFinite k q
  let s : p₀ ⟶ x ⊙ₗ p₀ := section_ q
  have hs : s ≫ q = 𝟙 p₀ := IsSplitEpi.id q
  -- the functor `p ↦ (a ⊠ u) ⊠ (p ⊠ 𝟙)`
  let Ψ : ev.carrier ⥤ Z.carrier :=
    eJ.functor.flip.obj (𝟙_ C.carrier) ⋙ cZ.functor.functor.obj ((eI.functor.obj a).obj u)
  suffices h : Projective (Ψ.obj (x ⊙ₗ p₀)) from
    Retract.projective (Y := Ψ.obj (x ⊙ₗ p₀))
      { i := Ψ.map s
        r := Ψ.map q
        retract := by
          rw [← Ψ.map_comp, hs, Ψ.map_id]
          rfl }
  -- the objects of the chain of isomorphisms
  let i₀ : I.carrier := (eI.functor.obj a).obj u
  let j₀ : J.carrier := (eJ.functor.obj p₀).obj (𝟙_ C.carrier)
  let e' : E'.carrier := P'.functor.obj (𝟙_ D.carrier, 𝟙_ C.carrier)
  let u' : coev.carrier := u ⊙ᵣ e'
  let a' : C.carrier := a ⊗ P₁
  let i₁ : I.carrier := (eI.functor.obj (𝟙_ C.carrier)).obj u'
  let z₁ : Z.carrier := (cZ.functor.functor.obj i₁).obj j₀
  -- `(x ⊙ₗ p₀) ⊠ 𝟙 ≅ (x ⊠ 𝟙) ⊙ₗ (p₀ ⊠ 𝟙)`
  let k₁ : (eJ.functor.obj (x ⊙ₗ p₀)).obj (𝟙_ C.carrier) ≅
      T'.functor.obj (x, 𝟙_ C.carrier) ⊙ₗ j₀ :=
    (eJ.functor.obj (x ⊙ₗ p₀)).mapIso (λ_ (𝟙_ C.carrier)).symm ≪≫
      eJ.leftIso x (𝟙_ C.carrier) p₀ (𝟙_ C.carrier)
  -- `(a ⊠ u) ⊙ᵣ (x ⊠ 𝟙) ≅ (a ⊗ P₁) ⊠ u'`
  let k₂ : i₀ ⊙ᵣ T'.functor.obj (x, 𝟙_ C.carrier) ≅ (eI.functor.obj a').obj u' :=
    ((MonoidalRightAction.curriedAction W.carrier I.carrier).mapIso
        (φ P₁ (𝟙_ D.carrier) (𝟙_ C.carrier)).symm).app i₀ ≪≫
      (eI.rightIso a u P₁ e').symm
  -- `(a ⊗ P₁) ⊠ u' ≅ (a ⊗ P₁) ⊙ₗ (𝟙 ⊠ u')`
  let a'' : C.carrier := a' ⊗ 𝟙_ C.carrier
  let r : a' ≅ a'' := (ρ_ a').symm
  let k₃ : (eI.functor.obj a').obj u' ≅ a' ⊙ₗ i₁ :=
    (eI.functor.mapIso r).app u' ≪≫
      (eI.functor.obj a'').mapIso (λₗ u').symm ≪≫
        eI.leftIso a' (𝟙_ (vect k).carrier) (𝟙_ C.carrier) u' ≪≫
          ((MonoidalLeftAction.curriedAction C.carrier I.carrier).mapIso (ψ a')).app i₁
  -- the whole chain
  let k₄ : Ψ.obj (x ⊙ₗ p₀) ≅ a' ⊙ₗ z₁ :=
    (cZ.functor.functor.obj i₀).mapIso k₁ ≪≫
      (cZ.functor.balancing i₀ (T'.functor.obj (x, 𝟙_ C.carrier)) j₀).symm ≪≫
        (cZ.functor.functor.mapIso (k₂ ≪≫ k₃)).app j₀ ≪≫
          (Functor.LeftLinear.μₗIso (cZ.functor.functor.flip.obj j₀) a' i₁).symm
  -- `a ⊗ P₁` is projective, so `(a ⊗ P₁) ⊗ c` is projective for every `c`
  have ha' : Projective a' := Ostrik.projective_actionObj (B := C.carrier) (q := P₁) a
  -- through the equivalence with the identity bimodule category of `C`
  have hΦ : Φ.hom.toFunctor.IsEquivalence := isEquivalence_of_equivalence Φ
  have _ := Φ.hom.leftLinear
  let c₁ : C.carrier := Φ.hom.toFunctor.obj z₁
  let t : C.carrier := a' ⊗ c₁
  have ht : Projective t := projective_rightActionObj (D := C.carrier) (q := a') c₁
  let k₅ : Φ.hom.toFunctor.obj (a' ⊙ₗ z₁) ≅ t :=
    (Functor.LeftLinear.μₗIso Φ.hom.toFunctor a' z₁).symm
  have h₆ : Projective (Φ.hom.toFunctor.obj (a' ⊙ₗ z₁)) := Projective.of_iso k₅.symm ht
  exact Projective.of_iso k₄.symm (Φ.hom.toFunctor.projective_of_map_projective h₆)

end FinTensorCat

end TensorCat
