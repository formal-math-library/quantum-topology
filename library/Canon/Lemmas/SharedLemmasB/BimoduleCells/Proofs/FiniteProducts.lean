/-
Products of finite tensor categories, of finite bimodule categories and of their functors and
transformations, from the presentable setting.
-/
import Canon.Lemmas.SharedLemmasB.BimoduleCells.FiniteCompact
import Canon.Lemmas.SharedLemmasB.BimoduleCells.Proofs.CompactProducts
import Canon.Lemmas.SharedLemmasB.IndCompletions.DeligneTargets
import Canon.TensorCat.TC.Subcategory

/-!
# The monoidal product in the finite and in the presentable setting

When the compact objects of the tensor categories and of the bimodule categories form finite ones,
the products of the presentable setting give those of the finite setting on compact objects.

* `SharedLemmasB.finiteProduct`: for tensor categories.
* `SharedLemmasB.finiteExternalProduct`: for bimodule categories.
* `SharedLemmasB.isProductVia_finiteComparison`: for bimodule functors.
* `SharedLemmasB.isProductTransformation_iff`: for transformations.
-/

universe u

open CategoryTheory PrTensor HigherFusion TensorCat

open Checks.CompactFunctors (isIndCompletion_ι)

namespace SharedLemmasB

variable {k : Type u} [Field k]

/-- A product of tensor categories in the presentable setting is, on compact objects, a product of
finite tensor categories. -/
@[reducible]
def finiteProduct {C D E : TensCat k} (hC : IsCompactlyFinite C) (hD : IsCompactlyFinite D)
    (hE : IsCompactlyFinite E) (T : TensCat.Product C D E) :
    FinTensorCat.Product (finiteCompactTensor C hC) (finiteCompactTensor D hD)
      (finiteCompactTensor E hE) :=
  haveI := hC.isFiniteTensor.isFiniteAbelian
  haveI := hD.isFiniteTensor.isFiniteAbelian
  let T' := compactProduct hC.isTensor hD.isTensor hE.isTensor T
  { functor := T'.functor
    monoidal := T'.monoidal
    isDeligneTensorProduct := IndCompletions.isDeligneKellyProduct_iff.1 T'.isDeligneKellyProduct }

variable {A₁ A₂ A B₁ B₂ B : TensCat k} {hA₁ : IsCompactlyFinite A₁} {hA₂ : IsCompactlyFinite A₂}
  {hA : IsCompactlyFinite A} {hB₁ : IsCompactlyFinite B₁} {hB₂ : IsCompactlyFinite B₂}
  {hB : IsCompactlyFinite B} {M M' : BimodCatB A₁ B₁} {N N' : BimodCatB A₂ B₂}
  {P P' : BimodCatB A B} {TA : TensCat.Product A₁ A₂ A} {TB : TensCat.Product B₁ B₂ B}
  (hM : IsCompactlyFiniteBimod hA₁ hB₁ M) (hN : IsCompactlyFiniteBimod hA₂ hB₂ N)
  (hP : IsCompactlyFiniteBimod hA hB P) (hM' : IsCompactlyFiniteBimod hA₁ hB₁ M')
  (hN' : IsCompactlyFiniteBimod hA₂ hB₂ N') (hP' : IsCompactlyFiniteBimod hA hB P')

/-- A product of bimodule categories in the presentable setting is, on compact objects, a product of
finite bimodule categories. -/
@[reducible]
def finiteExternalProduct (T : BimodCatB.ExternalProduct M N TA TB P) :
    FinBimodCat.ExternalProduct (finiteCompactBimod hM) (finiteCompactBimod hN)
      (finiteProduct hA₁ hA₂ hA TA) (finiteProduct hB₁ hB₂ hB TB) (finiteCompactBimod hP) :=
  haveI := hM.isFiniteAbelian
  haveI := hN.isFiniteAbelian
  let T' := compactExternalProduct (hA₁ := hA₁.isTensor) (hA₂ := hA₂.isTensor) (hA := hA.isTensor)
    (hB₁ := hB₁.isTensor) (hB₂ := hB₂.isTensor) (hB := hB.isTensor) (hM := hM.isCompactBimod)
    (hN := hN.isCompactBimod) (hP := hP.isCompactBimod) T
  { functor := T'.functor
    isDeligneTensorProduct := IndCompletions.isDeligneKellyProduct_iff.1 T'.isDeligneKellyProduct
    leftIso := T'.leftIso
    rightIso := T'.rightIso
    leftIso_naturality := T'.leftIso_naturality
    rightIso_naturality := T'.rightIso_naturality
    leftIso_associativity := T'.leftIso_associativity
    leftIso_unitality := T'.leftIso_unitality
    rightIso_associativity := T'.rightIso_associativity
    rightIso_unitality := T'.rightIso_unitality
    middle := T'.middle }

variable {E : BimodCatB.ExternalProduct M N TA TB P}
  {E' : BimodCatB.ExternalProduct M' N' TA TB P'} {F F' : (preservesCompact M M').FullSubcategory}
  {G G' : (preservesCompact N N').FullSubcategory} {H H' : (preservesCompact P P').FullSubcategory}

/-- Isomorphisms that compare a bimodule functor with two others, on compact objects. -/
@[reducible]
def finiteComparison (e : BimodCatB.ProductComparison E E' F.obj G.obj H.obj) :
    SubThreeCat.ProductComparison (finiteExternalProduct hM hN hP E)
      (finiteExternalProduct hM' hN' hP' E') ((finiteRestriction hM hM').obj F)
      ((finiteRestriction hN hN').obj G) ((finiteRestriction hP hP').obj H) :=
  fun m n => ObjectProperty.isoMk _ (e m.obj n.obj)

variable {e : BimodCatB.ProductComparison E E' F.obj G.obj H.obj}
  {e' : BimodCatB.ProductComparison E E' F'.obj G'.obj H'.obj}

/-- A product of bimodule functors in the presentable setting is one on compact objects. -/
theorem isProductVia_finiteComparison (h : BimodCatB.IsProductVia E E' F.obj G.obj H.obj e) :
    SubThreeCat.IsProductVia _ _ _ _ _ (finiteComparison hM hN hP hM' hN' hP' e) := by
  refine ⟨fun f g => ?_, fun a₁ a₂ m n => ?_, fun m n b₁ b₂ => ?_⟩
  · ext
    exact h.1 f.hom g.hom
  · ext
    exact h.2.1 a₁.obj a₂.obj m.obj n.obj
  · ext
    exact h.2.2 m.obj n.obj b₁.obj b₂.obj

/-- **Products of transformations in the finite and in the presentable setting.** Between products
of bimodule functors that preserve compact objects a transformation is the product of two others
exactly when this holds on compact objects. -/
theorem isProductTransformation_iff (h : BimodCatB.IsProductVia E E' F.obj G.obj H.obj e)
    (h' : BimodCatB.IsProductVia E E' F'.obj G'.obj H'.obj e') (α : F ⟶ F') (β : G ⟶ G')
    (γ : H ⟶ H') :
    BimodCatB.IsProductTransformation E E' e e' α.hom β.hom γ.hom ↔
      SubThreeCat.IsProductTransformation (finiteExternalProduct hM hN hP E)
        (finiteExternalProduct hM' hN' hP' E') (finiteComparison hM hN hP hM' hN' hP' e)
        (finiteComparison hM hN hP hM' hN' hP' e') ((finiteRestriction hM hM').map α)
        ((finiteRestriction hN hN').map β) ((finiteRestriction hP hP').map γ) := by
  constructor
  · intro t
    refine ⟨isProductVia_finiteComparison _ _ _ _ _ _ h,
      isProductVia_finiteComparison _ _ _ _ _ _ h', fun m n => ?_⟩
    ext
    exact t.2.2 m.obj n.obj
  · intro t
    refine ⟨h, h', ?_⟩
    have := hM.isCompactBimod.isLocallyFinitelyPresentable
    have := hN.isCompactBimod.isLocallyFinitelyPresentable
    have := H.obj.preservesColimits
    let φ := H.obj.toBimoduleFunctor.toFunctor
    have t₀ (m : Compact M.carrier) (n : Compact N.carrier) :
        γ.hom.1.app ((E.functor.obj m.obj).obj n.obj) ≫ (e' m.obj n.obj).hom =
          (e m.obj n.obj).hom ≫
            (E'.functor.map (α.hom.1.app m.obj)).app
                (G.obj.toBimoduleFunctor.toFunctor.obj n.obj) ≫
              (E'.functor.obj (F'.obj.toBimoduleFunctor.toFunctor.obj m.obj)).map
                (β.hom.1.app n.obj) :=
      congrArg (·.hom) (t.2.2 m n)
    have t₁ (m : Compact M.carrier) (n : N.carrier) :
        γ.hom.1.app ((E.functor.obj m.obj).obj n) ≫ (e' m.obj n).hom =
          (e m.obj n).hom ≫
            (E'.functor.map (α.hom.1.app m.obj)).app (G.obj.toBimoduleFunctor.toFunctor.obj n) ≫
              (E'.functor.obj (F'.obj.toBimoduleFunctor.toFunctor.obj m.obj)).map
                (β.hom.1.app n) := by
      have := (E.isDeligneKellyProduct.isCocontinuousBilinear.1 m.obj).2.2
      have := preservesFilteredColimits_of_preservesColimits (E.functor.obj m.obj ⋙ φ)
      refine hom_ext_of_isIndCompletion (isIndCompletion_ι (C := N.carrier))
        (G := E.functor.obj m.obj ⋙ φ) fun n₀ (f : n₀.obj ⟶ n) => ?_
      have a := h.1 (𝟙 m.obj) f
      have a' := h'.1 (𝟙 m.obj) f
      simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at a a'
      change φ.map ((E.functor.obj m.obj).map f) ≫ _ = φ.map ((E.functor.obj m.obj).map f) ≫ _
      rw [reassoc_of% a, γ.hom.1.naturality_assoc, a', reassoc_of% t₀ m n₀]
      simp only [← Functor.map_comp, NatTrans.naturality_assoc, NatTrans.naturality]
    intro m n
    have := (E.isDeligneKellyProduct.isCocontinuousBilinear.2 n).2.2
    have := preservesFilteredColimits_of_preservesColimits (E.functor.flip.obj n ⋙ φ)
    refine hom_ext_of_isIndCompletion (isIndCompletion_ι (C := M.carrier))
      (G := E.functor.flip.obj n ⋙ φ) fun m₀ (f : m₀.obj ⟶ m) => ?_
    have a := h.1 f (𝟙 n)
    have a' := h'.1 f (𝟙 n)
    simp only [CategoryTheory.Functor.map_id, Category.comp_id] at a a'
    change φ.map ((E.functor.map f).app n) ≫ _ = φ.map ((E.functor.map f).app n) ≫ _
    rw [reassoc_of% a, γ.hom.1.naturality_assoc, a', reassoc_of% t₁ m₀ n, NatTrans.naturality,
      ← NatTrans.comp_app_assoc, ← NatTrans.comp_app_assoc, ← E'.functor.map_comp,
      ← E'.functor.map_comp, α.hom.1.naturality]

end SharedLemmasB
