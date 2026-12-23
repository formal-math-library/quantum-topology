/-
Products of tensor categories and of bimodule categories in the presentable and in the finitely
cocomplete setting.
-/
import Canon.HigherFusion.GappedBoundary.AlgCatC.Product
import Canon.Lemmas.SharedLemmasB.BimoduleCells.Proofs.Generation
import Canon.PrTensor.ExternalProduct

/-!
# The monoidal product on compact objects

A product of compactly generated tensor categories in the presentable setting is compactly
generated, and on compact objects it is a product of tensor categories with finite colimits. The
same holds for bimodule categories.

* `SharedLemmasB.isTensor_of_product`, `SharedLemmasB.isCompactBimod_of_externalProduct`: products are
  compactly generated.
* `SharedLemmasB.compactProduct`, `SharedLemmasB.compactExternalProduct`: the products on compact
  objects.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor HigherFusion
open HigherFusion.IsInvertibleBraidedCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

open SharedLemmasB.IndCompletions (compactBifunctor isDeligneKellyProduct_iff_compact
  isLocallyFinitelyPresentable_and_preservesCompactPairs)

attribute [local instance] Cardinal.fact_isRegular_aleph0

namespace SharedLemmasB

variable {k : Type u} [Field k]

section Tensor

variable {C D E : TensCat k} (hC : IsTensor C) (hD : IsTensor D)

include hC hD in
/-- A product of two compactly generated tensor categories with compact unit objects and compact
tensor products of compact objects is a tensor category of this kind. -/
theorem isTensor_of_product (T : TensCat.Product C D E) : IsTensor E := by
  have := hC.1
  have := hD.1
  obtain ⟨h, h'⟩ :=
    isLocallyFinitelyPresentable_and_preservesCompactPairs T.isDeligneKellyProduct
  refine ⟨h, ?_, fun x y hx hy => ?_⟩
  · have : IsFinitelyPresentable.{u} (T.functor.obj (𝟙_ (C.carrier × D.carrier))) :=
      h' ⟨𝟙_ C.carrier, hC.2.1⟩ ⟨𝟙_ D.carrier, hD.2.1⟩
    exact isCardinalPresentable_of_iso (Functor.Monoidal.εIso T.functor).symm _
  · have := (E.isPrTensor.isCocontinuousBilinear_curriedTensor.1 x).2.2
    have : PreservesFiniteColimits (tensorLeft x) :=
      PreservesColimitsOfSize.preservesFiniteColimits ((curriedTensor E.carrier).obj x)
    refine preservesCompactObjects_of_isDeligneKellyProduct T.isDeligneKellyProduct (tensorLeft x)
      (fun c d => ?_) y hy
    have := (E.isPrTensor.isCocontinuousBilinear_curriedTensor.2 (T.functor.obj (c.obj, d.obj))).2.2
    have : PreservesFiniteColimits (tensorRight (T.functor.obj (c.obj, d.obj))) :=
      PreservesColimitsOfSize.preservesFiniteColimits
        ((curriedTensor E.carrier).flip.obj (T.functor.obj (c.obj, d.obj)))
    refine preservesCompactObjects_of_isDeligneKellyProduct T.isDeligneKellyProduct
      (tensorRight (T.functor.obj (c.obj, d.obj))) (fun c' d' => ?_) x hx
    have : IsFinitelyPresentable.{u} (T.functor.obj ((c'.obj, d'.obj) ⊗ (c.obj, d.obj))) :=
      h' ⟨c'.obj ⊗ c.obj, hC.2.2 _ _ c'.property c.property⟩
        ⟨d'.obj ⊗ d.obj, hD.2.2 _ _ d'.property d.property⟩
    exact isCardinalPresentable_of_iso
      (Functor.Monoidal.μIso T.functor (c'.obj, d'.obj) (c.obj, d.obj)).symm _

/-- A product of tensor categories in the presentable setting, on compact objects. -/
@[reducible]
def compactProduct (hE : IsTensor E) (T : TensCat.Product C D E) :
    TensorCatC.Product (compactTensor C hC) (compactTensor D hD) (compactTensor E hE) :=
  haveI := hC.1
  haveI := hD.1
  haveI := hE.1
  haveI := isMonoidal_isFinitelyPresentable hC
  haveI := isMonoidal_isFinitelyPresentable hD
  haveI := isMonoidal_isFinitelyPresentable hE
  have h := (isDeligneKellyProduct_iff_compact T.isDeligneKellyProduct.isCocontinuousBilinear).1
    T.isDeligneKellyProduct
  let F := T.functor
  let ι (p : Compact C.carrier × Compact D.carrier) : C.carrier × D.carrier := (p.1.obj, p.2.obj)
  let m {p q : Compact C.carrier × Compact D.carrier} (f : p ⟶ q) : ι p ⟶ ι q :=
    Prod.mkHom f.1.hom f.2.hom
  { functor := ObjectProperty.lift _ ((compactι C.carrier).prod (compactι D.carrier) ⋙ F)
      fun p => h.1 p.1 p.2
    monoidal :=
      { ε := ObjectProperty.homMk (ε F)
        μ := fun p q => ObjectProperty.homMk (μ F (ι p) (ι q))
        η := ObjectProperty.homMk (η F)
        δ := fun p q => ObjectProperty.homMk (δ F (ι p) (ι q))
        μ_natural_left := fun f p => by ext; exact μ_natural_left F (m f) (ι p)
        μ_natural_right := fun p f => by ext; exact μ_natural_right F (ι p) (m f)
        associativity := fun p q r => by ext; exact associativity F (ι p) (ι q) (ι r)
        left_unitality := fun p => by ext; exact left_unitality F (ι p)
        right_unitality := fun p => by ext; exact right_unitality F (ι p)
        δ_natural_left := fun f p => by ext; exact δ_natural_left F (m f) (ι p)
        δ_natural_right := fun p f => by ext; exact δ_natural_right F (ι p) (m f)
        oplax_associativity := fun p q r => by ext; exact oplax_associativity F (ι p) (ι q) (ι r)
        oplax_left_unitality := fun p => by ext; exact oplax_left_unitality F (ι p)
        oplax_right_unitality := fun p => by ext; exact oplax_right_unitality F (ι p)
        ε_η := by ext; exact Functor.Monoidal.ε_η F
        η_ε := by ext; exact Functor.Monoidal.η_ε F
        μ_δ := fun p q => by ext; exact Functor.Monoidal.μ_δ F (ι p) (ι q)
        δ_μ := fun p q => by ext; exact Functor.Monoidal.δ_μ F (ι p) (ι q) }
    isDeligneKellyProduct := h.2 }

end Tensor

section External

variable {A₁ A₂ A B₁ B₂ B : TensCat k} {hA₁ : IsTensor A₁} {hA₂ : IsTensor A₂} {hA : IsTensor A}
  {hB₁ : IsTensor B₁} {hB₂ : IsTensor B₂} {hB : IsTensor B} {M : BimodCatB A₁ B₁}
  {N : BimodCatB A₂ B₂} {P : BimodCatB A B} {TA : TensCat.Product A₁ A₂ A}
  {TB : TensCat.Product B₁ B₂ B}

include hA₁ hA₂ hB₁ hB₂ in
/-- A product of compactly generated bimodule categories whose actions preserve compact objects is a
bimodule category of this kind. -/
theorem isCompactBimod_of_externalProduct (hM : IsCompactBimod M) (hN : IsCompactBimod N)
    (T : BimodCatB.ExternalProduct M N TA TB P) : IsCompactBimod P := by
  have := hM.1
  have := hN.1
  have := hA₁.1
  have := hA₂.1
  have := hB₁.1
  have := hB₂.1
  obtain ⟨h, h'⟩ :=
    isLocallyFinitelyPresentable_and_preservesCompactPairs T.isDeligneKellyProduct
  refine ⟨h, fun a p ha hp => ?_, fun p b hp hb => ?_⟩
  · have := (P.leftAction_bilinear.1 a).2.2
    have := PreservesColimitsOfSize.preservesFiniteColimits
      ((MonoidalLeftAction.curriedAction A.carrier P.carrier).obj a)
    refine preservesCompactObjects_of_isDeligneKellyProduct T.isDeligneKellyProduct
      ((MonoidalLeftAction.curriedAction A.carrier P.carrier).obj a) (fun m n => ?_) p hp
    let x := (T.functor.obj m.obj).obj n.obj
    have := (P.leftAction_bilinear.2 x).2.2
    have := PreservesColimitsOfSize.preservesFiniteColimits
      ((MonoidalLeftAction.curriedAction A.carrier P.carrier).flip.obj x)
    refine preservesCompactObjects_of_isDeligneKellyProduct TA.isDeligneKellyProduct
      ((MonoidalLeftAction.curriedAction A.carrier P.carrier).flip.obj x) (fun a₁ a₂ => ?_) a ha
    have : IsFinitelyPresentable.{u}
        ((T.functor.obj (a₁.obj ⊙ₗ m.obj)).obj (a₂.obj ⊙ₗ n.obj)) :=
      h' ⟨a₁.obj ⊙ₗ m.obj, hM.left _ _ a₁.property m.property⟩
        ⟨a₂.obj ⊙ₗ n.obj, hN.left _ _ a₂.property n.property⟩
    exact isCardinalPresentable_of_iso (T.leftIso a₁.obj a₂.obj m.obj n.obj) _
  · have := (P.rightAction_bilinear.1 b).2.2
    have := PreservesColimitsOfSize.preservesFiniteColimits
      ((MonoidalRightAction.curriedAction B.carrier P.carrier).obj b)
    refine preservesCompactObjects_of_isDeligneKellyProduct T.isDeligneKellyProduct
      ((MonoidalRightAction.curriedAction B.carrier P.carrier).obj b) (fun m n => ?_) p hp
    let x := (T.functor.obj m.obj).obj n.obj
    have := (P.rightAction_bilinear.2 x).2.2
    have := PreservesColimitsOfSize.preservesFiniteColimits
      ((MonoidalRightAction.curriedAction B.carrier P.carrier).flip.obj x)
    refine preservesCompactObjects_of_isDeligneKellyProduct TB.isDeligneKellyProduct
      ((MonoidalRightAction.curriedAction B.carrier P.carrier).flip.obj x) (fun b₁ b₂ => ?_) b hb
    have : IsFinitelyPresentable.{u}
        ((T.functor.obj (m.obj ⊙ᵣ b₁.obj)).obj (n.obj ⊙ᵣ b₂.obj)) :=
      h' ⟨m.obj ⊙ᵣ b₁.obj, hM.right _ _ m.property b₁.property⟩
        ⟨n.obj ⊙ᵣ b₂.obj, hN.right _ _ n.property b₂.property⟩
    exact isCardinalPresentable_of_iso (T.rightIso m.obj n.obj b₁.obj b₂.obj) _

variable {hM : IsCompactBimod M} {hN : IsCompactBimod N} {hP : IsCompactBimod P}

/-- A product of bimodule categories in the presentable setting, on compact objects. -/
@[reducible]
def compactExternalProduct (T : BimodCatB.ExternalProduct M N TA TB P) :
    BimodCatC.ExternalProduct (compactBimod hA₁ hB₁ M hM) (compactBimod hA₂ hB₂ N hN)
      (compactProduct hB₁ hB₂ hB TB) (compactProduct hA₁ hA₂ hA TA) (compactBimod hA hB P hP) :=
  haveI := hM.1
  haveI := hN.1
  haveI := hP.1
  have h := (isDeligneKellyProduct_iff_compact T.isDeligneKellyProduct.isCocontinuousBilinear).1
    T.isDeligneKellyProduct
  { functor := compactBifunctor T.functor h.1
    isDeligneKellyProduct := h.2
    leftIso := fun a₁ a₂ m n => ObjectProperty.isoMk _ (T.leftIso a₁.obj a₂.obj m.obj n.obj)
    rightIso := fun m n b₁ b₂ => ObjectProperty.isoMk _ (T.rightIso m.obj n.obj b₁.obj b₂.obj)
    leftIso_naturality := fun f₁ f₂ g h => by
      ext; exact T.leftIso_naturality f₁.hom f₂.hom g.hom h.hom
    rightIso_naturality := fun g h f₁ f₂ => by
      ext; exact T.rightIso_naturality g.hom h.hom f₁.hom f₂.hom
    leftIso_associativity := fun a₁ a₁' a₂ a₂' m n => by
      ext; exact T.leftIso_associativity a₁.obj a₁'.obj a₂.obj a₂'.obj m.obj n.obj
    leftIso_unitality := fun m n => by ext; exact T.leftIso_unitality m.obj n.obj
    rightIso_associativity := fun m n b₁ b₁' b₂ b₂' => by
      ext; exact T.rightIso_associativity m.obj n.obj b₁.obj b₁'.obj b₂.obj b₂'.obj
    rightIso_unitality := fun m n => by ext; exact T.rightIso_unitality m.obj n.obj
    middle := fun a₁ a₂ m n b₁ b₂ => by
      ext; exact T.middle a₁.obj a₂.obj m.obj n.obj b₁.obj b₂.obj }

end External

end SharedLemmasB
