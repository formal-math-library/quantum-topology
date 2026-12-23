/-
The sub-3-category of separable tensor categories, and its duals and adjoints.
-/
import Canon.Lemmas.TensorCat.Dual.DeligneSemisimple
import Canon.Lemmas.TensorCat.Dual.SeparableAdjoint
import Canon.Lemmas.TensorCat.Dual.SeparableDuality
import Canon.Lemmas.TensorCat.Dual.ZigzagProjective
import Canon.Lemmas.TensorCat.TCSep.ProductSeparable
import Canon.Lemmas.TensorCat.TCSep.VectSeparable
import Canon.TensorCat.TC.Subcategory

/-!
# The sub-3-category of separable tensor categories

Over a perfect field `k`, the separable tensor categories, the finite semisimple bimodule
categories between them, and all 2-morphisms and 3-morphisms between these form a symmetric
monoidal sub-3-category `TensorCat.tcSep k` of the 3-category of finite tensor categories,
and this sub-3-category has duals for objects and adjoints for 1-morphisms and 2-morphisms
(Douglas, Schommer-Pries and Snyder, *Dualizable tensor categories*, Theorem 3.4.3 and the
construction of `TC^sep` before it).

The closure laws of a sub-3-category come down to four facts:

* the category of finite-dimensional vector spaces is separable
  (`TensorCat.FinTensorCat.isSeparable_vect`);
* a Deligne tensor product of two separable tensor categories is separable
  (`TensorCat.FinTensorCat.Product.isSeparable`);
* a composite of two finite semisimple bimodule categories over a separable tensor category is
  semisimple (`TensorCat.FinBimodCat.Composite.isSemisimple_of_isSeparable_middle`);
* a Deligne tensor product of two finite semisimple bimodule categories is semisimple
  (`TensorCat.IsDeligneTensorProduct.isSemisimple`).

The duals and the adjoints are those of `TensorCat.FinTensorCat.exists_duality_of_isSeparable`,
`TensorCat.FinBimodCat.exists_adjunction_of_isSeparable` and
`TensorCat.FinBimodCat.exists_rightAdjoint_of_isSemisimple`,
`TensorCat.FinBimodCat.exists_leftAdjoint_of_isSemisimple`.

## Main declarations

* `TensorCat.FinBimodCat.isSemisimple_of_equivalence`: semisimplicity passes along an
  equivalence of 1-morphisms.
* `TensorCat.tcSep`: the sub-3-category.
* `TensorCat.tcSep_isTCSep`: its cells are those of `TC^sep`.
* `TensorCat.tcSep_isFullyDualizable`: it is fully dualizable.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe w

variable {k : Type w} [Field k]

/-- A bimodule category equivalent, as a 1-morphism of the 3-category of finite tensor
categories, to a semisimple one is semisimple: an equivalence of 1-morphisms is an equivalence
of the underlying categories. -/
theorem FinBimodCat.isSemisimple_of_equivalence {C D : FinTensorCat.{w, w, w + 1} k}
    {M N : FinBimodCat k C D} (e : Bicategory.Equivalence M N) [IsSemisimple M.carrier] :
    IsSemisimple N.carrier :=
  have := isEquivalence_of_equivalence e
  IsSemisimple.of_isEquivalence e.hom.toFunctor

open FinBimodCat in
/-- The sub-3-category `TC^sep` of the 3-category of finite tensor categories over a perfect
field `k`: its objects are the separable tensor categories, its 1-morphisms are the bimodule
categories between separable tensor categories whose underlying category is semisimple, and
its 2-morphisms and 3-morphisms are all those between these. -/
def tcSep (k : Type w) [Field k] [PerfectField k] : SubThreeCat k where
  obj C := IsSeparable k C.carrier
  one {C D} M := IsSeparable k C.carrier ∧ IsSeparable k D.carrier ∧ IsSemisimple M.carrier
  two {C D M N} _ := (IsSeparable k C.carrier ∧ IsSeparable k D.carrier ∧
      IsSemisimple M.carrier) ∧
    IsSeparable k C.carrier ∧ IsSeparable k D.carrier ∧ IsSemisimple N.carrier
  three {C D M N} _ _ _ := ((IsSeparable k C.carrier ∧ IsSeparable k D.carrier ∧
        IsSemisimple M.carrier) ∧
      IsSeparable k C.carrier ∧ IsSeparable k D.carrier ∧ IsSemisimple N.carrier) ∧
    (IsSeparable k C.carrier ∧ IsSeparable k D.carrier ∧ IsSemisimple M.carrier) ∧
      IsSeparable k C.carrier ∧ IsSeparable k D.carrier ∧ IsSemisimple N.carrier
  obj_source h := h.1
  obj_target h := h.2.1
  one_source h := h.1
  one_target h := h.2
  two_source h := h.1
  two_target h := h.2
  one_regular h := ⟨h, h, h.2.1.toIsSemisimple⟩
  two_id h := ⟨h, h⟩
  three_id h := ⟨h, h⟩
  one_composite := by
    intro A B C M N P c hM hN
    have := hM.2.2
    have := hN.2.2
    exact ⟨hM.1, hN.2.1, c.isSemisimple_of_isSeparable_middle hM.2.1⟩
  two_comp hf hg := ⟨hf.1, hg.2⟩
  two_induced := by
    intro A B C M M' N N' P P' c c' F G H _ hF hG
    have := hF.1.2.2
    have := hF.2.2.2
    have := hG.1.2.2
    have := hG.2.2.2
    exact ⟨⟨hF.1.1, hG.1.2.1, c.isSemisimple_of_isSeparable_middle hF.1.2.1⟩,
      hF.1.1, hG.1.2.1, c'.isSemisimple_of_isSeparable_middle hF.1.2.1⟩
  three_comp hη hθ := ⟨hη.1, hθ.2⟩
  three_whiskerLeft hf hη := ⟨⟨hf.1, hη.1.2⟩, hf.1, hη.1.2⟩
  three_whiskerRight hη hh := ⟨⟨hη.1.1, hh.2⟩, hη.1.1, hh.2⟩
  three_induced := by
    intro A B C M M' N N' P P' c c' F F' G G' H H' α β γ _ hα hβ
    have := hα.1.1.2.2
    have := hα.1.2.2.2
    have := hβ.1.1.2.2
    have := hβ.1.2.2.2
    have h : (IsSeparable k A.carrier ∧ IsSeparable k C.carrier ∧ IsSemisimple P.carrier) ∧
        IsSeparable k A.carrier ∧ IsSeparable k C.carrier ∧ IsSemisimple P'.carrier :=
      ⟨⟨hα.1.1.1, hβ.1.1.2.1, c.isSemisimple_of_isSeparable_middle hα.1.1.2.1⟩,
        hα.1.1.1, hβ.1.1.2.1, c'.isSemisimple_of_isSeparable_middle hα.1.1.2.1⟩
    exact ⟨h, h⟩
  obj_vect := FinTensorCat.isSeparable_vect
  obj_product T hC hD := T.isSeparable hC hD
  one_externalProduct := by
    intro A₁ A₂ A B₁ B₂ B M N TA TB P e hM hN
    have := hM.2.2
    have := hN.2.2
    exact ⟨TA.isSeparable hM.1 hN.1, TB.isSeparable hM.2.1 hN.2.1,
      e.isDeligneTensorProduct.isSemisimple⟩
  two_externalProduct := by
    intro A₁ A₂ A B₁ B₂ B M M' N N' TA TB P P' e e' F G H _ hF hG
    have := hF.1.2.2
    have := hF.2.2.2
    have := hG.1.2.2
    have := hG.2.2.2
    exact ⟨⟨TA.isSeparable hF.1.1 hG.1.1, TB.isSeparable hF.1.2.1 hG.1.2.1,
        e.isDeligneTensorProduct.isSemisimple⟩,
      TA.isSeparable hF.1.1 hG.1.1, TB.isSeparable hF.1.2.1 hG.1.2.1,
      e'.isDeligneTensorProduct.isSemisimple⟩
  three_externalProduct := by
    intro A₁ A₂ A B₁ B₂ B M M' N N' TA TB P P' e e' F F' G G' H H' α β γ _ hα hβ
    have := hα.1.1.2.2
    have := hα.1.2.2.2
    have := hβ.1.1.2.2
    have := hβ.1.2.2.2
    have h : (IsSeparable k A.carrier ∧ IsSeparable k B.carrier ∧ IsSemisimple P.carrier) ∧
        IsSeparable k A.carrier ∧ IsSeparable k B.carrier ∧ IsSemisimple P'.carrier :=
      ⟨⟨TA.isSeparable hα.1.1.1 hβ.1.1.1, TB.isSeparable hα.1.1.2.1 hβ.1.1.2.1,
          e.isDeligneTensorProduct.isSemisimple⟩,
        TA.isSeparable hα.1.1.1 hβ.1.1.1, TB.isSeparable hα.1.1.2.1 hβ.1.1.2.1,
        e'.isDeligneTensorProduct.isSemisimple⟩
    exact ⟨h, h⟩
  two_equivalence := by
    intro C D M N e hM
    have := hM.2.2
    have hN : IsSemisimple N.carrier := isSemisimple_of_equivalence e
    exact ⟨⟨hM, hM.1, hM.2.1, hN⟩, ⟨hM.1, hM.2.1, hN⟩, hM⟩
  three_iso := by
    intro C D M N f g _ hf
    exact ⟨⟨hf, hf⟩, hf, hf⟩

/-- The cells of `TensorCat.tcSep k` are those of `TC^sep`: the separable tensor categories,
the semisimple bimodule categories between them, and all 2-morphisms and 3-morphisms between
these. -/
theorem tcSep_isTCSep [PerfectField k] : (tcSep k).IsTCSep :=
  ⟨fun _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ _ _ => Iff.rfl,
    fun _ _ _ _ _ _ _ => Iff.rfl⟩

open FinBimodCat in
/-- The sub-3-category of separable tensor categories is fully dualizable (Theorem 3.4.3 of
Douglas, Schommer-Pries and Snyder): a separable tensor category has a separable dual, with
semisimple evaluation and coevaluation between separable tensor categories; a semisimple
bimodule category between separable tensor categories has semisimple adjoints on both sides,
and the composites carrying the units and the counits are semisimple; and every 2-morphism
between semisimple bimodule categories has adjoints on both sides. -/
theorem tcSep_isFullyDualizable [PerfectField k] : (tcSep k).IsFullyDualizable := by
  refine ⟨fun C hC => ?_, fun A B M hM => ?_, fun A B M N f hf => ?_⟩
  · obtain ⟨D, d, hD, hE, hE', hev, hcoev⟩ := C.exists_duality_of_isSeparable hC
    exact ⟨D, d, hD, ⟨hE, FinTensorCat.isSeparable_vect, hev⟩,
      FinTensorCat.isSeparable_vect, hE', hcoev⟩
  · have := hM.2.2
    have hA : IsSemisimple A.carrier := hM.1.2.1.toIsSemisimple
    have hB : IsSemisimple B.carrier := hM.2.1.2.1.toIsSemisimple
    obtain ⟨⟨N, a, hN⟩, N', a', hN'⟩ := exists_adjunction_of_isSeparable hM.1 hM.2.1 M
    have hrA : (tcSep k).one (regular A) := ⟨hM.1, hM.1, hA⟩
    have hrB : (tcSep k).one (regular B) := ⟨hM.2.1, hM.2.1, hB⟩
    refine ⟨⟨N, a, ⟨hM.2.1, hM.1, hN⟩, ⟨hrA, hM.1, hM.1, ?_⟩, ⟨hM.2.1, hM.2.1, ?_⟩, hrB⟩,
      N', a', ⟨hM.2.1, hM.1, hN'⟩, ⟨hrB, hM.2.1, hM.2.1, ?_⟩, ⟨hM.1, hM.1, ?_⟩, hrA⟩
    · exact a.compGF.isSemisimple_of_isSeparable_middle hM.2.1
    · exact a.compFG.isSemisimple_of_isSeparable_middle hM.1
    · exact a'.compGF.isSemisimple_of_isSeparable_middle hM.1
    · exact a'.compFG.isSemisimple_of_isSeparable_middle hM.2.1
  · have := hf.1.2.2
    have := hf.2.2.2
    obtain ⟨g, ⟨a⟩⟩ := exists_rightAdjoint_of_isSemisimple f
    obtain ⟨g', ⟨a'⟩⟩ := exists_leftAdjoint_of_isSemisimple f
    have hg : (tcSep k).two g := ⟨hf.2, hf.1⟩
    have hg' : (tcSep k).two g' := ⟨hf.2, hf.1⟩
    exact ⟨⟨g, a, hg, ⟨⟨hf.1, hf.1⟩, hf.1, hf.1⟩, ⟨hf.2, hf.2⟩, hf.2, hf.2⟩,
      g', a', hg', ⟨⟨hf.2, hf.2⟩, hf.2, hf.2⟩, ⟨hf.1, hf.1⟩, hf.1, hf.1⟩

end TensorCat
