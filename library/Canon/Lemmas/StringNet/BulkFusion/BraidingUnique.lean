/-
The exchange of bulk excitations fixes the braiding.
-/
import Canon.Lemmas.StringNet.BulkFusion.CenterEquivalence
import Canon.Lemmas.StringNet.BulkFusion.Exchange

/-!
# The braiding of bulk excitations is fixed by the exchange

* `StringNet.BulkFusion.eq_braiding`: a morphism that satisfies the exchange law of two objects
  is their braiding, so it is not, in general, the inverse braiding.
-/

universe w v u

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

namespace StringNet.BulkFusion

attribute [local instance] twoSidedLeftAction

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsMultifusion k C] {D : Type*} [Category D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D]

/-- A morphism that satisfies the exchange law of two objects is their braiding. -/
theorem eq_braiding (Φ : BulkFusionEquivalence (k := k) (C := C) D) {F G : D}
    (t : F ⊗ G ⟶ G ⊗ F)
    (h : ∀ (p u q v : C) (e : (Φ.fusionEquivalence.equiv.functor.obj F).obj p u)
      (e' : (Φ.fusionEquivalence.equiv.functor.obj G).obj q v),
      (Φ.fusionEquivalence.equiv.functor.map t).app (p ⊗ q) (u ⊗ v)
          ((Φ.fusionEquivalence.fusion F G).pairing (p ⊗ q) (p ⊗ v) (u ⊗ v)
            (stripRight (Φ.fusionEquivalence.equiv.functor.obj F) v p u e)
            (stripLeft (Φ.fusionEquivalence.equiv.functor.obj G) p q v e')) =
        (Φ.fusionEquivalence.fusion G F).pairing (p ⊗ q) (u ⊗ q) (u ⊗ v)
          (stripLeft (Φ.fusionEquivalence.equiv.functor.obj G) u q v e')
          (stripRight (Φ.fusionEquivalence.equiv.functor.obj F) q p u e)) :
    t = (β_ F G).hom := by
  obtain ⟨_⟩ := IsMultitensor.rigid k (C := C)
  exact Φ.fusionEquivalence.equiv.functor.map_injective (hom_ext_of_exchange
    (Φ.fusionEquivalence.fusion F G)
    fun p u q v e e' => (h p u q v e e').trans (Φ.map_braiding F G e e').symm)

end StringNet.BulkFusion
