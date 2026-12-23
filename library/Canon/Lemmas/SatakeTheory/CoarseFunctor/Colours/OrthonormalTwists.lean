import Canon.Lemmas.CategoryTheory.Monoidal.ProjectionFormula
import Canon.Lemmas.SatakeTheory.Tori.Characters.SplitFamily
import Mathlib.CategoryTheory.Abelian.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Finite
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# Twists by orthonormal objects

Let `F ⊣ R` be an adjunction with a projection formula, as pullback and pushforward of sheaves, and
let objects `x i` of the target of `F` have duals `y i`.  They are orthonormal if `R (x i ⊗ y i)` is
the unit and `R (x j ⊗ y i)` is zero for `i ≠ j`, as invariants are for the irreducible
representations of a reductive group.  Then the functors `F M ⊗ x i` are fully faithful with
orthogonal images.

## Main results

* `SatakeTheory.CoarseFunctor.isSplitFamily_of_exactPairing`: the twists by orthonormal objects.
* `SatakeTheory.CoarseFunctor.isIso_map_of_forall_eq_comp`: functors that see only one summand.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Twists

variable {A E : Type*} [Category* A] [Category* E] [MonoidalCategory A] [MonoidalCategory E]
  {F : A ⥤ E} [F.Monoidal] {R : E ⥤ A} (adj : F ⊣ R) {I : Type*} {x y : I → E}

include adj in
/-- **Twists by orthonormal objects**: let the projection formula hold for a monoidal left adjoint
`F`, and let the objects `x i` have duals `y i`.  If the right adjoint sends `x i ⊗ y i` to the unit
and `x j ⊗ y i` to zero for `i ≠ j`, then the twists of `F` by the `x i` split the target as soon as
they detect zero. -/
theorem isSplitFamily_of_exactPairing (h : ∀ M X, IsIso (adj.projectionMap M X))
    (hz : ∀ M {Z : A}, IsZero Z → IsZero (M ⊗ Z)) (p : ∀ i, Nonempty (ExactPairing (x i) (y i)))
    (h₁ : ∀ i, Nonempty (𝟙_ A ≅ R.obj (x i ⊗ y i)))
    (h₀ : ∀ {i j}, i ≠ j → IsZero (R.obj (x j ⊗ y i)))
    (hd : ∀ W, (∀ i M, Subsingleton (F.obj M ⊗ x i ⟶ W)) → IsZero W) :
    IsSplitFamily fun i => F ⋙ tensorRight (x i) := by
  have a (i : I) : F ⋙ tensorRight (x i) ⊣ tensorRight (y i) ⋙ R :=
    have := (p i).some
    adj.comp (tensorRightAdjunction (x i) (y i))
  have e (X : E) : tensorRight (R.obj X) ≅ F ⋙ tensorRight X ⋙ R :=
    have := fun M => h M X
    NatIso.ofComponents (fun M => asIso (adj.projectionMap M X))
      fun f => adj.projectionMap_naturality_left f X
  have e' (i j : I) : (F ⋙ tensorRight (x i)) ⋙ tensorRight (y j) ⋙ R ≅
      tensorRight (R.obj (x i ⊗ y j)) :=
    Functor.isoWhiskerLeft F (Functor.isoWhiskerRight (tensorRightTensor (x i) (y j)).symm R) ≪≫
      (e _).symm
  have hu (i : I) : IsIso (a i).unit :=
    (a i).isIso_unit_of_iso (e' i i ≪≫ (curriedTensor A).flip.mapIso (h₁ i).some.symm ≪≫
      rightUnitorNatIso A)
  exact
    { isLeftAdjoint := fun i => (a i).isLeftAdjoint
      full := fun i => have := hu i; (a i).fullyFaithfulLOfIsIsoUnit.full
      faithful := fun i => have := hu i; (a i).fullyFaithfulLOfIsIsoUnit.faithful
      subsingleton_hom := fun {i j} hij M N => ((a i).homEquiv _ _).subsingleton_congr.2
        ⟨fun f g => ((hz N (h₀ hij)).of_iso ((e' j i).app N)).eq_of_tgt f g⟩
      isZero := hd }

end Twists

section Summands

variable {C D : Type*} [Category* C] [Category* D]

/-- If all maps from `P` to a sum of `P` and `K` factor through `P`, there are no maps from `P` to
`K`. -/
theorem eq_zero_of_forall_eq_comp [Preadditive C] {P K : C} (b : BinaryBicone P K)
    (h : ∀ g : P ⟶ b.pt, ∃ s, g = s ≫ b.inl) (f : P ⟶ K) : f = 0 := by
  obtain ⟨s, hs⟩ := h (f ≫ b.inr)
  have hs₀ : s = 0 := by simpa using (hs =≫ b.fst).symm
  simpa [hs₀] using hs =≫ b.snd

/-- **Functors that see only one summand**: a functor that keeps finite sums and kills the objects
without maps from `P` inverts a split inclusion of `P` through which all maps from `P` factor. -/
theorem isIso_map_of_forall_eq_comp [Abelian C] (T : C ⥤ D) [PreservesFiniteCoproducts T] {P U : C}
    (t : P ⟶ U) [IsSplitMono t] (ht : ∀ g : P ⟶ U, ∃ s, g = s ≫ t)
    (hT : ∀ K, (∀ f : P ⟶ K, f = 0) → IsZero (T.obj K)) : IsIso (T.map t) := by
  let b := binaryBiconeOfIsSplitMonoOfCokernel (cokernelIsCokernel t)
  have hb : b.IsBilimit := isBilimitBinaryBiconeOfIsSplitMonoOfCokernel _
  have := preservesColimitsOfShape_of_equiv (Discrete.equivalence WalkingPair.equivBool.symm) T
  exact (BinaryCofan.isColimit_iff_isIso_inl (hT _ (eq_zero_of_forall_eq_comp b ht)).isInitial
    _).1 ⟨mapIsColimitOfPreservesOfIsColimit T b.inl b.inr
      (hb.isColimit.ofIsoColimit (isoBinaryCofanMk _))⟩

end Summands

end SatakeTheory.CoarseFunctor

end
