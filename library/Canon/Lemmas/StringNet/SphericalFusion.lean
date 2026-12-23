/-
The semisimple trace calculus of a pivotal fusion category.
-/
import Canon.Lemmas.StateSum.SphericalHypotheses
import Canon.Lemmas.StateSum.TwoThree
import Canon.Lemmas.TensorCat.SemisimpleSpherical
import Canon.Lemmas.TensorCat.SimpleClass
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.Lemmas.TensorCat.TracePairing

/-!
# The semisimple trace calculus of a pivotal fusion category

The lemmas on state sums of `Canon.Lemmas.StateSum` are stated for a splitting family of objects
of a linear category and for a non-degenerate trace pairing.  This file provides both for a
fusion category over an algebraically closed field, with the chosen representatives `a.out` of
the classes `a : TensorCat.SimpleClass C` of simple objects as the family, and restates the
results that are used most in that setting.

## Main results

* `TensorCat.isSplittingFamily_out`: the representatives of the classes of simple objects of a
  locally finite semisimple category form a splitting family.
* `TensorCat.isNonDegenerate_of_isFusion`: a pivotal fusion category is non-degenerate.
* `TensorCat.exists_isDualPair_scalarTraceForm`: the trace pairing of `Hom(X, Y)` with
  `Hom(Y, X)` has a dual pair of families.
* `TensorCat.sum_scalarDim_smul_sum_comp`: the completeness relation
  `∑ a, d a • ∑ i, b' a i ≫ b a i = 𝟙 X`, the sum running over the classes `a` of simple objects
  and, for each class, over a dual pair of families of morphisms `a.out ⟶ X` and `X ⟶ a.out`.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple TensorNetwork StateSum

section Splitting

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [IsLocallyFinite k C] [IsSemisimple C]

/-- In a locally finite semisimple linear category over an algebraically closed field, the
chosen representatives of the isomorphism classes of simple objects form a splitting family:
they are simple, there is no non-zero morphism between two of them, and the identity of every
object is a finite sum of morphisms that factor through them. -/
theorem isSplittingFamily_out : IsSplittingFamily k (fun a : SimpleClass C => a.out) := by
  have hker : Limits.HasKernels C := IsLocallyFinite.hasKernels k C
  rw [isSplittingFamily_iff]
  refine ⟨fun a => (isSimpleObject_iff_simple_of_isSemisimple k a.out).2 inferInstance,
    fun i j hij g => ?_, fun X => ?_⟩
  · exact (SimpleClass.homOrthogonal_out hij).elim g 0
  · obtain ⟨D⟩ := nonempty_decomposition_out k X
    exact ⟨D.n, fun m => ⟨D.idx m, D.π m, D.ι m⟩, D.total⟩

end Splitting

section Pivotal

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C]

omit [MonoidalLinear k C] in
/-- A pivotal fusion category over an algebraically closed field is non-degenerate: a morphism
whose composites with all morphisms in the opposite direction have trace zero is zero. -/
theorem isNonDegenerate_of_isFusion (hC : IsFusion k C) : IsNonDegenerate C := by
  intro X Y
  refine ⟨fun f hf => ?_, fun g hg => ?_⟩
  · by_contra hne
    obtain ⟨g, hg⟩ := exists_scalarTrace_comp_ne_zero_left k hC f hne
    apply hg
    unfold PivotalCategoryB.scalarTrace
    rw [hf g, endScalar_zero]
  · by_contra hne
    obtain ⟨f, hf⟩ := exists_scalarTrace_comp_ne_zero_right k hC g hne
    apply hf
    unfold PivotalCategoryB.scalarTrace
    rw [hg f, endScalar_zero]

/-- In a pivotal fusion category over an algebraically closed field, the trace pairing of the
morphisms `X ⟶ Y` with the morphisms `Y ⟶ X` has a dual pair of families, indexed by a basis
of the space of morphisms `X ⟶ Y`. -/
theorem exists_isDualPair_scalarTraceForm (hC : IsFusion k C) (X Y : C) :
    ∃ (b : Fin (Module.finrank k (X ⟶ Y)) → (X ⟶ Y))
      (b' : Fin (Module.finrank k (X ⟶ Y)) → (Y ⟶ X)),
      IsDualPair (tracePairing (scalarTraceForm k) X Y) b b' := by
  have hfin : ∀ X Y : C, Module.Finite k (X ⟶ Y) := fun X Y => IsLocallyFinite.finite_hom X Y
  exact exists_isDualPair_tracePairing k hC.unit_end (isNonDegenerate_of_isFusion k hC) X Y

/-- **The completeness relation of a pivotal fusion category.**  For every class `a` of simple
objects let `b a`, `b' a` be a dual pair of families of morphisms `a.out ⟶ X` and `X ⟶ a.out`
for the trace pairing.  Then the identity of `X` is the sum over the classes `a` of the dimension
of `a.out` times the sum of the composites `b' a i ≫ b a i`. -/
theorem sum_scalarDim_smul_sum_comp (hC : IsFusion k C) [Fintype (SimpleClass C)] (X : C)
    {ι : SimpleClass C → Type*} [∀ a, Fintype (ι a)] (b : ∀ a, ι a → (a.out ⟶ X))
    (b' : ∀ a, ι a → (X ⟶ a.out))
    (hb : ∀ a, IsDualPair (tracePairing (scalarTraceForm k) a.out X) (b a) (b' a)) :
    ∑ a, PivotalCategoryB.scalarDim k a.out • ∑ i, b' a i ≫ b a i = 𝟙 X := by
  have h := sum_tr_id_smul_sum_comp (scalarTraceForm k) (isSplittingFamily_out k (C := C)) X b b'
    hb
  simpa only [scalarTraceForm_id k hC.unit_end] using h

end Pivotal

end TensorCat
