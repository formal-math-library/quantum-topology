import Canon.Lemmas.Sector.Star
import Canon.Lemmas.Sector.Trace
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# The trace of a category with a full and faithful functor to star sectors

Let `N` be a complex algebra with an involution and a trace `τ` that is positive and faithful,
and let `Ψ` be a linear functor from a category `D` to the sectors of `N` that is full and
faithful and whose values are star sectors. The traces of the endomorphisms of the sectors
`Ψ d` with respect to `τ` form a trace on `D`: the trace of a composite `f ≫ g` of two morphisms
in opposite directions does not depend on their order, and it is non-degenerate, since for a
non-zero morphism `f` the morphism `g` whose matrix is the conjugate transpose of the matrix of
`f` gives `tr (f ≫ g) = ∑ i j, τ ((f i j)⋆ (f i j)) ≠ 0`.

## Main definitions

* `Subfactor.Sect.functorTrace τ Ψ d`: the trace of the endomorphisms of the object `d`.

## Main results

* `Subfactor.Sect.functorTrace_comp_comm`: the trace of a composite does not depend on the
  order.
* `Subfactor.Sect.exists_functorTrace_comp_ne_zero`: the trace is non-degenerate.
-/

universe v' u' u

open CategoryTheory Matrix

namespace Subfactor

namespace Sect

variable {N : Type u} [Ring N] [Algebra ℂ N] {D : Type u'} [Category.{v'} D] [Preadditive D]
  [Linear ℂ D] (τ : N →ₗ[ℂ] ℂ) (Ψ : D ⥤ Sect ℂ N) [Ψ.Additive] [Ψ.Linear ℂ]

/-- The trace of an endomorphism `f` of an object `d` of a category with a linear functor `Ψ` to
the sectors of `N`, with respect to a linear functional `τ` of `N`: the trace of the
endomorphism `Ψ f` of the sector `Ψ d`. -/
noncomputable def functorTrace (d : D) : (d ⟶ d) →ₗ[ℂ] ℂ :=
  (Sect.trace τ (Ψ.obj d)).comp (Ψ.mapLinearMap ℂ)

/-- The trace of an endomorphism is the sum of the values of `τ` on the diagonal entries of the
matrix of its image. -/
theorem functorTrace_apply {d : D} (f : d ⟶ d) :
    functorTrace τ Ψ d f = ∑ j, τ ((Ψ.map f).mat j j) :=
  rfl

/-- With respect to a trace of the algebra, the trace of a composite of two morphisms in
opposite directions does not depend on their order. -/
theorem functorTrace_comp_comm (hτ : ∀ a b, τ (a * b) = τ (b * a)) {X Y : D} (f : X ⟶ Y)
    (g : Y ⟶ X) : functorTrace τ Ψ X (f ≫ g) = functorTrace τ Ψ Y (g ≫ f) := by
  show Sect.trace τ _ (Ψ.map (f ≫ g)) = Sect.trace τ _ (Ψ.map (g ≫ f))
  rw [Ψ.map_comp, Ψ.map_comp]
  exact Sect.trace_comp_comm τ hτ _ _

variable [StarRing N]

/-- **The trace is non-degenerate.** If the functor `Ψ` is full and faithful with values in the
star sectors and the functional `τ` is positive and faithful, every non-zero morphism `f` of `D`
has a morphism `g` in the opposite direction with `tr (f ≫ g) ≠ 0`: the one whose matrix is the
conjugate transpose of the matrix of `f`. -/
theorem exists_functorTrace_comp_ne_zero [Ψ.Full] [Ψ.Faithful] (hstar : ∀ d, (Ψ.obj d).IsStar)
    (hpos : ∀ x, 0 ≤ (τ (star x * x)).re ∧ (τ (star x * x)).im = 0)
    (hfaith : ∀ x, τ (star x * x) = 0 → x = 0) {X Y : D} (f : X ⟶ Y) (hf : f ≠ 0) :
    ∃ g : Y ⟶ X, functorTrace τ Ψ X (f ≫ g) ≠ 0 := by
  refine ⟨Ψ.preimage ((Ψ.map f).conjTranspose (hstar X) (hstar Y)), fun h0 => hf ?_⟩
  have key : functorTrace τ Ψ X (f ≫ Ψ.preimage ((Ψ.map f).conjTranspose (hstar X) (hstar Y))) =
      ∑ j, ∑ i, τ (star ((Ψ.map f).mat i j) * (Ψ.map f).mat i j) := by
    rw [functorTrace_apply, Ψ.map_comp, Ψ.map_preimage]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Sect.comp_mat, Hom.conjTranspose_mat, Matrix.mul_apply, map_sum]
    rfl
  rw [key] at h0
  have hre : ∑ j, ∑ i, (τ (star ((Ψ.map f).mat i j) * (Ψ.map f).mat i j)).re = 0 := by
    have h := congrArg Complex.reAddGroupHom h0
    rw [map_sum, map_zero] at h
    simp only [map_sum] at h
    exact h
  have hzero : ∀ j i, (Ψ.map f).mat i j = 0 := fun j i => by
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      Finset.sum_nonneg fun i _ => (hpos ((Ψ.map f).mat i j)).1).1 hre j (Finset.mem_univ j)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      (hpos ((Ψ.map f).mat i j)).1).1 h1 i (Finset.mem_univ i)
    exact hfaith _ (Complex.ext h2 (hpos _).2)
  apply Ψ.map_injective
  rw [Ψ.map_zero]
  exact Sect.hom_ext (Matrix.ext fun i j => hzero j i)

end Sect

end Subfactor
