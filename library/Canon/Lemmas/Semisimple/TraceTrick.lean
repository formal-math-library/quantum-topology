/-
The trace of a linear endomorphism of a morphism space, read on the summands of one type.
-/
import Canon.Lemmas.Semisimple.SplitProj
import Mathlib.LinearAlgebra.Trace

/-!
# A trace formula for the summands of one type

Let `X : I → C` be a Hom-orthogonal family of nonzero objects with scalar endomorphisms in a
linear category over a field `k`, and let `D` be a finite direct sum decomposition of `Z` into
members of the family. The projections `D.proj i t` to the summands of type `i` form a basis of
`Z ⟶ X i` (`Decomposition.projEquiv`), and composing with the inclusion `D.incl i t` reads off
the coordinate at `t`. Hence, for a linear endomorphism `Ψ` of the space `Z ⟶ X i`,

`∑ t, D.incl i t ≫ Ψ (D.proj i t) = (trace Ψ) • 𝟙 (X i)`

(`Decomposition.sum_incl_comp_apply_proj`). This is how a closed diagram containing one
inclusion and one projection of each summand is evaluated: it is the trace of the linear map
which the rest of the diagram defines. The same holds with the roles of inclusions and
projections exchanged, for a linear endomorphism of `X i ⟶ Z`
(`Decomposition.sum_apply_incl_comp_proj`).
-/

namespace CategoryTheory.Semisimple

universe v u w

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable {I : Type w} {X : I → C} {Z : C}

namespace Decomposition

/-- The combination of the projections with coefficient `1` at `t` and `0` elsewhere is the
projection to the summand `t`. -/
theorem projCombination_single [DecidableEq I] (D : Decomposition X Z) (i : I)
    (t : {j : Fin D.n // D.idx j = i}) :
    D.projCombination i (Pi.single t (1 : k)) = D.proj i t := by
  classical
  change ∑ s, (Pi.single t (1 : k) : _ → k) s • D.proj i s = D.proj i t
  rw [Finset.sum_eq_single t]
  · rw [Pi.single_eq_same, one_smul]
  · intro s _ hs
    rw [Pi.single_eq_of_ne hs, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Composing the inclusion of the summand `t` of type `i` with a morphism `g : Z ⟶ X i` gives
the coordinate of `g` at `t` in the basis of projections. -/
theorem incl_comp_eq_smul [DecidableEq I] (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0) (i : I)
    (t : {j : Fin D.n // D.idx j = i}) (g : Z ⟶ X i) :
    D.incl i t ≫ g = ((D.projEquiv o hs h0 i).symm g t : k) • 𝟙 (X i) := by
  have h := D.incl_comp_projCombination (k := k) i ((D.projEquiv o hs h0 i).symm g) t
  have e : D.projCombination i ((D.projEquiv o hs h0 i).symm g) = g :=
    (D.projEquiv o hs h0 i).apply_symm_apply g
  rwa [e] at h

/-- **Trace formula.** For a linear endomorphism `Ψ` of the space `Z ⟶ X i`, the sum over the
summands `t` of type `i` of the inclusion of `t` followed by the image under `Ψ` of the
projection to `t` is the trace of `Ψ` times the identity of `X i`. -/
theorem sum_incl_comp_apply_proj [DecidableEq I] (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0) (i : I)
    (Ψ : (Z ⟶ X i) →ₗ[k] (Z ⟶ X i)) :
    ∑ t, D.incl i t ≫ Ψ (D.proj i t) = LinearMap.trace k (Z ⟶ X i) Ψ • 𝟙 (X i) := by
  classical
  have htr : LinearMap.trace k (Z ⟶ X i) Ψ =
      ∑ t, (D.projEquiv o hs h0 i).symm (Ψ (D.proj i t)) t := by
    rw [← LinearMap.trace_conj' Ψ (D.projEquiv o hs h0 i).symm,
      LinearMap.trace_eq_matrix_trace k (Pi.basisFun k {j : Fin D.n // D.idx j = i}),
      Matrix.trace]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
      LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm]
    have e : (D.projEquiv o hs h0 i) (Pi.single t (1 : k)) = D.proj i t :=
      D.projCombination_single (k := k) i t
    rw [e]
  rw [htr, Finset.sum_smul]
  exact Finset.sum_congr rfl fun t _ => D.incl_comp_eq_smul o hs h0 i t _

/-- The combination of the inclusions with coefficient `1` at `t` and `0` elsewhere is the
inclusion of the summand `t`. -/
theorem inclCombination_single [DecidableEq I] (D : Decomposition X Z) (i : I)
    (t : {j : Fin D.n // D.idx j = i}) :
    D.inclCombination i (Pi.single t (1 : k)) = D.incl i t := by
  classical
  change ∑ s, (Pi.single t (1 : k) : _ → k) s • D.incl i s = D.incl i t
  rw [Finset.sum_eq_single t]
  · rw [Pi.single_eq_same, one_smul]
  · intro s _ hs
    rw [Pi.single_eq_of_ne hs, zero_smul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Composing a morphism `g : X i ⟶ Z` with the projection to the summand `t` of type `i` gives
the coordinate of `g` at `t` in the basis of inclusions. -/
theorem comp_proj_eq_smul [DecidableEq I] (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0) (i : I)
    (t : {j : Fin D.n // D.idx j = i}) (g : X i ⟶ Z) :
    g ≫ D.proj i t = ((D.inclEquiv o hs h0 i).symm g t : k) • 𝟙 (X i) := by
  have h := D.inclCombination_comp_proj (k := k) i ((D.inclEquiv o hs h0 i).symm g) t
  have e : D.inclCombination i ((D.inclEquiv o hs h0 i).symm g) = g :=
    (D.inclEquiv o hs h0 i).apply_symm_apply g
  rwa [e] at h

/-- **Trace formula, for inclusions.** For a linear endomorphism `Ψ` of the space `X i ⟶ Z`,
the sum over the summands `t` of type `i` of the image under `Ψ` of the inclusion of `t`
followed by the projection to `t` is the trace of `Ψ` times the identity of `X i`. -/
theorem sum_apply_incl_comp_proj [DecidableEq I] (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0) (i : I)
    (Ψ : (X i ⟶ Z) →ₗ[k] (X i ⟶ Z)) :
    ∑ t, Ψ (D.incl i t) ≫ D.proj i t = LinearMap.trace k (X i ⟶ Z) Ψ • 𝟙 (X i) := by
  classical
  have htr : LinearMap.trace k (X i ⟶ Z) Ψ =
      ∑ t, (D.inclEquiv o hs h0 i).symm (Ψ (D.incl i t)) t := by
    rw [← LinearMap.trace_conj' Ψ (D.inclEquiv o hs h0 i).symm,
      LinearMap.trace_eq_matrix_trace k (Pi.basisFun k {j : Fin D.n // D.idx j = i}),
      Matrix.trace]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr,
      LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm]
    have e : (D.inclEquiv o hs h0 i) (Pi.single t (1 : k)) = D.incl i t :=
      D.inclCombination_single (k := k) i t
    rw [e]
  rw [htr, Finset.sum_smul]
  exact Finset.sum_congr rfl fun t _ => D.comp_proj_eq_smul o hs h0 i t _

end Decomposition

end CategoryTheory.Semisimple
