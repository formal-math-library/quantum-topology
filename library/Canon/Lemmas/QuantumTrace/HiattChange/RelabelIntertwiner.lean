import Canon.Lemmas.QuantumTrace.HiattChange.Assembly
import Canon.Lemmas.QuantumTrace.Naturality.Relabel
import Canon.Lemmas.Skein.BalancedFraction
import Canon.Lemmas.Skein.HiattFlip
import Canon.Lemmas.Skein.TangleAlgebra

/-!
# Relabelled quantum traces are intertwined by the coordinate change of the relabelling

Let the faces of a labelling `side'` of the sides of finitely many triangles be those of a
labelling `side`, re-indexed through a bijection `τ`, with their sides renumbered cyclically by
`r` and their edges re-indexed through a bijection `σ`.  The relabelling map
`Skein.ChekhovFock.relabel` then carries the Chekhov–Fock algebra of `side` to that of `side'`,
and an algebra map `θ` from the square root fraction algebra of `side'` to that of `side` which
sends the monomial with a balanced exponent `k` to the monomial with exponent `k ∘ σ` undoes
the relabelling map on the balanced subalgebra.

For two smooth ideal triangulations of a surface this gives the last step of the re-indexing
part of the naturality of the quantum trace: if the quantum trace of the second triangulation
is the relabelling of that of the first one on the skein of every stated tangle, then the
coordinate change of the re-indexing intertwines the two quantum traces.

## Main statements

* `Skein.ChekhovFock.exists_coe_eq_toFractionField_relabel`: a map of square root fraction
  algebras that sends the monomials with exponent `k` to those with exponent `k ∘ σ` sends the
  relabelling of a balanced element back to the element.
* `Skein.IsTraceIntertwiner.of_relabel`: the coordinate change of a re-indexing intertwines two
  quantum traces of which the second is the relabelling of the first.
* `Skein.IsTraceIntertwiner.of_relabel_mk`: the same, when the second quantum trace is the
  relabelling of the first on the skeins of the stated tangles.
-/

open scoped Manifold ContDiff
open MulOpposite

universe u v t

namespace Skein

namespace ChekhovFock

open QuantumTorus

variable {R : Type*} [CommRing R] [IsDomain R] {F F' E E' : Type*} [Fintype F] [Fintype F']
  (q : Rˣ) (side : F → Fin 3 → E) (side' : F' → Fin 3 → E') (σ : E ≃ E') (τ : F ≃ F')
  (r : F → Fin 3) (h : ∀ f k, side' (τ f) (k + r f) = σ (side f k))

/-- **A coordinate change of a re-indexing undoes the relabelling map.**  Let `θ` be an algebra
map from the square root fraction algebra of `side'` to that of `side` which sends the monomial
with a balanced exponent `k` to the monomial with exponent `k ∘ σ`.  Then the relabelling of
every balanced element `Q`, read as a fraction, lies in the square root fraction algebra of
`side'`, and `θ` sends it to `Q`. -/
theorem exists_coe_eq_toFractionField_relabel
    (θ : ↥(balancedFraction q side') →ₐ[R] ↥(balancedFraction q side))
    (hθ : ∀ k ∈ Surface.balancedExponents side', ∀ x : balancedFraction q side',
      (x : FractionField R q (Surface.edgeForm side')) =
          toFractionField q (Surface.edgeForm side') (monomial q side' k) →
        (θ x : FractionField R q (Surface.edgeForm side)) =
          toFractionField q (Surface.edgeForm side) (monomial q side (k ∘ σ)))
    {Q : ChekhovFock R q side} (hQ : Q ∈ balanced q side) :
    ∃ y : balancedFraction q side',
      (y : FractionField R q (Surface.edgeForm side')) =
          toFractionField q (Surface.edgeForm side') (relabel q side side' σ τ r h Q) ∧
        (θ y : FractionField R q (Surface.edgeForm side)) =
          toFractionField q (Surface.edgeForm side) Q := by
  refine Submodule.span_induction (p := fun Q _ => ∃ y : balancedFraction q side',
    (y : FractionField R q (Surface.edgeForm side')) =
        toFractionField q (Surface.edgeForm side') (relabel q side side' σ τ r h Q) ∧
      (θ y : FractionField R q (Surface.edgeForm side)) =
        toFractionField q (Surface.edgeForm side) Q) ?_ ?_ ?_ ?_ (mem_latticeSubalgebra.mp hQ)
  · rintro _ ⟨k, hk, rfl⟩
    have hk' : k ∘ σ.symm ∈ Surface.balancedExponents side' :=
      ((reindexExponentEquiv side side' σ τ r h).symm ⟨k, hk⟩).2
    refine ⟨⟨toFractionField q (Surface.edgeForm side') (monomial q side' (k ∘ σ.symm)),
      toFractionField_mem_balancedFraction q side' (monomial_mem_balanced q side' hk')⟩, ?_, ?_⟩
    · rw [← monomial_eq_e, relabel_monomial]
    · rw [hθ (k ∘ σ.symm) hk' _ rfl, ← monomial_eq_e]
      refine congrArg (fun l => toFractionField q (Surface.edgeForm side) (monomial q side l))
        (funext fun e => ?_)
      rw [Function.comp_apply, Function.comp_apply, Equiv.symm_apply_apply]
  · refine ⟨0, ?_, ?_⟩
    · rw [map_zero, map_zero]
      rfl
    · rw [map_zero, map_zero]
      rfl
  · rintro x y _ _ ⟨a, ha, ha'⟩ ⟨b, hb, hb'⟩
    refine ⟨a + b, ?_, ?_⟩
    · rw [map_add, map_add, ← ha, ← hb]
      rfl
    · rw [map_add, map_add, ← ha', ← hb']
      rfl
  · rintro c x _ ⟨a, ha, ha'⟩
    refine ⟨c • a, ?_, ?_⟩
    · rw [map_smul, map_smul, ← ha]
      rfl
    · rw [map_smul, map_smul, ← ha']
      rfl

end ChekhovFock

open Surface Surface.IdealTriangulation

variable {w : ℂˣ}
  {Tr : ∀ (S : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (F : Type v) (E : Type t) [Fintype F] (lam : Surface.IdealTriangulation S F E),
    lam.IsSmooth (𝓡∂ 2) o →
      ((CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ] ↥(ChekhovFock.balanced w lam.side))}
  {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {F : Type v} {E : Type t}
  [Fintype F] {lam lam' : Surface.IdealTriangulation S F E} {h : lam.IsSmooth (𝓡∂ 2) o}
  {h' : lam'.IsSmooth (𝓡∂ 2) o}
  {θ : ↥(ChekhovFock.balancedFraction w lam'.side) ≃ₐ[ℂ]
    ↥(ChekhovFock.balancedFraction w lam.side)}

/-- **The coordinate change of a re-indexing intertwines relabelled quantum traces.**  Let the
faces of the smooth ideal triangulation `lam'` be those of `lam` re-indexed through `τ`, with
their sides renumbered cyclically by `r` and their edges re-indexed through `σ`, and let `θ`
send the monomial with a balanced exponent `k` of `lam'` to the monomial with exponent `k ∘ σ`
of `lam`.  If the quantum trace of `lam'` is the relabelling of the quantum trace of `lam`,
then `θ` intertwines the two quantum traces. -/
theorem IsTraceIntertwiner.of_relabel (σ : E ≃ E) (τ : F ≃ F) (r : F → Fin 3)
    (hside : ∀ f k, lam'.side (τ f) (k + r f) = σ (lam.side f k))
    (hθ : ∀ k ∈ Surface.balancedExponents lam'.side,
      ∀ x : ChekhovFock.balancedFraction w lam'.side,
        (x : QuantumTorus.FractionField ℂ w (Surface.edgeForm lam'.side)) =
            QuantumTorus.toFractionField w (Surface.edgeForm lam'.side)
              (ChekhovFock.monomial w lam'.side k) →
          (θ x : QuantumTorus.FractionField ℂ w (Surface.edgeForm lam.side)) =
            QuantumTorus.toFractionField w (Surface.edgeForm lam.side)
              (ChekhovFock.monomial w lam.side (k ∘ σ)))
    (hrel : ∀ x : (CoarseStatedSkein o ℂ (w⁻¹ ^ 2))ᵐᵒᵖ,
      (Tr S o F E lam' h' x : ChekhovFock ℂ w lam'.side) =
        ChekhovFock.relabel w lam.side lam'.side σ τ r hside
          (Tr S o F E lam h x : ChekhovFock ℂ w lam.side)) :
    IsTraceIntertwiner Tr o lam lam' h h' θ := by
  intro x
  obtain ⟨y, hy, hy'⟩ := ChekhovFock.exists_coe_eq_toFractionField_relabel w lam.side lam'.side
    σ τ r hside (θ : ↥(ChekhovFock.balancedFraction w lam'.side) →ₐ[ℂ]
      ↥(ChekhovFock.balancedFraction w lam.side)) hθ (Tr S o F E lam h x).2
  refine ⟨y, ?_, hy'⟩
  rw [hrel x]
  exact hy

/-- **The coordinate change of a re-indexing intertwines quantum traces that are relabelled on
the stated tangles.**  In `Skein.IsTraceIntertwiner.of_relabel` it suffices that the quantum
trace of `lam'` is the relabelling of the quantum trace of `lam` on the skein of every stated
tangle of the surface. -/
theorem IsTraceIntertwiner.of_relabel_mk (σ : E ≃ E) (τ : F ≃ F) (r : F → Fin 3)
    (hside : ∀ f k, lam'.side (τ f) (k + r f) = σ (lam.side f k))
    (hθ : ∀ k ∈ Surface.balancedExponents lam'.side,
      ∀ x : ChekhovFock.balancedFraction w lam'.side,
        (x : QuantumTorus.FractionField ℂ w (Surface.edgeForm lam'.side)) =
            QuantumTorus.toFractionField w (Surface.edgeForm lam'.side)
              (ChekhovFock.monomial w lam'.side k) →
          (θ x : QuantumTorus.FractionField ℂ w (Surface.edgeForm lam.side)) =
            QuantumTorus.toFractionField w (Surface.edgeForm lam.side)
              (ChekhovFock.monomial w lam.side (k ∘ σ)))
    (hrel : ∀ K : StatedSurfaceTangle (𝓡∂ 2) S,
      (Tr S o F E lam' h' (op (CoarseStatedSkein.mk o ℂ (w⁻¹ ^ 2) K)) :
          ChekhovFock ℂ w lam'.side) =
        ChekhovFock.relabel w lam.side lam'.side σ τ r hside
          (Tr S o F E lam h (op (CoarseStatedSkein.mk o ℂ (w⁻¹ ^ 2) K)) :
            ChekhovFock ℂ w lam.side)) :
    IsTraceIntertwiner Tr o lam lam' h h' θ := by
  refine IsTraceIntertwiner.of_relabel σ τ r hside hθ fun x => ?_
  obtain ⟨y, rfl⟩ := op_surjective x
  refine TangleSkein.induction_on o ((𝓡∂ 2).boundary S) ℤˣ ℂ (w⁻¹ ^ 2) (p := fun y =>
    (Tr S o F E lam' h' (op y) : ChekhovFock ℂ w lam'.side) =
      ChekhovFock.relabel w lam.side lam'.side σ τ r hside
        (Tr S o F E lam h (op y) : ChekhovFock ℂ w lam.side)) y hrel ?_ ?_ ?_
  · rw [op_zero, map_zero, map_zero, Subalgebra.coe_zero, Subalgebra.coe_zero, map_zero]
  · intro a b ha hb
    rw [op_add, map_add, map_add, Subalgebra.coe_add, Subalgebra.coe_add, map_add, ha, hb]
  · intro c a ha
    rw [op_smul, map_smul, map_smul, Subalgebra.coe_smul, Subalgebra.coe_smul, map_smul, ha]

end Skein
