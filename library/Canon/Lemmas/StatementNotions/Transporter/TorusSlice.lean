/-
The map from the Lie algebra of a torus to the Kostant slice.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Characters.CartanRing
import Canon.Lemmas.StatementNotions.Transporter.SliceSpace

/-!
# The Lie algebra of a torus over the Kostant slice

Let `(h, e, f)` be a principal `sl₂`-triple for a torus `T` of a connected semisimple group with a
root decomposition.  Each `x` in `Lie T` has the invariants of one point `e + τ x` of the Kostant
slice.  The map `τ` is polynomial and invariant under the Weyl group, its image is dense, and `x` is
conjugate to `e + τ x` if no root vanishes at `x`.

## Main results

* `StatementNotions.exists_torusSlice`: the map `τ`.
-/

noncomputable section

open HopfAlgebra LieAlgebra Module RootPairing WithConv

universe u

namespace StatementNotions

open FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [IsKilling k (PointDerivation k H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {φ : H →ₐc[k] AddMonoidAlgebra k X} {ι Y : Type*} [AddCommGroup Y] [Finite ι]
  {R : RootDatum ι X Y} [R.IsReduced] {F : RootDecomposition φ R} {b : R.Base}
  {y : PointDerivation k (AddMonoidAlgebra k X)} {e f : PointDerivation k H}

/-- **The Lie algebra of a torus over the Kostant slice.** -/
theorem exists_torusSlice (hF : IsPrincipalFrame F b y e)
    (t : IsSl2Triple (PointDerivation.map φ y) e f)
    (he : finrank k (LinearMap.ker (ad k (PointDerivation k H) e)) = rank k (PointDerivation k H)) :
    ∃ τ : PointDerivation k (AddMonoidAlgebra k X) → SliceSpace f, IsPolynomialMap k τ ∧
      (∀ P ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions, ∀ x,
        P (e + τ x) = P (PointDerivation.map φ x)) ∧
      (∀ w ∈ torusWeylGroup φ, ∀ x, τ (w x) = τ x) ∧
      (∀ p ∈ polynomialFunctions k (SliceSpace f), (∀ x, p (τ x) = 0) → p = 0) ∧
      ∀ x, (∀ i, characterDifferential (R.root i) x ≠ 0) →
        ∃ g, lieAdjointRepresentation k H g (PointDerivation.map φ x) = e + τ x := by
  obtain ⟨σ, hσp, hσ⟩ := exists_retraction hF.iSup_weightPiece_eq_top t
    (hasExponentials_adjointRepresentation (k := k) (H := H))
  have hmem : ∀ x, PointDerivation.map φ x ∈
      lowerPart (k := k) (halfNeutral k (PointDerivation.map φ y)) 0 := fun x ↦
    weightPiece_le_lowerPart _ le_rfl (IsPrincipalFrame.map_mem_weightPiece_zero x)
  have hτ (x) : ∀ P ∈ (lieAdjointRepresentation k H).polynomialInvariantFunctions,
      P (e + σ (PointDerivation.map φ x)) = P (PointDerivation.map φ x) := fun P hP ↦ by
    obtain ⟨-, g, -, hg⟩ := hσ _ (hmem x)
    rw [← hF.apply_e_add_map t (hasExponentials_adjointRepresentation (k := k) (H := H)) hP, ← hg]
    exact hP.2 g _
  refine ⟨fun x ↦ ⟨σ (PointDerivation.map φ x), (hσ _ (hmem x)).1⟩, fun l ↦ ?_,
    fun P hP x ↦ hτ x P hP, fun w hw x ↦ ?_, fun p hp h0 ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨l', hl'⟩ := l.exists_extend
    convert (hσp.comp (isPolynomialMap_linear (PointDerivation.map φ).toLinearMap)) l' using 1
    exact funext fun x ↦ (LinearMap.congr_fun hl' _).symm
  · refine Subtype.ext ((existsUnique_slice t he (PointDerivation.map φ (w x))).unique
      ⟨(hσ _ (hmem _)).1, hτ _⟩ ⟨(hσ _ (hmem _)).1, fun P hP ↦ ?_⟩)
    rw [hτ x P hP, polynomialInvariantFunctions_map_apply_torusWeylGroup hP hw]
  · obtain ⟨π, hπ⟩ := (LinearMap.ker (ad k (PointDerivation k H) f)).subtype
      |>.exists_leftInverse_of_injective (Submodule.ker_subtype _)
    obtain ⟨P, ⟨hP, hPq⟩, -⟩ := existsUnique_invariant t he ((isPolynomialMap_linear π).comp_mem hp)
    have hp' (v : SliceSpace f) : p v = P (e + v) :=
      (congrArg p (LinearMap.congr_fun hπ v)).symm.trans (hPq v v.2).symm
    obtain ⟨E, hE, -⟩ := F.exists_restrictionEquiv
    have hP0 : (⟨P, hP⟩ : (lieAdjointRepresentation k H).polynomialInvariantFunctions) = 0 :=
      E.injective (Subtype.ext (funext fun x ↦ by
        rw [hE, map_zero]
        exact (hτ x P hP).symm.trans ((hp' _).symm.trans (h0 x))))
    exact funext fun v ↦ (hp' v).trans (congrFun (congrArg Subtype.val hP0) _)
  · obtain ⟨-, g, -, hg⟩ := hσ _ (hmem x)
    obtain ⟨g', hg'⟩ := hF.exists_map_add_eq (hasExponentials_adjointRepresentation (k := k)
      (H := H)) hx (weightPiece_le_lowerPart _ le_rfl (f_mem_weightPiece t.symm))
    refine ⟨g * g'⁻¹, ?_⟩
    rw [map_mul, Module.End.mul_apply]
    refine Eq.trans (congrArg _ ?_) hg
    conv_lhs => rw [← hg']
    rw [Representation.inv_self_apply, add_comm]

end StatementNotions
