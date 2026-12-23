import Canon.Lemmas.ClassicalLanglands.LocalFrame.Slice
import Canon.Lemmas.MainEquivalence.Coefficients.ExponentialTwist
import Canon.Lemmas.MainEquivalence.Frame.WeightedCoordinates

/-!
# Coordinates on coordinate subspaces

The functions on a coordinate subspace of a smooth affine scheme with coordinates have the other
coordinates as coordinates. With weighted coordinates, the twist by the exponential of the character
turns the derivations of the subspace into the operators of the coordinates of positive weight.

## Main results

* `DerivedGeometry.CoordinateSystem.exists_of_surjective`: the coordinates.
* `DerivedGeometry.CoordinateSystem.expTwist_op_apply`: the twisted derivations.
-/

noncomputable section

universe u

namespace DerivedGeometry.CoordinateSystem

section Subspace

variable {k R A : Type u} [Field k] [CommRing R] [Algebra k R] [CommRing A] [Algebra k A]

/-- **Coordinates on a coordinate subspace.** -/
theorem exists_of_surjective {n m p : ℕ} (c : CoordinateSystem k R (Fin n)) {x : Fin n → R}
    (hx : ∀ i j, c.deriv i (x j) = if i = j then 1 else 0) (σ : Fin (p + m) ≃ Fin n)
    {g : R →ₐ[k] A} (hg : Function.Surjective g)
    (hker : RingHom.ker g.toRingHom = Ideal.span (Set.range fun i => x (σ (Fin.castAdd m i)))) :
    ∃ c' : CoordinateSystem k A (Fin m), ∀ j r,
      c'.deriv j (g r) = g (c.deriv (σ (Fin.natAdd p j)) r) := by
  let c₁ : CoordinateSystem k R (Fin n) :=
    { coord := x
      basis := c.basis
      basis_apply := fun i => c.basis.repr.injective (Finsupp.ext fun j => by
        rw [← deriv_apply, hx, Module.Basis.repr_self, Finsupp.single_apply]
        exact if_congr eq_comm rfl rfl) }
  let e := (σ.symm.trans finSumFinEquiv.symm).trans (Equiv.sumComm (Fin p) (Fin m))
  let c₂ := c₁.reindex e
  have hI : c₂.subspaceIdeal = RingHom.ker g.toRingHom := by
    rw [hker, subspaceIdeal]
    rfl
  let i : (R ⧸ c₂.subspaceIdeal) ≃ₐ[k] A := (Ideal.quotientEquivAlgOfEq k hI).trans
    (Ideal.quotientKerAlgEquivOfSurjective (f := g) hg)
  let _ : Algebra (R ⧸ c₂.subspaceIdeal) A := i.toAlgHom.toAlgebra
  have : IsScalarTower k (R ⧸ c₂.subspaceIdeal) A := .of_algebraMap_eq fun a => (i.commutes a).symm
  have : IsLocalization (⊥ : Submonoid (R ⧸ c₂.subspaceIdeal)) (R ⧸ c₂.subspaceIdeal) :=
    IsLocalization.self bot_le
  have : IsLocalization (⊥ : Submonoid (R ⧸ c₂.subspaceIdeal)) A :=
    IsLocalization.isLocalization_of_algEquiv (⊥ : Submonoid (R ⧸ c₂.subspaceIdeal))
      ({ i with commutes' := fun _ => rfl } : (R ⧸ c₂.subspaceIdeal) ≃ₐ[R ⧸ c₂.subspaceIdeal] A)
  refine ⟨c₂.quotient.localization ⊥ A, fun j r => ?_⟩
  refine (c₂.quotient.deriv_localization ⊥ A j (Ideal.Quotient.mk _ r)).trans ?_
  rw [deriv_quotient_mk, deriv_reindex]
  rfl

end Subspace

variable {k : Type u} [Field k] [CharZero k]
  {R A : Type u} [CommRing R] [Algebra k R] [CommRing A] [Algebra k A]
  {n : ℕ} {c : CoordinateSystem k R (Fin n)}
  (W : c.differentialFrame.WeightedCoordinates k)

/-- **The twisted derivations of a coordinate subspace** are the operators of the coordinates of
positive weight. -/
theorem expTwist_op_apply {g : R →ₐ[k] A} {m : ℕ} {c' : CoordinateSystem k A (Fin m)}
    {s : Fin m → Fin n} (hs : ∀ i, 0 < W.weight (s i))
    (hc : ∀ i r, c'.deriv i (g r) = g (c.deriv (s i) r)) (i : Fin m) (r : R) :
    (expTwist (-∑ j, W.value j • g (W.coord j)) (c'.differentialFrame.op i)).1 (g r) =
      g ((W.operator (s i)).1 r) := by
  have h₁ : c'.deriv i (-∑ j, W.value j • g (W.coord j)) = -algebraMap k A (W.value (s i)) := by
    have h (j : Fin n) : W.value j • g (c.deriv (s i) (W.coord j)) =
        if s i = j then algebraMap k A (W.value j) else 0 := by
      rw [show c.deriv (s i) (W.coord j) = if s i = j then 1 else 0 from W.der_coord _ _]
      split_ifs <;> simp [Algebra.algebraMap_eq_smul_one]
    simp [hc, h]
  rw [expTwist_derivation _ (D := c'.deriv i) fun a => rfl, h₁, W.operator_of_pos (hs i)]
  change c'.deriv i (g r) + -algebraMap k A (W.value (s i)) * g r =
    g (c.deriv (s i) r - W.value (s i) • r)
  rw [hc, map_sub, map_smul, Algebra.smul_def]
  ring

end DerivedGeometry.CoordinateSystem

end
