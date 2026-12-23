import Canon.ClassicalLanglands.BorelTorus
import Canon.MainEquivalence.OrbitLoop

/-!
# Dimensions of the Whittaker orbits

The Whittaker orbit of `t ^ κ` on the affine Grassmannian is an affine space.  For dominant `κ` its
dimension is that of the orbit of `1` plus the value of `κ` at the sum of the positive roots.

## Main results

* `HopfAlgebra.CellDatum.card_orbitIndex`: the dimension.
-/

noncomputable section

universe u

namespace HopfAlgebra.CellDatum

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {ι : Type*} [Finite ι] {D : CellDatum k H ι X (X →+ ℤ)}
  {b : D.P.Base} {P : BorelTorus k H X}

/-- **The dimension of the orbit of a dominant coweight.** -/
theorem card_orbitIndex (hev : ∀ x l, D.P.toLinearMap x l = l x)
    (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i}) {κ : X →+ ℤ} (hκ : P.IsDominant κ) :
    (Nat.card (D.OrbitIndex b b.height κ) : ℤ) =
      Nat.card (D.OrbitIndex b b.height (0 : X →+ ℤ)) + κ P.twoRho := by
  classical
  have := Fintype.ofFinite ι
  have h (i : {i // b.IsPos i}) : 0 ≤ D.P.root' i κ :=
    (hκ _ (hpos ▸ ⟨i, i.2, rfl⟩)).trans_eq (hev _ _).symm
  have h₂ : κ P.twoRho = ∑ i : {i // b.IsPos i}, D.P.root' i κ := by
    rw [BorelTorus.twoRho, hpos, finsum_mem_image D.P.root.injective.injOn,
      finsum_mem_eq_toFinset_sum, map_sum, Finset.sum_subtype _ fun _ => Set.mem_toFinset]
    exact Finset.sum_congr rfl fun i _ => (hev _ _).symm
  rw [Nat.card_sigma, Nat.card_sigma, h₂]
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := h i
  have := i.2
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin, map_zero]
  unfold RootPairing.Base.IsPos at this
  omega

end HopfAlgebra.CellDatum

end
