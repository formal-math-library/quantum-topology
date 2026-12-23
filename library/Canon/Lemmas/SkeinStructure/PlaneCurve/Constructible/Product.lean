/-
The Euler characteristic of a product with a compact algebraic set.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Algebraic
import Canon.Lemmas.SkeinStructure.PlaneCurve.EulerProduct

/-!
# Products with compact algebraic sets in coordinates

For a compact algebraic set `K` of `σ → ℝ` and a compact neighbourhood retract `L` the Euler
characteristic of `K × L` is the product of those of `K` and `L`.

## Main results

* `SkeinStructure.Constructible.eulerCharacteristic_prod`.
-/

open Set Topology MvPolynomial AlgebraicTopology RealAlgebraic

namespace SkeinStructure.Constructible

variable {σ : Type} [Fintype σ]

/-- **Products.**  `χ(K × L) = χ(K) χ(L)` for a compact algebraic set `K` and a compact
neighbourhood retract `L`. -/
theorem eulerCharacteristic_prod {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {K : Set (σ → ℝ)} (hK : IsAlgebraic K) (hc : IsCompact K)
    {L : Set F} (hL : IsCompact L) (hrL : IsNbhdRetract L) :
    eulerCharacteristic ↥(K ×ˢ L) = eulerCharacteristic K * eulerCharacteristic L := by
  obtain ⟨p, rfl⟩ := hK
  let e : (σ → ℝ) ≃ₜ (Fin (Fintype.card σ) → ℝ) :=
    Homeomorph.piCongrLeft (Y := fun _ => ℝ) (Fintype.equivFin σ)
  have he : ∀ y, eval y (rename (Fintype.equivFin σ) p) = eval (e.symm y) p := fun y => by
    rw [eval_rename]
    rfl
  have hZ : e '' {x | eval x p = 0} =
      {y | ∀ q ∈ ({rename (Fintype.equivFin σ) p} : Finset _), eval y q = 0} := by
    ext y
    simp [e.image_eq_preimage_symm, he]
  have h := PlaneCurve.eulerCharacteristic_prod_zeroSet hL hrL _ (hZ ▸ hc.image e.continuous)
  rw [← hZ] at h
  rw [eulerCharacteristic_eq_of_homotopyEquiv (((((Homeomorph.Set.prod _ L).trans
      ((e.image _).prodCongr (Homeomorph.refl L))).trans (Homeomorph.prodComm _ _)).trans
      (Homeomorph.Set.prod L _).symm).toHomotopyEquiv), h,
    eulerCharacteristic_eq_of_homotopyEquiv (e.image {x | eval x p = 0}).toHomotopyEquiv]
  ring

end SkeinStructure.Constructible
