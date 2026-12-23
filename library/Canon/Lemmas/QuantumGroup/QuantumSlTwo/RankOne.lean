/-
The quantum group of `sl₂` as the quantum group of type `A₁`.
-/
import Canon.Lemmas.QuantumGroup.QuantumSlTwo.Presentation
import Canon.Lemmas.QuantumGroup.RootLatticeGenerators

/-!
# The quantum group of `sl₂` is the quantum group of type `A₁`

* `QuantumGroup.QuantumSlTwo.exists_algEquiv_rankOne`: the algebra with the generators `E`, `F`,
  `K` and `K⁻¹` is the quantized enveloping algebra of type `A₁` with torus the root lattice.
-/

namespace QuantumGroup.QuantumSlTwo

variable {k : Type*} [Field k] (q : kˣ)

/-- **The quantum group of `sl₂` is the quantum group of type `A₁`**: it is isomorphic to the
quantized enveloping algebra of the Cartan datum `A₁`, with torus the root lattice, by an
isomorphism that matches the generators. -/
theorem exists_algEquiv_rankOne :
    ∃ e : QuantumSlTwo q ≃ₐ[k] Uq k q (RootDatum.rootLattice (CartanDatum.typeA 1)),
      e (E q) = Uq.E k q _ 0 ∧ e (F q) = Uq.F k q _ 0 ∧
        e (K q) = Uq.K k q _ (Finsupp.single 0 1) ∧
        e (Kinv q) = Uq.K k q _ (-Finsupp.single 0 1) := by
  let f : QuantumSlTwo q →ₐ[k] Uq k q (RootDatum.rootLattice (CartanDatum.typeA 1)) :=
    lift q (Uq.E _ _ _ 0) (Uq.F _ _ _ 0) _ _ (Uq.K_mul_K_neg _) (Uq.K_neg_mul_K _)
      ((Uq.slTwo_K_mul_E_mul_K_neg q).trans (by rw [Units.val_pow_eq_pow_val]))
      ((Uq.slTwo_K_mul_F_mul_K_neg q).trans (by
        rw [← zpow_ofNat, ← zpow_neg, Units.val_zpow_eq_zpow_val]))
      ((Uq.slTwo_E_mul_F_sub q).trans (by rw [Units.val_inv_eq_inv_val]))
  let g : Uq k q (RootDatum.rootLattice (CartanDatum.typeA 1)) →ₐ[k] QuantumSlTwo q :=
    Uq.liftRootLattice (fun _ => E q) (fun _ => F q)
      (fun _ => ⟨K q, Kinv q, K_mul_Kinv q, Kinv_mul_K q⟩) (fun _ _ => rfl)
      (fun i j => by
        rw [Uq.slTwo_cartan, Uq.slTwo_d, pow_one]
        exact K_mul_E_mul_Kinv q)
      (fun i j => by
        rw [Uq.slTwo_cartan, Uq.slTwo_d, pow_one, Units.val_zpow_eq_zpow_val]
        exact K_mul_F_mul_Kinv q)
      (fun i => by
        rw [Uq.slTwo_d, pow_one, Units.val_inv_eq_inv_val]
        exact E_mul_F_sub_F_mul_E q)
      (fun i j h => absurd (Subsingleton.elim i j) h)
      (fun i j h => absurd (Subsingleton.elim i j) h)
      (fun i j h => absurd (Subsingleton.elim i j) h)
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_, lift_E .., lift_F .., lift_K .., lift_Kinv ..⟩
  · apply Uq.hom_ext_rootLattice <;> intro i <;> obtain rfl : i = 0 := Subsingleton.elim _ _ <;>
      simp [f, g]
  · apply algHom_ext <;> simp [f, g]

end QuantumGroup.QuantumSlTwo
