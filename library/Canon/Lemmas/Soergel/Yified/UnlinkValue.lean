import Canon.Soergel.YifiedHomology

/-!
# The y-ified homology of the unlink

The polynomial ring, with the zero twisted action of the identity, is the complex of the trivial
braid. Both differentials vanish on it, so its Hochschild cohomology is the module of Koszul
cochains and its y-ified homology is this module with the variables `y` adjoined, `x` acting on the
coefficients, `y` by multiplication and `θ` by the exterior generators. So the y-ified homology of
the unlink is `k[x, y, θ]`.
-/

open scoped TensorProduct

noncomputable section

namespace Soergel

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The Koszul differential vanishes on the polynomial ring. -/
theorem koszulOn_regular_eq_zero (S : Finset (Fin n)) : (regular k n).koszulOn S = 0 := by
  rw [koszulOn]
  exact Finset.sum_eq_zero fun i _ => by
    rw [show (regular k n).theta i = 0 from sub_self _, map_zero, zero_mul]

/-- The Hochschild cohomology of the polynomial ring is the module of Koszul cochains, with `x`
acting componentwise and the exterior generators by exterior multiplication. -/
theorem exists_hochschildTotalEquiv_regular (S : Finset (Fin n)) :
    ∃ e : (regular k n).HochschildTotal S ≃ₗ[k] (regular k n).KoszulCochains S,
      ∀ (i : Fin n) (z : (regular k n).HochschildTotal S),
        e (TwistedAction.hochschildX (regular k n) S i z) =
            (regular k n).componentwise S ((regular k n).xl i) (e z) ∧
          e ((regular k n).hochschildWedge S i z) = (regular k n).exteriorMul S i (e z) := by
  have hq : ((regular k n).koszulBoundaries S).submoduleOf
      (LinearMap.ker ((regular k n).koszulOn S)) = ⊥ := by
    rw [koszulBoundaries, koszulOn_regular_eq_zero, LinearMap.range_zero, Submodule.submoduleOf,
      Submodule.comap_bot, Submodule.ker_subtype]
  have hk : LinearMap.ker ((regular k n).koszulOn S) = ⊤ := by
    rw [koszulOn_regular_eq_zero, LinearMap.ker_zero]
  refine ⟨(Submodule.quotEquivOfEqBot _ hq).trans (LinearEquiv.ofTop _ hk), fun i z => ?_⟩
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  exact ⟨rfl, rfl⟩

namespace TwistedAction

/-- The y-ified differential of the trivial braid vanishes. -/
theorem yifiedDifferential_regular_eq_zero : (regular k n).yifiedDifferential = 0 := by
  change (regular k n).yifiedD = 0
  have hd : (Soergel.regular k n).hochschildDifferential Finset.univ = 0 := by
    rw [hochschildDifferential]
    convert map_zero ((Soergel.regular k n).hochschildEnd Finset.univ)
    exact Subtype.ext rfl
  have hξ : ∀ i, (regular k n).hochschildXi Finset.univ i = 0 := fun i => by
    rw [hochschildXi]
    convert map_zero ((Soergel.regular k n).hochschildEnd Finset.univ)
    rfl
  rw [yifiedD, extensionDifferential, hd, map_zero, zero_add]
  exact Finset.sum_eq_zero fun i _ => by rw [hξ, map_zero, mul_zero]

/-- The y-ified homology of the unlink of `n` circles is free on the monomials in `y` over the
Koszul cochains of the polynomial ring in `x`, that is `k[x, y, θ]`: `x` acts on the coefficients,
`y` by multiplication and `θ` by exterior multiplication. -/
theorem exists_yifiedHomologyEquiv_regular :
    ∃ e : (regular k n).YifiedHomology ≃ₗ[k]
        MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm (Fin n)))) k ⊗[k]
          (Soergel.regular k n).KoszulCochains Finset.univ,
      ∀ (i : Fin n) (c : Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm (Fin n))))
          (z : (regular k n).YifiedHomology),
        e ((regular k n).xAct i z) = scalarEnd _
            ((Soergel.regular k n).componentwise Finset.univ ((Soergel.regular k n).xl i)) (e z) ∧
          e ((regular k n).yAct c z) = coeffMulX _ c (e z) ∧
          e ((regular k n).thetaAct i z) =
            scalarEnd _ ((Soergel.regular k n).exteriorMul Finset.univ i) (e z) := by
  obtain ⟨f, hf⟩ := exists_hochschildTotalEquiv_regular (k := k) (n := n) Finset.univ
  set T := regular k n
  have hq : T.yifiedBoundaries.submoduleOf (LinearMap.ker T.yifiedDifferential) = ⊥ := by
    rw [yifiedBoundaries, yifiedDifferential_regular_eq_zero, LinearMap.range_zero,
      Submodule.submoduleOf, Submodule.comap_bot, Submodule.ker_subtype]
  have hk : LinearMap.ker T.yifiedDifferential = ⊤ := by
    rw [yifiedDifferential_regular_eq_zero, LinearMap.ker_zero]
  refine ⟨(Submodule.quotEquivOfEqBot _ hq).trans
    ((LinearEquiv.ofTop _ hk).trans (f.lTensor _)), fun i c z => ?_⟩
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have h : ∀ (g : Module.End k ((Soergel.regular k n).HochschildTotal Finset.univ))
      (g' : Module.End k ((Soergel.regular k n).KoszulCochains Finset.univ)),
      (∀ w, f (g w) = g' (f w)) →
        ∀ t : MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm (Fin n)))) k ⊗[k]
          (Soergel.regular k n).HochschildTotal Finset.univ,
          f.lTensor _ (scalarEnd _ g t) = scalarEnd _ g' (f.lTensor _ t) := fun g g' hg t =>
    t.induction_on (by simp) (fun p w => by simp [scalarEnd_tmul, hg])
      (fun a b ha hb => by simp [ha, hb])
  have hy : ∀ t : MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm (Fin n)))) k
        ⊗[k] (Soergel.regular k n).HochschildTotal Finset.univ,
      f.lTensor _ (coeffMulX _ c t) = coeffMulX _ c (f.lTensor _ t) := fun t =>
    t.induction_on (by simp) (fun p w => by simp [coeffMulX, coeffEnd_tmul])
      (fun a b ha hb => by simp [ha, hb])
  exact ⟨h _ _ (fun w => (hf i w).1) v.1, hy v.1, h _ _ (fun w => (hf i w).2) v.1⟩

end TwistedAction

end Soergel
