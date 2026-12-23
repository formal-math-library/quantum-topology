import Canon.Lemmas.Soergel.RightFreeTensor

/-!
# The Rouquier complexes are free on the right

The Bott–Samelson bimodule `B_i` over `R = k[x_1, …, x_n]` is free of rank two as a right
module, so the complexes `B_i → R(1)` and `R(-1) → B_i` of the two crossings are free as right
modules, and so is the Rouquier complex of every braid word, a tensor product of such complexes.

## Main results

* `Soergel.BimoduleComplex.RightFree.of_linearEquiv`: a complex isomorphic, by a bijection
  commuting with the right multiplications, to a complex that is free on the right is free on
  the right.
* `Soergel.BimoduleComplex.RightFree.cone`: the cone of a map between two complexes that are
  free on the right is free on the right.
* `Soergel.rightFree_soergel`: the bimodule `B_i` is free on the right.
* `Soergel.rightFree_positiveEH`, `Soergel.rightFree_negativeEH`: the complexes of the two
  crossings are free on the right.
* `Soergel.rightFree_rouquierEH`: the Rouquier complex of a braid word is free on the right.
-/

noncomputable section

namespace Soergel

variable {k : Type} [CommRing k] {n : ℕ}

namespace BimoduleComplex

/-- A complex whose underlying module is isomorphic to that of a complex that is free on the
right, by a bijection commuting with the right multiplications by the variables, is free on the
right. -/
theorem RightFree.of_linearEquiv {M N : BimoduleComplex k n} (f : M.carrier ≃ₗ[k] N.carrier)
    (hf : ∀ q x, f (M.xr q x) = N.xr q (f x)) (hN : N.RightFree) : M.RightFree := by
  obtain ⟨W, _, _, e, he⟩ := hN
  refine ⟨W, inferInstance, inferInstance, f.trans e, fun q x => ?_⟩
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, hf, he]

/-- The cone of a map between two complexes that are free on the right is free on the right. -/
theorem RightFree.cone {A B : BimoduleComplex k n} (hA : A.RightFree) (hB : B.RightFree)
    (f : A.carrier →ₗ[k] B.carrier) (hf : A.IsHom B 1 f) (hd : B.d ∘ₗ f + f ∘ₗ A.d = 0) :
    (cone A B f hf hd).RightFree := by
  obtain ⟨W, _, _, e, he⟩ := hA
  obtain ⟨W', _, _, e', he'⟩ := hB
  refine ⟨W × W', inferInstance, inferInstance,
    (e.prodCongr e').trans (finsuppPairEquiv k (Fin n →₀ ℕ) W W'), fun q x => ?_⟩
  obtain ⟨x₁, x₂⟩ := x
  show finsuppPairEquiv k (Fin n →₀ ℕ) W W' (e (A.xr q x₁), e' (B.xr q x₂)) =
    Finsupp.mapDomain _ (finsuppPairEquiv k (Fin n →₀ ℕ) W W' (e x₁, e' x₂))
  rw [he, he']
  exact finsuppPairEquiv_mapDomain _ _ _

end BimoduleComplex

open BimoduleComplex

/-- The Bott–Samelson bimodule `B_i` is free as a right module. -/
theorem rightFree_soergel (i : Fin (n - 1)) : (soergel k n i).RightFree := by
  refine RightFree.of_linearEquiv
    ((rightUnitEquiv (soergel k n i)).trans (soergelTensorEquiv i (regular k n)).symm)
    (fun q x => ?_) (RightFree.regular.Bfun (lo n i) (hi n i))
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply]
  exact ((IsBimodHom.symm _ (soergelTensorEquiv_isBimodHom i (regular k n))).xr q _).symm ▸
    congrArg _ ((rightUnitEquiv_isBimodHom (soergel k n i)).xr q x)

/-- The complex `B_i → R(1)` of a positive crossing is free as a right module. -/
theorem rightFree_positiveEH (i : Fin (n - 1)) : (positiveEH k n i).RightFree :=
  (rightFree_soergel i).cone (RightFree.regular.shift (-1) 1) _ _ _

/-- The complex `R(-1) → B_i` of a negative crossing is free as a right module. -/
theorem rightFree_negativeEH (i : Fin (n - 1)) : (negativeEH k n i).RightFree :=
  (RightFree.regular.shift 1 (-1)).cone (rightFree_soergel i) _ _ _

/-- The Rouquier complex of a braid word is free as a right module. -/
theorem rightFree_rouquierEH (w : List (Fin (n - 1) × Bool)) : (rouquierEH k n w).RightFree := by
  induction w with
  | nil => exact RightFree.regular
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    cases b
    · exact (rightFree_negativeEH i).tensor ih
    · exact (rightFree_positiveEH i).tensor ih

end Soergel
