import Canon.Other.Proofs.DiagramAlgebra.CategorifiedQuantumGroup.Relations
import Canon.Other.Proofs.DiagramAlgebra.PresentedTwoCategory.Congruence

/-!
# Cyclic parameters

Parameters are cyclic if all scalars `t i j` are one, as for those of Khovanov and Lauda. Then the
rotated crossings equal the downward crossing and the mixed composites equal the identity.
-/

noncomputable section

namespace Canon

variable {I k : Type*} [CommRing k] {D : CartanDatum I}

namespace KLRParameters

/-- All scalars `t i j` are one. -/
class IsCyclic (P : KLRParameters D k) : Prop where
  t_eq : ∀ i j, P.t i j = 1

instance : (khovanovLauda D k).IsCyclic := ⟨fun i j => by
  unfold t
  split_ifs with h
  · refine Units.ext ?_
    rw [IsUnit.unit_spec, Units.val_one]
    by_cases ha : D.a i j = 0
    · simp [khovanovLauda, h, ha]
    · have h0 : (-D.a i j).toNat ≠ 0 := by have := D.a_nonpos h; omega
      have h1 : Finsupp.single (1 : Fin 2) (-D.a j i).toNat ≠
          Finsupp.single 0 (-D.a i j).toNat := fun he => h0 (by
        simpa using (DFunLike.congr_fun he 0).symm)
      simp [khovanovLauda, h, ha, MvPolynomial.coeff_X_pow, h1]
  · rfl⟩

@[simp] lemma t_eq_one (P : KLRParameters D k) [P.IsCyclic] (i j : I) : P.t i j = 1 :=
  IsCyclic.t_eq i j

end KLRParameters

end Canon
