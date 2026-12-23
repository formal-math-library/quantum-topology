/-
The integrable highest weight modules of the two parts of the library.
-/
import Canon.Bridge.Proofs.QuantumGroup.Generic
import Canon.Bridge.Proofs.QuantumGroup.HighestWeight
import Canon.Lemmas.QuantumGroup.IntegrableWeightLattice
import Canon.Lemmas.QuantumGroup.RootLatticePresentation

/-!
# The integrable highest weight modules of the two parts of the library

`Canon.QuantumGroup.HighestWeightModule` is the quotient of the quantum group of the root lattice
by the left ideal that kills a vector of weight `n`, and `QuantumGroup.IntegrableModule` is a
quotient of the negative part with operators for the generators. For a dominant weight `lam` of a
weight lattice, and `n i = ⟨h_i, lam⟩`, they are isomorphic modules.

## Main results

* `Published3.Links.HighestWeightModule.exists_equiv`: the isomorphism, which respects the action
  of the quantum group and the highest weight vectors.
* `Published3.Links.HighestWeightModule.equiv_unique`: there is only one such isomorphism.
-/

namespace Published3.Links.HighestWeightModule

open QuantumGroup IntegrableModule

variable {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P] (W : WeightLattice C P)
  (lam : P) (hlam : W.IsDominant lam)

/-- The module `V(lam)` of a weight lattice is the quotient of the quantum group of the root
lattice by the left ideal for the numbers `⟨h_i, lam⟩`: an isomorphism carries highest weight
vector to highest weight vector and respects the action of the quantum group. -/
theorem exists_equiv :
    ∃ e : Canon.QuantumGroup.HighestWeightModule C.toOther (fun i => (W.coroot i lam).toNat)
        ≃ₗ[RatFunc ℚ] IntegrableModule W lam hlam,
      e (Canon.QuantumGroup.highestWeightVector C.toOther _) = vector W lam hlam ∧
        ∀ (u : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) v,
          e (Uq.genericEquiv C u • v) = u • e v := by
  let e : Canon.QuantumGroup.HighestWeightModule C.toOther (fun i => (W.coroot i lam).toNat)
      ≃ₗ[RatFunc ℚ] IntegrableModule W lam hlam := RootForm.ofOther C (labels W lam)
  have hE (i : I) (v) : e ((Canon.QuantumGroup.E i : Canon.GenericQuantumGroup C.toOther) • v) =
      Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i • e v :=
    (RootForm.ofOther_E_smul C (labels W lam) i v).trans
      (DFunLike.congr_fun (rep_E C (labels W lam) (RootDatum.rootLattice C)
        (RootForm.rootWeight_root C (labels W lam)) i) _).symm
  have hF (i : I) (v) : e ((Canon.QuantumGroup.F i : Canon.GenericQuantumGroup C.toOther) • v) =
      Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i • e v :=
    (RootForm.ofOther_F_smul C (labels W lam) i v).trans
      (DFunLike.congr_fun (rep_F C (labels W lam) (RootDatum.rootLattice C)
        (RootForm.rootWeight_root C (labels W lam)) i) _).symm
  have hK (i : I) (v) : e ((Canon.QuantumGroup.K (Finsupp.single i 1) :
        Canon.GenericQuantumGroup C.toOther) • v) =
      Uq.K (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) (Finsupp.single i 1) • e v :=
    (RootForm.ofOther_K_smul C (labels W lam) i v).trans
      (DFunLike.congr_fun (rep_K_root C (labels W lam) (RootDatum.rootLattice C)
        (RootForm.rootWeight_root C (labels W lam)) i) _).symm
  refine ⟨e, RootForm.ofOther_vector C (labels W lam), fun u v => ?_⟩
  let φ : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) →ₐ[RatFunc ℚ]
      Module.End (RatFunc ℚ) (IntegrableModule W lam hlam) :=
    (e.conjAlgEquiv (RatFunc ℚ)).toAlgHom.comp
      ((Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) _).comp (Uq.genericEquiv C).toAlgHom)
  have hφ (u) (x : IntegrableModule W lam hlam) : φ u x = e (Uq.genericEquiv C u • e.symm x) := rfl
  have h : φ = Algebra.lsmul (RatFunc ℚ) (RatFunc ℚ) (IntegrableModule W lam hlam) := by
    refine Uq.hom_ext_rootLattice (fun i => LinearMap.ext fun x => ?_)
      (fun i => LinearMap.ext fun x => ?_) fun i => LinearMap.ext fun x => ?_
    · rw [hφ, Uq.genericEquiv_E, hE, e.apply_symm_apply, Algebra.lsmul_coe]
    · rw [hφ, Uq.genericEquiv_F, hF, e.apply_symm_apply, Algebra.lsmul_coe]
    · rw [hφ, Uq.genericEquiv_K, hK, e.apply_symm_apply, Algebra.lsmul_coe]
  have h2 := hφ u (e v)
  rwa [e.symm_apply_apply, h, Algebra.lsmul_coe, eq_comm] at h2

/-- The isomorphism is determined by its properties. -/
theorem equiv_unique
    {e e' : Canon.QuantumGroup.HighestWeightModule C.toOther (fun i => (W.coroot i lam).toNat)
        ≃ₗ[RatFunc ℚ] IntegrableModule W lam hlam}
    (he : e (Canon.QuantumGroup.highestWeightVector C.toOther _) =
      e' (Canon.QuantumGroup.highestWeightVector C.toOther _))
    (hs : ∀ (u : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) v,
      e (Uq.genericEquiv C u • v) = u • e v)
    (hs' : ∀ (u : Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) v,
      e' (Uq.genericEquiv C u • v) = u • e' v) : e = e' := by
  refine LinearEquiv.ext fun v => ?_
  obtain ⟨u, rfl⟩ := Canon.QuantumGroup.HighestWeightModule.mk_surjective v
  obtain ⟨u, rfl⟩ := (Uq.genericEquiv C).surjective u
  rw [Canon.QuantumGroup.HighestWeightModule.mk_eq_smul, hs, hs', he]

end Published3.Links.HighestWeightModule
