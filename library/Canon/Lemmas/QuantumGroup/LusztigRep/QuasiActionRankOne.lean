/-
The action of the quasi-R-matrix on `Rep_q^fd(G)` in rank one.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiAction
import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiRRankOne

/-!
# The quasi-R-matrix on `Rep_q^fd(G)` in rank one

* `FreeLusztigRep.finsum_flipAction_eq_sum`: in rank one the sum of the components of the
  quasi-R-matrix acting on `X ⊗ Y` is `∑ n, c_n • E^(n) ⊗ F^(n)`, with
  `c_n = (-1) ^ n v ^ (-n (n - 1) / 2) (v - v⁻¹) ⋯ (v ^ n - v ^ (-n))`, `v = q ^ d`.
* `FreeLusztigRep.finsum_flipAction_eq_comm_quasiR`: it is the product formula
  `LusztigRep.quasiR` of the exchanged factors.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace QuantumGroup

variable {I : Type*} [Fintype I] [Unique I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

namespace FreeLusztigRep

open LusztigRep (flipAction)

variable (X Y : FreeLusztigRep G k q)
  {Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice G.cartan) k q ⊗[k]
    RestrictedUq (RootDatum.rootLattice G.cartan) k q}
  (hΘ : RestrictedUq.IsQuasiRMatrix G.cartan k q Θ)

include hΘ

/-- The component of degree `n α` acts as `c_n • E^(n) ⊗ F^(n)`, and the components of negative
degree act by zero. -/
theorem finsum_flipAction_eq_sum :
    ∑ᶠ ν, flipAction X.obj Y.obj (Θ ν) = ∑ᶠ n : ℕ, quasiRTermCoeff (q ^ G.cartan.d default) n •
      TensorProduct.map (X.obj.ρ (RestrictedUq.E G.latticeDatum k q default n))
        (Y.obj.ρ (RestrictedUq.F G.latticeDatum k q default n)) := by
  classical
  have hfin := hasFiniteSupport_flipAction X Y hΘ
  have he : Θ = RestrictedUq.rankOneFamily G.cartan k q :=
    hΘ.eq G.isFiniteType (RestrictedUq.isQuasiRMatrix_rankOneFamily G.cartan k q)
  have hinj : Function.Injective fun n : ℕ => Finsupp.single (default : I) (n : ℤ) :=
    (Finsupp.single_injective _).comp Int.ofNat_injective
  have hval : ∀ n : ℕ, flipAction X.obj Y.obj (Θ (Finsupp.single (default : I) (n : ℤ))) =
      quasiRTermCoeff (q ^ G.cartan.d default) n •
        TensorProduct.map (X.obj.ρ (RestrictedUq.E G.latticeDatum k q default n))
          (Y.obj.ρ (RestrictedUq.F G.latticeDatum k q default n)) := by
    intro n
    rw [he, RestrictedUq.rankOneFamily_of_eq (by rw [Finsupp.single_eq_same] : _ = (n : ℤ)),
      map_smul, LusztigRep.flipAction_tmul, RestrictedUq.ofRootLattice_E,
      RestrictedUq.ofRootLattice_F]
  rw [← finsum_congr hval, ← finsum_mem_range (f := fun ν => flipAction X.obj Y.obj (Θ ν)) hinj,
    finsum_mem_def]
  refine finsum_congr fun ν => ?_
  by_cases hν : 0 ≤ ν default
  · rw [Set.indicator_of_mem]
    exact ⟨(ν default).toNat, by
      conv_rhs => rw [Uq.eq_single_default ν]
      simp only
      rw [Int.toNat_of_nonneg hν]⟩
  · have h0 : flipAction X.obj Y.obj (Θ ν) = 0 := by
      rw [he, RestrictedUq.rankOneFamily_of_neg (not_le.mp hν), map_zero]
    rw [h0]
    by_cases hr : ν ∈ Set.range fun n : ℕ => Finsupp.single (default : I) (n : ℤ)
    · rw [Set.indicator_of_mem hr, h0]
    · rw [Set.indicator_of_notMem hr]

/-- **The sum of the components is the product formula of the exchanged factors.** -/
theorem finsum_flipAction_eq_comm_quasiR :
    ∑ᶠ ν, flipAction X.obj Y.obj (Θ ν) =
      (TensorProduct.comm k Y.obj.V X.obj.V).toLinearMap ∘ₗ
        LusztigRep.quasiR Y.obj X.obj [default] ∘ₗ
          (TensorProduct.comm k X.obj.V Y.obj.V).toLinearMap := by
  have : Module.Finite k X.obj.V := X.property.1
  have : Module.Finite k Y.obj.V := Y.property.1
  refine TensorProduct.ext' fun v w => ?_
  change _ = TensorProduct.comm k Y.obj.V X.obj.V
    (LusztigRep.quasiR Y.obj X.obj [default] (w ⊗ₜ[k] v))
  rw [finsum_flipAction_eq_sum X Y hΘ]
  have hX : (fun n : ℕ => quasiRTermCoeff (q ^ G.cartan.d default) n •
      TensorProduct.map (X.obj.ρ (RestrictedUq.E G.latticeDatum k q default n))
        (Y.obj.ρ (RestrictedUq.F G.latticeDatum k q default n))).HasFiniteSupport :=
    (X.obj.finite_rho_E default).subset fun n hn h0 => hn (by simp [h0])
  have hR : ((fun n : ℕ => ((-1) ^ n * (((q ^ G.cartan.d default) ^ (-(n.choose 2 : ℤ)) : kˣ) : k) *
      curlyQFactorial (q ^ G.cartan.d default) n) •
      (Y.obj.ρ (RestrictedUq.F G.latticeDatum k q default n) ⊗ₜ[k]
        X.obj.ρ (RestrictedUq.E G.latticeDatum k q default n)))).HasFiniteSupport :=
    (X.obj.finite_rho_E default).subset fun n hn h0 => hn (by simp [h0])
  rw [LusztigRep.quasiR_rankOne, map_finsum _ hR]
  refine ((map_finsum (LinearMap.applyₗ (R := k) (v ⊗ₜ[k] w)) hX).trans ?_)
  refine Eq.trans ?_ (map_finsum ((TensorProduct.comm k Y.obj.V X.obj.V).toLinearMap ∘ₗ
    LinearMap.applyₗ (R := k) (w ⊗ₜ[k] v)) (hR.subset fun n hn h0 => hn (by simp_all))).symm
  refine finsum_congr fun n => ?_
  have hc : quasiRTermCoeff (q ^ G.cartan.d default) n =
      (-1) ^ n * (((q ^ G.cartan.d default) ^ (-(n.choose 2 : ℤ)) : kˣ) : k) *
        curlyQFactorial (q ^ G.cartan.d default) n := by
    simp only [quasiRTermCoeff, curlyQFactorial, zpow_neg, zpow_natCast,
      Units.val_pow_eq_pow_val, ← inv_pow]
  rw [map_smul (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := Y.obj.V)
    (N := X.obj.V))]
  simp [hc, Module.endTensorEndAlgHom_apply]

end FreeLusztigRep

end QuantumGroup

end
