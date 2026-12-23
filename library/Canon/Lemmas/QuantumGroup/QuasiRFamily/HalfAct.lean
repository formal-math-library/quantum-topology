/-
The quasi-R-matrix with the leg in the De Concini–Kac form on a representation.
-/
import Canon.Lemmas.QuantumGroup.QuasiRFamily.HalfLaws

/-!
# The quasi-R-matrix with the leg in the De Concini–Kac form on a representation

A representation of Lusztig's form and one of the De Concini–Kac form that agree on the `E_i`, or on
the `F_i`, give the same matrix.

* `Uq.IsLowerHalf.act`, `Uq.IsUpperHalf.act`
-/

noncomputable section

open scoped TensorProduct

namespace QuantumGroup.Uq

open Algebra.TensorProduct
open Subring (IsStable comm_mem_tensorRel isStable_scale mapSnd mk_mem_mapSnd map_id_mem_tensorRel
  sum_mk_mem tensorRel tmul_mem_tensorRel)

variable {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ] {k : Type*} [Field k]
  [CharZero k] {C : CartanDatum I} {ζ : kˣ} {R : LatticeDatum C Λ} (hC : C.IsFiniteType)
  {Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice C) k ζ ⊗[k]
    RestrictedUq (RootDatum.rootLattice C) k ζ} (hΘ : RestrictedUq.IsQuasiRMatrix C k ζ Θ)
include hC hΘ

/-- The components of the quasi-R-matrix and those at `ζ`. -/
theorem quasiFamily_mem_tensorRel (ν : I →₀ ℤ) : (quasiFamily (genericParameter ℚ) C ν, Θ ν) ∈
    tensorRel (RatFunc ℚ) k (lusztigRel C ζ) (lusztigRel C ζ) := by
  obtain ⟨Θ₀, h₀, hν⟩ := hΘ.exists_isSpecialization hC
  obtain ⟨n, x, y, -, h1, h2⟩ := hν ν
  rw [h₀.eq hC genericParameter_pow_ne_one (isQuasiRMatrix_quasiFamily hC
    genericParameter_pow_ne_one)] at h1
  have h3 : Θ ν = ∑ s, RestrictedUq.ofLusztigForm _ k ζ (x s) ⊗ₜ[k]
    RestrictedUq.ofLusztigForm _ k ζ (y s) := h2
  rw [h1, h3]
  exact sum_mk_mem fun i _ => tmul_mem_tensorRel (mk_mem_lusztigRel (x i)) (mk_mem_lusztigRel (y i))

variable {A : Type*} [Ring A] [Algebra k A]
  (ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] A) (π : latticeSpecialization k R ζ →ₐ[k] A)
  {p : Multiset I → RestrictedUq (RootDatum.rootLattice C) k ζ ⊗[k] latticeSpecialization k R ζ}

/-- **The quasi-R-matrix with its leg in the `E_i` on a representation.** -/
theorem IsLowerHalf.act (hp : IsLowerHalf p)
    (h : ∀ i, π (latticeSpecialization.E k R ζ i) = ρ (RestrictedUq.E _ k ζ i 1)) (s : Multiset I) :
    map (AlgHom.id k _) π (p s) = map (AlgHom.id k _) ρ (Θ (multisetRoot C s)) := by
  have hs : IsStable (scalarRel k ζ) ((lusztigRel C ζ).mapSnd ρ) := isStable_scale.mapSnd ρ
  have hv : ((lusztigRel C ζ).mapSnd ρ).IsSingleValued :=
    ((isLattice_lusztigRel hC).isSingleValued isSingleValued_scalarRel).mapSnd ρ
  refine ((isLattice_lusztigRel hC).isSingleValued_tensorRel hs hv).congr
    (map_id_mem_tensorRel (AlgHom.id _ _) π (fun b hb => ?_) (hp s))
    (map_id_mem_tensorRel (AlgHom.id _ _) ρ (fun b hb => mk_mem_mapSnd ρ hb)
      (quasiFamily_mem_tensorRel hC hΘ _)) rfl
  refine map_mem_of_mem_wordRel hs (AlgHom.id _ _) π (fun i => ?_) hb
  rw [h]
  exact mk_mem_mapSnd ρ (E_mem_lusztigRel i)

/-- **The flip of the quasi-R-matrix with its leg in the `F_i` on a representation.** -/
theorem IsUpperHalf.act (hp : IsUpperHalf p)
    (h : ∀ i, π (latticeSpecialization.F k R ζ i) = ρ (RestrictedUq.F _ k ζ i 1)) (s : Multiset I) :
    map (AlgHom.id k _) π (p s) = map (AlgHom.id k _) ρ
      (Algebra.TensorProduct.comm _ _ _ (Θ (multisetRoot C s))) := by
  have hs : IsStable (scalarRel k ζ) ((lusztigRel C ζ).mapSnd ρ) := isStable_scale.mapSnd ρ
  have hv : ((lusztigRel C ζ).mapSnd ρ).IsSingleValued :=
    ((isLattice_lusztigRel hC).isSingleValued isSingleValued_scalarRel).mapSnd ρ
  refine ((isLattice_lusztigRel hC).isSingleValued_tensorRel hs hv).congr
    (map_id_mem_tensorRel (AlgHom.id _ _) π (fun b hb => ?_) (hp s))
    (map_id_mem_tensorRel (AlgHom.id _ _) ρ (fun b hb => mk_mem_mapSnd ρ hb)
      (comm_mem_tensorRel (quasiFamily_mem_tensorRel hC hΘ _))) rfl
  refine map_mem_of_mem_wordRel hs (AlgHom.id _ _) π (fun i => ?_) hb
  rw [h]
  exact mk_mem_mapSnd ρ (F_mem_lusztigRel i)

end QuantumGroup.Uq

end
