/-
The coproduct formulas of the quasi-R-matrix with one leg in the De Concini–Kac form.
-/
import Canon.Lemmas.QuantumGroup.QuasiRFamily.HalfLaws

/-!
# The coproduct formulas with one leg in the De Concini–Kac form

* `Uq.IsLowerHalf.comul`, `Uq.IsUpperHalf.comul`: the coproduct of the leg in the De Concini–Kac
  form.
-/

noncomputable section

open scoped TensorProduct

namespace QuantumGroup.Uq

open Algebra.TensorProduct
open Subring (mk_add_mem mk_mul_mem sum_mk_mem tensorRel tensorRel_mono tmul_mem_tensorRel
  map_id_mem_tensorRel)

section Generic

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- **`(1 ⊗ Δ) Θ`** in the generic quantum group, the part of height `m`. -/
theorem sum_map_id_comul (hC : C.IsFiniteType) (m : ℕ) :
    map (AlgHom.id (RatFunc ℚ) (RootLatticeUq C)) (comul _ _ _)
        (∑ s ∈ Words.level I m, quasiFamily (genericParameter ℚ) C (multisetRoot C s)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        (∑ s ∈ Words.level I p.1, map (AlgHom.id (RatFunc ℚ) (RootLatticeUq C)) includeRight
          (quasiFamily (genericParameter ℚ) C (multisetRoot C s))) *
        ∑ s ∈ Words.level I p.2, (1 ⊗ₜ (1 ⊗ₜ K _ _ _ (multisetRoot C s))) *
          map (AlgHom.id (RatFunc ℚ) (RootLatticeUq C)) includeLeft
            (quasiFamily (genericParameter ℚ) C (multisetRoot C s)) := by
  have h (t : RootLatticeUq C ⊗[RatFunc ℚ] RootLatticeUq C) := (lift_tripleLegs t).2.2 1
  simp only [map_one, one_mul, mul_one] at h
  rw [map_sum, sum_quasiFamily_comul_snd hC]
  simp only [(lift_tripleLegs _).1, h]
  rfl

/-- **`(Δ ⊗ 1) Θ`** in the generic quantum group, the part of height `m`. -/
theorem sum_assoc_map_comul (hC : C.IsFiniteType) (m : ℕ) :
    Algebra.TensorProduct.assoc (RatFunc ℚ) (RatFunc ℚ) (RatFunc ℚ) _ _ _
        (map (comul _ _ _) (AlgHom.id (RatFunc ℚ) (RootLatticeUq C))
          (∑ s ∈ Words.level I m, quasiFamily (genericParameter ℚ) C (multisetRoot C s))) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        (∑ s ∈ Words.level I p.1, map (AlgHom.id (RatFunc ℚ) (RootLatticeUq C)) includeRight
          (quasiFamily (genericParameter ℚ) C (multisetRoot C s))) *
        ∑ s ∈ Words.level I p.2, (K _ _ _ (-multisetRoot C s) ⊗ₜ 1) *
          (1 ⊗ₜ quasiFamily (genericParameter ℚ) C (multisetRoot C s)) := by
  have h (t : RootLatticeUq C ⊗[RatFunc ℚ] RootLatticeUq C) := (lift_tripleLegs t).2.1 1
  simp only [map_one, one_mul] at h
  rw [map_sum, map_sum, sum_quasiFamily_comul_fst hC]
  simp only [(lift_tripleLegs _).1, h]
  rfl

/-- `(1 ⊗ Δ)` of the flip of `Θ`, the part of height `m`. -/
theorem sum_map_id_comul_comm (hC : C.IsFiniteType) (m : ℕ) :
    map (AlgHom.id (RatFunc ℚ) (RootLatticeUq C)) (comul _ _ _) (Algebra.TensorProduct.comm _ _ _
        (∑ s ∈ Words.level I m, quasiFamily (genericParameter ℚ) C (multisetRoot C s))) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        (∑ s ∈ Words.level I p.1, map (AlgHom.id (RatFunc ℚ) (RootLatticeUq C)) includeLeft
          (Algebra.TensorProduct.comm _ _ _
            (quasiFamily (genericParameter ℚ) C (multisetRoot C s)))) *
        ∑ s ∈ Words.level I p.2, (1 ⊗ₜ (K _ _ _ (-multisetRoot C s) ⊗ₜ 1)) *
          map (AlgHom.id (RatFunc ℚ) (RootLatticeUq C)) includeRight
            (Algebra.TensorProduct.comm _ _ _
              (quasiFamily (genericParameter ℚ) C (multisetRoot C s))) := by
  let a := Algebra.TensorProduct.assoc (RatFunc ℚ) (RatFunc ℚ) (RatFunc ℚ) (RootLatticeUq C)
    (RootLatticeUq C) (RootLatticeUq C)
  let τ := a.symm.trans (Algebra.TensorProduct.comm (RatFunc ℚ) _ _)
  have h (t : RootLatticeUq C ⊗[RatFunc ℚ] RootLatticeUq C) :
      τ (a (map (comul _ _ _) (AlgHom.id (RatFunc ℚ) (RootLatticeUq C)) t)) =
          map (AlgHom.id (RatFunc ℚ) (RootLatticeUq C)) (comul _ _ _)
            (Algebra.TensorProduct.comm _ _ _ t) ∧
        τ (map (AlgHom.id (RatFunc ℚ) (RootLatticeUq C)) includeRight t) =
          map (AlgHom.id (RatFunc ℚ) (RootLatticeUq C)) includeLeft
            (Algebra.TensorProduct.comm _ _ _ t) ∧
        τ (1 ⊗ₜ t) = map (AlgHom.id (RatFunc ℚ) (RootLatticeUq C)) includeRight
          (Algebra.TensorProduct.comm _ _ _ t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [τ, a]
    | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy, and_self]
  have hK (c : RootLatticeUq C) : τ (c ⊗ₜ 1) = 1 ⊗ₜ (c ⊗ₜ 1) := rfl
  rw [← (h _).1, sum_assoc_map_comul hC, map_sum]
  simp only [map_mul, map_sum, (h _).2.1, (h _).2.2, hK]

/-- `(Δ ⊗ 1)` of the flip of `Θ`, the part of height `m`. -/
theorem sum_assoc_map_comul_comm (hC : C.IsFiniteType) (m : ℕ) :
    Algebra.TensorProduct.assoc (RatFunc ℚ) (RatFunc ℚ) (RatFunc ℚ) _ _ _
        (map (comul _ _ _) (AlgHom.id (RatFunc ℚ) (RootLatticeUq C))
          (Algebra.TensorProduct.comm _ _ _
            (∑ s ∈ Words.level I m, quasiFamily (genericParameter ℚ) C (multisetRoot C s)))) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        (∑ s ∈ Words.level I p.1, 1 ⊗ₜ Algebra.TensorProduct.comm _ _ _
          (quasiFamily (genericParameter ℚ) C (multisetRoot C s))) *
        ∑ s ∈ Words.level I p.2, (1 ⊗ₜ (K _ _ _ (multisetRoot C s) ⊗ₜ 1)) *
          map (AlgHom.id (RatFunc ℚ) (RootLatticeUq C)) includeRight
            (Algebra.TensorProduct.comm _ _ _
              (quasiFamily (genericParameter ℚ) C (multisetRoot C s))) := by
  let a := Algebra.TensorProduct.assoc (RatFunc ℚ) (RatFunc ℚ) (RatFunc ℚ) (RootLatticeUq C)
    (RootLatticeUq C) (RootLatticeUq C)
  let σ := (Algebra.TensorProduct.comm (RatFunc ℚ) _ _).trans a
  have h (t : RootLatticeUq C ⊗[RatFunc ℚ] RootLatticeUq C) :
      σ (map (AlgHom.id (RatFunc ℚ) (RootLatticeUq C)) (comul _ _ _) t) =
          a (map (comul _ _ _) (AlgHom.id (RatFunc ℚ) (RootLatticeUq C))
            (Algebra.TensorProduct.comm _ _ _ t)) ∧
        σ (map (AlgHom.id (RatFunc ℚ) (RootLatticeUq C)) includeRight t) =
          1 ⊗ₜ Algebra.TensorProduct.comm _ _ _ t ∧
        σ (map (AlgHom.id (RatFunc ℚ) (RootLatticeUq C)) includeLeft t) =
          map (AlgHom.id (RatFunc ℚ) (RootLatticeUq C)) includeRight
            (Algebra.TensorProduct.comm _ _ _ t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [σ, a]
    | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy, and_self]
  have hK (c : RootLatticeUq C) : σ (1 ⊗ₜ (1 ⊗ₜ c)) = 1 ⊗ₜ (c ⊗ₜ 1) := rfl
  rw [← (h _).1, sum_map_id_comul hC, map_sum]
  simp only [map_mul, map_sum, (h _).2.1, (h _).2.2, hK]

end Generic

section Comul

variable {I Λ : Type} [Fintype I] [DecidableEq I] [AddCommGroup Λ] {k : Type*} [Field k]
  [CharZero k] {C : CartanDatum I} {ζ : kˣ} {R : LatticeDatum C Λ}

variable (R ζ) in
/-- The relation on the triple tensor products, with the first leg in Lusztig's form. -/
abbrev comulRel :=
  tensorRel (RatFunc ℚ) k (lusztigRel C ζ)
    (tensorRel (RatFunc ℚ) k (latticeRel ζ R) (latticeRel ζ R))

omit [Fintype I] [DecidableEq I] in
/-- The leg in the De Concini–Kac form as the second leg. -/
theorem map_id_includeLeft_mem_comulRel {t : RootLatticeUq C ⊗[RatFunc ℚ] RootLatticeUq C}
    {u : RestrictedUq (RootDatum.rootLattice C) k ζ ⊗[k] latticeSpecialization k R ζ}
    (h : (t, u) ∈ legRel ζ R) :
    (map (AlgHom.id (RatFunc ℚ) (RootLatticeUq C)) includeLeft t,
      map (AlgHom.id k _) includeLeft u) ∈ comulRel ζ R :=
  map_id_mem_tensorRel
    (includeLeft : RootLatticeUq C →ₐ[RatFunc ℚ] RootLatticeUq C ⊗[RatFunc ℚ] RootLatticeUq C)
    (includeLeft : latticeSpecialization k R ζ →ₐ[k]
      latticeSpecialization k R ζ ⊗[k] latticeSpecialization k R ζ)
    (fun b hb => tmul_mem_tensorRel (a := b) (b := 1) hb (one_mem _)) h

omit [Fintype I] [DecidableEq I] in
/-- The leg in the De Concini–Kac form as the third leg. -/
theorem map_id_includeRight_mem_comulRel {t : RootLatticeUq C ⊗[RatFunc ℚ] RootLatticeUq C}
    {u : RestrictedUq (RootDatum.rootLattice C) k ζ ⊗[k] latticeSpecialization k R ζ}
    (h : (t, u) ∈ legRel ζ R) :
    (map (AlgHom.id (RatFunc ℚ) (RootLatticeUq C)) includeRight t,
      map (AlgHom.id k _) includeRight u) ∈ comulRel ζ R :=
  map_id_mem_tensorRel
    (includeRight : RootLatticeUq C →ₐ[RatFunc ℚ] RootLatticeUq C ⊗[RatFunc ℚ] RootLatticeUq C)
    (includeRight : latticeSpecialization k R ζ →ₐ[k]
      latticeSpecialization k R ζ ⊗[k] latticeSpecialization k R ζ)
    (fun b hb => tmul_mem_tensorRel (a := 1) (b := b) (one_mem _) hb) h

variable (hC : C.IsFiniteType) (hζ : IsGoodValue C ζ)
include hC hζ

/-- The relation is single-valued. -/
theorem isSingleValued_comulRel : (comulRel ζ R).IsSingleValued :=
  (isLattice_lusztigRel hC).isSingleValued_tensorRel isStable_latticeRel.tensorRel
    ((isLattice_latticeRel hC hζ).isSingleValued_tensorRel isStable_latticeRel
      ((isLattice_latticeRel hC hζ).isSingleValued isSingleValued_scalarRel))

variable {p : Multiset I → RestrictedUq (RootDatum.rootLattice C) k ζ ⊗[k]
  latticeSpecialization k R ζ} {Δ : latticeSpecialization k R ζ →ₐ[k]
    latticeSpecialization k R ζ ⊗[k] latticeSpecialization k R ζ}

/-- **`(1 ⊗ Δ) Θ`** with two legs in the De Concini–Kac form. -/
theorem IsLowerHalf.comul (hp : IsLowerHalf p)
    (hΔ : ∀ i, Δ (latticeSpecialization.E k R ζ i) = latticeSpecialization.E k R ζ i ⊗ₜ
      latticeSpecialization.K k R ζ (R.root i) + 1 ⊗ₜ latticeSpecialization.E k R ζ i) (m : ℕ) :
    map (AlgHom.id k _) Δ (∑ s ∈ Words.level I m, p s) =
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal m,
        (∑ s ∈ Words.level I a.1, map (AlgHom.id k _) includeRight (p s)) *
        ∑ s ∈ Words.level I a.2,
          (1 ⊗ₜ (1 ⊗ₜ latticeSpecialization.K k R ζ (s.map R.root).sum)) *
            map (AlgHom.id k _) includeLeft (p s) := by
  refine (isSingleValued_comulRel hC hζ).congr (map_id_mem_tensorRel _ Δ (fun b hb => ?_)
    (sum_mk_mem fun s _ => hp s)) ?_ (sum_map_id_comul hC m)
  · refine map_mem_of_mem_wordRel isStable_latticeRel.tensorRel (Uq.comul _ _ _) Δ (fun i => ?_) hb
    rw [comul_E, hΔ]
    exact mk_add_mem (tmul_mem_tensorRel (E_mem_latticeRel i) (K_root_mem_latticeRel i).1)
      (tmul_mem_tensorRel (one_mem _) (E_mem_latticeRel i))
  · have hK (s : Multiset I) := tmul_mem_tensorRel (K := RatFunc ℚ) (k := k)
      (one_mem (lusztigRel C ζ)) (tmul_mem_tensorRel (K := RatFunc ℚ) (k := k)
        (one_mem (latticeRel ζ R)) (K_sum_mem_latticeRel (ζ := ζ) (R := R) s).1)
    exact sum_mk_mem fun a _ => mk_mul_mem
      (sum_mk_mem fun s _ => map_id_includeRight_mem_comulRel (hp.mem s))
      (sum_mk_mem fun s _ => mk_mul_mem (hK s) (map_id_includeLeft_mem_comulRel (hp.mem s)))

/-- **`(Δ ⊗ 1) Θ`** with two legs in the De Concini–Kac form. -/
theorem IsUpperHalf.comul (hp : IsUpperHalf p)
    (hΔ : ∀ i, Δ (latticeSpecialization.F k R ζ i) = latticeSpecialization.F k R ζ i ⊗ₜ 1 +
      latticeSpecialization.K k R ζ (-R.root i) ⊗ₜ latticeSpecialization.F k R ζ i) (m : ℕ) :
    map (AlgHom.id k _) Δ (∑ s ∈ Words.level I m, p s) =
      ∑ a ∈ Finset.HasAntidiagonal.antidiagonal m,
        (∑ s ∈ Words.level I a.1, map (AlgHom.id k _) includeLeft (p s)) *
        ∑ s ∈ Words.level I a.2,
          (1 ⊗ₜ (latticeSpecialization.K k R ζ (-(s.map R.root).sum) ⊗ₜ 1)) *
            map (AlgHom.id k _) includeRight (p s) := by
  have hsum : (Algebra.TensorProduct.comm (RatFunc ℚ) _ _
      (∑ s ∈ Words.level I m, quasiFamily (genericParameter ℚ) C (multisetRoot C s)),
        ∑ s ∈ Words.level I m, p s) ∈ tensorRel (RatFunc ℚ) k (lusztigRel C ζ) (negRel ζ R) := by
    rw [map_sum]
    exact sum_mk_mem fun s _ => hp s
  refine (isSingleValued_comulRel hC hζ).congr (map_id_mem_tensorRel _ Δ (fun b hb => ?_) hsum) ?_
    (sum_map_id_comul_comm hC m)
  · refine map_mem_of_mem_wordRel isStable_latticeRel.tensorRel (Uq.comul _ _ _) Δ (fun i => ?_) hb
    rw [comul_F, hΔ]
    exact mk_add_mem (tmul_mem_tensorRel (F_mem_latticeRel i) (one_mem _))
      (tmul_mem_tensorRel (K_root_mem_latticeRel i).2 (F_mem_latticeRel i))
  · have hK (s : Multiset I) := tmul_mem_tensorRel (K := RatFunc ℚ) (k := k)
      (one_mem (lusztigRel C ζ)) (tmul_mem_tensorRel (K := RatFunc ℚ) (k := k)
        (K_sum_mem_latticeRel (ζ := ζ) (R := R) s).2 (one_mem (latticeRel ζ R)))
    exact sum_mk_mem fun a _ => mk_mul_mem
      (sum_mk_mem fun s _ => map_id_includeLeft_mem_comulRel (hp.mem s))
      (sum_mk_mem fun s _ => mk_mul_mem (hK s) (map_id_includeRight_mem_comulRel (hp.mem s)))

end Comul

end QuantumGroup.Uq

end
