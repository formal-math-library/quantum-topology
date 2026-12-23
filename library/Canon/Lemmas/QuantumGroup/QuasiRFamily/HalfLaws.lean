/-
The laws of the quasi-R-matrix with one leg in the De Concini–Kac form.
-/
import Canon.Lemmas.QuantumGroup.DCK.LatticeMonomials
import Canon.Lemmas.QuantumGroup.DCK.WordRelation
import Canon.Lemmas.QuantumGroup.QuasiRFamily.LevelSums
import Canon.Lemmas.QuantumGroup.QuasiRFamily.LusztigRelation

/-!
# The laws of the quasi-R-matrix with one leg in the De Concini–Kac form

* `Uq.latticeRel`: the relation between the form of the root lattice and the specialised form with
  the torus of a lattice.
-/

noncomputable section

open scoped TensorProduct

namespace QuantumGroup.Uq

open Subring

variable {I Λ : Type} [AddCommGroup Λ] {k : Type*} [Field k] [CharZero k] {C : CartanDatum I}
  {ζ : kˣ} {R : LatticeDatum C Λ}

variable (R ζ) in
/-- The relation between the De Concini–Kac form of the root lattice and the specialised form with
the torus of a lattice. -/
def latticeRel : Subring (RootLatticeUq C × latticeSpecialization k R ζ) :=
  (formRel C ζ).mapSnd (latticeSpecialization.ofRootLattice R)

/-- The `E_i`. -/
theorem E_mem_latticeRel (i : I) :
    (E _ _ _ i, latticeSpecialization.E k R ζ i) ∈ latticeRel ζ R := by
  rw [← latticeSpecialization.ofRootLattice_E]
  exact mk_mem_mapSnd _ (E_mem_formRel i)

/-- The `F_i`. -/
theorem F_mem_latticeRel (i : I) :
    (F _ _ _ i, latticeSpecialization.F k R ζ i) ∈ latticeRel ζ R := by
  rw [← latticeSpecialization.ofRootLattice_F]
  exact mk_mem_mapSnd _ (F_mem_formRel i)

/-- The `K_μ`. -/
theorem K_mem_latticeRel (μ : I →₀ ℤ) :
    (K _ _ _ μ, latticeSpecialization.K k R ζ (rootSum R μ)) ∈ latticeRel ζ R := by
  rw [← latticeSpecialization.ofRootLattice_K]
  exact mk_mem_mapSnd _ (K_mem_formRel μ)

/-- The `K_i` and their inverses. -/
theorem K_root_mem_latticeRel (i : I) :
    (K _ _ _ (Finsupp.single i 1), latticeSpecialization.K k R ζ (R.root i)) ∈ latticeRel ζ R ∧
      (K _ _ _ (-Finsupp.single i 1), latticeSpecialization.K k R ζ (-R.root i)) ∈
        latticeRel ζ R := by
  rw [← rootSum_root, ← map_neg]
  exact ⟨K_mem_latticeRel _, K_mem_latticeRel _⟩

/-- The `K` of the degree of a multiset and its inverse. -/
theorem K_sum_mem_latticeRel (s : Multiset I) :
    (K _ _ _ (multisetRoot C s), latticeSpecialization.K k R ζ (s.map R.root).sum) ∈
        latticeRel ζ R ∧
      (K _ _ _ (-multisetRoot C s), latticeSpecialization.K k R ζ (-(s.map R.root).sum)) ∈
        latticeRel ζ R := by
  have h : rootSum R (multisetRoot C s) = (s.map R.root).sum := by
    rw [multisetRoot, map_multiset_sum, Multiset.map_map]
    simp only [Function.comp_def, rootSum_root]
  rw [← h, ← map_neg]
  exact ⟨K_mem_latticeRel _, K_mem_latticeRel _⟩

/-- The scalars act on the relation. -/
theorem isStable_latticeRel : IsStable (scalarRel k ζ) (latticeRel ζ R) :=
  isStable_formRel.mapSnd _

variable (R ζ) in
/-- The relation on the tensor products, with the first leg in Lusztig's form. -/
abbrev legRel :=
  tensorRel (RatFunc ℚ) k (lusztigRel C ζ) (latticeRel ζ R)

/-- The tensors of members of the two relations. -/
theorem tmul_mem_legRel {x y u v} (h : (x, u) ∈ lusztigRel C ζ) (h' : (y, v) ∈ latticeRel ζ R) :
    (x ⊗ₜ[RatFunc ℚ] y, u ⊗ₜ[k] v) ∈ legRel ζ R :=
  tmul_mem_tensorRel h h'

variable (R ζ) in
/-- The relation of the polynomials in the `E_i`. -/
def posRel : Subring (RootLatticeUq C × latticeSpecialization k R ζ) :=
  wordRel ζ (E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
    (latticeSpecialization.E k R ζ)

variable (R ζ) in
/-- The relation of the polynomials in the `F_i`. -/
def negRel : Subring (RootLatticeUq C × latticeSpecialization k R ζ) :=
  wordRel ζ (F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
    (latticeSpecialization.F k R ζ)

/-- The polynomials in the `E_i` lie in the form. -/
theorem posRel_le_latticeRel : posRel ζ R ≤ latticeRel ζ R := fun _ hp =>
  map_mem_of_mem_wordRel isStable_latticeRel (AlgHom.id _ _) (AlgHom.id _ _) E_mem_latticeRel hp

/-- The polynomials in the `F_i` lie in the form. -/
theorem negRel_le_latticeRel : negRel ζ R ≤ latticeRel ζ R := fun _ hp =>
  map_mem_of_mem_wordRel isStable_latticeRel (AlgHom.id _ _) (AlgHom.id _ _) F_mem_latticeRel hp

variable [Fintype I] [DecidableEq I]

/-- The components of the quasi-R-matrix specialise to `p`, with the second leg in the `E_i`. -/
def IsLowerHalf (p : Multiset I → RestrictedUq (RootDatum.rootLattice C) k ζ ⊗[k]
    latticeSpecialization k R ζ) : Prop :=
  ∀ s, (quasiFamily (genericParameter ℚ) C (multisetRoot C s), p s) ∈
    tensorRel (RatFunc ℚ) k (lusztigRel C ζ) (posRel ζ R)

/-- The components of the flip of the quasi-R-matrix specialise to `p`, with the second leg in the
`F_i`. -/
def IsUpperHalf (p : Multiset I → RestrictedUq (RootDatum.rootLattice C) k ζ ⊗[k]
    latticeSpecialization k R ζ) : Prop :=
  ∀ s, (Algebra.TensorProduct.comm _ _ _ (quasiFamily (genericParameter ℚ) C (multisetRoot C s)),
    p s) ∈ tensorRel (RatFunc ℚ) k (lusztigRel C ζ) (negRel ζ R)

variable (hC : C.IsFiniteType) (hζ : IsGoodValue C ζ)
include hC hζ

/-- The relation is a lattice. -/
theorem isLattice_latticeRel : IsLattice (scalarRel k ζ) (latticeRel ζ R) :=
  (isLattice_formRel hC hζ).mapSnd _

/-- The tensor product of Lusztig's form and the De Concini–Kac form is single-valued. -/
theorem isSingleValued_legRel : (legRel ζ R).IsSingleValued :=
  (isLattice_lusztigRel hC).isSingleValued_tensorRel isStable_latticeRel
    ((isLattice_latticeRel hC hζ).isSingleValued isSingleValued_scalarRel)

section Lower

variable {p : Multiset I → RestrictedUq (RootDatum.rootLattice C) k ζ ⊗[k]
  latticeSpecialization k R ζ} (hp : IsLowerHalf p)
include hp

omit [Fintype I] hC hζ in
/-- The components of the quasi-R-matrix specialise to the members of the family. -/
theorem IsLowerHalf.mem (s : Multiset I) :
    (quasiFamily (genericParameter ℚ) C (multisetRoot C s), p s) ∈ legRel ζ R :=
  tensorRel_mono posRel_le_latticeRel (hp s)

/-- The component of degree zero. -/
theorem IsLowerHalf.zero : p 0 = 1 := by
  refine (isSingleValued_legRel hC hζ).eq (hp.mem 0) ?_
  have h := (isQuasiRMatrix_quasiFamily (k := RatFunc ℚ) (q := genericParameter ℚ) hC
    genericParameter_pow_ne_one).zero
  rw [show multisetRoot C 0 = 0 by simp [multisetRoot], h]
  exact one_mem _

omit hC hζ in
/-- The sum of the components of a height. -/
theorem IsLowerHalf.sum_mem (m : ℕ) : (∑ s ∈ Words.level I m, quasiFamily (genericParameter ℚ) C
    (multisetRoot C s), ∑ s ∈ Words.level I m, p s) ∈
      legRel ζ R :=
  sum_mk_mem fun s _ => hp.mem s

/-- `Δ(E_i) Θ = Θ Δ̄(E_i)`. -/
theorem IsLowerHalf.E (i : I) (m : ℕ) :
    (RestrictedUq.E _ k ζ i 1 ⊗ₜ 1) * ∑ s ∈ Words.level I (m + 1), p s +
        (RestrictedUq.K _ k ζ (Finsupp.single i 1) ⊗ₜ latticeSpecialization.E k R ζ i) *
          ∑ s ∈ Words.level I m, p s =
      (∑ s ∈ Words.level I (m + 1), p s) * (RestrictedUq.E _ k ζ i 1 ⊗ₜ 1) +
        (∑ s ∈ Words.level I m, p s) *
          (RestrictedUq.K _ k ζ (-Finsupp.single i 1) ⊗ₜ latticeSpecialization.E k R ζ i) := by
  have hE := tmul_mem_legRel (E_mem_lusztigRel i) (one_mem (latticeRel ζ R))
  have hK (μ : I →₀ ℤ) := tmul_mem_legRel (K_mem_lusztigRel μ)
    (E_mem_latticeRel (ζ := ζ) (R := R) i)
  exact (isSingleValued_legRel hC hζ).congr
    (mk_add_mem (mk_mul_mem hE (hp.sum_mem _)) (mk_mul_mem (hK _) (hp.sum_mem _)))
    (mk_add_mem (mk_mul_mem (hp.sum_mem _) hE) (mk_mul_mem (hp.sum_mem _) (hK _)))
    ((isQuasiRMatrix_quasiFamily hC genericParameter_pow_ne_one).sum_level_E i m)

/-- `Δ(F_i) Θ = Θ Δ̄(F_i)`. -/
theorem IsLowerHalf.F (i : I) (m : ℕ) :
    (1 ⊗ₜ latticeSpecialization.F k R ζ i) * ∑ s ∈ Words.level I (m + 1), p s +
        (RestrictedUq.F _ k ζ i 1 ⊗ₜ latticeSpecialization.K k R ζ (-R.root i)) *
          ∑ s ∈ Words.level I m, p s =
      (∑ s ∈ Words.level I (m + 1), p s) * (1 ⊗ₜ latticeSpecialization.F k R ζ i) +
        (∑ s ∈ Words.level I m, p s) *
          (RestrictedUq.F _ k ζ i 1 ⊗ₜ latticeSpecialization.K k R ζ (R.root i)) := by
  have hF := tmul_mem_legRel (one_mem (lusztigRel C ζ)) (F_mem_latticeRel (R := R) i)
  obtain ⟨h, h'⟩ := K_root_mem_latticeRel (R := R) (ζ := ζ) i
  have hK := tmul_mem_legRel (F_mem_lusztigRel i) h
  have hK' := tmul_mem_legRel (F_mem_lusztigRel i) h'
  exact (isSingleValued_legRel hC hζ).congr
    (mk_add_mem (mk_mul_mem hF (hp.sum_mem _)) (mk_mul_mem hK' (hp.sum_mem _)))
    (mk_add_mem (mk_mul_mem (hp.sum_mem _) hF) (mk_mul_mem (hp.sum_mem _) hK))
    ((isQuasiRMatrix_quasiFamily hC genericParameter_pow_ne_one).sum_level_F i m)

end Lower

section Upper

variable {p : Multiset I → RestrictedUq (RootDatum.rootLattice C) k ζ ⊗[k]
  latticeSpecialization k R ζ} (hp : IsUpperHalf p)
include hp

omit [Fintype I] hC hζ in
/-- The components of the flip of the quasi-R-matrix specialise to the members of the family. -/
theorem IsUpperHalf.mem (s : Multiset I) : (Algebra.TensorProduct.comm _ _ _
    (quasiFamily (genericParameter ℚ) C (multisetRoot C s)), p s) ∈ legRel ζ R :=
  tensorRel_mono negRel_le_latticeRel (hp s)

/-- The component of degree zero. -/
theorem IsUpperHalf.zero : p 0 = 1 := by
  refine (isSingleValued_legRel hC hζ).congr (hp.mem 0) (one_mem _) ?_
  have h := (isQuasiRMatrix_quasiFamily (k := RatFunc ℚ) (q := genericParameter ℚ) hC
    genericParameter_pow_ne_one).zero
  rw [show multisetRoot C 0 = 0 by simp [multisetRoot], h, map_one]
  rfl

omit hC hζ in
/-- The sum of the components of a height. -/
theorem IsUpperHalf.sum_mem (m : ℕ) : (Algebra.TensorProduct.comm (RatFunc ℚ) _ _
    (∑ s ∈ Words.level I m, quasiFamily (genericParameter ℚ) C (multisetRoot C s)),
      ∑ s ∈ Words.level I m, p s) ∈ legRel ζ R := by
  rw [map_sum]
  exact sum_mk_mem fun s _ => hp.mem s

/-- `Δ(E_i) Θ = Θ Δ̄(E_i)`, with the factors exchanged. -/
theorem IsUpperHalf.E (i : I) (m : ℕ) :
    (1 ⊗ₜ latticeSpecialization.E k R ζ i) * ∑ s ∈ Words.level I (m + 1), p s +
        (RestrictedUq.E _ k ζ i 1 ⊗ₜ latticeSpecialization.K k R ζ (R.root i)) *
          ∑ s ∈ Words.level I m, p s =
      (∑ s ∈ Words.level I (m + 1), p s) * (1 ⊗ₜ latticeSpecialization.E k R ζ i) +
        (∑ s ∈ Words.level I m, p s) *
          (RestrictedUq.E _ k ζ i 1 ⊗ₜ latticeSpecialization.K k R ζ (-R.root i)) := by
  have hE := tmul_mem_legRel (one_mem (lusztigRel C ζ)) (E_mem_latticeRel (R := R) i)
  obtain ⟨h, h'⟩ := K_root_mem_latticeRel (R := R) (ζ := ζ) i
  have hK := tmul_mem_legRel (E_mem_lusztigRel i) h
  have hK' := tmul_mem_legRel (E_mem_lusztigRel i) h'
  refine (isSingleValued_legRel hC hζ).congr
    (mk_add_mem (mk_mul_mem hE (hp.sum_mem _)) (mk_mul_mem hK (hp.sum_mem _)))
    (mk_add_mem (mk_mul_mem (hp.sum_mem _) hE) (mk_mul_mem (hp.sum_mem _) hK')) ?_
  have h := congrArg (Algebra.TensorProduct.comm (RatFunc ℚ) _ _)
    ((isQuasiRMatrix_quasiFamily hC genericParameter_pow_ne_one).sum_level_E i m)
  simp only [map_add, map_mul, Algebra.TensorProduct.comm_tmul] at h
  exact h

/-- `Δ(F_i) Θ = Θ Δ̄(F_i)`, with the factors exchanged. -/
theorem IsUpperHalf.F (i : I) (m : ℕ) :
    (RestrictedUq.F _ k ζ i 1 ⊗ₜ 1) * ∑ s ∈ Words.level I (m + 1), p s +
        (RestrictedUq.K _ k ζ (-Finsupp.single i 1) ⊗ₜ latticeSpecialization.F k R ζ i) *
          ∑ s ∈ Words.level I m, p s =
      (∑ s ∈ Words.level I (m + 1), p s) * (RestrictedUq.F _ k ζ i 1 ⊗ₜ 1) +
        (∑ s ∈ Words.level I m, p s) *
          (RestrictedUq.K _ k ζ (Finsupp.single i 1) ⊗ₜ latticeSpecialization.F k R ζ i) := by
  have hF := tmul_mem_legRel (F_mem_lusztigRel i) (one_mem (latticeRel ζ R))
  have hK (μ : I →₀ ℤ) := tmul_mem_legRel (K_mem_lusztigRel μ)
    (F_mem_latticeRel (ζ := ζ) (R := R) i)
  refine (isSingleValued_legRel hC hζ).congr
    (mk_add_mem (mk_mul_mem hF (hp.sum_mem _)) (mk_mul_mem (hK _) (hp.sum_mem _)))
    (mk_add_mem (mk_mul_mem (hp.sum_mem _) hF) (mk_mul_mem (hp.sum_mem _) (hK _))) ?_
  have h := congrArg (Algebra.TensorProduct.comm (RatFunc ℚ) _ _)
    ((isQuasiRMatrix_quasiFamily hC genericParameter_pow_ne_one).sum_level_F i m)
  simp only [map_add, map_mul, Algebra.TensorProduct.comm_tmul] at h
  exact h

end Upper

end QuantumGroup.Uq

end
