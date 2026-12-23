/-
The coproduct formulas of the quasi-R-matrix at a unit of a commutative ring, on representations.
-/
import Canon.Lemmas.Hopf.SubalgebraTriple
import Canon.Lemmas.QuantumGroup.LusztigRep.TensorRep
import Canon.Lemmas.QuantumGroup.QuasiRFamily.FiniteType
import Canon.Lemmas.QuantumGroup.RepFd.QuasiLegs
import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.Lemmas.QuantumGroup.RestrictedOfRootLattice

/-!
# The coproduct formulas of the quasi-R-matrix at any unit

Let `Θ = (Θ_ν)` be the quasi-R-matrix at a unit `q` of a commutative ring `k`.  For three
representations of the quantum group of the root lattice at `q`, the parts of height `m` of
`(Δ ⊗ 1) Θ` and of `(1 ⊗ Δ) Θ` act on the triple tensor product as

* `∑ (Θ₁₃)_μ (K_(-ν) ⊗ Θ_ν)`, the sum over the heights `p + r = m` of `μ` and `ν`, and
* `∑ (Θ₁₃)_μ (Θ_ν ⊗ K_ν)`.

The identities hold in the tensor cube of the generic quantum group, in which the tensor cube of
Lusztig's integral form embeds, so they hold after specialisation also at roots of unity.

## Main results

* `QuantumGroup.RestrictedUq.IsQuasiRMatrix.sum_comul_fst`
* `QuantumGroup.RestrictedUq.IsQuasiRMatrix.sum_comul_snd`
* `QuantumGroup.RestrictedUq.tensorRep_comp_ofRootLattice`: restriction to the root lattice
  commutes with tensor products of representations.
-/

open scoped TensorProduct

namespace QuantumGroup

variable {I : Type*} [Fintype I] {C : CartanDatum I}

namespace Uq

section generic

variable [DecidableEq I] (C)

/-- The generic quantum group of the root lattice. -/
abbrev RootLatticeUq : Type _ :=
  Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)

/-- The first embedding into the tensor cube. -/
noncomputable abbrev tripleLeg₁ : RootLatticeUq C →ₐ[RatFunc ℚ]
    RootLatticeUq C ⊗[RatFunc ℚ] (RootLatticeUq C ⊗[RatFunc ℚ] RootLatticeUq C) :=
  Algebra.TensorProduct.includeLeft

/-- The second embedding into the tensor cube. -/
noncomputable abbrev tripleLeg₂ : RootLatticeUq C →ₐ[RatFunc ℚ]
    RootLatticeUq C ⊗[RatFunc ℚ] (RootLatticeUq C ⊗[RatFunc ℚ] RootLatticeUq C) :=
  Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeLeft

/-- The third embedding into the tensor cube. -/
noncomputable abbrev tripleLeg₃ : RootLatticeUq C →ₐ[RatFunc ℚ]
    RootLatticeUq C ⊗[RatFunc ℚ] (RootLatticeUq C ⊗[RatFunc ℚ] RootLatticeUq C) :=
  Algebra.TensorProduct.includeRight.comp Algebra.TensorProduct.includeRight

variable {C}

omit [Fintype I] [DecidableEq I] in
theorem commute_tripleLegs :
    (∀ x y, Commute ((tripleLeg₁ C) x) ((tripleLeg₂ C) y)) ∧ (∀ x y, Commute ((tripleLeg₁ C) x)
        ((tripleLeg₃ C) y)) ∧
      ∀ x y, Commute ((tripleLeg₂ C) x) ((tripleLeg₃ C) y) := by
  refine ⟨fun x y => ?_, fun x y => ?_, fun x y => ?_⟩ <;>
    simp [Commute, SemiconjBy]

omit [Fintype I] in
/-- A component of the family in the legs of two algebra maps. -/
theorem lift_quasiFamily {T : Type*} [Ring T] [Algebra (RatFunc ℚ) T]
    (φ ψ : (RootLatticeUq C) →ₐ[RatFunc ℚ] T) (h : ∀ x y, Commute (φ x) (ψ y)) (s : Multiset I) :
    Algebra.TensorProduct.lift φ ψ h
        (quasiFamily (genericParameter ℚ) C (multisetRoot C s)) =
      Words.quasiR (genericParameter ℚ) C (fun i => ψ (E _ _ _ i)) (fun i => φ (F _ _ _ i)) s := by
  have hc : ∀ t, Algebra.TensorProduct.lift φ ψ h (Algebra.TensorProduct.comm (RatFunc ℚ)
      (RootLatticeUq C) (RootLatticeUq C) t) =
      Algebra.TensorProduct.lift ψ φ (fun x y => (h y x).symm) t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [(h b a).eq]
    | add a b ha hb => simp only [map_add, ha, hb]
  rw [quasiFamily_multisetRoot, hc, Words.map_quasiR]
  simp

omit [Fintype I] [DecidableEq I] in
/-- The degree of a multiset is the sum of its roots. -/
theorem multisetRoot_eq (s : Multiset I) :
    (s.map (RootDatum.rootLattice C).root).sum = multisetRoot C s := rfl

/-- **`(Δ ⊗ 1) Θ` in the tensor cube of the generic quantum group**, the part of height `m`. -/
theorem sum_quasiFamily_comul_fst (hC : C.IsFiniteType) (m : ℕ) :
    ∑ s ∈ Words.level I m, Algebra.TensorProduct.assoc (RatFunc ℚ) (RatFunc ℚ) (RatFunc ℚ)
        (RootLatticeUq C) (RootLatticeUq C) (RootLatticeUq C)
        (Algebra.TensorProduct.map (comul (RatFunc ℚ) (genericParameter ℚ) _)
          (AlgHom.id (RatFunc ℚ) (RootLatticeUq C)) (quasiFamily (genericParameter ℚ) C
              (multisetRoot C s))) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        (∑ s ∈ Words.level I p.1, Algebra.TensorProduct.lift (tripleLeg₁ C) (tripleLeg₃ C)
            commute_tripleLegs.2.1
            (quasiFamily (genericParameter ℚ) C (multisetRoot C s))) *
          ∑ s ∈ Words.level I p.2, (tripleLeg₁ C) (K _ _ _ (-multisetRoot C s)) *
            Algebra.TensorProduct.lift (tripleLeg₂ C) (tripleLeg₃ C) commute_tripleLegs.2.2
              (quasiFamily (genericParameter ℚ) C (multisetRoot C s)) := by
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := commute_tripleLegs (C := C)
  have key := quasiLevel_comul_snd_rootLattice hC (fun n hn => genericParameter_pow_ne_one n hn)
    (tripleLeg₃ C) (tripleLeg₁ C) (tripleLeg₂ C) (fun x y => (h₁₃ y x).symm) (fun x y => (h₂₃ y
        x).symm) h₁₂ m
  unfold Words.quasiLevel at key
  refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) (key.trans
    (Finset.sum_congr rfl fun p _ => congrArg₂ (· * ·)
      (Finset.sum_congr rfl fun s _ => ?_) (Finset.sum_congr rfl fun s _ => ?_)))
  · rw [quasiFamily_multisetRoot]
    let f := ((Algebra.TensorProduct.assoc (RatFunc ℚ) (RatFunc ℚ) (RatFunc ℚ) (RootLatticeUq C)
        (RootLatticeUq C) (RootLatticeUq C)).toAlgHom.comp
      (Algebra.TensorProduct.map (comul (RatFunc ℚ) (genericParameter ℚ) _)
        (AlgHom.id (RatFunc ℚ) (RootLatticeUq C)))).comp (Algebra.TensorProduct.comm (RatFunc ℚ)
            (RootLatticeUq C) (RootLatticeUq C)).toAlgHom
    change f _ = _
    rw [Words.map_quasiR]
    congr 1
    · funext i
      simp [f, Algebra.TensorProduct.one_def]
    · funext i
      simp [f, comul_F, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.add_tmul,
        Algebra.TensorProduct.one_def]
  · exact (lift_quasiFamily _ _ _ s).symm
  · rw [lift_quasiFamily]
    refine (Words.quasiR_mul_right (g := fun μ => (tripleLeg₁ C) (K _ _ _ μ)) ?_ (fun μ ν => ?_)
      (fun μ j => h₁₃ _ _) (fun μ j => h₁₂ _ _)
      (fun i => -(RootDatum.rootLattice C).root i) s).trans ?_
    · rw [K_zero, map_one]
    · rw [← map_mul, K_mul_K]
    · rw [Multiset.sum_map_neg, multisetRoot_eq]

/-- **`(1 ⊗ Δ) Θ` in the tensor cube of the generic quantum group**, the part of height `m`. -/
theorem sum_quasiFamily_comul_snd (hC : C.IsFiniteType) (m : ℕ) :
    ∑ s ∈ Words.level I m, Algebra.TensorProduct.map (AlgHom.id (RatFunc ℚ) (RootLatticeUq C))
        (comul (RatFunc ℚ) (genericParameter ℚ) _)
        (quasiFamily (genericParameter ℚ) C (multisetRoot C s)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        (∑ s ∈ Words.level I p.1, Algebra.TensorProduct.lift (tripleLeg₁ C) (tripleLeg₃ C)
            commute_tripleLegs.2.1
            (quasiFamily (genericParameter ℚ) C (multisetRoot C s))) *
          ∑ s ∈ Words.level I p.2, (tripleLeg₃ C) (K _ _ _ (multisetRoot C s)) *
            Algebra.TensorProduct.lift (tripleLeg₁ C) (tripleLeg₂ C) commute_tripleLegs.1
              (quasiFamily (genericParameter ℚ) C (multisetRoot C s)) := by
  obtain ⟨h₁₂, h₁₃, h₂₃⟩ := commute_tripleLegs (C := C)
  have key := quasiLevel_comul_fst_rootLattice hC (fun n hn => genericParameter_pow_ne_one n hn)
    (tripleLeg₂ C) (tripleLeg₃ C) (tripleLeg₁ C) h₂₃ (fun x y => (h₁₂ y x).symm) (fun x y => (h₁₃ y
        x).symm) m
  unfold Words.quasiLevel at key
  refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) (key.trans
    (Finset.sum_congr rfl fun p _ => congrArg₂ (· * ·)
      (Finset.sum_congr rfl fun s _ => ?_) (Finset.sum_congr rfl fun s _ => ?_)))
  · rw [quasiFamily_multisetRoot]
    let f := (Algebra.TensorProduct.map (AlgHom.id (RatFunc ℚ) (RootLatticeUq C))
      (comul (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))).comp
        (Algebra.TensorProduct.comm (RatFunc ℚ) (RootLatticeUq C) (RootLatticeUq C)).toAlgHom
    change f _ = _
    rw [Words.map_quasiR]
    congr 1
    · funext i
      simp [f, comul_E, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.tmul_add, add_comm]
    · funext i
      simp [f, Algebra.TensorProduct.one_def]
  · exact (lift_quasiFamily _ _ _ s).symm
  · rw [lift_quasiFamily]
    refine Eq.trans ?_ ((Words.quasiR_mul_left (k := RatFunc ℚ) (q := genericParameter ℚ) (C := C)
      (a := fun i => (tripleLeg₂ C) (E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
          i)) (g := fun μ => (tripleLeg₃ C) (K (RatFunc ℚ) (genericParameter ℚ)
          (RootDatum.rootLattice C) μ)) ?_ (fun μ ν => ?_)
      (fun μ j => (h₂₃ _ _).symm) (RootDatum.rootLattice C).root
      (fun i => (tripleLeg₁ C) (F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i))
          s).trans ?_)
    · congr 1
      funext i
      exact (h₂₃ _ _).eq
    · rw [K_zero, map_one]
    · rw [← map_mul, K_mul_K]
    · rw [multisetRoot_eq]

omit [Fintype I] [DecidableEq I] in
/-- The embeddings of the tensor square are lifts of pairs of legs. -/
theorem lift_tripleLegs (t : (RootLatticeUq C) ⊗[RatFunc ℚ] (RootLatticeUq C)) :
    Algebra.TensorProduct.lift (tripleLeg₁ C) (tripleLeg₃ C) commute_tripleLegs.2.1 t =
        Algebra.TensorProduct.map (AlgHom.id (RatFunc ℚ) (RootLatticeUq C))
            Algebra.TensorProduct.includeRight t ∧
      (∀ c, (tripleLeg₁ C) c * Algebra.TensorProduct.lift (tripleLeg₂ C) (tripleLeg₃ C)
          commute_tripleLegs.2.2 t = c ⊗ₜ t) ∧
      ∀ c, (tripleLeg₃ C) c * Algebra.TensorProduct.lift (tripleLeg₁ C) (tripleLeg₂ C)
          commute_tripleLegs.1 t =
        Algebra.TensorProduct.map (AlgHom.id (RatFunc ℚ) (RootLatticeUq C))
            Algebra.TensorProduct.includeLeft t *
          (tripleLeg₃ C) c := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [Algebra.TensorProduct.tmul_mul_tmul]
  | add a b ha hb =>
    refine ⟨by simp only [map_add, ha.1, hb.1], fun c => ?_, fun c => ?_⟩
    · simp only [map_add, mul_add, ha.2.1, hb.2.1, TensorProduct.tmul_add]
    · simp only [map_add, mul_add, add_mul, ha.2.2, hb.2.2]

end generic

section integral

variable [DecidableEq I]


variable (C) in
/-- The element `K_μ` of the integral form of the root lattice. -/
noncomputable abbrev lusztigK (μ : I →₀ ℤ) : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) :=
  ⟨K _ _ _ μ, K_mem_lusztigForm μ⟩

/-- `(Δ ⊗ 1) Θ` in the tensor cube of the integral form, the part of height `m`. -/
theorem sum_integral_comul_fst (hC : C.IsFiniteType) (θ : Multiset I → (Uq.lusztigForm ℤ ℚ
    (RootDatum.rootLattice C)) ⊗[(laurentSubalgebra ℤ ℚ)] (Uq.lusztigForm ℤ ℚ
    (RootDatum.rootLattice C)))
    (hθ : haveI := isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ)
            (RootDatum.rootLattice C)
      ∀ s, ((Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))).tensorVal (K := RatFunc ℚ) (θ s) =
        quasiFamily (genericParameter ℚ) C (multisetRoot C s)) (m : ℕ) :
    haveI := isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
    haveI := free_lusztigForm hC (RootDatum.rootLattice C)
    ∑ s ∈ Words.level I m, TensorProduct.assoc (laurentSubalgebra ℤ ℚ) (Uq.lusztigForm ℤ ℚ
        (RootDatum.rootLattice C)) (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)) (Uq.lusztigForm ℤ
        ℚ (RootDatum.rootLattice C))
        (Algebra.TensorProduct.map (((Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))).comulRestrict
          (comul (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C))
          (comul_mem_range_tensorVal _)) (AlgHom.id (laurentSubalgebra ℤ ℚ) (Uq.lusztigForm ℤ ℚ
              (RootDatum.rootLattice C))) (θ s)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        (∑ s ∈ Words.level I p.1, Algebra.TensorProduct.map (AlgHom.id (laurentSubalgebra ℤ ℚ)
            (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)))
          (Algebra.TensorProduct.includeRight : (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))
              →ₐ[(laurentSubalgebra ℤ ℚ)] (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))
              ⊗[(laurentSubalgebra ℤ ℚ)] (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))) (θ s)) *
        ∑ s ∈ Words.level I p.2, lusztigK C (-multisetRoot C s) ⊗ₜ[(laurentSubalgebra ℤ ℚ)] θ s :=
            by
  have := isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
  have := free_lusztigForm hC (RootDatum.rootLattice C)
  refine ((Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))).tensorVal₃_injective (K := RatFunc ℚ) ?_
  simp only [map_sum, Subalgebra.tensorVal₃_mul, Subalgebra.tensorVal₃_assoc_map,
    Subalgebra.tensorVal₃_map_includeRight, Subalgebra.tensorVal₃_tmul, hθ]
  rw [sum_quasiFamily_comul_fst hC m]
  simp only [fun t => (lift_tripleLegs (C := C) t).1, fun t => (lift_tripleLegs (C := C) t).2.1]

/-- `(1 ⊗ Δ) Θ` in the tensor cube of the integral form, the part of height `m`. -/
theorem sum_integral_comul_snd (hC : C.IsFiniteType) (θ : Multiset I → (Uq.lusztigForm ℤ ℚ
    (RootDatum.rootLattice C)) ⊗[(laurentSubalgebra ℤ ℚ)] (Uq.lusztigForm ℤ ℚ
    (RootDatum.rootLattice C)))
    (hθ : haveI := isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ)
            (RootDatum.rootLattice C)
      ∀ s, ((Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))).tensorVal (K := RatFunc ℚ) (θ s) =
        quasiFamily (genericParameter ℚ) C (multisetRoot C s)) (m : ℕ) :
    haveI := isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
    haveI := free_lusztigForm hC (RootDatum.rootLattice C)
    ∑ s ∈ Words.level I m, Algebra.TensorProduct.map (AlgHom.id (laurentSubalgebra ℤ ℚ)
        (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)))
        (((Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))).comulRestrict (comul (RatFunc ℚ)
            (genericParameter ℚ) (RootDatum.rootLattice C))
          (comul_mem_range_tensorVal _)) (θ s) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        (∑ s ∈ Words.level I p.1, Algebra.TensorProduct.map (AlgHom.id (laurentSubalgebra ℤ ℚ)
            (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)))
          (Algebra.TensorProduct.includeRight : (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))
              →ₐ[(laurentSubalgebra ℤ ℚ)] (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))
              ⊗[(laurentSubalgebra ℤ ℚ)] (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))) (θ s)) *
        ∑ s ∈ Words.level I p.2, Algebra.TensorProduct.map (AlgHom.id (laurentSubalgebra ℤ ℚ)
            (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)))
            (Algebra.TensorProduct.includeLeft : (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))
                →ₐ[(laurentSubalgebra ℤ ℚ)] (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))
                ⊗[(laurentSubalgebra ℤ ℚ)] (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))) (θ s) *
          ((1 : (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))) ⊗ₜ[(laurentSubalgebra ℤ ℚ)] ((1 :
              (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))) ⊗ₜ[(laurentSubalgebra ℤ ℚ)] lusztigK
              C (multisetRoot C s))) := by
  have := isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
  have := free_lusztigForm hC (RootDatum.rootLattice C)
  refine ((Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C))).tensorVal₃_injective (K := RatFunc ℚ) ?_
  simp only [map_sum, Subalgebra.tensorVal₃_mul, Subalgebra.tensorVal₃_map_comul,
    Subalgebra.tensorVal₃_map_includeRight, Subalgebra.tensorVal₃_map_includeLeft,
    Subalgebra.tensorVal₃_tmul, Subalgebra.tensorVal_tmul, hθ]
  rw [sum_quasiFamily_comul_snd hC m]
  simp only [fun t => (lift_tripleLegs (C := C) t).1, fun t => (lift_tripleLegs (C := C) t).2.2]
  rfl

end integral

end Uq

namespace RestrictedUq

section specialise

open Hopf

variable {k : Type*} [CommRing k] {q : kˣ} {V W X : Type*} [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup X] [Module k X]
  {Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice C) k q ⊗[k]
    RestrictedUq (RootDatum.rootLattice C) k q}

/-- Every component of the quasi-R-matrix at `q` comes from an element of the tensor square of the
integral form with the component at a formal parameter as its value. -/
theorem IsQuasiRMatrix.exists_integral [DecidableEq I] (hC : C.IsFiniteType)
    (h : IsQuasiRMatrix C k q Θ) (ν : I →₀ ℤ) :
    letI := specializationAlgebra k q
    haveI := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
    ∃ θ : Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C) ⊗[laurentSubalgebra ℤ ℚ]
        Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C),
      (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)).tensorVal (K := RatFunc ℚ) θ =
          Uq.quasiFamily (genericParameter ℚ) C ν ∧
        (Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)).inclTensor k θ = Θ ν := by
  let _ := specializationAlgebra k q
  have := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
  obtain ⟨Θ₀, h₀, hν⟩ := h.exists_isSpecialization hC
  obtain ⟨n, x, y, -, h1, h2⟩ := hν ν
  have hq : ∀ n : ℕ, n ≠ 0 → genericParameter ℚ ^ n ≠ 1 := fun n hn =>
    Uq.genericParameter_pow_ne_one n hn
  rw [h₀.eq hC hq (Uq.isQuasiRMatrix_quasiFamily hC hq)] at h1
  refine ⟨∑ s, x s ⊗ₜ y s, ?_, ?_⟩
  · rw [h1, map_sum]
    rfl
  · rw [h2, map_sum]
    rfl

variable [DecidableEq I] (ρ : RestrictedUq (RootDatum.rootLattice C) k q →ₐ[k] Module.End k V)
  (σ : RestrictedUq (RootDatum.rootLattice C) k q →ₐ[k] Module.End k W)
  (τ : RestrictedUq (RootDatum.rootLattice C) k q →ₐ[k] Module.End k X)

/-- **`(Δ ⊗ 1) Θ` on representations at any unit**, the part of height `m`. -/
theorem IsQuasiRMatrix.sum_comul_fst (hC : C.IsFiniteType) (h : IsQuasiRMatrix C k q Θ) (m : ℕ) :
    (TensorProduct.assoc k V W X).toLinearMap ∘ₗ
        (∑ s ∈ Words.level I m,
          extTensorRep (tensorRep hC ρ σ) τ (Θ (Uq.multisetRoot C s))) =
      (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        (∑ s ∈ Words.level I p.1, extTensorRep ρ (extTensorRep σ τ)
          (Algebra.TensorProduct.map (AlgHom.id k (RestrictedUq (RootDatum.rootLattice C) k q))
            Algebra.TensorProduct.includeRight (Θ (Uq.multisetRoot C s)))) *
        ∑ s ∈ Words.level I p.2, TensorProduct.map (ρ (K _ k q (-Uq.multisetRoot C s)))
          (extTensorRep σ τ (Θ (Uq.multisetRoot C s)))) ∘ₗ
        (TensorProduct.assoc k V W X).toLinearMap := by
  let _ := specializationAlgebra k q
  have := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
  have := Uq.free_lusztigForm hC (RootDatum.rootLattice C)
  choose θ hθ hθ' using fun s => h.exists_integral hC (Uq.multisetRoot C s)
  let S := Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)
  let ρ' : k ⊗[laurentSubalgebra ℤ ℚ] S →ₐ[k] Module.End k V := ρ
  let σ' : k ⊗[laurentSubalgebra ℤ ℚ] S →ₐ[k] Module.End k W := σ
  let τ' : k ⊗[laurentSubalgebra ℤ ℚ] S →ₐ[k] Module.End k X := τ
  let Δ := Uq.comul (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
  let e := (TensorProduct.assoc k V W X).toLinearMap
  have key : e ∘ₗ (∑ s ∈ Words.level I m, extTensorRep
      (S.tensorRep Δ (Uq.comul_mem_range_tensorVal _) ρ' σ') τ' (S.inclTensor k (θ s))) =
      S.tripleRep ρ' σ' τ' (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        (∑ s ∈ Words.level I p.1, Algebra.TensorProduct.map (AlgHom.id (laurentSubalgebra ℤ ℚ) S)
          (Algebra.TensorProduct.includeRight : S →ₐ[laurentSubalgebra ℤ ℚ]
            S ⊗[laurentSubalgebra ℤ ℚ] S) (θ s)) *
        ∑ s ∈ Words.level I p.2, Uq.lusztigK C (-Uq.multisetRoot C s) ⊗ₜ θ s) ∘ₗ e := by
    rw [← Uq.sum_integral_comul_fst hC θ hθ m, map_sum (S.tripleRep ρ' σ' τ')]
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum e]
    exact Finset.sum_congr rfl fun s _ => LinearMap.congr_fun (S.assoc_comp_extTensorRep Δ
      (Uq.comul_mem_range_tensorVal _) ρ' σ' τ' (θ s)) x
  simp only [map_sum, Subalgebra.tripleRep_mul, Subalgebra.tripleRep_map_includeRight,
    Subalgebra.tripleRep_tmul] at key
  simp only [← hθ']
  exact key

set_option maxHeartbeats 400000 in
/-- **`(1 ⊗ Δ) Θ` on representations at any unit**, the part of height `m`. -/
theorem IsQuasiRMatrix.sum_comul_snd (hC : C.IsFiniteType) (h : IsQuasiRMatrix C k q Θ) (m : ℕ) :
    ∑ s ∈ Words.level I m, extTensorRep ρ (tensorRep hC σ τ) (Θ (Uq.multisetRoot C s)) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        (∑ s ∈ Words.level I p.1, extTensorRep ρ (extTensorRep σ τ)
          (Algebra.TensorProduct.map (AlgHom.id k (RestrictedUq (RootDatum.rootLattice C) k q))
            Algebra.TensorProduct.includeRight (Θ (Uq.multisetRoot C s)))) *
        ∑ s ∈ Words.level I p.2, extTensorRep ρ (extTensorRep σ τ)
            (Algebra.TensorProduct.map (AlgHom.id k (RestrictedUq (RootDatum.rootLattice C) k q))
              Algebra.TensorProduct.includeLeft (Θ (Uq.multisetRoot C s))) *
          TensorProduct.map 1 (TensorProduct.map 1 (τ (K _ k q (Uq.multisetRoot C s)))) := by
  let _ := specializationAlgebra k q
  have := Uq.isScalarTower (laurentSubalgebra ℤ ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
  have := Uq.free_lusztigForm hC (RootDatum.rootLattice C)
  choose θ hθ hθ' using fun s => h.exists_integral hC (Uq.multisetRoot C s)
  let S := Uq.lusztigForm ℤ ℚ (RootDatum.rootLattice C)
  let ρ' : k ⊗[laurentSubalgebra ℤ ℚ] S →ₐ[k] Module.End k V := ρ
  let σ' : k ⊗[laurentSubalgebra ℤ ℚ] S →ₐ[k] Module.End k W := σ
  let τ' : k ⊗[laurentSubalgebra ℤ ℚ] S →ₐ[k] Module.End k X := τ
  let Δ := Uq.comul (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)
  have key : (∑ s ∈ Words.level I m, extTensorRep ρ'
      (S.tensorRep Δ (Uq.comul_mem_range_tensorVal _) σ' τ') (S.inclTensor k (θ s))) =
      S.tripleRep ρ' σ' τ' (∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        (∑ s ∈ Words.level I p.1, Algebra.TensorProduct.map (AlgHom.id (laurentSubalgebra ℤ ℚ) S)
          (Algebra.TensorProduct.includeRight : S →ₐ[laurentSubalgebra ℤ ℚ]
            S ⊗[laurentSubalgebra ℤ ℚ] S) (θ s)) *
        ∑ s ∈ Words.level I p.2, Algebra.TensorProduct.map (AlgHom.id (laurentSubalgebra ℤ ℚ) S)
            (Algebra.TensorProduct.includeLeft : S →ₐ[laurentSubalgebra ℤ ℚ]
              S ⊗[laurentSubalgebra ℤ ℚ] S) (θ s) *
          ((1 : S) ⊗ₜ ((1 : S) ⊗ₜ Uq.lusztigK C (Uq.multisetRoot C s)))) := by
    rw [← Uq.sum_integral_comul_snd hC θ hθ m, map_sum (S.tripleRep ρ' σ' τ')]
    exact Finset.sum_congr rfl fun s _ => S.extTensorRep_tensorRep Δ
      (Uq.comul_mem_range_tensorVal _) ρ' σ' τ' (θ s)
  simp only [map_sum, Subalgebra.tripleRep_mul, Subalgebra.tripleRep_map_includeRight,
    Subalgebra.tripleRep_map_includeLeft, Subalgebra.tripleRep_tmul, Subalgebra.pairRep_tmul,
    ← Algebra.TensorProduct.one_def, map_one] at key
  simp only [← hθ']
  exact key

omit [DecidableEq I] in
/-- Restriction to the root lattice commutes with tensor products of representations. -/
theorem tensorRep_comp_ofRootLattice (hC : C.IsFiniteType) {Λ : Type*} [AddCommGroup Λ]
    (R : LatticeDatum C Λ) (ρ : RestrictedUq R k q →ₐ[k] Module.End k V)
    (σ : RestrictedUq R k q →ₐ[k] Module.End k W) :
    (tensorRep hC ρ σ).comp (ofRootLattice R k q) =
      tensorRep hC (ρ.comp (ofRootLattice R k q)) (σ.comp (ofRootLattice R k q)) := by
  refine AlgHom.ext_of_adjoin_eq_top
    (adjoin_generators (RootDatum.rootLattice C) k q) fun a ha => ?_
  rcases ha with (⟨⟨i, n⟩, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | ⟨μ, rfl⟩
  · rw [AlgHom.comp_apply, ofRootLattice_E, tensorRep_E, tensorRep_E]
    simp only [AlgHom.comp_apply, map_mul, map_pow, ofRootLattice_E, ofRootLattice_K,
      Uq.rootSum_root]
  · rw [AlgHom.comp_apply, ofRootLattice_F, tensorRep_F, tensorRep_F]
    simp only [AlgHom.comp_apply, map_mul, map_pow, ofRootLattice_F, ofRootLattice_K, map_neg,
      Uq.rootSum_root]
  · rw [AlgHom.comp_apply, ofRootLattice_K, tensorRep_K, tensorRep_K]
    simp only [AlgHom.comp_apply, ofRootLattice_K]

end specialise

end RestrictedUq

end QuantumGroup
