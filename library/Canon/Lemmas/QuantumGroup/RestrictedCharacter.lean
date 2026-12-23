/-
Generators and sign characters of the restricted quantum group.
-/
import Canon.QuantumGroup.Restricted
import Canon.Lemmas.QuantumGroup.SmallModules
import Canon.Lemmas.QuantumGroup.DividedPower
import Canon.Lemmas.QuantumGroup.IntegralFormHopf
import Canon.Lemmas.QuantumGroup.RestrictedRelations

/-!
# Generators and sign characters of the restricted quantum group

Let `U` be the restricted quantum group `RestrictedUq R B ζ` at a unit `ζ` of a commutative
ring `B`.

* `RestrictedUq.adjoin_generators`: `U` is generated over `B` by the divided powers `E_i^(n)`,
  `F_i^(n)` and the elements `K_μ`; hence a submodule stable under these is stable under `U`
  (`RestrictedUq.map_mem_of_generators`) and an algebra map out of `U` is determined by its
  values on them (`RestrictedUq.algHom_ext`).
* `RestrictedUq.signHom R B ζ s`: the sign character attached to an additive map `s : Λ → ℤ`,
  with `E_i^(n), F_i^(n) ↦ 0` for `n ≠ 0` and `K_μ ↦ (-1) ^ s μ`.  It comes from the sign
  character of the generic quantum group, which takes values in `ℤ[X, X⁻¹]` on Lusztig's
  integral form (`Uq.signHom_mem_range`, `Uq.integralSignHom`).
* `RestrictedUq.E_mul_F_comm`, `RestrictedUq.qSerre_E`, `RestrictedUq.qSerre_F`: the remaining
  Drinfeld–Jimbo relations among `E_i^(1)`, `F_i^(1)` in `U`.
* `RestrictedUq.ofUq R k ζ hζ`: for a field `k` and `ζ_i ≠ ζ_i⁻¹`, the algebra map from the
  quantum group `U_ζ` to `U` with `E_i ↦ E_i^(1)`, `F_i ↦ F_i^(1)`, `K_μ ↦ K_μ`.
-/

namespace QuantumGroup

open TensorProduct

section Integral

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {k : Type*} [Field k]
  (q : kˣ) (R : LatticeDatum C Λ) (A : Type*) [CommRing A] [Algebra A k]

/-- The sign characters of the quantum group take values in the image of the coefficient ring
on Lusztig's integral form. -/
theorem Uq.signHom_mem_range (s : Λ →+ ℤ) {u : Uq k q R} (hu : u ∈ Uq.lusztigFormOver A q R) :
    Uq.signHom q R s u ∈ (algebraMap A k).range := by
  have h : Uq.lusztigFormOver A q R ≤
      Subalgebra.comap ((Uq.signHom q R s).restrictScalars A) ⊥ := by
    refine Algebra.adjoin_le ?_
    rintro x ((⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨μ, rfl⟩)
    · change Uq.signHom q R s _ ∈ (⊥ : Subalgebra A k)
      rw [map_dividedPower, Uq.signHom_E]
      rcases n with _ | n
      · rw [dividedPower_zero]
        exact Subalgebra.one_mem _
      · rw [dividedPowerB, pow_succ, mul_zero, smul_zero]
        exact Subalgebra.zero_mem _
    · change Uq.signHom q R s _ ∈ (⊥ : Subalgebra A k)
      rw [map_dividedPower, Uq.signHom_F]
      rcases n with _ | n
      · rw [dividedPower_zero]
        exact Subalgebra.one_mem _
      · rw [dividedPowerB, pow_succ, mul_zero, smul_zero]
        exact Subalgebra.zero_mem _
    · change Uq.signHom q R s _ ∈ (⊥ : Subalgebra A k)
      rw [Uq.signHom_K]
      rcases Int.even_or_odd (s μ) with h | h
      · rw [h.neg_one_zpow, Units.val_one]
        exact Subalgebra.one_mem _
      · rw [h.neg_one_zpow, Units.val_neg, Units.val_one]
        exact Subalgebra.neg_mem _ (Subalgebra.one_mem _)
  exact Algebra.mem_bot.mp (h hu)

/-- The sign character of Lusztig's integral form over `A`, with values in `A`, for a
coefficient ring `A` that embeds in the ground field. -/
noncomputable def Uq.integralSignHom (hinj : Function.Injective (algebraMap A k)) (s : Λ →+ ℤ) :
    Uq.lusztigFormOver A q R →ₐ[A] A :=
  (Algebra.botEquivOfInjective hinj).toAlgHom.comp
    ((((Uq.signHom q R s).restrictScalars A).comp (Uq.lusztigFormOver A q R).val).codRestrict ⊥
      fun u => Algebra.mem_bot.mpr (Uq.signHom_mem_range q R A s u.2))

/-- The integral sign character is the restriction of the sign character. -/
theorem Uq.algebraMap_integralSignHom (hinj : Function.Injective (algebraMap A k)) (s : Λ →+ ℤ)
    (u : Uq.lusztigFormOver A q R) :
    algebraMap A k (Uq.integralSignHom q R A hinj s u) = Uq.signHom q R s (u : Uq k q R) := by
  rw [Uq.integralSignHom, AlgHom.comp_apply]
  exact congrArg Subtype.val ((Algebra.botEquivOfInjective hinj).symm_apply_apply _)

end Integral

namespace RestrictedUq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The restricted quantum group at `ζ` is generated, as an algebra over `B`, by the divided
powers `E_i^(n)`, `F_i^(n)` and the elements `K_μ`. -/
theorem adjoin_generators :
    Algebra.adjoin B (Set.range (fun p : I × ℕ => E R B ζ p.1 p.2) ∪
      Set.range (fun p : I × ℕ => F R B ζ p.1 p.2) ∪ Set.range (K R B ζ)) = ⊤ :=
  letI := specializationAlgebra B ζ
  by
  set S := Algebra.adjoin B (Set.range (fun p : I × ℕ => E R B ζ p.1 p.2) ∪
      Set.range (fun p : I × ℕ => F R B ζ p.1 p.2) ∪ Set.range (K R B ζ)) with hS
  have key : ∀ (u : Uq (RatFunc ℚ) (genericParameter ℚ) R)
      (hu : u ∈ Uq.lusztigForm ℤ ℚ R),
      ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ]
        (⟨u, hu⟩ : Uq.lusztigForm ℤ ℚ R) : RestrictedUq R B ζ) ∈ S := by
    intro u hu
    refine Algebra.adjoin_induction (p := fun u hu =>
      ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ]
        (⟨u, hu⟩ : Uq.lusztigForm ℤ ℚ R) : RestrictedUq R B ζ) ∈ S) ?_ ?_ ?_ ?_ hu
    · rintro x ((⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨μ, rfl⟩)
      · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨(i, n), rfl⟩))
      · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨(i, n), rfl⟩))
      · exact Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)
    · intro a
      have h : ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ]
          (algebraMap (laurentSubalgebra ℤ ℚ)
            (Uq.lusztigForm ℤ ℚ R) a) :
          B ⊗[laurentSubalgebra ℤ ℚ]
            Uq.lusztigForm ℤ ℚ R) =
          algebraMap B _ (algebraMap (laurentSubalgebra ℤ ℚ) B a) := by
        rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_eq_smul_one a,
          Algebra.algebraMap_eq_smul_one a, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        rfl
      exact h ▸ Subalgebra.algebraMap_mem S _
    · intro x y hx hy h1 h2
      have e := TensorProduct.tmul_add (R := laurentSubalgebra ℤ ℚ) (1 : B)
        (⟨x, hx⟩ : Uq.lusztigForm ℤ ℚ R) ⟨y, hy⟩
      exact (congrArg (fun t : RestrictedUq R B ζ => t ∈ S) e).mpr (S.add_mem h1 h2)
    · intro x y hx hy h1 h2
      have h : ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ]
            (⟨x, hx⟩ : Uq.lusztigForm ℤ ℚ R)) *
          ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ]
            (⟨y, hy⟩ : Uq.lusztigForm ℤ ℚ R)) =
          (1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ]
            ((⟨x, hx⟩ : Uq.lusztigForm ℤ ℚ R) * ⟨y, hy⟩) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one]
      exact (congrArg (fun t : RestrictedUq R B ζ => t ∈ S) h.symm).mpr (S.mul_mem h1 h2)
  have all : ∀ w : B ⊗[laurentSubalgebra ℤ ℚ]
      Uq.lusztigForm ℤ ℚ R,
      (w : RestrictedUq R B ζ) ∈ S := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => exact S.zero_mem
    | tmul b u =>
      have h : (b ⊗ₜ[laurentSubalgebra ℤ ℚ] u :
          B ⊗[laurentSubalgebra ℤ ℚ]
            Uq.lusztigForm ℤ ℚ R) =
          b • ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] u) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [h]
      exact S.smul_mem (key u.1 u.2) b
    | add w₁ w₂ h₁ h₂ => exact S.add_mem h₁ h₂
  exact eq_top_iff.mpr fun w _ => all w

/-- A submodule of a representation of the restricted quantum group that is stable under the
divided powers `E_i^(n)`, `F_i^(n)` and the elements `K_μ` is stable under the whole algebra. -/
theorem map_mem_of_generators {V : Type*} [AddCommGroup V] [Module B V]
    (ρ : RestrictedUq R B ζ →ₐ[B] Module.End B V) (P : Submodule B V)
    (hE : ∀ i n, ∀ w ∈ P, ρ (E R B ζ i n) w ∈ P) (hF : ∀ i n, ∀ w ∈ P, ρ (F R B ζ i n) w ∈ P)
    (hK : ∀ μ, ∀ w ∈ P, ρ (K R B ζ μ) w ∈ P) (u : RestrictedUq R B ζ) {w : V} (hw : w ∈ P) :
    ρ u w ∈ P := by
  let S : Subalgebra B (RestrictedUq R B ζ) :=
    { carrier := {u | ∀ w ∈ P, ρ u w ∈ P}
      mul_mem' := fun {a b} ha hb w hw => by
        rw [map_mul, Module.End.mul_apply]
        exact ha _ (hb w hw)
      one_mem' := fun w hw => by
        rw [map_one, Module.End.one_apply]
        exact hw
      add_mem' := fun {a b} ha hb w hw => by
        rw [map_add, LinearMap.add_apply]
        exact P.add_mem (ha w hw) (hb w hw)
      zero_mem' := fun w _ => by
        rw [map_zero, LinearMap.zero_apply]
        exact P.zero_mem
      algebraMap_mem' := fun b w hw => by
        rw [AlgHom.commutes, Module.algebraMap_end_apply]
        exact P.smul_mem b hw }
  have hS : Algebra.adjoin B (Set.range (fun p : I × ℕ => E R B ζ p.1 p.2) ∪
      Set.range (fun p : I × ℕ => F R B ζ p.1 p.2) ∪ Set.range (K R B ζ)) ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro x ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨μ, rfl⟩)
    · exact hE p.1 p.2
    · exact hF p.1 p.2
    · exact hK μ
  rw [adjoin_generators] at hS
  exact hS Algebra.mem_top w hw

/-- Two algebra maps out of the restricted quantum group that agree on the divided powers
`E_i^(n)`, `F_i^(n)` and on the elements `K_μ` are equal. -/
theorem algHom_ext {D : Type*} [Semiring D] [Algebra B D] {f g : RestrictedUq R B ζ →ₐ[B] D}
    (hE : ∀ i n, f (E R B ζ i n) = g (E R B ζ i n))
    (hF : ∀ i n, f (F R B ζ i n) = g (F R B ζ i n)) (hK : ∀ μ, f (K R B ζ μ) = g (K R B ζ μ)) :
    f = g := by
  refine AlgHom.ext_of_adjoin_eq_top (adjoin_generators R B ζ) ?_
  rintro x ((⟨p, rfl⟩ | ⟨p, rfl⟩) | ⟨μ, rfl⟩)
  · exact hE p.1 p.2
  · exact hF p.1 p.2
  · exact hK μ

end RestrictedUq

namespace RestrictedUq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  (B : Type*) [CommRing B] (ζ : Bˣ) (s : Λ →+ ℤ)

/-- The sign character of the restricted quantum group at `ζ` attached to an additive map
`s : Λ → ℤ`: the algebra map to `B` that kills the divided powers `E_i^(n)`, `F_i^(n)` with
`n ≠ 0` and sends `K_μ` to `(-1) ^ s μ`. -/
noncomputable def signHom : RestrictedUq R B ζ →ₐ[B] B :=
  letI := specializationAlgebra B ζ
  (Algebra.TensorProduct.lift (Algebra.ofId B B)
    ((Algebra.ofId (laurentSubalgebra ℤ ℚ) B).comp
      (Uq.integralSignHom (genericParameter ℚ) R (laurentSubalgebra ℤ ℚ)
        Subtype.val_injective s))
    (fun _ _ => Commute.all _ _) :
    B ⊗[laurentSubalgebra ℤ ℚ]
      Uq.lusztigForm ℤ ℚ R →ₐ[B] B)

/-- The value of the sign character on `1 ⊗ u`. -/
theorem signHom_one_tmul
    (u : Uq.lusztigForm ℤ ℚ R) :
    letI := specializationAlgebra B ζ
    signHom R B ζ s ((1 : B) ⊗ₜ[laurentSubalgebra ℤ ℚ] u) =
      algebraMap (laurentSubalgebra ℤ ℚ) B
        (Uq.integralSignHom (genericParameter ℚ) R (laurentSubalgebra ℤ ℚ)
          Subtype.val_injective s u) :=
  letI := specializationAlgebra B ζ
  (Algebra.TensorProduct.lift_tmul _ _ _ (1 : B) u).trans (by
    rw [map_one, one_mul]
    rfl)

/-- The sign character kills the divided powers `E_i^(n)`, `n ≠ 0`. -/
theorem signHom_E (i : I) {n : ℕ} (hn : n ≠ 0) : signHom R B ζ s (E R B ζ i n) = 0 := by
  refine (signHom_one_tmul R B ζ s _).trans ?_
  have h : Uq.integralSignHom (genericParameter ℚ) R (laurentSubalgebra ℤ ℚ)
      Subtype.val_injective s ⟨_, Uq.dividedPower_E_mem_lusztigForm i n⟩ = 0 := by
    apply Subtype.val_injective
    refine (Uq.algebraMap_integralSignHom (genericParameter ℚ) R
      (laurentSubalgebra ℤ ℚ) Subtype.val_injective s _).trans ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [map_dividedPower, Uq.signHom_E, dividedPowerB, pow_succ, mul_zero, smul_zero]
    rfl
  exact (congrArg _ h).trans (map_zero _)

/-- The sign character kills the divided powers `F_i^(n)`, `n ≠ 0`. -/
theorem signHom_F (i : I) {n : ℕ} (hn : n ≠ 0) : signHom R B ζ s (F R B ζ i n) = 0 := by
  refine (signHom_one_tmul R B ζ s _).trans ?_
  have h : Uq.integralSignHom (genericParameter ℚ) R (laurentSubalgebra ℤ ℚ)
      Subtype.val_injective s ⟨_, Uq.dividedPower_F_mem_lusztigForm i n⟩ = 0 := by
    apply Subtype.val_injective
    refine (Uq.algebraMap_integralSignHom (genericParameter ℚ) R
      (laurentSubalgebra ℤ ℚ) Subtype.val_injective s _).trans ?_
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [map_dividedPower, Uq.signHom_F, dividedPowerB, pow_succ, mul_zero, smul_zero]
    rfl
  exact (congrArg _ h).trans (map_zero _)

/-- The sign character sends `K_μ` to `(-1) ^ s μ`. -/
theorem signHom_K (μ : Λ) :
    signHom R B ζ s (K R B ζ μ) = (((-1 : Bˣ) ^ s μ : Bˣ) : B) := by
  refine (signHom_one_tmul R B ζ s _).trans ?_
  have h : Uq.integralSignHom (genericParameter ℚ) R (laurentSubalgebra ℤ ℚ)
      Subtype.val_injective s ⟨_, Uq.K_mem_lusztigForm μ⟩ =
        (((-1 : (laurentSubalgebra ℤ ℚ)ˣ) ^ s μ :
          (laurentSubalgebra ℤ ℚ)ˣ) :
          laurentSubalgebra ℤ ℚ) := by
    apply Subtype.val_injective
    refine (Uq.algebraMap_integralSignHom (genericParameter ℚ) R
      (laurentSubalgebra ℤ ℚ) Subtype.val_injective s _).trans ?_
    rw [Uq.signHom_K]
    rcases Int.even_or_odd (s μ) with h | h
    · rw [h.neg_one_zpow, h.neg_one_zpow]
      rfl
    · rw [h.neg_one_zpow, h.neg_one_zpow]
      rfl
  refine (congrArg _ h).trans ?_
  rcases Int.even_or_odd (s μ) with h | h
  · rw [h.neg_one_zpow, h.neg_one_zpow, Units.val_one, Units.val_one, map_one]
  · rw [h.neg_one_zpow, h.neg_one_zpow, Units.val_neg, Units.val_neg, Units.val_one,
      Units.val_one, map_neg, map_one]

end RestrictedUq

namespace RestrictedUq

/-! ### The map from the quantum group at `ζ` -/

section Serre

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  (B : Type*) [CommRing B] (ζ : Bˣ)

/-- The map from the integral form carries the quantum Serre elements at the powers of the
parameter `X` to the quantum Serre elements at the powers of `ζ`. -/
theorem ofLusztigForm_qSerre (d n : ℕ) (x y : Uq.lusztigForm ℤ ℚ R) :
    ofLusztigForm R B ζ (qSerre (laurentSubalgebra ℤ ℚ) (parameterUnit ^ d) n x y) =
      qSerre B (ζ ^ d) n (ofLusztigForm R B ζ x) (ofLusztigForm R B ζ y) := by
  simp only [qSerre, map_sum, ofLusztigForm_smul, map_mul, map_pow, map_neg, map_one,
    map_qBinomial, map_parameterUnit]

/-- The quantum Serre elements of the integral form, with coefficients in `ℤ[X, X⁻¹]`, are
those of the quantum group over `ℚ(X)`. -/
theorem coe_qSerre_lusztigForm (d n : ℕ) (x y : Uq.lusztigForm ℤ ℚ R) :
    ((qSerre (laurentSubalgebra ℤ ℚ) (parameterUnit ^ d) n x y : Uq.lusztigForm ℤ ℚ R) :
        Uq (RatFunc ℚ) (genericParameter ℚ) R) =
      qSerre (RatFunc ℚ) (genericParameter ℚ ^ d) n
        (x : Uq (RatFunc ℚ) (genericParameter ℚ) R)
        (y : Uq (RatFunc ℚ) (genericParameter ℚ) R) := by
  have h := map_qSerre (Uq.lusztigForm ℤ ℚ R).val (parameterUnit ^ d) n x y
  refine h.trans ?_
  unfold qSerre
  refine Finset.sum_congr rfl fun l _ => ?_
  refine (algebraMap_smul (RatFunc ℚ)
    ((-1 : laurentSubalgebra ℤ ℚ) ^ l * qBinomial (parameterUnit ^ d) n l) _).symm.trans ?_
  congr 1
  change (((-1 : laurentSubalgebra ℤ ℚ) ^ l * qBinomial (parameterUnit ^ d) n l :
    laurentSubalgebra ℤ ℚ) : RatFunc ℚ) = _
  rw [parameterUnit, Subalgebra.coe_mul, coe_qBinomial_unitOfMem]
  simp

/-- `E_i F_j = F_j E_i` in the restricted quantum group, for `i ≠ j`. -/
theorem E_mul_F_comm {i j : I} (hij : i ≠ j) :
    E R B ζ i 1 * F R B ζ j 1 = F R B ζ j 1 * E R B ζ i 1 := by
  have h : (⟨dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) 1,
          Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, 1, rfl⟩))⟩ :
      Uq.lusztigForm ℤ ℚ R) *
        ⟨dividedPowerB (genericParameter ℚ ^ C.d j)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) R j) 1,
            Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, 1, rfl⟩))⟩ =
      ⟨dividedPowerB (genericParameter ℚ ^ C.d j)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) R j) 1,
            Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, 1, rfl⟩))⟩ *
        ⟨dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) 1,
            Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, 1, rfl⟩))⟩ := by
    apply Subtype.ext
    change dividedPowerB (genericParameter ℚ ^ C.d i)
          (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) 1 *
        dividedPowerB (genericParameter ℚ ^ C.d j)
          (Uq.F (RatFunc ℚ) (genericParameter ℚ) R j) 1 =
      dividedPowerB (genericParameter ℚ ^ C.d j) (Uq.F (RatFunc ℚ) (genericParameter ℚ) R j) 1 *
        dividedPowerB (genericParameter ℚ ^ C.d i) (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) 1
    rw [dividedPower_one, dividedPower_one, Uq.E_mul_F_comm hij]
  have h2 := congrArg (ofLusztigForm R B ζ) h
  rw [map_mul, map_mul] at h2
  exact h2

/-- The quantum Serre relation between `E_i` and `E_j` in the restricted quantum group, for
`i ≠ j`, at `ζ_i = ζ ^ d_i`. -/
theorem qSerre_E {i j : I} (hij : i ≠ j) :
    qSerre B (ζ ^ C.d i) (C.serreExp i j) (E R B ζ i 1) (E R B ζ j 1) = 0 := by
  have h : qSerre (laurentSubalgebra ℤ ℚ) (parameterUnit ^ C.d i) (C.serreExp i j)
      (⟨dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) 1,
          Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, 1, rfl⟩))⟩ : Uq.lusztigForm ℤ ℚ R)
      ⟨dividedPowerB (genericParameter ℚ ^ C.d j)
        (Uq.E (RatFunc ℚ) (genericParameter ℚ) R j) 1,
          Algebra.subset_adjoin (Or.inl (Or.inl ⟨j, 1, rfl⟩))⟩ = 0 := by
    apply Subtype.ext
    rw [coe_qSerre_lusztigForm]
    change qSerre (RatFunc ℚ) (genericParameter ℚ ^ C.d i) (C.serreExp i j)
      (dividedPowerB (genericParameter ℚ ^ C.d i) (Uq.E (RatFunc ℚ) (genericParameter ℚ) R i) 1)
      (dividedPowerB (genericParameter ℚ ^ C.d j) (Uq.E (RatFunc ℚ) (genericParameter ℚ) R j) 1) =
        0
    rw [dividedPower_one, dividedPower_one, Uq.qSerre_E hij]
  have h2 := congrArg (ofLusztigForm R B ζ) h
  rw [ofLusztigForm_qSerre, map_zero] at h2
  exact h2

/-- The quantum Serre relation between `F_i` and `F_j` in the restricted quantum group, for
`i ≠ j`, at `ζ_i = ζ ^ d_i`. -/
theorem qSerre_F {i j : I} (hij : i ≠ j) :
    qSerre B (ζ ^ C.d i) (C.serreExp i j) (F R B ζ i 1) (F R B ζ j 1) = 0 := by
  have h : qSerre (laurentSubalgebra ℤ ℚ) (parameterUnit ^ C.d i) (C.serreExp i j)
      (⟨dividedPowerB (genericParameter ℚ ^ C.d i)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) 1,
          Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, 1, rfl⟩))⟩ : Uq.lusztigForm ℤ ℚ R)
      ⟨dividedPowerB (genericParameter ℚ ^ C.d j)
        (Uq.F (RatFunc ℚ) (genericParameter ℚ) R j) 1,
          Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, 1, rfl⟩))⟩ = 0 := by
    apply Subtype.ext
    rw [coe_qSerre_lusztigForm]
    change qSerre (RatFunc ℚ) (genericParameter ℚ ^ C.d i) (C.serreExp i j)
      (dividedPowerB (genericParameter ℚ ^ C.d i) (Uq.F (RatFunc ℚ) (genericParameter ℚ) R i) 1)
      (dividedPowerB (genericParameter ℚ ^ C.d j) (Uq.F (RatFunc ℚ) (genericParameter ℚ) R j) 1) =
        0
    rw [dividedPower_one, dividedPower_one, Uq.qSerre_F hij]
  have h2 := congrArg (ofLusztigForm R B ζ) h
  rw [ofLusztigForm_qSerre, map_zero] at h2
  exact h2

end Serre

section OfUq

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} (R : LatticeDatum C Λ)
  (k : Type*) [Field k] (ζ : kˣ)
  (hζ : ∀ i, ((ζ ^ C.d i : kˣ) : k) - (((ζ ^ C.d i)⁻¹ : kˣ) : k) ≠ 0)

/-- The algebra map from the quantum group `U_ζ` over a field, at a parameter `ζ` with
`ζ_i ≠ ζ_i⁻¹` for all `i`, to the restricted quantum group at `ζ`: it sends `E_i` and `F_i` to
the first divided powers `E_i^(1)` and `F_i^(1)`, and `K_μ` to `K_μ`. -/
noncomputable def ofUq (hζ : ∀ i, ((ζ ^ C.d i : kˣ) : k) - (((ζ ^ C.d i)⁻¹ : kˣ) : k) ≠ 0) :
    Uq k ζ R →ₐ[k] RestrictedUq R k ζ :=
  Uq.lift (fun i => E R k ζ i 1) (fun i => F R k ζ i 1) (K R k ζ) (K_zero R k ζ)
    (K_mul_K R k ζ)
    (fun μ i => by rw [K_mul_E, pow_one])
    (fun μ i => by rw [K_mul_F, pow_one])
    (fun i => by
      have h := sub_inv_smul_kBinomial_one R k ζ i 0
      rw [E_mul_F_sub, eq_inv_smul_iff₀ (hζ i), h]
      simp)
    (fun i j hij => E_mul_F_comm R k ζ hij)
    (fun i j hij => qSerre_E R k ζ hij)
    (fun i j hij => qSerre_F R k ζ hij)

@[simp]
theorem ofUq_E (i : I) : ofUq R k ζ hζ (Uq.E k ζ R i) = E R k ζ i 1 :=
  Uq.lift_E _ _ _ _ _ _ _ _ _ _ _ i

@[simp]
theorem ofUq_F (i : I) : ofUq R k ζ hζ (Uq.F k ζ R i) = F R k ζ i 1 :=
  Uq.lift_F _ _ _ _ _ _ _ _ _ _ _ i

@[simp]
theorem ofUq_K (μ : Λ) : ofUq R k ζ hζ (Uq.K k ζ R μ) = K R k ζ μ :=
  Uq.lift_K _ _ _ _ _ _ _ _ _ _ _ μ

end OfUq

end RestrictedUq

end QuantumGroup
