import Canon.LinearAlgebra.SymmetricAlgebra.Completed
import Canon.LinearAlgebra.SymmetricAlgebra.Completion
import Mathlib.RingTheory.LocalProperties.Projective
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.DualNumber

namespace CompletedSymmetricAlgebra.Sanity

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]

/-- For `M = 0` (any subsingleton module), `Sym^(M) ≅ R`: the structure map
`R → Sym^(M)` is bijective. -/
theorem algebraMap_bijective_of_subsingleton [Subsingleton V] :
    Function.Bijective (algebraMap R (CompletedSymmetricAlgebra R V)) := by
  have hsurj : Function.Surjective (algebraMap R (SymmetricAlgebra R V)) := by
    intro a
    induction a using SymmetricAlgebra.induction with
    | algebraMap r => exact ⟨r, rfl⟩
    | ι x => exact ⟨0, by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    | mul a b ha hb =>
      obtain ⟨r, rfl⟩ := ha
      obtain ⟨s, rfl⟩ := hb
      exact ⟨r * s, map_mul _ _ _⟩
    | add a b ha hb =>
      obtain ⟨r, rfl⟩ := ha
      obtain ⟨s, rfl⟩ := hb
      exact ⟨r + s, map_add _ _ _⟩
  have hbij : Function.Bijective (algebraMap R (SymmetricAlgebra R V)) :=
    ⟨(SymmetricAlgebra.algebraMap_leftInverse V).injective, hsurj⟩
  let I := RingHom.ker (SymmetricAlgebra.algebraMapInv (R := R) (M := V))
  have hker : I = ⊥ := by
    refine (Submodule.eq_bot_iff _).mpr fun a ha => ?_
    obtain ⟨r, rfl⟩ := hsurj a
    rw [RingHom.mem_ker, SymmetricAlgebra.algebraMap_leftInverse V r] at ha
    rw [ha, map_zero]
  have : IsAdicComplete I (SymmetricAlgebra R V) := by
    rw [hker]
    infer_instance
  have key : ⇑(algebraMap R (CompletedSymmetricAlgebra R V)) =
      ⇑(AdicCompletion.ofAlgEquiv I) ∘ ⇑(algebraMap R (SymmetricAlgebra R V)) := by
    funext r
    rw [Function.comp_apply, AdicCompletion.ofAlgEquiv_apply, AdicCompletion.algebraMap_apply]
  rw [key]
  exact (AdicCompletion.ofAlgEquiv I).bijective.comp hbij

/-- Non-instance: for `M = R` over a nontrivial ring, the structure map `R → Sym^(R)` is not
surjective: the factor `Sym¹_R(R)` of `∏ₙ Symⁿ_R(R)` survives, detected by the dual numbers
`S(R) → R[ε]`, `ι r ↦ r ε`, which kill the square of the augmentation ideal. -/
theorem not_surjective_algebraMap_self [Nontrivial R] :
    ¬ Function.Surjective (algebraMap R (CompletedSymmetricAlgebra R R)) := by
  intro hsurj
  let I := RingHom.ker (SymmetricAlgebra.algebraMapInv (R := R) (M := R))
  let φ : SymmetricAlgebra R R →ₐ[R] DualNumber R :=
    SymmetricAlgebra.lift (LinearMap.toSpanSingleton R (DualNumber R) DualNumber.eps)
  have hfst : ∀ a ∈ I, TrivSqZeroExt.fst (φ a) = 0 := by
    have e : (TrivSqZeroExt.fstHom R R R).comp φ = SymmetricAlgebra.algebraMapInv :=
      SymmetricAlgebra.algHom_ext (LinearMap.ext fun x ↦ by
        simp [φ, SymmetricAlgebra.algebraMapInv_ι])
    intro a ha
    have := congrArg (fun f : SymmetricAlgebra R R →ₐ[R] R ↦ f a) e
    simpa [RingHom.mem_ker.mp ha] using this
  have hker : I ^ 2 ≤ RingHom.ker φ := by
    rw [pow_two]
    refine Ideal.mul_le.mpr fun a ha b hb ↦ ?_
    rw [RingHom.mem_ker, map_mul]
    ext
    · simp [hfst a ha, hfst b hb]
    · simp [hfst a ha, hfst b hb]
  obtain ⟨r, hr⟩ := hsurj (AdicCompletion.of I _ (SymmetricAlgebra.ι R R 1))
  have h2 := congrArg (AdicCompletion.evalₐ I 2) hr
  rw [AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of,
    Ideal.Quotient.eq] at h2
  have h3 := congrArg TrivSqZeroExt.snd (RingHom.mem_ker.mp (hker h2))
  simp [φ, TrivSqZeroExt.algebraMap_eq_inl] at h3

end CompletedSymmetricAlgebra.Sanity

namespace Module.IsFreeAway.Sanity

variable {R : Type*} [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]

/-- Degenerate case: `0` is good for every module, since `R[0⁻¹]` is the zero ring. -/
theorem isFreeAway_zero : Module.IsFreeAway M (0 : R) := by
  have : Subsingleton (Localization.Away (0 : R)) :=
    IsLocalization.subsingleton (M := Submonoid.powers (0 : R))
      (S := Localization.Away (0 : R)) (Submonoid.mem_powers 0)
  exact Module.Free.of_subsingleton' _ _

/-- Agreement: if `M` is free over `R`, every element of `R` is good for `M`. -/
theorem isFreeAway_of_free [Module.Free R M] (x : R) : Module.IsFreeAway M x :=
  Module.free_of_isLocalizedModule (Rₛ := Localization.Away x) (Submonoid.powers x)
    (LocalizedModule.mkLinearMap (Submonoid.powers x) M)

/-- Non-instance: `1 ∈ ℤ` is not good for `ℤ/2`: `(ℤ/2)[1⁻¹] ≠ 0` is killed by `2`, which is
nonzero in `ℤ[1⁻¹]`, so it has no basis. -/
theorem not_isFreeAway_zmod_two : ¬ Module.IsFreeAway (ZMod 2) (1 : ℤ) := by
  intro h
  rw [Module.isFreeAway_iff] at h
  have hN : ¬ Subsingleton (LocalizedModule.Away (1 : ℤ) (ZMod 2)) := by
    rw [LocalizedModule.subsingleton_iff]
    intro hall
    obtain ⟨r, ⟨k, rfl⟩, hr⟩ := hall 1
    simp at hr
  have h2 : ∀ n : LocalizedModule.Away (1 : ℤ) (ZMod 2),
      (2 : Localization.Away (1 : ℤ)) • n = 0 := by
    intro n
    rw [two_smul]
    refine LocalizedModule.induction_on (fun m s => ?_) n
    have hm : m + m = 0 := by
      revert m
      decide
    rw [LocalizedModule.mk_add_mk, ← smul_add, hm, smul_zero, LocalizedModule.zero_mk]
  let b := Module.Free.chooseBasis (Localization.Away (1 : ℤ))
    (LocalizedModule.Away (1 : ℤ) (ZMod 2))
  obtain ⟨i⟩ : Nonempty (Module.Free.ChooseBasisIndex (Localization.Away (1 : ℤ))
      (LocalizedModule.Away (1 : ℤ) (ZMod 2))) := by
    by_contra hi
    rw [not_nonempty_iff] at hi
    exact hN ⟨fun u v => b.ext_elem fun j => (IsEmpty.false j).elim⟩
  have h2A : (2 : Localization.Away (1 : ℤ)) = 0 := by
    have := congrArg (fun v => b.repr v i) (h2 (b i))
    simpa [Finsupp.single_apply] using this
  have hinj := IsLocalization.injective (Localization.Away (1 : ℤ))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (one_ne_zero : (1 : ℤ) ≠ 0))
  have h20 : algebraMap ℤ (Localization.Away (1 : ℤ)) 2 =
      algebraMap ℤ (Localization.Away (1 : ℤ)) 0 := by
    simpa using h2A
  exact absurd (hinj h20) (by norm_num)

end Module.IsFreeAway.Sanity
