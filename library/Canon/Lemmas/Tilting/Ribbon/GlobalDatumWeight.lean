/-
Modules spanned by finitely many weight vectors: type 1, finite dimension, local nilpotency.
-/
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumGroup.HighestWeight.Integrable
import Canon.Lemmas.QuantumGroup.HighestWeight.WeightSpaces
import Canon.Lemmas.Tilting.Ribbon.GlobalDatum

/-!
# Modules spanned by weight vectors

Let `M` be a module of a quantum group spanned by a family `G` of weight vectors.

* `Tilting.isTypeOne_of_span_eq_top`: if the weights are integral, `M` is of type 1.
* `QuantumGroup.Uq.nilE_eq_top_of_iSup_weightSpace`,
  `QuantumGroup.Uq.nilF_eq_top_of_iSup_weightSpace`: if `q` is not a root of unity and only
  finitely many weights occur, every `E i` and every `F i` is locally nilpotent: they shift the
  weight by the pairing with the `i`-th simple root, whose multiples are distinct, and a weight
  which does not occur has no vector but `0`.
* `Tilting.exists_pow_smul_eq_zero_of_span_eq_top`: the same for the generic quantum group and a
  finite family.
* `Tilting.GlobalDatum.finiteDimensional`, `Tilting.GlobalDatum.isTypeOne`,
  `Tilting.GlobalDatum.exists_pow_smul_eq_zero`: the three statements for a module with a global
  datum.
-/

namespace QuantumGroup

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
variable {k : Type*} [Field k] {q : kˣ} {R : LatticeDatum C Λ}
variable {V : Type*} [AddCommGroup V] [Module k V] [Module (Uq k q R) V]
  [IsScalarTower k (Uq k q R) V]

/-- The multiples of the pairing with a simple root are distinct: it takes the value `2 d_i` on
the root. -/
theorem LatticeDatum.nsmul_pairing_injective (R : LatticeDatum C Λ) (i : I) :
    Function.Injective fun n : ℕ => n • R.pairing i := by
  intro a b hab
  have h := congrArg (fun f : Λ →+ ℤ => f (R.root i)) hab
  simp only [AddMonoidHom.coe_smul, Pi.smul_apply, R.pairing_root, C.cartan_diag,
    nsmul_eq_mul] at h
  have hd : (C.d i : ℤ) * 2 ≠ 0 :=
    mul_ne_zero (Int.natCast_ne_zero.2 (C.d_pos i).ne') two_ne_zero
  exact_mod_cast mul_right_cancel₀ hd h

/-- If `q` is not a root of unity and a module is spanned by its weight spaces at the weights of
a finite set, then every vector is killed by a power of `E i`. -/
theorem Uq.nilE_eq_top_of_iSup_weightSpace (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {S : Set (Λ →+ ℤ)} (hS : S.Finite) (hV : ⨆ wt ∈ S, weightSpace q R V wt = ⊤) (i : I) :
    Uq.nilE q R V i = ⊤ := by
  rw [eq_top_iff, ← hV]
  refine iSup₂_le fun w _ v hv => ?_
  obtain ⟨n, hn⟩ : ∃ n : ℕ, w + n • R.pairing i ∉ S := by
    by_contra! h
    have hinj : Function.Injective fun n : ℕ => w + n • R.pairing i :=
      (add_right_injective w).comp (R.nsmul_pairing_injective i)
    exact (Set.infinite_range_of_injective hinj).mono (Set.range_subset_iff.2 h) hS
  have h := Uq.E_pow_smul_mem_weightSpace hv i n
  rw [weightSpace_eq_bot_of_notMem hq hV hn] at h
  exact ⟨n, (Submodule.mem_bot k).1 h⟩

/-- If `q` is not a root of unity and a module is spanned by its weight spaces at the weights of
a finite set, then every vector is killed by a power of `F i`. -/
theorem Uq.nilF_eq_top_of_iSup_weightSpace (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {S : Set (Λ →+ ℤ)} (hS : S.Finite) (hV : ⨆ wt ∈ S, weightSpace q R V wt = ⊤) (i : I) :
    Uq.nilF q R V i = ⊤ := by
  rw [eq_top_iff, ← hV]
  refine iSup₂_le fun w _ v hv => ?_
  obtain ⟨n, hn⟩ : ∃ n : ℕ, w - n • R.pairing i ∉ S := by
    by_contra! h
    have hinj : Function.Injective fun n : ℕ => w - n • R.pairing i :=
      (sub_right_injective (b := w)).comp (R.nsmul_pairing_injective i)
    exact (Set.infinite_range_of_injective hinj).mono (Set.range_subset_iff.2 h) hS
  have h := Uq.F_pow_smul_mem_weightSpace hv i n
  rw [weightSpace_eq_bot_of_notMem hq hV hn] at h
  exact ⟨n, (Submodule.mem_bot k).1 h⟩

end QuantumGroup

namespace Tilting

open QuantumGroup

variable {I : Type*} {C : CartanDatum I} {M : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
  [Module (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) M]
  [IsScalarTower (RatFunc ℚ) (Uq (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C)) M]

/-- A module spanned by weight vectors of integral weights is of type 1. -/
theorem isTypeOne_of_span_eq_top {ι : Type*} (G : ι → M) (wt : ι → (I →₀ ℤ) →+ ℤ)
    (hG : Submodule.span (RatFunc ℚ) (Set.range G) = ⊤)
    (hwt : ∀ b, G b ∈ weightSpace (genericParameter ℚ) (RootDatum.rootLattice C) M (wt b))
    (hd : ∀ b i, (C.d i : ℤ) ∣ wt b ((RootDatum.rootLattice C).root i)) :
    IsTypeOne (genericParameter ℚ) (RootDatum.rootLattice C) M := by
  rw [IsTypeOne, eq_top_iff, ← hG]
  refine Submodule.span_mono ?_
  rintro _ ⟨b, rfl⟩
  exact ⟨wt b, hd b, hwt b⟩

/-- On a module spanned by a finite family of weight vectors the generators `E_i` and `F_i` are
locally nilpotent. -/
theorem exists_pow_smul_eq_zero_of_span_eq_top {ι : Type*} [Finite ι] (G : ι → M)
    (wt : ι → (I →₀ ℤ) →+ ℤ) (hG : Submodule.span (RatFunc ℚ) (Set.range G) = ⊤)
    (hwt : ∀ b, G b ∈ weightSpace (genericParameter ℚ) (RootDatum.rootLattice C) M (wt b))
    (i : I) (x : M) :
    (∃ N : ℕ, Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i ^ N • x = 0) ∧
      ∃ N : ℕ, Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i ^ N • x = 0 := by
  have hq : ∀ n : ℕ, n ≠ 0 → genericParameter ℚ ^ n ≠ 1 := fun n hn h =>
    hn (Int.natCast_eq_zero.1 (ratFuncX_zpow_eq_one (F := ℚ) n ((zpow_natCast _ n).trans h)))
  have hV : ⨆ w ∈ Set.range wt,
      weightSpace (genericParameter ℚ) (RootDatum.rootLattice C) M w = ⊤ := by
    rw [eq_top_iff, ← hG, Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    exact Submodule.mem_iSup_of_mem (wt b) (Submodule.mem_iSup_of_mem ⟨b, rfl⟩ (hwt b))
  have hE := Uq.nilE_eq_top_of_iSup_weightSpace hq (Set.finite_range wt) hV i
  have hF := Uq.nilF_eq_top_of_iSup_weightSpace hq (Set.finite_range wt) hV i
  exact ⟨Uq.mem_nilE.1 (hE ▸ Submodule.mem_top), Uq.mem_nilF.1 (hF ▸ Submodule.mem_top)⟩

namespace GlobalDatum

/-- A module with a global datum is finite-dimensional. -/
theorem finiteDimensional (D : GlobalDatum C M) : FiniteDimensional (RatFunc ℚ) M := by
  have := D.fintype
  exact Module.Finite.of_basis (Module.Basis.mk D.linearIndependent D.span_eq_top.ge)

/-- A module with a global datum is of type 1. -/
theorem isTypeOne (D : GlobalDatum C M) :
    IsTypeOne (genericParameter ℚ) (RootDatum.rootLattice C) M :=
  isTypeOne_of_span_eq_top D.G D.wt D.span_eq_top D.mem_weightSpace D.dvd_wt

/-- On a module with a global datum the generators `E_i` and `F_i` are locally nilpotent. -/
theorem exists_pow_smul_eq_zero (D : GlobalDatum C M) (i : I) (x : M) :
    (∃ N : ℕ, Uq.E (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i ^ N • x = 0) ∧
      ∃ N : ℕ, Uq.F (RatFunc ℚ) (genericParameter ℚ) (RootDatum.rootLattice C) i ^ N • x = 0 := by
  have := D.fintype
  exact exists_pow_smul_eq_zero_of_span_eq_top D.G D.wt D.span_eq_top D.mem_weightSpace i x

end GlobalDatum

end Tilting
