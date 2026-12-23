/-
The braiding on the tensor square of a Verma module of a quantum group is invertible.
-/
import Canon.QuantumGroup.VermaRMatrix
import Canon.Lemmas.QuantumGroup.VermaPBW

/-!
# The braiding of a Verma module with itself is invertible

The braiding `B = Θ D σ` on `M(λ) ⊗ M(λ)` is a composite of invertible operators:

* each factor `Θ_r = ∑_n c_n f_r^n ⊗ e_r^n` of the quasi-R-matrix is the identity plus an operator
  that lowers the order of nilpotency of `e_r` on the second factor, since `c_0 = 1`
  (`QuantumGroup.bijective_of_tmul_eq_finsum_pow_smul`);
* the diagonal part `D` multiplies the vectors of a basis by units
  (`QuantumGroup.isUnit_constr_units_smul`);
* the flip `σ` is an isomorphism.
-/

open scoped TensorProduct

namespace QuantumGroup

/-- An endomorphism `L` of a module with submodules `F 0 = ⊥, F 1, F 2, …` that exhaust the
module, such that `L t - t` lies in `F N` for every `t` in `F (N + 1)`, is bijective. -/
theorem bijective_of_sub_mem_filtration {k T : Type*} [Ring k] [AddCommGroup T] [Module k T]
    (L : Module.End k T) (F : ℕ → Submodule k T) (h0 : F 0 = ⊥)
    (hstep : ∀ N, ∀ t ∈ F (N + 1), L t - t ∈ F N) (hall : ∀ t, ∃ N, t ∈ F N) :
    Function.Bijective L := by
  have hinj : ∀ N, ∀ t ∈ F N, L t = 0 → t = 0 := by
    intro N
    induction N with
    | zero =>
      intro t ht _
      rw [h0] at ht
      exact (Submodule.mem_bot k).1 ht
    | succ N ih =>
      intro t ht hLt
      have h := hstep N t ht
      rw [hLt, zero_sub] at h
      exact ih t ((Submodule.neg_mem_iff _).1 h) hLt
  have hsurj : ∀ N, ∀ t ∈ F N, ∃ s, L s = t := by
    intro N
    induction N with
    | zero =>
      intro t ht
      rw [h0] at ht
      exact ⟨0, by rw [map_zero, (Submodule.mem_bot k).1 ht]⟩
    | succ N ih =>
      intro t ht
      obtain ⟨s, hs⟩ := ih _ (hstep N t ht)
      exact ⟨t - s, by rw [map_sub, hs, sub_sub_cancel]⟩
  refine ⟨(injective_iff_map_eq_zero L).2 fun t ht => ?_, fun t => ?_⟩
  · obtain ⟨N, hN⟩ := hall t
    exact hinj N t hN ht
  · obtain ⟨N, hN⟩ := hall t
    exact hsurj N t hN

/-- Let `u`, `v` be elements of an algebra acting on a module `V`, with `v` locally nilpotent, and
let `c` be a sequence of scalars with `c 0 = 1`. An operator on `V ⊗ V` that sends every `y ⊗ z`
to the sum of the vectors `c n • (u ^ n • y ⊗ v ^ n • z)` is bijective: it is the identity plus
an operator that lowers the order of nilpotency of `v` on the second factor. -/
theorem bijective_of_tmul_eq_finsum_pow_smul {k A V : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup V] [Module k V] [Module A V] [IsScalarTower k A V] (c : ℕ → k) (hc : c 0 = 1)
    (u v : A) (hv : ∀ z : V, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → v ^ n • z = 0)
    (L : Module.End k (V ⊗[k] V))
    (hL : ∀ y z : V, L (y ⊗ₜ[k] z) = ∑ᶠ n : ℕ, c n • ((u ^ n • y) ⊗ₜ[k] (v ^ n • z))) :
    Function.Bijective L := by
  let F : ℕ → Submodule k (V ⊗[k] V) := fun N =>
    Submodule.span k {t | ∃ y z : V, v ^ N • z = 0 ∧ t = y ⊗ₜ[k] z}
  have hmono : ∀ {a b : ℕ}, a ≤ b → F a ≤ F b := by
    intro a b hab
    refine Submodule.span_mono ?_
    rintro t ⟨y, z, hz, rfl⟩
    refine ⟨y, z, ?_, rfl⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hab
    rw [pow_add, mul_smul, hz, smul_zero]
  refine bijective_of_sub_mem_filtration L F ?_ ?_ ?_
  · refine Submodule.span_eq_bot.2 ?_
    rintro t ⟨y, z, hz, rfl⟩
    rw [pow_zero, one_smul] at hz
    rw [hz, TensorProduct.tmul_zero]
  · intro N
    have hle : F (N + 1) ≤ (F N).comap (L - 1) := by
      refine Submodule.span_le.2 ?_
      rintro t ⟨y, z, hz, rfl⟩
      change (L - 1) (y ⊗ₜ[k] z) ∈ F N
      have hsupp : (Function.support fun n : ℕ => c n • ((u ^ n • y) ⊗ₜ[k] (v ^ n • z))) ⊆
          ↑(Finset.range (N + 1)) := by
        intro n hn
        by_contra h
        have hNn : N + 1 ≤ n := by simpa using h
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hNn
        exact hn (by
          change c (d + (N + 1)) • ((u ^ (d + (N + 1)) • y) ⊗ₜ[k] (v ^ (d + (N + 1)) • z)) = 0
          rw [pow_add v, mul_smul, hz, smul_zero, TensorProduct.tmul_zero, smul_zero])
      rw [LinearMap.sub_apply, Module.End.one_apply, hL, finsum_eq_sum_of_support_subset _ hsupp,
        Finset.sum_range_succ', hc, pow_zero, pow_zero, one_smul, one_smul, one_smul,
        add_sub_cancel_right]
      refine Submodule.sum_mem _ fun n _ => Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨u ^ (n + 1) • y, v ^ (n + 1) • z, ?_, rfl⟩)
      rw [← mul_smul, ← pow_add, show N + (n + 1) = n + (N + 1) by omega, pow_add, mul_smul, hz,
        smul_zero]
    intro t ht
    have h := hle ht
    rwa [Submodule.mem_comap, LinearMap.sub_apply, Module.End.one_apply] at h
  · intro t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, Submodule.zero_mem _⟩
    | tmul y z =>
      obtain ⟨N, hN⟩ := hv z
      exact ⟨N, Submodule.subset_span ⟨y, z, hN N le_rfl, rfl⟩⟩
    | add t₁ t₂ h₁ h₂ =>
      obtain ⟨N₁, h₁⟩ := h₁
      obtain ⟨N₂, h₂⟩ := h₂
      exact ⟨max N₁ N₂, Submodule.add_mem _ (hmono (le_max_left _ _) h₁)
        (hmono (le_max_right _ _) h₂)⟩

/-- An operator that multiplies the vectors of a basis by units is invertible. -/
theorem isUnit_constr_units_smul {ι k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (b : Module.Basis ι k V) (a : ι → kˣ) :
    IsUnit (b.constr k fun p => ((a p : kˣ) : k) • b p : Module.End k V) := by
  refine ⟨⟨b.constr k fun p => ((a p : kˣ) : k) • b p,
    b.constr k fun p => (((a p)⁻¹ : kˣ) : k) • b p, ?_, ?_⟩, rfl⟩
  · refine b.ext fun p => ?_
    rw [Module.End.mul_apply, Module.Basis.constr_basis, map_smul, Module.Basis.constr_basis,
      smul_smul, Units.inv_mul, one_smul, Module.End.one_apply]
  · refine b.ext fun p => ?_
    rw [Module.End.mul_apply, Module.Basis.constr_basis, map_smul, Module.Basis.constr_basis,
      smul_smul, Units.mul_inv, one_smul, Module.End.one_apply]

namespace VermaModuleB

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]

section Quasi

variable {q : kˣ} (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {w : List I} (hw : C.IsLongestWord w)
  (x : I → ℤ)

/-- The factor `Θ_r` of the quasi-R-matrix sends every `y ⊗ z` to the sum, with finitely many
non-zero terms, of the vectors `c_n • (f_r^n y ⊗ e_r^n z)`. -/
theorem quasiRFactor_tmul_eq_finsum (r : Fin w.length)
    (y z : VermaModuleB q (RootDatum.rootLattice C) (C.weight x)) :
    quasiRFactor hq hw x r (y ⊗ₜ[k] z) =
      ∑ᶠ n : ℕ, quasiRCoeff (q ^ (C.rootNorm ⇑(C.wordRoot w r) / 2)) n •
        ((Uq.negRootVector k q C w r ^ n • y) ⊗ₜ[k] (Uq.posRootVector k q C w r ^ n • z)) := by
  obtain ⟨L, hL⟩ := exists_end_tmul_eq_finsum_pow_smul
    (quasiRCoeff (q ^ (C.rootNorm ⇑(C.wordRoot w r) / 2)))
    (Uq.negRootVector k q C w r) (Uq.posRootVector k q C w r)
    (exists_forall_posRootVector_pow_smul_eq_zero hq hw x r)
  have h : quasiRFactor hq hw x r = L := by
    refine ((pbwBasis hq hw x).tensorProduct (pbwBasis hq hw x)).ext fun p => ?_
    rw [quasiRFactor, Module.Basis.constr_basis, Module.Basis.tensorProduct_apply, (hL _ _).2]
  rw [h, (hL y z).2]

/-- Each factor `Θ_r` of the quasi-R-matrix on the tensor square of a Verma module is
invertible. -/
theorem isUnit_quasiRFactor (r : Fin w.length) : IsUnit (quasiRFactor hq hw x r) :=
  (Module.End.isUnit_iff _).2 (bijective_of_tmul_eq_finsum_pow_smul _
    (by simp [quasiRCoeff, qFactorial_zero]) _ _
    (exists_forall_posRootVector_pow_smul_eq_zero hq hw x r) _
    (quasiRFactor_tmul_eq_finsum hq hw x r))

/-- The quasi-R-matrix fixes the vectors `y ⊗ η`: the positive root vectors kill the canonical
generator `η`, so that only the first term of each factor remains. -/
theorem quasiRMatrix_tmul_vermaVac_eq
    (y : VermaModuleB q (RootDatum.rootLattice C) (C.weight x)) :
    quasiRMatrix hq hw x (y ⊗ₜ[k] vermaVac q (RootDatum.rootLattice C) (C.weight x)) =
      y ⊗ₜ[k] vermaVac q (RootDatum.rootLattice C) (C.weight x) := by
  refine list_prod_apply_eq_self _ _ fun f hf => ?_
  rw [List.mem_reverse, List.mem_ofFn] at hf
  obtain ⟨r, rfl⟩ := hf
  rw [quasiRFactor_tmul_eq_finsum, finsum_eq_single _ 0 fun n hn => by
    rw [posRootVector_pow_smul_vermaVac hq hw x r hn, TensorProduct.tmul_zero, smul_zero]]
  have h0 : quasiRCoeff (q ^ (C.rootNorm ⇑(C.wordRoot w r) / 2)) 0 = 1 := by
    simp [quasiRCoeff, qFactorial_zero]
  rw [h0, one_smul, pow_zero, one_smul, pow_zero, one_smul]

/-- The quasi-R-matrix `Θ` on the tensor square of a Verma module is invertible. -/
theorem isUnit_quasiRMatrix : IsUnit (quasiRMatrix hq hw x) := by
  rw [quasiRMatrix]
  refine List.prod_isUnit fun L hL => ?_
  rw [List.mem_reverse, List.mem_ofFn] at hL
  obtain ⟨r, rfl⟩ := hL
  exact isUnit_quasiRFactor hq hw x r

end Quasi

section Diagonal

variable (s : kˣ) (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) {w : List I}
  (hw : C.IsLongestWord w) (x : I → ℤ)

/-- The diagonal part `D` of the R-matrix on the tensor square of a Verma module is
invertible. -/
theorem isUnit_diagonalPart : IsUnit (diagonalPart s hq hw x) := by
  have h : diagonalPart s hq hw x =
      ((pbwBasis hq hw x).tensorProduct (pbwBasis hq hw x)).constr k fun p =>
        ((s ^ (-C.scaledWeightForm (pbwWeight C w x p.1) (pbwWeight C w x p.2)) : kˣ) : k) •
          ((pbwBasis hq hw x).tensorProduct (pbwBasis hq hw x)) p := by
    rw [diagonalPart]
    refine congrArg _ (funext fun p => ?_)
    rw [Module.Basis.tensorProduct_apply']
  rw [h]
  exact isUnit_constr_units_smul _ _

/-- The R-matrix `R = Θ D` on the tensor square of a Verma module is invertible. -/
theorem isUnit_rMatrix : IsUnit (rMatrix s hq hw x) :=
  (isUnit_quasiRMatrix hq hw x).mul (isUnit_diagonalPart s hq hw x)

/-- The braiding `B = R σ` on the tensor square of a Verma module is invertible. -/
theorem isUnit_braiding : IsUnit (braiding s hq hw x) :=
  (isUnit_rMatrix s hq hw x).mul ((Module.End.isUnit_iff _).2 (TensorProduct.comm k _ _).bijective)

end Diagonal

end VermaModuleB

end QuantumGroup
