import Canon.Lemmas.Virasoro.HalfLaurent
import Canon.Lemmas.Virasoro.IrreducibleQuotient

/-!
# Vacuum vectors of representations of the Virasoro algebra

A vacuum vector of a module of the Virasoro algebra is annihilated by the modes `L_n` with
`n ≥ -1`.  In an irreducible module with a central charge these are the highest weight vectors
of weight zero, and they are unique up to a scalar.

## Main results

* `VirasoroAlgebra.lie_left_lof_tmul`, `VirasoroAlgebra.lie_right_lof_tmul`,
  `VirasoroAlgebra.lof_tmul_ne_zero`: pure tensors of a summand of a sum of outer tensor
  products.
* `VirasoroAlgebra.IsHighestWeightVector.lie_L_eq_zero`: in an irreducible module with a
  central charge a highest weight vector of weight zero is annihilated by `L_n` for `n ≥ -1`.
* `VirasoroAlgebra.IsHighestWeightVector.eq_smul_of_mem_vacuumModule`: in the span of the
  descendants of a highest weight vector `v` the eigenvectors of `L_0` with the eigenvalue of
  `v` are the multiples of `v`.
* `VirasoroAlgebra.FockQuotient.lie_L_vacuum`: the vacuum of the irreducible quotient of the
  Fock space of momentum zero is annihilated by `L_n` for `n ≥ -1`.
* `VirasoroAlgebra.FockQuotient.mixed`: the family of the trivial module and of an irreducible
  quotient of a Fock space, two irreducible modules with the central charges `0` and `1`.
* `VirasoroAlgebra.HalfLaurent.hasCentralCharge`: the module of the functions `z ^ (k + 1 / 2)`
  has central charge zero.
-/

open scoped TensorProduct DirectSum

noncomputable section

namespace VirasoroAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule VirasoroAlgebra V]
  [LieModule ℂ VirasoroAlgebra V]

/-! ### Pure tensors in a sum of outer tensor products -/

section OuterSum

variable {ι : Type*} [DecidableEq ι] (M Mbar : ι → Type*) [∀ i, AddCommGroup (M i)]
  [∀ i, Module ℂ (M i)] [∀ i, AddCommGroup (Mbar i)] [∀ i, Module ℂ (Mbar i)]
  [∀ i, LieRingModule VirasoroAlgebra (M i)] [∀ i, LieModule ℂ VirasoroAlgebra (M i)]
  [∀ i, LieRingModule VirasoroAlgebra (Mbar i)] [∀ i, LieModule ℂ VirasoroAlgebra (Mbar i)]

/-- The first copy of the Virasoro algebra acts on the left factor of a pure tensor of a
summand. -/
theorem lie_left_lof_tmul (x : VirasoroAlgebra) (i : ι) (m : M i) (n : Mbar i) :
    ⁅((x, 0) : VirasoroAlgebra × VirasoroAlgebra),
        DirectSum.lof ℂ ι (fun i => OuterTensor (M i) (Mbar i)) i (OuterTensor.tmul m n)⁆ =
      DirectSum.lof ℂ ι (fun i => OuterTensor (M i) (Mbar i)) i (OuterTensor.tmul ⁅x, m⁆ n) := by
  rw [lie_lof_tmul, zero_lie, OuterTensor.tmul_zero, map_zero, add_zero]

/-- The second copy of the Virasoro algebra acts on the right factor of a pure tensor of a
summand. -/
theorem lie_right_lof_tmul (x : VirasoroAlgebra) (i : ι) (m : M i) (n : Mbar i) :
    ⁅((0, x) : VirasoroAlgebra × VirasoroAlgebra),
        DirectSum.lof ℂ ι (fun i => OuterTensor (M i) (Mbar i)) i (OuterTensor.tmul m n)⁆ =
      DirectSum.lof ℂ ι (fun i => OuterTensor (M i) (Mbar i)) i (OuterTensor.tmul m ⁅x, n⁆) := by
  rw [lie_lof_tmul, zero_lie, OuterTensor.zero_tmul, map_zero, zero_add]

/-- A pure tensor of a summand is annihilated by the elements of the first copy that annihilate
its left factor. -/
theorem lie_left_lof_tmul_eq_zero {x : VirasoroAlgebra} (i : ι) {m : M i} (n : Mbar i)
    (hm : ⁅x, m⁆ = 0) :
    ⁅((x, 0) : VirasoroAlgebra × VirasoroAlgebra),
        DirectSum.lof ℂ ι (fun i => OuterTensor (M i) (Mbar i)) i (OuterTensor.tmul m n)⁆ = 0 := by
  rw [lie_left_lof_tmul, hm, OuterTensor.zero_tmul, map_zero]

/-- A pure tensor of a summand is annihilated by the elements of the second copy that annihilate
its right factor. -/
theorem lie_right_lof_tmul_eq_zero {x : VirasoroAlgebra} (i : ι) (m : M i) {n : Mbar i}
    (hn : ⁅x, n⁆ = 0) :
    ⁅((0, x) : VirasoroAlgebra × VirasoroAlgebra),
        DirectSum.lof ℂ ι (fun i => OuterTensor (M i) (Mbar i)) i (OuterTensor.tmul m n)⁆ = 0 := by
  rw [lie_right_lof_tmul, hn, OuterTensor.tmul_zero, map_zero]

omit [∀ i, LieRingModule VirasoroAlgebra (M i)] [∀ i, LieModule ℂ VirasoroAlgebra (M i)]
  [∀ i, LieRingModule VirasoroAlgebra (Mbar i)] [∀ i, LieModule ℂ VirasoroAlgebra (Mbar i)] in
/-- A pure tensor of nonzero vectors of a summand is not zero. -/
theorem lof_tmul_ne_zero (i : ι) {m : M i} {n : Mbar i} (hm : m ≠ 0) (hn : n ≠ 0) :
    DirectSum.lof ℂ ι (fun i => OuterTensor (M i) (Mbar i)) i (OuterTensor.tmul m n) ≠ 0 := by
  intro h
  rw [DirectSum.lof_eq_of] at h
  exact tmul_ne_zero hm hn (DirectSum.of_injective (β := fun i => OuterTensor (M i) (Mbar i)) i
    (h.trans (map_zero _).symm))

end OuterSum

/-! ### Highest weight vectors of weight zero -/

omit [LieModule ℂ VirasoroAlgebra V] in
/-- A nonzero vector which the modes `L_n` with `n ≥ 0` annihilate is a highest weight vector
of weight zero. -/
theorem isHighestWeightVector_zero_of_lie_L {v : V} (hv0 : v ≠ 0)
    (hv : ∀ n : ℤ, 0 ≤ n → ⁅L n, v⁆ = 0) : IsHighestWeightVector v 0 :=
  ⟨hv0, by rw [hv 0 le_rfl, zero_smul], fun n hn => hv n hn.le⟩

/-- In an irreducible module with a central charge the mode `L_{-1}` annihilates every highest
weight vector `v` of weight zero: otherwise `L_{-1} v` would be a highest weight vector of
weight one. -/
theorem IsHighestWeightVector.lie_L_neg_one [LieModule.IsIrreducible ℂ VirasoroAlgebra V]
    {v : V} {c : ℂ} (hv : IsHighestWeightVector v 0) (hc : HasCentralCharge V c) :
    ⁅L (-1), v⁆ = 0 := by
  by_contra hne
  have hw : IsHighestWeightVector ⁅L (-1), v⁆ 1 := by
    refine ⟨hne, ?_, fun n hn => ?_⟩
    · rw [lie_L_lie_L_eq_add (hc v), hv.2.1, zero_smul, lie_zero, zero_add,
        if_neg (by norm_num), zero_smul, add_zero]
      norm_num
    · rw [lie_L_lie_L_eq_add (hc v), hv.2.2 n hn, lie_zero, zero_add]
      rcases eq_or_lt_of_le (show 1 ≤ n by omega) with rfl | h1
      · simp [hv.2.1]
      · rw [hv.2.2 (n + -1) (by omega), smul_zero, zero_add, if_neg (by omega), zero_smul]
  exact one_ne_zero (hw.weight_eq_of_isIrreducible hv hc)

/-- In an irreducible module with a central charge the modes `L_n` with `n ≥ -1` annihilate
every highest weight vector of weight zero. -/
theorem IsHighestWeightVector.lie_L_eq_zero [LieModule.IsIrreducible ℂ VirasoroAlgebra V]
    {v : V} {c : ℂ} (hv : IsHighestWeightVector v 0) (hc : HasCentralCharge V c) {n : ℤ}
    (hn : -1 ≤ n) : ⁅L n, v⁆ = 0 := by
  rcases lt_trichotomy n 0 with h | rfl | h
  · obtain rfl : n = -1 := by omega
    exact hv.lie_L_neg_one hc
  · rw [hv.2.1, zero_smul]
  · exact hv.2.2 n h

/-- In the span of the descendants of a highest weight vector `v` of weight `h` the eigenvectors
of `L_0` with eigenvalue `h` are the multiples of `v`: the other descendants have the
eigenvalues `h + k` with `k ≥ 1`. -/
theorem IsHighestWeightVector.eq_smul_of_mem_vacuumModule {v w : V} {h : ℂ}
    (hv : IsHighestWeightVector v h) (hw : w ∈ vacuumModule v) (hw0 : ⁅L 0, w⁆ = h • w) :
    ∃ a : ℂ, w = a • v := by
  have key : ∀ x ∈ vacuumModule v, ∃ a : ℂ, x - a • v ∈
      ⨆ (μ : ℂ) (_ : μ ≠ h), (LieModule.toEnd ℂ VirasoroAlgebra V (L 0)).eigenspace μ := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨l, rfl⟩ := hx
      cases l with
      | nil => exact ⟨1, by rw [descendant_nil, one_smul, sub_self]; exact zero_mem _⟩
      | cons n l =>
        refine ⟨0, ?_⟩
        rw [zero_smul, sub_zero]
        refine Submodule.mem_iSup_of_mem (h + ((((n :: l).map (· + 1)).sum : ℕ) : ℂ))
          (Submodule.mem_iSup_of_mem ?_ ?_)
        · intro h0
          have h1 : ((((n :: l).map (· + 1)).sum : ℕ) : ℂ) = 0 := by linear_combination h0
          have h2 := Nat.cast_eq_zero.1 h1
          simp only [List.map_cons, List.sum_cons] at h2
          omega
        · rw [Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply,
            lie_L_zero_descendant_eq_smul hv.2.1]
    | zero => exact ⟨0, by rw [zero_smul, sub_zero]; exact zero_mem _⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [add_smul, add_sub_add_comm]; exact add_mem ha hb⟩
    | smul t x _ hx =>
      obtain ⟨a, ha⟩ := hx
      exact ⟨t * a, by rw [mul_smul, ← smul_sub]; exact Submodule.smul_mem _ _ ha⟩
  obtain ⟨a, ha⟩ := key w hw
  refine ⟨a, sub_eq_zero.1 ?_⟩
  have hdis := Module.End.eigenspaces_iSupIndep (LieModule.toEnd ℂ VirasoroAlgebra V (L 0)) h
  refine Submodule.disjoint_def.1 hdis _ ?_ ha
  rw [Module.End.mem_eigenspace_iff, LieModule.toEnd_apply_apply, lie_sub, lie_smul, hw0,
    hv.2.1, smul_sub, smul_comm]

/-- In an irreducible module with a central charge two highest weight vectors differ by a
scalar. -/
theorem IsHighestWeightVector.eq_smul_of_isIrreducible
    [LieModule.IsIrreducible ℂ VirasoroAlgebra V] {v w : V} {h h' c : ℂ}
    (hv : IsHighestWeightVector v h) (hw : IsHighestWeightVector w h')
    (hc : HasCentralCharge V c) : ∃ a : ℂ, w = a • v := by
  obtain rfl := hv.weight_eq_of_isIrreducible hw hc
  exact hv.eq_smul_of_mem_vacuumModule (hv.vacuumModule_eq_top hc ▸ Submodule.mem_top) hw.2.1

/-! ### Central charges -/

/-- A module with the zero action has central charge zero. -/
theorem ZeroAction.hasCentralCharge (W : Type*) [AddCommGroup W] [Module ℂ W] :
    HasCentralCharge (ZeroAction W) 0 :=
  fun v => (zero_smul ℂ v).symm

/-- The central charge of the trivial module is zero. -/
theorem TrivialModule.hasCentralCharge_iff {c : ℂ} : HasCentralCharge TrivialModule c ↔ c = 0 :=
  ⟨fun hc => smul_left_injective ℂ TrivialModule.one_ne_zero
      ((hc TrivialModule.one).symm.trans (ZeroAction.hasCentralCharge ℂ TrivialModule.one)),
    fun hc => hc ▸ ZeroAction.hasCentralCharge ℂ⟩

namespace HalfLaurent

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- The central element acts by zero on the module of the functions `z ^ (k + 1 / 2)`. -/
theorem lie_C (x : HalfLaurent) : ⁅C, x⁆ = 0 := by
  change rep C x = 0
  rw [rep, C, mk]
  exact LinearMap.congr_fun
    (FreeLieAlgebra.liftQuot_mk_of relations (fun o : Option ℤ => o.elim 0 op) lift_op_eq_zero
      none) x

/-- The module of the functions `z ^ (k + 1 / 2)` has central charge zero. -/
theorem hasCentralCharge : HasCentralCharge HalfLaurent 0 :=
  fun x => by rw [lie_C, zero_smul]

/-- Both modules of the family `sector` have central charge zero. -/
theorem hasCentralCharge_sector : ∀ b : Bool, HasCentralCharge (sector b) 0
  | false => ZeroAction.hasCentralCharge ℂ
  | true => hasCentralCharge

end HalfLaurent

namespace FockQuotient

/-- The module `FockQuotient μ` is not zero. -/
instance (μ : ℂ) : Nontrivial (FockQuotient μ) :=
  haveI := isIrreducible μ
  LieModule.nontrivial_of_isIrreducible ℂ VirasoroAlgebra _

/-- The central charge of `FockQuotient μ` is one. -/
theorem hasCentralCharge_iff (μ : ℂ) {c : ℂ} : HasCentralCharge (FockQuotient μ) c ↔ c = 1 :=
  ⟨fun hc => by
      obtain ⟨v, hv⟩ := exists_ne (0 : FockQuotient μ)
      exact smul_left_injective ℂ hv ((hc v).symm.trans (hasCentralCharge μ v)),
    fun hc => hc ▸ hasCentralCharge μ⟩

/-- Every highest weight vector of `FockQuotient μ` has the weight `μ² / 2`. -/
theorem weight_eq (μ : ℂ) {v : FockQuotient μ} {w : ℂ} (hv : IsHighestWeightVector v w) :
    w = μ ^ 2 / 2 :=
  haveI := isIrreducible μ
  hv.weight_eq_of_isIrreducible (isHighestWeightVector_vacuum μ) (hasCentralCharge μ)

/-- For a nonzero momentum `μ` no nonzero vector of `FockQuotient μ` is annihilated by the
modes `L_n` with `n ≥ 0`. -/
theorem eq_zero_of_lie_L {μ : ℂ} (hμ : μ ≠ 0) {v : FockQuotient μ}
    (hv : ∀ n : ℤ, 0 ≤ n → ⁅L n, v⁆ = 0) : v = 0 := by
  by_contra hv0
  have h := weight_eq μ (isHighestWeightVector_zero_of_lie_L hv0 hv)
  have h2 : μ ^ 2 = 0 := by linear_combination -2 * h
  exact hμ ((pow_eq_zero_iff two_ne_zero).1 h2)

/-- The vacuum of `FockQuotient 0` is a highest weight vector of weight zero. -/
theorem isHighestWeightVector_vacuum_zero : IsHighestWeightVector (vacuum 0) 0 := by
  have h := isHighestWeightVector_vacuum 0
  rwa [zero_pow two_ne_zero, zero_div] at h

/-- The vacuum of `FockQuotient 0` is annihilated by the modes `L_n` with `n ≥ -1`. -/
theorem lie_L_vacuum {n : ℤ} (hn : -1 ≤ n) : ⁅L n, vacuum 0⁆ = 0 :=
  haveI := isIrreducible 0
  isHighestWeightVector_vacuum_zero.lie_L_eq_zero (hasCentralCharge 0) hn

/-- The family of the trivial module, for the label `false`, and of the module `FockQuotient μ`,
for the label `true`: two irreducible modules, of central charges `0` and `1`. -/
def mixed (μ : ℂ) : Bool → Type
  | false => TrivialModule
  | true => FockQuotient μ

variable (μ : ℂ)

/-- The additive group of each member of the family `mixed μ`. -/
instance : (b : Bool) → AddCommGroup (mixed μ b)
  | false => inferInstanceAs (AddCommGroup TrivialModule)
  | true => inferInstanceAs (AddCommGroup (FockQuotient μ))

/-- The complex vector space structure of each member of the family `mixed μ`. -/
instance : (b : Bool) → Module ℂ (mixed μ b)
  | false => inferInstanceAs (Module ℂ TrivialModule)
  | true => inferInstanceAs (Module ℂ (FockQuotient μ))

/-- The action of the Virasoro algebra on each member of the family `mixed μ`. -/
instance : (b : Bool) → LieRingModule VirasoroAlgebra (mixed μ b)
  | false => inferInstanceAs (LieRingModule VirasoroAlgebra TrivialModule)
  | true => inferInstanceAs (LieRingModule VirasoroAlgebra (FockQuotient μ))

/-- The action of the Virasoro algebra on each member of the family `mixed μ` is complex
linear. -/
instance : ∀ b : Bool, LieModule ℂ VirasoroAlgebra (mixed μ b)
  | false => inferInstanceAs (LieModule ℂ VirasoroAlgebra TrivialModule)
  | true => inferInstanceAs (LieModule ℂ VirasoroAlgebra (FockQuotient μ))

/-- Both modules of the family `mixed μ` are irreducible. -/
theorem isIrreducible_mixed : ∀ b : Bool, LieModule.IsIrreducible ℂ VirasoroAlgebra (mixed μ b)
  | false => TrivialModule.isIrreducible
  | true => isIrreducible μ

/-- The two modules of the family `mixed μ` have no common central charge. -/
theorem not_hasCentralCharge_mixed (c : ℂ) :
    ¬ (HasCentralCharge (mixed μ false) c ∧ HasCentralCharge (mixed μ true) c) := by
  rintro ⟨h0, h1⟩
  have e0 : c = 0 := TrivialModule.hasCentralCharge_iff.1 h0
  have e1 : c = 1 := (hasCentralCharge_iff μ).1 h1
  exact one_ne_zero (e1.symm.trans e0)

end FockQuotient

end VirasoroAlgebra
