/-
The quasi-K-matrix in the completion of a quantum group over `O_int`.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.QuasiKSupport
import Canon.Lemmas.QuantumGroup.KMatrix.Basic
import Canon.Lemmas.QuantumGroup.KMatrix.Finite
import Canon.Lemmas.QuantumGroup.HighestWeight.GradedAction
import Canon.Lemmas.QuantumInvariant.WeightFormRing

/-!
# The quasi-K-matrix as an element of the completion

Let `Υ_μ` be the components of a quasi-K-matrix.  On a vector of an object of `O_int` only
finitely many of them are not zero, as the weights are bounded above, so their sum is an element
of `𝒰`.  It is unipotent on the weights, hence invertible, and the recursion of the components
says that it carries `B̄_i` to `B_i`.

## Main results

* `QuantumGroup.Uq.IsQuasiKFamily.mul_coidealGenBar_sub`: the recursion as a commutation.
* `QuantumGroup.OIntRep.exists_quasiK`: the element of `𝒰` and its properties.
-/

universe u

open scoped TensorProduct

namespace QuantumGroup

namespace Uq

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I} {X : Set I} {τ : Equiv.Perm I} {w : List I} {c t : {i // i ∉ X} → k}
  {Υ : (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C)}

/-- The components commute with `F_j` for `j` in `X`. -/
theorem IsQuasiKFamily.mul_F_of_mem (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hΥ : IsQuasiKFamily k q C X τ w c t Υ) {j : I} (hj : j ∈ X) (μ : I →₀ ℤ) :
    Υ μ * F k q (RootDatum.rootLattice C) j = F k q (RootDatum.rootLattice C) j * Υ μ := by
  rw [← sub_eq_zero, mul_F_sub hq (eval_E_eq_zero_iff_mem_radical hC hq) j (hΥ.mem_posSub μ),
    hΥ.derRU_apply, hΥ.derLU_apply, quasiKRight, quasiKLeft, dif_pos hj, dif_pos hj, zero_mul,
    mul_zero, sub_zero, smul_zero]

/-- The commutation of `Υ_μ` with `B̄_i` and `B_i` in each degree: the difference telescopes. -/
theorem IsQuasiKFamily.mul_coidealGenBar_sub (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (hadm : C.IsFormAdmissiblePair X τ)
    (hw : C.IsLongestWordIn X w) (hΥ : IsQuasiKFamily k q C X τ w c t Υ) {i : I} (hi : i ∉ X)
    (μ : I →₀ ℤ) :
    let g := fun ν => coidealBarCoeff k q C X τ w c i •
        (Υ ν * (coidealBarRoot k q C τ w i *
          K k q (RootDatum.rootLattice C) (Finsupp.single i 1))) -
        c ⟨i, hi⟩ • (braidImageE k q C w (τ i) *
          K k q (RootDatum.rootLattice C) (Finsupp.single i (-1)) * Υ ν)
    let h := fun ν => t ⟨i, hi⟩ • (Υ ν * K k q (RootDatum.rootLattice C) (Finsupp.single i 1)) -
        t ⟨i, hi⟩ • (K k q (RootDatum.rootLattice C) (Finsupp.single i (-1)) * Υ ν)
    Υ μ * coidealGenBar k q C X τ w c t i - coidealGen k q C X τ w c t i * Υ μ =
      (g μ - g (μ - (Finsupp.single i 1 - C.thetaWord τ w (Finsupp.single i 1)))) +
      (h μ - h (μ - Finsupp.single i 1)) := by
  intro g h
  set Xi := braidImageE k q C w (τ i)
  obtain ⟨n, hn'⟩ : ∃ n : ℤ,
      (RootDatum.rootLattice C).pairing i (C.thetaWord τ w (Finsupp.single i 1)) = n := ⟨_, rfl⟩
  have hXi : K k q (RootDatum.rootLattice C) (Finsupp.single i (-1)) * Xi =
      ((q ^ n : kˣ) : k) • (Xi * K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) := by
    have hd : Xi ∈ gradedPart k q (RootDatum.rootLattice C)
        (C.wordProd w (Finsupp.single (τ i) 1)) :=
      (braidImageE_mem_posSub_and_gradedPart hC hq (hw.isReducedWord_append_singleton
        fun h' => hi ((hadm.apply_mem_iff i).1 h'))).2
    have hn : C.latticeForm (C.wordProd w (Finsupp.single (τ i) 1)) (Finsupp.single i (-1)) =
        n := by
      rw [← hn', ← latticeForm_single_left_eq_pairing, C.thetaWord_apply,
        Finsupp.mapDomain_single]
      rw [Finsupp.single_neg, map_neg, map_neg, C.latticeForm_comm]
    rw [K_mul_of_mem_gradedPart hd, hn]
  have hF : Υ μ * F k q (RootDatum.rootLattice C) i - F k q (RootDatum.rootLattice C) i * Υ μ =
      Words.cst q C i •
        (derRU q (RootDatum.rootLattice C) i (Υ μ) *
            K k q (RootDatum.rootLattice C) (Finsupp.single i 1) -
          K k q (RootDatum.rootLattice C) (Finsupp.single i (-1)) *
            derLU q (RootDatum.rootLattice C) i (Υ μ)) := by
    rw [mul_F_sub hq (eval_E_eq_zero_iff_mem_radical hC hq) i (hΥ.mem_posSub μ),
      LatticeDatum.rootLattice_root, ← Finsupp.single_neg]
  rw [hΥ.derRU_apply, hΥ.derLU_apply, quasiKRight, quasiKLeft, dif_neg hi, dif_neg hi] at hF
  simp only [mul_smul_comm, smul_mul_assoc, neg_smul, neg_mul, mul_neg, mul_add, add_mul,
    smul_smul, smul_neg, smul_sub, smul_add, mul_inv_cancel_left₀ (Words.cst_ne_zero hq i),
    mul_assoc, hn'] at hF
  rw [coidealGenBar_of_notMem hi, coidealGen_of_notMem hi]
  simp only [g, h, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc]
  have hcoef : ((q ^ (-n) : kˣ) : k) * c ⟨i, hi⟩ * ((q ^ n : kˣ) : k) = c ⟨i, hi⟩ := by
    rw [mul_right_comm, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
      one_mul]
  have hKX : ∀ a, K k q (RootDatum.rootLattice C) (Finsupp.single i (-1)) * (Xi * a) =
      ((q ^ n : kˣ) : k) • (Xi * (K k q (RootDatum.rootLattice C) (Finsupp.single i (-1)) * a)) :=
    fun a => by rw [← mul_assoc, hXi, smul_mul_assoc, mul_assoc]
  rw [hKX, smul_smul] at hF
  rw [hcoef] at hF
  rw [sub_eq_iff_eq_add] at hF
  rw [hF]
  abel

end Uq

namespace OIntRep

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type u} [Field k]
  {q : kˣ} [hfin : Fact C.IsFiniteType]
    [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

/-- The shifts by nonnegative elements of the root lattice that lead from a weight to weights of
an object of `O_int` are finitely many. -/
theorem finite_nonneg_shifts (M : OIntRep C q) (x : I → ℤ) :
    {μ : I →₀ ℤ | 0 ≤ μ ∧ M.weightPiece (x + C.toWeight ⇑μ) ≠ ⊥}.Finite := by
  classical
  obtain ⟨T, hT⟩ := M.exists_bound
  refine Set.Finite.subset (T.finite_toSet.biUnion (t := fun y => {μ : I →₀ ℤ | 0 ≤ μ ∧
    ∃ β : I → ℕ, C.toWeight (fun i => μ i + β i) = y - x}) fun y _ => ?_) ?_
  · by_cases hne : ∃ σ : I → ℤ, C.toWeight σ = y - x
    · obtain ⟨σ, hσ⟩ := hne
      refine ((Set.finite_Icc 0 σ).preimage DFunLike.coe_injective.injOn).subset ?_
      rintro μ ⟨h0, β, h⟩
      refine ⟨fun i => h0 i, fun i => ?_⟩
      have : μ i + (β i : ℤ) = σ i :=
          congrFun ((CartanDatum.IsFiniteType.toWeight_injective hfin.out) (h.trans hσ.symm)) i
      change μ i ≤ σ i
      omega
    · exact Set.Finite.subset Set.finite_empty fun μ ⟨_, β, h⟩ => hne ⟨_, h⟩
  · rintro μ ⟨h0, hμ⟩
    obtain ⟨y, hy, β, h⟩ := hT _ hμ
    refine Set.mem_biUnion hy ⟨h0, β, ?_⟩
    rw [show (fun i => μ i + (β i : ℤ)) = ⇑μ + fun i => (β i : ℤ) from rfl,
      CartanDatum.toWeight_add]
    rw [eq_sub_iff_add_eq] at h
    rw [eq_sub_iff_add_eq, ← h]
    abel

section Family

variable {Υ : (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C)}

/-- Only finitely many components of a graded family of nonnegative degrees are not zero on a
given vector. -/
theorem finite_support_rho
    (hgr : ∀ μ, Υ μ ∈ Uq.gradedPart k q (RootDatum.rootLattice C) μ)
    (hneg : ∀ μ, ¬ 0 ≤ μ → Υ μ = 0) (M : OIntRep C q) (v : M.V) :
    (Function.support fun μ => M.ρ (Υ μ) v).Finite := by
  have hv : v ∈ ⨆ x, M.weightPiece x := by
    rw [show ⨆ x, M.weightPiece x = ⊤ from M.iSup_weightSpace]; exact Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | zero => simp [Function.support]
  | add a b _ _ ha hb =>
    refine (ha.union hb).subset fun μ hμ => ?_
    simp only [Set.mem_union, Function.mem_support] at hμ ⊢
    by_contra h
    simp only [not_or, not_not] at h
    exact hμ (by rw [map_add, h.1, h.2, add_zero])
  | mem x v hv =>
    refine (finite_nonneg_shifts M x).subset fun μ hμ => ?_
    refine ⟨by_contra fun h => hμ ?_, fun h => hμ ?_⟩
    · simp only [hneg μ h, map_zero, LinearMap.zero_apply]
    · have hmem : M.ρ (Υ μ) v ∈ M.weightPiece (x + C.toWeight ⇑μ) :=
        Uq.smul_mem_weightSpace_of_mem_gradedPart (V := RepModule M.ρ) (hgr μ) hv
      rwa [h, Submodule.mem_bot] at hmem

/-- The sum of a graded family of nonnegative degrees in `𝒰`. -/
theorem exists_completion_finsum
    (hgr : ∀ μ, Υ μ ∈ Uq.gradedPart k q (RootDatum.rootLattice C) μ)
    (hneg : ∀ μ, ¬ 0 ≤ μ → Υ μ = 0) :
    ∃ Z : completion C q, ∀ (M : OIntRep C q) (v : M.V),
      Z.1 M v = ∑ᶠ μ, M.ρ (Υ μ) v := by
  refine ⟨⟨fun M =>
    { toFun := fun v => ∑ᶠ μ, M.ρ (Υ μ) v
      map_add' := fun v v' => by
        simp only [map_add]
        exact finsum_add_distrib (finite_support_rho hgr hneg M v)
          (finite_support_rho hgr hneg M v')
      map_smul' := fun a v => by
        simp only [map_smul, RingHom.id_apply]
        exact (smul_finsum' a (finite_support_rho hgr hneg M v)).symm }, ?_⟩,
    fun _ _ => rfl⟩
  intro M N f hf
  refine LinearMap.ext fun v => ?_
  simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk]
  refine (f.toAddMonoidHom.map_finsum (finite_support_rho hgr hneg M v)).trans
    (finsum_congr fun μ => ?_)
  exact LinearMap.congr_fun (hf (Υ μ)) v

/-- The sum of a graded family of nonnegative degrees that starts with `1` is invertible. -/
theorem isUnit_of_eq_finsum
    (hgr : ∀ μ, Υ μ ∈ Uq.gradedPart k q (RootDatum.rootLattice C) μ)
    (hneg : ∀ μ, ¬ 0 ≤ μ → Υ μ = 0) (h1 : Υ 0 = 1) {Z : completion C q}
    (hZ : ∀ (M : OIntRep C q) (v : M.V), Z.1 M v = ∑ᶠ μ, M.ρ (Υ μ) v) : IsUnit Z := by
  classical
  refine isUnit_completion fun M => ?_
  set f : Module.End k M.V := 1 - Z.1 M with hf
  have hmem : ∀ v, v ∈ f.maxGenEigenspace 0 ↔ ∃ n : ℕ, (f ^ n) v = 0 := fun v => by
    simp [Module.End.mem_maxGenEigenspace]
  have hstep : ∀ v, f v ∈ f.maxGenEigenspace 0 → v ∈ f.maxGenEigenspace 0 := fun v hv => by
    obtain ⟨n, hn⟩ := (hmem _).1 hv
    exact (hmem _).2 ⟨n + 1, by rwa [pow_succ, Module.End.mul_apply]⟩
  have hwt : ∀ x, ∀ v ∈ M.weightPiece x, v ∈ f.maxGenEigenspace 0 := by
    intro x
    induction hn : {μ : I →₀ ℤ | 0 ≤ μ ∧ M.weightPiece (x + C.toWeight ⇑μ) ≠ ⊥}.ncard
      using Nat.strong_induction_on generalizing x with
    | _ n ih =>
    intro v hv
    refine hstep v ?_
    have hfin := finite_support_rho hgr hneg M v
    have hsum : f v = -∑ μ ∈ hfin.toFinset.erase 0, M.ρ (Υ μ) v := by
      rw [hf, LinearMap.sub_apply, Module.End.one_apply, hZ,
        finsum_eq_sum_of_support_subset (fun μ => M.ρ (Υ μ) v) (s := insert 0 hfin.toFinset)
          fun μ hμ => Finset.mem_insert_of_mem (hfin.mem_toFinset.2 hμ),
        ← Finset.add_sum_erase _ _ (Finset.mem_insert_self 0 _), h1, map_one,
        Module.End.one_apply, Finset.erase_insert_eq_erase, sub_add_cancel_left]
    rw [hsum]
    refine neg_mem (sum_mem fun μ hμ => ?_)
    obtain ⟨hμ0, hμ⟩ := Finset.mem_erase.1 hμ
    have hne : M.ρ (Υ μ) v ≠ 0 := hfin.mem_toFinset.1 hμ
    have hvμ : M.ρ (Υ μ) v ∈ M.weightPiece (x + C.toWeight ⇑μ) :=
      Uq.smul_mem_weightSpace_of_mem_gradedPart (V := RepModule M.ρ) (hgr μ) hv
    have hμnn : 0 ≤ μ := by_contra fun h => hne (by rw [hneg μ h, map_zero, LinearMap.zero_apply])
    refine ih _ ?_ _ rfl _ hvμ
    rw [← hn, ← Set.ncard_image_of_injective _ (add_right_injective μ)]
    refine Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset ?_).2 ⟨0, ⟨le_rfl, ?_⟩, ?_⟩)
      (finite_nonneg_shifts M x)
    · rintro _ ⟨ν, ⟨hν0, hν⟩, rfl⟩
      refine ⟨add_nonneg hμnn hν0, ?_⟩
      rwa [Finsupp.coe_add, CartanDatum.toWeight_add, ← add_assoc]
    · rw [Finsupp.coe_zero, CartanDatum.toWeight_zero, add_zero]
      intro h
      rw [h, Submodule.mem_bot] at hv
      exact hne (by rw [hv, map_zero])
    · rintro ⟨ν, ⟨hν0, -⟩, h⟩
      refine hμ0 (le_antisymm ?_ hμnn)
      calc μ ≤ μ + ν := le_add_of_nonneg_right hν0
        _ = 0 := h
  have hnil : ∀ v, ∃ n : ℕ, (f ^ n) v = 0 := fun v => by
    have htop : (⊤ : Submodule k M.V) ≤ f.maxGenEigenspace 0 := by
      rw [← show ⨆ x, M.weightPiece x = ⊤ from M.iSup_weightSpace]
      exact iSup_le fun x v hv => hwt x v hv
    exact (hmem v).1 (htop Submodule.mem_top)
  have hZf : Z.1 M = 1 - f := by rw [hf, sub_sub_cancel]
  refine (Module.End.isUnit_iff _).2 ⟨(injective_iff_map_eq_zero _).2 fun v hv => ?_, fun v => ?_⟩
  · obtain ⟨n, hn⟩ := hnil v
    have hfix : f v = v := by
      rw [hf, LinearMap.sub_apply, Module.End.one_apply, hv, sub_zero]
    rw [← hn]
    clear hn
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, Module.End.mul_apply, hfix, ← ih]
  · obtain ⟨n, hn⟩ := hnil v
    refine ⟨(∑ j ∈ Finset.range n, f ^ j) v, ?_⟩
    rw [hZf, ← Module.End.mul_apply, mul_neg_geom_sum, LinearMap.sub_apply,
      Module.End.one_apply, hn, sub_zero]

omit [Fintype I] [DecidableEq I] in
/-- A shifted difference of a finitely supported function has sum zero. -/
theorem finsum_sub_shift_eq_zero {V : Type*} [AddCommGroup V] {g : (I →₀ ℤ) → V}
    (hg : (Function.support g).Finite) (β : I →₀ ℤ) :
    (Function.support fun μ => g μ - g (μ - β)).Finite ∧ ∑ᶠ μ, (g μ - g (μ - β)) = 0 := by
  have hg' : (Function.support fun μ => g (μ - β)).Finite :=
    hg.preimage (sub_left_injective.injOn)
  refine ⟨(hg.union hg').subset (Function.support_sub _ _), ?_⟩
  rw [finsum_sub_distrib hg hg', sub_eq_zero]
  exact (finsum_comp_equiv (Equiv.subRight β)).symm

end Family

section Tensor

omit [DecidableEq I] in
/-- An element of `U⁺` acts on the first factor of a tensor with a vector killed by all `E_i`. -/
theorem tensorRho_apply_tmul_of_mem_posSub (M N : OIntRep C q)
    {u : Uq k q (RootDatum.rootLattice C)} (hu : u ∈ Uq.posSub q (RootDatum.rootLattice C))
    (m : M.V) {v : N.V} (hv : ∀ i, N.ρ (Uq.E k q (RootDatum.rootLattice C) i) v = 0) :
    tensorRho M.ρ N.ρ u (m ⊗ₜ[k] v) = M.ρ u m ⊗ₜ[k] v := by
  obtain ⟨x, rfl⟩ := hu
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, LinearMap.add_apply, ha, hb, TensorProduct.add_tmul]
  | single l r =>
    simp only [Words.eval_single, map_smul, LinearMap.smul_apply, ← TensorProduct.smul_tmul']
    congr 1
    clear r
    induction l generalizing m with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, ih]
      rw [tensorRho_apply, Uq.comulOp_E]
      rw [map_add, map_add, LinearMap.add_apply, Algebra.TensorProduct.map_tmul,
        Algebra.TensorProduct.map_tmul, map_one]
      change _ ⊗ₜ[k] v + _ ⊗ₜ[k] N.ρ (Uq.E k q (RootDatum.rootLattice C) i) v = _
      rw [hv i, TensorProduct.tmul_zero, add_zero]

omit [DecidableEq I] in
/-- An element of `U⁺` of nonzero degree kills the vectors killed by all `E_i`. -/
theorem rho_apply_eq_zero_of_mem_posSub (N : OIntRep C q) {μ : I →₀ ℤ} (hμ : μ ≠ 0)
    {u : Uq k q (RootDatum.rootLattice C)} (hu : u ∈ Uq.posSub q (RootDatum.rootLattice C))
    (hμu : u ∈ Uq.gradedPart k q (RootDatum.rootLattice C) μ) {v : N.V}
    (hv : ∀ i, N.ρ (Uq.E k q (RootDatum.rootLattice C) i) v = 0) : N.ρ u v = 0 := by
  obtain ⟨x, h0, rfl⟩ := Uq.exists_eval_eq_of_mem_gradedPart hμ hu hμu
  rw [← Finsupp.sum_single x, Finsupp.sum, map_sum, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun l hl => ?_
  rcases List.eq_nil_or_concat l with rfl | ⟨l', i, rfl⟩
  · rw [h0, Finsupp.single_zero, map_zero, map_zero, LinearMap.zero_apply]
  · simp [Words.eval_single, List.concat_eq_append, hv i]

end Tensor

/-- **The quasi-K-matrix in `𝒰`.**  From components there is an invertible `Υ` in `𝒰` with
`B_i Υ = Υ B̄_i` that commutes with `E_j`, `F_j`, `j` in `X`, and with `K_β`, `Θ β = β`, and
that acts on the tensor with a vector killed by all `E_i` through the first factor. -/
theorem exists_quasiK
    (hC : C.IsFiniteType) {X : Set I} {τ : Equiv.Perm I} (hadm : C.IsFormAdmissiblePair X τ)
    {w : List I} (hw : C.IsLongestWordIn X w) {c t : {i // i ∉ X} → k}
    (ht : ∀ j, t j ≠ 0 → τ j = j ∧ ∀ l ∈ X, C.cartan j l = 0)
    {Υ : (I →₀ ℤ) → Uq k q (RootDatum.rootLattice C)}
    (hΥ : Uq.IsQuasiKFamily k q C X τ w c t Υ) :
    ∃ Z : completion C q, (∀ (M : OIntRep C q) (v : M.V),
        Z.1 M v = ∑ᶠ μ, M.ρ (Υ μ) v) ∧
      IsUnit Z ∧
      (∀ i, ofUq C q (Uq.coidealGen k q C X τ w c t i) * Z =
        Z * ofUq C q (Uq.coidealGenBar k q C X τ w c t i)) ∧
      (∀ j ∈ X, Commute (ofUq C q (Uq.E k q (RootDatum.rootLattice C) j)) Z) ∧
      (∀ j ∈ X, Commute (ofUq C q (Uq.F k q (RootDatum.rootLattice C) j)) Z) ∧
      (∀ β, C.thetaWord τ w β = β →
        Commute (ofUq C q (Uq.K k q (RootDatum.rootLattice C) β)) Z) ∧
      (∀ (N : OIntRep C q) (v : N.V),
        (∀ i, N.ρ (Uq.E k q (RootDatum.rootLattice C) i) v = 0) → Z.1 N v = v) ∧
      ∀ (M N : OIntRep C q) (m : M.V) (v : N.V),
        (∀ i, N.ρ (Uq.E k q (RootDatum.rootLattice C) i) v = 0) →
          Z.1 (M.tensor N) (m ⊗ₜ[k] v) = Z.1 M m ⊗ₜ[k] v := by
  have hfs := fun (M : OIntRep C q) =>
    finite_support_rho hΥ.mem_gradedPart hΥ.apply_of_not_nonneg M
  obtain ⟨Z, hZ⟩ := exists_completion_finsum hΥ.mem_gradedPart hΥ.apply_of_not_nonneg
  -- both sides as sums over the components
  have hL : ∀ a M v, (ofUq C q a * Z).1 M v = ∑ᶠ μ, M.ρ (a * Υ μ) v := fun a M v => by
    show M.ρ a (Z.1 M v) = _
    rw [hZ]
    simp only [map_mul, Module.End.mul_apply]
    exact (M.ρ a).toAddMonoidHom.map_finsum (hfs M v)
  have hR : ∀ a M v, (Z * ofUq C q a).1 M v = ∑ᶠ μ, M.ρ (Υ μ * a) v := fun a M v => by
    show Z.1 M (M.ρ a v) = _
    simp only [hZ, map_mul, Module.End.mul_apply]
  have hcomm : ∀ a, (∀ μ, Υ μ * a = a * Υ μ) → Commute (ofUq C q a) Z := fun a ha =>
    Subtype.ext (funext fun M => LinearMap.ext fun v => by
      rw [hL, hR]
      simp only [ha])
  have hE : ∀ j ∈ X, Commute (ofUq C q (Uq.E k q (RootDatum.rootLattice C) j)) Z := fun j hj =>
    Subtype.ext (funext fun M => by
      have hF := congrArg (fun W : completion C q => W.1 M)
        (hcomm _ (hΥ.mul_F_of_mem hC hq.out hj)).eq
      have hK := congrArg (fun W : completion C q => W.1 M) (hcomm _ fun μ =>
        (hΥ.commute_K hC hq.out hadm hw ht (hadm.thetaWord_single_of_mem hw hj) μ).eq.symm).eq
      exact (commute_E_of_commute M (Z.1 M) j hF.symm hK.symm).eq.symm)
  refine ⟨Z, hZ, isUnit_of_eq_finsum hΥ.mem_gradedPart hΥ.apply_of_not_nonneg
    hΥ.apply_zero hZ, fun i => ?_, fun j hj => hE j hj,
    fun j hj => hcomm _ (hΥ.mul_F_of_mem hC hq.out hj),
    fun β hβ => hcomm _ fun μ => (hΥ.commute_K hC hq.out hadm hw ht hβ μ).eq.symm,
    fun N v hv => ?_, fun M N m v hv => ?_⟩
  · by_cases hi : i ∈ X
    · rw [Uq.coidealGen_of_mem hi, Uq.coidealGenBar_of_mem hi]
      exact hcomm _ (hΥ.mul_F_of_mem hC hq.out hi)
    refine Subtype.ext (funext fun M => LinearMap.ext fun v => ?_)
    have hleft : ∀ a, (Function.support fun μ => M.ρ (a * Υ μ) v).Finite := fun a =>
      (hfs M v).subset fun μ hμ h => hμ (by simp [Module.End.mul_apply, h])
    have hright : ∀ a, (Function.support fun μ => M.ρ (Υ μ * a) v).Finite := fun a => by
      simpa only [map_mul, Module.End.mul_apply] using hfs M (M.ρ a v)
    rw [hL, hR, eq_comm, ← sub_eq_zero, ← finsum_sub_distrib (hright _) (hleft _)]
    simp only [← LinearMap.sub_apply, ← map_sub,
      hΥ.mul_coidealGenBar_sub hC hq.out hadm hw hi]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    have hfin : ∀ (r r' : k) (a a' : Uq k q (RootDatum.rootLattice C)), (Function.support
        fun ν => M.ρ (r • (Υ ν * a)) v - M.ρ (r' • (a' * Υ ν)) v).Finite := fun r r' a a' => by
      refine ((hright a).union (hleft a')).subset fun ν hν => ?_
      simp only [Set.mem_union, Function.mem_support, map_smul, LinearMap.smul_apply] at hν ⊢
      by_contra h
      simp only [not_or, not_not] at h
      exact hν (by rw [h.1, h.2, smul_zero, smul_zero, sub_zero])
    obtain ⟨hg, hg0⟩ := finsum_sub_shift_eq_zero (hfin (Uq.coidealBarCoeff k q C X τ w c i)
        (c ⟨i, hi⟩) (Uq.coidealBarRoot k q C τ w i *
          Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
        (Uq.braidImageE k q C w (τ i) *
          Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))))
      (Finsupp.single i 1 - C.thetaWord τ w (Finsupp.single i 1))
    obtain ⟨hh, hh0⟩ := finsum_sub_shift_eq_zero (hfin (t ⟨i, hi⟩) (t ⟨i, hi⟩)
        (Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
        (Uq.K k q (RootDatum.rootLattice C) (Finsupp.single i (-1)))) (Finsupp.single i 1)
    exact (finsum_add_distrib hg hh).trans (by rw [hg0, hh0, add_zero])
  · rw [hZ, finsum_eq_single _ (0 : I →₀ ℤ) fun μ hμ =>
      rho_apply_eq_zero_of_mem_posSub N hμ (hΥ.mem_posSub μ) (hΥ.mem_gradedPart μ) hv,
      hΥ.apply_zero, map_one, Module.End.one_apply]
  · refine (hZ (M.tensor N) _).trans ?_
    rw [hZ]
    refine Eq.trans (finsum_congr fun μ => ?_)
      (((TensorProduct.mk k M.V N.V).flip v).toAddMonoidHom.map_finsum (hfs M m)).symm
    exact tensorRho_apply_tmul_of_mem_posSub M N (hΥ.mem_posSub μ) m hv

end OIntRep

end QuantumGroup
