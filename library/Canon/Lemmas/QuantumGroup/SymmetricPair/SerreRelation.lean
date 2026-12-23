/-
Quantum Serre relations between the generators of a symmetric pair coideal subalgebra.
-/
import Canon.Lemmas.QuantumGroup.SymmetricPair.CoidealSpan
import Canon.Lemmas.QuantumGroup.SymmetricPair.SerreValue
import Canon.Lemmas.QuantumGroup.SymmetricPair.AntiFixed
import Canon.Lemmas.QuantumGroup.SymmetricPair.Coideal

/-!
# Quantum Serre relations between the `B_i`

For an admissible pair and admissible parameters the quantum Serre element `Y` of `B_i`, `B_j` is
in the span of the `a B_J`, `a ∈ P_Θ`, with `J` shorter than the Serre words
(`Uq.qSerre_coidealGen_mem_coidealSpan`).

With `λ` the weight of the Serre words, `(id ⊗ f) (Δ Y)` is `f (K_(-λ)) Y` up to such terms.  The
coordinate functionals `f` show that a term `E_I K_μ F_J` of `Y` with `μ - |J| = -λ` has
`I = J = ∅`, and that term is absent as well (`Uq.coord_qSerre_coidealGen_eq_zero`).
-/

namespace QuantumGroup

open Finsupp

namespace CartanDatum

variable {I : Type*} (C : CartanDatum I) {X : Set I} {τ : Equiv.Perm I} {w : List I}

/-- `Θ` does not fix `α_l - n α_i - α_j` for `i` outside `X`, unless `j` is in `X` and `n = 1`. -/
theorem thetaWord_sub_ne_self (hτX : ∀ a, τ a ∈ X ↔ a ∈ X) (hwX : ∀ a ∈ w, a ∈ X) {i j l : I}
    {n : ℕ} (hi : i ∉ X) (hn : 0 < n) (h : ¬(j ∈ X ∧ n = 1)) :
    C.thetaWord τ w (single l 1 - (single i (n : ℤ) + single j 1)) ≠
      single l 1 - (single i (n : ℤ) + single j 1) := by
  classical
  set ht : (I →₀ ℤ) →+ ℤ :=
    Finsupp.liftAddHom fun m => if m ∈ X then 0 else AddMonoidHom.id ℤ
  have hsingle : ∀ m v, ht (single m v) = if m ∈ X then 0 else v := fun m v => by
    simp only [ht, liftAddHom_apply_single]
    split_ifs <;> simp
  have hword : ∀ (u : List I), (∀ a ∈ u, a ∈ X) → ∀ v, ht (C.wordProd u v) = ht v := by
    intro u hu
    induction u with
    | nil => simp
    | cons a u ih =>
      intro v
      rw [List.forall_mem_cons] at hu
      rw [wordProd_cons, AddMonoidHom.comp_apply]
      conv_rhs => rw [← ih hu.2 v]
      generalize C.wordProd u v = x
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
      | single m v =>
        rw [rootLatticeReflection_single, map_sub, hsingle a, if_pos hu.1, sub_zero]
  have hθ : ∀ v, ht (C.thetaWord τ w v) = -ht v := fun v => by
    rw [thetaWord_apply, map_neg, hword w hwX]
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => rw [mapDomain_add, map_add, map_add]; omega
    | single m v =>
      rw [mapDomain_single, hsingle, hsingle]
      simp [hτX]
  intro hfix
  have h0 := hθ (single l 1 - (single i (n : ℤ) + single j 1))
  rw [hfix, map_sub, map_add, hsingle, hsingle, hsingle, if_neg hi] at h0
  by_cases hj : j ∈ X
  · rw [if_pos hj] at h0
    have : n ≠ 1 := fun hn1 => h ⟨hj, hn1⟩
    split_ifs at h0 <;> omega
  · rw [if_neg hj] at h0
    split_ifs at h0 <;> omega

end CartanDatum

namespace Uq

variable {I : Type*} [DecidableEq I] {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

section antiFixed

variable (q C) in
/-- The span of the elements of a degree `ν` with `ν + γ` negated by `Θ`. -/
noncomputable def antiFixedSpan (τ : Equiv.Perm I) (w : List I) (γ : I →₀ ℤ) :
    Submodule k (Uq k q (RootDatum.rootLattice C)) :=
  Submodule.span k {y | ∃ ν, y ∈ gradedPart k q (RootDatum.rootLattice C) ν ∧
    C.thetaWord τ w (ν + γ) = -(ν + γ)}

variable {τ : Equiv.Perm I} {w : List I}

omit [DecidableEq I] in
theorem mul_mem_antiFixedSpan {γ γ' : I →₀ ℤ} {x y : Uq k q (RootDatum.rootLattice C)}
    (hx : x ∈ antiFixedSpan q C τ w γ) (hy : y ∈ antiFixedSpan q C τ w γ') :
    x * y ∈ antiFixedSpan q C τ w (γ + γ') := by
  have h := Submodule.mul_mem_mul hx hy
  rw [antiFixedSpan, antiFixedSpan, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨a, ⟨ν, ha, hν⟩, a', ⟨ν', ha', hν'⟩, rfl⟩
  refine ⟨ν + ν', SetLike.mul_mem_graded ha ha', ?_⟩
  rw [add_add_add_comm, map_add, hν, hν', ← neg_add]

omit [DecidableEq I] in
theorem one_mem_antiFixedSpan :
    (1 : Uq k q (RootDatum.rootLattice C)) ∈ antiFixedSpan q C τ w 0 :=
  Submodule.subset_span ⟨0, SetLike.one_mem_graded _, by simp⟩

end antiFixed

variable [Fintype I] {σ : RatFunc ℚ →+* k} {X : Set I} {τ : Equiv.Perm I} {w : List I}
  {c s : {i // i ∉ X} → k}
variable (hσ : σ RatFunc.X = q) (hC : C.IsFiniteType) (hadm : C.IsFormAdmissiblePair X τ)
  (hw : C.IsLongestWordIn X w) (hcs : C.IsWordAdmissibleParameters X τ w c s)
include hσ hC hadm hw

include hcs

/-- The degrees in `B_L` differ from `-|L|` by weights negated by `Θ`. -/
theorem coidealWord_mem_antiFixedSpan (L : List I) :
    coidealWord k q C X τ w c s L ∈ antiFixedSpan q C τ w (wordRootSum L) := by
  have hinv := hadm.thetaWord_thetaWord hw
  have hgen : ∀ i, coidealGen k q C X τ w c s i ∈ antiFixedSpan q C τ w (single i 1) := by
    intro i
    have hF : F k q (RootDatum.rootLattice C) i ∈ antiFixedSpan q C τ w (single i 1) :=
      Submodule.subset_span ⟨_, F_mem_gradedPart k q _ i,
        by simp [LatticeDatum.rootLattice_root]⟩
    by_cases hi : i ∈ X
    · rw [coidealGen_of_mem hi]
      exact hF
    rw [coidealGen_of_notMem hi]
    refine add_mem (add_mem hF (Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨C.wordProd w (single (τ i) 1) + 0, SetLike.mul_mem_graded
        (braidImageE_mem_posSub_and_gradedPart hC (pow_ne_one_of_map_X hσ)
          (hw.isReducedWord_append_singleton fun h => hi ((hadm.apply_mem_iff i).mp h))).2
        (K_mem_gradedPart k q _ _), ?_⟩))) ?_
    · have h0 : C.wordProd w (single (τ i) 1) = -C.thetaWord τ w (single i 1) := by
        simp [CartanDatum.thetaWord_apply, mapDomain_single]
      rw [add_zero, h0, map_add, map_neg, hinv]
      abel
    · by_cases h0 : s ⟨i, hi⟩ = 0
      · rw [h0, zero_smul]
        exact zero_mem _
      obtain ⟨hti, hperp⟩ := (hcs.2.2 ⟨i, hi⟩ h0).1
      refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, K_mem_gradedPart k q _ _, ?_⟩)
      rw [zero_add, CartanDatum.thetaWord_apply, mapDomain_single, show τ i = i from hti,
        C.wordProd_single_of_orthogonal fun a ha =>
          C.cartan_eq_zero_symm (hperp a (hw.1 a ha))]
  induction L with
  | nil => simpa using one_mem_antiFixedSpan
  | cons i L ih =>
    rw [coidealWord_cons, wordRootSum_cons]
    exact mul_mem_antiFixedSpan (hgen i) ih

/-- The coordinate at `K_(-λ)` of the Serre element of the `B_i`, `B_j` vanishes when `Θ` negates
the weight `λ` of the Serre words. -/
theorem coord_qSerre_coidealGen_eq_zero {T : Set (List I)}
    {b : Module.Basis (T × (I →₀ ℤ) × T) k (Uq k q (RootDatum.rootLattice C))}
    (hb : ∀ p, b p = ((p.1 : List I).map (E k q (RootDatum.rootLattice C))).prod *
      K k q (RootDatum.rootLattice C) p.2.1 * negWord k q C (p.2.2 : List I))
    (hwb : ∀ J, negWord k q C J ∈ Submodule.span k
      (negWord k q C '' {J' | J' ∈ T ∧ wordRootSum J' = wordRootSum J}))
    (hnil : [] ∈ T) {i j : I} (hij : i ≠ j) (hi : i ∉ X)
    (h : ¬(j ∈ X ∧ C.serreExp i j = 1))
    (hΘ : C.thetaWord τ w (single i (C.serreExp i j : ℤ) + single j 1) =
      -(single i (C.serreExp i j : ℤ) + single j 1)) :
    b.coord (⟨[], hnil⟩, -(single i (C.serreExp i j : ℤ) + single j 1), ⟨[], hnil⟩)
      (qSerre k (q ^ C.d i) (C.serreExp i j) (coidealGen k q C X τ w c s i)
        (coidealGen k q C X τ w c s j)) = 0 := by
  have : CharZero k := charZero_of_injective_ringHom σ.injective
  have hq := pow_ne_one_of_map_X hσ
  have hn := C.serreExp_pos hij
  set n := C.serreExp i j with hndef
  rw [CartanDatum.thetaWord_apply, neg_inj, mapDomain_add, mapDomain_single,
    mapDomain_single] at hΘ
  have hout : ∀ m ∉ X, single (τ i) (n : ℤ) m + single (τ j) (1 : ℤ) m =
      single i (n : ℤ) m + single j (1 : ℤ) m := by
    intro m hm
    have h1 := DFunLike.congr_fun hΘ m
    rw [C.wordProd_apply_of_not_mem fun h' => hm (hw.1 m h')] at h1
    simpa using h1
  have hti : τ i ∉ X := fun h => hi ((hadm.apply_mem_iff i).mp h)
  by_cases hj : j ∈ X
  · exfalso
    have hτi : τ i = i := by
      by_contra hne
      have h1 := hout i hi
      have hne' : τ j ≠ i := fun e => hi (e ▸ (hadm.apply_mem_iff j).mpr hj)
      rw [single_eq_same, single_eq_of_ne (Ne.symm hne), single_eq_of_ne hne'.symm,
        single_eq_of_ne hij] at h1
      omega
    have hsmul : single i (n : ℤ) = (n : ℤ) • single i 1 := by simp
    have h1 := DFunLike.congr_fun hΘ j
    rw [hτi, map_add, hsmul, map_zsmul,
      hadm.wordProd_single w hw _ ((hadm.apply_mem_iff j).mpr hj), hadm.involutive j] at h1
    simp [hij.symm] at h1
    have hdvd : (n : ℤ) ∣ 2 := ⟨C.wordProd w (single i 1) j, by linarith⟩
    have hn2 : n = 2 := by
      have hle := Nat.le_of_dvd two_pos (Int.natCast_dvd_natCast.mp hdvd)
      have : n ≠ 1 := fun e => h ⟨hj, e⟩
      omega
    rw [hτi, hn2] at hΘ
    exact CartanDatum.IsFormAdmissiblePair.false_of_wordProd_two C hadm hw hi hj hτi hΘ
  have htj : τ j ∉ X := fun h => hj ((hadm.apply_mem_iff j).mp h)
  have hmap : single (τ i) (n : ℤ) + single (τ j) 1 = single i (n : ℤ) + single j 1 := by
    ext m
    by_cases hm : m ∈ X
    · rw [Finsupp.add_apply, Finsupp.add_apply, single_eq_of_ne (fun e : m = τ i => hti (e ▸ hm)),
        single_eq_of_ne (fun e : m = τ j => htj (e ▸ hm)),
        single_eq_of_ne (fun e : m = i => hi (e ▸ hm)),
        single_eq_of_ne (fun e : m = j => hj (e ▸ hm))]
    · simpa using hout m hm
  rw [hmap] at hΘ
  have horth : ∀ x, (x = i ∨ x = j) → ∀ a ∈ X, C.cartan a x = 0 := by
    intro x hx a ha
    refine C.cartan_eq_zero_of_wordProd_eq_self hadm.apply_mem_iff (hadm.wordProd_single w hw)
      hΘ (fun l => ?_) (fun l hl => ?_) ha ?_
    · by_cases hli : l = i <;> by_cases hlj : l = j <;> simp_all
    · simp [show l ≠ i from fun e => hi (e ▸ hl), show l ≠ j from fun e => hj (e ▸ hl)]
    · rcases hx with rfl | rfl
      · simp [hij]; omega
      · simp [hij.symm]
  have hT : ∀ x, (x = i ∨ x = j) →
      braidImageE k q C w x = E k q (RootDatum.rootLattice C) x := fun x hx =>
    braidImageE_eq_E_of_orthogonal hC hq fun a ha => horth x hx a (hw.1 a ha)
  have hcase : τ i = i ∧ τ j = j ∨ τ i = j ∧ τ j = i ∧ n = 1 := by
    have h1 := DFunLike.congr_fun hmap (τ i)
    have h2 := DFunLike.congr_fun hmap (τ j)
    have hne : τ i ≠ τ j := fun e => hij (τ.injective e)
    by_cases e1 : τ i = i
    · left
      refine ⟨e1, ?_⟩
      by_contra e2
      have e3 : τ j ≠ i := fun e => hne (e1.trans e.symm)
      simp [e1, e2, e3] at h2
    · right
      have e2 : τ i = j := by
        by_contra e2
        simp [e1, e2, hne] at h1
        omega
      have e3 : τ j = i := by rw [← e2]; exact hadm.involutive i
      refine ⟨e2, e3, ?_⟩
      simp [e2, e3, hij.symm] at h1
      omega
  rw [coidealGen_of_notMem hi, coidealGen_of_notMem hj]
  rcases hcase with ⟨eti, etj⟩ | ⟨eti, etj, hn1⟩
  · rw [eti, etj, hT i (Or.inl rfl), hT j (Or.inr rfl)]
    exact coord_qSerre_selfDual_eq_zero hb hwb hnil _ i j _ _ _ _ hij two_ne_zero
      (hcs.1 ⟨i, hi⟩) fun hs => (hcs.2.2 ⟨j, hj⟩ hs).2 ⟨i, hi⟩ eti
        (fun l hl => C.cartan_eq_zero_symm (horth i (Or.inl rfl) l hl))
        fun e => hij (congrArg Subtype.val e)
  · have hs : ∀ x (hx : x ∉ X), τ x ≠ x → s ⟨x, hx⟩ = 0 := fun x hx hne => by
      by_contra h0
      exact hne (hcs.2.2 ⟨x, hx⟩ h0).1.1
    have ha : C.cartan i j = 0 := by
      have := C.cartan_nonpos i j hij
      rw [hndef, CartanDatum.serreExp] at hn1
      omega
    have hwj : C.wordProd w (single j 1) = single j 1 :=
      C.wordProd_single_of_orthogonal fun a ha => horth j (Or.inr rfl) a (hw.1 a ha)
    have hc : c ⟨i, hi⟩ = c ⟨j, hj⟩ := by
      refine hcs.2.1 ⟨i, hi⟩ ⟨j, hj⟩ eti hij.symm ?_
      rw [CartanDatum.thetaWord_apply, mapDomain_single, eti, hwj, map_neg,
        rootLattice_pairing_single, C.cartan_eq_zero_symm ha]
      simp
    rw [hs i hi (by rw [eti]; exact hij.symm), hs j hj (by rw [etj]; exact hij), eti, etj,
      hT i (Or.inl rfl), hT j (Or.inr rfl), hn1, qSerre_exp_one, zero_smul, zero_smul, add_zero,
      add_zero, hc]
    refine coord_commutator_swapped_eq_zero hb hwb hnil _ i j _ hij ?_ ?_
    · rw [← hadm.isFormAutomorphism.d_apply i, eti]
    · simp [single_neg, add_comm]

/-- **The quantum Serre relations of the `B_i`.** -/
theorem qSerre_coidealGen_mem_coidealSpan {i j : I} (hij : i ≠ j) :
    qSerre k (q ^ C.d i) (C.serreExp i j) (coidealGen k q C X τ w c s i)
        (coidealGen k q C X τ w c s j) ∈
      coidealSpan q C τ w c s {J | J.length < C.serreExp i j + 1} := by
  have hq := pow_ne_one_of_map_X hσ
  have hX := fun l (hl : l ∈ X) => hadm.thetaWord_single_of_mem hw hl
  have hzero : ∀ {i j : I}, i ≠ j → i ∈ X →
      qSerre k (q ^ C.d i) (C.serreExp i j) (coidealGen k q C X τ w c s i)
        (coidealGen k q C X τ w c s j) = 0 := fun hij hi =>
    qSerre_coidealGen_eq_zero_of_mem hC hq hadm.isFormAutomorphism hw.wordProd_wordProd
      (hadm.wordProd_single w hw) hadm.involutive hadm.apply_mem_iff
      (fun a ha => braidWord_E_of_mem hσ hC hq hadm hw ha) (fun l hl => (hcs.2.2 l hl).1) hi hij
  by_cases hi : i ∈ X
  · rw [hzero hij hi]
    exact zero_mem _
  by_cases hjn : j ∈ X ∧ C.serreExp i j = 1
  · have h1 := hzero hij.symm hjn.1
    rw [C.serreExp_eq_one_comm hij hjn.2, qSerre_exp_one] at h1
    rw [hjn.2, qSerre_exp_one, ← neg_sub, h1, neg_zero]
    exact zero_mem _
  obtain ⟨T, b, hfree, hb, hwb⟩ := exists_wordBasis (k := k) (q := q) (C := C)
  have hnil : [] ∈ T := hfree CartanDatum.isSerreFree_nil
  have hrad : ∀ x ∈ Words.radical q C,
      Words.eval (k := k) (E k q (RootDatum.rootLattice C)) x = 0 :=
    fun _ hx => eval_E_eq_zero_of_mem_radical hC hq hx
  have hn := C.serreExp_pos hij
  set n := C.serreExp i j with hndef
  set wt := single i (n : ℤ) + single j 1 with hwt
  set Y := qSerre k (q ^ C.d i) n (coidealGen k q C X τ w c s i)
    (coidealGen k q C X τ w c s j) with hYdef
  have hY : Y = ∑ l ∈ Finset.range (n + 1), ((-1 : k) ^ l * qBinomial (q ^ C.d i) n l) •
      coidealWord k q C X τ w c s (serreWord i j n l) :=
    qSerre_eq_sum_serreWord _ _ _ _ _
  have hT : ∀ i ∉ X, braidImageE k q C w (τ i) ∈ borelPart k q C := fun i hi =>
    braidImageE_mem_borelPart hσ hC hw fun h => hi ((hadm.apply_mem_iff i).mp h)
  -- left legs
  have hM : ∀ f : Uq k q (RootDatum.rootLattice C) →ₗ[k] k,
      legMap f Y - f (K k q (RootDatum.rootLattice C) (-wt)) • Y ∈
        coidealSpan q C τ w c s {J | J ∈ T ∧ J.length < n + 1} := by
    intro f
    rw [hY, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun l hl => ?_
    have hl' : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    rw [map_smul, smul_comm, ← smul_sub]
    refine Submodule.smul_mem _ _ ?_
    have h := legMap_coidealWord_sub_mem
      (fun i a => coidealGen_mul_mem_of_isAdmissiblePair hσ hC hadm hw hcs i)
      (comulOp_coidealGen_sub_mem_of_isAdmissiblePair hσ hC hadm hw) (serreWord i j n l) f
    rw [wordRootSum_serreWord i j hl'] at h
    refine coidealSpan_mono (fun J hJ => ?_) h
    have hlen : J.length < n + 1 := length_serreWord i j hl' ▸ hJ.2
    exact ⟨hfree (CartanDatum.isSerreFree_of_sublist_serreWord hij hl' hJ.1 hlen), hlen⟩
  -- lengths
  have hlow : Y ∈ negFiltration k q C (n + 1) := by
    have h0 : qSerre k (q ^ C.d i) n (F k q (RootDatum.rootLattice C) i)
        (F k q (RootDatum.rootLattice C) j) = 0 := qSerre_F hij
    rw [← sub_zero Y, ← h0, hY, qSerre_eq_sum_serreWord, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun l hl => ?_
    rw [← smul_sub]
    refine Submodule.smul_mem _ _ ?_
    have h := coidealWord_sub_negWord_mem (c := c) (s := s) hT (serreWord i j n l)
    rwa [length_serreWord i j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))] at h
  -- weights
  have hdeg : ∀ p, b.repr Y p ≠ 0 → C.thetaWord τ w
        (wordRootSum (p.1 : List I) - wordRootSum (p.2.2 : List I) + wt) =
      -(wordRootSum (p.1 : List I) - wordRootSum (p.2.2 : List I) + wt) := by
    intro p hp
    have hmem : Y ∈ antiFixedSpan q C τ w wt := by
      rw [hY]
      refine Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ ?_
      rw [hwt, ← wordRootSum_serreWord i j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))]
      exact coidealWord_mem_antiFixedSpan hσ hC hadm hw hcs _
    obtain ⟨y, ⟨ν, hy, hν⟩, hyp⟩ := exists_repr_ne_zero_of_mem_span hmem hp
    rw [repr_ne_zero_of_mem_gradedPart hb hy hyp]
    exact hν
  -- no `F` in the slice
  have hJ : ∀ p, b.repr Y p ≠ 0 → p.2.1 - wordRootSum (p.2.2 : List I) = -wt →
      (p.2.2 : List I) = [] := by
    classical
    by_contra! hcon
    obtain ⟨p₁, hp₁, hs₁, hne₁⟩ := hcon
    obtain ⟨p₀, hp₀, hmax⟩ := ((b.repr Y).support.filter fun p =>
      p.2.1 - wordRootSum (p.2.2 : List I) = -wt).exists_max_image
      (fun p => (p.2.2 : List I).length) ⟨p₁, by simp [hp₁, hs₁]⟩
    rw [Finset.mem_filter, mem_support_iff] at hp₀
    have hlen : 0 < (p₀.2.2 : List I).length :=
      (List.length_pos_of_ne_nil hne₁).trans_le (hmax p₁ (by simp [hp₁, hs₁]))
    set f := b.coord (⟨[], hnil⟩, p₀.2.1, p₀.2.2)
    have hf : f (K k q (RootDatum.rootLattice C) (-wt)) = 0 := by
      have h := coord_posWord_mul_K_mul_negWord_eq_zero hb hwb
        (⟨[], hnil⟩, p₀.2.1, p₀.2.2) [] [] (-wt)
        (Or.inr (Or.inr fun e => hlen.ne' (length_eq_of_wordRootSum_eq (J' := []) e.symm)))
      simpa [f] using h
    have hz := hM f
    rw [hf, zero_smul, sub_zero] at hz
    set Λ := b.constr k fun p => if p.2.1 = p₀.2.1 ∧ p.2.2 = p₀.2.2 then
      b (p.1, p₀.2.1, ⟨[], hnil⟩) else 0
    have hΛ : legMap f Y = Λ Y := by
      refine map_eq_map_of_repr_ne_zero (b := b) fun p hp => ?_
      rw [Module.Basis.constr_basis, hb p]
      by_cases hslice : p.2.1 - wordRootSum (p.2.2 : List I) = -wt
      · have hle := hmax p (by simp [hp, hslice])
        by_cases hcond : (p.2.2 : List I).length = (p₀.2.2 : List I).length ∧ p.2.1 = p₀.2.1
        · rw [legMap_coord_nil hb hwb (p₀ := (⟨[], hnil⟩, p₀.2.1, p₀.2.2)) rfl _ _ _ hcond.1.le,
            hcond.2]
          have e : K k q (RootDatum.rootLattice C) p₀.2.1 * negWord k q C (p.2.2 : List I) =
              b (⟨[], hnil⟩, p₀.2.1, p.2.2) := by simp [hb]
          rw [e, Module.Basis.coord_apply, Module.Basis.repr_self]
          by_cases heq : p.2.2 = p₀.2.2
          · rw [heq, single_eq_same, one_smul, if_pos ⟨rfl, rfl⟩]
            simp [hb]
          · rw [single_eq_of_ne fun e' => heq (congrArg (fun x => x.2.2) e').symm, zero_smul,
              if_neg fun e' => heq e'.2]
        · rw [if_neg fun e' => hcond ⟨by rw [e'.2], e'.1⟩,
            legMap_coord_eq_zero hb hwb _ _ _ _ (Or.inr ?_)]
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact Or.inl hlt
          · exact Or.inr ⟨heq, fun e' => hcond ⟨heq, e'⟩⟩
      · rw [if_neg fun e' => hslice (by rw [e'.1, e'.2]; exact hp₀.2),
          legMap_coord_eq_zero hb hwb _ _ _ _ (Or.inl ?_)]
        rw [hp₀.2]
        exact hslice
    have hnoF : ∀ p, b.repr (Λ Y) p ≠ 0 → (p.2.2 : List I) = [] := by
      intro p hp
      by_contra hne
      refine hp ?_
      have : b.coord p ∘ₗ Λ = 0 := by
        refine b.ext fun p' => ?_
        rw [LinearMap.comp_apply, Module.Basis.constr_basis, LinearMap.zero_apply]
        split_ifs
        · rw [Module.Basis.coord_apply, Module.Basis.repr_self, single_eq_of_ne]
          rintro rfl
          exact hne rfl
        · exact map_zero _
      exact LinearMap.congr_fun this Y
    have hcoord : b.repr (Λ Y) (p₀.1, p₀.2.1, ⟨[], hnil⟩) = b.repr Y p₀ := by
      have : b.coord (p₀.1, p₀.2.1, ⟨[], hnil⟩) ∘ₗ Λ = b.coord p₀ := by
        refine b.ext fun ⟨L, μ, J⟩ => ?_
        simp only [LinearMap.comp_apply, Module.Basis.constr_basis, Λ]
        by_cases hh : μ = p₀.2.1 ∧ J = p₀.2.2
        · obtain ⟨rfl, rfl⟩ := hh
          rw [if_pos ⟨rfl, rfl⟩, Module.Basis.coord_apply, Module.Basis.coord_apply,
            Module.Basis.repr_self, Module.Basis.repr_self]
          by_cases hL : L = p₀.1
          · subst hL; simp
          · rw [single_eq_of_ne fun e => hL (congrArg Prod.fst e).symm,
              single_eq_of_ne fun e => hL (congrArg Prod.fst e).symm]
        · rw [if_neg hh, map_zero, Module.Basis.coord_apply, Module.Basis.repr_self,
            single_eq_of_ne]
          rintro rfl
          exact hh ⟨rfl, rfl⟩
      exact LinearMap.congr_fun this Y
    obtain ⟨hI, hμ⟩ := thetaWord_of_mem_coidealSpan hb hwb hX hT hnil (hΛ ▸ hz) hnoF
      (p := (p₀.1, p₀.2.1, ⟨[], hnil⟩)) (by rw [hcoord]; exact hp₀.1)
    have hJ₀ : wordRootSum (p₀.2.2 : List I) = p₀.2.1 + wt := by
      rw [← sub_neg_eq_add, ← hp₀.2, sub_sub_cancel]
    have hanti := hdeg p₀ hp₀.1
    rw [hJ₀, ← sub_sub, sub_add_cancel, map_sub, hI, hμ] at hanti
    have hμI : p₀.2.1 = wordRootSum (p₀.1 : List I) := by
      ext m
      have := DFunLike.congr_fun hanti m
      simp only [Finsupp.sub_apply, Finsupp.neg_apply] at this
      omega
    have hl : (p₀.2.2 : List I).length = ((p₀.1 : List I) ++ serreWord i j n 0).length := by
      refine length_eq_of_wordRootSum_eq ?_
      rw [hJ₀, wordRootSum_append, wordRootSum_serreWord i j (Nat.zero_le n), hμI]
    rw [List.length_append, length_serreWord i j (Nat.zero_le n)] at hl
    have := length_lt_of_mem_negFiltration hb hwb hlow hp₀.1
    omega
  -- no `E` in the slice
  have hI : ∀ p, b.repr Y p ≠ 0 → p.2.1 - wordRootSum (p.2.2 : List I) = -wt →
      (p.1 : List I) = [] := by
    classical
    intro p₀ hp₀ hs₀
    by_contra hne
    have hJ₀ := hJ p₀ hp₀ hs₀
    have hμ₀ : p₀.2.1 = -wt := by simpa [hJ₀] using hs₀
    set Λ := b.constr k fun p => if p.2.1 = -wt ∧ (p.2.2 : List I) = [] ∧ (p.1 : List I) ≠ [] then
      single (p.1 : List I) (1 : k) else 0
    set y := Λ Y
    have hy0 : y [] = 0 := by
      have : Finsupp.lapply [] ∘ₗ Λ = 0 := by
        refine b.ext fun p => ?_
        rw [LinearMap.comp_apply, Module.Basis.constr_basis, LinearMap.zero_apply]
        split_ifs with hh
        · exact single_eq_of_ne (Ne.symm hh.2.2)
        · exact map_zero _
      exact LinearMap.congr_fun this Y
    have hder : ∀ l, derRU q (RootDatum.rootLattice C) l
        (Words.eval (k := k) (E k q (RootDatum.rootLattice C)) y) = 0 := by
      intro l
      have hl : [l] ∈ T := hfree (CartanDatum.isSerreFree_singleton l)
      set f := b.coord (⟨[l], hl⟩, -wt, ⟨[], hnil⟩)
      have hf : f (K k q (RootDatum.rootLattice C) (-wt)) = 0 := by
        have h := coord_posWord_mul_K_mul_negWord_eq_zero hb hwb
          (⟨[l], hl⟩, -wt, ⟨[], hnil⟩) [] [] (-wt)
          (Or.inr (Or.inl fun e => absurd (eq_nil_of_wordRootSum_eq_zero e.symm) (by simp)))
        simpa [f] using h
      have hz := hM f
      rw [hf, zero_smul, sub_zero] at hz
      have hcalc : legMap f Y = derRU q (RootDatum.rootLattice C) l
          (Words.eval (k := k) (E k q (RootDatum.rootLattice C)) y) *
            K k q (RootDatum.rootLattice C) (single l 1 + -wt) := by
        change _ = (LinearMap.mulRight k (K k q (RootDatum.rootLattice C) (single l 1 + -wt)) ∘ₗ
          derRU q (RootDatum.rootLattice C) l ∘ₗ
            Words.eval (k := k) (E k q (RootDatum.rootLattice C)) ∘ₗ Λ) Y
        refine map_eq_map_of_repr_ne_zero (b := b) fun p hp => ?_
        rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
          Module.Basis.constr_basis, LinearMap.mulRight_apply, hb p]
        by_cases hslice : p.2.1 - wordRootSum (p.2.2 : List I) = -wt
        · have hJp := hJ p hp hslice
          have hμp : p.2.1 = -wt := by simpa [hJp] using hslice
          rw [hJp, negWord_nil, mul_one, hμp,
            legMap_coord_singleton hb hwb hq hrad hnil hl]
          split_ifs with hh
          · rw [Words.eval_single, one_smul]
          · have hnilI : (p.1 : List I) = [] := by simpa using hh
            rw [hnilI, map_zero, map_zero, zero_mul, List.map_nil, List.prod_nil,
              derRU_one_eq_zero hq (eval_E_eq_zero_iff hq hrad), zero_mul]
        · rw [if_neg fun hh => hslice (by rw [hh.1, hh.2.1]; simp),
            legMap_coord_eq_zero hb hwb _ _ _ _ (Or.inl (by simpa using hslice)), map_zero,
            map_zero, zero_mul]
      by_contra hne'
      set z := legMap f Y
      have hz0 : z ≠ 0 := fun e => hne' (by
        have h := congrArg (· * K k q (RootDatum.rootLattice C) (-(single l 1 + -wt)))
          (hcalc.symm.trans e)
        simpa [mul_assoc, K_mul_K, K_zero] using h)
      have hnoF : ∀ p, b.repr z p ≠ 0 → p.2.1 = single l 1 + -wt ∧
          (p.2.2 : List I) = [] := by
        intro p hp
        have hmem : z ∈ Submodule.span k (LinearMap.mulRight k
            (K k q (RootDatum.rootLattice C) (single l 1 + -wt)) ''
            Set.range fun L => (List.map (E k q (RootDatum.rootLattice C)) L).prod) := by
          rw [Submodule.span_image, hcalc]
          refine ⟨_, ?_, rfl⟩
          obtain ⟨x, hx⟩ := derRU_mem_posSub (q := q) (R := RootDatum.rootLattice C) l
            (Words.eval (k := k) (E k q (RootDatum.rootLattice C)) y)
          rw [← hx]
          clear hx
          induction x using Finsupp.induction_linear with
          | zero => simp
          | add u v hu hv => rw [map_add]; exact add_mem hu hv
          | single L r =>
            rw [Words.eval_single]
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨L, rfl⟩)
        obtain ⟨_, ⟨_, ⟨L, rfl⟩, rfl⟩, hyp⟩ := exists_repr_ne_zero_of_mem_span hmem hp
        rw [LinearMap.mulRight_apply, ← mul_one (_ * _), ← negWord_nil] at hyp
        obtain ⟨h1, -, h3⟩ := repr_posWord_mul_K_mul_negWord_ne_zero hb hwb hyp
        exact ⟨h1, eq_nil_of_wordRootSum_eq_zero h3⟩
      obtain ⟨p, hp⟩ : ∃ p, b.repr z p ≠ 0 := by
        by_contra! hall
        exact hz0 (b.repr.map_eq_zero_iff.mp (Finsupp.ext hall))
      have hfix := (thetaWord_of_mem_coidealSpan hb hwb hX hT hnil hz
        (fun p hp => (hnoF p hp).2) hp).2
      rw [(hnoF p hp).1, ← sub_eq_add_neg, hwt] at hfix
      exact C.thetaWord_sub_ne_self hadm.apply_mem_iff hw.1 hi hn hjn hfix
    have heval := eval_eq_zero_of_forall_derRU_eq_zero hq (eval_E_eq_zero_iff hq hrad) hy0 hder
    refine hp₀ ?_
    have : b.coord p₀ ∘ₗ LinearMap.mulRight k (K k q (RootDatum.rootLattice C) (-wt)) ∘ₗ
        Words.eval (k := k) (E k q (RootDatum.rootLattice C)) ∘ₗ Λ = b.coord p₀ := by
      refine b.ext fun p => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        Module.Basis.constr_basis, LinearMap.mulRight_apply]
      split_ifs with hh
      · obtain ⟨h1, h2, -⟩ := hh
        rw [Words.eval_single, one_smul, hb p, h1, h2, negWord_nil, mul_one]
      · rw [map_zero, zero_mul, map_zero, Module.Basis.coord_apply, Module.Basis.repr_self,
          single_eq_of_ne]
        rintro rfl
        exact hh ⟨hμ₀, hJ₀, hne⟩
    have h := LinearMap.congr_fun this Y
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply] at h
    rw [show Λ Y = y from rfl, heval, zero_mul, map_zero] at h
    exact h.symm
  -- the remaining coordinate
  set p₀ : T × (I →₀ ℤ) × T := (⟨[], hnil⟩, -wt, ⟨[], hnil⟩)
  have hφ : b.repr Y p₀ = 0 := by
    by_contra hne
    have hΘ := hdeg p₀ hne
    simp only [p₀, wordRootSum_nil, sub_zero, zero_add] at hΘ
    exact hne (coord_qSerre_coidealGen_eq_zero hσ hC hadm hw hcs hb hwb hnil hij hi hjn hΘ)
  have h0 : legMap (b.coord p₀) Y = 0 := by
    refine (map_eq_map_of_repr_ne_zero (b := b) (g := 0) fun p hp => ?_).trans
      (LinearMap.zero_apply Y)
    rw [hb p, LinearMap.zero_apply]
    refine legMap_coord_eq_zero hb hwb _ _ _ _ (Or.inl fun hslice => hp ?_)
    have hs : p.2.1 - wordRootSum (p.2.2 : List I) = -wt := by simpa [p₀] using hslice
    have hJp := hJ p hp hs
    have hpp : p = p₀ := Prod.ext (Subtype.ext (hI p hp hs))
      (Prod.ext (by simpa [hJp] using hs) (Subtype.ext hJp))
    rw [hpp, hφ]
  have h1 := hM (b.coord p₀)
  have hK : b.coord p₀ (K k q (RootDatum.rootLattice C) (-wt)) = 1 := by
    have e : K k q (RootDatum.rootLattice C) (-wt) = b p₀ := by simp [p₀, hb]
    rw [e, Module.Basis.coord_apply, Module.Basis.repr_self, single_eq_same]
  rw [h0, hK, one_smul, zero_sub, neg_mem_iff] at h1
  exact coidealSpan_mono (fun J hJ => hJ.2) h1

end Uq

end QuantumGroup
