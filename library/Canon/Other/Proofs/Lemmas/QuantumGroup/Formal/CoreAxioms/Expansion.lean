import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.CoreElements
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Beads
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootLegs.Ext

/-!
# Balanced expansions of the R-matrix

A balanced expansion over a submodule `K` of `U_√ℏ` is a sum `∑ ℏ ^ e i • (u i ⊗ v i)` with
exponents tending to infinity and `(√ℏ) ^ e i` times each of `u i` and `v i` in `K`. For a unital
subring `K` they form a subring of the square, stable under exchanging the legs. The R-matrix, its
inverse and their flips have balanced expansions over the core subalgebra of standard data.

## Main definitions

* `Canon.FormalQuantumGroup.balancedPairs`, `balancedSpan`: the expansions.

## Main results

* `Canon.FormalQuantumGroup.exists_balancedFamily`: an expansion as a family.
* `Canon.FormalQuantumGroup.IsStandardData.rootRMatrix_mem_balancedSpan`,
  `rootRMatrix_inv_mem_balancedSpan`: the R-matrix and its inverse.
-/

open scoped TensorProduct
open PowerSeries Finset

noncomputable section

namespace Canon.FormalQuantumGroup

variable {k : Type*} [CommRing k] [Algebra ℚ k] {I : Type*}

section Pairs

variable {a : I → I → ℤ} {d : I → kˣ} (K : Submodule (PowerSeries k) (RootPower a d 1))

/-- The combinations of the `u ⊗ v` with `(√ℏ) ^ m` times each factor in `K`. -/
def balancedPairs (m : ℕ) : Submodule (PowerSeries k) (RootPower a d 2) :=
  Submodule.span (PowerSeries k)
    {z | ∃ u ∈ rescaledAt K m, ∃ v ∈ rescaledAt K m,
      z = rootPlace a d (singleLeg 0) u * rootPlace a d (singleLeg 1) v}

/-- The sums of `ℏ ^ m` times balanced pairs of weight `m`. -/
def balancedSpan : Submodule (PowerSeries k) (RootPower a d 2) :=
  gradedAdicSpan ((X : PowerSeries k) ^ 2) (balancedPairs K)

variable {K}

theorem pair_mem_balancedPairs {m : ℕ} {u v : RootPower a d 1}
    (hu : (X : PowerSeries k) ^ m • u ∈ K) (hv : (X : PowerSeries k) ^ m • v ∈ K) :
    rootPlace a d (singleLeg 0) u * rootPlace a d (singleLeg 1) v ∈ balancedPairs K m :=
  Submodule.subset_span ⟨u, hu, v, hv, rfl⟩

theorem one_mem_balancedPairs (h1 : (1 : RootPower a d 1) ∈ K) :
    (1 : RootPower a d 2) ∈ balancedPairs K 0 := by
  simpa using pair_mem_balancedPairs (m := 0) (u := (1 : RootPower a d 1))
    (v := (1 : RootPower a d 1)) (by simpa using h1) (by simpa using h1)

theorem mul_mem_balancedPairs (hmul : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K) (i j : ℕ) :
    ∀ p ∈ balancedPairs K i, ∀ q ∈ balancedPairs K j, p * q ∈ balancedPairs K (i + j) := by
  intro p hp q hq
  induction hp using Submodule.span_induction with
  | mem p hp =>
    induction hq using Submodule.span_induction with
    | mem q hq =>
      obtain ⟨u, hu, v, hv, rfl⟩ := hp
      obtain ⟨u', hu', v', hv', rfl⟩ := hq
      rw [(commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide)
        v u').mul_mul_mul_comm, ← map_mul, ← map_mul]
      refine pair_mem_balancedPairs ?_ ?_
      · rw [pow_add, ← smul_mul_smul_comm]; exact hmul _ hu _ hu'
      · rw [pow_add, ← smul_mul_smul_comm]; exact hmul _ hv _ hv'
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul r x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ r hx
  | zero => simp
  | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r hx

/-- Balanced expansions over a subring multiply. -/
theorem mul_mem_balancedSpan (hmul : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K) {p q : RootPower a d 2}
    (hp : p ∈ balancedSpan K) (hq : q ∈ balancedSpan K) : p * q ∈ balancedSpan K :=
  mul_mem_gradedAdicSpan
    (fun i j x hx y hy ↦ mem_gradedAdicSpan_of_mem (mul_mem_balancedPairs hmul i j x hx y hy))
    hp hq

/-- Exchanging the legs keeps balanced expansions. -/
theorem flip_mem_balancedSpan {p : RootPower a d 2} (hp : p ∈ balancedSpan K) :
    rootPlace a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide)) p ∈ balancedSpan K := by
  refine map_mem_gradedAdicSpan
    (rootPlace a d (pairLeg (show (1 : Fin 2) ≠ 0 by decide))).toLinearMap
    (fun m q hq ↦ mem_gradedAdicSpan_of_mem ?_) hp
  rw [add_zero]
  induction hq using Submodule.span_induction with
  | mem q hq =>
    obtain ⟨u, hu, v, hv, rfl⟩ := hq
    rw [AlgHom.toLinearMap_apply, map_mul, rootPlace_rootPlace, rootPlace_rootPlace,
      show (singleLeg (0 : Fin 2)).trans (pairLeg (show (1 : Fin 2) ≠ 0 by decide)) =
        singleLeg 1 from Function.Embedding.ext fun _ ↦ rfl,
      show (singleLeg (1 : Fin 2)).trans (pairLeg (show (1 : Fin 2) ≠ 0 by decide)) =
        singleLeg 0 from Function.Embedding.ext fun _ ↦ rfl,
      (commute_rootPlace (show singleLeg (1 : Fin 2) 0 ≠ singleLeg 0 0 by decide) u v).eq]
    exact pair_mem_balancedPairs hv hu
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- A balanced expansion as a family of pairs. -/
theorem exists_balancedFamily {p : RootPower a d 2} (hp : p ∈ balancedSpan K) :
    ∃ (ι : Type) (e : ι → ℕ) (u v : ι → RootPower a d 1), (∀ N, {i | e i < N}.Finite) ∧
      (∀ i, (X : PowerSeries k) ^ e i • u i ∈ K) ∧ (∀ i, (X : PowerSeries k) ^ e i • v i ∈ K) ∧
      HasAdicSum (X : PowerSeries k) (fun i ↦ (X : PowerSeries k) ^ (2 * e i) •
        (rootPlace a d (singleLeg 0) (u i) * rootPlace a d (singleLeg 1) (v i))) p := by
  classical
  obtain ⟨g, hg, hsum⟩ := hp
  have hlist : ∀ m, ∀ x ∈ balancedPairs K m, ∃ L : List (RootPower a d 1 × RootPower a d 1),
      (∀ q ∈ L, q.1 ∈ rescaledAt K m ∧ q.2 ∈ rescaledAt K m) ∧ (L.map fun q ↦
        rootPlace a d (singleLeg 0) q.1 * rootPlace a d (singleLeg 1) q.2).sum = x := by
    intro m x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, hu, v, hv, rfl⟩ := hx
      exact ⟨[(u, v)], by simp [hu, hv], by simp⟩
    | zero => exact ⟨[], by simp, rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨L, hL, rfl⟩ := hx
      obtain ⟨L', hL', rfl⟩ := hy
      exact ⟨L ++ L', fun q hq ↦ (List.mem_append.1 hq).elim (hL q) (hL' q), by simp⟩
    | smul r x _ hx =>
      obtain ⟨L, hL, rfl⟩ := hx
      refine ⟨L.map fun q ↦ (r • q.1, q.2), ?_, ?_⟩
      · intro q hq
        obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
        exact ⟨Submodule.smul_mem _ r (hL q' hq').1, (hL q' hq').2⟩
      · rw [List.map_map, List.smul_sum, List.map_map]
        congr 2
        funext q
        simp
  choose L hL hLsum using fun m ↦ hlist m _ (hg m)
  refine ⟨Σ m, Fin (L m).length, fun i ↦ i.1, fun i ↦ (L i.1)[i.2].1, fun i ↦ (L i.1)[i.2].2,
    fun N ↦ ?_, fun i ↦ (hL _ _ (List.getElem_mem _)).1, fun i ↦ (hL _ _ (List.getElem_mem _)).2,
    fun N ↦ ?_⟩
  · exact ((range N).sigma fun m ↦ (univ : Finset (Fin (L m).length))).finite_toSet.subset
      fun i hi ↦ by simpa using hi
  · obtain ⟨y, hy⟩ := hsum.exists_sub_sum_range N
    set s := (range N).sigma fun m ↦ (univ : Finset (Fin (L m).length)) with hs
    refine ⟨s, fun s' h' ↦ ?_⟩
    set f : (Σ m, Fin (L m).length) → RootPower a d 2 := fun i ↦
      rootPlace a d (singleLeg 0) (L i.1)[i.2].1 * rootPlace a d (singleLeg 1) (L i.1)[i.2].2
    refine ⟨(X : PowerSeries k) ^ N • y -
      ∑ i ∈ s' \ s, (X : PowerSeries k) ^ (2 * i.1 - N) • f i, ?_⟩
    have e₁ : ∑ i ∈ s, (X : PowerSeries k) ^ (2 * i.1) • f i =
        ∑ m ∈ range N, ((X : PowerSeries k) ^ 2) ^ m • g m := by
      rw [hs, sum_sigma]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [← hLsum m]
      change ∑ j : Fin (L m).length, (X : PowerSeries k) ^ (2 * m) • f ⟨m, j⟩ = _
      rw [← smul_sum, pow_mul]
      congr 1
      exact Fin.sum_univ_fun_getElem (L m) fun q ↦
        rootPlace a d (singleLeg 0) q.1 * rootPlace a d (singleLeg 1) q.2
    have e₂ : ∀ i ∈ s' \ s, (X : PowerSeries k) ^ N • (X : PowerSeries k) ^ (2 * i.1 - N) • f i =
        (X : PowerSeries k) ^ (2 * i.1) • f i := fun i hi ↦ by
      have : ¬ i.1 < N := by simpa [hs] using (mem_sdiff.1 hi).2
      rw [smul_smul, ← pow_add, Nat.add_sub_cancel' (by omega)]
    rw [smul_sub, smul_smul, ← pow_add, ← two_mul, pow_mul, ← hy, smul_sum, sum_congr rfl e₂,
      ← sum_sdiff h', e₁]
    abel

end Pairs

variable [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → kˣ} {w : List I}

omit [Fintype I] [DecidableEq I] in
/-- A product of powers, read backwards, of elements whose first rescaling lies in a unital
subring lies in it after rescaling by the total exponent. -/
theorem reverse_prod_pow_mem {a : I → I → ℤ} {K : Submodule (PowerSeries k) (RootPower a d 1)}
    (h1 : (1 : RootPower a d 1) ∈ K) (hmul : ∀ x ∈ K, ∀ y ∈ K, x * y ∈ K) :
    ∀ {l : ℕ} (x : Fin l → RootPower a d 1) (e : Fin l → ℕ),
      (∀ r, (X : PowerSeries k) • x r ∈ K) →
        (X : PowerSeries k) ^ (∑ r, e r) • (List.ofFn fun r ↦ x r ^ e r).reverse.prod ∈ K
  | 0, _, _, _ => by simpa using h1
  | l + 1, x, e, hx => by
    rw [Fin.sum_univ_succ, List.ofFn_succ, List.reverse_cons, List.prod_append,
      List.prod_singleton, add_comm, pow_add, ← smul_mul_smul_comm]
    refine hmul _ (reverse_prod_pow_mem h1 hmul (fun r ↦ x r.succ) (fun r ↦ e r.succ)
      fun r ↦ hx _) _ ?_
    rw [← smul_pow]
    induction e 0 with
    | zero => simpa using h1
    | succ m ih => rw [pow_succ]; exact hmul _ ih _ (hx 0)

omit [Fintype I] in
/-- The scalar of a term of the quasi-R-matrix is a multiple of `ℏ` to the total exponent. -/
theorem exists_quasiRTerm_eq (n : Fin w.length → ℕ) :
    ∃ c : PowerSeries k, quasiRTerm D.a d w n = scalarSeries (X ^ (∑ r, n r) * c) *
      (legSeries 0 (List.ofFn fun r : Fin w.length ↦
          braidWord D.a d (w.take r) (freeF (w.get r)) ^ n r).reverse.prod *
        legSeries 1 (List.ofFn fun r : Fin w.length ↦
          braidWord D.a d (w.take r) (freeE (w.get r)) ^ n r).reverse.prod) := by
  have hX : ∀ i : I, (X : PowerSeries k) ∣
      (q d i : PowerSeries k) - (((q d i)⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) := fun i ↦ by
    have h : constantCoeff (q d i : PowerSeries k) = 1 := by
      simp [q, QuantumGroup.formalExp, ← coeff_zero_eq_constantCoeff_apply]
    have h' : constantCoeff (((q d i)⁻¹ : (PowerSeries k)ˣ) : PowerSeries k) = 1 := by
      have e := congrArg (constantCoeff (R := k)) (q d i).mul_inv
      rw [map_mul, h, one_mul, map_one] at e
      exact e
    rw [X_dvd_iff, map_sub, h, h', sub_self]
  choose c hc using fun r ↦ hX (w.get r)
  refine ⟨∏ r, (-1) ^ n r *
      ((q d (w.get r) ^ (-((n r).choose 2 : ℤ)) : (PowerSeries k)ˣ) : PowerSeries k) *
      invFactorial d (w.get r) (n r) * c r ^ n r, ?_⟩
  rw [quasiRTerm, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
  congr 2
  refine prod_congr rfl fun r _ ↦ ?_
  rw [hc, mul_pow]
  ring

omit [Fintype I] in
/-- Modulo each power of `ℏ` the quasi-R-matrix is a finite sum of its terms. -/
theorem exists_X_pow_dvd_quasiRMatrix_sub (N : ℕ) :
    ∃ s : Finset (Fin w.length → ℕ), ∀ s', s ⊆ s' →
      (X : PowerSeries (⨂[k] _ : Fin 2, Free I k)) ^ N ∣
        quasiRMatrix D.a d w - ∑ n ∈ s', quasiRTerm D.a d w n := by
  classical
  choose c hc using exists_quasiRTerm_eq (D := D) (d := d) (w := w)
  have hzero : ∀ (n : Fin w.length → ℕ) (m : ℕ), m < ∑ r, n r →
      coeff m (quasiRTerm D.a d w n) = 0 := fun n m hm ↦ by
    rw [hc, coeff_scalarSeries_mul]
    refine sum_eq_zero fun p hp ↦ ?_
    have := HasAntidiagonal.mem_antidiagonal.1 hp
    rw [coeff_X_pow_mul', if_neg (by omega), zero_smul]
  set s : Finset (Fin w.length → ℕ) := Fintype.piFinset fun _ ↦ range N
  refine ⟨s, fun s' h' ↦ ?_⟩
  rw [X_pow_dvd_iff]
  intro m hm
  rw [map_sub, map_sum, sub_eq_zero, quasiRMatrix, coeff_mk]
  refine (sum_bij_ne_zero (fun (n : Fin w.length → Fin (m + 1)) _ _ ↦ fun r ↦ (n r : ℕ))
    (fun n _ _ ↦ h' ?_) (fun n _ _ n' _ _ e ↦ ?_) (fun n _ hn ↦ ?_) fun n _ _ ↦ rfl)
  · simp only [s, Fintype.mem_piFinset, mem_range]
    intro r
    have := (n r).isLt
    omega
  · exact funext fun r ↦ Fin.ext (congrFun e r)
  · refine ⟨fun r ↦ ⟨n r, ?_⟩, mem_univ _, hn, rfl⟩
    by_contra hlt
    exact hn (hzero n m ((not_lt.1 hlt).trans
      (single_le_sum (fun r _ ↦ Nat.zero_le (n r)) (mem_univ r))))

namespace IsStandardData

variable (h : IsStandardData D d w)
  (hmul : ∀ x ∈ coreTensorPower D d w h 1, ∀ y ∈ coreTensorPower D d w h 1,
    x * y ∈ coreTensorPower D d w h 1)

include h hmul

/-- A Cartan factor has a balanced expansion. -/
theorem cartanFactor_mem_balancedSpan (C : Matrix I I k) :
    rootMk D.a d 2 (HAdic.squareParameter (k := k) (cartanFactor C)) ∈
      balancedSpan (coreTensorPower D d w h 1) := by
  refine rootMk_expSeries_mem (one_mem_balancedPairs h.one_mem_coreSubalgebra)
    (mul_mem_balancedPairs hmul) ?_
  have e : ∀ i j, rootMk D.a d 2 (PowerSeries.C (cartanPair (k := k) i j)) =
      rootPlace D.a d (singleLeg 0) (rootLeg D.a d 0 (H D.a d i)) *
        rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 (H D.a d j)) := fun i j ↦ by
    rw [rootPlace_rootLeg, rootPlace_rootLeg, H, H, rootLeg_mk, rootLeg_mk, legSeries_C_apply,
      legSeries_C_apply, HAdic.squareParameter_C, HAdic.squareParameter_C, ← map_mul, ← map_mul,
      cartanPair]
    rfl
  have hs : ∀ (c : k) (z : ⨂[k] _ : Fin 2, Free I k),
      rootMk D.a d 2 (PowerSeries.C z) ∈ balancedPairs (coreTensorPower D d w h 1) 1 →
      rootMk D.a d 2 (PowerSeries.C (c • z)) ∈ balancedPairs (coreTensorPower D d w h 1) 1 :=
    fun c z hz ↦ by
    rw [← smul_constant, map_smul, ← algebraMap_smul (PowerSeries k)]
    exact Submodule.smul_mem _ _ hz
  refine hs _ _ ?_
  rw [map_sum, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [map_sum, map_sum]
  refine Submodule.sum_mem _ fun j _ ↦ hs _ _ ?_
  rw [e]
  exact pair_mem_balancedPairs (by simpa using h.X_smul_H_mem i)
    (by simpa using h.X_smul_H_mem j)

/-- The quasi-R-matrix is a sum of balanced pairs, starting with `1`. -/
theorem exists_quasiRMatrix_expansion :
    ∃ G : (Fin w.length → ℕ) → RootPower D.a d 2, G 0 = 1 ∧
      (∀ n, G n ∈ balancedPairs (coreTensorPower D d w h 1) (∑ r, n r)) ∧
      HasAdicSum (X : PowerSeries k)
        (fun n ↦ ((X : PowerSeries k) ^ 2) ^ (∑ r, n r) • G n)
        (rootMk D.a d 2 (HAdic.squareParameter (k := k) (quasiRMatrix D.a d w))) := by
  classical
  choose c hc using exists_quasiRTerm_eq (D := D) (d := d) (w := w)
  set A : (Fin w.length → ℕ) → PowerSeries (Free I k) := fun n ↦ (List.ofFn fun r : Fin w.length ↦
    braidWord D.a d (w.take r) (freeF (w.get r)) ^ n r).reverse.prod
  set B : (Fin w.length → ℕ) → PowerSeries (Free I k) := fun n ↦ (List.ofFn fun r : Fin w.length ↦
    braidWord D.a d (w.take r) (freeE (w.get r)) ^ n r).reverse.prod
  set G : (Fin w.length → ℕ) → RootPower D.a d 2 := fun n ↦
    HAdic.squareParameter (k := k) (c n) • (rootLeg D.a d 0 (FormalQuantumGroup.mk D.a d (A n)) *
      rootLeg D.a d 1 (FormalQuantumGroup.mk D.a d (B n)))
  have hterm : ∀ n, rootMk D.a d 2 (HAdic.squareParameter (k := k) (quasiRTerm D.a d w n)) =
      ((X : PowerSeries k) ^ 2) ^ (∑ r, n r) • G n := fun n ↦ by
    have hsq : ∀ s : PowerSeries k, HAdic.squareParameter (k := k)
        (scalarSeries (A := ⨂[k] _ : Fin 2, Free I k) s) =
          scalarSeries (HAdic.squareParameter (k := k) s) := fun s ↦ by
      ext m
      simp only [HAdic.coeff_squareParameter, scalarSeries, PowerSeries.coeff_map]
      split_ifs <;> simp
    rw [hc, map_mul, map_mul, hsq, ← algebraMap_rootPower, map_mul, HAdic.squareParameter_X_pow,
      pow_mul, ← Algebra.smul_def, mul_smul, map_mul, map_mul]
    rfl
  have h0 : quasiRTerm D.a d w (0 : Fin w.length → ℕ) = 1 := by
    simp [quasiRTerm, invFactorial, qFactorial, scalarSeries]
  refine ⟨G, ?_, fun n ↦ Submodule.smul_mem _ _ ?_, fun N ↦ ?_⟩
  · have := hterm 0
    simpa [h0] using this.symm
  · rw [show rootLeg D.a d (0 : Fin 2) (FormalQuantumGroup.mk D.a d (A n)) *
        rootLeg D.a d 1 (FormalQuantumGroup.mk D.a d (B n)) =
      rootPlace D.a d (singleLeg 0) (rootLeg D.a d 0 (FormalQuantumGroup.mk D.a d (A n))) *
        rootPlace D.a d (singleLeg 1) (rootLeg D.a d 0 (FormalQuantumGroup.mk D.a d (B n))) by
      rw [rootPlace_rootLeg, rootPlace_rootLeg]; rfl]
    refine pair_mem_balancedPairs ?_ ?_
    · simp only [A, map_list_prod, List.map_reverse, List.map_ofFn, Function.comp_def, map_pow]
      exact reverse_prod_pow_mem h.one_mem_coreSubalgebra hmul _ n
        (h.X_smul_rootVectorF_mem hmul)
    · simp only [B, map_list_prod, List.map_reverse, List.map_ofFn, Function.comp_def, map_pow]
      exact reverse_prod_pow_mem h.one_mem_coreSubalgebra hmul _ n h.X_smul_rootVectorE_mem
  · obtain ⟨s, hs⟩ := exists_X_pow_dvd_quasiRMatrix_sub (D := D) (d := d) (w := w) N
    refine ⟨s, fun s' h' ↦ ?_⟩
    have hdvd := hs s' h'
    obtain ⟨v, hv⟩ := hdvd
    refine ⟨(X : PowerSeries k) ^ N • rootMk D.a d 2 (HAdic.squareParameter (k := k) v), ?_⟩
    simp_rw [← hterm]
    rw [← map_sum, ← map_sum, ← map_sub, ← map_sub, hv, map_mul, HAdic.squareParameter_X_pow,
      ← X_pow_smul_rootMk, smul_smul, ← pow_add, two_mul]

/-- The quasi-R-matrix has a balanced expansion. -/
theorem quasiRMatrix_mem_balancedSpan :
    rootMk D.a d 2 (HAdic.squareParameter (k := k) (quasiRMatrix D.a d w)) ∈
      balancedSpan (coreTensorPower D d w h 1) := by
  obtain ⟨G, -, hG, hsum⟩ := h.exists_quasiRMatrix_expansion hmul
  refine mem_gradedAdicSpan_of_hasAdicSum (e := fun n ↦ ∑ r, n r) (fun N ↦ ?_) (g := G)
    (fun n ↦ mem_gradedAdicSpan_of_mem (by simpa using hG n)) ?_
  · exact (Set.Finite.pi fun _ ↦ Set.finite_Iio N).subset fun n hn r _ ↦
      lt_of_le_of_lt (single_le_sum (fun r _ ↦ Nat.zero_le (n r)) (mem_univ r)) hn
  · intro N
    obtain ⟨s, hs⟩ := hsum (2 * N)
    exact ⟨s, fun s' h' ↦ by rw [← pow_mul]; exact hs s' h'⟩

/-- The inverse of the quasi-R-matrix has a balanced expansion. -/
theorem quasiRMatrix_inv_mem_balancedSpan :
    rootMk D.a d 2
        (HAdic.squareParameter (k := k) (PowerSeries.invOfUnit (quasiRMatrix D.a d w) 1)) ∈
      balancedSpan (coreTensorPower D d w h 1) := by
  classical
  obtain ⟨G, hG0, hG, hsum⟩ := h.exists_quasiRMatrix_expansion hmul
  set G' : (Fin w.length → ℕ) → RootPower D.a d 2 := fun n ↦ if n = 0 then 0 else G n with hG'
  set e : (Fin w.length → ℕ) → ℕ := fun n ↦ ∑ r, n r with he
  have hfin : ∀ N, {n : Fin w.length → ℕ | e n - 1 < N}.Finite := fun N ↦
    (Set.Finite.pi fun _ ↦ Set.finite_Iic N).subset fun n (hn : e n - 1 < N) r _ ↦ by
      have := single_le_sum (fun r _ ↦ Nat.zero_le (n r)) (mem_univ r)
      simp only [he] at hn
      simp only [Set.mem_Iic]
      omega
  obtain ⟨y, hy⟩ := exists_hasAdicSum (k := k) (fun n ↦ 2 * (e n - 1))
    (fun N ↦ (hfin N).subset fun n (hn : 2 * (e n - 1) < N) ↦
      show e n - 1 < N by omega) G'
  have hy' : y ∈ gradedAdicSpan ((X : PowerSeries k) ^ 2)
      fun j ↦ balancedPairs (coreTensorPower D d w h 1) (1 + j) := by
    refine mem_gradedAdicSpan_of_hasAdicSum (e := fun n ↦ e n - 1) hfin (g := G')
      (fun n ↦ mem_gradedAdicSpan_of_mem ?_) fun N ↦ ?_
    · simp only [hG', add_zero]
      split_ifs with hn
      · exact Submodule.zero_mem _
      · obtain ⟨r, hr⟩ := Function.ne_iff.1 hn
        simp only [Pi.zero_apply] at hr
        have := single_le_sum (fun r _ ↦ Nat.zero_le (n r)) (mem_univ r)
        convert hG n using 2
        simp only [he]
        omega
    · obtain ⟨s, hs⟩ := hy (2 * N)
      exact ⟨s, fun s' h' ↦ by simpa only [← pow_mul] using hs s' h'⟩
  have heq : rootMk D.a d 2 (HAdic.squareParameter (k := k) (quasiRMatrix D.a d w)) =
      1 - (X : PowerSeries k) ^ 2 • -y := by
    rw [smul_neg, sub_neg_eq_add]
    refine hasAdicSum_rootPower_unique hsum ?_
    convert (hasAdicSum_single (t := (X : PowerSeries k)) (0 : Fin w.length → ℕ)
      (1 : RootPower D.a d 2)).add (hy.smul ((X : PowerSeries k) ^ 2)) using 1
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hG', hG0, he]
    · obtain ⟨r, hr⟩ := Function.ne_iff.1 hn
      simp only [Pi.zero_apply] at hr
      have := single_le_sum (fun r _ ↦ Nat.zero_le (n r)) (mem_univ r)
      simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hn, zero_add, hG', if_neg hn,
        smul_smul, ← pow_add, ← pow_mul, he]
      congr 2
      omega
  refine mem_gradedAdicSpan_of_mul_eq_one (one_mem_balancedPairs h.one_mem_coreSubalgebra)
    (mul_mem_balancedPairs hmul) (Submodule.neg_mem _ hy') ?_
  rw [← heq, ← map_mul, ← map_mul, PowerSeries.invOfUnit_mul _ _ (by
    simpa using constantCoeff_quasiRMatrix D.a d w), map_one, map_one]

/-- The R-matrix has a balanced expansion. -/
theorem rootRMatrix_mem_balancedSpan :
    (rootRMatrix h : RootPower D.a d 2) ∈ balancedSpan (coreTensorPower D d w h 1) := by
  rw [coe_rootRMatrix, rMatrixSeries, map_mul, map_mul]
  exact mul_mem_balancedSpan hmul (h.cartanFactor_mem_balancedSpan hmul _)
    (h.quasiRMatrix_inv_mem_balancedSpan hmul)

/-- The inverse of the R-matrix has a balanced expansion. -/
theorem rootRMatrix_inv_mem_balancedSpan :
    (↑(rootRMatrix h)⁻¹ : RootPower D.a d 2) ∈ balancedSpan (coreTensorPower D d w h 1) := by
  rw [coe_rootRMatrix_inv, rMatrixInvSeries, map_mul, map_mul]
  exact mul_mem_balancedSpan hmul (h.quasiRMatrix_mem_balancedSpan hmul)
    (h.cartanFactor_mem_balancedSpan hmul _)

end IsStandardData

end Canon.FormalQuantumGroup

end
