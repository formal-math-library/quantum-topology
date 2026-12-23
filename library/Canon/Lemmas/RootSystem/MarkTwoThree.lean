/-
Marks `2` and `3` of the coroot of the highest (short) root when all marks are at least `2`.
-/
import Canon.Lemmas.RootSystem.CorootMarks

/-!
# Marks `2` and `3`

Let `C` be an indecomposable Cartan datum of finite type, `β` its highest short root `φ` or its
highest root `θ`, and `m_i = ⟨ϖ_i, β^∨⟩` the marks of the coroot of `β` (for `θ`: the comarks).
If all marks are at least `2`, then:

* the weight of `β` is a fundamental weight `ϖ_j`, and `m_j = 2`
  (`exists_toWeight_eq_single_of_two_le`: `∑ l, m_l ⟨β, α_l^∨⟩ = 2` with `⟨β, α_l^∨⟩ ≥ 0`);
* the marks solve `∑ i, m_i a_il = δ_lj`; so `j` has exactly one neighbour `k`, joined to it by
  `a_kj = -1`, and `m_k = 3`
  (`IsFiniteType.exists_sum_corootPairing_highestShortRoot_mul_cartan_eq`,
  `IsFiniteType.exists_sum_comark_mul_cartan_eq`).

The right-hand side at `j` is `⟨α_j, β^∨⟩ = (α_j, α_j) / (β, β)`, one of `1`, `2`, `4` by the
equation itself (`exists_eq_three_or_two_of_sum_mul_cartan`).  For `θ` the values `2` and `4` are
excluded by the reflection of `α_j` in `θ`, a root above `θ`.  For `φ` the value `4` means that
`j` has no neighbour, and the value `2` is excluded by a set of indices closed under neighbours
on which the symmetrizer is that of `j`: the simple root `α_j` would be short.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

omit [DecidableEq I] in
/-- The equation of a column of the Cartan matrix at an index `j` with `m j = 2`, for integers
`m i` at least `2` and a positive right-hand side `q`: either `q = 1` and `j` has exactly one
neighbour `k`, with `a k j = -1` and `m k = 3`; or `q = 2` and `j` has exactly one neighbour
`k`, with `a k j = -1` and `m k = 2`; or `q = 4` and `j` has no neighbour. -/
theorem exists_eq_three_or_two_of_sum_mul_cartan {m : I → ℤ} (hm : ∀ i, 2 ≤ m i) {j : I}
    (hj : m j = 2) {q : ℤ} (hq : 1 ≤ q) (hsum : ∑ i, m i * C.cartan i j = q) :
    (q = 1 ∧ ∃ k, k ≠ j ∧ m k = 3 ∧ C.cartan k j = -1 ∧
        ∀ i, i ≠ j → i ≠ k → C.cartan i j = 0) ∨
      (q = 2 ∧ ∃ k, k ≠ j ∧ m k = 2 ∧ C.cartan k j = -1 ∧
        ∀ i, i ≠ j → i ≠ k → C.cartan i j = 0) ∨
      (q = 4 ∧ ∀ i, i ≠ j → C.cartan i j = 0) := by
  classical
  have hsplit : ∑ i, m i * C.cartan i j =
      4 + ∑ i ∈ Finset.univ.erase j, m i * C.cartan i j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hj, C.cartan_diag]
    norm_num
  have hnonpos : ∀ i, i ≠ j → m i * C.cartan i j ≤ 0 := fun i hi =>
    mul_nonpos_of_nonneg_of_nonpos (by linarith [hm i]) (C.cartan_nonpos i j hi)
  have hle2 : ∀ i, i ≠ j → C.cartan i j ≠ 0 → m i * C.cartan i j ≤ -2 := by
    intro i hi h0
    have h1 : C.cartan i j ≤ -1 := by
      have := C.cartan_nonpos i j hi
      omega
    nlinarith [hm i]
  by_cases hall : ∀ i, i ≠ j → C.cartan i j = 0
  · right
    right
    refine ⟨?_, hall⟩
    have h0 : ∑ i ∈ Finset.univ.erase j, m i * C.cartan i j = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hall i (Finset.ne_of_mem_erase hi), mul_zero]
    linarith
  · push Not at hall
    obtain ⟨k, hkj, hk0⟩ := hall
    have hsplit2 : ∑ i ∈ Finset.univ.erase j, m i * C.cartan i j =
        m k * C.cartan k j + ∑ i ∈ (Finset.univ.erase j).erase k, m i * C.cartan i j :=
      (Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hkj, Finset.mem_univ k⟩)).symm
    have hk2 := hle2 k hkj hk0
    have hothers : ∀ i, i ≠ j → i ≠ k → C.cartan i j = 0 := by
      intro i hij hik
      by_contra h0
      have hi2 := hle2 i hij h0
      have hmem : i ∈ (Finset.univ.erase j).erase k :=
        Finset.mem_erase.2 ⟨hik, Finset.mem_erase.2 ⟨hij, Finset.mem_univ i⟩⟩
      have h3 : ∑ x ∈ (Finset.univ.erase j).erase k, m x * C.cartan x j ≤
          m i * C.cartan i j := by
        rw [← Finset.add_sum_erase _ _ hmem]
        have : ∑ x ∈ ((Finset.univ.erase j).erase k).erase i, m x * C.cartan x j ≤ 0 :=
          Finset.sum_nonpos fun x hx => hnonpos x
            (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
        linarith
      linarith
    have hrest0 : ∑ i ∈ (Finset.univ.erase j).erase k, m i * C.cartan i j = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [hothers i (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi))
          (Finset.ne_of_mem_erase hi), mul_zero]
    have hq' : q = 4 + m k * C.cartan k j := by linarith
    have hak : C.cartan k j = -1 := by
      by_contra hne
      have h1 : C.cartan k j ≤ -2 := by
        have := C.cartan_nonpos k j hkj
        omega
      nlinarith [hm k]
    rw [hak] at hq'
    have hmk := hm k
    have h23 : m k = 2 ∨ m k = 3 := by omega
    rcases h23 with h2 | h3
    · right
      left
      exact ⟨by omega, k, hkj, h2, hak, hothers⟩
    · left
      exact ⟨by omega, k, hkj, h3, hak, hothers⟩

/-- If all marks of the coroot of a root `β` with a dominant weight are at least `2`, then the
weight of `β` is a fundamental weight `ϖ_j`, and the mark at `j` is `2`. -/
theorem exists_toWeight_eq_single_of_two_le {β : I → ℤ} (hβ : β ∈ C.roots)
    (hdom : ∀ i, 0 ≤ C.toWeight β i) (hm : ∀ i, 2 ≤ C.corootPairing β (Pi.single i 1)) :
    ∃ j, C.corootPairing β (Pi.single j 1) = 2 ∧ C.toWeight β j = 1 ∧
      ∀ l, l ≠ j → C.toWeight β l = 0 := by
  have hsum := C.sum_corootPairing_single_mul_toWeight hβ
  have hnonneg : ∀ l, 0 ≤ C.corootPairing β (Pi.single l 1) * C.toWeight β l := fun l =>
    mul_nonneg (by linarith [hm l]) (hdom l)
  obtain ⟨j, hj⟩ : ∃ j, C.toWeight β j ≠ 0 := by
    by_contra hall
    push Not at hall
    rw [Finset.sum_eq_zero fun l _ => by rw [hall l, mul_zero]] at hsum
    exact absurd hsum (by norm_num)
  have hj1 : 1 ≤ C.toWeight β j := by
    have := hdom j
    omega
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun l => C.corootPairing β (Pi.single l 1) * C.toWeight β l) (Finset.mem_univ j)
  have hrest : 0 ≤ ∑ l ∈ Finset.univ.erase j,
      C.corootPairing β (Pi.single l 1) * C.toWeight β l :=
    Finset.sum_nonneg fun l _ => hnonneg l
  have hmj := hm j
  have hprod : C.corootPairing β (Pi.single j 1) * C.toWeight β j = 2 := by
    nlinarith
  have hrest0 : ∑ l ∈ Finset.univ.erase j,
      C.corootPairing β (Pi.single l 1) * C.toWeight β l = 0 := by
    linarith
  have hw : C.toWeight β j = 1 := by nlinarith
  refine ⟨j, by rw [hw, mul_one] at hprod; exact hprod, hw, fun l hl => ?_⟩
  have hl0 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => hnonneg l).1 hrest0 l
    (Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩)
  rcases mul_eq_zero.1 hl0 with h0 | h0
  · have := hm l
    omega
  · exact h0

/-- The equations of the Cartan matrix for the marks `m_i` of the coroot of a root `β`, with the
square length of `β`: `(∑ i, m_i a_il) (β, β) = (α_l, α_l) ⟨β, α_l^∨⟩`. -/
theorem sum_corootPairing_single_mul_cartan_mul_rootNorm {β : I → ℤ} (hβ : β ∈ C.roots)
    (l : I) :
    (∑ i, C.corootPairing β (Pi.single i 1) * C.cartan i l) * C.rootNorm β =
      2 * C.d l * C.toWeight β l := by
  rw [sum_corootPairing_single_mul_cartan C hβ, corootPairing_simpleRoot_mul_rootNorm C hβ]

/-- The mark at `l` of the coroot of a root `β` in terms of the coefficient of `β` at `l`:
`⟨ϖ_l, β^∨⟩ (β, β) = β_l (α_l, α_l)`. -/
theorem corootPairing_single_mul_rootNorm {β : I → ℤ} (hβ : β ∈ C.roots) (l : I) :
    C.corootPairing β (Pi.single l 1) * C.rootNorm β = 2 * (β l * C.d l) := by
  rw [corootPairing_mul_rootNorm C hβ]
  simp [form, Pi.single_apply]

/-- The weight of the highest short root of an indecomposable datum of finite type is
dominant. -/
theorem IsFiniteType.toWeight_highestShortRoot_nonneg (hC : C.IsFiniteType)
    (hI : C.IsIndecomposable) (i : I) : 0 ≤ C.toWeight C.highestShortRoot i := by
  have hφ := hC.isGreatest_highestShortRoot hI
  exact IsFiniteType.toWeight_nonneg_of_maximal
    (fun i _ hβ => C.rootReflection_mem_shortRoots i hβ) ⟨hφ.1, fun _ hγ _ => hφ.2 hγ⟩ i

/-- The weight of the highest root of an indecomposable datum of finite type is dominant. -/
theorem IsFiniteType.toWeight_highestRoot_nonneg (hC : C.IsFiniteType)
    (hI : C.IsIndecomposable) (i : I) : 0 ≤ C.toWeight C.highestRoot i := by
  have hθ := hC.isGreatest_highestRoot hI
  exact IsFiniteType.toWeight_nonneg_of_maximal
    (fun i _ hβ => C.rootReflection_mem_roots i hβ) ⟨hθ.1, fun _ hγ _ => hθ.2 hγ⟩ i

omit [DecidableEq I] in
/-- A sum of integers that are not positive away from the index `l` is at most the sum of its
terms at `l` and at two further indices. -/
theorem sum_le_add_add_of_forall_nonpos {f : I → ℤ} {l p i : I} (hf : ∀ x, x ≠ l → f x ≤ 0)
    (hpl : p ≠ l) (hil : i ≠ l) (hip : i ≠ p) : ∑ x, f x ≤ f l + f p + f i := by
  classical
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ l),
    ← Finset.add_sum_erase (Finset.univ.erase l) f (Finset.mem_erase.2 ⟨hpl, Finset.mem_univ p⟩),
    ← Finset.add_sum_erase ((Finset.univ.erase l).erase p) f
      (Finset.mem_erase.2 ⟨hip, Finset.mem_erase.2 ⟨hil, Finset.mem_univ i⟩⟩)]
  have : ∑ x ∈ ((Finset.univ.erase l).erase p).erase i, f x ≤ 0 :=
    Finset.sum_nonpos fun x hx => hf x
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx)))
  linarith

/-- **The marks of the coroot of the highest short root, when all are at least `2`.** In an
indecomposable datum of finite type in which all marks `m_i = ⟨ϖ_i, φ^∨⟩` are at least `2`,
there are indices `j` and `k` with `m_j = 2`, `m_k = 3`, such that `k` is the only neighbour of
`j`, with `a k j = -1`, the simple root `α_j` has the length of `φ`, and the marks solve the
equations `∑ i, m_i a_il = δ_lj` of the Cartan matrix. -/
theorem IsFiniteType.exists_sum_corootPairing_highestShortRoot_mul_cartan_eq
    (hC : C.IsFiniteType) (hI : C.IsIndecomposable)
    (h : ∀ i, 2 ≤ C.corootPairing C.highestShortRoot (Pi.single i 1)) :
    ∃ j k, k ≠ j ∧ C.corootPairing C.highestShortRoot (Pi.single j 1) = 2 ∧
      C.corootPairing C.highestShortRoot (Pi.single k 1) = 3 ∧ C.cartan k j = -1 ∧
      (∀ i, i ≠ j → i ≠ k → C.cartan i j = 0) ∧
      C.rootNorm C.highestShortRoot = 2 * C.d j ∧
      ∀ l, ∑ i, C.corootPairing C.highestShortRoot (Pi.single i 1) * C.cartan i l =
        if l = j then 1 else 0 := by
  have hφ := hC.isGreatest_highestShortRoot hI
  have hmem : C.highestShortRoot ∈ C.roots := hφ.1.1
  have hN := C.rootNorm_pos_of_mem_roots hmem
  have hd : ∀ l, (0 : ℤ) < C.d l := fun l => by exact_mod_cast C.d_pos l
  obtain ⟨j, hj2, hwj, hwl⟩ := C.exists_toWeight_eq_single_of_two_le hmem
    (hC.toWeight_highestShortRoot_nonneg C hI) h
  have hsys := C.sum_corootPairing_single_mul_cartan_mul_rootNorm hmem
  have hstar := C.corootPairing_single_mul_rootNorm hmem
  generalize hm_def : (fun i => C.corootPairing C.highestShortRoot (Pi.single i 1)) = m at *
  have hm : ∀ i, C.corootPairing C.highestShortRoot (Pi.single i 1) = m i := fun i =>
    congrFun hm_def i
  simp only [hm] at h hj2 hsys hstar ⊢
  -- the equations away from `j`, and at `j`
  have hoff : ∀ l, l ≠ j → ∑ i, m i * C.cartan i l = 0 := by
    intro l hl
    have h1 := hsys l
    rw [hwl l hl, mul_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_right hN.ne'
  have hqN : (∑ i, m i * C.cartan i j) * C.rootNorm C.highestShortRoot = 2 * C.d j := by
    have h1 := hsys j
    rwa [hwj, mul_one] at h1
  have hq1 : 1 ≤ ∑ i, m i * C.cartan i j := by
    by_contra hlt
    have h1 : (∑ i, m i * C.cartan i j) * C.rootNorm C.highestShortRoot ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega) hN.le
    have h2 := hd j
    omega
  obtain ⟨i₀, hi₀⟩ := C.exists_rootNorm_eq_of_mem_roots hmem
  rcases C.exists_eq_three_or_two_of_sum_mul_cartan h hj2 hq1 rfl with
    ⟨hq, k, hkj, hk3, hak, hoth⟩ | ⟨hq, k, hkj, hk2, hak, hoth⟩ | ⟨hq, hiso⟩
  · refine ⟨j, k, hkj, hj2, hk3, hak, hoth, by rw [hq, one_mul] at hqN; exact hqN,
      fun l => ?_⟩
    by_cases hl : l = j
    · rw [if_pos hl, hl]
      exact hq
    · rw [if_neg hl]
      exact hoff l hl
  · exfalso
    -- the symmetrizer of `j` is the square length of `φ`
    have hNd : C.rootNorm C.highestShortRoot = C.d j := by
      rw [hq] at hqN
      linarith
    have hc : ∀ l, 1 ≤ C.highestShortRoot l := fun l => hC.highestShortRoot_pos C hI l
    rw [hNd] at hstar
    let S : Finset I := Finset.univ.filter fun l => m l = 2 ∧ C.d l = C.d j ∧
      (l = j ∨ ∃ p, p ≠ l ∧ C.cartan p l ≠ 0 ∧ m p = 2 ∧ C.d p = C.d j)
    have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ j, hj2, rfl, Or.inl rfl⟩
    -- a neighbour `i` of `l` in `S` with `m i = 2` and `a i l = -1` is in `S`
    have hkey : ∀ l i, m l = 2 → C.d l = C.d j → i ≠ l → m i = 2 → C.cartan i l = -1 →
        i ∈ S := by
      intro l i hml hdl hil hmi hail
      have hsym := C.symm i l
      rw [hail] at hsym
      have hli_nonpos := C.cartan_nonpos l i (Ne.symm hil)
      have hli_ne : C.cartan l i ≠ 0 := fun h0 => by
        rw [(C.cartan_eq_zero_iff l i).1 h0] at hail
        exact absurd hail (by norm_num)
      have hdl' : (C.d l : ℤ) = C.d j := by exact_mod_cast hdl
      have hdi : (C.d i : ℤ) = C.d j * (-C.cartan l i) := by
        rw [← hdl']
        linarith
      have hs := hstar i
      rw [hmi, hdi] at hs
      have hprod : C.highestShortRoot i * (-C.cartan l i) = 1 := by
        have h1 : (C.d j : ℤ) * (C.highestShortRoot i * (-C.cartan l i)) = C.d j * 1 := by
          linarith
        exact mul_left_cancel₀ (hd j).ne' h1
      have hb1 : 1 ≤ -C.cartan l i := by omega
      have hle : -C.cartan l i ≤ C.highestShortRoot i * (-C.cartan l i) :=
        le_mul_of_one_le_left (by omega) (hc i)
      have hb : -C.cartan l i = 1 := by omega
      rw [hb, mul_one] at hdi
      exact Finset.mem_filter.2 ⟨Finset.mem_univ i, hmi, by exact_mod_cast hdi,
        Or.inr ⟨l, Ne.symm hil, hli_ne, hml, hdl⟩⟩
    have hclosed : ∀ l ∈ S, ∀ i ∉ S, C.cartan l i = 0 := by
      intro l hl i hi
      by_contra hne
      apply hi
      obtain ⟨-, hml, hdl, hlp⟩ := Finset.mem_filter.1 hl
      have hil : i ≠ l := fun e => hi (e ▸ hl)
      have hail_ne : C.cartan i l ≠ 0 := fun h0 => hne ((C.cartan_eq_zero_iff i l).1 h0)
      by_cases hlj : l = j
      · have hik : i = k := by
          by_contra hik
          exact hail_ne (hlj ▸ hoth i (hlj ▸ hil) hik)
        rw [hik]
        exact hkey j k hj2 rfl hkj hk2 hak
      · obtain ⟨p, hpl, hapl, hmp, hdp⟩ := hlp.resolve_left hlj
        by_cases hip : i = p
        · rw [hip]
          exact Finset.mem_filter.2 ⟨Finset.mem_univ p, hmp, hdp,
            Or.inr ⟨l, Ne.symm hpl, fun h0 => hapl ((C.cartan_eq_zero_iff l p).1 h0), hml, hdl⟩⟩
        · have hsum := hoff l hlj
          have hbound := sum_le_add_add_of_forall_nonpos (f := fun x => m x * C.cartan x l)
            (fun x hx => mul_nonpos_of_nonneg_of_nonpos (by linarith [h x])
              (C.cartan_nonpos x l hx)) hpl hil hip
          rw [hsum] at hbound
          simp only [C.cartan_diag, hml, hmp] at hbound
          have hap1 : C.cartan p l ≤ -1 := by
            have := C.cartan_nonpos p l hpl
            omega
          have hai1 : C.cartan i l ≤ -1 := by
            have := C.cartan_nonpos i l hil
            omega
          have hmi2 := h i
          have hai : C.cartan i l = -1 := by
            by_contra hne'
            have : C.cartan i l ≤ -2 := by omega
            nlinarith
          rw [hai] at hbound
          exact hkey l i hml hdl hil (by omega) hai
    have hSuniv := hI.2 S ⟨j, hjS⟩ hclosed
    have hi₀S : i₀ ∈ S := hSuniv ▸ Finset.mem_univ i₀
    have hdi₀ : (C.d i₀ : ℤ) = C.d j := by exact_mod_cast (Finset.mem_filter.1 hi₀S).2.2.1
    rw [hi₀, hdi₀] at hNd
    have := hd j
    omega
  · exfalso
    -- `j` has no neighbour, so it is the only index
    have hS := hI.2 {j} ⟨j, Finset.mem_singleton_self j⟩ (fun i hi l hl => by
      rw [Finset.mem_singleton] at hi hl
      rw [hi]
      exact (C.cartan_eq_zero_iff l j).1 (hiso l hl))
    have hi₀j : i₀ = j := by
      have h1 := Finset.mem_univ i₀
      rwa [← hS, Finset.mem_singleton] at h1
    rw [hq, hi₀, hi₀j] at hqN
    have := hd j
    omega

/-- **The comarks, when all are at least `2`.** In an indecomposable datum of finite type in
which all comarks `a_i^∨ = ⟨ϖ_i, θ^∨⟩` are at least `2`, there are indices `j` and `k` with
`a_j^∨ = 2`, `a_k^∨ = 3`, such that `k` is the only neighbour of `j`, with `a k j = -1`, the
simple root `α_j` has the length of `θ`, and the comarks solve the equations
`∑ i, a_i^∨ a_il = δ_lj` of the Cartan matrix. -/
theorem IsFiniteType.exists_sum_comark_mul_cartan_eq (hC : C.IsFiniteType)
    (hI : C.IsIndecomposable) (h : ∀ i, 2 ≤ C.comark i) :
    ∃ j k, k ≠ j ∧ C.comark j = 2 ∧ C.comark k = 3 ∧ C.cartan k j = -1 ∧
      (∀ i, i ≠ j → i ≠ k → C.cartan i j = 0) ∧
      C.rootNorm C.highestRoot = 2 * C.d j ∧
      ∀ l, ∑ i, (C.comark i : ℤ) * C.cartan i l = if l = j then 1 else 0 := by
  have hθ := hC.isGreatest_highestRoot hI
  have hmem : C.highestRoot ∈ C.roots := hθ.1
  have hN := C.rootNorm_pos_of_mem_roots hmem
  have hd : ∀ l, (0 : ℤ) < C.d l := fun l => by exact_mod_cast C.d_pos l
  have hcast : ∀ i, C.corootPairing C.highestRoot (Pi.single i 1) = (C.comark i : ℤ) :=
    fun i => (C.comark_cast i).symm
  have h' : ∀ i, 2 ≤ C.corootPairing C.highestRoot (Pi.single i 1) := fun i => by
    rw [hcast]
    exact_mod_cast h i
  obtain ⟨j, hj2, hwj, hwl⟩ := C.exists_toWeight_eq_single_of_two_le hmem
    (hC.toWeight_highestRoot_nonneg C hI) h'
  have hsys := C.sum_corootPairing_single_mul_cartan_mul_rootNorm hmem
  have hstar := C.corootPairing_single_mul_rootNorm hmem j
  have hqθ := C.sum_corootPairing_single_mul_cartan hmem j
  simp only [hcast] at h' hj2 hsys hstar hqθ
  have hoff : ∀ l, l ≠ j → ∑ i, (C.comark i : ℤ) * C.cartan i l = 0 := by
    intro l hl
    have h1 := hsys l
    rw [hwl l hl, mul_zero] at h1
    exact (mul_eq_zero.1 h1).resolve_right hN.ne'
  have hqN : (∑ i, (C.comark i : ℤ) * C.cartan i j) * C.rootNorm C.highestRoot = 2 * C.d j := by
    have h1 := hsys j
    rwa [hwj, mul_one] at h1
  have hq1 : 1 ≤ ∑ i, (C.comark i : ℤ) * C.cartan i j := by
    by_contra hlt
    have h1 : (∑ i, (C.comark i : ℤ) * C.cartan i j) * C.rootNorm C.highestRoot ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by omega) hN.le
    have h2 := hd j
    omega
  have hc : ∀ i, 1 ≤ C.highestRoot i := fun i => by
    have h1 := hθ.2 (C.single_mem_roots i) i
    rwa [Pi.single_eq_same] at h1
  -- the reflection of `α_j` in `θ` is a root below `θ`
  have hrefl := neg_mem_roots (sub_corootPairing_smul_mem_roots hmem (C.single_mem_roots j))
  rw [toWeight_single] at hrefl
  have hle := hθ.2 hrefl
  have hq_le : ∀ i, i ≠ j → ∑ i, (C.comark i : ℤ) * C.cartan i j ≤ 1 := by
    intro i hij
    have h1 := hle i
    simp only [Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_of_ne hij,
      zero_sub, neg_neg] at h1
    rw [hqθ]
    by_contra hgt
    nlinarith [hc i]
  rcases C.exists_eq_three_or_two_of_sum_mul_cartan (m := fun i => (C.comark i : ℤ)) h' hj2
      hq1 rfl with
    ⟨hq, k, hkj, hk3, hak, hoth⟩ | ⟨hq, k, hkj, hk2, hak, hoth⟩ | ⟨hq, hiso⟩
  · refine ⟨j, k, hkj, by exact_mod_cast hj2, by exact_mod_cast hk3, hak, hoth,
      by rw [hq, one_mul] at hqN; exact hqN, fun l => ?_⟩
    by_cases hl : l = j
    · rw [if_pos hl, hl]
      exact hq
    · rw [if_neg hl]
      exact hoff l hl
  · exfalso
    have h1 := hq_le k hkj
    omega
  · exfalso
    rw [hj2] at hstar
    rw [hq] at hqN
    have h1 := hc j
    have h2 := hd j
    nlinarith

/-- (W1.1) If all marks of the coroot of the highest short root are at least `2`, then `2` and
`3` are marks. -/
theorem exists_corootPairing_highestShortRoot_single_eq_two_and_three (hC : C.IsFiniteType)
    (hI : C.IsIndecomposable)
    (h : ∀ i, 2 ≤ C.corootPairing C.highestShortRoot (Pi.single i 1)) :
    (∃ j, C.corootPairing C.highestShortRoot (Pi.single j 1) = 2) ∧
      ∃ k, C.corootPairing C.highestShortRoot (Pi.single k 1) = 3 := by
  obtain ⟨j, k, -, hj, hk, -⟩ :=
    hC.exists_sum_corootPairing_highestShortRoot_mul_cartan_eq C hI h
  exact ⟨⟨j, hj⟩, ⟨k, hk⟩⟩

/-- (W1.1) If all comarks are at least `2`, then `2` and `3` are comarks. -/
theorem exists_comark_eq_two_and_three (hC : C.IsFiniteType) (hI : C.IsIndecomposable)
    (h : ∀ i, 2 ≤ C.comark i) : (∃ j, C.comark j = 2) ∧ ∃ k, C.comark k = 3 := by
  obtain ⟨j, k, -, hj, hk, -⟩ := hC.exists_sum_comark_mul_cartan_eq C hI h
  exact ⟨⟨j, hj⟩, ⟨k, hk⟩⟩

end CartanDatum

end QuantumGroup
