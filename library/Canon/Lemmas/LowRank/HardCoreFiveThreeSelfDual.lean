import Canon.Lemmas.LowRank.HardCoreFiveThreeFixed

/-!
# Modular data of rank five with a Galois permutation of order three: the self-dual pair

Let `N, S, d, θ` be modular data with Galois symmetry on the five labels `one, x, y, u, v`, and
let the Galois permutation of a field automorphism `σ` move the unit in the cycle
`one ↦ x ↦ y ↦ one` and fix `u` and `v`.  Every Galois permutation commutes with this one, so
it maps the pair `u, v` to itself.  This file treats the case in which the label `u` is
self-dual.

* `ModularData.IsCongruenceData.false_of_three_cycle_of_perm_eq_of_dual_eq_self`: no Galois
  permutation exchanges `u` and `v`.  Such a permutation gives `d v = ± d u`; the columns of
  `u` and `v` agree on the orbit of the unit up to the factor `d v / d u`, so the orthogonality
  of the columns of the unit, `u` and `v` leaves `2 (S u u / d u) (S u v / d u) = ∓ 3`, and
  the two factors are algebraic integers with a rational product.
* `ModularData.IsCongruenceData.false_of_three_cycle_of_dual_eq_self_of_fixed`: the reduction
  of the self-dual case to the case in which every Galois permutation fixes `u` and `v`.
* `ModularData.IsCongruenceData.false_of_three_cycle_of_dual_eq_self`: on five labels, a label
  outside the cycle is not self-dual.  The case in which every Galois permutation fixes `u`
  and `v` is `ModularData.IsCongruenceData.false_of_three_cycle_of_forall_perm_eq`.
-/

namespace ModularData.IsCongruenceData

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I] {N : I → I → I → ℕ} {dual : I → I} {one : I}
  {S : Matrix I I ℂ} {d θ : I → ℂ} {D γ : ℂ}

/-- Modular data with Galois symmetry on five labels `one, x, y, u, v`, with a Galois
permutation that moves the unit in the cycle `one ↦ x ↦ y ↦ one` and fixes `u` and `v`: when
`u` is self-dual, no Galois permutation carries `u` to `v`. -/
theorem false_of_three_cycle_of_perm_eq_of_dual_eq_self
    (h : IsCongruenceData N dual one S d θ D γ) {x y u v : I}
    (hmem : ∀ w, w = one ∨ w = x ∨ w = y ∨ w = u ∨ w = v) (hx : x ≠ one) (hy : y ≠ one)
    (hxy : x ≠ y) (hu1 : u ≠ one) (hux : u ≠ x) (huy : u ≠ y) (hv1 : v ≠ one) (hvx : v ≠ x)
    (hvy : v ≠ y) (huv : u ≠ v) {σ τ : ℂ ≃+* ℂ} (h1 : h.perm σ one = x)
    (h2 : h.perm σ x = y) (h3 : h.perm σ y = one) (hu : h.perm σ u = u)
    (hv : h.perm σ v = v) (hτ : h.perm τ u = v) (hsd : dual u = u) : False := by
  have hp := h.pre
  have hε := h.sign_eq_one_or σ
  have hgal := h.galois_perm σ
  have hsq : ∀ w, h.sign σ w * h.sign σ w = 1 := fun w => by
    rcases hε w with e | e <;> rw [e] <;> norm_num
  have hdu := hp.hd u
  have hdv := hp.hd v
  have hS1 : ∀ w, S one w = d w := fun w => by rw [hp.hsymm, hp.hone]
  -- the columns of `u` and `v` on the orbit of the unit
  have hxu : S x u = h.sign σ one * h.sign σ u * d u := by
    have e1 := h.galois_S_one hε hgal u
    rwa [h1, hu] at e1
  have hxv : S x v = h.sign σ one * h.sign σ v * d v := by
    have e1 := h.galois_S_one hε hgal v
    rwa [h1, hv] at e1
  have hyu : S y u = h.sign σ one * h.sign σ x * d u := by
    have e1 := h.galois_symm hgal x u
    rw [hu, h2, hxu] at e1
    linear_combination (-h.sign σ x) * e1 - S y u * hsq x
      + h.sign σ one * h.sign σ x * d u * hsq u
  have hyv : S y v = h.sign σ one * h.sign σ x * d v := by
    have e1 := h.galois_symm hgal x v
    rw [hv, h2, hxv] at e1
    linear_combination (-h.sign σ x) * e1 - S y v * hsq x
      + h.sign σ one * h.sign σ x * d v * hsq v
  -- the signs at `u` and `v` agree
  have hεu : h.sign σ u * (h.sign σ one * h.sign σ x) = h.sign σ y := by
    have e1 := h.galois_symm hgal y u
    rw [hu, h3, hyu, hS1] at e1
    exact mul_right_cancel₀ hdu (by linear_combination e1)
  have hεv : h.sign σ v * (h.sign σ one * h.sign σ x) = h.sign σ y := by
    have e1 := h.galois_symm hgal y v
    rw [hv, h3, hyv, hS1] at e1
    exact mul_right_cancel₀ hdv (by linear_combination e1)
  have hεuv : h.sign σ v = h.sign σ u := by
    linear_combination h.sign σ one * h.sign σ x * (hεv - hεu)
      - (h.sign σ v - h.sign σ u) * (h.sign σ x * h.sign σ x * hsq one + hsq x)
  rw [hεuv] at hxv
  -- the two dimensions agree up to a sign
  have hcomm : ∀ w, h.perm σ (h.perm τ w) = h.perm τ (h.perm σ w) := fun w => by
    have e1 := congrArg (fun p : Equiv.Perm I => p w) (h.perm_comm σ τ)
    simpa using e1
  obtain ⟨s, hs, hdvu⟩ : ∃ s : ℂ, s ^ 2 = 1 ∧ d v = s * d u := by
    have hsq' : ∀ w, h.sign τ w * h.sign τ w = 1 := fun w => by
      rcases h.sign_eq_one_or τ w with e | e <;> rw [e] <;> norm_num
    have key : ∀ c : ℂ, c ^ 2 = 1 → S (h.perm τ one) u = c * d u →
        ∃ s : ℂ, s ^ 2 = 1 ∧ d v = s * d u := by
      intro c hc hS
      have e1 := h.galois_symm (h.galois_perm τ) one u
      rw [hτ, hS, hS1] at e1
      refine ⟨h.sign τ u * h.sign τ one * c, ?_, ?_⟩
      · linear_combination h.sign τ one ^ 2 * c ^ 2 * hsq' u + c ^ 2 * hsq' one + hc
      · linear_combination h.sign τ u * e1 - d v * hsq' u
    rcases hmem (h.perm τ one) with e | e | e | e | e
    · exact key 1 (by norm_num) (by rw [e, hS1, one_mul])
    · exact key (h.sign σ one * h.sign σ u)
        (by linear_combination h.sign σ u ^ 2 * hsq one + hsq u) (by rw [e, hxu])
    · exact key (h.sign σ one * h.sign σ x)
        (by linear_combination h.sign σ x ^ 2 * hsq one + hsq x) (by rw [e, hyu])
    · exfalso
      have e1 := hcomm one
      rw [e, hu, h1] at e1
      exact hx ((h.perm τ).injective (e1.symm.trans e.symm))
    · exfalso
      have e1 := hcomm one
      rw [e, hv, h1] at e1
      exact hx ((h.perm τ).injective (e1.symm.trans e.symm))
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num at hs
  -- sums over the five labels
  have hsum : ∀ f : I → ℂ, ∑ w, f w = f one + f x + f y + f u + f v := by
    intro f
    have huniv : (univ : Finset I) = {one, x, y, u, v} := by
      ext w
      simpa using hmem w
    rw [huniv, sum_insert (by simp [hx.symm, hy.symm, hu1.symm, hv1.symm]),
      sum_insert (by simp [hxy, hux.symm, hvx.symm]),
      sum_insert (by simp [huy.symm, hvy.symm]), sum_insert (by simp [huv]), sum_singleton]
    ring
  -- the dual of `v` is neither the unit nor `u`
  have hv1' : one ≠ dual v := fun e => hv1 (by
    have e1 := congrArg dual e
    rw [h.dual_one, hp.hdual v] at e1
    exact e1.symm)
  have huv' : u ≠ dual v := fun e => huv (by
    have e1 := congrArg dual e
    rw [hsd, hp.hdual v] at e1
    exact e1)
  -- orthogonality of the columns of the unit, `u` and `v`
  have o1 := h.sum_S_mul_S one u
  rw [hsum, hsd, if_neg hu1.symm, hS1, hS1, hS1, hS1, hS1, hxu, hyu, hp.hd1,
    hp.hsymm v u] at o1
  have o2 := h.sum_S_mul_S one v
  rw [hsum, if_neg hv1', hS1, hS1, hS1, hS1, hS1, hxv, hyv, hp.hd1] at o2
  have o3 := h.sum_S_mul_S u v
  rw [hsum, if_neg huv', hp.hone, hS1, hp.hsymm u x, hxu, hxv, hp.hsymm u y, hyu, hyv] at o3
  have hXW : S u u = S v v := by
    have e1 : s * d u ^ 2 * (S u u - S v v) = 0 := by
      rw [hdvu] at o1 o2
      linear_combination s * d u * o1 - d u * o2 - d u ^ 2 * S u v * hs
    rcases mul_eq_zero.mp e1 with e2 | e2
    · exact absurd e2 (mul_ne_zero hs0 (pow_ne_zero 2 hdu))
    · exact sub_eq_zero.mp e2
  have hval : S u u / d u * (S u v / d u) = -3 * s / 2 := by
    have e1 : 2 * (S u u * S u v) = -3 * s * d u ^ 2 := by
      rw [hdvu, ← hXW] at o3
      linear_combination o3 - s * d u ^ 2 * (h.sign σ u ^ 2 * hsq one + hsq u)
        - s * d u ^ 2 * (h.sign σ x ^ 2 * hsq one + hsq x)
    field_simp
    linear_combination e1
  have hs1 : s = 1 ∨ s = -1 := by
    have e1 : (s - 1) * (s + 1) = 0 := by linear_combination hs
    rcases mul_eq_zero.mp e1 with e2 | e2
    · exact Or.inl (sub_eq_zero.mp e2)
    · exact Or.inr (eq_neg_of_add_eq_zero_left e2)
  obtain ⟨n, hn⟩ := Complex.exists_intCast_eq_of_isIntegral_of_forall_ringEquiv
    ((h.isIntegral_div_dim u u).mul (h.isIntegral_div_dim u v)) fun ρ => by
      rw [hval]
      rcases hs1 with rfl | rfl <;> simp [map_ofNat]
  rw [hval] at hn
  rcases hs1 with rfl | rfl
  · have e1 : ((2 * n : ℤ) : ℂ) = ((-3 : ℤ) : ℂ) := by
      push_cast
      linear_combination -2 * hn
    have e2 : 2 * n = -3 := by exact_mod_cast e1
    omega
  · have e1 : ((2 * n : ℤ) : ℂ) = ((3 : ℤ) : ℂ) := by
      push_cast
      linear_combination -2 * hn
    have e2 : 2 * n = 3 := by exact_mod_cast e1
    omega

omit [DecidableEq I] in
/-- Four labels do not exhaust five labels. -/
private theorem exists_ne_of_card_eq_five (hcard : Fintype.card I = 5) (a b c e : I) :
    ∃ v, v ≠ a ∧ v ≠ b ∧ v ≠ c ∧ v ≠ e := by
  classical
  have h1 : ({a, b, c, e} : Finset I).card < (univ : Finset I).card := by
    rw [card_univ, hcard]
    exact lt_of_le_of_lt card_le_four (by norm_num)
  obtain ⟨v, -, hv⟩ := exists_mem_notMem_of_card_lt_card h1
  simp only [mem_insert, mem_singleton, not_or] at hv
  exact ⟨v, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2⟩

omit [DecidableEq I] in
/-- Five labels, no two of them equal, exhaust five labels. -/
private theorem eq_or_of_card_eq_five (hcard : Fintype.card I = 5) {a b c e f : I}
    (hnd : [a, b, c, e, f].Nodup) (w : I) : w = a ∨ w = b ∨ w = c ∨ w = e ∨ w = f := by
  classical
  have huniv : ([a, b, c, e, f].toFinset : Finset I) = univ :=
    eq_univ_of_card _ (by rw [List.toFinset_card_of_nodup hnd, hcard]; rfl)
  have h' : w ∈ [a, b, c, e, f].toFinset := by rw [huniv]; exact mem_univ w
  simpa using h'

/-- Modular data with Galois symmetry on five labels, with a Galois permutation that moves the
unit in a cycle `one ↦ x ↦ y ↦ one` and fixes the two other labels: a label `u` outside the
cycle is not self-dual, provided that the two labels outside the cycle are not both fixed by
all Galois permutations.  Every Galois permutation commutes with the given one, so it maps the
pair of its fixed labels to itself; either it exchanges them, or all fix both. -/
theorem false_of_three_cycle_of_dual_eq_self_of_fixed
    (h : IsCongruenceData N dual one S d θ D γ) (hcard : Fintype.card I = 5) {σ : ℂ ≃+* ℂ}
    {x y u : I} (hx : x ≠ one) (hy : y ≠ one) (hxy : x ≠ y) (h1 : h.perm σ one = x)
    (h2 : h.perm σ x = y) (h3 : h.perm σ y = one)
    (hfix : ∀ z, z ≠ one → z ≠ x → z ≠ y → h.perm σ z = z) (hu1 : u ≠ one) (hux : u ≠ x)
    (huy : u ≠ y) (hu : dual u = u)
    (hfixed : ∀ v, v ≠ one → v ≠ x → v ≠ y → u ≠ v → (∀ τ : ℂ ≃+* ℂ, h.perm τ u = u) →
      (∀ τ : ℂ ≃+* ℂ, h.perm τ v = v) → False) : False := by
  obtain ⟨v, hv1, hvx, hvy, hvu⟩ := exists_ne_of_card_eq_five hcard one x y u
  have hmem : ∀ w, w = one ∨ w = x ∨ w = y ∨ w = u ∨ w = v :=
    eq_or_of_card_eq_five hcard (by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hx.symm, hy.symm, hu1.symm, hv1.symm⟩, ⟨hxy, hux.symm, hvx.symm⟩,
        ⟨huy.symm, hvy.symm⟩, hvu.symm⟩)
  have hσu : h.perm σ u = u := hfix u hu1 hux huy
  have hσv : h.perm σ v = v := hfix v hv1 hvx hvy
  have hcomm : ∀ (τ : ℂ ≃+* ℂ) (w : I), h.perm σ (h.perm τ w) = h.perm τ (h.perm σ w) :=
    fun τ w => by
      have e1 := congrArg (fun p : Equiv.Perm I => p w) (h.perm_comm σ τ)
      simpa using e1
  -- a Galois permutation maps the pair `u`, `v` to itself
  have hpair : ∀ (τ : ℂ ≃+* ℂ) (w : I), h.perm σ w = w → h.perm τ w = u ∨ h.perm τ w = v :=
    fun τ w hw => by
      have e1 : h.perm σ (h.perm τ w) = h.perm τ w := by rw [hcomm, hw]
      rcases hmem (h.perm τ w) with e | e | e | e | e
      · rw [e, h1] at e1
        exact absurd e1 hx
      · rw [e, h2] at e1
        exact absurd e1.symm hxy
      · rw [e, h3] at e1
        exact absurd e1.symm hy
      · exact Or.inl e
      · exact Or.inr e
  by_cases hall : ∀ τ : ℂ ≃+* ℂ, h.perm τ u = u
  · refine hfixed v hv1 hvx hvy hvu.symm hall fun τ => ?_
    rcases hpair τ v hσv with e | e
    · exact absurd ((h.perm τ).injective (e.trans (hall τ).symm)) hvu
    · exact e
  · obtain ⟨τ, hτ⟩ := not_forall.mp hall
    rcases hpair τ u hσu with e | e
    · exact hτ e
    · exact h.false_of_three_cycle_of_perm_eq_of_dual_eq_self hmem hx hy hxy hu1 hux huy hv1
        hvx hvy hvu.symm h1 h2 h3 hσu hσv e hu

/-- Modular data with Galois symmetry on five labels, with a Galois permutation that moves the
unit in a cycle `one ↦ x ↦ y ↦ one` and fixes the two other labels: a label `u` outside the
cycle is not self-dual. -/
theorem false_of_three_cycle_of_dual_eq_self (h : IsCongruenceData N dual one S d θ D γ)
    (hcard : Fintype.card I = 5) {σ : ℂ ≃+* ℂ} {x y u : I} (hx : x ≠ one) (hy : y ≠ one)
    (hxy : x ≠ y) (h1 : h.perm σ one = x) (h2 : h.perm σ x = y) (h3 : h.perm σ y = one)
    (hfix : ∀ z, z ≠ one → z ≠ x → z ≠ y → h.perm σ z = z) (hu1 : u ≠ one) (hux : u ≠ x)
    (huy : u ≠ y) (hu : dual u = u) : False :=
  h.false_of_three_cycle_of_dual_eq_self_of_fixed hcard hx hy hxy h1 h2 h3 hfix hu1 hux huy hu
    fun _ hv1 hvx hvy huv hu' hv' =>
      h.false_of_three_cycle_of_forall_perm_eq hcard hx hy hxy hu1 hux huy hv1 hvx hvy huv h1
        h2 h3 hu' hv'

end ModularData.IsCongruenceData
