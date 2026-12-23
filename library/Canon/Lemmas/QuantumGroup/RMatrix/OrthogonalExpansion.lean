/-
The components of the quasi-R-matrix in the ordered monomials in the root vectors.
-/
import Canon.Lemmas.QuantumGroup.RMatrix.Multiplicative
import Canon.Lemmas.QuantumGroup.RMatrix.Transport

/-!
# The quasi-R-matrix in the PBW monomials

Let `U` be the quantized enveloping algebra of the root lattice datum of a Cartan datum of finite
type, `q` not a root of unity, and `w` a longest word with root vectors `e_r`.  The decreasing
ordered monomials `D_m = e_t ^ (m_t) ⋯ e_1 ^ (m_1)` of a given degree are finite in number, they
are orthogonal for the form on the positive part (`Uq.posForm_prod_rootVectorE_pow`) and they
span the part of that degree of `U⁺`.  Hence the component of weight `ν` of the quasi-R-matrix
in `U ⊗ U` (`Words.quasiR`) is

`Θ_ν = (-1) ^ |ν| ∑ m, (D_m, D_m)⁻¹ σ(D_m) ⊗ σ(ω(D_m))`,

the sum over the exponents `m` of degree `ν`, where `σ` is the anti-involution fixing the `E_i`
and the `F_i` and `ω` the Chevalley involution.

## Main definitions

* `Uq.pbwFiber C w μ`: the finite set of the exponents `m` with `∑ r, m r • γ_r = μ`.
* `Uq.pbwNorm q C w m`: the norm `(D_m, D_m)`.

## Main results

* `CartanDatum.IsReducedWord.finite_setOf_sum_smul_wordRoot_eq`: finitely many monomials of a
  reduced word have a given degree.
* `Uq.quasiR_eq_sum_pbwFiber`: the formula for `Θ_ν`.
-/

open scoped TensorProduct

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} (C : CartanDatum I)

/-- A nonzero element of the root lattice with coefficients `≥ 0` has height at least `1`. -/
theorem one_le_height_of_nonneg {β : I →₀ ℤ} (h0 : 0 ≤ β) (hne : β ≠ 0) : 1 ≤ Uq.height β := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hne
  have h1 : Uq.height β = ∑ j ∈ β.support, β j := by
    simp [Uq.height, Finsupp.sum]
  rw [h1]
  have h2 : β i ≤ ∑ j ∈ β.support, β j :=
    Finset.single_le_sum (f := fun j => β j) (fun j _ => h0 j) (Finsupp.mem_support_iff.mpr hi)
  have h3 : 0 ≤ β i := h0 i
  have h4 : β i ≠ 0 := hi
  omega

/-- For a reduced word, only finitely many families of exponents give a combination of the roots
of the word equal to a given element of the root lattice. -/
theorem IsReducedWord.finite_setOf_sum_smul_wordRoot_eq {w : List I} (hw : C.IsReducedWord w)
    (μ : I →₀ ℤ) : {m : Fin w.length → ℕ | ∑ r, m r • C.wordRoot w r = μ}.Finite := by
  have hpos : ∀ r, 1 ≤ Uq.height (C.wordRoot w r) := fun r =>
    one_le_height_of_nonneg (IsReducedWord.wordRoot_nonneg C hw r) (C.wordRoot_ne_zero w r)
  refine Set.Finite.subset
    (Set.Finite.pi' fun _ : Fin w.length => Set.finite_Iic (Uq.height μ).toNat) ?_
  intro m hm r
  have hm' : ∑ s, m s • C.wordRoot w s = μ := hm
  have h1 : Uq.height μ = ∑ s, (m s : ℤ) * Uq.height (C.wordRoot w s) := by
    rw [← hm', map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_nsmul, nsmul_eq_mul]
  have h2 : (m r : ℤ) * Uq.height (C.wordRoot w r) ≤
      ∑ s, (m s : ℤ) * Uq.height (C.wordRoot w s) :=
    Finset.single_le_sum (f := fun s => (m s : ℤ) * Uq.height (C.wordRoot w s))
      (fun s _ => mul_nonneg (Int.natCast_nonneg _) (le_trans zero_le_one (hpos s)))
      (Finset.mem_univ r)
  have h3 : (m r : ℤ) ≤ (m r : ℤ) * Uq.height (C.wordRoot w r) :=
    le_mul_of_one_le_right (Int.natCast_nonneg _) (hpos r)
  show m r ≤ (Uq.height μ).toNat
  omega

end CartanDatum

namespace Uq

section defs

variable {I : Type*} (C : CartanDatum I)

open Classical in
/-- The finite set of the families of exponents `m` with `∑ r, m r • γ_r = μ`, for the roots
`γ_r` of a word; it is empty if there are infinitely many, which does not happen for a reduced
word. -/
noncomputable def pbwFiber (w : List I) (μ : I →₀ ℤ) : Finset (Fin w.length → ℕ) :=
  if h : {m : Fin w.length → ℕ | ∑ r, m r • C.wordRoot w r = μ}.Finite then h.toFinset else ∅

variable {C}

/-- The exponents in `pbwFiber C w μ`, for a reduced word `w`, are those of degree `μ`. -/
theorem mem_pbwFiber {w : List I} (hw : C.IsReducedWord w) {μ : I →₀ ℤ}
    {m : Fin w.length → ℕ} : m ∈ pbwFiber C w μ ↔ ∑ r, m r • C.wordRoot w r = μ := by
  rw [pbwFiber, dif_pos (hw.finite_setOf_sum_smul_wordRoot_eq C μ), Set.Finite.mem_toFinset]
  exact Iff.rfl

end defs

section norm

variable {I : Type*} {k : Type*} [Field k] (q : kˣ) (C : CartanDatum I)

/-- The norm of the decreasing ordered monomial with exponents `m` in the root vectors of a
reduced word `w`, for the form on the positive part: the product over the positions `r`, with
letter `i` and root `γ`, of `(c_i q ^ (d_i - ∑ d_j γ_j)) ^ (m r) ∏ t < m r, ∑ s ≤ t, q_i ^ (2s)`
(`Uq.posForm_prod_rootVectorE_pow`). -/
noncomputable def pbwNorm (w : List I) (m : Fin w.length → ℕ) : k :=
  ∏ r : Fin w.length,
    ((Words.cst q C (w.get r) *
        ((q ^ ((C.d (w.get r) : ℤ) - C.dHeight (C.wordRoot w r)) : kˣ) : k)) ^ m r *
      ∏ t ∈ Finset.range (m r), ∑ s ∈ Finset.range (t + 1),
        ((q ^ (C.pairing (w.get r) (w.get r) * (s : ℤ)) : kˣ) : k))

end norm

section sigma

variable {I : Type*} {Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] {q : kˣ}
  {C : CartanDatum I} {R : LatticeDatum C Λ}

/-- The reverse evaluation at the `E_i` is the image under `σ` of the evaluation. -/
theorem evalRev_E (x : List I →₀ k) :
    Words.evalRev (E k q R) x = sigma k q R (Words.eval (E k q R) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | single w c =>
    rw [Words.evalRev_single, Words.eval_single, map_smul, sigma_list_prod, List.map_map,
      List.map_reverse]
    congr 3
    exact List.map_congr_left fun i _ => (sigma_E i).symm

/-- The reverse evaluation at the `F_i` is the image under `σ ∘ ω` of the evaluation at the
`E_i`. -/
theorem evalRev_F (x : List I →₀ k) :
    Words.evalRev (F k q R) x =
      sigma k q R (chevalleyHom k q R (Words.eval (E k q R) x)) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | single w c =>
    rw [Words.evalRev_single, Words.eval_single, map_smul, map_smul, map_list_prod,
      sigma_list_prod, List.map_map, List.map_map, List.map_reverse]
    congr 3
    refine List.map_congr_left fun i _ => ?_
    rw [Function.comp_apply, Function.comp_apply, chevalleyHom_E, sigma_F]

end sigma

section nonvanishing

variable {I : Type*} {k : Type*} [Field k] {q : kˣ} {C : CartanDatum I}

/-- If `q` is not a root of unity, the norms of the ordered monomials do not vanish. -/
theorem pbwNorm_ne_zero (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (w : List I)
    (m : Fin w.length → ℕ) : pbwNorm q C w m ≠ 0 := by
  unfold pbwNorm
  refine Finset.prod_ne_zero_iff.mpr fun r _ => mul_ne_zero (pow_ne_zero _ (mul_ne_zero
    (Words.cst_ne_zero hq _) (Units.ne_zero _))) (Finset.prod_ne_zero_iff.mpr fun t _ => ?_)
  exact Words.sum_zpow_pairing_ne_zero hq _ (t + 1) (Nat.succ_ne_zero t)

end nonvanishing

section main

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {q : kˣ}

/-- **The quasi-R-matrix in the PBW monomials.**  In finite type and for `q` not a root of
unity, let `w` be a longest word, with root vectors `e_r` and decreasing ordered monomials
`D_m = e_t ^ (m_t) ⋯ e_1 ^ (m_1)`.  The component of weight `ν` of the quasi-R-matrix of the
tensor square of the quantum group is
`Θ_ν = (-1) ^ |ν| ∑ m, (D_m, D_m)⁻¹ σ(D_m) ⊗ σ(ω(D_m))`, the sum over the exponents `m` of
degree `ν`. -/
theorem quasiR_eq_sum_pbwFiber (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {w : List I} (hw : C.IsLongestWord w) (ν : Multiset I) :
    Words.quasiR q C
        (fun i => E k q (RootDatum.rootLattice C) i ⊗ₜ[k]
          (1 : Uq k q (RootDatum.rootLattice C)))
        (fun i => (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k]
          F k q (RootDatum.rootLattice C) i) ν =
      (-1 : k) ^ ν.card •
        ∑ m ∈ pbwFiber C w (ν.map (RootDatum.rootLattice C).root).sum,
          (pbwNorm q C w m)⁻¹ •
            (sigma k q (RootDatum.rootLattice C)
                (List.ofFn fun r => rootVectorE q C (E k q (RootDatum.rootLattice C))
                  (F k q (RootDatum.rootLattice C))
                  (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
                  (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w r ^
                    m r).reverse.prod ⊗ₜ[k]
              sigma k q (RootDatum.rootLattice C) (chevalleyHom k q (RootDatum.rootLattice C)
                (List.ofFn fun r => rootVectorE q C (E k q (RootDatum.rootLattice C))
                  (F k q (RootDatum.rootLattice C))
                  (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
                  (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w r ^
                    m r).reverse.prod)) := by
  classical
  have hrad : ∀ x ∈ Words.radical q C,
      Words.eval (k := k) (E k q (RootDatum.rootLattice C)) x = 0 :=
    fun _ hx => eval_E_eq_zero_of_mem_radical hC hq hx
  have hker := eval_E_eq_zero_iff hq hrad
  obtain ⟨hgr, -, ⟨-, hspan⟩, -⟩ := linearIndependent_pbwMonomial (k := k) hC hq hw
  -- the decreasing monomials
  set D : (Fin w.length → ℕ) → Uq k q (RootDatum.rootLattice C) := fun m =>
    (List.ofFn fun r => rootVectorE q C (E k q (RootDatum.rootLattice C))
      (F k q (RootDatum.rootLattice C))
      (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
      (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w r ^ m r).reverse.prod
    with hD
  set μ : I →₀ ℤ := (ν.map (RootDatum.rootLattice C).root).sum with hμ
  have hDgr : ∀ m, D m ∈ gradedPart k q (RootDatum.rootLattice C)
      (∑ r, m r • C.wordRoot w r) := by
    intro m
    have h1 := SetLike.list_prod_map_mem_graded (A := gradedPart k q (RootDatum.rootLattice C))
      (List.finRange w.length).reverse (fun r => m r • C.wordRoot w r)
      (fun r => rootVectorE q C (E k q (RootDatum.rootLattice C))
        (F k q (RootDatum.rootLattice C))
        (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i 1))
        (fun i => K k q (RootDatum.rootLattice C) (Finsupp.single i (-1))) w r ^ m r)
      (fun r _ => SetLike.pow_mem_graded (m r) (hgr r).1)
    rwa [List.map_reverse, List.map_reverse, List.sum_reverse, ← List.ofFn_eq_map,
      ← List.ofFn_eq_map, List.sum_ofFn] at h1
  have hDpos : ∀ m, D m ∈ posSub q (RootDatum.rootLattice C) := by
    intro m
    rw [posSub_eq_posPart, ← hspan]
    exact Submodule.subset_span ⟨m, rfl⟩
  -- lifts to the space of words
  have hlift : ∀ m, ∃ b : List I →₀ k, m ∈ pbwFiber C w μ →
      b ∈ Words.wt k ν ∧ Words.eval (E k q (RootDatum.rootLattice C)) b = D m := by
    intro m
    obtain ⟨x, hx⟩ := hDpos m
    refine ⟨Words.comp ν x, fun hm => ⟨Words.comp_mem_wt ν x, ?_⟩⟩
    rw [eval_E_comp, hx, degreeProj_of_mem k q _ (hDgr m),
      if_pos ((mem_pbwFiber hw.1).mp hm)]
  choose b hb using hlift
  have hr₁ : ∀ y ∈ Words.radical q C, Words.evalRev (fun i =>
      E k q (RootDatum.rootLattice C) i ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C))) y = 0 := by
    intro y hy
    rw [Words.evalRev_tmul_one, evalRev_E, hrad y hy, map_zero, TensorProduct.zero_tmul]
  have hr₂ : ∀ x ∈ Words.radical q C, Words.evalRev (fun i =>
      (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] F k q (RootDatum.rootLattice C) i) x = 0 := by
    intro x hx
    rw [Words.evalRev_one_tmul, evalRev_F, hrad x hx, map_zero, map_zero,
      TensorProduct.tmul_zero]
  set e : Fin (pbwFiber C w μ).card ≃ pbwFiber C w μ := (pbwFiber C w μ).equivFin.symm with he
  have horth : ∀ j j' : Fin (pbwFiber C w μ).card,
      Words.form q C (b (e j)) (b (e j')) = if j = j' then pbwNorm q C w (e j) else 0 := by
    intro j j'
    rw [← posForm_eval hker, (hb _ (e j).2).2, (hb _ (e j').2).2]
    refine (posForm_prod_rootVectorE_pow (k := k) hC hq hw.1 (e j : Fin w.length → ℕ)
      (e j')).trans ?_
    by_cases h : j = j'
    · rw [if_pos h, if_pos (by rw [h])]
      rfl
    · rw [if_neg h, if_neg fun h' => h (e.injective (Subtype.ext h'))]
  have hsp : ∀ x ∈ Words.wt k ν, ∃ c : Fin (pbwFiber C w μ).card → k,
      x - ∑ j, c j • b (e j) ∈ Words.radical q C := by
    intro x hx
    have hxpos : Words.eval (E k q (RootDatum.rootLattice C)) x ∈
        Submodule.span k (Set.range D) := by
      rw [hspan, ← posSub_eq_posPart]
      exact LinearMap.mem_range_self _ x
    obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hxpos
    refine ⟨fun j => c (e j), ?_⟩
    rw [← hker, map_sub, sub_eq_zero, map_sum]
    have h1 : Words.eval (E k q (RootDatum.rootLattice C)) x =
        degreeProj k q (RootDatum.rootLattice C) μ
          (Words.eval (E k q (RootDatum.rootLattice C)) x) := by
      rw [degreeProj_of_mem k q _ (eval_E_mem_gradedPart q (RootDatum.rootLattice C) hx),
        if_pos rfl]
    have h2 : ∀ m, degreeProj k q (RootDatum.rootLattice C) μ (c m • D m) =
        if m ∈ pbwFiber C w μ then c m • D m else 0 := by
      intro m
      rw [map_smul, degreeProj_of_mem k q _ (hDgr m)]
      by_cases hm : m ∈ pbwFiber C w μ
      · rw [if_pos hm, if_pos ((mem_pbwFiber hw.1).mp hm)]
      · rw [if_neg hm, if_neg fun h' => hm ((mem_pbwFiber hw.1).mpr h'), smul_zero]
    have h3 : ∑ j, Words.eval (E k q (RootDatum.rootLattice C)) (c (e j) • b (e j)) =
        ∑ m ∈ pbwFiber C w μ, c m • D m := by
      rw [← Finset.sum_coe_sort (pbwFiber C w μ) (fun m => c m • D m), ← Equiv.sum_comp e]
      exact Finset.sum_congr rfl fun j _ => by rw [map_smul, (hb _ (e j).2).2]
    rw [h1, ← hc, Finsupp.sum, map_sum, Finset.sum_congr rfl fun m _ => h2 m,
      Finset.sum_ite_mem, h3]
    refine Finset.sum_subset Finset.inter_subset_right fun m hm hm' => ?_
    have h0 : c m = 0 := by
      by_contra h0
      exact hm' (Finset.mem_inter.mpr ⟨Finsupp.mem_support_iff.mpr h0, hm⟩)
    rw [h0, zero_smul]
  rw [Words.quasiR_eq_of_orthogonal hr₁ hr₂ (fun j => (hb _ (e j).2).1)
    (fun j => pbwNorm_ne_zero hq w _) horth hsp]
  congr 1
  rw [← Finset.sum_coe_sort (pbwFiber C w μ), ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Words.evalRev_tmul_one, Words.evalRev_one_tmul, evalRev_E, evalRev_F, (hb _ (e j).2).2,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end main

end Uq

end QuantumGroup
