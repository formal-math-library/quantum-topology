import Canon.Lemmas.Subfactor.AmplifiedInclusion
import Canon.Lemmas.Subfactor.GradedInclusionDual

/-!
# A simple ring in the matrices over it: bimodules with the matrices on the left

Let `M` be a complex algebra with matrix units `E i j`, indexed by a finite type `ι`, and let the
subalgebra `N` be the set of the elements of `M` that commute with all of them, so that `M` is
the algebra of `ι × ι` matrices over `N`. Suppose that `N` is a simple ring. This file describes
the irreducible `M`-`M` and `M`-`N` sub-bimodules of the tensor powers `M ⊗_N ⋯ ⊗_N M`:

* `M` is an irreducible `M`-`M` bimodule, and every irreducible `M`-`M` sub-bimodule is
  isomorphic to it;
* every irreducible `M`-`N` sub-bimodule is isomorphic to the left ideal `M E i₀ i₀`, which is
  irreducible;
* when the centre of `N` consists of the scalars, the maps of `M`-`N` bimodules from `M` to
  `M E i₀ i₀` form a space of dimension `card ι`.

For the `M`-`M` bimodules the proof uses the elements `∑ i, E i j ⊗ E l i` of `M ⊗_N M`: they
commute with `M` and generate `M ⊗_N M` as a bimodule, so that `M ⊗_N M` is a sum of images of
`M`.

## Main results

* `Subfactor.exists_linearEquiv_of_isSimpleModule_top_left`: the irreducible `M`-`N`
  sub-bimodules of the tensor powers, for a finite family of units that normalise `N`.
* `Subfactor.isSimpleModule_span_top_top_mk_one_of_matrixUnits`,
  `Subfactor.nonempty_linearEquiv_span_top_top_mk_one_of_matrixUnits`,
  `Subfactor.nonempty_linearEquiv_span_top_left_incl_matrixUnit_of_isSimpleModule`,
  `Subfactor.finrank_linearMap_span_top_left_incl_matrixUnit`: the case of matrix units.
-/

namespace Subfactor

open scoped TensorProduct
open MulOpposite TensorPowerSucc

universe u

section MatrixUnits

variable {M : Type u} [Ring M] {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → ι → M}

/-- The coefficients of a combination of matrix units with coefficients that commute with
them. -/
theorem sum_matrixUnit_mul_sum_sum_mul
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1)
    (a : ι → ι → M) (ha : ∀ i j k l, E i j * a k l = a k l * E i j) (i j : ι) :
    ∑ k, E k i * (∑ i', ∑ j', a i' j' * E i' j') * E j k = a i j := by
  have h1 : ∀ k ∈ Finset.univ, E k i * (∑ i', ∑ j', a i' j' * E i' j') * E j k =
      a i j * E k k := by
    intro k _
    rw [Finset.mul_sum, Finset.sum_mul]
    have h2 : ∀ i' ∈ Finset.univ, E k i * (∑ j', a i' j' * E i' j') * E j k =
        if i' = i then a i j * E k k else 0 := by
      intro i' _
      rw [Finset.mul_sum, Finset.sum_mul]
      have h3 : ∀ j' ∈ Finset.univ, E k i * (a i' j' * E i' j') * E j k =
          if j' = j then (if i' = i then a i j * E k k else 0) else 0 := by
        intro j' _
        rw [← mul_assoc, ha, mul_assoc, mul_assoc, hmul i' j' j k]
        by_cases hj : j' = j
        · subst hj
          rw [if_pos rfl, if_pos rfl, hmul]
          by_cases hi : i' = i
          · subst hi
            rw [if_pos rfl, if_pos rfl]
          · rw [if_neg (fun h => hi h.symm), if_neg hi, mul_zero]
        · rw [if_neg hj, if_neg hj, mul_zero, mul_zero]
      rw [Finset.sum_congr rfl h3, Finset.sum_ite_eq' Finset.univ j, if_pos (Finset.mem_univ _)]
    rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ _)]
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hsum, mul_one]

/-- The product of a combination of matrix units with `E i i`. -/
theorem sum_sum_mul_matrixUnit (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0)
    (a : ι → ι → M) (i : ι) :
    (∑ k, ∑ l, a k l * E k l) * E i i = ∑ k, a k i * E k i := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_mul]
  have h : ∀ l ∈ Finset.univ, a k l * E k l * E i i = if l = i then a k i * E k i else 0 := by
    intro l _
    rw [mul_assoc, hmul]
    by_cases hl : l = i
    · subst hl
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg hl, if_neg hl, mul_zero]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq' Finset.univ i, if_pos (Finset.mem_univ _)]

end MatrixUnits

variable {M : Type u} [Ring M] [Algebra ℂ M] {N : Subalgebra ℂ M}

/-- Let `w` be a finite family of units of `M` that normalise `N`, such that every element of
`M` is a combination of them with coefficients in `N`, and suppose that the `M`-`N` bimodule `M`
is the sum of irreducible sub-bimodules `Y i`. Then every irreducible `M`-`N` sub-bimodule of a
tensor power `M ⊗_N ⋯ ⊗_N M` is isomorphic to some `Y i`. -/
theorem exists_linearEquiv_of_isSimpleModule_top_left {κ : Type*} [Fintype κ] (w : κ → Mˣ)
    (hw : ∀ q, ∀ n ∈ N, (↑(w q) : M) * n * ↑(w q)⁻¹ ∈ N)
    (hw' : ∀ q, ∀ n ∈ N, (↑(w q)⁻¹ : M) * n * ↑(w q) ∈ N)
    (hdec : ∀ m : M, ∃ a : κ → M, (∀ q, a q ∈ N) ∧ m = ∑ q, a q * ↑(w q)) {ι : Type*}
    (Y : ι → Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N 0))
    (hY : ∀ i, IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (Y i))
    (hsup : ⨆ i, Y i = ⊤) {k : ℕ}
    (S : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k))
    (hS : IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) S) :
    ∃ i, Nonempty (S ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ] Y i) := by
  classical
  have hex : ∀ s : Fin (k + 1) → κ,
      ∃ f : TensorPowerSucc N 0 →ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ] TensorPowerSucc N k,
        TensorPowerSucc.mk N k (FreePower.tprod k fun i => (↑(w (s i)) : M)) ∈
          LinearMap.range f := by
    intro s
    obtain ⟨p, hp, -, h⟩ := exists_unit_smul_mk_tprod_units (N := N) k (fun i => w (s i))
      (fun i => hw (s i)) (fun i => hw' (s i))
    exact exists_linearMap_mem_range_of_smul_eq _ p hp h
  choose f hf using hex
  have hg : ⨆ i : (Fin (k + 1) → κ) × ι, Submodule.map (f i.1) (Y i.2) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    refine TensorPowerSucc.induction_unitFamily w hw hdec x (fun s a ha => ?_)
      (Submodule.zero_mem _) (fun x y hx hy => Submodule.add_mem _ hx hy)
    have h1 : LinearMap.range (f s) ≤
        ⨆ i : (Fin (k + 1) → κ) × ι, Submodule.map (f i.1) (Y i.2) := by
      rw [LinearMap.range_eq_map, ← hsup, Submodule.map_iSup]
      exact iSup_le fun i => le_iSup_of_le (s, i) le_rfl
    exact tmul_smul_mem N ⊤ N _ Algebra.mem_top N.one_mem (h1 (hf s))
  obtain ⟨i, hi⟩ := exists_linearEquiv_of_iSup_map_eq_top
    (fun i : (Fin (k + 1) → κ) × ι => Y i.2) (fun i => hY i.2) (fun i => f i.1) hg S hS
  exact ⟨i.2, hi⟩

/-- The `M`-`N` sub-bimodule of `M` generated by an element `e` that commutes with `N` is the
left ideal `M e`. -/
theorem mem_span_top_left_incl_iff (e : M) (he : ∀ n ∈ N, e * n = n * e)
    (x : TensorPowerSucc N 0) :
    x ∈ Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) {incl N 0 e} ↔
      ∃ m : M, x = incl N 0 (m * e) := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      exact ⟨1, by rw [hx, one_mul]⟩
    | zero => exact ⟨0, by rw [zero_mul, map_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, by rw [add_mul, map_add]⟩
    | smul c x _ hx =>
      obtain ⟨a, rfl⟩ := hx
      induction c using TensorProduct.induction_on with
      | zero =>
        refine ⟨0, ?_⟩
        rw [zero_mul, map_zero]
        exact zero_smul (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (incl N 0 (a * e))
      | tmul p q =>
        refine ⟨((p : (⊤ : Subalgebra ℂ M)) : M) * a * ((unop q : N) : M), ?_⟩
        have e' : ((p : (⊤ : Subalgebra ℂ M)) : M) * a * ((unop q : N) : M) * e =
            ((p : (⊤ : Subalgebra ℂ M)) : M) * (a * e) * ((unop q : N) : M) := by
          rw [mul_assoc, ← he _ (unop q).2, ← mul_assoc, ← mul_assoc]
        rw [e', incl_zero_mul_mul]
        rfl
      | add c d hc hd =>
        obtain ⟨a₁, e₁⟩ := hc
        obtain ⟨a₂, e₂⟩ := hd
        exact ⟨a₁ + a₂, by rw [add_smul, e₁, e₂, add_mul, map_add]⟩
  · rintro ⟨m, rfl⟩
    have h := tmul_smul_mem N ⊤ N
      (Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) {incl N 0 e})
      (Algebra.mem_top (x := m)) N.one_mem (Submodule.subset_span rfl)
    rwa [← incl_zero_mul_mul, mul_one] at h

section AmplifiedDual

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → ι → M}

/-- Let `N` be a simple ring and `E` matrix units of `M` that commute with `N`, such that every
element of `M` is a combination of the `E i j` with coefficients in `N`. Then the left ideal
`M E i i` is an irreducible `M`-`N` bimodule. -/
theorem isSimpleModule_span_top_left_incl_matrixUnit (hN : IsSimpleRing N)
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1)
    (hcomm : ∀ i j, ∀ n ∈ N, E i j * n = n * E i j)
    (hdec : ∀ m : M, ∃ a : ι → ι → M, (∀ i j, a i j ∈ N) ∧ m = ∑ i, ∑ j, a i j * E i j)
    (i : ι) :
    IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ)
      ↥(Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) {incl N 0 (E i i)}) := by
  have := hN
  have hnt : Nontrivial M :=
    Function.Injective.nontrivial (f := (Subtype.val : N → M)) Subtype.val_injective
  rw [isSimpleModule_iff_isAtom]
  constructor
  · intro h
    have h1 : incl N 0 (E i i) ∈
        (⊥ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N 0)) := by
      rw [← h]
      exact Submodule.subset_span rfl
    rw [Submodule.mem_bot, ← map_zero (incl N 0)] at h1
    exact matrixUnit_ne_zero hmul hsum i i (incl_zero_injective h1)
  · intro S' hlt
    by_contra hne
    obtain ⟨x, hxS, hx0⟩ := (Submodule.ne_bot_iff S').1 hne
    obtain ⟨m, rfl⟩ := (mem_span_top_left_incl_iff (E i i) (hcomm i i) x).1 (hlt.le hxS)
    obtain ⟨a, ha, hm⟩ := hdec m
    have key : m * E i i = ∑ l, a l i * E l i := by
      rw [hm]
      exact sum_sum_mul_matrixUnit hmul a i
    have hex : ∃ l, a l i ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx0
      rw [key, Finset.sum_eq_zero (fun l _ => by rw [hall l, zero_mul]), map_zero]
    obtain ⟨l, hl⟩ := hex
    have h1 : incl N 0 (a l i * E i i) ∈ S' := by
      have h := tmul_smul_mem N ⊤ N S' (Algebra.mem_top (x := E i l)) N.one_mem hxS
      rw [← incl_zero_mul_mul, mul_one, key, Finset.mul_sum] at h
      have h2 : ∀ l' ∈ Finset.univ, E i l * (a l' i * E l' i) =
          if l' = l then a l i * E i i else 0 := by
        intro l' _
        rw [← mul_assoc, hcomm i l _ (ha l' i), mul_assoc, hmul]
        by_cases hl' : l' = l
        · subst hl'
          rw [if_pos rfl, if_pos rfl]
        · rw [if_neg (fun h => hl' h.symm), if_neg hl', mul_zero]
      rwa [Finset.sum_congr rfl h2, Finset.sum_ite_eq' Finset.univ l,
        if_pos (Finset.mem_univ _)] at h
    have h3 := incl_mem_of_incl_mul_mem hN le_top S' (E i i)
      (fun n hn => ⟨n, hn, (hcomm i i n hn).symm⟩) (ha l i) hl h1
    exact hlt.not_ge (Submodule.span_le.2 (Set.singleton_subset_iff.2 h3))

omit [DecidableEq ι] in
/-- For matrix units `E` of `M` that commute with `N`, the `M`-`N` bimodule `M` is the sum of the
left ideals `M E i i`. -/
theorem iSup_span_top_left_incl_matrixUnit (hsum : ∑ i, E i i = 1)
    (hcomm : ∀ i j, ∀ n ∈ N, E i j * n = n * E i j) :
    ⨆ i, Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) {incl N 0 (E i i)} = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨m, rfl⟩ := incl_zero_surjective (N := N) x
  have h : m = ∑ i, m * E i i := by rw [← Finset.mul_sum, hsum, mul_one]
  rw [h, map_sum]
  exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i
    ((mem_span_top_left_incl_iff (E i i) (hcomm i i) _).2 ⟨m, rfl⟩)

/-- Let `N` be a simple ring and `E` matrix units of `M` that commute with `N`, such that every
element of `M` is a combination of the `E i j` with coefficients in `N`. Then the left ideals
`M E i i` and `M E j j` are isomorphic `M`-`N` bimodules, by right multiplication by `E i j`. -/
theorem nonempty_linearEquiv_span_top_left_incl_matrixUnit (hN : IsSimpleRing N)
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1)
    (hcomm : ∀ i j, ∀ n ∈ N, E i j * n = n * E i j)
    (hdec : ∀ m : M, ∃ a : ι → ι → M, (∀ i j, a i j ∈ N) ∧ m = ∑ i, ∑ j, a i j * E i j)
    (i j : ι) :
    Nonempty (↥(Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) {incl N 0 (E i i)})
      ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ]
      ↥(Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) {incl N 0 (E j j)})) := by
  have := hN
  have hnt : Nontrivial M :=
    Function.Injective.nontrivial (f := (Subtype.val : N → M)) Subtype.val_injective
  have hi := isSimpleModule_span_top_left_incl_matrixUnit hN hmul hsum hcomm hdec i
  have hj := isSimpleModule_span_top_left_incl_matrixUnit hN hmul hsum hcomm hdec j
  have ht : ∀ p ∈ (⊤ : Subalgebra ℂ M), ∀ q ∈ N, ((1 : M) ⊗ₜ[ℂ] op (E i j)) * (p ⊗ₜ[ℂ] op q) =
      (p ⊗ₜ[ℂ] op q) * ((1 : M) ⊗ₜ[ℂ] op (E i j)) := fun p _ q hq => by
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      ← op_mul, ← op_mul, hcomm i j q hq, one_mul, mul_one]
  have hg : ∀ x ∈ Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) {incl N 0 (E i i)},
      smulOfComm (N := N) ⊤ N 0 ((1 : M) ⊗ₜ[ℂ] op (E i j)) ht x ∈
        Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) {incl N 0 (E j j)} := by
    intro x hx
    obtain ⟨m, rfl⟩ := (mem_span_top_left_incl_iff (E i i) (hcomm i i) x).1 hx
    refine (mem_span_top_left_incl_iff (E j j) (hcomm j j) _).2 ⟨m * E i j, ?_⟩
    rw [smulOfComm_apply, ← incl_zero_mul_mul, one_mul, mul_assoc, mul_assoc, hmul,
      if_pos rfl, hmul, if_pos rfl]
  refine nonempty_linearEquiv_of_map_ne_zero hi hj
    (smulOfComm (N := N) ⊤ N 0 ((1 : M) ⊗ₜ[ℂ] op (E i j)) ht) hg
    ⟨incl N 0 (E i i), Submodule.subset_span rfl, fun h => ?_⟩
  rw [smulOfComm_apply, ← incl_zero_mul_mul, one_mul, hmul, if_pos rfl,
    ← map_zero (incl N 0)] at h
  exact matrixUnit_ne_zero hmul hsum i j (incl_zero_injective h)

/-- Let `N` be a simple ring and `E` matrix units of `M` that commute with `N`, such that every
element of `M` is a combination of the `E i j` with coefficients in `N`. Then every irreducible
`M`-`N` sub-bimodule of a tensor power `M ⊗_N ⋯ ⊗_N M` is isomorphic to the left ideal
`M E i₀ i₀`, for any index `i₀`. -/
theorem nonempty_linearEquiv_span_top_left_incl_matrixUnit_of_isSimpleModule
    (hN : IsSimpleRing N)
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1)
    (hcomm : ∀ i j, ∀ n ∈ N, E i j * n = n * E i j)
    (hdec : ∀ m : M, ∃ a : ι → ι → M, (∀ i j, a i j ∈ N) ∧ m = ∑ i, ∑ j, a i j * E i j)
    (i₀ : ι) {k : ℕ}
    (S : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N k))
    (hS : IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) S) :
    Nonempty (S ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ]
      ↥(Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) {incl N 0 (E i₀ i₀)})) := by
  obtain ⟨w, hwc, hwdec⟩ := exists_units_of_matrixUnits hmul hsum N hcomm hdec
  have hw₁ : ∀ q, ∀ n ∈ N, (↑(w q) : M) * n * ↑(w q)⁻¹ ∈ N := fun q n hn => by
    rw [hwc q n hn, mul_assoc, Units.mul_inv, mul_one]
    exact hn
  have hw₂ : ∀ q, ∀ n ∈ N, (↑(w q)⁻¹ : M) * n * ↑(w q) ∈ N := fun q n hn => by
    rw [mul_assoc, ← hwc q n hn, Units.inv_mul_cancel_left]
    exact hn
  obtain ⟨i, ⟨e⟩⟩ := exists_linearEquiv_of_isSimpleModule_top_left w hw₁ hw₂ hwdec
    (fun i => Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) {incl N 0 (E i i)})
    (fun i => isSimpleModule_span_top_left_incl_matrixUnit hN hmul hsum hcomm hdec i)
    (iSup_span_top_left_incl_matrixUnit hsum hcomm) S hS
  obtain ⟨e'⟩ := nonempty_linearEquiv_span_top_left_incl_matrixUnit hN hmul hsum hcomm hdec i i₀
  exact ⟨e.trans e'⟩

/-- Let `N` be a simple ring and `E` matrix units of `M` that commute with `N`, such that every
element of `M` is a combination of the `E i j` with coefficients in `N`. Then `M` is an
irreducible `M`-`M` bimodule. -/
theorem isSimpleModule_span_top_top_mk_one_of_matrixUnits (hN : IsSimpleRing N)
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1)
    (hcomm : ∀ i j, ∀ n ∈ N, E i j * n = n * E i j)
    (hdec : ∀ m : M, ∃ a : ι → ι → M, (∀ i j, a i j ∈ N) ∧ m = ∑ i, ∑ j, a i j * E i j) :
    IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
      ↥(Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
        {TensorPowerSucc.mk N 0 1}) := by
  have := hN
  have hnt : Nontrivial M :=
    Function.Injective.nontrivial (f := (Subtype.val : N → M)) Subtype.val_injective
  rw [isSimpleModule_iff_isAtom]
  constructor
  · intro h
    have h1 : incl N 0 (1 : M) ∈ (⊥ : Submodule
        (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPowerSucc N 0)) := by
      rw [← h, incl_one]
      exact Submodule.subset_span rfl
    rw [Submodule.mem_bot, ← map_zero (incl N 0)] at h1
    exact one_ne_zero (incl_zero_injective h1)
  · intro S' hlt
    by_contra hne
    obtain ⟨x, hxS, hx0⟩ := (Submodule.ne_bot_iff S').1 hne
    obtain ⟨m, rfl⟩ := incl_zero_surjective (N := N) x
    obtain ⟨a, ha, hm⟩ := hdec m
    have hex : ∃ i j, a i j ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hx0
      rw [hm, Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
        rw [hall i j, zero_mul], map_zero]
    obtain ⟨i, j, hij⟩ := hex
    have h1 : incl N 0 (a i j * 1) ∈ S' := by
      rw [mul_one, ← sum_matrixUnit_mul_sum_sum_mul hmul hsum a
        (fun i j k l => hcomm i j _ (ha k l)) i j, ← hm, map_sum]
      exact S'.sum_mem fun k _ => incl_mul_mul_mem S' hxS Algebra.mem_top Algebra.mem_top
    have h2 := incl_mem_of_incl_mul_mem hN le_top S' 1
      (fun n _ => ⟨n, Algebra.mem_top, by rw [mul_one, one_mul]⟩) (ha i j) hij h1
    rw [incl_one] at h2
    exact hlt.not_ge (Submodule.span_le.2 (Set.singleton_subset_iff.2 h2))

/-- Let `E` be matrix units of `M` that commute with `N`, such that every element of `M` is a
combination of the `E i j` with coefficients in `N`. Then the element `∑ i, E i j ⊗ E l i` of
`M ⊗_N M` commutes with `M`. -/
theorem tmul_one_smul_sum_matrixUnit_smul_mk_one
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0)
    (hcomm : ∀ i j, ∀ n ∈ N, E i j * n = n * E i j)
    (hdec : ∀ m : M, ∃ a : ι → ι → M, (∀ i j, a i j ∈ N) ∧ m = ∑ i, ∑ j, a i j * E i j)
    (j l : ι) (m : M) :
    (m ⊗ₜ[ℂ] op (1 : M)) • (∑ i, E i j ⊗ₜ[ℂ] op (E l i)) • TensorPowerSucc.mk N 1 1 =
      ((1 : M) ⊗ₜ[ℂ] op m) • (∑ i, E i j ⊗ₜ[ℂ] op (E l i)) • TensorPowerSucc.mk N 1 1 := by
  have key : ∀ (a b : ι), ∀ n ∈ N,
      ((n * E a b) ⊗ₜ[ℂ] op (1 : M)) • (∑ i, E i j ⊗ₜ[ℂ] op (E l i)) • TensorPowerSucc.mk N 1 1 =
        ((1 : M) ⊗ₜ[ℂ] op (n * E a b)) • (∑ i, E i j ⊗ₜ[ℂ] op (E l i)) •
          TensorPowerSucc.mk N 1 1 := by
    intro a b n hn
    have e1 : ((n * E a b) ⊗ₜ[ℂ] op (1 : M)) * ∑ i, E i j ⊗ₜ[ℂ] op (E l i) =
        (E a j ⊗ₜ[ℂ] op (E l b)) * (n ⊗ₜ[ℂ] op (1 : M)) := by
      rw [Finset.mul_sum]
      have h : ∀ i ∈ Finset.univ, ((n * E a b) ⊗ₜ[ℂ] op (1 : M)) * (E i j ⊗ₜ[ℂ] op (E l i)) =
          if i = b then (E a j ⊗ₜ[ℂ] op (E l b)) * (n ⊗ₜ[ℂ] op (1 : M)) else 0 := by
        intro i _
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, ← op_mul,
          ← op_mul, mul_one, one_mul, mul_assoc, hmul, hcomm a j n hn]
        by_cases hi : i = b
        · subst hi
          rw [if_pos rfl, if_pos rfl]
        · rw [if_neg (fun h => hi h.symm), if_neg hi, mul_zero, TensorProduct.zero_tmul]
      rw [Finset.sum_congr rfl h, Finset.sum_ite_eq' Finset.univ b, if_pos (Finset.mem_univ _)]
    have e2 : ((1 : M) ⊗ₜ[ℂ] op (n * E a b)) * ∑ i, E i j ⊗ₜ[ℂ] op (E l i) =
        (E a j ⊗ₜ[ℂ] op (E l b)) * ((1 : M) ⊗ₜ[ℂ] op n) := by
      rw [Finset.mul_sum]
      have h : ∀ i ∈ Finset.univ, ((1 : M) ⊗ₜ[ℂ] op (n * E a b)) * (E i j ⊗ₜ[ℂ] op (E l i)) =
          if i = a then (E a j ⊗ₜ[ℂ] op (E l b)) * ((1 : M) ⊗ₜ[ℂ] op n) else 0 := by
        intro i _
        rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, ← op_mul,
          ← op_mul, mul_one, one_mul, ← mul_assoc, hcomm l i n hn, mul_assoc, hmul]
        by_cases hi : i = a
        · subst hi
          rw [if_pos rfl, if_pos rfl]
        · rw [if_neg hi, if_neg hi, mul_zero, op_zero, TensorProduct.tmul_zero]
      rw [Finset.sum_congr rfl h, Finset.sum_ite_eq' Finset.univ a, if_pos (Finset.mem_univ _)]
    rw [smul_smul, smul_smul, e1, e2, mul_smul, mul_smul, tmul_one_smul_mk_one hn]
  obtain ⟨a, ha, hm⟩ := hdec m
  generalize (∑ i, E i j ⊗ₜ[ℂ] op (E l i)) • TensorPowerSucc.mk N 1 1 = z at key ⊢
  rw [hm]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, Finset.op_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun b' _ => key a' b' _ (ha a' b')

/-- For matrix units `E`, the element `1 ⊗ 1` of `M ⊗_N M` is the sum of the elements
`E a l (∑ i, E i a ⊗ E l i)`. -/
theorem sum_sum_tmul_one_smul_sum_matrixUnit_smul_mk_one
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1) :
    ∑ a, ∑ l, (E a l ⊗ₜ[ℂ] op (1 : M)) • (∑ i, E i a ⊗ₜ[ℂ] op (E l i)) •
      TensorPowerSucc.mk N 1 1 = TensorPowerSucc.mk N 1 1 := by
  have h1 : ∀ a l, (E a l ⊗ₜ[ℂ] op (1 : M)) * ∑ i, E i a ⊗ₜ[ℂ] op (E l i) =
      E a a ⊗ₜ[ℂ] op (E l l) := by
    intro a l
    rw [Finset.mul_sum]
    have h : ∀ i ∈ Finset.univ, (E a l ⊗ₜ[ℂ] op (1 : M)) * (E i a ⊗ₜ[ℂ] op (E l i)) =
        if i = l then E a a ⊗ₜ[ℂ] op (E l l) else 0 := by
      intro i _
      rw [Algebra.TensorProduct.tmul_mul_tmul, ← op_mul, mul_one, hmul]
      by_cases hi : i = l
      · subst hi
        rw [if_pos rfl, if_pos rfl]
      · rw [if_neg (fun h => hi h.symm), if_neg hi, TensorProduct.zero_tmul]
    rw [Finset.sum_congr rfl h, Finset.sum_ite_eq' Finset.univ l, if_pos (Finset.mem_univ _)]
  simp_rw [smul_smul, h1, ← Finset.sum_smul, ← TensorProduct.tmul_sum, ← Finset.op_sum, hsum,
    ← TensorProduct.sum_tmul, hsum]
  rw [op_one, ← Algebra.TensorProduct.one_def, one_smul]

/-- Let `N` be a simple ring and `E` matrix units of `M` that commute with `N`, such that every
element of `M` is a combination of the `E i j` with coefficients in `N`. Then every irreducible
`M`-`M` sub-bimodule of a tensor power `M ⊗_N ⋯ ⊗_N M` is isomorphic to `M`. -/
theorem nonempty_linearEquiv_span_top_top_mk_one_of_matrixUnits (hN : IsSimpleRing N)
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1)
    (hcomm : ∀ i j, ∀ n ∈ N, E i j * n = n * E i j)
    (hdec : ∀ m : M, ∃ a : ι → ι → M, (∀ i j, a i j ∈ N) ∧ m = ∑ i, ∑ j, a i j * E i j)
    {k : ℕ}
    (S : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) (TensorPowerSucc N k))
    (hS : IsSimpleModule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ) S) :
    Nonempty (S ≃ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ]
      ↥(Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
        {TensorPowerSucc.mk N 0 1})) := by
  classical
  obtain ⟨w, hwc, hwdec⟩ := exists_units_of_matrixUnits hmul hsum N hcomm hdec
  have hw₁ : ∀ q, ∀ n ∈ N, (↑(w q) : M) * n * ↑(w q)⁻¹ ∈ N := fun q n hn => by
    rw [hwc q n hn, mul_assoc, Units.mul_inv, mul_one]
    exact hn
  have hw₂ : ∀ q, ∀ n ∈ N, (↑(w q)⁻¹ : M) * n * ↑(w q) ∈ N := fun q n hn => by
    rw [mul_assoc, ← hwc q n hn, Units.inv_mul_cancel_left]
    exact hn
  -- maps of bimodules from `M` to `M ⊗_N M`, one for each central element
  have hexg : ∀ jl : ι × ι, ∃ g : TensorPowerSucc N 0 →ₗ[
      ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ] TensorPowerSucc N 1,
      ∀ x, g x = (zeroEquiv N x ⊗ₜ[ℂ] op (1 : M)) •
        (∑ i, E i jl.1 ⊗ₜ[ℂ] op (E jl.2 i)) • TensorPowerSucc.mk N 1 1 := fun jl =>
    exists_linearMap_apply_eq_smul (P := ⊤) (Q := ⊤) _ fun m _ =>
      tmul_one_smul_sum_matrixUnit_smul_mk_one hmul hcomm hdec jl.1 jl.2 m
  choose g hg using hexg
  have hone : ∀ x : TensorPowerSucc N 1, x ∈ ⨆ jl : ι × ι, Submodule.map (g jl)
      (Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
        {TensorPowerSucc.mk N 0 1}) := by
    have h0 : TensorPowerSucc.mk N 1 1 ∈ ⨆ jl : ι × ι, Submodule.map (g jl)
        (Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
          {TensorPowerSucc.mk N 0 1}) := by
      rw [← sum_sum_tmul_one_smul_sum_matrixUnit_smul_mk_one (N := N) hmul hsum]
      refine Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun l _ => ?_
      refine tmul_smul_mem N ⊤ ⊤ _ Algebra.mem_top Algebra.mem_top
        (Submodule.mem_iSup_of_mem (a, l) ⟨TensorPowerSucc.mk N 0 1, Submodule.subset_span rfl, ?_⟩)
      rw [hg, zeroEquiv_mk_one, op_one, ← Algebra.TensorProduct.one_def, one_smul]
    intro x
    induction x using TensorPowerSucc.induction_one with
    | tmul a b => exact tmul_smul_mem N ⊤ ⊤ _ Algebra.mem_top Algebra.mem_top h0
    | add x y hx hy => exact Submodule.add_mem _ hx hy
  have htop : ⨆ jl : ι × ι, Submodule.map (g jl)
      (Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
        {TensorPowerSucc.mk N 0 1}) = ⊤ := eq_top_iff.2 fun x _ => hone x
  have hex : ∀ s : Fin (k + 1) → (ι × ι × Bool),
      ∃ f : TensorPowerSucc N 1 →ₗ[M ⊗[ℂ] Mᵐᵒᵖ] TensorPowerSucc N k,
        TensorPowerSucc.mk N k (FreePower.tprod k fun i => (↑(w (s i)) : M)) ∈
          LinearMap.range f := by
    intro s
    obtain ⟨p, -, -, h⟩ := exists_unit_smul_mk_tprod_units (N := N) k (fun i => w (s i))
      (fun i => hw₁ (s i)) (fun i => hw₂ (s i))
    exact exists_linearMap_one_mem_range_of_smul_eq _ p h
  choose f hf using hex
  have hsup : ⨆ i : (Fin (k + 1) → (ι × ι × Bool)) × ι × ι,
      Submodule.map ((restrictEnv N ⊤ ⊤ (f i.1)).comp (g i.2))
        (Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
          {TensorPowerSucc.mk N 0 1}) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    refine TensorPowerSucc.induction_unitFamily w hw₁ hwdec x (fun s a ha => ?_)
      (Submodule.zero_mem _) (fun x y hx hy => Submodule.add_mem _ hx hy)
    have h1 : LinearMap.range (restrictEnv N ⊤ ⊤ (f s)) ≤
        ⨆ i : (Fin (k + 1) → (ι × ι × Bool)) × ι × ι,
          Submodule.map ((restrictEnv N ⊤ ⊤ (f i.1)).comp (g i.2))
            (Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
              {TensorPowerSucc.mk N 0 1}) := by
      rw [LinearMap.range_eq_map, ← htop, Submodule.map_iSup]
      refine iSup_le fun jl => le_iSup_of_le (s, jl) ?_
      rw [Submodule.map_comp]
    obtain ⟨y, hy⟩ := hf s
    exact tmul_smul_mem N ⊤ ⊤ _ Algebra.mem_top Algebra.mem_top (h1 ⟨y, hy⟩)
  obtain ⟨i, hi⟩ := exists_linearEquiv_of_iSup_map_eq_top
    (fun _ : (Fin (k + 1) → (ι × ι × Bool)) × ι × ι =>
      Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
        {TensorPowerSucc.mk N 0 1})
    (fun _ => isSimpleModule_span_top_top_mk_one_of_matrixUnits hN hmul hsum hcomm hdec)
    (fun i => (restrictEnv N ⊤ ⊤ (f i.1)).comp (g i.2)) hsup S hS
  exact hi

/-- Let `E` be matrix units of `M` such that `N` is the set of the elements of `M` that commute
with all of them, and suppose that the centre of `N` consists of the scalars. Then every
endomorphism of the `M`-`N` bimodule `M E i₀ i₀` is a scalar. -/
theorem exists_eq_smul_id_of_span_top_left_incl_matrixUnit
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0)
    (hcomm : ∀ i j, ∀ n ∈ N, E i j * n = n * E i j)
    (hmem : ∀ m : M, (∀ i j, E i j * m = m * E i j) → m ∈ N)
    (hcentre : ∀ z ∈ N, (∀ n ∈ N, z * n = n * z) → ∃ c : ℂ, z = c • (1 : M)) (i₀ : ι)
    (g : ↥(Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) {incl N 0 (E i₀ i₀)}) →ₗ[
      ↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ]
      ↥(Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) {incl N 0 (E i₀ i₀)})) :
    ∃ c : ℂ, g = c • LinearMap.id := by
  have he₀ : incl N 0 (E i₀ i₀) ∈
      Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) {incl N 0 (E i₀ i₀)} :=
    Submodule.subset_span rfl
  obtain ⟨m₀, hm₀⟩ := (mem_span_top_left_incl_iff (E i₀ i₀) (hcomm i₀ i₀) _).1
    (g ⟨incl N 0 (E i₀ i₀), he₀⟩).2
  have key : ∀ (p q : M) (hq : q ∈ N)
      (y : ↥(Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) {incl N 0 (E i₀ i₀)})),
      (y : TensorPowerSucc N 0) = incl N 0 (p * E i₀ i₀ * q) →
        ((g y : ↥(Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) {incl N 0 (E i₀ i₀)})) :
          TensorPowerSucc N 0) = incl N 0 (p * (m₀ * E i₀ i₀) * q) := by
    intro p q hq y hy
    have e : y = ((⟨p, Algebra.mem_top⟩ : (⊤ : Subalgebra ℂ M)) ⊗ₜ[ℂ] op (⟨q, hq⟩ : N)) •
        (⟨incl N 0 (E i₀ i₀), he₀⟩ : ↥(Submodule.span
          (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) {incl N 0 (E i₀ i₀)})) := by
      apply Subtype.ext
      rw [hy, incl_zero_mul_mul]
      rfl
    rw [e, map_smul, Submodule.coe_smul, hm₀, incl_zero_mul_mul]
    rfl
  have hEE : E i₀ i₀ * E i₀ i₀ = E i₀ i₀ := by rw [hmul, if_pos rfl]
  -- the value `c` of `g` at `E i₀ i₀` lies in the corner and commutes with `N`
  have hc1 : E i₀ i₀ * (m₀ * E i₀ i₀) = m₀ * E i₀ i₀ := by
    have h1 := key (E i₀ i₀) 1 N.one_mem ⟨incl N 0 (E i₀ i₀), he₀⟩ (by rw [hEE, mul_one])
    rw [hm₀, mul_one] at h1
    exact (incl_zero_injective h1).symm
  have hc2 : m₀ * E i₀ i₀ * E i₀ i₀ = m₀ * E i₀ i₀ := by rw [mul_assoc, hEE]
  have hc3 : ∀ n ∈ N, n * (m₀ * E i₀ i₀) = m₀ * E i₀ i₀ * n := by
    intro n hn
    have h1 := key n 1 N.one_mem ⟨incl N 0 (n * E i₀ i₀), (mem_span_top_left_incl_iff (E i₀ i₀)
      (hcomm i₀ i₀) _).2 ⟨n, rfl⟩⟩ (by rw [mul_one])
    have h2 := key 1 n hn ⟨incl N 0 (n * E i₀ i₀), (mem_span_top_left_incl_iff (E i₀ i₀)
      (hcomm i₀ i₀) _).2 ⟨n, rfl⟩⟩ (by rw [one_mul, hcomm i₀ i₀ n hn])
    have h3 := incl_zero_injective (h1.symm.trans h2)
    rwa [mul_one, one_mul] at h3
  -- the coefficient of `c` is a central element of `N`
  have haN : ∑ k, E k i₀ * (m₀ * E i₀ i₀) * E i₀ k ∈ N :=
    hmem _ fun a b => matrixUnit_mul_sum_mul_mul hmul (m₀ * E i₀ i₀) i₀ i₀ a b
  have hacomm : ∀ n ∈ N, (∑ k, E k i₀ * (m₀ * E i₀ i₀) * E i₀ k) * n =
      n * ∑ k, E k i₀ * (m₀ * E i₀ i₀) * E i₀ k := by
    intro n hn
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    calc E k i₀ * (m₀ * E i₀ i₀) * E i₀ k * n
        = E k i₀ * (m₀ * E i₀ i₀) * (E i₀ k * n) := mul_assoc _ _ _
      _ = E k i₀ * (m₀ * E i₀ i₀ * n) * E i₀ k := by
        rw [hcomm i₀ k n hn]
        simp only [mul_assoc]
      _ = E k i₀ * n * (m₀ * E i₀ i₀) * E i₀ k := by
        rw [← hc3 n hn]
        simp only [mul_assoc]
      _ = n * (E k i₀ * (m₀ * E i₀ i₀) * E i₀ k) := by
        rw [hcomm k i₀ n hn]
        simp only [mul_assoc]
  obtain ⟨c, hc⟩ := hcentre _ haN hacomm
  have haE : (∑ k, E k i₀ * (m₀ * E i₀ i₀) * E i₀ k) * E i₀ i₀ = m₀ * E i₀ i₀ := by
    rw [Finset.sum_mul]
    have h : ∀ k ∈ Finset.univ, E k i₀ * (m₀ * E i₀ i₀) * E i₀ k * E i₀ i₀ =
        if k = i₀ then m₀ * E i₀ i₀ else 0 := by
      intro k _
      rw [mul_assoc, hmul]
      by_cases hk : k = i₀
      · subst hk
        rw [if_pos rfl, if_pos rfl, hc1, hc2]
      · rw [if_neg hk, if_neg hk, mul_zero]
    rw [Finset.sum_congr rfl h, Finset.sum_ite_eq' Finset.univ i₀, if_pos (Finset.mem_univ _)]
  have hcE : m₀ * E i₀ i₀ = c • E i₀ i₀ := by
    rw [← haE, hc, smul_mul_assoc, one_mul]
  refine ⟨c, LinearMap.ext fun y => Subtype.ext ?_⟩
  obtain ⟨m, hm⟩ := (mem_span_top_left_incl_iff (E i₀ i₀) (hcomm i₀ i₀) _).1 y.2
  rw [key m 1 N.one_mem y (by rw [mul_one, hm]), LinearMap.smul_apply, LinearMap.id_apply,
    Submodule.coe_smul_of_tower, hm, ← map_smul, hcE, mul_one, mul_smul_comm]

/-- Let `N` be a simple ring whose centre consists of the scalars, and `E` matrix units of `M`
such that `N` is the set of the elements of `M` that commute with all of them. Then the maps of
`M`-`N` bimodules from `M` to the left ideal `M E i₀ i₀` form a space whose dimension is the
number of indices. -/
theorem finrank_linearMap_span_top_left_incl_matrixUnit (hN : IsSimpleRing N)
    (hmul : ∀ i j k l, E i j * E k l = if j = k then E i l else 0) (hsum : ∑ i, E i i = 1)
    (hcomm : ∀ i j, ∀ n ∈ N, E i j * n = n * E i j)
    (hmem : ∀ m : M, (∀ i j, E i j * m = m * E i j) → m ∈ N)
    (hcentre : ∀ z ∈ N, (∀ n ∈ N, z * n = n * z) → ∃ c : ℂ, z = c • (1 : M)) (i₀ : ι)
    (X : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N 0))
    (hX : ∀ x, x ∈ X ↔
      x ∈ Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥(⊤ : Subalgebra ℂ M))ᵐᵒᵖ)
        {TensorPowerSucc.mk N 0 1}) :
    Module.finrank ℂ (X →ₗ[↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ]
      ↥(Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) {incl N 0 (E i₀ i₀)})) =
        Fintype.card ι := by
  have := hN
  have hnt : Nontrivial M :=
    Function.Injective.nontrivial (f := (Subtype.val : N → M)) Subtype.val_injective
  have hXtop : ∀ x, x ∈ X := fun x =>
    (hX x).2 ((mem_span_mk_one_iff N ⊤ x).2 Algebra.mem_top)
  have hA : Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) {incl N 0 (E i₀ i₀)} ≠ ⊥ := by
    intro h
    have h1 : incl N 0 (E i₀ i₀) ∈
        (⊥ : Submodule (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) (TensorPowerSucc N 0)) := by
      rw [← h]
      exact Submodule.subset_span rfl
    rw [Submodule.mem_bot, ← map_zero (incl N 0)] at h1
    exact matrixUnit_ne_zero hmul hsum i₀ i₀ (incl_zero_injective h1)
  have ht : ∀ (e : M), (∀ n ∈ N, e * n = n * e) → ∀ p ∈ (⊤ : Subalgebra ℂ M), ∀ q ∈ N,
      ((1 : M) ⊗ₜ[ℂ] op e) * (p ⊗ₜ[ℂ] op q) = (p ⊗ₜ[ℂ] op q) * ((1 : M) ⊗ₜ[ℂ] op e) :=
    fun e he p _ q hq => by
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, ← op_mul,
        ← op_mul, one_mul, mul_one, he q hq]
  have hz : ∀ (e : M) (he : ∀ n ∈ N, e * n = n * e) (x : TensorPowerSucc N 0), zeroEquiv N
      (smulOfComm (N := N) ⊤ N 0 ((1 : M) ⊗ₜ[ℂ] op e) (ht e he) x) = zeroEquiv N x * e :=
    fun e he x => by rw [smulOfComm_apply, zeroEquiv_tmul_smul, one_mul]
  have hAiff : ∀ x, x ∈ Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ)
      {incl N 0 (E i₀ i₀)} ↔ ∃ m : M, zeroEquiv N x = m * E i₀ i₀ := by
    intro x
    rw [mem_span_top_left_incl_iff (E i₀ i₀) (hcomm i₀ i₀)]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨m, by rw [← zeroEquiv_symm_apply, LinearEquiv.apply_symm_apply]⟩
    · rintro ⟨m, hm⟩
      exact ⟨m, by rw [← hm, ← zeroEquiv_symm_apply, LinearEquiv.symm_apply_apply]⟩
  have hproj : ∀ j, ∀ x ∈ X,
      smulOfComm (N := N) ⊤ N 0 ((1 : M) ⊗ₜ[ℂ] op (E j i₀)) (ht _ (hcomm j i₀)) x ∈
        Submodule.span (↥(⊤ : Subalgebra ℂ M) ⊗[ℂ] (↥N)ᵐᵒᵖ) {incl N 0 (E i₀ i₀)} := by
    intro j x _
    rw [hAiff, hz _ (hcomm j i₀)]
    exact ⟨zeroEquiv N x * E j i₀, by rw [mul_assoc, hmul, if_pos rfl]⟩
  refine finrank_linearMap_eq_card_of_comp_eq (K := ℂ) hA
    (exists_eq_smul_id_of_span_top_left_incl_matrixUnit hmul hcomm hmem hcentre i₀)
    (fun j => (smulOfComm (N := N) ⊤ N 0 _ (ht _ (hcomm i₀ j))).restrict
      (fun y _ => hXtop _))
    (fun j => (smulOfComm (N := N) ⊤ N 0 _ (ht _ (hcomm j i₀))).restrict (hproj j)) ?_ ?_
  · intro i j
    refine LinearMap.ext fun y => Subtype.ext ((zeroEquiv N).injective ?_)
    obtain ⟨m, hm⟩ := (hAiff y.1).1 y.2
    have h1 : zeroEquiv N (smulOfComm (N := N) ⊤ N 0 ((1 : M) ⊗ₜ[ℂ] op (E i i₀))
        (ht _ (hcomm i i₀)) (smulOfComm (N := N) ⊤ N 0 ((1 : M) ⊗ₜ[ℂ] op (E i₀ j))
          (ht _ (hcomm i₀ j)) y.1)) = if i = j then zeroEquiv N y.1 else 0 := by
      rw [hz _ (hcomm i i₀), hz _ (hcomm i₀ j), hm, mul_assoc, mul_assoc, hmul i₀ j i i₀]
      by_cases hij : i = j
      · rw [if_pos hij.symm, if_pos hij, hmul, if_pos rfl]
      · rw [if_neg (fun h => hij h.symm), if_neg hij, mul_zero, mul_zero]
    by_cases hij : i = j
    · rw [if_pos hij] at h1
      rw [if_pos hij]
      exact h1
    · rw [if_neg hij] at h1
      rw [if_neg hij]
      exact h1.trans (map_zero _).symm
  · intro x
    apply Subtype.ext
    apply (zeroEquiv N).injective
    have h3 : zeroEquiv N ((∑ j, (smulOfComm (N := N) ⊤ N 0 ((1 : M) ⊗ₜ[ℂ] op (E i₀ j))
        (ht _ (hcomm i₀ j))).restrict (fun y _ => hXtop _)
          ((smulOfComm (N := N) ⊤ N 0 ((1 : M) ⊗ₜ[ℂ] op (E j i₀))
            (ht _ (hcomm j i₀))).restrict (hproj j) x) : X) : TensorPowerSucc N 0) =
        ∑ j, zeroEquiv N (smulOfComm (N := N) ⊤ N 0 ((1 : M) ⊗ₜ[ℂ] op (E i₀ j))
          (ht _ (hcomm i₀ j)) (smulOfComm (N := N) ⊤ N 0 ((1 : M) ⊗ₜ[ℂ] op (E j i₀))
            (ht _ (hcomm j i₀)) x.1)) := by
      rw [Submodule.coe_sum, map_sum]
      rfl
    rw [h3]
    have h1 : ∀ j ∈ Finset.univ, zeroEquiv N
        (smulOfComm (N := N) ⊤ N 0 ((1 : M) ⊗ₜ[ℂ] op (E i₀ j)) (ht _ (hcomm i₀ j))
          (smulOfComm (N := N) ⊤ N 0 ((1 : M) ⊗ₜ[ℂ] op (E j i₀)) (ht _ (hcomm j i₀)) x.1)) =
        zeroEquiv N x.1 * E j j := by
      intro j _
      rw [hz _ (hcomm i₀ j), hz _ (hcomm j i₀), mul_assoc, hmul, if_pos rfl]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, hsum, mul_one]

end AmplifiedDual

end Subfactor
