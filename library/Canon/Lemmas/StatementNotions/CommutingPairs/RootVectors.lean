import Canon.Lemmas.FurtherTheory.StandardRMatrix.RootDecomposition
import Canon.Lemmas.StatementNotions.CommutingPairs.Basic
import Canon.Lemmas.StatementNotions.CommutingPairs.Permanent
import Mathlib.Algebra.Lie.Weights.RootSystem
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.LinearAlgebra.RootSystem.BaseExists

/-!
# Root vectors of a reductive Lie algebra

Let `H` be a splitting Cartan subalgebra of a reductive Lie algebra.  The vectors of the positive
roots and of their negatives, numbered by height, are root vectors in the sense of
`StatementNotions.CommutingPairs.TriangularBasis`.  The permanent in the definition is that of the
matrix of pairings of positive roots and coroots.  Up to factors that are not zero it is the
permanent of a matrix of inner products.

## Main results

* `StatementNotions.CommutingPairs.permanent_pairing_ne_zero`: the permanent is not zero.
* `StatementNotions.CommutingPairs.exists_triangularBasis`: root vectors exist.
-/

open LieAlgebra LieAlgebra.IsKilling LieModule Module

noncomputable section

namespace StatementNotions.CommutingPairs

/-- The permanent of a matrix of pairings of roots and coroots is not zero. -/
theorem permanent_pairing_ne_zero {ι R M N : Type*} [Finite ι] [Field R] [CharZero R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N)
    [P.IsCrystallographic] {n : ℕ} (β : Fin n → ι) :
    Matrix.permanent (fun i j ↦ P.pairing (β i) (β j)) ≠ 0 := by
  have := Fintype.ofFinite ι
  let v (i : Fin n) (γ : ι) : ℚ := P.pairingIn ℤ (β i) γ
  have hv (i : Fin n) : v i ≠ 0 := fun h ↦ by simpa [v] using congrFun h (β i)
  have h (i j : ι) : 2 * P.RootForm (P.root i) (P.root j) =
      P.pairing i j * P.RootForm (P.root j) (P.root j) :=
    (P.posRootForm ℤ).two_mul_apply_root_root i j
  have h' (i j : Fin n) : P.RootForm (P.root (β i)) (P.root (β j)) =
      ((∑ γ, v i γ * v j γ : ℚ) : R) := by
    simp [P.rootForm_apply_apply, v, ← P.algebraMap_pairingIn ℤ]
  intro h0
  have h1 : 2 ^ n * ((Matrix.permanent (fun i j ↦ ∑ γ, v i γ * v j γ) : ℚ) : R) = 0 := by
    calc _ = ∑ σ : Equiv.Perm (Fin n), ∏ i, 2 * P.RootForm (P.root (β (σ i))) (P.root (β i)) := by
          simp [Matrix.permanent, Finset.prod_mul_distrib, h', Finset.mul_sum _ _ (2 ^ n : R)]
      _ = Matrix.permanent (fun i j ↦ P.pairing (β i) (β j)) *
            ∏ i, P.RootForm (P.root (β i)) (P.root (β i)) := by
          simp [Matrix.permanent, h, Finset.prod_mul_distrib, Finset.sum_mul]
      _ = 0 := by rw [h0, zero_mul]
  exact (permanent_pos hv).ne' (by simpa using h1)

/-- An enumeration of the elements of positive height, by height. -/
theorem exists_enumeration {ι : Type*} [Finite ι] (ht : ι → ℤ) :
    ∃ (n : ℕ) (β : Fin n → ι), Function.Injective β ∧ Set.range β = {a | 0 < ht a} ∧
      Monotone (ht ∘ β) := by
  obtain ⟨n, ⟨ε⟩⟩ := Finite.exists_equiv_fin {a | 0 < ht a}
  refine ⟨n, fun i ↦ ε.symm (Tuple.sort (fun i ↦ ht (ε.symm i)) i), ?_, ?_,
    Tuple.monotone_sort fun i ↦ ht (ε.symm i)⟩
  · exact Subtype.val_injective.comp (ε.symm.injective.comp (Equiv.injective _))
  · ext a
    refine ⟨?_, fun ha ↦ ⟨(Tuple.sort fun i ↦ ht (ε.symm i)).symm (ε ⟨a, ha⟩), by simp⟩⟩
    rintro ⟨i, rfl⟩
    exact (ε.symm _).2

section Killing

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [IsKilling K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- An element of a Cartan subalgebra on which the roots are integers that are not zero. -/
theorem exists_height : ∃ (h : H) (ht : H.root → ℤ), ∀ α, ht α ≠ 0 ∧ α.1 h = ht α := by
  obtain ⟨b⟩ := (rootSystem H).nonempty_base
  let φ : Dual K (Dual K H) := b.toWeightBasis.constr K fun _ ↦ (1 : K)
  have hφ : ∀ i ∈ b.support, φ ((rootSystem H).root i) = 1 := fun i hi ↦ by
    have := b.toWeightBasis.constr_basis K (fun _ ↦ (1 : K)) ⟨i, hi⟩
    rwa [b.toWeightBasis_apply] at this
  refine ⟨(evalEquiv K H).symm φ, b.height, fun α ↦ ⟨b.height_ne_zero α, ?_⟩⟩
  obtain ⟨f, -, -, h⟩ := b.exists_root_eq_sum_int α
  calc α.1 ((evalEquiv K H).symm φ) = φ ((rootSystem H).root α) :=
        apply_evalEquiv_symm_apply K H ((rootSystem H).root α) φ
    _ = _ := by
        rw [h, b.height_eq_sum h, map_sum, Int.cast_sum]
        exact Finset.sum_congr rfl fun i hi ↦ by rw [map_zsmul, hφ i hi, zsmul_one]

variable {H}

/-- Coordinates with respect to vectors of different roots. -/
theorem exists_coordinates {n : ℕ} {α : Fin n → Weight K H L} (hα : Function.Injective α)
    (h0 : ∀ i, (α i).IsNonZero) {u : Fin n → L} (hu : ∀ i, u i ∈ rootSpace H (α i))
    (hu0 : ∀ i, u i ≠ 0) : ∃ ξ : Fin n → Dual K L, (∀ i, ξ i (u i) = 1) ∧
      (∀ i (χ : H → K), χ ≠ α i → ∀ x ∈ rootSpace H χ, ξ i x = 0) ∧
      ∀ i, ∀ x ∈ rootSpace H (α i), x = ∑ k, ξ k x • u k := by
  have h1 (i) : ∃ ξ : Dual K L, ξ (u i) = 1 ∧
      ∀ χ : H → K, χ ≠ α i → ∀ x ∈ rootSpace H χ, ξ x = 0 := by
    obtain ⟨f, hf, hf0⟩ : ∃ f ∈ rootSpace H (-α i), killingForm K L (u i) f ≠ 0 := by
      by_contra! h
      exact hu0 i (by
        simpa using mem_ker_killingForm_of_mem_rootSpace_of_forall_rootSpace_neg K L H (hu i) h)
    rw [traceForm_comm] at hf0
    refine ⟨(killingForm K L f (u i))⁻¹ • killingForm K L f, by simp [hf0], fun χ hχ x hx ↦ ?_⟩
    have := killingForm_apply_eq_zero_of_mem_rootSpace_of_add_ne_zero K L H hf hx fun h ↦
      hχ (by rw [← sub_eq_zero, sub_eq_neg_add, h])
    simp [this]
  choose ξ h1 hξ using h1
  refine ⟨ξ, h1, hξ, fun i x hx ↦ ?_⟩
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨u i, hu i⟩ : rootSpace H (α i))
    fun h ↦ hu0 i (congrArg Subtype.val h)).1 (finrank_rootSpace_eq_one (α i) (h0 i)) ⟨x, hx⟩
  have hc' : c • u i = x := congrArg Subtype.val hc
  rw [Finset.sum_eq_single i (fun k _ hk ↦ ?_) (by simp), ← hc', map_smul, h1, smul_eq_mul, mul_one]
  rw [hξ k (α i) (fun h ↦ hk (hα (DFunLike.coe_injective h)).symm) x hx, zero_smul]

variable (H) in
/-- A splitting Cartan subalgebra of a Lie algebra with nondegenerate Killing form gives root
vectors. -/
theorem exists_triangularBasis_of_isKilling :
    ∃ (n : ℕ) (T : TriangularBasis K L n) (m : Fin n → ℕ), (∀ i, 0 < m i) ∧
      (∃ h ∈ H, ∀ i, ⁅h, T.f i⁆ = -(m i : K) • T.f i) ∧
      ∀ x, (∀ i, T.ξ i x = 0) → x ∈ H.toSubmodule ⊔ Submodule.span K (Set.range T.f) := by
  obtain ⟨h, ht, hh⟩ := exists_height H
  obtain ⟨n, β, hβ, hβr, hm⟩ := exists_enumeration ht
  have hpos (i) : 0 < ht (β i) := hβr.subset ⟨i, rfl⟩
  have h0 (i) := H.isNonZero_coe_root (β i)
  have hβ' {i j} (h : ((β i).1 : H → K) = (β j).1) : i = j :=
    hβ (Subtype.ext (DFunLike.coe_injective h))
  choose g e f hs he hf using fun i ↦ exists_isSl2Triple_of_weight_isNonZero (h0 i)
  obtain ⟨ξ, hξ1, hξ0, hξ⟩ := exists_coordinates (α := fun i ↦ (β i).1)
    (Subtype.val_injective.comp hβ) h0 he fun i ↦ (hs i).e_ne_zero
  obtain ⟨η, hη1, hη0, hη⟩ := exists_coordinates (α := fun i ↦ -(β i).1)
    (neg_injective.comp (Subtype.val_injective.comp hβ)) (fun i ↦ (h0 i).neg) hf
    fun i ↦ (hs i).symm.e_ne_zero
  have hlie {χ χ' : H → K} {x y : L} (hx : x ∈ rootSpace H χ) (hy : y ∈ rootSpace H χ') :
    ⁅x, y⁆ ∈ rootSpace H (χ + χ') := lie_mem_genWeightSpace_of_mem_genWeightSpace hx hy
  -- The coordinates vanish on weight vectors whose weight is zero or has negative height.
  let Neg (χ : H → K) : Prop := χ = 0 ∨ ∃ m : ℤ, m < 0 ∧ χ h = m
  have hNf (i) : Neg (-(β i).1) := .inr ⟨-ht (β i), neg_neg_of_pos (hpos i), by simp [(hh _).2]⟩
  have hNadd {χ χ' : H → K} (hχ : Neg χ) (hχ' : Neg χ') : Neg (χ + χ') := by
    rcases hχ with rfl | ⟨m, hm, hχ⟩
    · rwa [zero_add]
    · rcases hχ' with rfl | ⟨m', hm', hχ'⟩
      · exact .inr ⟨m, hm, by simpa using hχ⟩
      · exact .inr ⟨m + m', add_neg hm hm', by simp [hχ, hχ']⟩
  have hξN (i) {χ : H → K} (hχ : Neg χ) {x : L} (hx : x ∈ rootSpace H χ) : ξ i x = 0 := by
    refine hξ0 i χ ?_ x hx
    rintro rfl
    rcases hχ with h1 | ⟨m, hm, hχ⟩
    · exact h0 i h1
    · rw [(hh _).2, Int.cast_inj] at hχ
      exact (hχ ▸ hpos i).not_gt hm
  have hrange {α : Weight K H L} {m : ℤ} (hm : 0 < m) (hα : α h = m) : ∃ i, (β i).1 = α := by
    have hr : α ∈ H.root := by
      suffices α.IsNonZero by simpa
      intro h1
      rw [h1, Pi.zero_apply, eq_comm, Int.cast_eq_zero] at hα
      exact hm.ne' hα
    obtain ⟨i, hi⟩ := hβr.superset (show 0 < ht ⟨α, hr⟩ from
      Int.cast_injective (hα.symm.trans (hh ⟨α, hr⟩).2) ▸ hm)
    exact ⟨i, congrArg Subtype.val hi⟩
  have hneg {χ : H → K} {m : ℤ} (hm : m < 0) (hχ : χ h = m) {x : L} (hx : x ∈ rootSpace H χ) :
      x = ∑ k, η k x • f k := by
    by_cases h1 : rootSpace H χ = ⊥
    · rw [h1, LieSubmodule.mem_bot] at hx
      simp [hx]
    · obtain ⟨i, hi⟩ := hrange (α := -⟨χ, h1⟩) (neg_pos_of_neg hm) (by simp [hχ])
      exact hη i x (by rwa [hi, neg_neg])
  -- The common kernel of the coordinates is spanned by `H` and the `f`.
  have hmem (x : L) : x - ∑ i, ξ i x • e i ∈ H.toSubmodule ⊔ Submodule.span K (Set.range f) := by
    have hx : x ∈ ⨆ χ : Weight K H L, rootSpace H χ :=
      iSup_genWeightSpace_eq_top' K H L ▸ LieSubmodule.mem_top x
    induction hx using LieSubmodule.iSup_induction' with
    | zero => simp
    | add a b _ _ ha hb =>
      simpa [add_smul, Finset.sum_add_distrib, add_sub_add_comm] using add_mem ha hb
    | mem α x hx =>
      have hz (hα : Neg α) : ∑ i, ξ i x • e i = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [hξN i hα hx, zero_smul]
      by_cases h1 : α.IsZero
      · rw [hz (.inl h1), sub_zero]
        rw [h1, rootSpace_zero_eq] at hx
        exact Submodule.mem_sup_left hx
      obtain ⟨h2, h3⟩ := hh ⟨α, by simpa using h1⟩
      rcases lt_or_gt_of_ne h2 with h2 | h2
      · rw [hz (.inr ⟨_, h2, h3⟩), sub_zero, hneg h2 h3 hx]
        exact Submodule.mem_sup_right (sum_mem fun k _ ↦ Submodule.smul_mem _ _
          (Submodule.subset_span ⟨k, rfl⟩))
      · obtain ⟨i, rfl⟩ := hrange h2 h3
        rw [← hξ i x hx, sub_self]
        exact zero_mem _
  have hker (φ : Dual K L) (hH : ∀ y ∈ rootSpace H (0 : H → K), φ y = 0) (hf : ∀ k, φ (f k) = 0)
      (x : L) (hx : ∀ i, ξ i x = 0) : φ x = 0 := by
    rw [rootSpace_zero_eq] at hH
    have h1 : H.toSubmodule ⊔ Submodule.span K (Set.range f) ≤ LinearMap.ker φ :=
      sup_le hH (Submodule.span_le.2 (Set.range_subset_iff.2 hf))
    simpa [hx] using h1 (hmem x)
  have hN0 (i) {χ : H → K} (hχ : Neg χ) {y : L} (hy : y ∈ rootSpace H χ) (x : L)
      (hx : ∀ i, ξ i x = 0) : ξ i ⁅x, y⁆ = 0 := by
    rw [← lie_skew, map_neg, neg_eq_zero]
    exact hker (ξ i ∘ₗ ad K L y) (fun z hz ↦ hξN i (hNadd hχ (.inl rfl)) (hlie hy hz))
      (fun k ↦ hξN i (hNadd hχ (hNf k)) (hlie hy (hf k))) x hx
  let T : TriangularBasis K L n :=
    { e := e
      f := f
      ξ := ξ
      c := fun i j k ↦ η k ⁅f i, f j⁆
      ξ_e := fun i j ↦ by
        split_ifs with hij
        · rw [hij, hξ1]
        · exact hξ0 i _ (fun h ↦ hij (hβ' h).symm) _ (he j)
      ξ_f := fun i j ↦ hξN i (hNf j) (hf j)
      lie_f := fun i j ↦ hneg (m := -ht (β i) + -ht (β j)) (by linarith [hpos i, hpos j])
        (by simp [(hh _).2]) (hlie (hf i) (hf j))
      c_left := fun i j ↦ hη0 i _ (fun h ↦ h0 j (by simp at h)) _ (hlie (hf i) (hf j))
      c_right := fun i j ↦ hη0 j _ (fun h ↦ h0 i (by simp at h)) _ (hlie (hf i) (hf j))
      ξ_lie := fun x y hx hy i ↦
        hker (ξ i ∘ₗ ad K L x) (fun z hz ↦ hN0 i (.inl rfl) hz x hx)
          (fun k ↦ hN0 i (hNf k) (hf k) x hx) y hy
      ξ_lie_e := fun x hx i j hij ↦ by
        rw [← lie_skew, map_neg, neg_eq_zero]
        refine hker (ξ i ∘ₗ ad K L (e j)) (fun z hz ↦ ?_) (fun k ↦ ?_) x hx
        · exact hξ0 i _ (fun h ↦ hij.ne (hβ' ((add_zero _).symm.trans h))) _ (hlie (he j) hz)
        · refine hξ0 i _ (fun h1 ↦ ?_) _ (hlie (he j) (hf k))
          have h2 := congrFun h1 h
          simp only [Pi.add_apply, Pi.neg_apply, (hh _).2] at h2
          have h3 : ht (β j) + -ht (β k) = ht (β i) := by exact_mod_cast h2
          have h4 : ht (β j) ≤ ht (β i) := hm hij.le
          linarith [hpos k]
      ξ_lie_f_e := fun i j ↦ hξ0 i _ (fun h ↦ h0 j (by simp at h)) _ (hlie (hf j) (he i))
      ξ_lie_self := fun i j ↦ hξN i (.inl (neg_add_cancel _)) (hlie (hf j) (he j))
      ξ_lie_lie := fun i j k hjk ↦ by
        have h1 := hlie (hf j) (he k)
        refine hξ0 i _ (fun h ↦ hjk (hβ' (neg_add_eq_zero.1 (add_eq_right.1 h)))) _
          (hlie (sub_mem h1 (sum_mem fun l _ ↦ ?_)) (he i))
        by_cases hl : (-(β j).1 + (β k).1 : H → K) = (β l).1
        · exact hl ▸ Submodule.smul_mem _ _ (he l)
        · rw [hξ0 l _ hl _ h1, zero_smul]
          exact zero_mem _
      permanent_ne_zero := by
        let M : Matrix (Fin n) (Fin n) K := fun i j ↦ (rootSystem H).pairing (β i) (β j)
        have h1 : (fun i j ↦ ξ i ⁅⁅f j, e j⁆, e i⁆) = (-1 : K) • M := by
          ext i j
          have h2 := lie_eq_smul_of_mem_rootSpace (he i) (coroot (β j).1)
          rw [H.coe_bracket_of_module, ← (hs j).h_eq_coroot (h0 j) (he j) (hf j),
            ← (hs j).lie_e_f] at h2
          rw [← lie_skew (f j), neg_lie, map_neg, h2, map_smul, hξ1, Matrix.smul_apply,
            smul_eq_mul, smul_eq_mul, mul_one, neg_one_mul]
          rfl
        exact (congrArg Matrix.permanent h1).trans_ne ((Matrix.permanent_smul M (-1)).trans_ne
          (mul_ne_zero (by simp) (permanent_pairing_ne_zero _ β))) }
  refine ⟨n, T, fun i ↦ (ht (β i)).toNat, fun i ↦ by simpa using hpos i,
    ⟨h, h.2, fun i ↦ ?_⟩, fun x hx ↦ ?_⟩
  · rw [← Int.cast_natCast, Int.toNat_of_nonneg (hpos i).le, ← (hh _).2]
    exact lie_eq_smul_of_mem_rootSpace (hf i) h
  · simpa [show ∀ i, ξ i x = 0 from hx] using hmem x

end Killing

section Reductive

open FurtherTheory.Reductive

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- Root vectors of a direct factor of a Lie algebra are root vectors of the Lie algebra. -/
def TriangularBasis.extend {D : Type*} [LieRing D] [LieAlgebra K D] {n : ℕ}
    (T : TriangularBasis K D n) (ι : D →ₗ⁅K⁆ L) (π : L →ₗ⁅K⁆ D) (h : ∀ x, π (ι x) = x) :
    TriangularBasis K L n where
  e := ι ∘ T.e
  f := ι ∘ T.f
  ξ i := T.ξ i ∘ₗ π
  c := T.c
  ξ_e i j := by simpa [h] using T.ξ_e i j
  ξ_f i j := by simpa [h] using T.ξ_f i j
  lie_f i j := by simpa using congrArg ι (T.lie_f i j)
  c_left := T.c_left
  c_right := T.c_right
  ξ_lie x y hx hy i := by simpa using T.ξ_lie (π x) (π y) hx hy i
  ξ_lie_e x hx i j hij := by simpa [h] using T.ξ_lie_e (π x) hx i j hij
  ξ_lie_f_e i j := by simpa [h] using T.ξ_lie_f_e i j
  ξ_lie_self i j := by simpa [h] using T.ξ_lie_self i j
  ξ_lie_lie i j k hjk := by simpa [h] using T.ξ_lie_lie i j k hjk
  permanent_ne_zero := by simpa [h] using T.permanent_ne_zero

variable [CharZero K] [FiniteDimensional K L] (hL : radical K L = center K L)

include hL in
/-- The projection of a reductive Lie algebra to its derived algebra. -/
theorem exists_projection : ∃ π : L →ₗ⁅K⁆ derivedSeries K L 1,
    (∀ x, π ((derivedSeries K L 1).incl x) = x) ∧
      ∀ x, x - (derivedSeries K L 1).incl (π x) ∈ center K L := by
  have hc : IsCompl (derivedSeries K L 1).toSubmodule (center K L).toSubmodule :=
    LieSubmodule.isCompl_toSubmodule.2
      (isCompl_center_derivedSeries_of_radical_eq_center hL).symm
  let π : L →ₗ[K] derivedSeries K L 1 := Submodule.projectionOnto _ _ hc
  have h1 (x : derivedSeries K L 1) : π x = x := Submodule.projectionOnto_apply_of_mem_left hc x.2
  have h2 (x : L) : x - π x ∈ center K L := (Submodule.projectionOnto_apply_eq_zero_iff hc).1
    ((map_sub π x _).trans (sub_eq_zero.2 (h1 _).symm))
  refine ⟨{ π with map_lie' := fun {x y} ↦ ?_ }, h1, h2⟩
  have h3 := (mem_maxTrivSubmodule K L L _).1 (h2 y) x
  have h4 := (mem_maxTrivSubmodule K L L _).1 (h2 x) (π y)
  rw [lie_sub, sub_eq_zero] at h3 h4
  have h5 : ⁅x, y⁆ = ((⁅π x, π y⁆ : derivedSeries K L 1) : L) := by
    rw [h3, ← lie_skew, h4, lie_skew]
    rfl
  exact (congrArg π h5).trans (h1 _)

include hL in
/-- **Root vectors exist**: a splitting Cartan subalgebra `H` of a reductive Lie algebra gives root
vectors, and `H` contains an element that multiplies each `f` by a negative integer. -/
theorem exists_triangularBasis (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
    [IsTriangularizable K H L] :
    ∃ (n : ℕ) (T : TriangularBasis K L n) (m : Fin n → ℕ), (∀ i, 0 < m i) ∧
      (∃ h ∈ H, ∀ i, ⁅h, T.f i⁆ = -(m i : K) • T.f i) ∧
      ∀ x, (∀ i, T.ξ i x = 0) → x ∈ H.toSubmodule ⊔ Submodule.span K (Set.range T.f) := by
  have := isCartanSubalgebra_derivedPart hL H
  have := isTriangularizable_derivedPart H
  have := hasTrivialRadical_derivedSeries_of_radical_eq_center hL
  obtain ⟨π, h1, h2⟩ := exists_projection hL
  obtain ⟨n, T, m, hm, ⟨h, hh, hf⟩, hT⟩ := exists_triangularBasis_of_isKilling (derivedPart H)
  refine ⟨n, T.extend (derivedSeries K L 1).incl π h1, m, hm,
    ⟨(derivedSeries K L 1).incl h, hh, fun i ↦ ?_⟩, fun x hx ↦ ?_⟩
  · exact congrArg (derivedSeries K L 1).incl (hf i)
  · have h3 : (derivedPart H).toSubmodule ⊔ Submodule.span K (Set.range T.f) ≤
        (H.toSubmodule ⊔ Submodule.span K (Set.range ((derivedSeries K L 1).incl ∘ T.f))).comap
          (derivedSeries K L 1).toSubmodule.subtype :=
      sup_le (fun y (hy : (y : L) ∈ H) ↦ Submodule.mem_sup_left hy)
        (Submodule.span_le.2 (Set.range_subset_iff.2 fun i ↦
          Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩)))
    rw [← sub_add_cancel x ((derivedSeries K L 1).incl (π x))]
    exact add_mem (Submodule.mem_sup_left (center_le H (h2 x))) (h3 (hT (π x) hx))

end Reductive

end StatementNotions.CommutingPairs
