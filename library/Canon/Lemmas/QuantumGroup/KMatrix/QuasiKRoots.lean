/-
The degrees that occur in the recursion of the quasi-K-matrix.
-/
import Canon.Lemmas.QuantumGroup.KMatrix.QuasiKSupport
import Canon.Lemmas.QuantumGroup.SymmetricPair.AntiFixed
import Canon.Lemmas.QuantumGroup.PBW.Stability
import Canon.Lemmas.QuantumGroup.QuasiRFamily.FiniteType
import Canon.Lemmas.RootSystem.BraidRelation

/-!
# Weights anti-fixed by `Θ`

For an admissible pair `(X, τ)` the steps `β_i = α_i - Θ α_i`, `i ∉ X`, of the recursion of the
quasi-K-matrix are anti-fixed by `Θ`, non-negative, of height at least two, and `β_(τ i) = β_i`.

## Main results

* `CartanDatum.IsFormAdmissiblePair.satakeShift_apply`: `β_(τ i) = β_i`.
* `CartanDatum.IsFormAdmissiblePair.latticeForm_eq_zero`: weights fixed by `Θ` are orthogonal to
  weights anti-fixed by `Θ`.
* `CartanDatum.IsFormAdmissiblePair.serre_cases`: the possible `i`, `j` with `n α_i + α_j`
anti-fixed.
-/

namespace QuantumGroup

namespace Uq

variable {I : Type*}

/-- The height of a non-negative weight bounds each of its coefficients. -/
theorem apply_le_height {μ : I →₀ ℤ} (h : 0 ≤ μ) (i : I) : μ i ≤ height μ := by
  rw [height, Finsupp.liftAddHom_apply]
  by_cases hi : i ∈ μ.support
  · exact Finset.single_le_sum (f := fun j => μ j) (fun j _ => Finsupp.le_def.mp h j) hi
  · rw [Finsupp.notMem_support_iff.mp hi]
    exact Finset.sum_nonneg fun j _ => Finsupp.le_def.mp h j

end Uq

namespace CartanDatum

open Finsupp

variable {I : Type*} {C : CartanDatum I} {X : Set I} {τ : Equiv.Perm I} {w : List I}

/-- The value of `Θ` on a simple root. -/
theorem thetaWord_single (i : I) (n : ℤ) :
    C.thetaWord τ w (single i n) = -C.wordProd w (single (τ i) n) := by
  rw [thetaWord_apply, mapDomain_single]

variable [Fintype I]

namespace IsFormAdmissiblePair

variable (hadm : C.IsFormAdmissiblePair X τ) (hw : C.IsLongestWordIn X w)
include hadm hw

/-- Outside `X` the coefficients of `Θ ν` are those of `-τ ν`. -/
theorem thetaWord_apply_of_notMem {l : I} (hl : l ∉ X) (ν : I →₀ ℤ) :
    C.thetaWord τ w ν l = -ν (τ l) := by
  rw [C.thetaWord_apply τ w ν, Finsupp.neg_apply,
    C.wordProd_apply_of_not_mem fun h => hl (hw.1 l h)]
  conv_lhs => rw [← hadm.involutive l, mapDomain_apply τ.injective]

/-- The step `β_i` is `α_i + w α_(τ i)`, in particular non-negative. -/
theorem satakeShift_nonneg {i : I} (hi : i ∉ X) :
    0 ≤ single i 1 - C.thetaWord τ w (single i 1) := by
  rw [sub_eq_add_neg]
  exact add_nonneg (single_nonneg.mpr zero_le_one) (hadm.neg_satakeTheta_single_nonneg hw hi)

/-- The coefficient of `β_i` at `i` is positive. -/
theorem one_le_satakeShift_apply {i : I} (hi : i ∉ X) :
    1 ≤ (single i 1 - C.thetaWord τ w (single i 1) : I →₀ ℤ) i := by
  classical
  rw [Finsupp.sub_apply, hadm.thetaWord_apply_of_notMem hw hi, single_eq_same, single_apply]
  split_ifs <;> norm_num

/-- For `i` fixed by `τ` the coefficient of `β_i` at `i` is two. -/
theorem satakeShift_apply_self {i : I} (hi : i ∉ X) (hti : τ i = i) :
    (single i 1 - C.thetaWord τ w (single i 1) : I →₀ ℤ) i = 2 := by
  rw [Finsupp.sub_apply, hadm.thetaWord_apply_of_notMem hw hi, hti, single_eq_same]
  norm_num

/-- The step `β_i` has height at least two. -/
theorem two_le_height_satakeShift {i : I} (hi : i ∉ X) :
    2 ≤ Uq.height (single i 1 - C.thetaWord τ w (single i 1)) := by
  have h := Uq.apply_le_height (hadm.neg_satakeTheta_single_nonneg hw hi) (τ i)
  rw [Finsupp.neg_apply,
    hadm.thetaWord_apply_of_notMem hw fun h => hi ((hadm.apply_mem_iff i).mp h),
    hadm.involutive i, neg_neg, single_eq_same, map_neg] at h
  rw [map_sub, Uq.height_single]
  omega

/-- On the span of the simple roots of `X` the product `w_X` is `-τ`. -/
theorem wordProd_of_forall_notMem {δ : I →₀ ℤ} (hδ : ∀ l ∉ X, δ l = 0) :
    C.wordProd w δ = -mapDomain τ δ := by
  have h : ∀ l ∈ δ.support,
      C.wordProd w (single l (δ l)) = -mapDomain τ (single l (δ l)) := fun l hl => by
    have hl' : l ∈ X := by_contra fun h => Finsupp.mem_support_iff.mp hl (hδ l h)
    rw [mapDomain_single, ← smul_single_one, map_zsmul, hadm.wordProd_single w hw l hl', smul_neg,
      smul_single_one]
  conv_lhs => rw [← δ.sum_single, Finsupp.sum, map_sum, Finset.sum_congr rfl h]
  rw [Finset.sum_neg_distrib, ← mapDomain_finsetSum]
  exact congrArg (fun x => -mapDomain τ x) δ.sum_single

/-- `w_X` fixes `α_i - α_(τ i)`. -/
theorem wordProd_single_sub (i : I) :
    C.wordProd w (single i 1 - single (τ i) 1) = single i 1 - single (τ i) 1 := by
  set a : I →₀ ℤ := single i 1 - single (τ i) 1 with ha
  have hτa : mapDomain τ a = -a := by
    rw [ha, mapDomain_sub, mapDomain_single, mapDomain_single, hadm.involutive i, neg_sub]
  have hδ : ∀ l ∉ X, (C.wordProd w a - a) l = 0 := fun l hl => by
    rw [Finsupp.sub_apply, C.wordProd_apply_of_not_mem fun h => hl (hw.1 l h), sub_self]
  have h1 : C.wordProd w (C.wordProd w a - a) = C.wordProd w a - a := by
    rw [hadm.wordProd_of_forall_notMem hw hδ, mapDomain_sub, ← hadm.wordProd_mapDomain hw, hτa,
      map_neg]
    abel
  rw [map_sub, hw.wordProd_wordProd] at h1
  ext l
  have := DFunLike.congr_fun h1 l
  simp only [Finsupp.sub_apply] at this
  omega

/-- `Θ` fixes `α_i - α_(τ i)`. -/
theorem thetaWord_single_sub (i : I) :
    C.thetaWord τ w (single i 1 - single (τ i) 1) = single i 1 - single (τ i) 1 := by
  rw [thetaWord_apply, mapDomain_sub, mapDomain_single, mapDomain_single, hadm.involutive i,
    ← map_neg, neg_sub, hadm.wordProd_single_sub hw]

/-- `β_(τ i) = β_i`. -/
theorem satakeShift_apply (i : I) :
    single (τ i) 1 - C.thetaWord τ w (single (τ i) 1) =
      single i 1 - C.thetaWord τ w (single i 1) := by
  have h := hadm.thetaWord_single_sub hw i
  rw [map_sub] at h
  linear_combination (norm := abel) h

omit hw in
/-- Fixed and anti-fixed weights of `Θ` are orthogonal. -/
theorem latticeForm_eq_zero {γ ν : I →₀ ℤ} (hγ : C.thetaWord τ w γ = γ)
    (hν : C.thetaWord τ w ν = -ν) : C.latticeForm γ ν = 0 := by
  have h := C.latticeForm_thetaWord (w := w) hadm.isFormAutomorphism γ ν
  rw [hγ, hν, map_neg] at h
  omega

/-- An anti-fixed weight is orthogonal to `X`. -/
theorem pairing_eq_zero_of_mem {ν : I →₀ ℤ} (hν : C.thetaWord τ w ν = -ν) {j : I}
    (hj : j ∈ X) : (RootDatum.rootLattice C).pairing j ν = 0 := by
  rw [← Uq.latticeForm_single_left_eq_pairing]
  exact hadm.latticeForm_eq_zero (hadm.thetaWord_single_of_mem hw hj) hν

/-- An anti-fixed weight pairs equally with `α_i` and `α_(τ i)`. -/
theorem pairing_apply {ν : I →₀ ℤ} (hν : C.thetaWord τ w ν = -ν) (i : I) :
    (RootDatum.rootLattice C).pairing (τ i) ν = (RootDatum.rootLattice C).pairing i ν := by
  have h := hadm.latticeForm_eq_zero (hadm.thetaWord_single_sub hw i) hν
  rw [map_sub, AddMonoidHom.sub_apply, Uq.latticeForm_single_left_eq_pairing,
    Uq.latticeForm_single_left_eq_pairing] at h
  omega

/-- The exponent `(α_i, Θ α_i)` is invariant under `τ`. -/
theorem pairing_satakeTheta_apply (i : I) :
    (RootDatum.rootLattice C).pairing (τ i) (C.thetaWord τ w (single (τ i) 1)) =
      (RootDatum.rootLattice C).pairing i (C.thetaWord τ w (single i 1)) := by
  have h : C.thetaWord τ w (single (τ i) 1) =
      mapDomain τ (C.thetaWord τ w (single i 1)) := by
    rw [C.thetaWord_apply τ w, C.thetaWord_apply τ w, mapDomain_single, mapDomain_single,
      hadm.involutive i]
    rw [show mapDomain τ (-C.wordProd w (single (τ i) 1)) = -mapDomain τ (C.wordProd w (single
        (τ i) 1)) from map_neg (mapDomain.addMonoidHom τ) _, ← hadm.wordProd_mapDomain hw,
      mapDomain_single, hadm.involutive i]
  rw [h, C.rootLattice_pairing_mapDomain hadm.isFormAutomorphism]

variable [DecidableEq I]

/-- The pairs `i ≠ j` and `n ≥ 1` for which `n α_i + α_j` is anti-fixed by `Θ`. -/
theorem serre_cases {i j : I} (hij : i ≠ j) {n : ℤ} (hn : 1 ≤ n)
    (hμ : C.thetaWord τ w (single i n + single j 1) = -(single i n + single j 1)) :
    (i ∈ X ∧ j ∉ X ∧ τ j = j ∧ C.thetaWord τ w (single j 1) ≠ -single j 1) ∨
    (j ∈ X ∧ i ∉ X ∧ τ i = i ∧ n = 1 ∧ C.thetaWord τ w (single i 1) ≠ -single i 1) ∨
    (i ∉ X ∧ j ∉ X ∧ (∀ a ∈ X, C.cartan i a = 0) ∧ (∀ a ∈ X, C.cartan j a = 0) ∧
      ((τ i = i ∧ τ j = j) ∨ (τ i = j ∧ n = 1))) := by
  have hs : C.thetaWord τ w (single i n) = n • C.thetaWord τ w (single i 1) := by
    rw [← map_zsmul, smul_single, smul_eq_mul, mul_one]
  have hev : ∀ l, (single i n + single j 1 : I →₀ ℤ) l =
      (if l = i then n else 0) + (if l = j then 1 else 0) := fun l => by
    simp [single_apply, eq_comm]
  have hμl : ∀ l, C.thetaWord τ w (single i n) l + C.thetaWord τ w (single j 1) l =
      -((if l = i then n else 0) + (if l = j then 1 else 0)) := fun l => by
    rw [← Finsupp.add_apply, ← map_add, hμ, Finsupp.neg_apply, hev]
  by_cases hi : i ∈ X
  · have hθi : C.thetaWord τ w (single i n) = single i n := by
      rw [hs, hadm.thetaWord_single_of_mem hw hi, smul_single, smul_eq_mul, mul_one]
    rw [hθi] at hμl
    have hj : j ∉ X := fun hj => by
      have := hμl j
      rw [hadm.thetaWord_single_of_mem hw hj] at this
      simp [hij.symm] at this
    refine .inl ⟨hi, hj, ?_, fun h => ?_⟩
    · have := hμl j
      rw [hadm.thetaWord_apply_of_notMem hw hj] at this
      by_contra h
      simp [hij.symm, h] at this
    · have := hμl i
      rw [h] at this
      simp [hij] at this
      omega
  by_cases hj : j ∈ X
  · rw [hadm.thetaWord_single_of_mem hw hj] at hμl
    have hti : τ i = i := by
      have := hμl i
      rw [hadm.thetaWord_apply_of_notMem hw hi] at this
      by_contra h
      simp [hij, h] at this
      omega
    have hcoef : n * C.thetaWord τ w (single i 1) j = -2 := by
      have := hμl j
      rw [hs] at this
      simp [hij.symm] at this
      omega
    have hn2 : n ∣ 2 := Int.dvd_neg.mp ⟨_, hcoef.symm⟩
    have hn1 : n = 1 := by
      have h2 := Int.le_of_dvd two_pos hn2
      rcases (show n = 1 ∨ n = 2 by omega) with h | h
      · exact h
      · subst h
        refine (IsFormAdmissiblePair.false_of_wordProd_two C hadm hw hi hj hti ?_).elim
        rw [C.thetaWord_apply τ w, neg_inj, mapDomain_add, mapDomain_single,
          mapDomain_single, hti] at hμ
        exact hμ
    refine .inr (.inl ⟨hj, hi, hti, hn1, fun h => ?_⟩)
    rw [h] at hcoef
    simp [hij.symm] at hcoef
  refine .inr (.inr ?_)
  have hτ : ∀ l, l ∉ X → (single i n + single j 1 : I →₀ ℤ) (τ l) =
      (single i n + single j 1 : I →₀ ℤ) l := fun l hl => by
    have := hadm.thetaWord_apply_of_notMem hw hl (single i n + single j 1)
    rw [hμ, Finsupp.neg_apply] at this
    omega
  have hcases : (τ i = i ∧ τ j = j) ∨ (τ i = j ∧ n = 1) := by
    have h1 := hτ i hi
    rw [hev, hev, if_pos rfl, if_neg hij] at h1
    by_cases h : τ i = i
    · refine .inl ⟨h, ?_⟩
      have h2 := hτ j hj
      rw [hev, hev, if_neg hij.symm, if_pos rfl,
        if_neg fun h' : τ j = i => hij.symm (τ.injective (h'.trans h.symm))] at h2
      by_contra h'
      rw [if_neg h'] at h2
      omega
    · rw [if_neg h] at h1
      by_cases h' : τ i = j
      · rw [if_pos h'] at h1
        exact .inr ⟨h', by omega⟩
      · rw [if_neg h'] at h1
        omega
  have hmap : mapDomain τ (single i n + single j 1) = single i n + single j 1 := by
    rw [mapDomain_add, mapDomain_single, mapDomain_single]
    rcases hcases with ⟨h, h'⟩ | ⟨h, rfl⟩
    · rw [h, h']
    · rw [h, ← h, hadm.involutive i, add_comm]
  have hfix : C.wordProd w (single i n + single j 1) = single i n + single j 1 := by
    rw [C.thetaWord_apply τ w, hmap, neg_inj] at hμ
    exact hμ
  have horth : ∀ {a l : I}, a ∈ X → (single i n + single j 1 : I →₀ ℤ) l ≠ 0 →
      C.cartan l a = 0 := fun ha hl => C.cartan_eq_zero_symm <|
    C.cartan_eq_zero_of_wordProd_eq_self hadm.apply_mem_iff (hadm.wordProd_single w hw) hfix
      (fun l => by rw [hev]; split_ifs <;> omega)
      (fun l hl => by
        rw [hev, if_neg fun h : l = i => hi (h ▸ hl), if_neg fun h : l = j => hj (h ▸ hl)]
        rfl) ha hl
  exact ⟨hi, hj, fun a ha => horth ha (by rw [hev, if_pos rfl, if_neg hij]; omega),
    fun a ha => horth ha (by rw [hev, if_neg hij.symm, if_pos rfl]; omega), hcases⟩

end IsFormAdmissiblePair

end CartanDatum

end QuantumGroup
