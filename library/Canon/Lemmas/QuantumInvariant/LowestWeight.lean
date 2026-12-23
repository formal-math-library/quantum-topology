/-
A lowest weight vector of an irreducible highest weight module of a quantum group.
-/
import Canon.QuantumInvariant.Knot
import Canon.Lemmas.QuantumInvariant.HighestWeightSum
import Canon.Lemmas.QuantumInvariant.HighestWeightDominant
import Canon.Lemmas.QuantumGroup.HighestWeight.WeightsSimple
import Canon.Lemmas.RootSystem.LongestWordWeights

/-!
# A lowest weight vector of an irreducible highest weight module

Let `ρ` be the irreducible module of highest weight `wt` of the quantum group of a Cartan datum
of finite type, in matrix form, at a parameter that is not a root of unity.

* `QuantumGroup.exists_toWeight_of_weightVectors_ne_bot`: every weight of `ρ` is `wt` minus a
  combination of simple roots with coefficients `≥ 0`.
* `QuantumGroup.weightVectors_simpleReflection_ne_bot`: the weights of a module that is the sum
  of its weight spaces are stable under the simple reflections.
* `QuantumGroup.exists_isWeightVector_forall_F_mulVec_eq_zero`: `ρ` has a lowest weight vector: a
  weight vector that is not zero and is killed by every `F_i`; its weight `μ` is the image of
  `wt` under the longest element of the Weyl group, and `(μ, μ - 2ρ) = (wt, wt + 2ρ)`.
-/

namespace QuantumGroup

open QuantumInvariant

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
variable {K : Type*} [Field K] {s : Kˣ}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}

omit [Fintype I] in
/-- The degree of a monomial in the lowering generators has coefficients `≥ 0`. -/
theorem listDeg_nonneg (l : List (I × ℕ)) : 0 ≤ listDeg l := by
  induction l with
  | nil => exact le_rfl
  | cons p l ih =>
    intro i
    have h1 := ih i
    simp only [listDeg, Pi.zero_apply, Pi.add_apply] at h1 ⊢
    by_cases hi : i = p.1
    · subst hi
      rw [Pi.single_eq_same]
      omega
    · rw [Pi.single_eq_of_ne hi]
      omega

/-- Every weight of the irreducible module of highest weight `wt` is `wt` minus a combination of
simple roots with coefficients `≥ 0`. -/
theorem exists_toWeight_of_weightVectors_ne_bot (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    {wt : I → ℤ} (hρ : IsLinkValue.IsHighestWeightSum C s ρ fun _ => wt) {ν : I → ℤ}
    (hν : weightVectors C s ρ ν ≠ ⊥) : ∃ β : I → ℤ, 0 ≤ β ∧ ν = wt - C.toWeight β := by
  classical
  by_contra hcon
  push Not at hcon
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hν
  obtain ⟨a₀, -⟩ : ∃ a, y a ≠ 0 := by
    by_contra h
    push Not at h
    exact hy0 (funext h)
  obtain ⟨z, hz0, -, hzwt, hzsing⟩ := (hρ.2 a₀).1
  set x : (I → ℤ) → ι → K := fun μ => if μ = wt then z else 0 with hxdef
  have hx1 : x wt = z := if_pos rfl
  have hx0 : ∀ μ, μ ≠ wt → x μ = 0 := fun μ h => if_neg h
  have hxwt : ∀ μ, IsWeightVector C s ρ μ (x μ) := by
    intro μ
    by_cases h : μ = wt
    · rw [h, hx1]
      exact hzwt
    · rw [hx0 μ h]
      exact (weightVectors C s ρ μ).zero_mem
  have hxsing : ∀ μ, IsSingular C s ρ (x μ) := by
    intro μ
    by_cases h : μ = wt
    · rw [h, hx1]
      exact hzsing
    · rw [hx0 μ h]
      exact fun i => Matrix.mulVec_zero _
  have hspan := span_hwLattice_eq_top (A := K) (col := fun _ : ι => wt) hq
    (fun μ ν => ⟨_, rfl⟩) hxwt hxsing (fun a t ht => by
      rw [hx1]
      exact (hρ.2 a).2 z hz0 (fun b hb => absurd rfl hb) t ht)
  have hle : Submodule.span K (hwLattice C s ρ K x : Set (ι → K)) ≤
      ⨆ (μ : I → ℤ) (_ : μ ≠ ν), weightVectors C s ρ μ := by
    rw [Submodule.span_le]
    intro t ht
    rw [SetLike.mem_coe] at ht ⊢
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨l, μ, rfl⟩ := ht
      by_cases h : μ = wt
      · have h1 := fMono_mulVec_mem_weightVectors (hxwt μ) l
        rw [h] at h1 ⊢
        exact Submodule.mem_iSup_of_mem _ (Submodule.mem_iSup_of_mem
          (fun h2 => hcon _ (listDeg_nonneg l) h2.symm) h1)
      · rw [hx0 μ h, Matrix.mulVec_zero]
        exact Submodule.zero_mem _
    | zero => exact Submodule.zero_mem _
    | add u v _ _ hu hv => exact Submodule.add_mem _ hu hv
    | smul c u _ hu => exact Submodule.smul_mem _ _ hu
  rw [hspan, top_le_iff] at hle
  have hdis := iSupIndep_weightVectors (ρ := ρ) hq ν
  rw [hle, disjoint_top] at hdis
  exact hν hdis

/-- In a module that is the sum of its weight spaces, at a parameter that is not a root of
unity, a large power of every `E_i` and of every `F_i` acts by zero. -/
theorem exists_pow_E_F_eq_zero (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) :
    ∃ N : ℕ, ∀ i : I, ρ (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i ^ N) = 0 ∧
      ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i ^ N) = 0 := by
  obtain ⟨B, hB⟩ := exists_natAbs_le_of_weightVectors_ne_bot (ρ := ρ) hq
  refine ⟨B + 1, fun i => ⟨?_, ?_⟩⟩
  · refine matrix_ext_of_weightVectors hW fun μ x hx => ?_
    rw [Matrix.zero_mulVec]
    by_cases hμ : weightVectors C s ρ μ = ⊥
    · rw [hμ, Submodule.mem_bot] at hx
      rw [hx, Matrix.mulVec_zero]
    have hmem := E_pow_mulVec_mem_weightVectors hx i (B + 1)
    by_cases hμ' : weightVectors C s ρ (μ + ((B + 1 : ℕ) : ℤ) • C.simpleRoot i) = ⊥
    · rwa [hμ', Submodule.mem_bot] at hmem
    exfalso
    have h1 := hB μ hμ i
    have h2 := hB _ hμ' i
    simp only [Pi.add_apply, Pi.smul_apply, CartanDatum.simpleRoot, C.cartan_diag,
      smul_eq_mul] at h2
    omega
  · refine matrix_ext_of_weightVectors hW fun μ x hx => ?_
    rw [Matrix.zero_mulVec]
    by_cases hμ : weightVectors C s ρ μ = ⊥
    · rw [hμ, Submodule.mem_bot] at hx
      rw [hx, Matrix.mulVec_zero]
    have hmem := F_pow_mulVec_mem_weightVectors hx i (B + 1)
    by_cases hμ' : weightVectors C s ρ (μ - ((B + 1 : ℕ) : ℤ) • C.simpleRoot i) = ⊥
    · rwa [hμ', Submodule.mem_bot] at hmem
    exfalso
    have h1 := hB μ hμ i
    have h2 := hB _ hμ' i
    simp only [Pi.sub_apply, Pi.smul_apply, CartanDatum.simpleRoot, C.cartan_diag,
      smul_eq_mul] at h2
    omega

/-- In a module that is the sum of its weight spaces, at a parameter that is not a root of
unity, the set of weights is stable under the simple reflections. -/
theorem weightVectors_simpleReflection_ne_bot (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (i : I) {ν : I → ℤ}
    (hν : weightVectors C s ρ ν ≠ ⊥) : weightVectors C s ρ (C.simpleReflection i ν) ≠ ⊥ := by
  have : Module.Finite K (RepModule (columnRep ρ)) := inferInstanceAs (Module.Finite K (ι → K))
  have hmem : ∀ (μ : I → ℤ) (x : ι → K),
      RepModule.of (columnRep ρ) x ∈ weightSpace (s ^ C.index) (RootDatum.rootLattice C)
        (RepModule (columnRep ρ)) (C.weight μ) ↔ x ∈ weightVectors C s ρ μ := by
    intro μ x
    rw [mem_weightSpace_rootLattice_iff]
    refine forall_congr' fun j => ?_
    rw [RepModule.smul_of, columnRep_apply, CartanDatum.weight_single, one_mul, ← map_smul,
      EmbeddingLike.apply_eq_iff_eq]
  obtain ⟨N, hN⟩ := exists_pow_E_F_eq_zero hq hW
  have hE : Uq.nilE (s ^ C.index) (RootDatum.rootLattice C) (RepModule (columnRep ρ)) i = ⊤ := by
    refine eq_top_iff.2 fun m _ => ⟨N, ?_⟩
    obtain ⟨x, rfl⟩ := (RepModule.of (columnRep ρ)).surjective m
    rw [RepModule.smul_of, columnRep_apply, (hN i).1, Matrix.zero_mulVec, map_zero]
  have hF : Uq.nilF (s ^ C.index) (RootDatum.rootLattice C) (RepModule (columnRep ρ)) i = ⊤ := by
    refine eq_top_iff.2 fun m _ => ⟨N, ?_⟩
    obtain ⟨x, rfl⟩ := (RepModule.of (columnRep ρ)).surjective m
    rw [RepModule.smul_of, columnRep_apply, (hN i).2, Matrix.zero_mulVec, map_zero]
  have hfin := Uq.finrank_weightSpace_simpleReflection hq i hE hF ν
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hν
  have h1 : weightSpace (s ^ C.index) (RootDatum.rootLattice C) (RepModule (columnRep ρ))
      (C.weight ν) ≠ ⊥ := by
    intro h
    have h2 := (hmem ν x).2 hx
    rw [h, Submodule.mem_bot] at h2
    exact hx0 ((RepModule.of (columnRep ρ)).map_eq_zero_iff.mp h2)
  have h2 : weightSpace (s ^ C.index) (RootDatum.rootLattice C) (RepModule (columnRep ρ))
      (C.weight (C.simpleReflection i ν)) ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hfin
    exact h1 (Submodule.finrank_eq_zero.mp hfin.symm)
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h2
  intro hbot
  have h3 : (RepModule.of (columnRep ρ)).symm v ∈ weightVectors C s ρ (C.simpleReflection i ν) :=
    (hmem _ _).1 (by rw [LinearEquiv.apply_symm_apply]; exact hv)
  rw [hbot, Submodule.mem_bot] at h3
  exact hv0 ((RepModule.of (columnRep ρ)).symm.map_eq_zero_iff.mp h3)

/-- In a module that is the sum of its weight spaces, at a parameter that is not a root of
unity, the set of weights is stable under the action of every word. -/
theorem weightVectors_weightWord_ne_bot (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (w : List I) {ν : I → ℤ}
    (hν : weightVectors C s ρ ν ≠ ⊥) : weightVectors C s ρ (C.weightWord w ν) ≠ ⊥ := by
  induction w with
  | nil => exact hν
  | cons i w ih => exact weightVectors_simpleReflection_ne_bot hq hW i ih

/-- **A lowest weight vector.**  The irreducible module of highest weight `wt`, at a parameter
that is not a root of unity, has a weight vector `z`, not zero, that is killed by every `F_i`.
Its weight `μ`, the image of `wt` under the longest element of the Weyl group, satisfies
`(μ, μ - 2ρ) = (wt, wt + 2ρ)`, written with the integers `D (μ, μ)` and `D (2ρ, μ)`. -/
theorem exists_isWeightVector_forall_F_mulVec_eq_zero
    (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) [Nonempty ι] {wt : I → ℤ}
    (hρ : IsLinkValue.IsHighestWeightSum C s ρ fun _ => wt) {w₀ : List I}
    (hw₀ : C.IsLongestWord w₀) :
    ∃ (μ : I → ℤ) (z : ι → K), z ≠ 0 ∧ IsWeightVector C s ρ μ z ∧
      (∀ i, (ρ (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i)).mulVec z = 0) ∧
      C.scaledWeightForm μ μ - C.index * C.form C.twoRho μ = IsKnotValue.scaledCasimir C wt := by
  have hC := CartanDatum.IsLongestWord.isFiniteType C hw₀
  have hW := hρ.iSup_weightVectors_eq_top hq
  obtain ⟨z₀, hz₀, -, hz₀wt, -⟩ := (hρ.2 (Classical.arbitrary ι)).1
  have hwt : weightVectors C s ρ wt ≠ ⊥ := fun h => hz₀ (by
    have h1 : z₀ ∈ weightVectors C s ρ wt := hz₀wt
    rwa [h, Submodule.mem_bot] at h1)
  have hμ := weightVectors_weightWord_ne_bot hq hW w₀ hwt
  obtain ⟨z, hz, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
  refine ⟨C.weightWord w₀ wt, z, hz0, hz, fun i => ?_, ?_⟩
  · have hFz := F_mulVec_mem_weightVectors hz i
    by_cases hbot : weightVectors C s ρ (C.weightWord w₀ wt - C.simpleRoot i) = ⊥
    · rwa [hbot, Submodule.mem_bot] at hFz
    exfalso
    have h1 := weightVectors_weightWord_ne_bot hq hW w₀.reverse hbot
    obtain ⟨β, hβ, hβeq⟩ := exists_toWeight_of_weightVectors_ne_bot hq hρ h1
    obtain ⟨γ, hγ, hγeq⟩ := CartanDatum.IsLongestWord.exists_weightWord_toWeight C hw₀ hβ
    have h2 := congrArg (C.weightWord w₀) hβeq
    rw [CartanDatum.weightWord_weightWord_reverse, CartanDatum.weightWord_sub, hγeq] at h2
    have h3 : C.toWeight γ = C.toWeight (Pi.single i 1) := by
      rw [CartanDatum.toWeight_single]
      have h4 : C.weightWord w₀ wt - C.simpleRoot i - (C.weightWord w₀ wt - C.toWeight γ) = 0 :=
        sub_eq_zero.mpr h2
      have h5 : C.toWeight γ - C.simpleRoot i = 0 := by
        rw [← h4]
        abel
      exact sub_eq_zero.mp h5
    have h6 := hC.toWeight_injective h3
    have h7 := hγ i
    rw [h6] at h7
    simp at h7
  · have e1 := C.scaledWeightForm_weightWord w₀ wt wt
    have e2 := CartanDatum.IsLongestWord.scaledWeightForm_rho_weightWord C hw₀ wt
    have e3 := C.scaledWeightForm_toWeight_left C.twoRho (C.weightWord w₀ wt)
    rw [hC.toWeight_twoRho] at e3
    rw [IsKnotValue.scaledCasimir, CartanDatum.scaledWeightForm_add_right,
      C.scaledWeightForm_comm wt (2 • C.rho), e1, ← e3, e2]
    ring

end QuantumGroup
