/-
The braiding of a module of a quantum group with a sum of copies of the trivial module.
-/
import Canon.Lemmas.QuantumInvariant.Modules
import Canon.Lemmas.QuantumInvariant.WeightProj
import Canon.Lemmas.QuantumInvariant.HighestWeightLattice

/-!
# The braiding with the trivial module

The trivial module of a quantum group has the single weight zero and the generators `E_i`, `F_i`
act on it by zero.  In the product formula for the R-matrix only the diagonal part is left when
one leg is trivial, and it is the identity: the braiding of a module with a sum of copies of the
trivial module is the exchange of the two factors.

## Main results

* `QuantumGroup.rMatrix_trivial_left`, `QuantumGroup.rMatrix_trivial_right`: the product formula
  with trivial data on one leg is the diagonal part.
* `QuantumGroup.weightProj_trivialRep`: the weight projections of the trivial module.
* `QuantumGroup.braiding_trivialRep_right`, `QuantumGroup.braiding_trivialRep_left`: the braiding
  of a module with a sum of copies of the trivial module is the flip.
-/

open TensorProduct QuantumInvariant

namespace QuantumGroup

section Data

variable {K : Type*} [Field K] {A B : Type*} [Ring A] [Algebra K A] [Ring B] [Algebra K B]
  {I : Type*} [Fintype I]

/-- The braid element of data with no divided powers beyond the zeroth is the projection onto
weight zero. -/
theorem braidElt_of_trivial (v : Kˣ) (P : ℤ → A) :
    braidElt v (fun t => if t = 0 then (1 : A) else 0) (fun t => if t = 0 then (1 : A) else 0) P =
      P 0 := by
  rw [braidElt, finsum_eq_single _ ((0, 0, 0) : ℕ × ℕ × ℕ)]
  · simp [braidTerm]
  · rintro ⟨a, b, c⟩ h
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · have hc : c ≠ 0 := fun hc => h (by rw [ha, hb, hc])
        simp [braidTerm, hc]
      · simp [braidTerm, hb]
    · simp [braidTerm, ha]

/-- The coordinate projections of the family of projections with the single weight zero. -/
theorem coordProj_of_trivial (i : I) (n : ℤ) :
    coordProj (fun μ : I → ℤ => if μ = 0 then (1 : A) else 0) i n = if n = 0 then 1 else 0 := by
  rw [coordProj, finsum_eq_single _ (0 : I → ℤ)]
  · rw [finsum_eq_if]
    simp [eq_comm]
  · intro μ hμ
    simp [hμ]

/-- With no divided powers beyond the zeroth and the single weight zero, conjugation by the
braid elements is the identity. -/
theorem braidConj_of_trivial (v : I → Kˣ) (w : List I) (x : A) :
    braidConj v (fun _ t => if t = 0 then (1 : A) else 0) (fun _ t => if t = 0 then (1 : A) else 0)
      (fun μ : I → ℤ => if μ = 0 then (1 : A) else 0) w x = x := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [braidConj] at ih ⊢
    rw [List.foldr_cons, ih, braidElt_of_trivial, braidElt_of_trivial, coordProj_of_trivial,
      coordProj_of_trivial]
    simp

/-- The product formula with trivial data on the first leg is its diagonal part, when the braid
elements of the second leg fix `1` under conjugation. -/
theorem rMatrix_trivial_left (χ : (I → ℤ) → (I → ℤ) → K) (v : I → Kˣ) (e' f' : I → ℕ → B)
    (P' : (I → ℤ) → B) (w : List I) (hf : ∀ i, f' i 0 = 1)
    (hconj : ∀ u : List I, braidConj v e' f' P' u 1 = 1) :
    rMatrixFormula χ v (fun _ t => if t = 0 then (1 : A) else 0) (fun _ t => if t = 0 then (1 : A) else 0)
        (fun μ : I → ℤ => if μ = 0 then (1 : A) else 0) e' f' P' w =
      ∑ᶠ x : (I → ℤ) × (I → ℤ), χ x.1 x.2 • ((if x.1 = 0 then (1 : A) else 0) ⊗ₜ[K] P' x.2) := by
  rw [rMatrixFormula, List.prod_eq_one, mul_one]
  intro z hz
  rw [List.mem_ofFn] at hz
  obtain ⟨r, rfl⟩ := hz
  rw [finsum_eq_single _ 0]
  · simp [braidConj_of_trivial, hf, hconj, Algebra.TensorProduct.one_def]
  · intro t ht
    simp [braidConj_of_trivial, ht]

/-- The product formula with trivial data on the second leg is its diagonal part, when the braid
elements of the first leg fix `1` under conjugation. -/
theorem rMatrix_trivial_right (χ : (I → ℤ) → (I → ℤ) → K) (v : I → Kˣ) (e f : I → ℕ → A)
    (P : (I → ℤ) → A) (w : List I) (he : ∀ i, e i 0 = 1)
    (hconj : ∀ u : List I, braidConj v e f P u 1 = 1) :
    rMatrixFormula χ v e f P (fun _ t => if t = 0 then (1 : B) else 0)
        (fun _ t => if t = 0 then (1 : B) else 0)
        (fun μ : I → ℤ => if μ = 0 then (1 : B) else 0) w =
      ∑ᶠ x : (I → ℤ) × (I → ℤ), χ x.1 x.2 • (P x.1 ⊗ₜ[K] (if x.2 = 0 then (1 : B) else 0)) := by
  rw [rMatrixFormula, List.prod_eq_one, mul_one]
  intro z hz
  rw [List.mem_ofFn] at hz
  obtain ⟨r, rfl⟩ := hz
  rw [finsum_eq_single _ 0]
  · simp [braidConj_of_trivial, he, hconj, Algebra.TensorProduct.one_def]
  · intro t ht
    simp [braidConj_of_trivial, ht]

end Data

section Trivial

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {K : Type*} [Field K]
  (s : Kˣ) (N : ℕ)

/-- Every vector of the trivial module has weight zero. -/
theorem weightVectors_trivialRep_zero : weightVectors C s (trivialRep C s N) 0 = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun x i => ?_
  simp [trivialRep_K]

/-- When the parameter is not a root of unity, the trivial module has no vector of a weight
other than zero. -/
theorem weightVectors_trivialRep_of_ne (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    {μ : I → ℤ} (hμ : μ ≠ 0) : weightVectors C s (trivialRep C s N) μ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  obtain ⟨i, hi⟩ : ∃ i, μ i ≠ 0 := by
    by_contra h
    exact hμ (funext fun j => by_contra fun hj => h ⟨j, hj⟩)
  have h1 := hx i
  rw [trivialRep_K, Matrix.one_mulVec] at h1
  have hz : (C.d i : ℤ) * μ i ≠ 0 := mul_ne_zero (by exact_mod_cast (C.d_pos i).ne') hi
  have hc : (s ^ C.index) ^ ((C.d i : ℤ) * μ i) ≠ 1 := by
    intro h
    have h2 : (s ^ C.index) ^ (((C.d i : ℤ) * μ i).natAbs) = 1 := by
      rcases Int.natAbs_eq ((C.d i : ℤ) * μ i) with e | e
      · rw [← zpow_natCast, ← e]
        exact h
      · rw [e, zpow_neg, inv_eq_one, zpow_natCast] at h
        exact h
    exact hq _ (Int.natAbs_ne_zero.mpr hz) h2
  have h3 : ((1 : K) - (((s ^ C.index) ^ ((C.d i : ℤ) * μ i) : Kˣ) : K)) • x = 0 := by
    rw [sub_smul, one_smul, ← h1, sub_self]
  refine (smul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr fun h => hc (Units.ext ?_))
  rw [← h]
  rfl

/-- The trivial module is the sum of its weight spaces. -/
theorem iSup_weightVectors_trivialRep : ⨆ μ, weightVectors C s (trivialRep C s N) μ = ⊤ :=
  eq_top_iff.mpr (le_iSup_of_le 0 (weightVectors_trivialRep_zero C s N).ge)

/-- When the parameter is not a root of unity, the weight projections of the trivial module are
the identity for the weight zero and zero for the other weights. -/
theorem weightProj_trivialRep (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1) (μ : I → ℤ) :
    weightProj C s (trivialRep C s N) μ = if μ = 0 then 1 else 0 := by
  have hW := iSup_weightVectors_trivialRep C s N
  split_ifs with h
  · subst h
    refine matrix_ext_of_mulVec fun x => ?_
    rw [weightProj_mulVec_of_mem hq hW (by rw [weightVectors_trivialRep_zero]; trivial),
      Matrix.one_mulVec]
  · refine matrix_ext_of_mulVec fun x => ?_
    have hx := weightProj_mulVec_mem (ρ := trivialRep C s N) μ x
    rw [weightVectors_trivialRep_of_ne C s N hq h, Submodule.mem_bot] at hx
    rw [hx, Matrix.zero_mulVec]

/-- The divided powers of `E_i` act on the trivial module by `1` for the zeroth and by `0` for
the others. -/
theorem trivialRep_dividedPower_E (v : Kˣ) (i : I) (t : ℕ) :
    trivialRep C s N (dividedPowerB v (Uq.E K (s ^ C.index) (RootDatum.rootLattice C) i) t) =
      if t = 0 then 1 else 0 := by
  rw [dividedPowerB, map_smul, map_pow, trivialRep_E]
  split_ifs with h
  · subst h
    simp [qFactorial_zero]
  · rw [zero_pow h, smul_zero]

/-- The divided powers of `F_i` act on the trivial module by `1` for the zeroth and by `0` for
the others. -/
theorem trivialRep_dividedPower_F (v : Kˣ) (i : I) (t : ℕ) :
    trivialRep C s N (dividedPowerB v (Uq.F K (s ^ C.index) (RootDatum.rootLattice C) i) t) =
      if t = 0 then 1 else 0 := by
  rw [dividedPowerB, map_smul, map_pow, trivialRep_F]
  split_ifs with h
  · subst h
    simp [qFactorial_zero]
  · rw [zero_pow h, smul_zero]

end Trivial

section Braiding

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {K : Type*} [Field K]
  {s : Kˣ} {ι : Type*} [Fintype ι] [DecidableEq ι]
  {ρ : Uq K (s ^ C.index) (RootDatum.rootLattice C) →ₐ[K] Matrix ι ι K}

/-- When the parameter is not a root of unity and the module is the sum of its weight spaces,
conjugation by the braid elements of the module fixes `1`. -/
theorem braidConj_one (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) (u : List I) :
    braidConj (fun i => (s ^ C.index) ^ C.d i) (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ) u 1 =
      1 := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [braidConj] at ih ⊢
    rw [List.foldr_cons, ih, mul_one]
    exact (braidElt_mul_braidElt_inv_matrix hq hW i).1

/-- The scaled weight form vanishes when its first argument is zero. -/
theorem scaledWeightForm_zero_left (ν : I → ℤ) : C.scaledWeightForm 0 ν = 0 := by
  simp [CartanDatum.scaledWeightForm]

/-- The scaled weight form vanishes when its second argument is zero. -/
theorem scaledWeightForm_zero_right (μ : I → ℤ) : C.scaledWeightForm μ 0 = 0 := by
  simp [CartanDatum.scaledWeightForm]

/-- **The braiding with the trivial module.**  When the parameter is not a root of unity and the
module `ρ` is the sum of its weight spaces, the braiding of `ρ` with a sum of `N` copies of the
trivial module, along a reduced word of the longest element, is the exchange of the two
factors. -/
theorem braiding_trivialRep_right (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {w : List I} (hw : C.IsLongestWord w) (N : ℕ) :
    braiding C s ρ (trivialRep C s N) w =
      (1 : Matrix (Fin N × ι) (Fin N × ι) K).submatrix id Prod.swap := by
  have hP : weightProj C s (trivialRep C s N) = fun μ => if μ = 0 then 1 else 0 :=
    funext (weightProj_trivialRep C s N hq)
  rw [braiding_of_isLongestWord hw, hP]
  simp only [trivialRep_dividedPower_E, trivialRep_dividedPower_F]
  have hR := rMatrix_trivial_left (A := Matrix (Fin N) (Fin N) K)
    (fun μ ν => ((s ^ C.scaledWeightForm μ ν : Kˣ) : K)) (fun i => (s ^ C.index) ^ C.d i)
    (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ) w
    (fun i => by rw [fDiv, dividedPower_zero, map_one]) (braidConj_one hq hW)
  unfold eDiv fDiv at hR
  rw [hR]
  have hfin := finite_setOf_weightProj_ne_zero (ρ := ρ) hq hW
  have hsum : (∑ᶠ x : (I → ℤ) × (I → ℤ), ((s ^ C.scaledWeightForm x.1 x.2 : Kˣ) : K) •
      ((if x.1 = 0 then (1 : Matrix (Fin N) (Fin N) K) else 0) ⊗ₜ[K] weightProj C s ρ x.2)) =
      1 := by
    have hsupp : (Function.support fun x : (I → ℤ) × (I → ℤ) =>
        ((s ^ C.scaledWeightForm x.1 x.2 : Kˣ) : K) •
          ((if x.1 = 0 then (1 : Matrix (Fin N) (Fin N) K) else 0) ⊗ₜ[K]
            weightProj C s ρ x.2)).Finite := by
      refine ((Set.finite_singleton (0 : I → ℤ)).prod hfin).subset ?_
      rintro ⟨μ, ν⟩ hx
      refine ⟨?_, ?_⟩
      · by_contra hμ
        exact hx (by simp [show μ ≠ 0 from hμ])
      · intro hν
        exact hx (by simp [show weightProj C s ρ ν = 0 from hν])
    rw [finsum_curry _ hsupp, finsum_eq_single _ (0 : I → ℤ)]
    · simp only [if_true, scaledWeightForm_zero_left, zpow_zero, Units.val_one, one_smul]
      have hmap := map_finsum (Algebra.TensorProduct.includeRight (R := K)
        (A := Matrix (Fin N) (Fin N) K) (B := Matrix ι ι K)).toLinearMap.toAddMonoidHom
        (f := fun ν => weightProj C s ρ ν) hfin
      simp only [LinearMap.toAddMonoidHom_coe, AlgHom.toLinearMap_apply,
        Algebra.TensorProduct.includeRight_apply] at hmap
      rw [← hmap, finsum_weightProj hq hW]
      rfl
    · intro μ hμ
      simp [hμ]
  rw [hsum, map_one]

/-- **The braiding of the trivial module with a module.**  When the parameter is not a root of
unity and the module `ρ` is the sum of its weight spaces, the braiding of a sum of `N` copies of
the trivial module with `ρ`, along a reduced word of the longest element, is the exchange of the
two factors. -/
theorem braiding_trivialRep_left (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hW : ⨆ μ, weightVectors C s ρ μ = ⊤) {w : List I} (hw : C.IsLongestWord w) (N : ℕ) :
    braiding C s (trivialRep C s N) ρ w =
      (1 : Matrix (ι × Fin N) (ι × Fin N) K).submatrix id Prod.swap := by
  have hP : weightProj C s (trivialRep C s N) = fun μ => if μ = 0 then 1 else 0 :=
    funext (weightProj_trivialRep C s N hq)
  rw [braiding_of_isLongestWord hw, hP]
  simp only [trivialRep_dividedPower_E, trivialRep_dividedPower_F]
  have hR := rMatrix_trivial_right (B := Matrix (Fin N) (Fin N) K)
    (fun μ ν => ((s ^ C.scaledWeightForm μ ν : Kˣ) : K)) (fun i => (s ^ C.index) ^ C.d i)
    (eDiv C s ρ) (fDiv C s ρ) (weightProj C s ρ) w
    (fun i => by rw [eDiv, dividedPower_zero, map_one]) (braidConj_one hq hW)
  unfold eDiv fDiv at hR
  rw [hR]
  have hfin := finite_setOf_weightProj_ne_zero (ρ := ρ) hq hW
  have hsum : (∑ᶠ x : (I → ℤ) × (I → ℤ), ((s ^ C.scaledWeightForm x.1 x.2 : Kˣ) : K) •
      (weightProj C s ρ x.1 ⊗ₜ[K] (if x.2 = 0 then (1 : Matrix (Fin N) (Fin N) K) else 0))) =
      1 := by
    have hsupp : (Function.support fun x : (I → ℤ) × (I → ℤ) =>
        ((s ^ C.scaledWeightForm x.1 x.2 : Kˣ) : K) •
          (weightProj C s ρ x.1 ⊗ₜ[K]
            (if x.2 = 0 then (1 : Matrix (Fin N) (Fin N) K) else 0))).Finite := by
      refine (hfin.prod (Set.finite_singleton (0 : I → ℤ))).subset ?_
      rintro ⟨μ, ν⟩ hx
      refine ⟨?_, ?_⟩
      · intro hμ
        exact hx (by simp [show weightProj C s ρ μ = 0 from hμ])
      · by_contra hν
        exact hx (by simp [show ν ≠ 0 from hν])
    have hinner : ∀ μ : I → ℤ, (∑ᶠ ν : I → ℤ, ((s ^ C.scaledWeightForm μ ν : Kˣ) : K) •
        (weightProj C s ρ μ ⊗ₜ[K] (if ν = 0 then (1 : Matrix (Fin N) (Fin N) K) else 0))) =
        weightProj C s ρ μ ⊗ₜ[K] (1 : Matrix (Fin N) (Fin N) K) := by
      intro μ
      rw [finsum_eq_single _ (0 : I → ℤ)]
      · simp only [if_true, scaledWeightForm_zero_right, zpow_zero, Units.val_one, one_smul]
      · intro ν hν
        simp [hν]
    rw [finsum_curry _ hsupp]
    simp only [hinner]
    have hmap := map_finsum (Algebra.TensorProduct.includeLeft (R := K) (S := K)
      (A := Matrix ι ι K) (B := Matrix (Fin N) (Fin N) K)).toLinearMap.toAddMonoidHom
      (f := fun μ => weightProj C s ρ μ) hfin
    simp only [LinearMap.toAddMonoidHom_coe, AlgHom.toLinearMap_apply,
      Algebra.TensorProduct.includeLeft_apply] at hmap
    rw [← hmap, finsum_weightProj hq hW]
    rfl
  rw [hsum, map_one]

end Braiding

end QuantumGroup
