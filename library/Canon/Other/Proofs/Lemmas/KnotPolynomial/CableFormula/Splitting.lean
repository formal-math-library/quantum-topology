import Canon.Other.Proofs.Lemmas.KnotPolynomial.TorusKnot.HighestWeight
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Splitting into irreducible modules

For a parameter that is not a root of unity, a finite weight module satisfying the commutator
relation of quantum `sl₂` is isomorphic to a direct sum of irreducible modules: the strings of a
basis of each space of highest weight vectors form a basis.

## Main results

* `Canon.QHolonomicity.WeightModule.exists_isomorphic_sum_irreducible`
-/

noncomputable section

open Matrix Finset

namespace Canon.QHolonomicity.WeightModule

variable {K : Type*} [Field K] {A : Kˣ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

/-- Some power of the raising operator kills every vector. -/
theorem exists_raise_pow_eq_zero (M : WeightModule K ι) : ∃ k : ℕ, M.raise ^ k = 0 := by
  obtain ⟨B, hB⟩ := (Set.finite_range M.wt).bddAbove
  obtain ⟨C, hC⟩ := (Set.finite_range M.wt).bddBelow
  refine ⟨(B - C).toNat + 1, Matrix.ext fun i j => by_contra fun h => ?_⟩
  have h' := M.wt_raise_pow _ i j h
  have := hB ⟨i, rfl⟩
  have := hC ⟨j, rfl⟩
  omega

/-- A map of modules has trivial kernel once it is injective on the vectors killed by raising. -/
theorem IsHom.injective_of_highest {M : WeightModule K ι} {N : WeightModule K κ}
    {g : Matrix κ ι K} (hg : IsHom M N g)
    (h : ∀ v, M.raise *ᵥ v = 0 → g *ᵥ v = 0 → v = 0) : Function.Injective g.mulVecLin := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  rw [mulVecLin_apply] at hv
  obtain ⟨k, hk⟩ := M.exists_raise_pow_eq_zero
  suffices ∀ j : ℕ, (M.raise ^ j) *ᵥ v = 0 → v = 0 from this k (by rw [hk, zero_mulVec])
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro hj
    refine ih (h _ (by rw [mulVec_mulVec, ← pow_succ']; exact hj) ?_)
    have hc : ∀ i : ℕ, g * M.raise ^ i = N.raise ^ i * g := fun i => by
      induction i with
      | zero => simp
      | succ i hi =>
        rw [pow_succ, pow_succ, ← Matrix.mul_assoc, hi, Matrix.mul_assoc, hg.2.1,
          Matrix.mul_assoc]
    rw [mulVec_mulVec, hc, ← mulVec_mulVec, hv, mulVec_zero]

/-- A vector of an irreducible module killed by raising is a multiple of the top vector. -/
theorem eq_zero_of_raise_irreducible (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1) {n : ℕ}
    {v : Fin n → K} (hv : (irreducible A n).raise *ᵥ v = 0) {j : Fin n} (hj : (j : ℕ) ≠ 0) :
    v j = 0 := by
  have h : ((irreducible A n).raise *ᵥ v) ⟨(j : ℕ) - 1, by omega⟩ = 0 := by rw [hv]; rfl
  have hs : ((irreducible A n).raise *ᵥ v) ⟨(j : ℕ) - 1, by omega⟩ =
      qNat (A ^ 2) j * qNat (A ^ 2) (n - j) * v j := by
    rw [mulVec, dotProduct, sum_eq_single j (fun x _ hx => ?_) (by simp)]
    · simp [irreducible, show (j : ℕ) - 1 + 1 = j by omega]
    · simp only [irreducible, of_apply]
      rw [if_neg fun e => hx (Fin.ext (by omega)), zero_mul]
  rw [hs] at h
  exact (mul_eq_zero.1 h).resolve_left
    (mul_ne_zero (qNat_sq_ne_zero hA hj) (qNat_sq_ne_zero hA (by omega)))

/-- The matrix of a bijective map has an inverse matrix. -/
theorem exists_inverse_of_bijective {g : Matrix κ ι K} (h : Function.Bijective g.mulVecLin) :
    ∃ f : Matrix ι κ K, g * f = 1 ∧ f * g = 1 := by
  set e := LinearEquiv.ofBijective g.mulVecLin h
  refine ⟨LinearMap.toMatrix' e.symm.toLinearMap, ?_, ?_⟩
  · conv_lhs => rw [← LinearMap.toMatrix'_toLin' g, ← LinearMap.toMatrix'_comp]
    rw [show Matrix.toLin' g ∘ₗ e.symm.toLinearMap = LinearMap.id from
      LinearMap.ext fun x => e.apply_symm_apply x, LinearMap.toMatrix'_id]
  · conv_lhs => rw [← LinearMap.toMatrix'_toLin' g, ← LinearMap.toMatrix'_comp]
    rw [show e.symm.toLinearMap ∘ₗ Matrix.toLin' g = LinearMap.id from
      LinearMap.ext fun x => e.symm_apply_apply x, LinearMap.toMatrix'_id]

/-- A finite module with the commutator relation is a sum of irreducible modules of dimensions at
most one more than a bound of the weights. -/
theorem exists_isomorphic_sum_irreducible (hA : ∀ n : ℕ, n ≠ 0 → (A : K) ^ n ≠ 1)
    (M : WeightModule K ι) (hM : M.HasCommutatorRelation A) {B : ℕ} (hB : ∀ i, M.wt i ≤ B) :
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (d : S → ℕ),
      Isomorphic (WeightModule.sum fun s => irreducible A (d s)) M ∧ ∀ s, d s ≤ B + 1 := by
  let S := Σ m : Fin (B + 1), Fin (Module.finrank K (M.highest ((m : ℕ) : ℤ)))
  let b : ∀ m : Fin (B + 1), Module.Basis _ K (M.highest ((m : ℕ) : ℤ)) := fun m =>
    Module.finBasis K (M.highest ((m : ℕ) : ℤ))
  let top : S → ι → K := fun s => (b s.1 s.2 : ι → K)
  have htop : ∀ s : S, top s ∈ M.highest ((s.1 : ℕ) : ℤ) := fun s => (b s.1 s.2).2
  let d : S → ℕ := fun s => (s.1 : ℕ) + 1
  choose G hG hGcol using fun s : S => exists_isHom_irreducible hA hM (htop s)
  let g : Matrix ι (Σ s, Fin (d s)) K := of fun i p => G p.1 i p.2
  have hblock : ∀ (P : ∀ s, Matrix (Fin (d s)) (Fin (d s)) K) i (p : Σ s, Fin (d s)),
      (g * blockDiagonal' P) i p = (G p.1 * P p.1) i p.2 := by
    intro P i p
    rw [Matrix.mul_apply, Fintype.sum_sigma, sum_eq_single p.1 (fun t _ ht => ?_) (by simp),
      Matrix.mul_apply]
    · exact sum_congr rfl fun x _ => by rw [← blockDiagonal'_apply_eq P p.1 x p.2]; rfl
    · exact sum_eq_zero fun x _ => by rw [blockDiagonal'_apply_ne P _ _ ht, mul_zero]
  have hgI : IsHom (WeightModule.sum fun s => irreducible A (d s)) M g := by
    refine ⟨fun i p h => (hG p.1).1 i p.2 h, Matrix.ext fun i p => ?_, Matrix.ext fun i p => ?_⟩
    · exact (hblock (fun s => (irreducible A (d s)).raise) i p).trans
        (congrFun₂ (hG p.1).2.1 i p.2)
    · exact (hblock (fun s => (irreducible A (d s)).lower) i p).trans
        (congrFun₂ (hG p.1).2.2 i p.2)
  refine ⟨S, inferInstance, inferInstance, d, ?_, fun s => by simp only [d]; omega⟩
  have hsurj : Function.Surjective g.mulVecLin := by
    rw [← LinearMap.range_eq_top, eq_top_iff]
    intro x _
    have hstr : ∀ (s : S) (j : ℕ), (M.lower ^ j) *ᵥ top s ∈ LinearMap.range g.mulVecLin := by
      intro s j
      rcases lt_or_ge j (d s) with hj | hj
      · refine ⟨Pi.single (⟨s, ⟨j, hj⟩⟩ : Σ s, Fin (d s)) 1, ?_⟩
        rw [mulVecLin_apply, mulVec_single_one]
        exact hGcol s ⟨j, hj⟩
      · rw [lower_pow_highest_eq_zero hA hM (htop s) (by simp only [d] at hj; omega)]
        exact zero_mem _
    have hhigh : ∀ (j : ℕ) (μ : ℤ), (M.highest μ).map (M.lower ^ j).mulVecLin ≤
        LinearMap.range g.mulVecLin := by
      intro j μ
      rintro _ ⟨h, hh, rfl⟩
      rcases eq_or_ne h 0 with rfl | h0
      · rw [map_zero]; exact zero_mem _
      obtain ⟨m, rfl, -, -⟩ := exists_eq_natCast_of_mem_highest hA hM hh h0
      obtain ⟨i, hi⟩ := exists_wt_eq_of_ne_zero hh.1 h0
      have hm : m < B + 1 := by have := hB i; omega
      have := (b ⟨m, hm⟩).sum_repr ⟨h, hh⟩
      rw [show h = ((⟨h, hh⟩ : M.highest ((m : ℕ) : ℤ)) : ι → K) from rfl, ← this,
        AddSubmonoidClass.coe_finsetSum, map_sum]
      refine Submodule.sum_mem _ fun k _ => ?_
      rw [Submodule.coe_smul, map_smul]
      exact Submodule.smul_mem _ _ (hstr ⟨⟨m, hm⟩, k⟩ j)
    rw [show x = ∑ i, x i • Pi.single i (1 : K) from pi_eq_sum_univ' x]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    have hi : Pi.single i (1 : K) ∈ M.weightVectors (M.wt i) := fun k hk =>
      Pi.single_eq_of_ne (fun e => hk (by rw [e])) _
    exact (iSup_le fun j => hhigh j _ : M.lowered (M.wt i) ≤ _)
      (weightVectors_le_lowered hA hM _ hi)
  have hinj : Function.Injective g.mulVecLin := by
    refine hgI.injective_of_highest fun v hv hgv => ?_
    have hzero : ∀ (s : S) (j : Fin (d s)), (j : ℕ) ≠ 0 → v ⟨s, j⟩ = 0 := by
      intro s j hj
      refine eq_zero_of_raise_irreducible hA (v := fun x => v ⟨s, x⟩) (funext fun x => ?_) hj
      refine Eq.trans ?_ (congrFun hv ⟨s, x⟩)
      simp only [WeightModule.sum, mulVec, dotProduct]
      rw [Fintype.sum_sigma, sum_eq_single s (fun t _ ht => sum_eq_zero fun y _ => by
        rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm ht), zero_mul]) (by simp)]
      simp [blockDiagonal'_apply_eq]
    have hsum : ∑ s : S, v ⟨s, ⟨0, Nat.succ_pos _⟩⟩ • top s = 0 := by
      rw [← hgv]
      funext i
      simp only [mulVec, dotProduct, g, of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Fintype.sum_sigma (fun p : Σ s, Fin (d s) => G p.1 i p.2 * v p)]
      refine sum_congr rfl fun s _ => ?_
      rw [sum_eq_single (⟨0, Nat.succ_pos _⟩ : Fin (d s)) (fun y _ hy => ?_) (by simp)]
      · rw [congrFun (hGcol s ⟨0, Nat.succ_pos _⟩) i]; simp [mul_comm]
      · rw [hzero s y fun e => hy (Fin.ext e), mul_zero]
    have hm : ∀ m : Fin (B + 1), ∑ k, v ⟨⟨m, k⟩, ⟨0, Nat.succ_pos _⟩⟩ • top ⟨m, k⟩ = 0 := by
      intro m
      funext i
      rw [Finset.sum_apply]
      by_cases hi : M.wt i = ((m : ℕ) : ℤ)
      · have := congrFun hsum i
        rw [Finset.sum_apply, Fintype.sum_sigma, sum_eq_single m (fun t _ ht => sum_eq_zero
          fun k _ => ?_) (by simp)] at this
        · exact this
        · rw [Pi.smul_apply, (htop ⟨t, k⟩).1 i fun e => ht (Fin.ext (by simp only at e; omega)),
            smul_zero]
      · exact sum_eq_zero fun k _ => by rw [Pi.smul_apply, (htop ⟨m, k⟩).1 i hi, smul_zero]
    funext p
    obtain ⟨⟨m, k⟩, j⟩ := p
    rcases eq_or_ne (j : ℕ) 0 with hj | hj
    · obtain rfl : j = ⟨0, Nat.succ_pos _⟩ := Fin.ext hj
      refine Fintype.linearIndependent_iff.1 (b m).linearIndependent
        (fun k => v ⟨⟨m, k⟩, ⟨0, Nat.succ_pos _⟩⟩) (Subtype.ext ?_) k
      rw [AddSubmonoidClass.coe_finsetSum]
      exact hm m
    · exact hzero _ j hj
  obtain ⟨f, hgf, hfg⟩ := exists_inverse_of_bijective ⟨hinj, hsurj⟩
  exact ⟨g, f, hgI, hgf, hfg⟩

end Canon.QHolonomicity.WeightModule

end
