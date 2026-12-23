import Canon.Lemmas.SmallIndexSubfactors.Obstructions.SelfPairedSpoke.Branches
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.SelfPairedSpoke.LowClick
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.SelfPairedSpoke.Overlaps
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.SelfPairedSpoke.Rotation
import Canon.Lemmas.SmallIndexSubfactors.Obstructions.SelfPairedSpoke.Turn

/-!
# The block of the click at the branch of the self-paired spoke

Let both principal graphs at index five be chains up to depth `4` with branches of weights
`3, 4, 4` there, such that the parts of the branches off the ideal of the next level are matched.
The overlaps of the corners fix the absolute values of the pairings of the click up to one factor,
the isometry of the click fixes the factor and makes the rows orthogonal, and the low combinations
give the sums of rows and columns. Four clicks are the rotation, which keeps the branch of weight
`3` apart from the others, and no block has these properties.

## Main results

* `SmallIndexSubfactors.exists_click_gram`: the click is an isometry, read in the branches.
* `SmallIndexSubfactors.false_of_spoke_families`: there are no such branches.
-/

open LambdaLattice
open scoped ComplexConjugate

namespace SmallIndexSubfactors

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄] {L : LambdaLattice 𝔄}
  {c₁ : ℕ → L.PrincipalVertex} {c₂ : ℕ → L.dual.PrincipalVertex}

/-- The trace of a projection is its own conjugate. -/
theorem conj_tr_of_isStarProjection {p : 𝔄} (hp : IsStarProjection p) :
    conj (L.tr p) = L.tr p := by
  obtain ⟨t, -, ht⟩ := L.exists_tr_eq_of_isStarProjection hp
  rw [ht, Complex.conj_ofReal]

/-- Branches are orthogonal for the trace. -/
theorem IsBranchFamily.tr_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {B : StarSubalgebra ℂ 𝔄}
    {I : Submodule ℂ 𝔄} {p : ι → 𝔄} (h : IsBranchFamily B I p) (i j : ι) :
    L.tr (p i * p j) = if i = j then L.tr (p i) else 0 := by
  split_ifs with hij
  · rw [hij, (h.minimal j).2.1.isIdempotentElem.eq]
  · rw [h.orth i j hij, map_zero]

/-- A branch of each graph behind the chains make a pair of branches. -/
theorem IsBranchFamily.isBranchPair {ι κ : Type*} [Fintype ι] [Fintype κ] {n : ℕ} {ν F : 𝔄}
    {P : ι → 𝔄} {Q : κ → 𝔄}
    (hν : L.IsChainTop (n - 1) ν) (hF : L.IsDualChainTop (n - 1) F)
    (hP : IsBranchFamily (L.alg 0 n) (L.basicIdeal n) P)
    (hQ : IsBranchFamily (L.alg 1 (n + 1)) (L.dualIdeal n) Q) (i : ι) (j : κ) :
    IsBranchPair L n ν F (P i) (Q j) where
  top := hν
  dual_top := hF
  r_mem := (hP.minimal i).1
  r_proj := (hP.minimal i).2.1
  r_ne := (hP.minimal i).2.2.1
  r_mul a ha := by
    have := congrArg star (hP.ideal_mul i _ (L.star_mem_basicIdeal ha))
    rwa [star_mul, star_star, (hP.minimal i).2.1.isSelfAdjoint.star_eq, star_zero] at this
  mul_r := hP.absorb i
  s_mem := (hQ.minimal j).1
  s_proj := (hQ.minimal j).2.1
  s_ne := (hQ.minimal j).2.2.1
  s_mul a ha := by
    have hs : star a ∈ L.dualIdeal n := by
      obtain ⟨b, hb, rfl⟩ := ha
      exact L.coe_mem_dualIdeal_iff.2 (L.dual.star_mem_basicIdeal hb)
    have := congrArg star (hQ.ideal_mul j _ hs)
    rwa [star_mul, star_star, (hQ.minimal j).2.1.isSelfAdjoint.star_eq, star_zero] at this
  mul_s := hQ.absorb j

/-- **The isometry of the click, read in the branches.** Off the branches the click of a branch of
the dual graph is its trace times one element, so the Gram matrix of the clicks is that of their
coefficients plus one multiple of the product of the traces. -/
theorem exists_click_gram {ι : Type*} [Fintype ι] {P Q : ι → 𝔄} (hc₁ : L.wgraph.IsChainOf 4 c₁)
    (hP : IsBranchFamily (L.alg 0 4) (L.basicIdeal 4) P)
    (hQ : IsBranchFamily (L.alg 1 5) (L.dualIdeal 4) Q) :
    ∃ D : ℂ, ∀ j k, (∑ i, L.tr (click L 0 4 (Q j) * P i) *
        conj (L.tr (click L 0 4 (Q k) * P i)) / L.tr (P i)) + D * (L.tr (Q j) * L.tr (Q k)) =
      ((L.modulus : ℂ)⁻¹ ^ 2) ^ 3 * L.tr (Q k * Q j) := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨j₀⟩⟩
  · exact ⟨0, fun j => (hι.false j).elim⟩
  set r : ι → ι → ℂ := fun j i => L.tr (click L 0 4 (Q j) * P i) / L.tr (P i) with hr
  set rest : ι → 𝔄 := fun j => click L 0 4 (Q j) - ∑ i, r j i • P i with hrest
  have hps : ∀ i, star (P i) = P i := fun i => (hP.minimal i).2.1.isSelfAdjoint.star_eq
  have hpsum : ∀ (c : ι → ℂ) i, P i * ∑ l, c l • P l = c i • P i := fun c i => by
    rw [Finset.mul_sum, Finset.sum_eq_single i
      (fun l _ hl => by rw [mul_smul_comm, hP.orth i l hl.symm, smul_zero])
      (fun hi => absurd (Finset.mem_univ i) hi), mul_smul_comm,
      (hP.minimal i).2.1.isIdempotentElem.eq]
  have hker : ∀ i j, P i * rest j = 0 := fun i j => by
    rw [hrest, mul_sub, hpsum, hP.mul_eq_smul_left L (click_mem 0 4 (Q j)) i, sub_self]
  set z := (L.tr (Q j₀))⁻¹ • rest j₀ with hz
  have hzero : ∀ i, P i * z = 0 := fun i => by rw [hz, mul_smul_comm, hker, smul_zero]
  have hrest' : ∀ j, rest j = L.tr (Q j) • z := by
    intro j
    set y := L.tr (Q j₀) • Q j - L.tr (Q j) • Q j₀ with hy
    obtain ⟨a, -, ha⟩ := exists_click_eq_sum hc₁ (fun i => (hP.minimal i).2.1) hP.absorb
      hP.one_sub_sum_mem (y := y)
      (sub_mem ((L.alg 1 5).smul_mem (hQ.minimal j).1 _)
        ((L.alg 1 5).smul_mem (hQ.minimal j₀).1 _))
      (fun l h2 h4 => by
        rw [hy, mul_sub, mul_smul_comm, mul_smul_comm, hQ.ideal_mul j _ (e_mem_dualIdeal h2 h4),
          hQ.ideal_mul j₀ _ (e_mem_dualIdeal h2 h4), smul_zero, smul_zero, sub_zero])
      (by simp only [hy, map_sub, map_smul, smul_eq_mul]; ring)
    set b : ι → ℂ := fun i => a i - (L.tr (Q j₀) * r j i - L.tr (Q j) * r j₀ i) with hb
    have he : L.tr (Q j₀) • rest j - L.tr (Q j) • rest j₀ = ∑ i, b i • P i := by
      simp only [hb, sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, ← ha, hy,
        hrest, map_sub, map_smul, smul_sub]
      abel
    have hb0 : ∀ i, b i • P i = 0 := fun i => by
      have h := congrArg (P i * ·) he
      simp only [mul_sub, mul_smul_comm, hker, smul_zero, sub_zero, hpsum] at h
      exact h.symm
    rw [Finset.sum_eq_zero fun i _ => hb0 i, sub_eq_zero] at he
    rw [hz, smul_smul, mul_comm, mul_smul, ← he, smul_smul, inv_mul_cancel₀ (hQ.tr_ne_zero j₀),
      one_smul]
  refine ⟨L.tr (star z * z), fun j k => ?_⟩
  have hj : click L 0 4 (Q j) = (∑ i, r j i • P i) + L.tr (Q j) • z := by
    rw [← hrest' j, hrest, add_sub_cancel]
  have hk : star (click L 0 4 (Q k)) = (∑ i, conj (r k i) • P i) + L.tr (Q k) • star z := by
    rw [show click L 0 4 (Q k) = (∑ i, r k i • P i) + L.tr (Q k) • z by
      rw [← hrest' k, hrest, add_sub_cancel], star_add, star_sum, star_smul, Complex.star_def,
      conj_tr_of_isStarProjection (hQ.minimal k).2.1]
    simp only [star_smul, hps, Complex.star_def]
  have hzero' : ∀ i, star z * P i = 0 := fun i => by
    have := congrArg star (hzero i)
    rwa [star_mul, hps, star_zero] at this
  have h1 : (∑ i, conj (r k i) • P i) * z = 0 := by
    simp [Finset.sum_mul, hzero]
  have h2 : star z * ∑ i, r j i • P i = 0 := by simp [Finset.mul_sum, hzero']
  have hiso := tr_star_click_mul_click (L := L) (i := 0) (k := 4) (by omega)
    (hQ.minimal k).1 (hQ.minimal j).1
  rw [hk, hj, (hQ.minimal k).2.1.isSelfAdjoint.star_eq] at hiso
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h1, h2, smul_zero, add_zero,
    zero_add, map_add, map_smul, smul_eq_mul] at hiso
  rw [show (4 - 1 : ℕ) = 3 from rfl] at hiso
  rw [← hiso, Finset.sum_mul, map_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, hpsum, smul_smul, map_smul, smul_eq_mul, hr]
    have := hP.tr_ne_zero (L := L) i
    simp only [map_div₀, conj_tr_of_isStarProjection (hP.minimal i).2.1]
    field_simp
  · ring

/-- **No self-paired spoke, on the branches.** At index five no standard λ-lattice has branches of
weights `3, 4, 4` behind the chains of both graphs whose parts off the ideal are matched. -/
theorem false_of_spoke_families (hst : L.IsStandard) (hd : L.modulus = √5)
    (hc₁ : L.wgraph.IsChainOf 4 c₁) (hc₂ : L.dual.wgraph.IsChainOf 4 c₂) {P Q : Fin 3 → 𝔄}
    (hP : IsBranchFamily (L.alg 0 4) (L.basicIdeal 4) P)
    (hQ : IsBranchFamily (L.alg 1 5) (L.dualIdeal 4) Q)
    (hPtr : ∀ i, L.tr (P i) = spokeWeight i / 25) (hQtr : ∀ j, L.tr (Q j) = spokeWeight j / 25)
    (hoff : ∀ i j, L.tr ((P i - L.wenzl 4 (c₁ 3).2.out.1 (P i)) *
      (Q j - L.wenzl 1 (c₁ 3).2.out.1 (Q j))) = if i = j ∧ i ≠ 0 then 1 / 25 else 0) :
    False := by
  set ν := (c₁ 3).2.out.1 with hνdef
  set F : 𝔄 := Subtype.val ((c₂ 3).2.out.1) with hFdef
  have hν : L.IsChainTop 3 ν := L.isChainTop_of_isChainOf hc₁ (by omega)
  have hF : L.IsDualChainTop 3 F :=
    IsChainTop.isDualChainTop L (L.dual.isChainTop_of_isChainOf hc₂ (by omega))
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hd5 : (L.modulus : ℂ) ^ 2 = 5 := by rw [hd]; exact_mod_cast congrArg Complex.ofReal h5
  have hτ : (L.modulus : ℂ)⁻¹ ^ 2 = 1 / 5 := by rw [inv_pow, hd5, one_div]
  have hFt : L.tr F = 3 / 5 := by
    have hg : L.dual.wgraph.IsGraded L.modulus := by
      have := L.dual.isGraded_wgraph (L.dual_isStandard hst)
      rwa [L.dual_modulus] at this
    rw [hFdef, L.tr_coe_out_of_isChainOf hg hc₂ (by omega : 3 < 4), hd,
      GapArithmetic.cheb_add_two, GapArithmetic.cheb_two, GapArithmetic.cheb_one]
    rw [show (√5 * (√5 ^ 2 - 1) - √5) / √5 ^ 3 = (3 / 5 : ℝ) by
      rw [pow_succ √5 2, h5]; field_simp; norm_num]
    norm_num
  -- the branches in pairs
  have hpair : ∀ i j, IsBranchPair L 4 ν F (P i) (Q j) :=
    IsBranchFamily.isBranchPair hν hF hP hQ
  set g : Fin 3 → Fin 3 → ℂ := fun j i => L.tr (click L 0 4 (Q j) * P i) with hg
  have hcell : ∀ j i, g j i = 5 * L.tr (Q j * L.asc 0 4 * P i) := fun j i => by
    rw [hg, ← hd5]
    exact tr_click_mul (Q j) (hP.minimal i).1
  -- the absolute values up to one factor
  obtain ⟨K, hK⟩ := exists_tr_cell_mul_conj (L := L) (n := 4) (F := F) (by omega) hν
  have hmod : ∀ j i, g j i * conj (g j i) = K / 9375 * (spokeModuli j i : ℂ) := fun j i => by
    rw [hcell, map_mul (starRingEnd ℂ), map_ofNat,
      show ∀ a : ℂ, 5 * a * (5 * conj a) = 25 * (a * conj a) from fun a => by ring,
      hK _ _ (hpair i j), tr_wenzl_mul_wenzl (by omega) (hpair i j), hoff, hFt, hPtr, hQtr]
    fin_cases i <;> fin_cases j <;> simp [spokeWeight, spokeModuli, Fin.ext_iff] <;> ring
  -- the isometry
  obtain ⟨D, hD⟩ := exists_click_gram hc₁ hP hQ
  have hgram : ∀ j k, 25 * (∑ i, g j i * conj (g k i) / spokeWeight i) +
      D / 625 * (spokeWeight j * spokeWeight k) =
      if j = k then spokeWeight j / 3125 else 0 := fun j k => by
    have h := hD j k
    simp only [hPtr, hQtr, hQ.tr_mul, hτ] at h
    convert h using 1
    · rw [Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by rw [hg, div_div_eq_mul_div]; ring
      · ring
    · split_ifs with h1 h2 h2
      · subst h1; ring
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · ring
  have hKD : K / 9375 = 1 / 3515625 ∧ D / 625 = 100 / 3515625 := by
    have e0 := hgram 0 0
    have e1 := hgram 1 1
    simp only [Fin.sum_univ_three, hmod] at e0 e1
    simp [spokeWeight, spokeModuli] at e0 e1
    constructor
    · linear_combination (16 / 13500 : ℂ) * e0 - (9 / 13500 : ℂ) * e1
    · linear_combination -(2900 / 13500 : ℂ) * e0 + (2475 / 13500 : ℂ) * e1
  rw [hKD.1] at hmod
  rw [hKD.2] at hgram
  set γ : Fin 3 → Fin 3 → ℂ := fun j i => 1875 * g j i with hγ
  have hnorm : ∀ j i, Complex.normSq (γ j i) = spokeModuli j i := fun j i => by
    have h := hmod j i
    apply Complex.ofReal_injective
    rw [← Complex.mul_conj]
    simp only [hγ, map_mul, map_ofNat]
    linear_combination (3515625 : ℂ) * h
  have horth : ∀ j k, ∑ i, γ j i * conj (γ k i) / spokeWeight i =
      (if j = k then 45 * spokeWeight j else 0) - 4 * spokeWeight j * spokeWeight k := by
    intro j k
    have e : ∑ i, γ j i * conj (γ k i) / spokeWeight i =
        3515625 * ∑ i, g j i * conj (g k i) / spokeWeight i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [hγ, map_mul, map_ofNat]; ring
    have h := hgram j k
    rw [e]
    split_ifs at h ⊢ <;> linear_combination (140625 : ℂ) * h
  -- the sums
  obtain ⟨κ, hκ⟩ := exists_tr_sum_mul_click hc₁ hP.one_sub_sum_mem (fun j => (hQ.minimal j).1)
    (fun j => hQ.ideal_mul j) fun j => hQ.tr_ne_zero j
  obtain ⟨κ', hκ'⟩ := exists_tr_sum_mul_click_shift hc₂ hQ.one_sub_sum_mem
    (fun i => (hP.minimal i).1) (fun i => hP.ideal_mul i) fun i => hP.tr_ne_zero i
  have hadj : ∀ i j, L.tr (click L 1 4 (L.shift (P i)) * Q j) = g j i := fun i j =>
    tr_click_shift_mul (hP.minimal i).1 (hQ.minimal j).1
  have hrow : ∀ j, ∑ i, γ j i = 75 * κ * spokeWeight j := fun j => by
    have h := hκ j
    rw [L.tr_mul_comm, Finset.mul_sum, map_sum, hQtr] at h
    simp only [hγ, ← Finset.mul_sum, hg, h]
    ring
  have hcol : ∀ i, ∑ j, γ j i = 75 * κ' * spokeWeight i := fun i => by
    have h := hκ' i
    rw [L.tr_mul_comm, Finset.mul_sum, map_sum, hPtr] at h
    simp only [hadj] at h
    simp only [hγ, ← Finset.mul_sum, h]
    ring
  have hκκ : 75 * κ' = 75 * κ := by
    have h := Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := γ)
    simp only [hrow, hcol] at h
    simp [Fin.sum_univ_three, spokeWeight] at h
    linear_combination -(1 / 11 : ℂ) * h
  simp only [hκκ] at hcol
  -- the rotation keeps the branch of weight three apart
  set G : 𝔄 →ₗ[ℂ] 𝔄 := (click L 1 4).comp L.shiftHom.toAlgHom.toLinearMap with hG
  have hsub : P 1 - P 2 ∈ L.alg 0 4 := sub_mem (hP.minimal 1).1 (hP.minimal 2).1
  have hrot : ∀ i, i ≠ 0 → L.tr (rotation L 4 (P i) * P 0) = 0 := fun i hi =>
    tr_rotation_mul_eq_zero hst (by decide) (hP.minimal 0) (hP.minimal i) (hP.absorb 0) (by
      rw [hPtr, hPtr]
      fin_cases i <;> simp [spokeWeight] at hi ⊢)
  have hm : (1 / 25 : ℂ) ≠ 0 := by norm_num
  have hs : (1 / 1875 : ℂ) ≠ 0 := by norm_num
  refine false_of_spoke_block hnorm hrow hcol horth 0 ?_
  rw [zero_mul]
  refine blockTurn_blockTurn_eq_zero L.tr (P := P) (Q := Q) (F := click L 0 4) (G := G) hm hs
    ?_ ?_ ?_ ?_ hadj (fun j i => by change g j i = _; rw [hγ]; ring) ?_
  · intro i j
    rw [hP.tr_mul, hPtr, one_div_mul_eq_div]
  · intro i j
    rw [hQ.tr_mul, hQtr, one_div_mul_eq_div]
  · intro c hc
    have ht : L.tr (∑ j, c j • Q j) = 0 := by
      simp only [map_sum, map_smul, smul_eq_mul, hQtr]
      linear_combination (1 / 25 : ℂ) * hc +
        (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring :
          ∑ j, c j * (spokeWeight j / 25) = (1 / 25 : ℂ) * ∑ j, spokeWeight j * c j)
    obtain ⟨r, hr, hr'⟩ := exists_click_eq_sum hc₁ (fun i => (hP.minimal i).2.1) hP.absorb
      hP.one_sub_sum_mem (sum_mem fun j _ => (L.alg 1 5).smul_mem (hQ.minimal j).1 _)
      (fun k h2 h4 => by simp [Finset.mul_sum, hQ.ideal_mul _ _ (e_mem_dualIdeal h2 h4)]) ht
    refine ⟨r, ?_, hr'⟩
    simp only [hPtr, mul_div_assoc', ← Finset.sum_div, div_eq_zero_iff] at hr
    rcases hr with hr | hr
    · rw [← hr]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · norm_num at hr
  · intro c hc
    have ht : L.tr (∑ i, c i • P i) = 0 := by
      simp only [map_sum, map_smul, smul_eq_mul, hPtr]
      linear_combination (1 / 25 : ℂ) * hc +
        (by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring :
          ∑ i, c i * (spokeWeight i / 25) = (1 / 25 : ℂ) * ∑ i, spokeWeight i * c i)
    obtain ⟨r, hr, hr'⟩ := exists_click_shift_eq_sum hc₂ (fun j => (hQ.minimal j).2.1) hQ.absorb
      hQ.one_sub_sum_mem (sum_mem fun i _ => (L.alg 0 4).smul_mem (hP.minimal i).1 _)
      (fun k h1 h4 => by simp [Finset.mul_sum, hP.ideal_mul _ _ (e_mem_basicIdeal h1 h4)]) ht
    refine ⟨r, ?_, hr'⟩
    simp only [hQtr, mul_div_assoc', ← Finset.sum_div, div_eq_zero_iff] at hr
    rcases hr with hr | hr
    · rw [← hr]; exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · norm_num at hr
  · change L.tr (click L 0 4 (click L 1 4 (L.shift
      (click L 0 4 (click L 1 4 (L.shift (P 1 - P 2)))))) * P 0) = 0
    rw [click_click_shift_twice hst hsub, smul_mul_assoc, map_smul,
      show rotation L 4 (P 1 - P 2) = rotation L 4 (P 1) - rotation L 4 (P 2) from
        (rotationLinear L 4).map_sub _ _, sub_mul, map_sub, hrot 1 (by decide),
      hrot 2 (by decide), sub_zero, smul_zero]

end SmallIndexSubfactors
