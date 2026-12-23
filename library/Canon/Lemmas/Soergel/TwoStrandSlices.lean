import Canon.Lemmas.Soergel.TwoStrandHomology

/-!
# Complexes of the shape `B → B → ⋯ → B → R` on two strands

The minimal complex of the braid `σ_1^m` on two strands consists of `m` copies of the Soergel
bimodule `B = R ⊗_{R^s} R (1)` and of the polynomial ring `R`; its last map is the
multiplication and the other maps are alternately the multiplications by `x_0 ⊗ 1 - 1 ⊗ x_0` and
by `x_0 ⊗ 1 - 1 ⊗ x_1`.  This file computes the triply graded homology of every complex of this
shape, over any commutative ring.

* `Soergel.TwoStrand.Slices`: a presentation of a complex of graded bimodules as such a complex,
  by inclusions and projections of its terms.
* `Soergel.TwoStrand.Slices.HHH_cases`: the homology in each tridegree is zero, or that of one
  positive crossing (homological degree `0`), or the cokernel of the multiplication by
  `x_0 ⊗ 1 - 1 ⊗ x_1` on the Hochschild cohomology of `B` (even homological degrees strictly
  between `-m` and `0`), or the Hochschild cohomology of `B` (homological degree `-m`, `m` even).
* `Soergel.TwoStrand.Slices.free_HHH`, `Soergel.TwoStrand.Slices.finite_HHH`,
  `Soergel.TwoStrand.Slices.finrank_HHH`: it is free of finite rank, with the rank expressed
  by those of the two crossings and of the unknot.
-/

open scoped TensorProduct

namespace Soergel

open BimoduleComplex Crossing

namespace TwoStrand

variable (k : Type) [CommRing k]

/-- A presentation of a complex `M` of graded bimodules on two strands as a complex
`B → B → ⋯ → B → R` with `m` terms `B = R ⊗_{R^s} R (1)` and the polynomial ring `R` in
homological degree zero: the term number `l` sits in homological degree `-1 - l` and is shifted
by `2 l + 1` in the internal degree, the last map is the multiplication, and the other maps are
alternately the multiplications by `x_0 ⊗ 1 - 1 ⊗ x_0` and by `x_0 ⊗ 1 - 1 ⊗ x_1`. -/
structure Slices (M : BimoduleComplex k 2) (m : ℕ) where
  /-- The inclusion of the term number `l`. -/
  inc : ℕ → (soergel k 2 0).carrier →ₗ[k] M.carrier
  /-- The projection onto the term number `l`. -/
  pr : ℕ → M.carrier →ₗ[k] (soergel k 2 0).carrier
  /-- The inclusion of the term `R`. -/
  incR : (regular k 2).carrier →ₗ[k] M.carrier
  /-- The projection onto the term `R`. -/
  prR : M.carrier →ₗ[k] (regular k 2).carrier
  isBimodHom_inc : ∀ l < m,
    IsBimodHom (soergel k 2 0) M (2 * (l : ℤ) + 1) (-1 - (l : ℤ)) (inc l)
  isBimodHom_pr : ∀ l < m,
    IsBimodHom M (soergel k 2 0) (-(2 * (l : ℤ) + 1)) (-(-1 - (l : ℤ))) (pr l)
  isBimodHom_incR : IsBimodHom (regular k 2) M 0 0 incR
  isBimodHom_prR : IsBimodHom M (regular k 2) (-0) (-0) prR
  pr_inc : ∀ l < m, ∀ t, pr l (inc l t) = t
  prR_incR : ∀ f, prR (incR f) = f
  inc_pr : ∀ l < m, ∀ p, ∀ x ∈ M.piece p (-1 - (l : ℤ)), inc l (pr l x) = x
  incR_prR : ∀ p, ∀ x ∈ M.piece p 0, incR (prR x) = x
  piece_eq_bot : ∀ p b, 0 < b ∨ b < -(m : ℤ) → M.piece p b = ⊥
  d_inc_zero : 0 < m → ∀ t, M.d (inc 0 t) = incR (mulMap k 2 0 t)
  d_inc_succ_of_even : ∀ l, l + 1 < m → Even l → ∀ t,
    M.d (inc (l + 1) t) = inc l ((soergel k 2 0).theta 0 t)
  d_inc_succ_of_odd : ∀ l, l + 1 < m → Odd l → ∀ t,
    M.d (inc (l + 1) t) = inc l (unitMap k 2 0 (mulMap k 2 0 t))

namespace Slices

variable {k} {M : BimoduleComplex k 2} {m : ℕ} (S : Slices k M m)

include S in
/-- The triply graded homology vanishes outside the homological degrees `-m, …, 0`. -/
theorem subsingleton_HHH_of_lt (a j : ℤ) {b : ℤ} (hb : 0 < b ∨ b < -(m : ℤ)) :
    Subsingleton (HHH M a j b) :=
  HHH_subsingleton_of_piece M (S.piece_eq_bot _ _ hb)

/-- In homological degree zero the triply graded homology is that of one positive crossing. -/
noncomputable def equivPositive (hm : 0 < m) (a j : ℤ) :
    HHH M a j 0 ≃ₗ[k] HHH (positiveHM k 2 0) a j 0 :=
  (quotientRangeEquivHHH (M := M) (A := soergel k 2 0) (A' := regular k 2)
    (inc := S.inc 0) (hinc := S.isBimodHom_inc 0 hm) (pr := S.pr 0)
    (hpr := S.isBimodHom_pr 0 hm) (hpi := S.pr_inc 0 hm) (inc' := S.incR)
    (hinc' := S.isBimodHom_incR) (pr' := S.prR) (hpr' := S.isBimodHom_prR)
    (hpi' := S.prR_incR) (g := mulMap k 2 0) (hg := isBimodHom_mulMap k 2 0)
    (hgd := fun t => (S.d_inc_zero hm t).symm) (a - 1) j 0 a (-1) a 0 0
    (by norm_num) (by norm_num) (sub_add_cancel a 1) (add_zero 0) (add_zero a)
    (add_zero 0) (by norm_num)
    (by
      have h := S.inc_pr 0 hm
      rwa [show (-1 : ℤ) - ((0 : ℕ) : ℤ) = -1 by norm_num] at h)
    S.incR_prR
    (fun p => S.piece_eq_bot p _ (Or.inl (by norm_num)))).symm.trans
    (quotientRangeMulMapEquiv k (a - 1) j a (sub_add_cancel a 1))

include S in
/-- The triply graded homology vanishes in homological degree `-1`. -/
theorem subsingleton_HHH_neg_one (hm : 0 < m) (a j : ℤ) : Subsingleton (HHH M a j (-1)) :=
  subsingleton_HHH_of_injective_cohomologyMap (M := M) (A := soergel k 2 0) (A' := regular k 2)
    (inc := S.inc 0) (hinc := S.isBimodHom_inc 0 hm) (pr := S.pr 0)
    (hpr := S.isBimodHom_pr 0 hm) (hpi := S.pr_inc 0 hm) (inc' := S.incR)
    (hinc' := S.isBimodHom_incR) (pr' := S.prR) (hpr' := S.isBimodHom_prR)
    (hpi' := S.prR_incR) (g := mulMap k 2 0) (hg := isBimodHom_mulMap k 2 0)
    (hgd := fun t => (S.d_inc_zero hm t).symm) (a - 1) j 0 a (-1) a 0
    (by norm_num) (by norm_num) (sub_add_cancel a 1) (add_zero 0) (add_zero a)
    (by norm_num)
    (by
      have h := S.inc_pr 0 hm
      rwa [show (-1 : ℤ) - ((0 : ℕ) : ℤ) = -1 by norm_num] at h)
    (by
      have h := S.incR_prR
      rwa [show (0 : ℤ) = -1 + 1 by norm_num] at h)
    (cohomologyMap_mulMap_injective k (a - 1) j a (sub_add_cancel a 1))

include S in
/-- The triply graded homology vanishes in the homological degrees `-1 - l` with `l` even and
positive: the map out of the term number `l` is injective on Hochschild cohomology. -/
theorem subsingleton_HHH_of_even {l : ℕ} (hl : l + 1 < m) (ho : Odd l) (a j b : ℤ)
    (hb : 0 + (-1 - ((l + 1 : ℕ) : ℤ)) = b) : Subsingleton (HHH M a j b) :=
  subsingleton_HHH_of_injective_cohomologyMap (M := M) (A := soergel k 2 0)
    (A' := soergel k 2 0)
    (inc := S.inc (l + 1)) (hinc := S.isBimodHom_inc (l + 1) hl) (pr := S.pr (l + 1))
    (hpr := S.isBimodHom_pr (l + 1) hl) (hpi := S.pr_inc (l + 1) hl) (inc' := S.inc l)
    (hinc' := S.isBimodHom_inc l (by omega)) (pr' := S.pr l)
    (hpr' := S.isBimodHom_pr l (by omega)) (hpi' := S.pr_inc l (by omega))
    (g := unitMap k 2 0 ∘ₗ mulMap k 2 0) (hg := isBimodHom_unitMap_comp_mulMap k 2 0)
    (hgd := fun t => (S.d_inc_succ_of_odd l hl ho t).symm)
    (a - (2 * ((l + 1 : ℕ) : ℤ) + 1)) j 0 a b (a - (2 * ((l + 1 : ℕ) : ℤ) + 1) + 2) 0
    (sub_add_cancel a _) hb rfl (add_zero 0) (by push_cast; ring) (by push_cast at hb ⊢; omega)
    (by
      have h := S.inc_pr (l + 1) hl
      rwa [show (-1 : ℤ) - ((l + 1 : ℕ) : ℤ) = b by rw [← hb, zero_add]] at h)
    (by
      have h := S.inc_pr l (by omega)
      rwa [show (-1 : ℤ) - (l : ℤ) = b + 1 by push_cast at hb ⊢; omega] at h)
    (cohomologyMap_unitMap_comp_mulMap_injective k _ j _ rfl)

include S in
/-- The differential out of the homological degrees `-1 - l` with `l` odd induces the zero map
on Hochschild cohomology: on `B` the multiplication by `x_0 ⊗ 1 - 1 ⊗ x_0` does. -/
theorem hochschildMap_eq_zero_of_odd {l : ℕ} (hl : l < m) (ho : Odd l) (a j b : ℤ)
    (hb : 0 + (-1 - (l : ℤ)) = b) : M.hochschildMap a j b (b + 1) rfl = 0 := by
  obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by have := ho.pos; omega⟩
  have he : Even l' := by
    rcases Nat.even_or_odd l' with h | h
    · exact h
    · exact absurd ho (Nat.not_odd_iff_even.mpr h.add_one)
  exact hochschildMap_eq_zero_of_cohomologyMap_eq_zero (M := M) (A := soergel k 2 0)
    (A' := soergel k 2 0)
    (inc := S.inc (l' + 1)) (hinc := S.isBimodHom_inc (l' + 1) hl) (pr := S.pr (l' + 1))
    (hpr := S.isBimodHom_pr (l' + 1) hl) (hpi := S.pr_inc (l' + 1) hl) (inc' := S.inc l')
    (hinc' := S.isBimodHom_inc l' (by omega))
    (g := (soergel k 2 0).theta 0) (hg := isBimodHom_theta (soergel k 2 0) 0)
    (hgd := fun t => (S.d_inc_succ_of_even l' hl he t).symm)
    (a - (2 * ((l' + 1 : ℕ) : ℤ) + 1)) j 0 a b (a - (2 * ((l' + 1 : ℕ) : ℤ) + 1) + 2) 0
    (sub_add_cancel a _) hb rfl (add_zero 0) (by push_cast; ring) (by push_cast at hb ⊢; omega)
    (by
      have h := S.inc_pr (l' + 1) hl
      rwa [show (-1 : ℤ) - ((l' + 1 : ℕ) : ℤ) = b by rw [← hb, zero_add]] at h)
    (fun x => cohomologyMap_theta_zero (soergel k 2 0) _ j 0 _ rfl x)

/-- In the homological degrees `-1 - l` with `l` odd, below the lowest term, the triply graded
homology is the cokernel of the multiplication by `x_0 ⊗ 1 - 1 ⊗ x_1` on the Hochschild
cohomology of `B`. -/
noncomputable def equivQuotient {l : ℕ} (hl : l + 1 < m) (ho : Odd l) (a₀ j a₁ a b : ℤ)
    (h₀ : a₀ + 2 = a₁) (ha : a₁ + (2 * (l : ℤ) + 1) = a) (hb : 0 + (-1 - (l : ℤ)) = b) :
    ((soergel k 2 0).hochschildCohomology a₁ j 0 ⧸ LinearMap.range
      (cohomologyMap (M := soergel k 2 0) (N := soergel k 2 0) (unitMap k 2 0 ∘ₗ mulMap k 2 0)
        (isBimodHom_unitMap_comp_mulMap k 2 0) a₀ j 0 a₁ 0 h₀ (add_zero 0))) ≃ₗ[k]
      HHH M a j b :=
  quotientRangeEquivHHHOfEqZero (M := M) (A := soergel k 2 0) (A' := soergel k 2 0)
    (inc := S.inc (l + 1)) (hinc := S.isBimodHom_inc (l + 1) hl) (pr := S.pr (l + 1))
    (hpr := S.isBimodHom_pr (l + 1) hl) (hpi := S.pr_inc (l + 1) hl) (inc' := S.inc l)
    (hinc' := S.isBimodHom_inc l (by omega)) (pr' := S.pr l)
    (hpr' := S.isBimodHom_pr l (by omega)) (hpi' := S.pr_inc l (by omega))
    (g := unitMap k 2 0 ∘ₗ mulMap k 2 0) (hg := isBimodHom_unitMap_comp_mulMap k 2 0)
    (hgd := fun t => (S.d_inc_succ_of_odd l hl ho t).symm)
    a₀ j 0 a (b - 1) a₁ 0 b (by push_cast; omega) (by push_cast; omega) h₀ (add_zero 0) ha hb
    (sub_add_cancel b 1)
    (by
      have h := S.inc_pr (l + 1) hl
      rwa [show (-1 : ℤ) - ((l + 1 : ℕ) : ℤ) = b - 1 by push_cast; omega] at h)
    (by
      have h := S.inc_pr l (by omega)
      rwa [show (-1 : ℤ) - (l : ℤ) = b by rw [← hb, zero_add]] at h)
    (S.hochschildMap_eq_zero_of_odd (by omega) ho a j b hb)

/-- In the lowest homological degree `-m`, for `m` even, the triply graded homology is the
Hochschild cohomology of `B`. -/
noncomputable def equivTop {l : ℕ} (hl : l + 1 = m) (ho : Odd l) (a₁ j a b : ℤ)
    (ha : a₁ + (2 * (l : ℤ) + 1) = a) (hb : 0 + (-1 - (l : ℤ)) = b) :
    (soergel k 2 0).hochschildCohomology a₁ j 0 ≃ₗ[k] HHH M a j b :=
  sliceEquivHHH (S.inc l) (S.isBimodHom_inc l (by omega)) (S.pr l)
    (S.isBimodHom_pr l (by omega)) (S.pr_inc l (by omega)) a₁ j 0 a b ha hb
    (by
      have h := S.inc_pr l (by omega)
      rwa [show (-1 : ℤ) - (l : ℤ) = b by rw [← hb, zero_add]] at h)
    (fun p => S.piece_eq_bot p _ (Or.inr (by rw [← hl]; push_cast; omega)))
    (S.hochschildMap_eq_zero_of_odd (by omega) ho a j b hb)

include S in
/-- The triply graded homology of a complex `B → ⋯ → B → R` with `m ≥ 1` terms `B`, in each
tridegree: it vanishes, or it is that of a positive crossing (in homological degree zero), or
the cokernel of the multiplication by `x_0 ⊗ 1 - 1 ⊗ x_1` on the Hochschild cohomology of `B` (in
the even homological degrees strictly between `-m` and `0`), or the Hochschild cohomology of `B`
(in homological degree `-m`, for `m` even). -/
theorem HHH_cases (hm : 0 < m) (a j b : ℤ) :
    (Subsingleton (HHH M a j b) ∧ b ≠ 0 ∧ ¬(Even b ∧ -(m : ℤ) ≤ b ∧ b < 0)) ∨
    (b = 0 ∧ Nonempty (HHH M a j b ≃ₗ[k] HHH (positiveHM k 2 0) a j 0)) ∨
    (Even b ∧ -(m : ℤ) < b ∧ b < 0 ∧
      Nonempty (((soergel k 2 0).hochschildCohomology (a + 2 * b + 1) j 0 ⧸ LinearMap.range
        (cohomologyMap (M := soergel k 2 0) (N := soergel k 2 0)
          (unitMap k 2 0 ∘ₗ mulMap k 2 0) (isBimodHom_unitMap_comp_mulMap k 2 0)
          (a + 2 * b - 1) j 0 (a + 2 * b + 1) 0 (by ring) (add_zero 0))) ≃ₗ[k] HHH M a j b)) ∨
    (Even b ∧ b = -(m : ℤ) ∧
      Nonempty ((soergel k 2 0).hochschildCohomology (a + 2 * b + 1) j 0 ≃ₗ[k] HHH M a j b)) := by
  by_cases hb0 : b = 0
  · subst hb0
    exact Or.inr (Or.inl ⟨rfl, ⟨S.equivPositive hm a j⟩⟩)
  by_cases hpos : 0 < b
  · exact Or.inl ⟨S.subsingleton_HHH_of_lt a j (Or.inl hpos), hb0, fun h => by omega⟩
  by_cases hlt : b < -(m : ℤ)
  · exact Or.inl ⟨S.subsingleton_HHH_of_lt a j (Or.inr hlt), hb0, fun h => by omega⟩
  obtain ⟨l, hl⟩ : ∃ l : ℕ, b = -1 - (l : ℤ) := ⟨(-1 - b).toNat, by omega⟩
  subst hl
  have hlm : l < m := by omega
  rcases Nat.even_or_odd l with he | ho
  · refine Or.inl ⟨?_, hb0, fun h => ?_⟩
    · rcases Nat.eq_zero_or_pos l with rfl | hpos
      · have h := S.subsingleton_HHH_neg_one hm a j
        rwa [show (-1 : ℤ) = -1 - ((0 : ℕ) : ℤ) by norm_num] at h
      · obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
        have ho' : Odd l' := by
          rcases Nat.even_or_odd l' with h | h
          · exact absurd he (Nat.not_even_iff_odd.mpr h.add_one)
          · exact h
        exact S.subsingleton_HHH_of_even hlm ho' a j _ (zero_add _)
    · have h1 := h.1
      rw [Int.even_iff] at h1
      rw [Nat.even_iff] at he
      omega
  · have hev : Even (-1 - (l : ℤ)) := by
      rw [Int.even_iff]
      rw [Nat.odd_iff] at ho
      omega
    rcases Nat.lt_or_ge (l + 1) m with h | h
    · exact Or.inr (Or.inr (Or.inl ⟨hev, by omega, by omega,
        ⟨S.equivQuotient h ho (a + 2 * (-1 - (l : ℤ)) - 1) j (a + 2 * (-1 - (l : ℤ)) + 1) a
          (-1 - (l : ℤ)) (by ring) (by ring) (zero_add _)⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hev, by omega,
        ⟨S.equivTop (show l + 1 = m by omega) ho (a + 2 * (-1 - (l : ℤ)) + 1) j a
          (-1 - (l : ℤ)) (by ring) (zero_add _)⟩⟩))

include S in
/-- The triply graded homology of a complex `B → ⋯ → B → R` on two strands is free in every
tridegree. -/
theorem free_HHH (hm : 0 < m) (a j b : ℤ) : Module.Free k (HHH M a j b) := by
  rcases S.HHH_cases hm a j b with ⟨h, -, -⟩ | ⟨-, ⟨e⟩⟩ | ⟨-, -, -, ⟨e⟩⟩ | ⟨-, -, ⟨e⟩⟩
  · infer_instance
  · have := free_HHH_positiveHM k a j 0
    exact Module.Free.of_equiv e.symm
  · have := free_quotient_range_unitMap_comp_mulMap k (a + 2 * b - 1) j (a + 2 * b + 1)
      (by ring)
    exact Module.Free.of_equiv e
  · have := free_hochschildCohomology_soergel k (a + 2 * b + 1) j
    exact Module.Free.of_equiv e

include S in
/-- The triply graded homology of a complex `B → ⋯ → B → R` on two strands is finitely generated
in every tridegree. -/
theorem finite_HHH (hm : 0 < m) (a j b : ℤ) : Module.Finite k (HHH M a j b) := by
  rcases S.HHH_cases hm a j b with ⟨h, -, -⟩ | ⟨-, ⟨e⟩⟩ | ⟨-, -, -, ⟨e⟩⟩ | ⟨-, -, ⟨e⟩⟩
  · infer_instance
  · have := finite_HHH_positiveHM k a j 0
    exact Module.Finite.equiv e.symm
  · have := finite_quotient_range_unitMap_comp_mulMap k (a + 2 * b - 1) j (a + 2 * b + 1)
      (by ring)
    exact Module.Finite.equiv e
  · have := finite_hochschildCohomology_soergel k (a + 2 * b + 1) j
    exact Module.Finite.equiv e

include S in
/-- The ranks of the triply graded homology of a complex `B → ⋯ → B → R` with `m ≥ 1` terms `B`
on two strands, in terms of those of the two crossings and of the polynomial ring. -/
theorem finrank_HHH [Nontrivial k] (hm : 0 < m) (a j b : ℤ) :
    Module.finrank k (HHH M a j b) =
      if b = 0 then Module.finrank k (HHH (positiveHM k 2 0) a j 0)
      else if Even b ∧ -(m : ℤ) < b ∧ b < 0 then
        Module.finrank k (HHH (positiveHM k 2 0) (a + 2 * b) j 0) +
          Module.finrank k (HHH (negativeHM k 2 0) (a + 2 * b) j 1)
      else if Even b ∧ b = -(m : ℤ) then
        Module.finrank k (HHH (regular k 2) (a + 2 * b) j 0) +
          Module.finrank k (HHH (negativeHM k 2 0) (a + 2 * b) j 1)
      else 0 := by
  rcases S.HHH_cases hm a j b with ⟨h, h0, h1⟩ | ⟨h0, ⟨e⟩⟩ | ⟨hev, h1, h2, ⟨e⟩⟩ | ⟨hev, h1, ⟨e⟩⟩
  · rw [if_neg h0, if_neg (fun h' => h1 ⟨h'.1, h'.2.1.le, h'.2.2⟩),
      if_neg (fun h' => h1 ⟨h'.1, h'.2.ge, by omega⟩)]
    exact Module.finrank_zero_of_subsingleton
  · rw [if_pos h0, e.finrank_eq]
  · rw [if_neg (by omega), if_pos ⟨hev, h1, h2⟩, ← e.finrank_eq,
      finrank_quotient_range_unitMap_comp_mulMap, sub_add_cancel]
  · rw [if_neg (by omega), if_neg (fun h' => by omega), if_pos ⟨hev, h1⟩, ← e.finrank_eq,
      finrank_hochschildCohomology_soergel, add_sub_cancel_right]

end Slices

end TwoStrand

end Soergel
