import Canon.Lemmas.Homology.Staircase
import Canon.Lemmas.Soergel.Rasmussen.Concentrated
import Canon.Lemmas.Soergel.Rasmussen.Total

/-!
# The grading of Koszul chains by the exterior degree

A Koszul chain of a complex of bimodules on `n` strands is a family of elements indexed by the
sets of variables; its component of exterior degree `c` keeps the values at the sets of `c`
elements. The Koszul differential of Hochschild homology lowers the exterior degree by one, the
exterior multiplication by the operators `π_i` raises it by one, and the signed differential of
the complex preserves it.

## Main definitions and statements

* `Soergel.koszulComp`: the component of exterior degree `c` of a family, for an integer `c`.
* `Soergel.isBoundedGrading_koszulComp`: the components are the projections of a grading by the
  degrees `0, …, n`.
* `Soergel.BimoduleComplex.hochschildDiff_koszulComp`, `dMinus_koszulComp`,
  `vertSigned_koszulComp`: the three operators on components.
-/

noncomputable section

namespace Soergel

variable {k : Type} [CommRing k] {n : ℕ} {V : Type} [AddCommGroup V] [Module k V]

/-- The component of exterior degree `c` of a family indexed by the sets of indices, for an
integer `c`: the restriction `cardComp` to the sets of `c` elements, and zero when `c` is
negative. -/
def koszulComp (k : Type) [CommRing k] {n : ℕ} {V : Type} [AddCommGroup V] [Module k V] (c : ℤ) :
    (Finset (Fin n) → V) →ₗ[k] (Finset (Fin n) → V) :=
  if 0 ≤ c then cardComp k V c.toNat else 0

theorem koszulComp_apply (c : ℤ) (f : Finset (Fin n) → V) (I : Finset (Fin n)) :
    koszulComp k c f I = if (I.card : ℤ) = c then f I else 0 := by
  unfold koszulComp
  by_cases h0 : 0 ≤ c
  · rw [if_pos h0, cardComp_apply]
    by_cases hI : (I.card : ℤ) = c
    · rw [if_pos hI, if_pos (by omega)]
    · rw [if_neg hI, if_neg (by omega)]
  · rw [if_neg h0, if_neg (by omega)]
    rfl

/-- A family supported on the sets of `c` elements is its component of degree `c`. -/
theorem koszulComp_eq_self {c : ℤ} {f : Finset (Fin n) → V}
    (hf : ∀ I : Finset (Fin n), (I.card : ℤ) ≠ c → f I = 0) : koszulComp k c f = f := by
  funext I
  rw [koszulComp_apply]
  split_ifs with h
  · rfl
  · exact (hf I h).symm

/-- The component of degree `c` of a family that vanishes at the sets of `c` elements is
zero. -/
theorem koszulComp_eq_zero {c : ℤ} {f : Finset (Fin n) → V}
    (hf : ∀ I : Finset (Fin n), (I.card : ℤ) = c → f I = 0) : koszulComp k c f = 0 := by
  funext I
  rw [koszulComp_apply]
  split_ifs with h
  · exact hf I h
  · rfl

theorem koszulComp_apply_of_ne {c : ℤ} (f : Finset (Fin n) → V) {I : Finset (Fin n)}
    (h : (I.card : ℤ) ≠ c) : koszulComp k c f I = 0 := by
  rw [koszulComp_apply, if_neg h]

/-- There is no component of negative degree. -/
theorem koszulComp_eq_zero_of_neg {c : ℤ} (hc : c < 0) (f : Finset (Fin n) → V) :
    koszulComp k c f = 0 :=
  koszulComp_eq_zero fun I h => by
    have : (0 : ℤ) ≤ I.card := Int.natCast_nonneg _
    omega

/-- There is no component of degree above the number of indices. -/
theorem koszulComp_eq_zero_of_gt {c : ℤ} (hc : (n : ℤ) < c) (f : Finset (Fin n) → V) :
    koszulComp k c f = 0 :=
  koszulComp_eq_zero fun I h => by
    have h1 : I.card ≤ n := by simpa using Finset.card_le_univ I
    have : (I.card : ℤ) ≤ n := by exact_mod_cast h1
    omega

/-- The components of the degrees `0, …, n` are the projections of a grading. -/
theorem isBoundedGrading_koszulComp :
    LinearMap.IsBoundedGrading
      (fun c : ℕ => (koszulComp k (c : ℤ) : (Finset (Fin n) → V) →ₗ[k] Finset (Fin n) → V)) n where
  pr_pr c c' f := by
    funext I
    change koszulComp k (c : ℤ) (koszulComp k (c' : ℤ) f) I =
      (if c = c' then koszulComp k (c : ℤ) f else 0) I
    by_cases h : c = c'
    · subst h
      rw [if_pos rfl, koszulComp_apply]
      split_ifs with hI
      · rfl
      · rw [koszulComp_apply, if_neg hI]
    · rw [if_neg h, koszulComp_apply, koszulComp_apply, Pi.zero_apply]
      split_ifs with h1 h2
      · exact absurd (by exact_mod_cast h1.symm.trans h2) h
      · rfl
      · rfl
  sum_pr f := by
    funext I
    rw [Finset.sum_apply]
    simp only [koszulComp_apply, Nat.cast_inj]
    rw [Finset.sum_ite_eq, if_pos]
    rw [Finset.mem_range]
    have := Finset.card_le_univ I
    simp only [Fintype.card_fin] at this
    omega

/-- The contraction lowers the exterior degree by one. -/
theorem koszulDiff_koszulComp (θ : Fin n → V →ₗ[k] V) (c : ℤ) (f : Finset (Fin n) → V) :
    koszulDiff θ (koszulComp k c f) = koszulComp k (c - 1) (koszulDiff θ f) := by
  funext J
  rw [koszulDiff_apply', koszulComp_apply]
  split_ifs with h
  · rw [koszulDiff_apply']
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [koszulComp_apply, if_pos]
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi)]
    push_cast
    omega
  · refine Finset.sum_eq_zero fun i hi => ?_
    rw [koszulComp_apply, if_neg, map_zero, smul_zero]
    rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi)]
    push_cast
    omega

/-- The exterior multiplication raises the exterior degree by one. -/
theorem koszulWedge_koszulComp (π : Fin n → V →ₗ[k] V) (c : ℤ) (f : Finset (Fin n) → V) :
    koszulWedge π (koszulComp k c f) = koszulComp k (c + 1) (koszulWedge π f) := by
  funext I
  rw [koszulWedge_apply, koszulComp_apply]
  split_ifs with h
  · rw [koszulWedge_apply]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [koszulComp_apply, if_pos]
    have := Finset.card_erase_add_one hi
    omega
  · refine Finset.sum_eq_zero fun i hi => ?_
    rw [koszulComp_apply, if_neg, map_zero, smul_zero]
    have := Finset.card_erase_add_one hi
    omega

namespace BimoduleComplex

variable (M : BimoduleComplex k n) (N : ℕ)

/-- The Koszul differential of Hochschild homology lowers the exterior degree by one. -/
theorem hochschildDiff_koszulComp (c : ℤ) (f : Finset (Fin n) → M.carrier) :
    M.hochschildDiff (koszulComp k c f) = koszulComp k (c - 1) (M.hochschildDiff f) := by
  rw [hochschildDiff_eq, koszulDiff_koszulComp]

/-- The exterior multiplication by the operators `π_i` raises the exterior degree by one. -/
theorem dMinus_koszulComp (c : ℤ) (f : Finset (Fin n) → M.carrier) :
    M.dMinus N (koszulComp k c f) = koszulComp k (c + 1) (M.dMinus N f) :=
  koszulWedge_koszulComp _ c f

/-- The signed differential preserves the exterior degree. -/
theorem vertSigned_koszulComp (c : ℤ) (f : Finset (Fin n) → M.carrier) :
    M.vertSigned (koszulComp k c f) = koszulComp k c (M.vertSigned f) := by
  funext I
  rw [vertSigned_apply, koszulComp_apply, koszulComp_apply]
  split_ifs
  · rw [vertSigned_apply]
  · rw [map_zero, smul_zero]

/-- The Koszul differential carries the component of degree `c + 1` to that of degree `c`. -/
theorem hochschildDiff_koszulComp_succ (c : ℕ) (f : Finset (Fin n) → M.carrier) :
    M.hochschildDiff (koszulComp k ((c + 1 : ℕ) : ℤ) f) =
      koszulComp k (c : ℤ) (M.hochschildDiff f) := by
  rw [hochschildDiff_koszulComp, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]

/-- The Koszul differential kills the component of degree zero. -/
theorem hochschildDiff_koszulComp_zero (f : Finset (Fin n) → M.carrier) :
    M.hochschildDiff (koszulComp k ((0 : ℕ) : ℤ) f) = 0 := by
  rw [hochschildDiff_koszulComp, koszulComp_eq_zero_of_neg (by norm_num)]

/-- A boundary of the Koszul differential has no component of the top degree. -/
theorem koszulComp_top_hochschildDiff (f : Finset (Fin n) → M.carrier) :
    koszulComp k (n : ℤ) (M.hochschildDiff f) = 0 := by
  have h1 := M.hochschildDiff_koszulComp ((n : ℤ) + 1) f
  rw [add_sub_cancel_right, koszulComp_eq_zero_of_gt (by omega), map_zero] at h1
  exact h1.symm

/-- The exterior multiplication carries the component of degree `c` to that of degree
`c + 1`. -/
theorem dMinus_koszulComp_succ (c : ℕ) (f : Finset (Fin n) → M.carrier) :
    M.dMinus N (koszulComp k (c : ℤ) f) = koszulComp k ((c + 1 : ℕ) : ℤ) (M.dMinus N f) := by
  rw [dMinus_koszulComp, Nat.cast_add, Nat.cast_one]

/-- A chain supported on the sets of all the variables has no exterior product. -/
theorem dMinus_eq_zero_of_top {v : Finset (Fin n) → M.carrier}
    (hv : ∀ I : Finset (Fin n), (I.card : ℤ) ≠ n → v I = 0) : M.dMinus N v = 0 := by
  rw [← koszulComp_eq_self (k := k) hv, dMinus_koszulComp,
    koszulComp_eq_zero_of_gt (by omega)]

/-- The component of degree `c` of `dTotal N f`. -/
theorem koszulComp_dTotal (c : ℤ) (f : Finset (Fin n) → M.carrier) :
    koszulComp k c (M.dTotal N f) =
      M.dMinus N (koszulComp k (c - 1) f) + M.vertSigned (koszulComp k c f) := by
  rw [dTotal, LinearMap.add_apply, map_add, dMinus_koszulComp, vertSigned_koszulComp,
    sub_add_cancel]

/-- The component of degree `c` of `dKR N f`. -/
theorem koszulComp_dKR (c : ℤ) (f : Finset (Fin n) → M.carrier) :
    koszulComp k c (M.dKR N f) =
      M.hochschildDiff (koszulComp k (c + 1) f) + M.dMinus N (koszulComp k (c - 1) f) := by
  rw [dKR, LinearMap.add_apply, map_add, dMinus_koszulComp, hochschildDiff_koszulComp,
    sub_add_cancel, add_sub_cancel_right]

end BimoduleComplex

end Soergel
