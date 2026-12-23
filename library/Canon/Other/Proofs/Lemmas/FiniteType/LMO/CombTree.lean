import Canon.Other.Proofs.Lemmas.FiniteType.LMO.Descents
import Mathlib.Tactic.Abel

/-!
# The comb trees behave like a solid circle

Exchanging two neighbouring legs of `T_{k+3}` changes it by `T_{k+2}` with a vertex grafted at that
place, the STU relation, and `T_{k+2}` is invariant under rotation (Le, Murakami and Ohtsuki,
Propositions 2.6 and 2.7).
-/

namespace Canon.FiniteType.LMO

open LeggedGraph

variable {R : Type} [CommRing R] {k : ℕ}

/-- The inner legs are the numbers between the first and the last. -/
theorem inner_cases {motive : Fin (k + 2) → Prop} (zero : motive 0)
    (inner : ∀ j : Fin k, motive j.castSucc.succ) (last : motive (Fin.last (k + 1))) :
    ∀ i, motive i := by
  intro i
  induction i using Fin.lastCases with
  | last => exact last
  | cast i =>
    induction i using Fin.cases with
    | zero => exact zero
    | succ j => exact inner j

/-- An inner number moves as under the permutation of the inner numbers. -/
@[simp] theorem fixEnds_inner (τ : Equiv.Perm (Fin k)) (j : Fin k) :
    fixEnds τ j.castSucc.succ = (τ j).castSucc.succ :=
  Equiv.Perm.viaFintypeEmbedding_apply_image τ ((Fin.castSuccEmb.trans (Fin.succEmb (k + 1)))) j

/-- The first leg stays. -/
@[simp] theorem fixEnds_zero (τ : Equiv.Perm (Fin k)) : fixEnds τ 0 = 0 := by
  refine Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ ?_
  rintro ⟨j, hj⟩
  simp [Fin.ext_iff] at hj

/-- The last leg stays. -/
@[simp] theorem fixEnds_last (τ : Equiv.Perm (Fin k)) :
    fixEnds τ (Fin.last (k + 1)) = Fin.last (k + 1) := by
  refine Equiv.Perm.viaFintypeEmbedding_apply_notMem_range _ _ ?_
  rintro ⟨j, hj⟩
  simp [Fin.ext_iff] at hj
  omega

/-- Keeping the ends respects products. -/
theorem fixEnds_mul (τ σ : Equiv.Perm (Fin k)) : fixEnds (τ * σ) = fixEnds τ * fixEnds σ := by
  refine Equiv.ext fun i => ?_
  induction i using inner_cases <;> simp

/-- Keeping the ends respects the identity. -/
theorem fixEnds_one : fixEnds (1 : Equiv.Perm (Fin k)) = 1 := by
  refine Equiv.ext fun i => ?_
  induction i using inner_cases <;> simp

/-- An exchange of inner numbers is an exchange of legs. -/
theorem fixEnds_swap (a b : Fin k) :
    fixEnds (Equiv.swap a b) = Equiv.swap a.castSucc.succ b.castSucc.succ := by
  refine Equiv.ext fun i => ?_
  induction i using inner_cases with
  | zero =>
    rw [fixEnds_zero, Equiv.swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff]
  | inner j =>
    rw [fixEnds_inner]
    exact (Function.Injective.swap_apply
      ((Fin.succ_injective _).comp (Fin.castSucc_injective _)) a b j).symm
  | last =>
    rw [fixEnds_last, Equiv.swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff] <;> omega

/-- Renumbering twice is renumbering by the product. -/
theorem mapLegsCls_mul {L : Type} [Fintype L] (π σ : Equiv.Perm L) (u : LeggedSpace R L) :
    mapLegsCls R π (mapLegsCls R σ u) = mapLegsCls R (π * σ) u := by
  rw [mapLegsCls_trans]
  rfl

/-- Renumbering by an involution twice changes nothing. -/
theorem mapLegsCls_swap_swap {L : Type} [Fintype L] [DecidableEq L] (a b : L)
    (u : LeggedSpace R L) :
    mapLegsCls R (Equiv.swap a b) (mapLegsCls R (Equiv.swap a b) u) = u := by
  rw [mapLegsCls_mul, Equiv.swap_mul_self]
  exact mapLegsCls_refl u

/-- A graft at the second of the first two legs is a graft at the first, moved cyclically. -/
theorem graftCls_one (u : LeggedSpace R (Fin (k + 2))) :
    graftCls R 1 u = mapLegsCls R (Equiv.swap 0 1 * Equiv.swap 1 2)
      (graftCls R 0 (mapLegsCls R (Equiv.swap 0 1) u)) := by
  rw [mapLegsCls_graftCls (π := Equiv.swap 0 1)
    (π' := Equiv.swap 0 1 * Equiv.swap 1 2), Equiv.swap_apply_left, mapLegsCls_swap_swap]
  · intro j
    rw [Equiv.swap_apply_left, Equiv.Perm.mul_apply]
    apply Fin.ext
    simp only [Equiv.swap_apply_def]
    grind [Fin.succAbove, Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
  · rw [Equiv.swap_apply_left, Equiv.Perm.mul_apply, Fin.castSucc_zero,
      show Equiv.swap 1 2 (0 : Fin (k + 1 + 2)) = 0 from Equiv.swap_apply_of_ne_of_ne
        (by simp) (by simp [Fin.ext_iff, Nat.mod_eq_of_lt (show 2 < k + 1 + 2 by omega)]),
      Equiv.swap_apply_left, Fin.castSucc_one]

/-- A strut is the same read from either leg. -/
theorem swap_strut :
    mapLegsCls R (Equiv.swap (0 : Fin 2) 1) (cls R strut) = cls R strut := by
  rw [mapLegsCls_cls]
  congr 1
  refine eq_of_mate fun p => ?_
  rcases p with ⟨v, i⟩ | l
  · exact v.elim
  · fin_cases l <;> rfl

/-- The two grafts on a strut agree. -/
theorem graftCls_one_strut : graftCls R 1 (cls R strut) = graftCls R 0 (cls R strut) := by
  have h : attachCls R (1 : Fin 2) (cls R strut) = -attachCls R (0 : Fin 2) (cls R strut) := by
    have hs := attach_mate_other strut (.inr 0 : LeggedPort Empty (Fin 2))
    rw [show strut.mate (.inr 0) = (.inr 1 : LeggedPort Empty (Fin 2)) from rfl] at hs
    rw [attachCls_cls, attachCls_cls, attachValue, attachValue, hs, cls_atVertex,
      show Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1) = -1 by decide]
    simp
  rw [graftCls_apply 1, h, map_neg,
    show graftEquiv (1 : Fin 2) = (graftEquiv (0 : Fin 2)).trans
      (Equiv.swap (0 : Fin 2).castSucc (0 : Fin 2).succ) from Equiv.ext (by decide),
    ← mapLegsCls_trans, ← graftCls_apply, swap_graftCls, neg_neg]

/-- A comb can be extended at its first leg. -/
theorem graftCls_zero_comb : ∀ k, graftCls R 0 (comb R k) = comb R (k + 1)
  | 0 => (graftCls_one_strut (R := R)).symm
  | k + 1 => by
    rw [comb, comb, comb]
    refine Eq.trans ?_ (congrArg (graftCls R (Fin.last (k + 1 + 1))) (graftCls_zero_comb k))
    exact (graftCls_comm (p := Fin.last (k + 1)) (q := 0) (by simp [Fin.lt_def]) _).symm

/-- The first two legs of a comb form an antisymmetric pair. -/
theorem swap_first_comb :
    mapLegsCls R (Equiv.swap 0 1) (comb R (k + 1)) = -comb R (k + 1) := by
  have h := swap_graftCls (R := R) 0 (comb R k)
  rwa [graftCls_zero_comb] at h

/-- The last two legs of a comb form an antisymmetric pair. -/
theorem swap_last_comb :
    mapLegsCls R (Equiv.swap (Fin.last (k + 1)).castSucc (Fin.last (k + 1)).succ)
      (comb R (k + 1)) = -comb R (k + 1) :=
  swap_graftCls (R := R) (Fin.last (k + 1)) (comb R k)

/-- The STU relation at inner legs of combs. -/
theorem comb_stu : ∀ (k : ℕ) (p : Fin (k + 2)), p ≠ 0 → p ≠ Fin.last (k + 1) →
    comb R (k + 1) - mapLegsCls R (Equiv.swap p.castSucc p.succ) (comb R (k + 1)) =
      graftCls R p (comb R k)
  | 0, p, h0, h1 => by fin_cases p <;> simp at h0 h1
  | k + 1, p, h0, h1 => by
    induction p using Fin.lastCases with
    | last => exact absurd rfl h1
    | cast q =>
      show graftCls R (Fin.last (k + 2)) (comb R (k + 1)) - _ = _
      by_cases hq : q = Fin.last (k + 1)
      · subst hq
        have h := graftCls_stu (R := R) (Fin.last (k + 1)) (comb R k)
        rw [Fin.succ_last, ← comb] at h
        rw [Fin.succ_castSucc]
        exact h
      · have hq0 : q ≠ 0 := fun e => h0 (by rw [e]; rfl)
        have hql : q < Fin.last (k + 1) := Fin.lt_last_iff_ne_last.2 hq
        have hc : mapLegsCls R (Equiv.swap q.castSucc.castSucc q.castSucc.succ)
            (graftCls R (Fin.last (k + 2)) (comb R (k + 1))) =
            graftCls R (Fin.last (k + 2))
              (mapLegsCls R (Equiv.swap q.castSucc q.succ) (comb R (k + 1))) := by
          rw [mapLegsCls_graftCls (π := Equiv.swap q.castSucc q.succ),
            Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
              (by simp [Fin.ext_iff]; omega)]
          · intro j
            apply Fin.ext
            simp only [Equiv.swap_apply_def]
            grind [Fin.succAbove, Fin.ext_iff]
          · rw [Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
              (by simp [Fin.ext_iff]; omega), Equiv.swap_apply_of_ne_of_ne
              (by simp [Fin.ext_iff]; omega) (by simp [Fin.ext_iff]; omega)]
        rw [show comb R (k + 1 + 1) = graftCls R (Fin.last (k + 2)) (comb R (k + 1)) from rfl, hc,
          ← map_sub, comb_stu k q hq0 hq,
          ← Fin.succ_last, graftCls_comm hql]
        rfl

/-! ### Sums over inner renumberings -/

/-- The sum of all renumberings of the inner legs. -/
noncomputable def innerSum : LeggedSpace R (Fin (k + 2)) →ₗ[R] LeggedSpace R (Fin (k + 2)) :=
  ∑ τ : Equiv.Perm (Fin k), mapLegsCls R (fixEnds τ)

/-- The inner sum, written out. -/
theorem innerSum_apply (u : LeggedSpace R (Fin (k + 2))) :
    innerSum u = ∑ τ : Equiv.Perm (Fin k), mapLegsCls R (fixEnds τ) u :=
  LinearMap.sum_apply ..

/-- The sum of all inner renumberings does not see one of them. -/
theorem innerSum_fixEnds (σ : Equiv.Perm (Fin k)) (u : LeggedSpace R (Fin (k + 2))) :
    innerSum (mapLegsCls R (fixEnds σ) u) = innerSum u := by
  rw [innerSum_apply, innerSum_apply]
  refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun τ => ?_
  rw [mapLegsCls_mul, ← fixEnds_mul]
  rfl

variable [Algebra ℚ R]

/-- Multiplication by a natural number other than zero can be cancelled. -/
theorem eq_zero_of_nsmul {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ} (hn : n ≠ 0) {x : M}
    (h : n • x = 0) : x = 0 := by
  have hu : (algebraMap ℚ R (n : ℚ)⁻¹) * (n : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R) n, ← map_mul, inv_mul_cancel₀ (by exact_mod_cast hn),
      map_one]
  rw [← one_smul R x, ← hu, mul_smul, Nat.cast_smul_eq_nsmul, h, smul_zero]

variable (R) in
/-- The weight of a comb as a scalar. -/
noncomputable abbrev weightOf (k : ℕ) (τ : Equiv.Perm (Fin k)) : R :=
  algebraMap ℚ R (combWeight k (descents τ))

omit [Algebra ℚ R] in
/-- The inner renumberings of a graft at the first leg. -/
theorem graftCls_zero_fixEnds (τ : Equiv.Perm (Fin k)) (u : LeggedSpace R (Fin (k + 2))) :
    graftCls R 0 (mapLegsCls R (fixEnds τ) u) =
      mapLegsCls R (fixEnds (Equiv.Perm.decomposeFin.symm (0, τ))) (graftCls R 0 u) := by
  rw [mapLegsCls_graftCls (π := fixEnds τ), fixEnds_zero]
  · intro j
    rw [fixEnds_zero, Fin.castSucc_zero, Fin.succAbove_zero]
    induction j using inner_cases with
    | zero =>
      rw [fixEnds_zero, show (Fin.succ 0 : Fin (k + 1 + 2)) = (0 : Fin (k + 1)).castSucc.succ from
        rfl, fixEnds_inner, Equiv.Perm.decomposeFin_symm_apply_zero]
    | inner i =>
      rw [fixEnds_inner, Fin.succ_castSucc i, show i.succ.castSucc.succ =
        (i.succ : Fin (k + 1)).castSucc.succ from rfl, fixEnds_inner,
        Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
        Fin.succ_castSucc (τ i)]
    | last => rw [Fin.succ_last, fixEnds_last, fixEnds_last]; rfl
  · rw [fixEnds_zero]
    exact fixEnds_zero _

/-- The tree with the inner renumberings summed. -/
theorem innerSum_combTree (k : ℕ) :
    innerSum (combTree R k) =
      algebraMap ℚ R (∑ τ : Equiv.Perm (Fin k), combWeight k (descents τ)) •
        innerSum (comb R k) := by
  simp only [combTree, map_sum, map_smul, innerSum_fixEnds, Finset.sum_smul]

/-- The grafted tree with the inner renumberings summed. -/
theorem innerSum_graftCls_combTree (k : ℕ) :
    innerSum (graftCls R 0 (combTree R k)) =
      algebraMap ℚ R (∑ τ : Equiv.Perm (Fin k), combWeight k (descents τ)) •
        innerSum (comb R (k + 1)) := by
  simp only [combTree, map_sum, map_smul, graftCls_zero_fixEnds, graftCls_zero_comb,
    innerSum_fixEnds, Finset.sum_smul]

/-- A comb whose first leg is exchanged with a far inner leg dies in the sum. -/
theorem innerSum_swap_comb {a : Fin (k + 1)} (ha : a ≠ 0) :
    innerSum (mapLegsCls R (Equiv.swap 0 a.castSucc.succ) (comb R (k + 1))) = 0 := by
  set v := fixEnds (Equiv.swap 0 a) with hv
  set A : Fin (k + 1 + 2) := a.castSucc.succ with hA
  have h01 : (Equiv.swap 0 1 : Equiv.Perm (Fin (k + 1 + 2))) 0 = 1 := Equiv.swap_apply_left _ _
  have hA0 : A ≠ 0 := Fin.succ_ne_zero _
  have hA1 : A ≠ 1 := fun e => ha (Fin.ext (Nat.succ_injective (congrArg Fin.val e)))
  have hv1 : v = Equiv.swap 1 A := by rw [hv, fixEnds_swap]; rfl
  have e₁ : Equiv.swap 0 A * Equiv.swap 0 1 = Equiv.swap 0 1 * v := by
    rw [hv1, Equiv.mul_swap_eq_swap_mul (Equiv.swap 0 1) 1 A, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hA0 hA1]
  have e₂ : Equiv.swap 0 A = v * Equiv.swap 0 1 * v := by
    have hv0 : v 0 = 0 := fixEnds_zero _
    have hv1' : v 1 = A := by rw [hv1, Equiv.swap_apply_left]
    rw [Equiv.mul_swap_eq_swap_mul v 0 1, hv0, hv1', mul_assoc, hv1, Equiv.swap_mul_self, mul_one]
  have h := (innerSum_fixEnds (R := R) (k := k + 1) (Equiv.swap 0 a)
    (mapLegsCls R (Equiv.swap 0 1 * v) (comb R (k + 1))))
  rw [← hv, mapLegsCls_mul, ← mul_assoc, ← e₂] at h
  have h' : innerSum (mapLegsCls R (Equiv.swap 0 A) (comb R (k + 1))) =
      -innerSum (mapLegsCls R (Equiv.swap 0 1 * v) (comb R (k + 1))) := by
    conv_lhs => rw [show comb R (k + 1) = -mapLegsCls R (Equiv.swap 0 1) (comb R (k + 1)) by
      rw [swap_first_comb, neg_neg]]
    rw [map_neg, map_neg, mapLegsCls_mul, e₁]
  rw [← h] at h'
  refine eq_zero_of_nsmul (R := R) (n := 2) two_ne_zero ?_
  rw [two_nsmul]
  nth_rewrite 2 [h']
  exact add_neg_cancel _

/-- The exchanged tree with the inner renumberings summed. -/
theorem innerSum_swap_combTree (k : ℕ) :
    innerSum (mapLegsCls R (Equiv.swap 0 1) (combTree R (k + 1))) =
      -(algebraMap ℚ R
          (∑ σ : Equiv.Perm (Fin k), combWeight (k + 1) (descents (insertMin 0 σ))) •
        innerSum (comb R (k + 1))) := by
  simp only [combTree, map_sum, map_smul]
  rw [← (insertMin_bijective (k := k)).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_succ]
  refine (congrArg₂ (· + ·) ?_ (Finset.sum_eq_zero ?_)).trans
    (add_zero _)
  · rw [Finset.sum_smul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [mapLegsCls_mul, Equiv.swap_mul_eq_mul_swap, ← mapLegsCls_mul, innerSum_fixEnds]
    have h0 : (fixEnds (insertMin 0 σ))⁻¹ 0 = 0 := by
      rw [Equiv.Perm.inv_eq_iff_eq, fixEnds_zero]
    have h1 : (fixEnds (insertMin 0 σ))⁻¹ 1 = 1 := by
      rw [Equiv.Perm.inv_eq_iff_eq]
      exact ((fixEnds_inner (insertMin 0 σ) 0).trans (by rw [insertMin_self]; rfl)).symm
    rw [h0, h1, swap_first_comb, map_neg, smul_neg]
  · intro b _
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [mapLegsCls_mul, Equiv.swap_mul_eq_mul_swap, ← mapLegsCls_mul, innerSum_fixEnds]
    have h0 : (fixEnds (insertMin b.succ σ))⁻¹ 0 = 0 := by
      rw [Equiv.Perm.inv_eq_iff_eq, fixEnds_zero]
    have h1 : (fixEnds (insertMin b.succ σ))⁻¹ 1 = b.succ.castSucc.succ := by
      rw [Equiv.Perm.inv_eq_iff_eq, fixEnds_inner, insertMin_self]
      rfl
    rw [h0, h1, innerSum_swap_comb (Fin.succ_ne_zero b), smul_zero]

/-! ### The STU relation -/

/-- Exchanging values with their preimages. -/
theorem apply_inv {L : Type} (σ : Equiv.Perm L) (x : L) : σ (σ⁻¹ x) = x :=
  σ.apply_symm_apply x

/-- A permutation with the value `j` doubled. -/
def doubleAt (j : Fin (k + 1)) (σ : Equiv.Perm (Fin (k + 1))) : Equiv.Perm (Fin (k + 2)) :=
  double σ (σ⁻¹ j)

/-- The doubled value is first taken at the first of the doubled places. -/
theorem doubleAt_castSucc (j : Fin (k + 1)) (σ : Equiv.Perm (Fin (k + 1))) :
    doubleAt j σ (σ⁻¹ j).castSucc = j.castSucc := by
  rw [doubleAt, double_castSucc, apply_inv]

/-- The next value is taken at the second of the doubled places. -/
theorem doubleAt_succ (j : Fin (k + 1)) (σ : Equiv.Perm (Fin (k + 1))) :
    doubleAt j σ (σ⁻¹ j).succ = j.succ := by
  rw [doubleAt, double_succ, apply_inv]

/-- The other values of a doubled permutation. -/
theorem doubleAt_succAbove (j : Fin (k + 1)) (σ : Equiv.Perm (Fin (k + 1))) (i : Fin (k + 1)) :
    doubleAt j σ ((σ⁻¹ j).castSucc.succAbove i) = j.castSucc.succAbove (σ i) := by
  rw [doubleAt, double_succAbove, apply_inv]

/-- Doubling at a value loses nothing. -/
theorem doubleAt_injective (j : Fin (k + 1)) : Function.Injective (doubleAt j) := fun σ ρ h => by
  have h0 : σ⁻¹ j = ρ⁻¹ j := Fin.castSucc_injective _ ((doubleAt j σ).injective (by
    rw [doubleAt_castSucc, h, doubleAt_castSucc]))
  refine Equiv.ext fun i => Fin.succAbove_right_injective (p := j.castSucc) ?_
  rw [← doubleAt_succAbove, ← doubleAt_succAbove, h, h0]

/-- A permutation taking neighbouring places to `j` and `j + 1` is doubled at `j`. -/
theorem exists_doubleAt {j a : Fin (k + 1)} {τ : Equiv.Perm (Fin (k + 2))}
    (h1 : τ a.castSucc = j.castSucc) (h2 : τ a.succ = j.succ) : ∃ σ, doubleAt j σ = τ := by
  set g := (finSuccEquiv' a.castSucc).symm.trans (τ.trans (finSuccEquiv' j.castSucc))
  have hg : ∀ i, some (Equiv.removeNone g i) = g (some i) := fun i => by
    refine Equiv.removeNone_some _ ?_
    refine Option.ne_none_iff_exists'.1 fun hn => ?_
    have : g (some i) = g none := hn.trans (by simp [g, h1, finSuccEquiv'_at])
    exact Option.some_ne_none _ (g.injective this)
  set σ := Equiv.removeNone g
  have hσ : ∀ i, τ (a.castSucc.succAbove i) = j.castSucc.succAbove (σ i) := fun i => by
    have := congrArg (finSuccEquiv' j.castSucc).symm (hg i).symm
    simpa [g, σ] using this
  have ha : σ a = j := Fin.succAbove_right_injective (p := j.castSucc)
    (by rw [← hσ, Fin.succAbove_castSucc_self, Fin.succAbove_castSucc_self, h2])
  refine ⟨σ, Equiv.ext fun i => ?_⟩
  rw [doubleAt, show σ⁻¹ j = a from Equiv.Perm.inv_eq_iff_eq.2 ha.symm]
  obtain rfl | ⟨i, rfl⟩ := Fin.eq_self_or_eq_succAbove a.castSucc i
  · rw [double_castSucc, ha, h1]
  · rw [double_succAbove, ha, hσ]

/-- A doubled permutation followed by the exchange is not a doubled one. -/
theorem swap_mul_doubleAt_ne (j : Fin (k + 1)) (σ ρ : Equiv.Perm (Fin (k + 1))) :
    Equiv.swap j.castSucc j.succ * doubleAt j σ ≠ doubleAt j ρ := fun h => by
  have h1 : doubleAt j ρ (σ⁻¹ j).castSucc = j.succ := by
    rw [← h, Equiv.Perm.mul_apply, doubleAt_castSucc, Equiv.swap_apply_left]
  have h2 : doubleAt j ρ (σ⁻¹ j).succ = j.castSucc := by
    rw [← h, Equiv.Perm.mul_apply, doubleAt_succ, Equiv.swap_apply_right]
  have e1 := congrArg Fin.val ((doubleAt j ρ).injective (h1.trans (doubleAt_succ j ρ).symm))
  have e2 := congrArg Fin.val ((doubleAt j ρ).injective (h2.trans (doubleAt_castSucc j ρ).symm))
  simp only [Fin.val_castSucc, Fin.val_succ] at e1 e2
  omega

omit [Algebra ℚ R] in
/-- Inner renumberings of a graft double the grafted leg. -/
theorem graftCls_doubleAt (j : Fin (k + 1)) (σ : Equiv.Perm (Fin (k + 1)))
    (u : LeggedSpace R (Fin (k + 1 + 2))) :
    mapLegsCls R (fixEnds (doubleAt j σ)) (graftCls R (σ⁻¹ j).castSucc.succ u) =
      graftCls R j.castSucc.succ (mapLegsCls R (fixEnds σ) u) := by
  have hj : fixEnds σ (σ⁻¹ j).castSucc.succ = j.castSucc.succ := by
    rw [fixEnds_inner, apply_inv]
  rw [mapLegsCls_graftCls (π := fixEnds σ), hj]
  · intro i
    rw [hj]
    induction i using inner_cases with
    | zero =>
      rw [fixEnds_zero, Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]),
        Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]), Fin.castSucc_zero, fixEnds_zero]
    | inner i =>
      rw [fixEnds_inner, show (σ⁻¹ j).castSucc.succ.castSucc.succAbove i.castSucc.succ =
        ((σ⁻¹ j).castSucc.succAbove i).castSucc.succ from Fin.ext (by grind [Fin.succAbove]),
        fixEnds_inner, doubleAt_succAbove]
      exact Fin.ext (by grind [Fin.succAbove])
    | last =>
      rw [fixEnds_last, Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]),
        Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]), Fin.succ_last]
      exact fixEnds_last _
  · rw [hj, show (σ⁻¹ j).castSucc.succ.castSucc = ((σ⁻¹ j).castSucc).castSucc.succ from
      Fin.ext rfl, fixEnds_inner, doubleAt_castSucc]
    rfl

/-- The sum over all permutations splits into doubled ones, with and without an exchange. -/
theorem sum_doubleAt {M : Type*} [AddCommMonoid M] (j : Fin (k + 1))
    (f : Equiv.Perm (Fin (k + 2)) → M)
    (hf : ∀ τ, descents (Equiv.swap j.castSucc j.succ * τ) = descents τ → f τ = 0) :
    ∑ τ, f τ =
      ∑ σ, (f (doubleAt j σ) + f (Equiv.swap j.castSucc j.succ * doubleAt j σ)) := by
  classical
  set s := Equiv.swap j.castSucc j.succ with hs
  let e : Equiv.Perm (Fin (k + 1)) ⊕ Equiv.Perm (Fin (k + 1)) → Equiv.Perm (Fin (k + 2)) :=
    Sum.elim (doubleAt j) fun σ => s * doubleAt j σ
  have he : Function.Injective e := (doubleAt_injective j).sumElim
    ((mul_right_injective s).comp (doubleAt_injective j))
    fun σ ρ h => swap_mul_doubleAt_ne j ρ σ h.symm
  have hoff : ∀ τ, τ ∉ Set.range e → f τ = 0 := by
    intro τ hτ
    refine hf τ (descents_swap_of_not_adjacent τ j (fun a ha => ?_) fun a ha => ?_)
    · obtain ⟨σ, rfl⟩ := exists_doubleAt ha.1 ha.2
      exact hτ ⟨.inl σ, rfl⟩
    · obtain ⟨σ, hσ⟩ := exists_doubleAt (τ := s * τ) (a := a) (j := j)
        (by simp [hs, ha.1]) (by simp [hs, ha.2])
      refine hτ ⟨.inr σ, ?_⟩
      show s * doubleAt j σ = τ
      rw [hσ, ← mul_assoc, hs, Equiv.swap_mul_self, one_mul]
  rw [← Fintype.sum_of_injective e he (fun x => f (e x)) f hoff (fun _ => rfl),
    Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  rfl

/-- The STU relation of the tree at inner legs. -/
theorem combTree_stu_inner (j : Fin k) :
    combTree R (k + 1) - mapLegsCls R (fixEnds (Equiv.swap j.castSucc j.succ))
        (combTree R (k + 1)) =
      graftCls R j.castSucc.succ (combTree R k) := by
  obtain ⟨k, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by have := j.2; omega⟩
  set s := Equiv.swap j.castSucc j.succ with hs
  let M : Equiv.Perm (Fin (k + 2)) → LeggedSpace R (Fin (k + 2 + 2)) :=
    fun τ => mapLegsCls R (fixEnds τ) (comb R (k + 2))
  have h2 : mapLegsCls R (fixEnds s) (combTree R (k + 2)) =
      ∑ τ, weightOf R _ (s * τ) • M τ := by
    simp only [combTree, map_sum, map_smul, mapLegsCls_mul, ← fixEnds_mul]
    refine Fintype.sum_equiv (Equiv.mulLeft s) _ _ fun τ => ?_
    simp only [Equiv.coe_mulLeft, weightOf, M, ← mul_assoc, hs, Equiv.swap_mul_self, one_mul]
  rw [h2, show combTree R (k + 2) = ∑ τ, weightOf R _ τ • M τ from rfl,
    ← Finset.sum_sub_distrib,
    sum_doubleAt j _ fun τ hτ => by rw [weightOf, weightOf, hτ, sub_self],
    combTree, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hw : weightOf R _ (doubleAt j σ) - weightOf R _ (s * doubleAt j σ) =
      algebraMap ℚ R (combWeight (k + 1) (descents σ)) := by
    rw [weightOf, weightOf, descents_swap_of_adjacent _ j (σ⁻¹ j) (doubleAt_castSucc j σ)
      (doubleAt_succ j σ), show descents (doubleAt j σ) = descents σ from descents_double σ _,
      ← map_sub, combWeight_sub_succ ((descents_lt σ).trans (Nat.le_succ k))]
  have hM : M (s * doubleAt j σ) = mapLegsCls R (fixEnds (doubleAt j σ)) (mapLegsCls R
      (fixEnds (Equiv.swap (σ⁻¹ j).castSucc (σ⁻¹ j).succ)) (comb R (k + 2))) := by
    simp only [M, mapLegsCls_mul, ← fixEnds_mul]
    rw [Equiv.mul_swap_eq_swap_mul, doubleAt_castSucc, doubleAt_succ]
  have hstu := comb_stu (R := R) (k + 1) (σ⁻¹ j).castSucc.succ (Fin.succ_ne_zero _)
    fun e => (σ⁻¹ j).2.ne (Nat.succ_injective (congrArg Fin.val e))
  rw [show Equiv.swap ((σ⁻¹ j).castSucc.succ).castSucc ((σ⁻¹ j).castSucc.succ).succ =
      fixEnds (Equiv.swap (σ⁻¹ j).castSucc (σ⁻¹ j).succ) by
    rw [fixEnds_swap]; congr 1] at hstu
  have hMM : M (doubleAt j σ) - M (s * doubleAt j σ) =
      graftCls R j.castSucc.succ (mapLegsCls R (fixEnds σ) (comb R (k + 1))) := by
    rw [hM, ← map_sub, hstu, graftCls_doubleAt]
  rw [← mul_assoc, hs, Equiv.swap_mul_self, one_mul, ← hs, map_smul, ← hMM, ← hw]
  module

/-- The defect of the STU relation at the first two legs. -/
noncomputable def firstDefect (R : Type) [CommRing R] [Algebra ℚ R] (k : ℕ) :
    LeggedSpace R (Fin (k + 1 + 2)) :=
  combTree R (k + 1) - mapLegsCls R (Equiv.swap 0 1) (combTree R (k + 1)) -
    graftCls R 0 (combTree R k)

/-- The defect is antisymmetric in the first two legs. -/
theorem swap_firstDefect :
    mapLegsCls R (Equiv.swap 0 1) (firstDefect R k) = -firstDefect R k := by
  have h := swap_graftCls (R := R) 0 (combTree R k)
  rw [Fin.castSucc_zero, Fin.succ_zero_eq_one] at h
  simp only [firstDefect, map_sub, mapLegsCls_swap_swap, h]
  abel

/-- The inner renumberings of the defect cancel. -/
theorem innerSum_firstDefect : innerSum (firstDefect R k) = 0 := by
  rw [firstDefect, map_sub, map_sub, innerSum_swap_combTree, innerSum_combTree,
    innerSum_graftCls_combTree, sub_neg_eq_add, ← add_smul, ← sub_smul, ← map_add,
    ← map_sub,
    sum_combWeight, sub_self, map_zero, zero_smul]

/-- The defect keeps its value under renumberings that fix the first two legs and the last, the
STU relation one size down being known. -/
theorem fixEnds_firstDefect
    (ih : ∀ n, k = n + 1 → ∀ p : Fin (n + 2), combTree R (n + 1) -
      mapLegsCls R (Equiv.swap p.castSucc p.succ) (combTree R (n + 1)) =
        graftCls R p (combTree R n))
    (τ : Equiv.Perm (Fin k)) :
    mapLegsCls R (fixEnds (Equiv.Perm.decomposeFin.symm (0, τ))) (firstDefect R k) =
      firstDefect R k := by
  rcases k with _ | n
  · rw [Subsingleton.elim τ 1, Equiv.Perm.decomposeFin_symm_of_one, Equiv.swap_self,
      ← Equiv.Perm.one_def, fixEnds_one]
    exact mapLegsCls_refl _
  have hmem : τ ∈ Submonoid.closure
      (Set.range fun i : Fin n => Equiv.swap i.castSucc i.succ) := by
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    trivial
  induction hmem using Submonoid.closure_induction with
  | one =>
    rw [Equiv.Perm.decomposeFin_symm_of_one, Equiv.swap_self, ← Equiv.Perm.one_def, fixEnds_one]
    exact mapLegsCls_refl _
  | mul x y _ _ hx hy =>
    rw [show Equiv.Perm.decomposeFin.symm (0, x * y) =
        Equiv.Perm.decomposeFin.symm (0, x) * Equiv.Perm.decomposeFin.symm (0, y) from
      Equiv.ext fun i => by induction i using Fin.cases <;> simp,
      fixEnds_mul, ← mapLegsCls_mul, hy, hx]
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    set j : Fin (n + 1) := i.succ
    have hs : Equiv.Perm.decomposeFin.symm (0, Equiv.swap i.castSucc i.succ) =
        Equiv.swap j.castSucc j.succ := by
      refine Equiv.ext fun l => ?_
      induction l using Fin.cases with
      | zero =>
        rw [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.swap_apply_of_ne_of_ne
          (by simp [j, Fin.ext_iff]) (Fin.succ_ne_zero _).symm]
      | succ l =>
        rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
          ← (Fin.succ_injective _).swap_apply, show i.castSucc.succ = j.castSucc from rfl]
    show mapLegsCls R
      (fixEnds (Equiv.Perm.decomposeFin.symm (0, Equiv.swap i.castSucc i.succ))) _ = _
    rw [hs]
    set S := fixEnds (Equiv.swap j.castSucc j.succ) with hS
    have hT : mapLegsCls R S (combTree R (n + 2)) =
        combTree R (n + 2) - graftCls R j.castSucc.succ (combTree R (n + 1)) := by
      rw [← combTree_stu_inner j]; abel
    have hcomm : S * Equiv.swap 0 1 = Equiv.swap 0 1 * S := by
      rw [Equiv.mul_swap_eq_swap_mul, fixEnds_zero]
      congr 2
      rw [hS, fixEnds_swap, Equiv.swap_apply_of_ne_of_ne] <;>
        simp [Fin.ext_iff, j]
    have hgraft : mapLegsCls R (Equiv.swap 0 1) (graftCls R j.castSucc.succ (combTree R (n + 1))) =
        graftCls R j.castSucc.succ (mapLegsCls R (Equiv.swap 0 1) (combTree R (n + 1))) := by
      rw [mapLegsCls_graftCls (π := Equiv.swap 0 1), Equiv.swap_apply_of_ne_of_ne
        (Fin.succ_ne_zero _) (by simp [Fin.ext_iff, j])]
      · intro l
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
          (by simp [Fin.ext_iff, j])]
        apply Fin.ext
        simp only [Equiv.swap_apply_def, j]
        grind [Fin.succAbove, Fin.ext_iff, Fin.val_zero, Fin.val_one]
      · rw [Equiv.swap_apply_of_ne_of_ne, Equiv.swap_apply_of_ne_of_ne] <;>
          simp [Fin.ext_iff, j]
    have hzero : mapLegsCls R S (graftCls R 0 (combTree R (n + 1))) =
        graftCls R 0 (combTree R (n + 1)) -
          graftCls R 0 (graftCls R i.castSucc.succ (combTree R n)) := by
      rw [hS, show Equiv.swap j.castSucc j.succ =
          Equiv.Perm.decomposeFin.symm (0, Equiv.swap i.castSucc i.succ) from hs.symm,
        ← graftCls_zero_fixEnds, ← map_sub]
      refine congrArg _ ?_
      rw [← combTree_stu_inner i]
      abel
    have hQ : graftCls R j.castSucc.succ (graftCls R 0 (combTree R n)) =
        graftCls R 0 (graftCls R i.castSucc.succ (combTree R n)) :=
      graftCls_comm (p := i.castSucc.succ) (q := 0) (Fin.succ_pos _) _
    have h0 := ih n rfl 0
    rw [Fin.castSucc_zero, Fin.succ_zero_eq_one] at h0
    have hd : firstDefect R (n + 1) = combTree R (n + 2) -
        mapLegsCls R (Equiv.swap 0 1) (combTree R (n + 2)) -
          graftCls R 0 (combTree R (n + 1)) := rfl
    rw [hd, map_sub, map_sub, mapLegsCls_mul, hcomm, ← mapLegsCls_mul, hT, map_sub, hgraft, hzero,
      ← hQ, ← h0, map_sub]
    abel

/-- The cyclic sum over the first three legs. -/
noncomputable def cyclicSum (R : Type) [CommRing R] (n : ℕ) :
    LeggedSpace R (Fin (n + 4)) →ₗ[R] LeggedSpace R (Fin (n + 4)) :=
  LinearMap.id + mapLegsCls R (Equiv.swap 0 1 * Equiv.swap 1 2) +
    mapLegsCls R (Equiv.swap 1 2 * Equiv.swap 0 1)

omit [Algebra ℚ R] in
/-- The cyclic sum does not see a cyclic move. -/
theorem cyclicSum_cycle {n : ℕ} (u : LeggedSpace R (Fin (n + 4))) :
    cyclicSum R n (mapLegsCls R (Equiv.swap 0 1 * Equiv.swap 1 2) u) = cyclicSum R n u := by
  have h2 : (Equiv.swap 0 1 * Equiv.swap 1 2 : Equiv.Perm (Fin (n + 4))) *
      (Equiv.swap 0 1 * Equiv.swap 1 2) = Equiv.swap 1 2 * Equiv.swap 0 1 := by
    refine Equiv.ext fun i => Fin.ext ?_
    simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    grind [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
  have h1 : (Equiv.swap 1 2 * Equiv.swap 0 1 : Equiv.Perm (Fin (n + 4))) *
      (Equiv.swap 0 1 * Equiv.swap 1 2) = 1 := by
    rw [mul_assoc, ← mul_assoc (Equiv.swap 0 1), Equiv.swap_mul_self, one_mul,
      Equiv.swap_mul_self]
  simp only [cyclicSum, LinearMap.add_apply, LinearMap.id_apply, mapLegsCls_mul, h1, h2]
  rw [show mapLegsCls R (1 : Equiv.Perm (Fin (n + 4))) u = u from mapLegsCls_refl u]
  abel

omit [Algebra ℚ R] in
/-- The two exchanges agree under the cyclic sum. -/
theorem cyclicSum_swap {n : ℕ} (u : LeggedSpace R (Fin (n + 4))) :
    cyclicSum R n (mapLegsCls R (Equiv.swap 0 1) u) =
      cyclicSum R n (mapLegsCls R (Equiv.swap 1 2) u) := by
  rw [← cyclicSum_cycle (mapLegsCls R (Equiv.swap 1 2) u), mapLegsCls_mul, mul_assoc,
    Equiv.swap_mul_self, mul_one]

/-- The Jacobi identity for a double graft at the first leg. -/
theorem cyclicSum_graft_graft {n : ℕ} (u : LeggedSpace R (Fin (n + 2))) :
    cyclicSum R n (graftCls R 0 (graftCls R 0 u)) = 0 := by
  set C := graftCls R 0 (graftCls R 0 u) with hC
  set A := graftCls R 1 (graftCls R 0 u) with hA
  have hstu : A - mapLegsCls R (Equiv.swap 0 1) A = C := by
    have := graftCls_stu (R := R) 0 u
    simpa [hA, hC, Fin.succ_zero_eq_one] using this
  have hanti : mapLegsCls R (Equiv.swap 1 2) A = -A := by
    have := swap_graftCls (R := R) 1 (graftCls R 0 u)
    rw [Fin.castSucc_one, show (1 : Fin (n + 1 + 2)).succ = 2 from Fin.succ_one_eq_two] at this
    exact this
  have hAC : cyclicSum R n A = -cyclicSum R n C := by
    have hs := swap_graftCls (R := R) 0 u
    rw [Fin.castSucc_zero, Fin.succ_zero_eq_one] at hs
    rw [hA, graftCls_one, cyclicSum_cycle, hs, map_neg, map_neg]
  have h := congrArg (cyclicSum R n) hstu
  rw [map_sub, cyclicSum_swap, hanti, map_neg, hAC] at h
  refine eq_zero_of_nsmul (R := R) (n := 3) three_ne_zero ?_
  rw [show 3 • cyclicSum R n C = cyclicSum R n C + cyclicSum R n C + cyclicSum R n C by abel]
  nth_rewrite 1 [← h]
  abel

/-- The hexagon: the cyclic sum of the defect vanishes. -/
theorem cyclicSum_firstDefect {n : ℕ}
    (ih : ∀ p : Fin (n + 2), combTree R (n + 1) -
      mapLegsCls R (Equiv.swap p.castSucc p.succ) (combTree R (n + 1)) =
        graftCls R p (combTree R n)) :
    cyclicSum R n (firstDefect R (n + 1)) = 0 := by
  have hH : combTree R (n + 2) - mapLegsCls R (Equiv.swap 1 2) (combTree R (n + 2)) =
      graftCls R 1 (combTree R (n + 1)) := by
    have := combTree_stu_inner (R := R) (0 : Fin (n + 1))
    rwa [fixEnds_swap] at this
  have h0 := ih 0
  rw [Fin.castSucc_zero, Fin.succ_zero_eq_one] at h0
  rw [show firstDefect R (n + 1) = combTree R (n + 2) -
      mapLegsCls R (Equiv.swap 0 1) (combTree R (n + 2)) - graftCls R 0 (combTree R (n + 1))
      from rfl, map_sub, map_sub, cyclicSum_swap, ← map_sub, hH, graftCls_one, cyclicSum_cycle,
    ← map_sub, ← map_sub]
  rw [show mapLegsCls R (Equiv.swap 0 1) (combTree R (n + 1)) - combTree R (n + 1) =
      -graftCls R 0 (combTree R n) by rw [← h0]; abel, map_neg, map_neg, cyclicSum_graft_graft,
    neg_zero]

/-- The STU relation at the first two legs, the one size down being known. -/
theorem firstDefect_eq_zero
    (ih : ∀ n, k = n + 1 → ∀ p : Fin (n + 2), combTree R (n + 1) -
      mapLegsCls R (Equiv.swap p.castSucc p.succ) (combTree R (n + 1)) =
        graftCls R p (combTree R n)) :
    firstDefect R k = 0 := by
  classical
  set δ := firstDefect R k with hδ
  let t : Fin (k + 1) → Equiv.Perm (Fin (k + 1 + 2)) := fun c => fixEnds (Equiv.swap 0 c)
  have hinner : innerSum δ = k.factorial • ∑ c, mapLegsCls R (t c) δ := by
    rw [innerSum_apply, ← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    have hdec : ∀ e : Equiv.Perm (Fin k), Equiv.Perm.decomposeFin.symm (c, e) =
        Equiv.swap 0 c * Equiv.Perm.decomposeFin.symm (0, e) := fun e => by
      refine Equiv.ext fun i => ?_
      induction i using Fin.cases <;> simp
    simp only [hdec, fixEnds_mul, ← mapLegsCls_mul, hδ, fixEnds_firstDefect ih]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hZ : δ + ∑ c ∈ Finset.univ.erase 0, mapLegsCls R (t c) δ = 0 := by
    rw [innerSum_firstDefect] at hinner
    have h := eq_zero_of_nsmul (R := R) (Nat.factorial_ne_zero k) hinner.symm
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin (k + 1)))] at h
    rwa [show t 0 = (1 : Equiv.Perm (Fin (k + 1 + 2))) by
      simp only [t]; rw [Equiv.swap_self, ← Equiv.Perm.one_def, fixEnds_one],
      show mapLegsCls R (1 : Equiv.Perm (Fin (k + 1 + 2))) δ = δ from mapLegsCls_refl δ] at h
  set S := (Equiv.swap 0 1 : Equiv.Perm (Fin (k + 1 + 2)))
  have hhex : ∀ c ∈ Finset.univ.erase (0 : Fin (k + 1)),
      mapLegsCls R S (mapLegsCls R (t c) δ) = mapLegsCls R (t c) δ - δ := by
    intro c hc
    rw [Finset.mem_erase] at hc
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by
      have := c.2; have := Fin.val_ne_of_ne hc.1; simp at this; omega⟩
    set w : Equiv.Perm (Fin (n + 2)) := Equiv.swap 1 c
    have hw0 : w 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by simp) hc.1.symm
    have hww : w * w = 1 := Equiv.swap_mul_self _ _
    have hv : mapLegsCls R (fixEnds w) δ = δ := by
      have e : w = Equiv.Perm.decomposeFin.symm (0, (Equiv.Perm.decomposeFin w).2) := by
        rw [show ((0 : Fin (n + 2)), (Equiv.Perm.decomposeFin w).2) =
          Equiv.Perm.decomposeFin w from Prod.ext ?_ rfl, Equiv.symm_apply_apply]
        simp [Equiv.Perm.decomposeFin, hw0]
      rw [e]
      exact fixEnds_firstDefect ih _
    have hvS : fixEnds w * S = S * fixEnds w := by
      rw [Equiv.mul_swap_eq_swap_mul, fixEnds_zero,
        show fixEnds w 1 = 1 from (fixEnds_inner w 0).trans (by rw [hw0]; rfl)]
    have ht : fixEnds w * Equiv.swap 1 2 * fixEnds w = t c := by
      have : (Equiv.swap 1 2 : Equiv.Perm (Fin (n + 1 + 1 + 2))) = fixEnds (Equiv.swap 0 1) := by
        rw [fixEnds_swap]; rfl
      rw [this, ← fixEnds_mul, ← fixEnds_mul]
      refine congrArg fixEnds ?_
      rw [Equiv.mul_swap_eq_swap_mul w 0 1, hw0, show w 1 = c from Equiv.swap_apply_left _ _,
        mul_assoc,
        hww, mul_one]
    have hex : δ + mapLegsCls R S (mapLegsCls R (Equiv.swap 1 2) δ) -
        mapLegsCls R (Equiv.swap 1 2) δ = 0 := by
      have h := cyclicSum_firstDefect (ih n rfl)
      simp only [cyclicSum, LinearMap.add_apply, LinearMap.id_apply] at h
      rw [← mapLegsCls_mul, ← mapLegsCls_mul (Equiv.swap 1 2), swap_firstDefect, map_neg] at h
      rw [← h, sub_eq_add_neg]
    have key := congrArg (mapLegsCls R (fixEnds w)) hex
    rw [map_zero, map_sub, map_add, hv, mapLegsCls_mul (fixEnds w), hvS,
      ← mapLegsCls_mul S] at key
    have e1 : mapLegsCls R (t c) δ =
        mapLegsCls R (fixEnds w) (mapLegsCls R (Equiv.swap 1 2) δ) := by
      rw [← ht, ← mapLegsCls_mul, hv, ← mapLegsCls_mul]
    rw [← e1] at key
    rw [← sub_eq_zero, ← key]
    abel
  have hsum := congrArg (mapLegsCls R S) hZ
  rw [map_add, map_sum, map_zero, swap_firstDefect, Finset.sum_congr rfl hhex,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel] at hsum
  refine eq_zero_of_nsmul (R := R) (n := k + 2) (by omega) ?_
  rw [eq_neg_of_add_eq_zero_right hZ] at hsum
  rw [← neg_eq_zero, ← hsum, add_smul, two_nsmul]
  abel

omit [Algebra ℚ R] in
/-- Reversing a graft moves it to the reversed leg and changes the sign. -/
theorem rev_graftCls {m : ℕ} (p : Fin (m + 1)) (u : LeggedSpace R (Fin (m + 1))) :
    mapLegsCls R Fin.revPerm (graftCls R p u) =
      -graftCls R p.rev (mapLegsCls R Fin.revPerm u) := by
  have h := mapLegsCls_graftCls (R := R) (p := p) (π := Fin.revPerm)
    (π' := Equiv.swap p.rev.castSucc p.rev.succ * Fin.revPerm) (fun j => ?_) ?_ u
  · rw [← mapLegsCls_mul] at h
    rw [← mapLegsCls_swap_swap p.rev.castSucc p.rev.succ (mapLegsCls R Fin.revPerm
      (graftCls R p u)), h]
    exact swap_graftCls _ _
  · simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Equiv.swap_apply_def]
    apply Fin.ext
    grind [Fin.succAbove, Fin.ext_iff]
  · simp only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_castSucc, Equiv.swap_apply_right]

omit [Algebra ℚ R] in
/-- A comb read backwards. -/
theorem rev_comb : ∀ k, mapLegsCls R Fin.revPerm (comb R k) = (-1 : R) ^ k • comb R k
  | 0 => by
    rw [show (Fin.revPerm : Equiv.Perm (Fin 2)) = Equiv.swap 0 1 from Equiv.ext (by decide),
      comb, swap_strut, pow_zero, one_smul]
  | k + 1 => by
    rw [comb, rev_graftCls, rev_comb k, Fin.rev_last, map_smul, graftCls_zero_comb, comb,
      pow_succ, mul_neg_one, neg_smul]

/-- The tree read backwards. -/
theorem rev_combTree (k : ℕ) :
    mapLegsCls R Fin.revPerm (combTree R k) = (-1 : R) ^ k • combTree R k := by
  rw [combTree, map_sum, Finset.smul_sum]
  refine Fintype.sum_equiv ((Equiv.mulLeft Fin.revPerm).trans (Equiv.mulRight Fin.revPerm)) _ _
    fun τ => ?_
  have h : fixEnds (Fin.revPerm * τ * Fin.revPerm) * Fin.revPerm = Fin.revPerm * fixEnds τ := by
    refine Equiv.ext fun i => ?_
    induction i using inner_cases with
    | zero => simp
    | inner i =>
      have : ∀ j : Fin k, Fin.rev j.castSucc.succ = j.rev.castSucc.succ := fun j =>
        Fin.ext (by simp [Fin.val_rev]; omega)
      simp [this]
    | last => simp [Fin.rev_last]
  simp only [Equiv.trans_apply, Equiv.coe_mulLeft, Equiv.coe_mulRight, map_smul,
    descents_rev_mul_mul_rev]
  rw [mapLegsCls_mul, ← h, ← mapLegsCls_mul, rev_comb, map_smul, smul_comm]

/-- The STU relation of the tree (Le, Murakami and Ohtsuki, Proposition 2.7): exchanging the legs
`p` and `p + 1` changes it by the smaller tree grafted at `p`. -/
theorem combTree_stu : ∀ (k : ℕ) (p : Fin (k + 2)), combTree R (k + 1) -
    mapLegsCls R (Equiv.swap p.castSucc p.succ) (combTree R (k + 1)) =
      graftCls R p (combTree R k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hfirst : combTree R (k + 1) - mapLegsCls R (Equiv.swap 0 1) (combTree R (k + 1)) =
        graftCls R 0 (combTree R k) :=
      sub_eq_zero.1 (firstDefect_eq_zero fun n hn => ih n (by omega))
    intro p
    induction p using inner_cases with
    | zero => rwa [Fin.castSucc_zero, Fin.succ_zero_eq_one]
    | inner j =>
      have := combTree_stu_inner (R := R) j
      rw [fixEnds_swap] at this
      exact this
    | last =>
      set S := Equiv.swap (Fin.last (k + 1)).castSucc (Fin.last (k + 1)).succ
      have hrev : (Fin.revPerm : Equiv.Perm (Fin (k + 1 + 2))) * Equiv.swap 0 1 =
          S * Fin.revPerm := by
        rw [Equiv.mul_swap_eq_swap_mul, Equiv.swap_comm]
        congr 2
      have h := congrArg (mapLegsCls R Fin.revPerm) hfirst
      rw [map_sub, mapLegsCls_mul, hrev, ← mapLegsCls_mul, rev_combTree, map_smul, ← smul_sub,
        rev_graftCls, Fin.rev_zero, rev_combTree, map_smul, pow_succ, mul_neg_one, neg_smul,
        neg_inj] at h
      have e := congrArg (fun x => (-1 : R) ^ k • x) h
      simp only [smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul] at e
      exact e

/-- The tree is invariant under rotation (Le, Murakami and Ohtsuki, Proposition 2.6). -/
theorem combTree_rotate : ∀ k : ℕ,
    mapLegsCls R (finRotate (k + 2)) (combTree R k) = combTree R k
  | 0 => by
    rw [show finRotate (0 + 2) = Equiv.swap 0 1 from Equiv.ext (by decide)]
    simp only [combTree, map_sum, map_smul, mapLegsCls_mul]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Subsingleton.elim τ 1, fixEnds_one, mul_one, comb, swap_strut,
      show mapLegsCls R (1 : Equiv.Perm (Fin (0 + 2))) (cls R strut) = cls R strut from
        mapLegsCls_refl _]
  | k + 1 => by
    classical
    set ρ := finRotate (k + 3) with hρ
    set D := mapLegsCls R ρ (combTree R (k + 1)) - combTree R (k + 1) with hD
    refine sub_eq_zero.1 (show D = 0 from ?_)
    have hstep : ∀ q : Fin (k + 1), mapLegsCls R
        (Equiv.swap q.succ.castSucc q.succ.succ) D = D := by
      intro q
      have hval : ∀ (m : ℕ) (i : Fin (m + 1)),
          ((finRotate (m + 1) i : Fin (m + 1)) : ℕ) =
            if (i : ℕ) = m then (0 : ℕ) else (i : ℕ) + 1 := fun m i => by
        rcases eq_or_ne i (Fin.last m) with rfl | h
        · simp
        · have hlt : i < Fin.last m := Fin.lt_last_iff_ne_last.2 h
          rw [finRotate_apply, Fin.val_add_one_of_lt hlt,
            if_neg (show ¬(i : ℕ) = m from fun e => h (Fin.ext e))]
      have hq : ρ q.castSucc.castSucc = q.succ.castSucc ∧ ρ q.castSucc.succ = q.succ.succ := by
        constructor <;> apply Fin.ext <;>
          simp only [hρ, hval, Fin.val_castSucc, Fin.val_succ] <;> split_ifs <;> omega
      have hconj : Equiv.swap q.succ.castSucc q.succ.succ * ρ =
          ρ * Equiv.swap q.castSucc.castSucc q.castSucc.succ := by
        rw [Equiv.mul_swap_eq_swap_mul ρ, hq.1, hq.2]
      have hg : mapLegsCls R ρ (graftCls R q.castSucc (combTree R k)) =
          graftCls R q.succ (combTree R k) := by
        have hp : finRotate (k + 2) q.castSucc = q.succ := by
          apply Fin.ext
          simp only [hval, Fin.val_castSucc, Fin.val_succ]
          split_ifs <;> omega
        rw [mapLegsCls_graftCls (π := finRotate (k + 2)) (fun j => ?_) ?_, hp, combTree_rotate k]
        · rw [hp]
          exact hq.1
        · rw [hp]
          apply Fin.ext
          simp only [hρ, hval, Fin.succAbove, Fin.lt_def, apply_ite Fin.val, Fin.val_castSucc,
            Fin.val_succ]
          have := q.2; have := j.2
          split_ifs <;> omega
      have h1 := combTree_stu (R := R) k q.castSucc
      have h2 := combTree_stu (R := R) k q.succ
      rw [hD, map_sub, mapLegsCls_mul, hconj, ← mapLegsCls_mul,
        eq_sub_of_add_eq' (sub_eq_iff_eq_add.1 h1).symm,
        eq_sub_of_add_eq' (sub_eq_iff_eq_add.1 h2).symm, map_sub, hg]
      abel
    have hinv : ∀ τ : Equiv.Perm (Fin (k + 2)),
        mapLegsCls R (Equiv.Perm.decomposeFin.symm (0, τ)) D = D := by
      intro τ
      have hmem : τ ∈ Submonoid.closure
          (Set.range fun i : Fin (k + 1) => Equiv.swap i.castSucc i.succ) := by
        rw [Equiv.Perm.mclosure_swap_castSucc_succ]
        trivial
      induction hmem using Submonoid.closure_induction with
      | one =>
        rw [Equiv.Perm.decomposeFin_symm_of_one, Equiv.swap_self]
        exact mapLegsCls_refl D
      | mul x y _ _ hx hy =>
        rw [show Equiv.Perm.decomposeFin.symm (0, x * y) =
            Equiv.Perm.decomposeFin.symm (0, x) * Equiv.Perm.decomposeFin.symm (0, y) from
          Equiv.ext fun i => by induction i using Fin.cases <;> simp,
          ← mapLegsCls_mul, hy, hx]
      | mem x hx =>
        obtain ⟨i, rfl⟩ := hx
        show mapLegsCls R (Equiv.Perm.decomposeFin.symm (0, Equiv.swap i.castSucc i.succ)) D = D
        convert! hstep i using 3
        refine Equiv.ext fun l => ?_
        induction l using Fin.cases with
        | zero =>
          rw [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.swap_apply_of_ne_of_ne
            (Fin.ne_of_val_ne (by simp)) (Fin.succ_ne_zero _).symm]
        | succ l =>
          rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
            ← (Fin.succ_injective _).swap_apply]
          rfl
    let Sy : LeggedSpace R (Fin (k + 1 + 2)) →ₗ[R] LeggedSpace R (Fin (k + 1 + 2)) :=
      ∑ τ : Equiv.Perm (Fin (k + 2)), mapLegsCls R (Equiv.Perm.decomposeFin.symm (0, τ))
    have hsum : Sy D = (k + 2).factorial • D := by
      simp only [Sy, LinearMap.sum_apply, hinv, Finset.sum_const, Finset.card_univ,
        Fintype.card_perm, Fintype.card_fin]
    rcases k with _ | n
    · have h3 : combTree R 1 = algebraMap ℚ R (combWeight 1 0) • comb R 1 := by
        rw [combTree, Fintype.sum_unique, Subsingleton.elim (default : Equiv.Perm (Fin 1)) 1,
          fixEnds_one, show descents (1 : Equiv.Perm (Fin 1)) = 0 from
            Nat.le_zero.1 (descents_lt _)]
        exact congrArg _ (mapLegsCls_refl _)
      have hc : mapLegsCls R ρ (comb R 1) = comb R 1 := by
        have h := graftCls_one (R := R) (k := 0) (cls R strut)
        rw [swap_strut, graftCls_one_strut] at h
        rw [show ρ = Equiv.swap 0 1 * Equiv.swap 1 2 from Equiv.ext (by rw [hρ]; decide),
          ← graftCls_zero_comb 0]
        exact h.symm
      rw [hD, h3, map_smul, hc, sub_self]
    · have hkill : ∀ π : Equiv.Perm (Fin (n + 1 + 1 + 2)),
          Sy (mapLegsCls R π (comb R (n + 1 + 1))) = 0 := by
        intro π
        obtain ⟨x, y, hx, hy, hxy⟩ : ∃ x y, π x ≠ 0 ∧ π y ≠ 0 ∧
            mapLegsCls R (Equiv.swap x y) (comb R (n + 1 + 1)) = -comb R (n + 1 + 1) := by
          by_cases h : π 0 ≠ 0 ∧ π 1 ≠ 0
          · exact ⟨0, 1, h.1, h.2, swap_first_comb⟩
          · refine ⟨_, _, fun e => h ⟨fun e' => ?_, fun e' => ?_⟩,
              fun e => h ⟨fun e' => ?_, fun e' => ?_⟩, swap_last_comb⟩
            all_goals
              have := congrArg Fin.val (π.injective (e.trans e'.symm))
              simp at this
        have hcomm : ∃ σ, Equiv.swap (π x) (π y) = Equiv.Perm.decomposeFin.symm (0, σ) := by
          obtain ⟨⟨p, σ⟩, hσ⟩ :=
            Equiv.Perm.decomposeFin.symm.surjective (Equiv.swap (π x) (π y))
          refine ⟨σ, ?_⟩
          have h0 := congrArg (fun f : Equiv.Perm _ => f 0) hσ
          simp only [Equiv.Perm.decomposeFin_symm_apply_zero,
            Equiv.swap_apply_of_ne_of_ne hx.symm hy.symm] at h0
          rw [← hσ, h0]
        obtain ⟨σ, hσ⟩ := hcomm
        have hSy : ∀ u, Sy (mapLegsCls R (Equiv.swap (π x) (π y)) u) = Sy u := by
          intro u
          simp only [Sy, LinearMap.sum_apply, hσ]
          refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun τ => ?_
          rw [mapLegsCls_mul]
          refine congrArg (fun e => mapLegsCls R e u) (Equiv.ext fun i => ?_)
          induction i using Fin.cases <;> simp
        refine eq_zero_of_nsmul (R := R) (n := 2) two_ne_zero ?_
        have h : Sy (mapLegsCls R π (comb R (n + 1 + 1))) =
            -Sy (mapLegsCls R π (comb R (n + 1 + 1))) := by
          conv_lhs => rw [← hSy, mapLegsCls_mul, ← Equiv.mul_swap_eq_swap_mul,
            ← mapLegsCls_mul,
            hxy, map_neg, map_neg]
        rw [two_nsmul]
        nth_rewrite 2 [h]
        exact add_neg_cancel _
      have hT : Sy (combTree R (n + 1 + 1)) = 0 ∧
          Sy (mapLegsCls R ρ (combTree R (n + 1 + 1))) = 0 := by
        constructor <;>
          simp only [combTree, map_sum, map_smul, mapLegsCls_mul, hkill, smul_zero,
            Finset.sum_const_zero]
      refine eq_zero_of_nsmul (R := R) (Nat.factorial_ne_zero (n + 1 + 2)) ?_
      rw [← hsum, hD, map_sub, hT.1, hT.2, sub_zero]

end Canon.FiniteType.LMO
