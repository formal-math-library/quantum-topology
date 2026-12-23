/-
The coefficient of the class of a section in the cotangent class of the larger space is one.
-/
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.PsiGluing
import Canon.Lemmas.StableMappingClass.Recon.Givental.PsiIntegral

/-!
# The coefficient of the class of a section

Suppose `ψ' = p^*ψ + a D` for forgetting `p` and the section `s` with class `D`.  As `s^*ψ' = 0`
and `s^*D = -ψ`, either `a = 1` or `ψ = 0`.  In genus zero `ψ ≠ 0` beyond three points by
induction, as `p_*D = 1`.  In higher genus, if `ψ = 0` the equation restricts along a
non-separating gluing to `ψ'' = a D''` one genus lower, where the coefficient is one.

Route: push-forwards are tested against classes from below, by the integral alone.

## Main results

* `StableMappingClass.Recon.psiClass_castSucc_of_exists`: `ψ' = p^*ψ + D`.
-/

open AlgebraicTopology DirectSum ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {g m : ℕ}

/-- The spaces with at least three points are not empty. -/
theorem nonempty_space (M : ModuliIntersectionData.{1}) (pt : M.space 0 3) :
    ∀ g n, Nonempty (M.space g (n + 3))
  | 0, 0 => ⟨pt⟩
  | 0, n + 1 => (nonempty_space M pt 0 n).map
      (sectionMap M (g := 0) (m := n + 2) (Fin.last (n + 2)) pt)
  | g + 1, n => (nonempty_space M pt g (n + 2)).map (M.glueNonsep (n := n + 3) rfl).hom

/-- Their integrals are not zero. -/
theorem exists_integral_ne_zero (hM : M.IsDeligneMumford) (pt : M.space 0 3) (g n : ℕ) :
    ∃ c, M.integral g (n + 3) c ≠ 0 := by
  by_contra! h
  obtain ⟨x⟩ := nonempty_space M pt g n
  have h1 : (1 : ComplexCohomology (M.space g (n + 3))) = 0 :=
    eq_zero_of_integral_mul hM (by omega) fun c => h _
  simpa [valueAt_unit] using congrArg (ComplexCohomology.valueAt x) h1

/-- The integral of a class pulled back by forgetting vanishes. -/
theorem integral_pullback_forget (hM : M.IsDeligneMumford) {n : ℕ} (h : 2 < 2 * g + n)
    (x : ComplexCohomology (M.space g n)) :
    M.integral g (n + 1) (ComplexCohomology.pullback (M.forget h) x) = 0 := by
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | of l b =>
    have hx : IsPureDegree l (DirectSum.of (singularCohomologyB ℂ (M.space g n) ℂ) l b) := ⟨b, rfl⟩
    by_cases hl : l ≤ 2 * (3 * g + n - 3)
    · exact (integralFacts_of_isDeligneMumford hM).eq_zero (by omega)
        (hx.pullback _) (by omega)
    · rw [eq_zero_of_isPureDegree_gt hM h hx (by omega), map_zero,
        map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb, add_zero]

/-- A class `p^*y + a D` against a class from below. -/
theorem integral_add_smul_mul (hM : M.IsDeligneMumford) (h : 2 < 2 * g + (m + 1))
    (i : Fin (m + 1)) (pt : M.space 0 3) {D : ComplexCohomology (M.space g (m + 2))}
    (hD : IsPushforward (sectionMap M i pt) (M.integral g (m + 1)) (M.integral g (m + 2)) 1 D)
    (a : ℂ) (y c : ComplexCohomology (M.space g (m + 1))) :
    M.integral g (m + 2) ((ComplexCohomology.pullback (M.forget h) y + a • D) *
      ComplexCohomology.pullback (M.forget h) c) = a * M.integral g (m + 1) c := by
  have := subsingleton_space_zero_three hM
  rw [add_mul, ← map_mul, map_add, integral_pullback_forget hM h, zero_add, smul_mul_assoc,
    map_smul, hD, singularCohomologyRingMap_map, forget_comp_sectionMap hM,
    singularCohomologyRingMap_id, one_mul, smul_eq_mul]
  rfl

/-- The coefficient is one unless the class below vanishes. -/
theorem eq_one_or_psiClass_eq_zero (hM : M.IsDeligneMumford) (hF : PsiGluingFacts M)
    (h : 2 < 2 * g + (m + 1)) (i : Fin (m + 1)) (pt : M.space 0 3)
    {D : ComplexCohomology (M.space g (m + 2))}
    (hD : IsPushforward (sectionMap M i pt) (M.integral g (m + 1)) (M.integral g (m + 2)) 1 D)
    {a : ℂ} (ha : M.psiClass i.castSucc =
      ComplexCohomology.pullback (M.forget h) (M.psiClass i) + a • D) :
    a = 1 ∨ M.psiClass (g := g) i = 0 := by
  have := subsingleton_space_zero_three hM
  obtain ⟨D₀, hD₀, hψ⟩ := exists_sectionClass hM h i pt
  obtain rfl : D₀ = D :=
    IsPushforward.unique (fun b hb => eq_zero_of_integral_mul hM (by omega) hb) hD₀ hD
  have h0 := pullback_sectionMap_psiClass_self hF h i pt
  rw [ha, map_add, map_smul, singularCohomologyRingMap_map, forget_comp_sectionMap hM,
    singularCohomologyRingMap_id, show ComplexCohomology.pullback (sectionMap M i pt) D₀ =
      -M.psiClass i by rw [hψ, neg_neg]] at h0
  have h1 : ((1 : ℂ) - a) • M.psiClass (g := g) i = 0 := by
    rw [sub_smul, one_smul, sub_eq_add_neg, ← smul_neg]
    exact h0
  exact (smul_eq_zero.1 h1).imp_left fun h => (sub_eq_zero.1 h).symm

/-- If one class below is not zero, none is. -/
theorem psiClass_ne_zero_of_ne (hF : PsiGluingFacts M) {n : ℕ} (h : 2 < 2 * g + n) {i : Fin n}
    (hi : M.psiClass (g := g) i ≠ 0) (j : Fin n) : M.psiClass (g := g) j ≠ 0 := fun h0 => hi <| by
  rw [show i = (Equiv.swap i j).symm j by rw [Equiv.symm_swap, Equiv.swap_apply_right],
    ← hF.relabel g n h (Equiv.swap i j) j, h0, map_zero]

/-- **Forgetting changes the class at a point by the class of its section**, as soon as it does
so up to a coefficient and in the first case. -/
theorem psiClass_castSucc_of_exists (hM : M.IsDeligneMumford) (hF : PsiGluingFacts M)
    (hB : SectionBaseChange M)
    (hex : ∀ (g m : ℕ) (h : 2 < 2 * g + (m + 1)) (i : Fin (m + 1)) (pt : M.space 0 3)
      (D : ComplexCohomology (M.space g (m + 2))),
        IsPushforward (sectionMap M i pt) (M.integral g (m + 1)) (M.integral g (m + 2)) 1 D →
          ∃ a : ℂ, M.psiClass i.castSucc =
            ComplexCohomology.pullback (M.forget h) (M.psiClass i) + a • D)
    (hbase : ∀ (i : Fin 3) (pt : M.space 0 3) (D : ComplexCohomology (M.space 0 4)),
      IsPushforward (sectionMap M (g := 0) (m := 2) i pt) (M.integral 0 3) (M.integral 0 4) 1 D →
        M.psiClass (g := 0) i.castSucc = D) :
    ∀ (g m : ℕ) (h : 2 < 2 * g + (m + 1)) (i : Fin (m + 1)) (pt : M.space 0 3)
      (D : ComplexCohomology (M.space g (m + 2))),
        IsPushforward (sectionMap M i pt) (M.integral g (m + 1)) (M.integral g (m + 2)) 1 D →
          M.psiClass i.castSucc = ComplexCohomology.pullback (M.forget h) (M.psiClass i) + D := by
  have := subsingleton_space_zero_three hM
  intro g
  induction g with
  | zero =>
    intro m h
    induction m, (show 2 ≤ m by omega) using Nat.le_induction with
    | base =>
      intro i pt D hD
      rw [psiClass_eq_zero_of_subsingleton M i, map_zero, zero_add, hbase i pt D hD]
    | succ k hk ih =>
      intro i pt D hD
      obtain ⟨a, ha⟩ := hex 0 (k + 1) h i pt D hD
      rcases eq_one_or_psiClass_eq_zero hM hF h i pt hD ha with rfl | h0
      · rw [ha, one_smul]
      obtain ⟨D', hD', -⟩ := exists_sectionClass hM (show 2 < 2 * 0 + (k + 1) by omega) 0 pt
      refine absurd h0 (psiClass_ne_zero_of_ne hF h (i := (0 : Fin (k + 1)).castSucc)
        (fun hz => ?_) i)
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      obtain ⟨c, hc⟩ := exists_integral_ne_zero hM pt 0 k
      have := integral_add_smul_mul hM (show 2 < 2 * 0 + (k + 2 + 1) by omega) 0 pt hD' 1
        (M.psiClass 0) c
      rw [one_smul, ← ih (by omega) 0 pt D' hD', hz, zero_mul, map_zero, one_mul] at this
      exact hc this.symm
  | succ g ih =>
    intro m h i pt D hD
    obtain ⟨a, ha⟩ := hex (g + 1) m h i pt D hD
    rcases eq_one_or_psiClass_eq_zero hM hF h i pt hD ha with rfl | h0
    · rw [ha, one_smul]
    have h' : 2 < 2 * g + (m + 2 + 1) := by omega
    obtain ⟨D', hD', -⟩ := exists_sectionClass hM h' i.castSucc.castSucc pt
    have hlast : (Fin.cycleIcc (Fin.last (m + 1)).castSucc.castSucc
        (Fin.last (m + 1 + 2))).symm i.castSucc.castSucc.castSucc =
          i.castSucc.castSucc.castSucc := by
      rw [Equiv.symm_apply_eq, Fin.cycleIcc_of_lt (Fin.lt_def.2 (by simp; omega))]
    have hG : ComplexCohomology.pullback (glueNonsepNew M (n := m + 1) (rfl : g + 1 = g + 1))
        (M.psiClass i.castSucc) = M.psiClass i.castSucc.castSucc.castSucc := by
      rw [glueNonsepNew, ← singularCohomologyRingMap_map,
        hF.glueNonsep (g + 1) g (m + 2) rfl (by omega) i.castSucc,
        hF.relabel g (m + 2 + 2) (by omega), hlast]
    rw [ha, h0, map_zero, zero_add, map_smul,
      hB.nonsep (g + 1) g m rfl (by omega) i pt D D' hD hD'] at hG
    obtain ⟨c, hc⟩ := exists_integral_ne_zero hM pt g m
    have h1 := integral_add_smul_mul hM h' i.castSucc.castSucc pt hD' 1
      (M.psiClass i.castSucc.castSucc) c
    have h2 := integral_add_smul_mul hM h' i.castSucc.castSucc pt hD' a 0 c
    rw [one_smul, ← ih (m + 2) h' i.castSucc.castSucc pt D' hD', ← hG] at h1
    rw [map_zero, zero_add, h1] at h2
    rw [ha, ← mul_right_cancel₀ hc h2, one_smul]

end StableMappingClass.Recon
