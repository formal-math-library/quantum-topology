import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CommutingTriple
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.QuotientIso

/-!
# Normal forms and roots in uniformizing groups

A non-trivial Poincaré extension in a uniformizing group is conjugate to the translation by one or
to a dilation that moves the heights. Hence an orientable hyperbolic manifold has a torsion-free
group in which commuting is transitive on non-trivial elements and no non-trivial element has
roots of arbitrarily high order.

## Main results

* `Canon.IsUniformizingGroup.exists_conj_eq_normalForm`
* `Canon.IsUniformizingGroup.eq_one_of_pow_eq_one`,
  `Canon.IsUniformizingGroup.eq_one_of_pow_eq_one_of_lift`
* `Canon.IsUniformizingGroup.commute_trans`, `Canon.IsUniformizingGroup.commute_trans_of_lift`
* `Canon.IsUniformizingGroup.exists_bound_root`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {X : Type*} [TopologicalSpace X]

namespace UpperHalfSpace3

/-- Powers of a dilation multiply the height by the powers. -/
theorem height_dilationMatrix_pow_smul (a : ℂˣ) (n : ℕ) :
    ((toIsometryEquiv (dilationMatrix a) ^ n) default).height = Complex.normSq a ^ n := by
  let D : ℂˣ →* SL(2, ℂ) := MonoidHom.mk' dilationMatrix dilationMatrix_mul
  rw [← map_pow, toIsometryEquiv_apply, show dilationMatrix a ^ n = dilationMatrix (a ^ n) from
    (map_pow D a n).symm]
  simp [dilationMatrix_smul_height, default]

/-- A matrix that commutes up to sign with a dilation that moves heights is a dilation. -/
theorem exists_eq_dilationMatrix_of_commute {a : ℂˣ} (ha : Complex.normSq a ≠ 1) {B : SL(2, ℂ)}
    (h : Commute (toIsometryEquiv B) (toIsometryEquiv (dilationMatrix a))) :
    ∃ b : ℂˣ, B = dilationMatrix b := by
  have hsq : (a : ℂ) ^ 2 ≠ 1 ∧ (a : ℂ) ^ 2 ≠ -1 := by
    constructor <;> refine fun h2 => ha ?_ <;>
    · have := congrArg Complex.normSq h2
      simp only [map_pow, map_one, Complex.normSq_neg] at this
      rwa [pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg _) two_ne_zero] at this
  have hinv : (a : ℂ) * (a : ℂ)⁻¹ = 1 := mul_inv_cancel₀ a.ne_zero
  have hT : (dilationMatrix a) 0 0 + (dilationMatrix a) 1 1 ≠ 0 := fun h0 => hsq.2 (by
    simp [dilationMatrix_coe] at h0
    linear_combination (a : ℂ) * h0 - hinv)
  have hc := mul_comm_of_trace_ne_zero hT (mul_eq_or_eq_neg_of_commute h)
  obtain ⟨h01, h10⟩ : B 0 1 = 0 ∧ B 1 0 = 0 := by
    have e01 := congrArg (fun M : SL(2, ℂ) => M 0 1) hc
    have e10 := congrArg (fun M : SL(2, ℂ) => M 1 0) hc
    simp [Matrix.SpecialLinearGroup.coe_mul, dilationMatrix_coe, Matrix.mul_apply,
      Fin.sum_univ_two] at e01 e10
    constructor <;> grind
  have hdet := B.det_coe
  rw [Matrix.det_fin_two, h01, zero_mul, sub_zero] at hdet
  refine ⟨Units.mk0 (B 0 0) (left_ne_zero_of_mul (hdet.trans_ne one_ne_zero)), ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [dilationMatrix_coe, h01, h10, eq_inv_of_mul_eq_one_right hdet]

end UpperHalfSpace3

namespace IsUniformizingGroup

/-- A non-trivial Poincaré extension in a uniformizing group is conjugate to the translation by
one or to a dilation that moves the heights. -/
theorem exists_conj_eq_normalForm (h : IsUniformizingGroup Γ X) {A : SL(2, ℂ)}
    (hA : toIsometryEquiv A ∈ Γ) (hne : toIsometryEquiv A ≠ 1) :
    ∃ k : SL(2, ℂ),
      (∃ a : ℂˣ, Complex.normSq a ≠ 1 ∧ toIsometryEquiv k * toIsometryEquiv A *
        (toIsometryEquiv k)⁻¹ = toIsometryEquiv (dilationMatrix a)) ∨
      toIsometryEquiv k * toIsometryEquiv A * (toIsometryEquiv k)⁻¹ =
        toIsometryEquiv (translationMatrix 1) := by
  have hneg : toIsometryEquiv (-1 : SL(2, ℂ)) = 1 := by rw [toIsometryEquiv_neg, map_one]
  by_cases htr : (A 0 0 + A 1 1) ^ 2 = 4
  · obtain ⟨B, hB, htrB⟩ : ∃ B : SL(2, ℂ), toIsometryEquiv B = toIsometryEquiv A ∧
        B 0 0 + B 1 1 = 2 := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (htr.trans (by norm_num : (4 : ℂ) = 2 ^ 2)) with h2 | h2
      · exact ⟨A, rfl, h2⟩
      · refine ⟨-A, toIsometryEquiv_neg A, ?_⟩
        simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
        linear_combination -h2
    obtain ⟨k, hk⟩ := exists_conj_eq_translationMatrix htrB fun h1 => hne (by
      rw [← hB, h1, map_one])
    exact ⟨k, Or.inr (by rw [← hB, ← map_inv, ← map_mul, ← map_mul, hk])⟩
  obtain ⟨k, a, hk⟩ := exists_conj_eq_dilationMatrix htr
  have hconj : toIsometryEquiv k * toIsometryEquiv A * (toIsometryEquiv k)⁻¹ =
      toIsometryEquiv (dilationMatrix a) := by
    rw [← map_inv, ← map_mul, ← map_mul, hk]
  refine ⟨k, Or.inl ⟨a, fun ha => hne ?_, hconj⟩⟩
  refine congrArg Subtype.val (h.eq_one_of_smul_eq ⟨_, hA⟩ (k⁻¹ • (default : UpperHalfSpace3)) ?_)
  show A • k⁻¹ • (default : UpperHalfSpace3) = k⁻¹ • default
  refine MulAction.injective k ?_
  show k • A • k⁻¹ • (default : UpperHalfSpace3) = k • k⁻¹ • default
  rw [← mul_smul, ← mul_smul, hk, smul_inv_smul]
  ext1 <;> simp [dilationMatrix_smul_base, dilationMatrix_smul_height, ha, default]

/-- A uniformizing group of Poincaré extensions is torsion free. -/
theorem eq_one_of_pow_eq_one_of_lift (h : IsUniformizingGroup Γ X)
    (hlift : ∀ γ : Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1)
    (γ : Γ) (n : ℕ) (hn : 0 < n) (hγ : γ ^ n = 1) : γ = 1 := by
  obtain ⟨γ, hmem⟩ := γ
  obtain ⟨A, hA⟩ := hlift ⟨γ, hmem⟩
  subst hA
  refine Subtype.ext (by_contra fun hne => ?_)
  obtain ⟨k, hk⟩ := h.exists_conj_eq_normalForm hmem hne
  have hpow : toIsometryEquiv A ^ n = 1 := congrArg Subtype.val hγ
  rcases hk with ⟨a, ha, hk⟩ | hk <;> replace hk := congrArg (fun e => (e ^ n) default) hk <;>
    simp only [conj_pow, hpow, mul_one, mul_inv_cancel] at hk
  · refine ha ((pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg _) hn.ne').1 ?_)
    rw [← height_dilationMatrix_pow_smul, ← hk]
    rfl
  · have hbase := toIsometryEquiv_translationMatrix_zpow 1 n default
    rw [zpow_natCast, ← hk] at hbase
    simp [default] at hbase
    exact hn.ne' (by exact_mod_cast hbase.symm)

/-- The group of an orientable hyperbolic manifold is torsion free. -/
theorem eq_one_of_pow_eq_one (h : IsUniformizingGroup Γ X) (hX : IsOrientableManifold 3 X)
    (γ : Γ) (n : ℕ) (hn : 0 < n) (hγ : γ ^ n = 1) : γ = 1 :=
  h.eq_one_of_pow_eq_one_of_lift
    (fun γ => (h.exists_eq_toIsometryEquiv hX γ.2).imp fun _ hA => hA.symm) γ n hn hγ

/-- Commuting is transitive on the non-trivial elements of a uniformizing group of Poincaré
extensions. -/
theorem commute_trans_of_lift (h : IsUniformizingGroup Γ X)
    (hlift : ∀ γ : Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) (a b c : Γ)
    (hb : b ≠ 1) (hab : Commute a b) (hcb : Commute c b) : Commute a c := by
  obtain ⟨A, hA⟩ := (hlift a).imp fun _ h => h.symm
  obtain ⟨B, hB⟩ := (hlift b).imp fun _ h => h.symm
  obtain ⟨C, hC⟩ := (hlift c).imp fun _ h => h.symm
  have hneg : toIsometryEquiv (-1 : SL(2, ℂ)) = 1 := by rw [toIsometryEquiv_neg, map_one]
  have htr : B 0 0 + B 1 1 ≠ 0 := fun h0 => hb (h.eq_one_of_pow_eq_one_of_lift hlift b 2 two_pos
    (Subtype.ext (by
      rw [Subgroup.coe_pow, hB, sq, ← map_mul, mul_self_eq_neg_one_of_trace h0, hneg]; rfl)))
  have hB' : (B ≠ 1 ∧ B ≠ -1) := by
    constructor <;> intro h1 <;> refine hb (Subtype.ext (hB.trans ?_)) <;>
      simp [h1, hneg]
  have h1 := mul_comm_of_trace_ne_zero htr (mul_eq_or_eq_neg_of_commute
    (show toIsometryEquiv A * toIsometryEquiv B = _ by
      rw [← hA, ← hB, ← Subgroup.coe_mul, hab.eq, Subgroup.coe_mul]))
  have h2 := mul_comm_of_trace_ne_zero htr (mul_eq_or_eq_neg_of_commute
    (show toIsometryEquiv C * toIsometryEquiv B = _ by
      rw [← hC, ← hB, ← Subgroup.coe_mul, hcb.eq, Subgroup.coe_mul]))
  refine Subtype.ext ?_
  rw [Subgroup.coe_mul, Subgroup.coe_mul, hA, hC, ← map_mul, ← map_mul,
    mul_comm_of_commute_of_ne hB'.1 hB'.2 h1 h2]

/-- Commuting is transitive on the non-trivial elements of the group of an orientable hyperbolic
manifold. -/
theorem commute_trans (h : IsUniformizingGroup Γ X) (hX : IsOrientableManifold 3 X) (a b c : Γ)
    (hb : b ≠ 1) (hab : Commute a b) (hcb : Commute c b) : Commute a c :=
  h.commute_trans_of_lift (fun γ => (h.exists_eq_toIsometryEquiv hX γ.2).imp fun _ hA => hA.symm)
    a b c hb hab hcb

/-- In the group of an orientable hyperbolic manifold the orders of the roots of a non-trivial
element are bounded. -/
theorem exists_bound_root (h : IsUniformizingGroup Γ X) (hX : IsOrientableManifold 3 X) (d : Γ)
    (hd : d ≠ 1) : ∃ M : ℕ, ∀ (r : Γ) (n : ℕ), r ^ n = d → n ≤ M := by
  obtain ⟨A, hA⟩ := h.exists_eq_toIsometryEquiv hX d.2
  obtain ⟨k, hk⟩ := h.exists_conj_eq_normalForm (hA ▸ d.2) fun h1 => hd (Subtype.ext (hA.trans h1))
  rw [← hA] at hk
  let F : ℂ × ℝ → UpperHalfSpace3 := fun v => ⟨v.1, Real.exp v.2, Real.exp_pos _⟩
  have hF : Continuous F := by
    rw [isOpenEmbedding_toEuclidean.isInducing.continuous_iff]
    refine (PiLp.continuous_toLp _ _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp [F] <;> fun_prop
  -- the roots move one point inside one compact set
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ (r : Γ) (n : ℕ), r ^ n = d →
      ∃ v : ℂ × ℝ, ‖v‖ ≤ M ∧ toIsometryEquiv k ((r : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)
        ((toIsometryEquiv k)⁻¹ default)) = F v := by
    have hroot : ∀ (r : Γ) (n : ℕ), r ^ n = d → 1 ≤ n ∧ ∃ B : SL(2, ℂ),
        toIsometryEquiv k * r * (toIsometryEquiv k)⁻¹ = toIsometryEquiv B ∧
        toIsometryEquiv B ^ n = toIsometryEquiv k * d * (toIsometryEquiv k)⁻¹ := fun r n hr => by
      obtain ⟨B, hB⟩ := h.exists_eq_toIsometryEquiv hX r.2
      refine ⟨Nat.one_le_iff_ne_zero.2 fun h0 => hd (by rw [← hr, h0, pow_zero]),
        k * B * k⁻¹, ?_, ?_⟩
      · rw [hB, map_mul, map_mul, map_inv]
      · rw [map_mul, map_mul, map_inv, conj_pow, ← hB, ← Subgroup.coe_pow, hr]
    rcases hk with ⟨a, ha, hk⟩ | hk
    · refine ⟨|Real.log (Complex.normSq a)|, fun r n hr => ?_⟩
      obtain ⟨hn, B, hB, hBn⟩ := hroot r n hr
      rw [hk] at hBn
      obtain ⟨b, rfl⟩ := exists_eq_dilationMatrix_of_commute ha (hBn ▸ Commute.self_pow _ n)
      refine ⟨(0, Real.log (Complex.normSq b)), ?_, ?_⟩
      · have hh := congrArg (fun e => (e default).height) hBn
        simp only [height_dilationMatrix_pow_smul] at hh
        rw [toIsometryEquiv_apply, dilationMatrix_smul_height] at hh
        simp only [default, mul_one] at hh
        rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), Real.norm_eq_abs, ← hh,
          Real.log_pow, abs_mul, Nat.abs_cast]
        exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hn)
      · show (toIsometryEquiv k * r * (toIsometryEquiv k)⁻¹) default = F _
        rw [hB, toIsometryEquiv_apply]
        ext1
        · simp [F, dilationMatrix_smul_base, default]
        · simp [F, dilationMatrix_smul_height, default,
            Real.exp_log (Complex.normSq_pos.2 b.ne_zero)]
    · refine ⟨1, fun r n hr => ?_⟩
      obtain ⟨hn, B, hB, hBn⟩ := hroot r n hr
      rw [hk] at hBn
      obtain ⟨w, hw⟩ := exists_eq_translationMatrix_of_commute (hBn ▸ Commute.self_pow _ n)
      refine ⟨(w, 0), ?_, ?_⟩
      · have hb := toIsometryEquiv_translationMatrix_zpow w n default
        rw [zpow_natCast, ← hw, hBn, toIsometryEquiv_apply, translationMatrix_smul_base] at hb
        simp only [default, zero_add, Int.cast_natCast] at hb
        have := congrArg norm hb
        rw [norm_mul, norm_one, Complex.norm_natCast] at this
        rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
        exact (le_mul_of_one_le_left (norm_nonneg _) (by exact_mod_cast hn)).trans this.ge
      · show (toIsometryEquiv k * r * (toIsometryEquiv k)⁻¹) default = F _
        rw [hB, hw, toIsometryEquiv_apply]
        ext1
        · simp [F, translationMatrix_smul_base, default]
        · simp [F, default]
  set p := (toIsometryEquiv k)⁻¹ (default : UpperHalfSpace3)
  set K := ⇑(toIsometryEquiv k)⁻¹ '' (F '' Metric.closedBall 0 M)
  have := h.properlyDiscontinuous
  have hfin : {r : Γ | r • p ∈ K}.Finite := by
    refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) (K := {p}) (L := K)
      isCompact_singleton (((isCompact_closedBall _ _).image hF).image
        (IsometryEquiv.continuous _))).subset fun r hr => ⟨r • p, ⟨p, rfl, rfl⟩, hr⟩
  have horders : (⋃ r ∈ {r : Γ | r • p ∈ K}, {n : ℕ | r ^ n = d}).Finite := by
    refine hfin.biUnion fun r _ => Subsingleton.finite fun n hn m hm => ?_
    have hr : r ≠ 1 := fun h1 => hd (by rw [← show r ^ n = d from hn, h1, one_pow])
    rcases lt_trichotomy n m with hlt | heq | hlt
    · refine (hr (h.eq_one_of_pow_eq_one hX r (m - n) (by omega) ?_)).elim
      rw [pow_sub r hlt.le, show r ^ m = d from hm, show r ^ n = d from hn, mul_inv_cancel]
    · exact heq
    · refine (hr (h.eq_one_of_pow_eq_one hX r (n - m) (by omega) ?_)).elim
      rw [pow_sub r hlt.le, show r ^ m = d from hm, show r ^ n = d from hn, mul_inv_cancel]
  obtain ⟨N, hN⟩ := horders.bddAbove
  refine ⟨N, fun r n hr => hN (mem_biUnion ?_ hr)⟩
  obtain ⟨v, hv, hrv⟩ := hM r n hr
  refine ⟨F v, mem_image_of_mem F (mem_closedBall_zero_iff.2 hv), ?_⟩
  rw [← hrv, IsometryEquiv.inv_apply_self]
  rfl

end IsUniformizingGroup

end Canon

end
