import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Commutation
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FundamentalDomain
import Mathlib.GroupTheory.ArchimedeanDensely
import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Commuting pairs in discrete free groups of isometries

A non-identity matrix with squared trace different from four is conjugate to a diagonal one, and
one of trace two to a translation. In a group that acts freely and properly discontinuously the
isometries along one axis form a cyclic group, so two independent commuting elements are
parabolic.

## Main results

* `Canon.UpperHalfSpace3.exists_conj_eq_translationMatrix`
* `Canon.IsUniformizingGroup.trace_sq_eq_four_of_commute`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups

namespace Canon

namespace UpperHalfSpace3

/-- The entries of a diagonal matrix. -/
theorem dilationMatrix_coe (a : ℂˣ) :
    ((dilationMatrix a : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) = !![(a : ℂ), 0; 0, (a : ℂ)⁻¹] := by
  simp [dilationMatrix]

/-- A matrix of squared trace different from four is conjugate to a diagonal matrix. -/
theorem exists_conj_eq_dilationMatrix {A : SL(2, ℂ)} (h : (A 0 0 + A 1 1) ^ 2 ≠ 4) :
    ∃ (g : SL(2, ℂ)) (a : ℂˣ), g * A * g⁻¹ = dilationMatrix a := by
  have hdet := A.det_coe
  rw [Matrix.det_fin_two] at hdet
  by_cases hc : A 1 0 = 0
  · rw [hc, mul_zero, sub_zero] at hdet
    have ha : A 0 0 ≠ 0 := left_ne_zero_of_mul (hdet.trans_ne one_ne_zero)
    have hne : A 0 0 - A 1 1 ≠ 0 := fun h0 =>
      h (by linear_combination (-(h0)) * (A 1 1 - A 0 0) + 4 * hdet)
    refine ⟨translationMatrix (A 0 1 / (A 0 0 - A 1 1)), Units.mk0 _ ha, ?_⟩
    have hd := eq_inv_of_mul_eq_one_right hdet
    have hw := div_mul_cancel₀ (A 0 1) hne
    rw [mul_inv_eq_iff_eq_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_mul, dilationMatrix_coe, translationMatrix_coe,
        Matrix.mul_apply, Fin.sum_univ_two, hc] <;> grind
  · obtain ⟨l, hl⟩ : ∃ l : ℂ, l ^ 2 - (A 0 0 + A 1 1) * l + 1 = 0 := by
      obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq ((A 0 0 + A 1 1) ^ 2 - 4) (n := 2) two_pos
      exact ⟨(A 0 0 + A 1 1 + s) / 2, by linear_combination (1 / 4 : ℂ) * hs⟩
    have hl0 : l ≠ 0 := fun h0 => by simp [h0] at hl
    set m := A 0 0 + A 1 1 - l with hm
    have hlm : m ≠ l := fun h0 =>
      h (by linear_combination (A 0 0 + A 1 1 - 2 * l) * h0 - 4 * hl + 0 * hm)
    set k := (A 1 0 * (m - l))⁻¹ with hk
    have hk' : k * A 1 0 * (m - l) = 1 := by
      rw [hk, mul_assoc, inv_mul_cancel₀ (mul_ne_zero hc (sub_ne_zero.2 hlm))]
    obtain ⟨g, hgc⟩ : ∃ g : SL(2, ℂ), (g : Matrix (Fin 2) (Fin 2) ℂ) =
        !![k * A 1 0, k * (l - A 0 0); A 1 0, m - A 0 0] :=
      ⟨⟨_, by rw [Matrix.det_fin_two_of]; linear_combination hk'⟩, rfl⟩
    have hm' : m = l⁻¹ := eq_inv_of_mul_eq_one_right (by linear_combination l * hm - hl)
    refine ⟨g, Units.mk0 l hl0, ?_⟩
    rw [mul_inv_eq_iff_eq_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hgc, Matrix.SpecialLinearGroup.coe_mul, dilationMatrix_coe,
        Matrix.mul_apply, Fin.sum_univ_two, ← hm'] <;>
      grind

/-- A non-identity matrix of trace two is conjugate to the translation by one. -/
theorem exists_conj_eq_translationMatrix {A : SL(2, ℂ)} (h : A 0 0 + A 1 1 = 2) (hA : A ≠ 1) :
    ∃ g : SL(2, ℂ), g * A * g⁻¹ = translationMatrix 1 := by
  have hdet := A.det_coe
  rw [Matrix.det_fin_two] at hdet
  by_cases hc : A 1 0 = 0
  · have ha : A 0 0 = 1 := by
      have : (A 0 0 - 1) ^ 2 = 0 := by linear_combination A 0 0 * h - hdet - A 0 1 * hc
      exact sub_eq_zero.1 (pow_eq_zero_iff (n := 2) two_ne_zero |>.1 this)
    have hd : A 1 1 = 1 := by linear_combination h - ha
    have hb : A 0 1 ≠ 0 := fun h0 => hA (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ha, hd, hc, h0])
    obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (A 0 1)⁻¹ (n := 2) two_pos
    have hk0 : k ≠ 0 := fun h0 => inv_ne_zero hb (by rw [← hk, h0]; ring)
    have hkb : k * A 0 1 = k⁻¹ := eq_inv_of_mul_eq_one_left (by
      rw [mul_right_comm, ← sq, hk, inv_mul_cancel₀ hb])
    refine ⟨dilationMatrix (Units.mk0 k hk0), ?_⟩
    rw [mul_inv_eq_iff_eq_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_mul, dilationMatrix_coe, translationMatrix_coe,
        Matrix.mul_apply, Fin.sum_univ_two, ha, hd, hc, hkb]
  · obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (-(A 1 0)⁻¹) (n := 2) two_pos
    obtain ⟨g, hgc⟩ : ∃ g : SL(2, ℂ), (g : Matrix (Fin 2) (Fin 2) ℂ) =
        !![0, k; k * A 1 0, k * (1 - A 0 0)] := ⟨⟨_, by
      rw [Matrix.det_fin_two_of]
      linear_combination -(A 1 0) * hk + mul_inv_cancel₀ hc⟩, rfl⟩
    refine ⟨g, ?_⟩
    rw [mul_inv_eq_iff_eq_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hgc, Matrix.SpecialLinearGroup.coe_mul, translationMatrix_coe,
        Matrix.mul_apply, Fin.sum_univ_two] <;> grind

/-- Diagonal matrices multiply entrywise. -/
theorem dilationMatrix_mul (a b : ℂˣ) :
    dilationMatrix (a * b) = dilationMatrix a * dilationMatrix b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.coe_mul, dilationMatrix_coe,
        Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

end UpperHalfSpace3

open UpperHalfSpace3

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {X : Type*} [TopologicalSpace X]

/-- Two independent commuting elements of a group acting freely and properly discontinuously are
parabolic: their squared traces are four. -/
theorem IsUniformizingGroup.trace_sq_eq_four_of_commute (h : IsUniformizingGroup Γ X)
    {A B : SL(2, ℂ)} (hA : toIsometryEquiv A ∈ Γ) (hB : toIsometryEquiv B ∈ Γ)
    (hcom : Commute (toIsometryEquiv A) (toIsometryEquiv B))
    (hind : ∀ m n : ℤ, toIsometryEquiv A ^ m = toIsometryEquiv B ^ n → m = 0 ∧ n = 0) :
    (A 0 0 + A 1 1) ^ 2 = 4 := by
  by_contra htr
  obtain ⟨g, a, hga⟩ := exists_conj_eq_dilationMatrix htr
  let D : ℂˣ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :=
    MonoidHom.mk' (fun b => toIsometryEquiv (g⁻¹ * dilationMatrix b * g)) fun b c => by
      rw [← map_mul, dilationMatrix_mul]
      congr 1
      group
  set L : ℂˣ → ℝ := fun b => Real.log (Complex.normSq b) with hL
  set p := g⁻¹ • (default : UpperHalfSpace3) with hp
  have hDp : ∀ b, g • D b p = dilationMatrix b • (default : UpperHalfSpace3) := fun b => by
    change g • ((g⁻¹ * dilationMatrix b * g) • g⁻¹ • (default : UpperHalfSpace3)) = _
    rw [mul_smul, mul_smul, smul_inv_smul, smul_inv_smul]
  have hone : ∀ b, L b = 0 → D b ∈ Γ → D b = 1 := fun b hb hmem => by
    have hn : Complex.normSq b = 1 := by
      have := Real.exp_log (Complex.normSq_pos.2 b.ne_zero)
      rwa [show Real.log (Complex.normSq b) = 0 from hb, Real.exp_zero, eq_comm] at this
    refine congrArg Subtype.val (h.eq_one_of_smul_eq ⟨D b, hmem⟩ p (MulAction.injective g ?_))
    change g • D b p = g • p
    rw [hDp, hp, smul_inv_smul]
    ext1 <;> simp [dilationMatrix_smul_base, dilationMatrix_smul_height, default, hn]
  have hDa : D a = toIsometryEquiv A := congrArg toIsometryEquiv (by rw [← hga]; group)
  have ha : L a ≠ 0 := fun h0 => one_ne_zero (hind 1 0 <| by
    rw [zpow_one, zpow_zero, ← hDa]; exact hone a h0 (hDa ▸ hA)).1
  -- the second matrix is diagonal in the same coordinates
  obtain ⟨b, hgb⟩ : ∃ b, g * B * g⁻¹ = dilationMatrix b := by
    set C := g * B * g⁻¹ with hC
    have hAC : dilationMatrix a * C = C * dilationMatrix a ∨
        dilationMatrix a * C = -(C * dilationMatrix a) := by
      refine mul_eq_or_eq_neg_of_commute ?_
      have := hcom.map (MulAut.conj (toIsometryEquiv g)).toMonoidHom
      simpa [← hga, hC] using this
    have hsq : (a : ℂ) ^ 2 ≠ 1 ∧ (a : ℂ) ^ 2 ≠ -1 := by
      constructor <;> refine fun h2 => ha ?_ <;>
      · have := congrArg Complex.normSq h2
        simp only [map_pow, map_one, Complex.normSq_neg] at this
        rw [pow_eq_one_iff_of_nonneg (Complex.normSq_nonneg _) two_ne_zero] at this
        simp [hL, this]
    have hinv : (a : ℂ) * (a : ℂ)⁻¹ = 1 := mul_inv_cancel₀ a.ne_zero
    obtain ⟨h01, h10⟩ : C 0 1 = 0 ∧ C 1 0 = 0 := by
      rcases hAC with h' | h' <;>
      · have e01 := congrArg (fun M : SL(2, ℂ) => M 0 1) h'
        have e10 := congrArg (fun M : SL(2, ℂ) => M 1 0) h'
        simp [Matrix.SpecialLinearGroup.coe_mul, dilationMatrix_coe,
        Matrix.mul_apply, Fin.sum_univ_two] at e01 e10
        constructor <;> grind
    have hdet := C.det_coe
    rw [Matrix.det_fin_two, h01, zero_mul, sub_zero] at hdet
    refine ⟨Units.mk0 (C 0 0) (left_ne_zero_of_mul (hdet.trans_ne one_ne_zero)), ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [dilationMatrix_coe, h01, h10, eq_inv_of_mul_eq_one_right hdet]
  have hDb : D b = toIsometryEquiv B := congrArg toIsometryEquiv (by rw [← hgb]; group)
  have hadd : ∀ b c, L (b * c) = L b + L c := fun b c => by
    simp only [hL, Units.val_mul, map_mul]
    exact Real.log_mul (Complex.normSq_pos.2 b.ne_zero).ne' (Complex.normSq_pos.2 c.ne_zero).ne'
  let Lh : Additive (Γ.comap D) →+ ℝ := AddMonoidHom.mk' (fun x => L (Additive.toMul x).1)
    fun x y => hadd _ _
  -- translation lengths along the axis do not accumulate at zero
  obtain ⟨ε, hε, hgap⟩ : ∃ ε > 0, Disjoint (Lh.range : Set ℝ) (Ioo 0 ε) := by
    have := h.properlyDiscontinuous
    have hfin : {γ : Γ | γ • p ∈ Metric.closedBall p (1 + Real.exp 1 ^ 3)}.Finite := by
      refine (ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ) (K := {p})
        (L := Metric.closedBall p (1 + Real.exp 1 ^ 3)) isCompact_singleton
        (isCompact_closedBall _ _)).subset fun γ hγ => ?_
      exact ⟨γ • p, ⟨p, rfl, rfl⟩, hγ⟩
    set F := (fun γ : Γ => Real.log (g • γ • p).height) ''
      {γ : Γ | γ • p ∈ Metric.closedBall p (1 + Real.exp 1 ^ 3)} ∩ Ioi 0 with hF
    obtain ⟨ε, hε0, hε⟩ : ∃ ε > 0, ∀ x ∈ F, ε ≤ x := by
      have hFf : F.Finite := (hfin.image _).inter_of_left _
      rcases F.eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, by simp [he]⟩
      · obtain ⟨m, hm, hle⟩ := F.exists_min_image id hFf hne
        exact ⟨m, hm.2, hle⟩
    refine ⟨min ε 1, lt_min hε0 one_pos, Set.disjoint_left.2 ?_⟩
    rintro _ ⟨x, rfl⟩ ⟨hx0, hx1⟩
    obtain ⟨⟨c, hc⟩, rfl⟩ := Additive.ofMul.surjective x
    change 0 < L c at hx0
    change L c < min ε 1 at hx1
    have hht : (dilationMatrix c • (default : UpperHalfSpace3)).height = Complex.normSq c := by
      simp [dilationMatrix_smul_height, default]
    refine (lt_min_iff.1 hx1).1.not_ge (hε _ ⟨⟨⟨D c, hc⟩, ?_, ?_⟩, hx0⟩)
    · change dist (D c p) p ≤ _
      rw [← (toIsometryEquiv g).dist_eq, toIsometryEquiv_apply, toIsometryEquiv_apply, hDp, hp,
        smul_inv_smul]
      set q := dilationMatrix c • (default : UpperHalfSpace3) with hq
      have hd : dist q default ≤ Real.cosh (dist q default) :=
        (Real.self_le_sinh_iff.2 dist_nonneg).trans (Real.sinh_lt_cosh _).le
      refine hd.trans ?_
      have hlo : 1 ≤ Complex.normSq c :=
        ((Real.log_pos_iff (Complex.normSq_nonneg _)).1 hx0).le
      have hhi : Complex.normSq c ≤ Real.exp 1 :=
        (Real.log_le_iff_le_exp (by linarith)).1 ((lt_min_iff.1 hx1).2.le)
      have hb : q.base = 0 := by simp [hq, dilationMatrix_smul_base, default]
      rw [cosh_dist, sq_dist_toEuclidean, hb, hht]
      simp only [default, Complex.zero_re, Complex.zero_im]
      have he := Real.add_one_le_exp (1 : ℝ)
      rw [add_le_add_iff_left, div_le_iff₀ (by linarith)]
      nlinarith [mul_le_mul_of_nonneg_left hlo (pow_nonneg (Real.exp_pos 1).le 3),
        mul_le_mul hhi hhi (by linarith) (Real.exp_pos 1).le]
    · change Real.log (g • D c p).height = L c
      rw [hDp, hht]
  obtain ⟨c, hc⟩ := AddSubgroup.cyclic_of_isolated_zero hε hgap
  rw [← AddSubgroup.zmultiples_eq_closure] at hc
  obtain ⟨i, hi⟩ : L a ∈ AddSubgroup.zmultiples c :=
    hc ▸ ⟨Additive.ofMul ⟨a, show D a ∈ Γ from hDa ▸ hA⟩, rfl⟩
  obtain ⟨j, hj⟩ : L b ∈ AddSubgroup.zmultiples c :=
    hc ▸ ⟨Additive.ofMul ⟨b, show D b ∈ Γ from hDb ▸ hB⟩, rfl⟩
  simp only [zsmul_eq_mul] at hi hj
  have hmem : D (a ^ j * (b ^ i)⁻¹) ∈ Γ := by
    rw [map_mul, map_inv, map_zpow, map_zpow, hDa, hDb]
    exact Γ.mul_mem (Γ.zpow_mem hA j) (Γ.inv_mem (Γ.zpow_mem hB i))
  have h1 := hone _ (by
    simp only [hL, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, map_mul,
      map_inv₀, map_zpow₀]
    rw [Real.log_mul (zpow_ne_zero _ (Complex.normSq_pos.2 a.ne_zero).ne')
      (inv_ne_zero (zpow_ne_zero _ (Complex.normSq_pos.2 b.ne_zero).ne')), Real.log_inv,
      Real.log_zpow, Real.log_zpow]
    change (j : ℝ) * L a + -((i : ℝ) * L b) = 0
    rw [← hi, ← hj]
    ring) hmem
  rw [map_mul, map_inv, map_zpow, map_zpow, hDa, hDb, mul_inv_eq_one] at h1
  have := (hind j i h1).2
  simp [this] at hi
  exact ha hi.symm

end Canon

end
