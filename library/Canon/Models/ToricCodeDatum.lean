import Canon.Models.PointedFusion
import Canon.CategoryTheory.Monoidal.Fusion.ModularData.Abstract

namespace ToricCodeDatum

noncomputable section

open CategoryTheory MonoidalCategory Limits RibbonCategory Matrix
open PointedFusion PointedFusion.GMat
open scoped PointedFusion.HMat PointedFusion.GMat

/-- The labels `1, e, m, ψ` of the toric code, all self-dual, `1` the unit. -/
def toricLabels : LabelSet (Fin 4) := ⟨0, id, fun _ => rfl, rfl⟩

/-- The fusion rules `X_i X_j = X_{i ⊕ j}` of `ℤ/2 × ℤ/2`, as a table on `1, e, m, ψ`. -/
def fAdd : Fin 4 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

/-- The fusion matrices `N^k_{ij} = [k = i ⊕ j]`. -/
def nQ (i : Fin 4) : Matrix (Fin 4) (Fin 4) ℚ := of fun j k => if k = fAdd i j then 1 else 0

/-- The unnormalised `S`-matrix `S̃_{xy} = (-1)^{x₁ y₂ + x₂ y₁}` of the toric code. -/
def sT : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 1, 1, 1; 1, 1, -1, -1; 1, -1, 1, -1; 1, -1, -1, 1]

/-- The `T`-matrix `diag(θ) = diag(1, 1, 1, -1)` of the toric code. -/
def tT : Matrix (Fin 4) (Fin 4) ℂ := diagonal ![1, 1, 1, -1]

/-- `S̃ S̃ = 4 · 1`. -/
theorem sT_mul_self : sT * sT = (4 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sT, mul_apply, Fin.sum_univ_four, one_apply] <;> norm_num

/-- `S̃² = 4 E` entrywise, `E_ik = δ_{i k*}` the charge conjugation (all labels self-dual). -/
theorem sT_sq_apply (i k : Fin 4) :
    ∑ j, sT i j * sT j k = 4 * toricLabels.chargeConjugation ℂ i k := by
  have h := congrFun (congrFun sT_mul_self i) k
  rw [mul_apply] at h
  rw [h]
  by_cases hik : i = k
  · simp [hik, LabelSet.chargeConjugation, toricLabels]
  · simp [hik, LabelSet.chargeConjugation, toricLabels, one_apply]

/-- `S̃` is real: `S̃* = S̃`. -/
theorem star_sT : star sT = sT := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sT, star_apply]

/-- `Σ_i d_i² = 4`. -/
theorem sum_sq : ∑ i, sT i toricLabels.unit ^ 2 = 4 := by
  simp [sT, Fin.sum_univ_four, toricLabels]
  norm_num

/-- `√4 = 2`. -/
theorem sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- The toric-code modular fusion rule `(N; S̃)`. -/
def toricRule : ModularFusionRule toricLabels where
  N := nQ
  sTilde := sT
  sTilde_unit_unit := rfl
  sTilde_dual i j := by fin_cases i <;> fin_cases j <;> simp [sT, toricLabels]
  sTilde_ne_zero i := by fin_cases i <;> simp [sT, toricLabels]
  isSymm := IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl
  unitary := by
    rw [sum_sq, mem_unitaryGroup_iff', star_smul, star_sT, Matrix.smul_mul, Matrix.mul_smul,
      sT_mul_self, smul_smul, smul_smul]
    simp only [Complex.re_ofNat, sqrt_four, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    norm_num
  verlinde i := by
    ext j l
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [nQ, fAdd, sT, toricLabels, mul_apply, Fin.sum_univ_four]

/-- `(S̃ T)³ = 8 · 1`. -/
theorem sT_mul_tT_cube : (sT * tT) ^ 3 = (8 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have h1 : sT * tT = !![1, 1, 1, -1; 1, 1, -1, 1; 1, -1, 1, 1; 1, -1, -1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sT, tT, mul_apply, Fin.sum_univ_four]
  have h2 : (sT * tT) * (sT * tT) =
      !![2, 2, 2, 2; 2, 2, -2, -2; 2, -2, 2, -2; -2, 2, 2, -2] := by
    rw [h1]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_four] <;> norm_num
  rw [pow_three, ← mul_assoc, h2, h1]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_four, one_apply] <;> norm_num

/-- The toric-code modular symbol: `S = S̃ / 2`, `T = diag(1, 1, 1, -1)`. -/
def toricSymbol : ModularSymbol toricLabels where
  toModularFusionRule := toricRule
  S := (1 / 2 : ℂ) • sT
  T := tT
  sTilde_eq := by
    show sT = _
    rw [smul_smul]
    simp [sT, toricLabels]
  N_nat i j l := ⟨if l = fAdd i j then 1 else 0, by
    simp only [toricRule, nQ, of_apply]; split_ifs <;> simp⟩
  isDiag_T := isDiag_diagonal _
  T_unit := by simp [tT, toricLabels]
  modular_rel := by
    show ((1 / 2 : ℂ) • sT * tT) ^ 3 =
      ((∑ i, tT i i * sT i 0 ^ 2) * ((1 / 2 : ℂ) • sT) 0 0) • ((1 / 2 : ℂ) • sT) ^ 2
    rw [Matrix.smul_mul, smul_pow, smul_pow, sT_mul_tT_cube, sq sT, sT_mul_self, smul_smul,
      smul_smul, smul_smul]
    congr 1
    simp [sT, tT, Fin.sum_univ_four]
    norm_num
  S_sq := by
    rw [smul_pow, sq sT, sT_mul_self, smul_smul]
    ext i j
    simp [LabelSet.chargeConjugation, toricLabels, one_apply]
    by_cases h : i = j
    · simp [h]; norm_num
    · simp [h]
  norm_T i := by fin_cases i <;> simp [tT]
  T_dual _ := rfl

/-- The toric-code bicharacter `b(x, y) = (-1)^{x₁ y₂}` on `ℤ/2 × ℤ/2`. -/
def toricSign : SignForm (ZMod 2 × ZMod 2) where
  b x y := if x.1 = 1 ∧ y.2 = 1 then -1 else 1
  add_left := by decide
  add_right := by decide
  sq := by decide
  two := by decide

/-- The toric code `C(ℤ/2 × ℤ/2, q)` on the shared carrier. -/
abbrev ToricCode : Type 1 := GMat toricSign

/-- The labels `1, e, m, ψ` as elements `(0,0), (1,0), (0,1), (1,1)` of `ℤ/2 × ℤ/2`. -/
def pt : Fin 4 ≃ ZMod 2 × ZMod 2 where
  toFun := ![(0, 0), (1, 0), (0, 1), (1, 1)]
  invFun x := if x = (0, 0) then 0 else if x = (1, 0) then 1 else if x = (0, 1) then 2 else 3
  left_inv := by decide
  right_inv := by decide

/-- The labelling `Fin 4 ≃ O(C)` of the simple objects of the toric code. -/
def label : Fin 4 ≃ SimpleClass ToricCode := pt.trans classEquiv

/-- A sum over `ℤ/2` is `f 0 + f 1`. -/
theorem sum_zmod2 (f : ZMod 2 → ℂ) : ∑ g, f g = f 0 + f 1 := Fin.sum_univ_two f

/-- The double braiding of the toric code has trivial left kernel. -/
theorem toric_nondeg (y : ZMod 2 × ZMod 2 → ℂ)
    (hy : ∀ h, ∑ g, y g * (bc toricSign g h * bc toricSign h g) = 0) : y = 0 := by
  have e00 := hy (0, 0)
  have e10 := hy (1, 0)
  have e01 := hy (0, 1)
  have e11 := hy (1, 1)
  simp only [Fintype.sum_prod_type, sum_zmod2, bc, toricSign] at e00 e10 e01 e11
  norm_num at e00 e10 e01 e11
  have h00 : y (0, 0) = 0 := by linear_combination (e00 + e10 + e01 + e11) / 4
  have h10 : y (1, 0) = 0 := by linear_combination (e00 + e10 - e01 - e11) / 4
  have h01 : y (0, 1) = 0 := by linear_combination (e00 - e10 + e01 - e11) / 4
  have h11 : y (1, 1) = 0 := by linear_combination (e00 - e10 - e01 + e11) / 4
  have hc : ∀ g : ZMod 2, g = 0 ∨ g = 1 := by decide
  funext ⟨g₁, g₂⟩
  rcases hc g₁ with rfl | rfl <;> rcases hc g₂ with rfl | rfl <;> assumption

/-- Field `isModular`: the toric code is modular. -/
theorem isModular : RibbonCategory.IsModular ToricCode := isModular_of toric_nondeg

/-- Field `label_unit`: the label `1` is the unit object. -/
theorem label_unit : Nonempty ((label toricLabels.unit).1.out ≅ 𝟙_ ToricCode) :=
  Quotient.mk_out (s := isIsomorphicSetoid _) (simpleObj toricSign 0)

/-- A simple class is `ℂ_g` in its degree. -/
def sIso (i : SimpleClass ToricCode) : i.1.out ≅ simpleObj toricSign (cdeg i) :=
  haveI := i.2
  haveI : IsIso (basisVec i.1.out (Classical.choice (nonempty_label i.1.out))) :=
    (Simple.mono_isIso_iff_nonzero _).2 (basisVec_ne_zero _ _)
  (asIso (basisVec i.1.out (Classical.choice (nonempty_label i.1.out)))).symm

/-- `ℂ_a ⊗ ℂ_b ≅ ℂ_{a+b}`. -/
def tensorSimpleObj (a b : ZMod 2 × ZMod 2) :
    simpleObj toricSign a ⊗ simpleObj toricSign b ≅ simpleObj toricSign (a + b) :=
  GMat.permIso (X := simpleObj toricSign a ⊗ simpleObj toricSign b)
    (Y := simpleObj toricSign (a + b)) (fun _ => PUnit.unit)
    (fun _ => (PUnit.unit, PUnit.unit)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- Simple objects of different degrees are not isomorphic. -/
theorem iso_simpleObj_iff (a b : ZMod 2 × ZMod 2) :
    Nonempty (simpleObj toricSign a ≅ simpleObj toricSign b) ↔ a = b := by
  refine ⟨fun ⟨e⟩ => ?_, fun h => h ▸ ⟨Iso.refl _⟩⟩
  by_contra hab
  have h : e.hom = 0 := Subtype.ext (HMat.hom_ext fun _ _ => GMat.hom_zero e.hom hab)
  exact GMat.one_ne_zero_end a (by rw [← e.hom_inv_id, h, Limits.zero_comp])

/-- The table `fAdd` is addition in `ℤ/2 × ℤ/2` under the labels. -/
theorem pt_add_iff : ∀ i j k : Fin 4, (pt k = pt i + pt j ↔ k = fAdd i j) := by decide

/-- `End(ℂ_g) = ℂ` is one-dimensional. -/
theorem finrank_end_simpleObj (g : ZMod 2 × ZMod 2) :
    Module.finrank ℂ (simpleObj toricSign g ⟶ simpleObj toricSign g) = 1 := by
  have htop : graded (simpleObj toricSign g) (simpleObj toricSign g) = ⊤ :=
    Submodule.eq_top_iff'.2 fun _ _ _ h => absurd rfl h
  change Module.finrank ℂ (graded (simpleObj toricSign g) (simpleObj toricSign g)) = 1
  rw [htop, finrank_top]
  change Module.finrank ℂ (Matrix PUnit.{1} PUnit.{1} ℂ) = 1
  simp [Module.finrank_matrix]

/-- Field `fusionCoeff_eq`: `N^k_{ij} = dim Hom(X_k, X_i ⊗ X_j)`. -/
theorem fusionCoeff_eq (i j k : Fin 4) :
    (fusionCoeff ℂ (label i) (label j) (label k) : ℚ) = toricSymbol.N i j k := by
  have hk := (label k).2
  have e := tensorIso (sIso (label i)) (sIso (label j)) ≪≫ tensorSimpleObj _ _
  have : Simple ((label i).1.out ⊗ (label j).1.out) := Simple.of_iso e
  have hiff : Nonempty ((label k).1.out ≅ (label i).1.out ⊗ (label j).1.out) ↔
      pt k = pt i + pt j := by
    have hd : ∀ l, cdeg (label l) = pt l := fun l => cdeg_cls (pt l)
    rw [← hd, ← hd, ← hd]
    exact ⟨fun ⟨f⟩ => (iso_simpleObj_iff _ _).1 ⟨(sIso _).symm ≪≫ f ≪≫ e⟩,
      fun h => ⟨sIso _ ≪≫ eqToIso (by rw [h]) ≪≫ e.symm⟩⟩
  have hp : (pt k = pt i + pt j) ↔ k = fAdd i j := pt_add_iff i j k
  rw [fusionCoeff]
  simp only [toricSymbol, toricRule, nQ, of_apply]
  by_cases h : k = fAdd i j
  · obtain ⟨φ⟩ := hiff.2 (hp.2 h)
    have h1 : Module.finrank ℂ ((label k).1.out ⟶ (label i).1.out ⊗ (label j).1.out) = 1 :=
      ((Linear.homCongr ℂ (Iso.refl _) φ.symm).finrank_eq.trans
        (Linear.homCongr ℂ (sIso (label k)) (sIso (label k))).finrank_eq).trans
        (finrank_end_simpleObj _)
    rw [if_pos h]
    exact_mod_cast h1
  · rw [if_neg h, finrank_hom_simple_simple_eq_zero_of_not_iso ℂ
      (fun h' => h (hp.1 (hiff.1 ⟨h'⟩)))]
    simp

/-- Field `sMatrix_eq`: `s_{X_i*, X_j} = S̃_ij`. -/
theorem sMatrix_eq (i j : Fin 4) :
    RibbonCategory.sMatrix ToricCode (label i) (label j) = toricSymbol.sTilde i j := by
  rw [sMatrix_apply]
  change bc toricSign (cdeg (cls (pt i))) (cdeg (cls (pt j))) *
    bc toricSign (cdeg (cls (pt j))) (cdeg (cls (pt i))) = sT i j
  rw [cdeg_cls, cdeg_cls]
  fin_cases i <;> fin_cases j <;> simp [bc, toricSign, pt, sT]

/-- The twist of a simple object of degree `g` is `b(g, g)`. -/
theorem twistScalar_simple (X : ToricCode) [Simple X] (x : X.X.ι) :
    twistScalar X = bc toricSign (X.deg x) (X.deg x) := by
  have h : (BalancedCategory.twist X).hom = bc toricSign (X.deg x) (X.deg x) • 𝟙 X :=
    Subtype.ext (HMat.hom_ext fun a b => by
      rw [twist_hom_val, label_unique X x a, label_unique X x b]
      simp [HMat.wperm, HMat.id_apply])
  have hs := Classical.epsilon_spec (p := fun c : ℂ => (BalancedCategory.twist X).hom = c • 𝟙 X)
    ⟨_, h⟩
  exact smul_left_injective ℂ (id_nonzero X) (hs.symm.trans h)

/-- Field `twist_eq`: `θ_{X_i} = T_ii`. -/
theorem twist_eq (i : Fin 4) : twistScalar (label i).1.out = toricSymbol.twist i := by
  have := (label i).2
  rw [twistScalar_simple _ (Classical.choice (nonempty_label _))]
  change bc toricSign (cdeg (cls (pt i))) (cdeg (cls (pt i))) = tT i i
  rw [cdeg_cls]
  fin_cases i <;> simp [bc, toricSign, pt, tT]

end

end ToricCodeDatum
