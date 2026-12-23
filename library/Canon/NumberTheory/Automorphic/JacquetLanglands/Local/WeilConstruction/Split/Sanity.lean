import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.WeilConstruction.Split

noncomputable section

open MeasureTheory Matrix

namespace WeilRep.Split.Sanity

open ComplementaryLemmas

variable {F : Type*} [Field F]

/-- `diag(a, 1)` in `GL(2, F)`. -/
abbrev diagOne (a : Fˣ) : GL (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero !![(a : F), 0; 0, 1]
    (by simp only [det_fin_two_of, mul_one, mul_zero, sub_zero, ne_eq, Units.ne_zero,
      not_false_eq_true])

/-- `n(x) = (1 x; 0 1)` in `SL(2, F)`. -/
def unipotentSL (x : F) : SpecialLinearGroup (Fin 2) F :=
  ⟨!![1, x; 0, 1], by simp only [det_fin_two_of, mul_one, mul_zero, sub_zero]⟩

/-- `det(diag(a, 1) s) = a` for `s ∈ SL(2, F)`. -/
theorem det_diagOne_mul (a : Fˣ) (s : SpecialLinearGroup (Fin 2) F) :
    GeneralLinearGroup.det (diagOne a * (s : GL (Fin 2) F)) = a := by
  ext
  simp only [map_mul, SpecialLinearGroup.coeToGL_det, mul_one, GeneralLinearGroup.val_det_apply,
    GeneralLinearGroup.val_mkOfDetNeZero, det_fin_two_of, mul_zero, sub_zero]

/-- The `SL(2, F)`-part of `diag(a, 1) s` is `s`. -/
theorem slPart_diagOne_mul (a : Fˣ) (s : SpecialLinearGroup (Fin 2) F) :
    slPart (diagOne a * (s : GL (Fin 2) F)) = s := by
  apply Subtype.ext
  show !![(((GeneralLinearGroup.det (diagOne a * (s : GL (Fin 2) F)))⁻¹ : Fˣ) : F), 0; 0, 1] *
    ((diagOne a * (s : GL (Fin 2) F) : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = s
  rw [det_diagOne_mul, Units.val_mul, ← mul_assoc]
  have h : !![((a⁻¹ : Fˣ) : F), 0; 0, 1] *
      ((diagOne a : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Units.val_inv_eq_inv_val, GeneralLinearGroup.val_mkOfDetNeZero, Fin.zero_eta,
        Fin.mk_one, Fin.isValue, cons_mul, Nat.succ_eq_add_one, Nat.reduceAdd, vecMul_cons,
        head_cons, smul_cons, smul_eq_mul, ne_eq, Units.ne_zero, not_false_eq_true,
        inv_mul_cancel₀, mul_zero, smul_empty, tail_cons, zero_smul, empty_vecMul, add_zero,
        one_smul, zero_add, empty_mul, Equiv.symm_apply_apply, of_apply, cons_val', cons_val_zero,
        cons_val_one, cons_val_fin_one, one_apply_eq, one_apply_ne, zero_ne_one, one_ne_zero]
  rw [h, one_mul]; rfl

/-- The `SL(2, F)`-part of `s ∈ SL(2, F)` is `s`. -/
theorem slPart_toGL (s : SpecialLinearGroup (Fin 2) F) : slPart (s : GL (Fin 2) F) = s := by
  apply Subtype.ext
  have h : ((GeneralLinearGroup.det (s : GL (Fin 2) F) : Fˣ) : F) = 1 := by
    rw [GeneralLinearGroup.val_det_apply]; exact s.2
  show !![(((GeneralLinearGroup.det (s : GL (Fin 2) F))⁻¹ : Fˣ) : F), 0; 0, 1] *
    ((s : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = s
  rw [Units.val_inv_eq_inv_val, h, inv_one, ← Matrix.one_fin_two, one_mul]; rfl

/-- `det s = 1` in `F^×` for `s ∈ SL(2, F)`. -/
theorem det_toGL (s : SpecialLinearGroup (Fin 2) F) :
    GeneralLinearGroup.det (s : GL (Fin 2) F) = 1 := by
  ext; rw [GeneralLinearGroup.val_det_apply]; exact s.2

/-- `(a, b) ∈ (F × F)^×` from `a, b ∈ F^×`, as a pair. -/
theorem prodUnits_symm_val (a b : Fˣ) :
    ((MulEquiv.prodUnits.symm (a, b) : (F × F)ˣ) : F × F) = ((a : F), (b : F)) := rfl

variable [TopologicalSpace F] [IsTopologicalRing F]

/-- The right translation `ρ(h)Φ(x) = Φ(xh)` of `WeilRepresentation`, evaluated. -/
theorem rightTranslation_apply (h : (F × F)ˣ) (Φ : schwartzBruhat (F × F)) (x : F × F) :
    (rightTranslation h Φ : F × F → ℂ) x = (Φ : F × F → ℂ) (x * h) := rfl

section Extension

/-- Characterisation (Proposition 1.6(i) on `diag(a, 1) SL(2, F)`):
`r(diag(a, 1) s)Φ(x₁, x₂) = (r(s)Φ)(x₁a, x₂)`, i.e. `r(diag(a, 1) s) = ρ(diag(a, 1)) r(s)`. -/
theorem splitWeil_diagOne_mul_apply
    (r : Representation ℂ (SpecialLinearGroup (Fin 2) F) (schwartzBruhat (F × F)))
    (a : Fˣ) (s : SpecialLinearGroup (Fin 2) F) (Φ : schwartzBruhat (F × F)) (x₁ x₂ : F) :
    (splitWeil r (diagOne a * (s : GL (Fin 2) F)) Φ : F × F → ℂ) (x₁, x₂) =
      (r s Φ : F × F → ℂ) (x₁ * a, x₂) := by
  rw [splitWeil, det_diagOne_mul, slPart_diagOne_mul, LinearMap.comp_apply, rightTranslation_apply,
    prodUnits_symm_val, Prod.mk_mul_mk, Units.val_one, mul_one]

/-- Agreement: `splitWeil r` extends `r`, `r(s) = r(s)` for `s ∈ SL(2, F)`. -/
theorem splitWeil_toGL
    (r : Representation ℂ (SpecialLinearGroup (Fin 2) F) (schwartzBruhat (F × F)))
    (s : SpecialLinearGroup (Fin 2) F) :
    splitWeil r (s : GL (Fin 2) F) = r s := by
  have h : MulEquiv.prodUnits.symm (GeneralLinearGroup.det (s : GL (Fin 2) F), (1 : Fˣ)) =
      (1 : (F × F)ˣ) := by
    rw [det_toGL]; exact map_one _
  rw [splitWeil, h, map_one, slPart_toGL]
  exact LinearMap.ext fun _ => rfl

variable [LocallyCompactSpace F] (ω₁ : Fˣ →* ℂˣ)

/-- Characterisation: `r_Ω(diag(a, 1))Φ(x₁, x₂) = |a|_F^{1/2} ω₁(a) Φ(x₁a, x₂)`, the source's
`r_Ω(diag(a, 1))Φ(x) = |h|_K^{1/2} Ω(h) Φ(xh)` at `h = (a, 1)`. -/
theorem splitTwistedWeil_diagOne_apply
    (r : Representation ℂ (SpecialLinearGroup (Fin 2) F) (schwartzBruhat (F × F)))
    (a : Fˣ) (Φ : schwartzBruhat (F × F)) (x₁ x₂ : F) :
    (splitTwistedWeil r ω₁ (diagOne a) Φ : F × F → ℂ) (x₁, x₂) =
      ((NNReal.sqrt (distribHaarChar F a) : ℝ) : ℂ) * ((ω₁ a : ℂˣ) : ℂ) *
        (Φ : F × F → ℂ) (x₁ * a, x₂) := by
  have hg : diagOne a = diagOne a * ((1 : SpecialLinearGroup (Fin 2) F) : GL (Fin 2) F) := by
    rw [map_one, mul_one]
  have hd : GeneralLinearGroup.det (diagOne a) = a := by rw [hg]; exact det_diagOne_mul a 1
  rw [splitTwistedWeil, hd, LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply, hg,
    splitWeil_diagOne_mul_apply, map_one r, smul_eq_mul]
  rfl

/-- Agreement: `r_Ω(s) = r(s)` for `s ∈ SL(2, F)` (`|1|_F^{1/2} ω₁(1) = 1`). -/
theorem splitTwistedWeil_toGL
    (r : Representation ℂ (SpecialLinearGroup (Fin 2) F) (schwartzBruhat (F × F)))
    (s : SpecialLinearGroup (Fin 2) F) :
    splitTwistedWeil r ω₁ (s : GL (Fin 2) F) = r s := by
  rw [splitTwistedWeil, det_toGL, map_one (distribHaarChar F), map_one ω₁, NNReal.sqrt_one,
    splitWeil_toGL]
  simp only [NNReal.coe_one, Complex.ofReal_one, Units.val_one, mul_one, one_smul]

end Extension

section Pairing

variable [MeasurableSpace Fˣ] (dt : Measure Fˣ) (ω₁ ω₂ : Fˣ →* ℂˣ)

/-- Characterisation: `θ` is `K′`-equivariant, `Ω(h) θ(Ω, ρ(h)Φ) = θ(Ω, Φ)` for `h = (c, c⁻¹)`
of norm one and `d^×t` Haar (the invariance making `W_Φ` well defined on `S(K, Ω)`). -/
theorem splitPairing_rightTranslation [MeasurableMul Fˣ] [dt.IsMulLeftInvariant] (c : Fˣ)
    (Φ : schwartzBruhat (F × F)) :
    ((ω₁ c : ℂˣ) : ℂ) * ((ω₂ c⁻¹ : ℂˣ) : ℂ) *
        splitPairing dt ω₁ ω₂ (rightTranslation (MulEquiv.prodUnits.symm (c, c⁻¹)) Φ) =
      splitPairing dt ω₁ ω₂ Φ := by
  rw [splitPairing, splitPairing, ← integral_const_mul]
  conv_rhs => rw [← integral_mul_left_eq_self _ c]
  congr 1; funext t
  rw [rightTranslation_apply, prodUnits_symm_val, Prod.mk_mul_mk]
  show _ = ((ω₁ (c * t) : ℂˣ) : ℂ) * ((ω₂ (c * t)⁻¹ : ℂˣ) : ℂ) *
    (Φ : F × F → ℂ) (((c * t : Fˣ) : F), (((c * t)⁻¹ : Fˣ) : F))
  simp only [_root_.mul_inv_rev, map_mul, Units.val_mul]
  rw [mul_comm (c : F) (t : F)]
  ring

omit [IsTopologicalRing F] in
/-- Degenerate: `θ(Ω, Φ) = 0` when `Φ` vanishes on the norm-one hyperbola `x₁x₂ = 1`. -/
theorem splitPairing_eq_zero (Φ : schwartzBruhat (F × F))
    (hΦ : ∀ x : F × F, x.1 * x.2 = 1 → (Φ : F × F → ℂ) x = 0) :
    splitPairing dt ω₁ ω₂ Φ = 0 := by
  have h : ∀ t : Fˣ, ((ω₁ t : ℂˣ) : ℂ) * ((ω₂ t⁻¹ : ℂˣ) : ℂ) *
      (Φ : F × F → ℂ) ((t : F), ((t⁻¹ : Fˣ) : F)) = 0 :=
    fun t => by rw [hΦ _ (Units.mul_inv t), mul_zero]
  simp only [splitPairing, h, integral_zero]

end Pairing

section Whittaker

variable [LocallyCompactSpace F] [MeasurableSpace Fˣ] (dt : Measure Fˣ) (ω₁ ω₂ : Fˣ →* ℂˣ)

/-- Characterisation (`ξ(b)φ_Φ = φ_{r_Ω(b)Φ}` for `b = diag(c, 1)`): `φ_{r_Ω(diag(c, 1))Φ}(a) =
φ_Φ(ac)`. -/
theorem splitKirillovFunction_diagOne
    (r : Representation ℂ (SpecialLinearGroup (Fin 2) F) (schwartzBruhat (F × F)))
    (a c : Fˣ) (Φ : schwartzBruhat (F × F)) :
    splitKirillovFunction dt r ω₁ ω₂ (splitTwistedWeil r ω₁ (diagOne c) Φ) a =
      splitKirillovFunction dt r ω₁ ω₂ Φ (a * c) := by
  show splitPairing dt ω₁ ω₂ (splitTwistedWeil r ω₁ (diagOne a)
      (splitTwistedWeil r ω₁ (diagOne c) Φ)) =
    splitPairing dt ω₁ ω₂ (splitTwistedWeil r ω₁ (diagOne (a * c)) Φ)
  unfold splitPairing
  congr 1; funext t
  rw [splitTwistedWeil_diagOne_apply, splitTwistedWeil_diagOne_apply,
    splitTwistedWeil_diagOne_apply, map_mul, NNReal.sqrt_mul, map_mul, Units.val_mul,
    Units.val_mul, mul_assoc (t : F)]
  push_cast
  ring

/-- Characterisation (Whittaker property, `ξ(n(x))φ_Φ = φ_{r_Ω(n(x))Φ}`): if `r` acts on `n(x)` by
Weil's formula `r(n(x))Φ(y) = ψ(x y₁y₂)Φ(y)`, then `φ_{r_Ω(n(x))Φ}(a) = ψ(ax) φ_Φ(a)`. -/
theorem splitKirillovFunction_unipotent
    (r : Representation ℂ (SpecialLinearGroup (Fin 2) F) (schwartzBruhat (F × F)))
    (ψ : AddChar F Circle)
    (hr : ∀ (x : F) (Φ : schwartzBruhat (F × F)) (y : F × F),
      (r (unipotentSL x) Φ : F × F → ℂ) y = (ψ (x * (y.1 * y.2)) : ℂ) * (Φ : F × F → ℂ) y)
    (x : F) (a : Fˣ) (Φ : schwartzBruhat (F × F)) :
    splitKirillovFunction dt r ω₁ ω₂
        (splitTwistedWeil r ω₁ (unipotentSL x : GL (Fin 2) F) Φ) a =
      (ψ ((a : F) * x) : ℂ) * splitKirillovFunction dt r ω₁ ω₂ Φ a := by
  show splitPairing dt ω₁ ω₂ (splitTwistedWeil r ω₁ (diagOne a)
      (splitTwistedWeil r ω₁ (unipotentSL x : GL (Fin 2) F) Φ)) =
    (ψ ((a : F) * x) : ℂ) * splitPairing dt ω₁ ω₂ (splitTwistedWeil r ω₁ (diagOne a) Φ)
  rw [splitTwistedWeil_toGL]
  unfold splitPairing
  rw [← integral_const_mul]
  congr 1; funext t
  rw [splitTwistedWeil_diagOne_apply, splitTwistedWeil_diagOne_apply, hr]
  have ht : x * ((t : F) * a * ((t⁻¹ : Fˣ) : F)) = (a : F) * x := by
    rw [mul_right_comm, Units.mul_inv, one_mul, mul_comm]
  rw [ht]
  ring

/-- Characterisation (`W_Φ` off the diagonal, for every `r`): `W_Φ(g s) = W_{r(s)Φ}(g)` for
`g ∈ GL(2, F)` and `s ∈ SL(2, F)`. -/
theorem splitWhittaker_mul_SL
    (r : Representation ℂ (SpecialLinearGroup (Fin 2) F) (schwartzBruhat (F × F)))
    (Φ : schwartzBruhat (F × F))
    (g : GL (Fin 2) F) (s : SpecialLinearGroup (Fin 2) F) :
    splitWhittaker dt r ω₁ ω₂ Φ (g * (s : GL (Fin 2) F)) =
      splitWhittaker dt r ω₁ ω₂ (r s Φ) g := by
  have hdet : GeneralLinearGroup.det (g * (s : GL (Fin 2) F)) = GeneralLinearGroup.det g := by
    ext; simp only [map_mul, Units.val_mul, GeneralLinearGroup.val_det_apply]
    rw [show ((s : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = s from rfl, s.2, mul_one]
  have hsl : slPart (g * (s : GL (Fin 2) F)) = slPart g * s := by
    apply Subtype.ext
    show !![(((GeneralLinearGroup.det (g * (s : GL (Fin 2) F)))⁻¹ : Fˣ) : F), 0; 0, 1] *
      ((g * (s : GL (Fin 2) F) : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      !![(((GeneralLinearGroup.det g)⁻¹ : Fˣ) : F), 0; 0, 1] * (g : Matrix (Fin 2) (Fin 2) F) * s
    rw [hdet, Units.val_mul, mul_assoc]; rfl
  simp only [splitWhittaker, splitTwistedWeil, splitWeil, hdet, hsl, map_mul,
    LinearMap.smul_apply, LinearMap.comp_apply, Module.End.mul_apply]

/-- Degenerate: `φ_Φ(a) = 0` when `Φ` vanishes on the hyperbola `x₁x₂ = a` (`φ_Φ(a)` only sees
`Φ` there), for every `r`. -/
theorem splitKirillovFunction_eq_zero
    (r : Representation ℂ (SpecialLinearGroup (Fin 2) F) (schwartzBruhat (F × F)))
    (Φ : schwartzBruhat (F × F)) (a : Fˣ)
    (hΦ : ∀ x : F × F, x.1 * x.2 = a → (Φ : F × F → ℂ) x = 0) :
    splitKirillovFunction dt r ω₁ ω₂ Φ a = 0 := by
  show splitPairing dt ω₁ ω₂ (splitTwistedWeil r ω₁ (diagOne a) Φ) = 0
  apply splitPairing_eq_zero
  rintro ⟨x₁, x₂⟩ h
  rw [splitTwistedWeil_diagOne_apply, hΦ, mul_zero]
  show x₁ * a * x₂ = a
  rw [mul_right_comm, h, one_mul]

end Whittaker

section Zeta

variable [MeasurableSpace Fˣ] (dx : Measure Fˣ) [SFinite dx] (ω₁ ω₂ : Fˣ →* ℂˣ)

/-- Agreement with Tate: for `Φ(x₁, x₂) = φ₁(x₁)φ₂(x₂)`, `Z(ω₁, ω₂, Φ) = Z(ω₁, φ₁) Z(ω₂, φ₂)`,
the product of Tate's local zeta integrals (`tateZeta` at `s = 0`). -/
theorem splitLocalZeta_of_mul [LocallyCompactSpace F] (Φ : schwartzBruhat (F × F)) (φ₁ φ₂ : F → ℂ)
    (hΦ : ∀ x : F × F, (Φ : F × F → ℂ) x = φ₁ x.1 * φ₂ x.2) :
    splitLocalZeta dx ω₁ ω₂ Φ = tateZeta dx ω₁ 0 φ₁ * tateZeta dx ω₂ 0 φ₂ := by
  simp only [splitLocalZeta, tateZeta, Complex.cpow_zero, mul_one, hΦ]
  rw [← integral_prod_mul]
  congr 1; funext x
  ring

/-- Characterisation: `Ω(c) Z(Ω, ρ(c)Φ) = Z(Ω, Φ)` for `c = (c₁, c₂) ∈ K^×` and `d^×x` Haar
(`Z` is a `K^×`-eigendistribution with eigencharacter `Ω⁻¹`). -/
theorem splitLocalZeta_rightTranslation [MeasurableMul Fˣ] [dx.IsMulLeftInvariant] (c₁ c₂ : Fˣ)
    (Φ : schwartzBruhat (F × F)) :
    ((ω₁ c₁ : ℂˣ) : ℂ) * ((ω₂ c₂ : ℂˣ) : ℂ) *
        splitLocalZeta dx ω₁ ω₂ (rightTranslation (MulEquiv.prodUnits.symm (c₁, c₂)) Φ) =
      splitLocalZeta dx ω₁ ω₂ Φ := by
  have : MeasurableMul (Fˣ × Fˣ) :=
    ⟨fun c => (measurable_const_mul c.1).prodMap (measurable_const_mul c.2),
      fun c => (measurable_mul_const c.1).prodMap (measurable_mul_const c.2)⟩
  rw [splitLocalZeta, splitLocalZeta, ← integral_const_mul]
  conv_rhs => rw [← integral_mul_left_eq_self _ (c₁, c₂)]
  congr 1; funext x
  rw [rightTranslation_apply, prodUnits_symm_val, Prod.mk_mul_mk]
  show _ = (Φ : F × F → ℂ) (((c₁ * x.1 : Fˣ) : F), ((c₂ * x.2 : Fˣ) : F)) *
    ((ω₁ (c₁ * x.1) : ℂˣ) : ℂ) * ((ω₂ (c₂ * x.2) : ℂˣ) : ℂ)
  simp only [map_mul, Units.val_mul]
  rw [mul_comm (x.1 : F) (c₁ : F), mul_comm (x.2 : F) (c₂ : F)]
  ring

omit [IsTopologicalRing F] in
/-- Degenerate: for the zero measure `d^×x = 0`, `Z(ω₁, ω₂, Φ) = 0`. -/
theorem splitLocalZeta_zero_measure (Φ : schwartzBruhat (F × F)) :
    splitLocalZeta (0 : Measure Fˣ) ω₁ ω₂ Φ = 0 := by
  simp only [splitLocalZeta, Measure.prod_zero, integral_zero_measure]

end Zeta

end WeilRep.Split.Sanity
