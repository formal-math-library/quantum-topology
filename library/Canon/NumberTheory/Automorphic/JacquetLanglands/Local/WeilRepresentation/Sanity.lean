import Canon.Lemmas.ComplementaryLemmas.SchwartzBruhat.Real
import Canon.Lemmas.ComplementaryLemmas.SchwartzBruhat.TotallyDisconnected
import Canon.Lemmas.ComplementaryLemmas.Weil.Equivariant
import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.WeilRepresentation
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

noncomputable section

open MeasureTheory Matrix TensorProduct

open scoped Pointwise

namespace WeilRep.Sanity

open ComplementaryLemmas

section Prod

variable {F : Type*} [Field F]

/-- The trace `τ(a, b) = a + b` of `F ⊕ F`. -/
abbrev prodTrace : F × F →ₗ[F] F := LinearMap.fst F F F + LinearMap.snd F F F

/-- The norm `ν(a, b) = ab` of `F ⊕ F`. -/
abbrev prodNorm : F × F →* F := MonoidHom.fst F F * MonoidHom.snd F F

/-- The unit `(u, v)` of `F ⊕ F`. -/
def prodUnit (u v : Fˣ) : (F × F)ˣ :=
  ⟨((u : F), (v : F)), ((u⁻¹ : Fˣ), (v⁻¹ : Fˣ)), by ext <;> simp, by ext <;> simp⟩

/-- On `F ⊕ F`, `ψ_K(a, b) = ψ(a) ψ(b)`. -/
theorem traceChar_prod_apply (ψ : AddChar F Circle) (a b : F) :
    traceChar ψ prodTrace (a, b) = ψ a * ψ b := by
  simp [traceChar, AddChar.map_add_eq_mul]

/-- `ψ_K` is nontrivial when `ψ` is (on `F ⊕ F`). -/
theorem traceChar_prod_ne_one (ψ : AddChar F Circle) (hψ : ψ ≠ 1) :
    traceChar ψ prodTrace ≠ 1 := by
  intro h
  apply hψ
  ext a
  have := DFunLike.congr_fun h (a, 0)
  simp [traceChar] at this
  simp [this]

/-- `⟨(1, 0), (a, b)⟩ = ψ(a)` on `F ⊕ F`. -/
theorem tracePairing_prod_apply (ψ : AddChar F Circle) (a b : F) :
    tracePairing ψ prodTrace (1, 0) (a, b) = ψ a := by
  simp [tracePairing, traceChar]

/-- `⟨0, y⟩ = 1`. -/
theorem tracePairing_zero_left {K : Type*} [Ring K] [Algebra F K] (ψ : AddChar F Circle)
    (τ : K →ₗ[F] F) (y : K) : tracePairing ψ τ 0 y = 1 := by
  simp [tracePairing]

/-- On `F ⊕ F`: `f(x + y) f(x)⁻¹ f(y)⁻¹ = ⟨x, y^ι⟩`. -/
theorem secondOrderChar_prod_test (ψ : AddChar F Circle) (x y : F × F) :
    secondOrderChar ψ prodNorm (x + y) * (secondOrderChar ψ prodNorm x)⁻¹ *
        (secondOrderChar ψ prodNorm y)⁻¹ = tracePairing ψ prodTrace x (y.2, y.1) := by
  simp only [secondOrderChar, tracePairing, traceChar, AddChar.mulShift_apply,
    AddChar.compAddMonoidHom_apply, ← AddChar.map_neg_eq_inv, ← AddChar.map_add_eq_mul]
  congr 1
  simp only [MonoidHom.mul_apply, MonoidHom.coe_fst, MonoidHom.coe_snd, Prod.fst_add,
    Prod.snd_add, LinearMap.toAddMonoidHom_coe, LinearMap.add_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, Prod.fst_mul, Prod.snd_mul]
  ring

/-- `f` is quadratic: `f(c x) = ψ(c² ν(x))` on `F ⊕ F`. -/
theorem secondOrderChar_prod_smul (ψ : AddChar F Circle) (c a b : F) :
    secondOrderChar ψ prodNorm (c * a, c * b) = ψ (c ^ 2 * (a * b)) := by
  simp only [secondOrderChar, MonoidHom.mul_apply, MonoidHom.coe_fst, MonoidHom.coe_snd]
  ring_nf

/-- `(u, u⁻¹) ∈ K′` for `F ⊕ F`. -/
theorem prodUnit_mem_normOne (u : Fˣ) : prodUnit u u⁻¹ ∈ normOne (prodNorm (F := F)) := by
  rw [normOne, MonoidHom.mem_ker]
  ext
  simp [prodUnit]

/-- `(χ ⊗ Ω)(u, 1) = χ(u) Ω(u, 1)` on `F ⊕ F`. -/
theorem normTwist_prod_apply {U : Type*} [AddCommGroup U] [Module ℂ U] (χ : Fˣ →* ℂˣ)
    (Ω : Representation ℂ (F × F)ˣ U) (u : Fˣ) :
    normTwist prodNorm χ Ω (prodUnit u 1) =
      ((χ u : ℂˣ) : ℂ) • (Ω (prodUnit u 1) : U →ₗ[ℂ] U) := by
  have hu : Units.map prodNorm (prodUnit u 1) = u := by ext; simp [prodUnit]
  show ((χ (Units.map prodNorm (prodUnit u 1)) : ℂˣ) : ℂ) • (Ω (prodUnit u 1) : U →ₗ[ℂ] U) = _
  rw [hu]

/-- `χ(u, 1) = χ(u)`: the character `χ ∘ ν` of `(F ⊕ F)^×` at `(u, 1)`. -/
theorem normCharacter_prod_apply (χ : Fˣ →* ℂˣ) (u : Fˣ) :
    normCharacter prodNorm χ (prodUnit u 1) 1 = χ u := by
  simp only [normCharacter, normTwist_prod_apply]
  simp

end Prod

section General

variable {F K : Type*} [Field F] [Ring K]

/-- The twist by the trivial character is `Ω`. -/
theorem normTwist_one {U : Type*} [AddCommGroup U] [Module ℂ U] (ν : K →* F)
    (Ω : Representation ℂ Kˣ U) : normTwist ν 1 Ω = Ω := by
  ext h v
  simp [normTwist]

/-- `χ ∘ ν` is trivial on `K′`. -/
theorem normCharacter_normOne (ν : K →* F) (χ : Fˣ →* ℂˣ) {h : Kˣ} (hh : h ∈ normOne ν) :
    normCharacter ν χ h = 1 := by
  show ((χ (Units.map ν h) : ℂˣ) : ℂ) • Representation.trivial ℂ Kˣ ℂ h = 1
  rw [MonoidHom.mem_ker.mp hh]
  simp [Module.End.one_eq_id]

/-- For `K = F`, `ν = id`: `G_+ = GL(2, F)`. -/
theorem gPlus_id : gPlus (MonoidHom.id F) = ⊤ :=
  eq_top_iff.mpr fun g _ =>
    Subgroup.mem_comap.mpr ⟨GeneralLinearGroup.det g, by simp [Units.map_id]⟩

/-- `diag(det g, 1)⁻¹ g = g` when `det g = 1`. -/
theorem slPart_of_det_eq_one (g : GL (Fin 2) F) (hg : GeneralLinearGroup.det g = 1) :
    ((slPart g : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = g := by
  show !![(((GeneralLinearGroup.det g)⁻¹ : Fˣ) : F), 0; 0, 1] * (g : Matrix (Fin 2) (Fin 2) F) = g
  rw [hg, inv_one, Units.val_one, ← Matrix.one_fin_two, one_mul]

/-- `diag(a, 1)` has trivial `SL(2, F)`-part: `slPart(diag(a, 1)) = 1`. -/
theorem slPart_diag (a : Fˣ) :
    slPart (GeneralLinearGroup.mkOfDetNeZero !![(a : F), 0; 0, 1] (by simp [det_fin_two_of])) =
      1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slPart, GeneralLinearGroup.val_det_apply, det_fin_two_of]

end General

section Real

/-- For `K = ℝ`, `ν(x) = x²`: `-1 ∈ K′` and `2 ∉ K′`. -/
theorem normOne_sq :
    (-1 : ℝˣ) ∈ normOne (powMonoidHom 2 : ℝ →* ℝ) ∧
      Units.mk0 (2 : ℝ) two_ne_zero ∉ normOne (powMonoidHom 2 : ℝ →* ℝ) := by
  refine ⟨?_, ?_⟩
  · rw [normOne, MonoidHom.mem_ker]; ext; simp
  · rw [normOne, MonoidHom.mem_ker, Units.ext_iff]; norm_num

/-- For `K = ℝ`, `ν(x) = x²`: `diag(-1, 1) ∉ G_+`. -/
theorem diag_neg_one_not_mem_gPlus :
    GeneralLinearGroup.mkOfDetNeZero !![(-1 : ℝ), 0; 0, 1] (by simp [det_fin_two_of]) ∉
      gPlus (powMonoidHom 2 : ℝ →* ℝ) := by
  rintro ⟨h, hh⟩
  have := congrArg (fun u : ℝˣ => (u : ℝ)) hh
  simp [GeneralLinearGroup.val_det_apply, det_fin_two_of] at this
  nlinarith [sq_nonneg (h : ℝ)]

/-- The module of `ℝ` is the absolute value: `α_ℝ(u) = |u|`. -/
theorem distribHaarChar_real (u : ℝˣ) : (distribHaarChar ℝ u : ℝ) = |(u : ℝ)| := by
  have hs : u • Set.Icc (0 : ℝ) 1 = (u : ℝ) • Set.Icc (0 : ℝ) 1 := by
    ext; simp [Set.mem_smul_set, Units.smul_def]
  rw [distribHaarChar_eq_of_measure_smul_eq_mul (μ := volume) (s := Set.Icc (0 : ℝ) 1)
    (r := Real.nnabs u) (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])
    (by rw [hs, Measure.addHaar_smul, Module.finrank_self, pow_one, ENNReal.ofReal,
      Real.toNNReal_abs])]
  exact Real.coe_nnabs _

/-- Tate's integral against `δ_u` on `ℝ^×`, `ω = 1`, `Φ = 1`: `Z = |u|^s`. -/
theorem tateZeta_real_dirac [MeasurableSpace ℝˣ] [MeasurableSingletonClass ℝˣ] (u : ℝˣ) (s : ℂ) :
    tateZeta (Measure.dirac u) 1 s (fun _ => 1) = ((|(u : ℝ)| : ℝ) : ℂ) ^ s := by
  rw [tateZeta, integral_dirac, distribHaarChar_real]
  simp

end Real

section Complex

/-- The module of `ℂ` is the square of the absolute value: `α_ℂ(u) = |u|²` (the source's
normalised `|z|_ℂ`). -/
theorem distribHaarChar_complex (u : ℂˣ) : (distribHaarChar ℂ u : ℝ) = ‖(u : ℂ)‖ ^ 2 := by
  have hs : u • Metric.closedBall (0 : ℂ) 1 = (u : ℂ) • Metric.closedBall (0 : ℂ) 1 := by
    ext; simp only [Set.mem_smul_set, Units.smul_def]
  have key : distribHaarChar ℂ u = ‖(u : ℂ)‖₊ ^ 2 := by
    refine distribHaarChar_eq_of_measure_smul_eq_mul (μ := volume)
      (s := Metric.closedBall (0 : ℂ) 1)
      (by simp only [Complex.volume_closedBall, ENNReal.ofReal_one, one_pow, one_mul, ne_eq,
        ENNReal.coe_eq_zero, NNReal.pi_pos.ne', not_false_eq_true])
      (by simp only [Complex.volume_closedBall, ENNReal.ofReal_one, one_pow, one_mul, ne_eq,
        ENNReal.coe_ne_top, not_false_eq_true]) ?_
    rw [hs, smul_closedBall _ _ zero_le_one, smul_zero, Complex.volume_closedBall,
      Complex.volume_closedBall, mul_one, ENNReal.ofReal_one, one_pow, one_mul]
    congr 1
    rw [ENNReal.coe_pow, ofReal_norm, enorm_eq_nnnorm]
  rw [key]
  simp only [NNReal.coe_pow, coe_nnnorm]

/-- Tate's integral against `δ_u` on `ℂ^×`, `ω = 1`, `Φ = 1`: `Z = (|u|²)^s`. -/
theorem tateZeta_complex_dirac [MeasurableSpace ℂˣ] [MeasurableSingletonClass ℂˣ] (u : ℂˣ)
    (s : ℂ) : tateZeta (Measure.dirac u) 1 s (fun _ => 1) = ((‖(u : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ s := by
  rw [tateZeta, integral_dirac, distribHaarChar_complex]
  simp only [MonoidHom.one_apply, Units.val_one, mul_one, Complex.ofReal_pow, one_mul]

end Complex

section Analysis

variable {F : Type*} [Field F]

/-- `Φ̃(a, b) = ψ(b) Φ(a, 1)` against `δ_1`. -/
theorem partialFourier_dirac [MeasurableSpace F] [MeasurableSingletonClass F] (ψ : AddChar F Circle)
    (Φ : F × F → ℂ) (a b : F) :
    partialFourier ψ (Measure.dirac 1) Φ (a, b) = ψ b • Φ (a, 1) := by
  rw [partialFourier, integral_dirac, mul_one]

/-- Agreement with Mathlib: `Φ̃(a, b) = 𝓕(Φ(a, ·))(-b)` (Mathlib's kernel is `e(-L v w)`). -/
theorem partialFourier_eq_fourierIntegral [MeasurableSpace F] (ψ : AddChar F Circle) (μ : Measure F)
    (Φ : F × F → ℂ) (a b : F) :
    partialFourier ψ μ Φ (a, b) =
      VectorFourier.fourierIntegral ψ μ (LinearMap.mul F F) (fun y => Φ (a, y)) (-b) := by
  simp only [partialFourier, VectorFourier.fourierIntegral, LinearMap.mul_apply', mul_neg,
    neg_neg, mul_comm]

/-- Tate's integral against `δ_u` is `Φ(u) ω(u) |u|^s`. -/
theorem tateZeta_dirac [TopologicalSpace F] [IsTopologicalRing F] [LocallyCompactSpace F]
    [MeasurableSpace Fˣ] [MeasurableSingletonClass Fˣ] (ω : Fˣ →* ℂˣ) (s : ℂ) (Φ : F → ℂ)
    (u : Fˣ) :
    tateZeta (Measure.dirac u) ω s Φ = Φ u * ω u * ((distribHaarChar F u : ℝ) : ℂ) ^ s := by
  rw [tateZeta, integral_dirac]

end Analysis

section Schwartz

variable {F K U : Type*} [Field F] [Ring K] [TopologicalSpace K] [IsTopologicalRing K]
  [AddCommGroup U] [Module ℂ U]

/-- `λ(b)Φ(bx) = Φ(x)`. -/
theorem leftTranslation_apply_mul (b : Kˣ) (Φ : schwartzBruhat K) (x : K) :
    (leftTranslation b Φ : K → ℂ) (b * x) = (Φ : K → ℂ) x := by
  show (Φ : K → ℂ) (↑b⁻¹ * (↑b * x)) = (Φ : K → ℂ) x
  rw [← mul_assoc, Units.inv_mul, one_mul]

/-- `ρ(b)Φ(xb⁻¹) = Φ(x)`. -/
theorem rightTranslation_apply_mul (b : Kˣ) (Φ : schwartzBruhat K) (x : K) :
    (rightTranslation b Φ : K → ℂ) (x * ↑b⁻¹) = (Φ : K → ℂ) x := by
  show (Φ : K → ℂ) (x * ↑b⁻¹ * ↑b) = (Φ : K → ℂ) x
  rw [mul_assoc, Units.inv_mul, mul_one]

/-- On a commutative `K`, `λ(b) = ρ(b⁻¹)`. -/
theorem leftTranslation_eq_rightTranslation_inv {L : Type*} [CommRing L] [TopologicalSpace L]
    [IsTopologicalRing L] (b : Lˣ) : leftTranslation (K := L) b = rightTranslation b⁻¹ := by
  ext Φ x
  show (Φ : L → ℂ) (↑b⁻¹ * x) = (Φ : L → ℂ) (x * ↑b⁻¹)
  rw [mul_comm]

omit [IsTopologicalRing K] in
/-- `(r ⊗ 1)(g)(φ ⊗ u) = r(g)φ ⊗ u`. -/
theorem weilTensor_tmul (r : Representation ℂ (SpecialLinearGroup (Fin 2) F) (schwartzBruhat K))
    (g : SpecialLinearGroup (Fin 2) F) (φ : schwartzBruhat K) (u : U) :
    weilTensor r U g (φ ⊗ₜ u) = r g φ ⊗ₜ u := by
  simp [weilTensor]

omit [IsTopologicalRing K] in
/-- `S(K, ℂ) = S(K)`: under `S(K) ⊗ ℂ ≅ S(K)`, `r ⊗ 1` is `r`. -/
theorem weilTensor_rid (r : Representation ℂ (SpecialLinearGroup (Fin 2) F) (schwartzBruhat K))
    (g : SpecialLinearGroup (Fin 2) F) :
    (TensorProduct.rid ℂ (schwartzBruhat K)).toLinearMap ∘ₗ weilTensor r ℂ g =
      r g ∘ₗ (TensorProduct.rid ℂ (schwartzBruhat K)).toLinearMap := by
  ext φ
  simp [weilTensor]

/-- A right-`K′`-invariant `φ` gives `φ ⊗ u ∈ S(K, 1)`. -/
theorem tmul_mem_equivariantSchwartz (ν : K →* F) (φ : schwartzBruhat K)
    (hφ : ∀ h ∈ normOne ν, rightTranslation h φ = φ) (u : U) :
    φ ⊗ₜ u ∈ equivariantSchwartz ν (Representation.trivial ℂ Kˣ U) := by
  intro h hh
  rw [TensorProduct.map_tmul, hφ h hh]
  rfl

/-- For `U = ℂ`: `φ ⊗ 1 ∈ S(K, Ω)` exactly if `φ(xh) = Ω(h)⁻¹φ(x)` for `h ∈ K′`. -/
theorem tmul_one_mem_equivariantSchwartz_iff (ν : K →* F) (Ω : Representation ℂ Kˣ ℂ)
    (φ : schwartzBruhat K) :
    φ ⊗ₜ (1 : ℂ) ∈ equivariantSchwartz ν Ω ↔
      ∀ h ∈ normOne ν, ∀ x, (φ : K → ℂ) (x * h) = Ω h⁻¹ ((φ : K → ℂ) x) := by
  refine forall₂_congr fun h hh => ?_
  have h1 : ∀ z : ℂ, Ω h z = z * Ω h 1 := fun z => by
    rw [← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have h2 : ∀ z : ℂ, Ω h⁻¹ (Ω h z) = z := fun z => by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  have h3 : ∀ z : ℂ, Ω h (Ω h⁻¹ z) = z := fun z => by
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  rw [TensorProduct.map_tmul, ← (TensorProduct.rid ℂ (schwartzBruhat K)).injective.eq_iff,
    TensorProduct.rid_tmul, TensorProduct.rid_tmul, one_smul, Subtype.ext_iff, funext_iff]
  refine forall_congr' fun x => ?_
  show Ω h 1 * (φ : K → ℂ) (x * h) = _ ↔ _
  rw [mul_comm, ← h1]
  exact ⟨fun e => by rw [← e, h2], fun e => by rw [e, h3]⟩

end Schwartz

section Extension

variable {F K U : Type*} [Field F] [Ring K] [TopologicalSpace K] [IsTopologicalRing K]
  [LocallyCompactSpace K] [AddCommGroup U] [Module ℂ U] {ν : K →* F}
  (hν : IsCompact (normOne ν : Set Kˣ))
  {r : Representation ℂ (SpecialLinearGroup (Fin 2) F) (schwartzBruhat K)}
  (hr : Weil.IsCovariant ν r) (Ω : Representation ℂ Kˣ U)

/-- `r_Ω` extends `r`: if `det g = 1` then `r_Ω(g) = (r ⊗ 1)(slPart g)`, and `slPart g = g`. -/
theorem extendedWeil_of_det_eq_one (g : gPlus ν)
    (hg : GeneralLinearGroup.det (g : GL (Fin 2) F) = 1) (Φ : equivariantSchwartz ν Ω) :
    (extendedWeil ν hν r hr Ω g Φ : schwartzBruhat K ⊗[ℂ] U) =
        weilTensor r U (slPart g) Φ ∧
      ((slPart g : SpecialLinearGroup (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
        ((g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) := by
  refine ⟨?_, slPart_of_det_eq_one _ hg⟩
  rw [Weil.extendedWeil_apply hν hr Ω (h := 1) (by rw [hg, map_one])]
  simp [Weil.extendedOperator, Module.End.one_eq_id]

/-- The source's formula for `r_Ω(diag(a, 1))`: if `a = ν(h)` then
`r_Ω(diag(a, 1))Φ = |h|_K^{1/2} (ρ(h) ⊗ Ω(h))Φ`. -/
theorem extendedWeil_diag (h : Kˣ) (g : gPlus ν)
    (hg : ((g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = !![ν h, 0; 0, 1])
    (Φ : equivariantSchwartz ν Ω) :
    (extendedWeil ν hν r hr Ω g Φ : schwartzBruhat K ⊗[ℂ] U) =
      ((NNReal.sqrt (distribHaarChar K h) : ℝ) : ℂ) •
        TensorProduct.map (rightTranslation h) (Ω h) Φ := by
  have hdet : GeneralLinearGroup.det (g : GL (Fin 2) F) = Units.map ν h := by
    ext; rw [GeneralLinearGroup.val_det_apply, hg, det_fin_two_of, mul_one, mul_zero, sub_zero]; rfl
  have h0 : ν h ≠ 0 := (Units.map ν h).ne_zero
  have hsl : slPart (g : GL (Fin 2) F) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [slPart, hdet, hg, h0]
  rw [Weil.extendedWeil_apply hν hr Ω hdet, Weil.extendedOperator, hsl,
    map_one]
  rfl

end Extension

section Field

variable {F U : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [AddCommGroup U]
  [Module ℂ U]

/-- For `K = F`, `ν = id` (`K′ = 1`): `S(K, Ω) = S(K, U)`. -/
theorem equivariantSchwartz_id (Ω : Representation ℂ Fˣ U) :
    equivariantSchwartz (MonoidHom.id F) Ω = ⊤ := by
  refine eq_top_iff.mpr fun Φ _ h hh => ?_
  have h1 : h = 1 := by simpa [normOne, Units.map_id] using hh
  subst h1
  rw [map_one, map_one, TensorProduct.map_one]
  rfl

/-- The indicator `1_{1}` of `{1}` on a discrete field, an element of `S(F)`. -/
def indicatorOne [DiscreteTopology F] : schwartzBruhat F :=
  ⟨Set.indicator {1} 1, by
    rw [schwartzBruhat_eq_smoothCompactSupportVec]
    exact ⟨IsLocallyConstant.of_discrete _,
      HasCompactSupport.intro isCompact_singleton fun _ hx => Set.indicator_of_notMem hx _⟩⟩

/-- `S(K, Ω)` is proper: for a discrete `K = F` (`char F ≠ 2`), `ν(x) = x²` (`K′ = {±1}`) and
`Ω(-1) = -1` on `ℂ`, `1_{1} ⊗ 1 ∉ S(K, Ω)`. -/
theorem indicatorOne_tmul_notMem_equivariantSchwartz [DiscreteTopology F]
    (hF : ringChar F ≠ 2) (Ω : Representation ℂ Fˣ ℂ) (hΩ : Ω (-1) = -1) :
    indicatorOne ⊗ₜ (1 : ℂ) ∉ equivariantSchwartz (powMonoidHom 2 : F →* F) Ω := by
  rw [tmul_one_mem_equivariantSchwartz_iff]
  intro hmem
  have hh : (-1 : Fˣ) ∈ normOne (powMonoidHom 2 : F →* F) := by
    rw [normOne, MonoidHom.mem_ker]; ext; simp
  have key := hmem (-1) hh 1
  have hne : (-1 : F) ≠ 1 := Ring.neg_one_ne_one_of_char_ne_two hF
  rw [inv_neg_one, hΩ] at key
  simp [indicatorOne, hne] at key

end Field

section L2

variable {F K U : Type*} [Field F] [Ring K] [TopologicalSpace K] [IsTopologicalRing K]
  [MeasurableSpace K] [NormedAddCommGroup U] [NormedSpace ℂ U]

omit [IsTopologicalRing K] [MeasurableSpace K] in
/-- `φ ⊗ u` is the function `x ↦ φ(x) u`. -/
theorem evalTensor_tmul (φ : schwartzBruhat K) (u : U) :
    evalTensor (φ ⊗ₜ u) = fun x => (φ : K → ℂ) x • u := by
  simp [evalTensor]

/-- `L²(K, Ω)` is closed in `L²(K, U)`. -/
theorem isClosed_l2Equivariant (μ : Measure K) (ν : K →* F) (Ω : Representation ℂ Kˣ U) :
    IsClosed (l2Equivariant μ ν Ω : Set (Lp U 2 μ)) :=
  Submodule.isClosed_topologicalClosure _

/-- The class of `Φ ∈ S(K, Ω)` lies in `L²(K, Ω)`. -/
theorem mem_l2Equivariant (μ : Measure K) (ν : K →* F) (Ω : Representation ℂ Kˣ U)
    {Φ : schwartzBruhat K ⊗[ℂ] U} (hΦ : Φ ∈ equivariantSchwartz ν Ω) (f : Lp U 2 μ)
    (hf : (f : K → U) =ᵐ[μ] evalTensor Φ) : f ∈ l2Equivariant μ ν Ω :=
  Submodule.le_topologicalClosure _ ⟨Φ, hΦ, hf⟩

/-- If `S(K, Ω) = 0` then `L²(K, Ω) = 0`. -/
theorem l2Equivariant_eq_bot (μ : Measure K) (ν : K →* F) (Ω : Representation ℂ Kˣ U)
    (hS : equivariantSchwartz ν Ω = ⊥) : l2Equivariant μ ν Ω = ⊥ := by
  refine eq_bot_iff.mpr (Submodule.topologicalClosure_minimal _ ?_ ?_)
  · rintro f ⟨Φ, hΦ, hf⟩
    rw [hS, Submodule.mem_bot] at hΦ
    subst hΦ
    rw [map_zero] at hf
    exact (Submodule.mem_bot ℂ).mpr (Lp.eq_zero_iff_ae_eq_zero.mpr hf)
  · rw [Submodule.bot_coe]
    exact isClosed_singleton

end L2

section ComplexPlane

theorem norm_eq_one_of_mem_normOne {h : ℂˣ} (hh : h ∈ normOne (Complex.normSq : ℂ →* ℝ)) :
    ‖(h : ℂ)‖ = 1 := by
  have h1 : Complex.normSq (h : ℂ) = 1 := congrArg Units.val (MonoidHom.mem_ker.1 hh)
  rw [Complex.normSq_eq_norm_sq] at h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1

variable {n : ℤ} {Ω : Representation ℂ ℂˣ ℂ}
  (hΩ : ∀ h ∈ normOne (Complex.normSq : ℂ →* ℝ), ∀ z, Ω h z = ((h ^ n : ℂˣ) : ℂ) * z)

include hΩ in
/-- A Schwartz function on `ℂ` with `Φ(xh) = h⁻ⁿΦ(x)` for `|h| = 1` lies in `S(ℂ, Ω)`, if
`Ω(h) = hⁿ` for `|h| = 1`. -/
theorem schwartzMap_tmul_mem_equivariantSchwartz {Φ : SchwartzMap ℂ ℂ}
    (hΦ : ∀ h : ℂˣ, ‖(h : ℂ)‖ = 1 → ∀ x, Φ (x * h) = ((h ^ (-n) : ℂˣ) : ℂ) * Φ x) :
    schwartzMapEquiv ℂ Φ ⊗ₜ (1 : ℂ) ∈ equivariantSchwartz (Complex.normSq : ℂ →* ℝ) Ω := by
  refine (tmul_one_mem_equivariantSchwartz_iff _ _ _).2 fun h hh x => ?_
  rw [hΩ _ (inv_mem hh), _root_.inv_zpow', coe_schwartzMapEquiv]
  exact hΦ h (norm_eq_one_of_mem_normOne hh) x

include hΩ in
/-- The archimedean case `K = ℂ`, `F = ℝ`, `ν(x) = |x|²`: `S(ℂ, Ω)` has infinite dimension for
every character `Ω(h) = hⁿ` of `K′ = {|h| = 1}`. -/
theorem not_finite_equivariantSchwartz_complex :
    ¬ Module.Finite ℂ (equivariantSchwartz (Complex.normSq : ℂ →* ℝ) Ω) := fun hfin => by
  obtain ⟨Φ, hli, hΦ⟩ := Weil.exists_linearIndependent_equivariant n
  let T : schwartzBruhat ℂ ⊗[ℂ] ℂ →ₗ[ℂ] SchwartzMap ℂ ℂ :=
    (schwartzMapEquiv ℂ).symm.toLinearMap ∘ₗ (TensorProduct.rid ℂ _).toLinearMap
  let S := (equivariantSchwartz (Complex.normSq : ℂ →* ℝ) Ω).map T
  have h1 : FiniteDimensional ℂ S := Module.Finite.iff_fg.2 ((Module.Finite.iff_fg.1 hfin).map T)
  have h2 k : Φ k ∈ S := ⟨_, schwartzMap_tmul_mem_equivariantSchwartz hΩ (hΦ k), by simp [T]⟩
  have h3 : LinearIndependent ℂ fun k => (⟨_, h2 k⟩ : S) :=
    LinearIndependent.of_comp (Submodule.subtype _) hli
  have := h3.finite_of_isNoetherian
  exact not_finite ℕ

include hΩ in
/-- The archimedean case `K = ℂ`, `F = ℝ`, `ν(x) = |x|²`: `L²(ℂ, Ω)` has infinite dimension for
every character `Ω(h) = hⁿ` of `K′ = {|h| = 1}`. -/
theorem not_finite_l2Equivariant_complex :
    ¬ Module.Finite ℂ (l2Equivariant volume (Complex.normSq : ℂ →* ℝ) Ω) := fun _ => by
  obtain ⟨Φ, hli, hΦ⟩ := Weil.exists_linearIndependent_equivariant n
  have h1 : LinearIndependent ℂ fun k => (Φ k).toLp 2 volume :=
    hli.map' (SchwartzMap.toLpCLM ℂ ℂ 2 volume).toLinearMap
      (LinearMap.ker_eq_bot.2 (SchwartzMap.injective_toLp 2 volume))
  have h2 k : (Φ k).toLp 2 volume ∈ l2Equivariant volume (Complex.normSq : ℂ →* ℝ) Ω := by
    refine mem_l2Equivariant _ _ _ (schwartzMap_tmul_mem_equivariantSchwartz hΩ (hΦ k)) _ ?_
    rw [evalTensor_tmul]
    simpa [coe_schwartzMapEquiv] using (Φ k).coeFn_toLp 2 volume
  have h3 : LinearIndependent ℂ
      fun k => (⟨_, h2 k⟩ : l2Equivariant volume (Complex.normSq : ℂ →* ℝ) Ω) :=
    LinearIndependent.of_comp (Submodule.subtype _) h1
  have := h3.finite_of_isNoetherian
  exact not_finite ℕ

end ComplexPlane

end WeilRep.Sanity
