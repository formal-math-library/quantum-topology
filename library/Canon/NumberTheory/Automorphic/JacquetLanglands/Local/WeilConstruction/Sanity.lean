import Canon.Lemmas.ComplementaryLemmas.SchwartzBruhat.TotallyDisconnected
import Canon.Lemmas.ComplementaryLemmas.Weil.Complex
import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.WeilConstruction
import Mathlib.Analysis.InnerProductSpace.Basic

noncomputable section

open MeasureTheory Matrix TensorProduct

namespace WeilRep.Sanity

section Group

variable {F K : Type*} [Field F] [Ring K]

/-- `(1 x; 0 1)` in `GL(2, F)`. -/
def unipotent (x : F) : GL (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero !![1, x; 0, 1] (by simp [det_fin_two_of])

/-- `diag(a, b)` in `GL(2, F)`. -/
def diag2 (a b : Fˣ) : GL (Fin 2) F :=
  GeneralLinearGroup.mkOfDetNeZero !![(a : F), 0; 0, (b : F)] (by simp [det_fin_two_of])

/-- `(1 x; 0 1) ∈ B_+` for every `x ∈ F`. -/
theorem unipotent_mem_mirabolicPlus (ν : K →* F) (x : F) : unipotent x ∈ mirabolicPlus ν := by
  refine Subgroup.mem_inf.mpr ⟨Subgroup.mem_comap.mpr (MonoidHom.mem_range.mpr ⟨1, ?_⟩), ?_⟩
  · ext; simp [unipotent, GeneralLinearGroup.val_det_apply, det_fin_two_of]
  · show Pi.single 1 1 ᵥ* ((unipotent x : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = Pi.single 1 1
    ext i; fin_cases i <;> simp [unipotent, vecMul, dotProduct, Fin.sum_univ_two]

/-- `diag(a, 1) ∈ B_+` for `a ∈ F_+`. -/
theorem diag2_mem_mirabolicPlus (ν : K →* F) (a : (Units.map ν).range) :
    diag2 (a : Fˣ) 1 ∈ mirabolicPlus ν := by
  refine Subgroup.mem_inf.mpr ⟨Subgroup.mem_comap.mpr ?_, ?_⟩
  · convert a.2; ext; simp [diag2, GeneralLinearGroup.val_det_apply, det_fin_two_of]
  · show Pi.single 1 1 ᵥ* ((diag2 (a : Fˣ) 1 : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
      Pi.single 1 1
    ext i; fin_cases i <;> simp [diag2, vecMul, dotProduct, Fin.sum_univ_two]

/-- Non-instance: the upper-triangular `diag(1, 2)` is not in `B_+` (`K = ℝ`, `ν = id`): `B_+`
is the mirabolic, not the Borel, subgroup. -/
theorem diag_one_two_not_mem_mirabolicPlus :
    diag2 (1 : ℝˣ) (Units.mk0 2 two_ne_zero) ∉ mirabolicPlus (MonoidHom.id ℝ) := by
  intro h
  have h2 : Pi.single 1 1 ᵥ* ((diag2 (1 : ℝˣ) (Units.mk0 2 two_ne_zero) : GL (Fin 2) ℝ) :
      Matrix (Fin 2) (Fin 2) ℝ) = Pi.single 1 1 := (Subgroup.mem_inf.mp h).2
  have h3 := congrFun h2 1
  norm_num [diag2, vecMul, dotProduct, Fin.sum_univ_two] at h3

/-- Non-instance: `diag(-1, 1) ∉ B_+` for `K = ℝ`, `ν(x) = x²` (`-1 ∉ F_+ = ℝ_{>0}`). -/
theorem diag_neg_one_not_mem_mirabolicPlus :
    diag2 (-1 : ℝˣ) 1 ∉ mirabolicPlus (powMonoidHom 2 : ℝ →* ℝ) := by
  intro h
  obtain ⟨u, hu⟩ := MonoidHom.mem_range.mp (Subgroup.mem_comap.mp (Subgroup.mem_inf.mp h).1)
  have := congrArg (fun u : ℝˣ => (u : ℝ)) hu
  simp [diag2, GeneralLinearGroup.val_det_apply, det_fin_two_of] at this
  nlinarith [sq_nonneg (u : ℝ)]

/-- `diag(a, 1)` as an element of `B_+`. -/
def diagB (ν : K →* F) (a : (Units.map ν).range) : mirabolicPlus ν :=
  ⟨diag2 (a : Fˣ) 1, diag2_mem_mirabolicPlus ν a⟩

/-- `(1 x; 0 1)` as an element of `B_+`. -/
def unipotentB (ν : K →* F) (x : F) : mirabolicPlus ν :=
  ⟨unipotent x, unipotent_mem_mirabolicPlus ν x⟩

variable {U : Type*} [AddCommGroup U] [Module ℂ U]

/-- The source's formula `ξ(diag(a, 1))φ(β) = φ(βa)`. -/
theorem mirabolicPlusAction_diag (ν : K →* F) (ψ : AddChar F Circle) (a β : (Units.map ν).range)
    (φ : (Units.map ν).range → U) : mirabolicPlusAction ν ψ U (diagB ν a) φ β = φ (β * a) := by
  have hd : mirabolicPlusDet ν (diagB ν a) = a := by
    ext; show Matrix.det _ = _; simp [diagB, diag2, det_fin_two_of]
  simp only [mirabolicPlusAction, LinearMap.coe_mk, AddHom.coe_mk, hd]
  simp [diagB, diag2]

/-- The source's formula `ξ((1 x; 0 1))φ(β) = ψ(βx) φ(β)`. -/
theorem mirabolicPlusAction_unipotent (ν : K →* F) (ψ : AddChar F Circle) (x : F)
    (β : (Units.map ν).range) (φ : (Units.map ν).range → U) :
    mirabolicPlusAction ν ψ U (unipotentB ν x) φ β = (ψ (((β : Fˣ) : F) * x) : ℂ) • φ β := by
  have hd : mirabolicPlusDet ν (unipotentB ν x) = 1 := by
    ext; show Matrix.det _ = _; simp [unipotentB, unipotent, det_fin_two_of]
  simp only [mirabolicPlusAction, LinearMap.coe_mk, AddHom.coe_mk, hd, mul_one]
  simp [unipotentB, unipotent]

/-- `ξ(1) = 1`. -/
theorem mirabolicPlusAction_one (ν : K →* F) (ψ : AddChar F Circle) :
    mirabolicPlusAction ν ψ U 1 = 1 :=
  LinearMap.ext fun φ => funext fun α => by simp [mirabolicPlusAction]

/-- `ξ` is multiplicative: `ξ(bb') = ξ(b) ξ(b')`. -/
theorem mirabolicPlusAction_mul (ν : K →* F) (ψ : AddChar F Circle) (b b' : mirabolicPlus ν) :
    mirabolicPlusAction ν ψ U (b * b') =
      mirabolicPlusAction ν ψ U b * mirabolicPlusAction ν ψ U b' := by
  have key : ∀ g ∈ mirabolicPlus ν, (g : Matrix (Fin 2) (Fin 2) F) 1 0 = 0 ∧
      (g : Matrix (Fin 2) (Fin 2) F) 1 1 = 1 := fun g hg => by
    have h : Pi.single 1 1 ᵥ* (g : Matrix (Fin 2) (Fin 2) F) = Pi.single 1 1 :=
      (Subgroup.mem_inf.mp hg).2
    exact ⟨by simpa [vecMul, dotProduct, Fin.sum_univ_two] using congrFun h 0,
      by simpa [vecMul, dotProduct, Fin.sum_univ_two] using congrFun h 1⟩
  obtain ⟨h₁, h₂⟩ := key _ b.2
  obtain ⟨-, h₂'⟩ := key _ b'.2
  have hd : (((mirabolicPlusDet ν b : (Units.map ν).range) : Fˣ) : F) =
      ((b : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 0 := by
    show Matrix.det ((b : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) = _
    rw [det_fin_two, h₁, h₂, mul_one, mul_zero, sub_zero]
  refine LinearMap.ext fun φ => funext fun α => ?_
  simp only [mirabolicPlusAction, LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply,
    smul_smul, map_mul, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, mul_assoc, Subgroup.coe_mul,
    Units.val_mul]
  congr 3
  simp only [hd, mul_apply, Fin.sum_univ_two, h₂']
  ring

end Group

section Eval

variable {K U : Type*} [Ring K] [TopologicalSpace K] [AddCommGroup U] [Module ℂ U]

/-- `(φ ⊗ u)(x) = φ(x) u`. -/
theorem evalAt_tmul (x : K) (φ : ComplementaryLemmas.schwartzBruhat K) (u : U) :
    evalAt x (φ ⊗ₜ u) = (φ : K → ℂ) x • u := by
  simp [evalAt]

/-- `(ρ(a) ⊗ T)Φ(x) = T(Φ(xa))`. -/
theorem evalAt_map [IsTopologicalRing K] (x : K) (a : Kˣ) (T : Module.End ℂ U)
    (Φ : ComplementaryLemmas.schwartzBruhat K ⊗[ℂ] U) :
    evalAt x (TensorProduct.map (rightTranslation a) T Φ) = T (evalAt (x * a) Φ) := by
  induction Φ using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul φ u => rw [TensorProduct.map_tmul, evalAt_tmul, evalAt_tmul, map_smul]; rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

/-- The members of `S(K, Ω)` satisfy `Ω(h)Φ(xh) = Φ(x)` for `h ∈ K′`. -/
theorem apply_evalAt_mul [IsTopologicalRing K] {F : Type*} [Field F] {ν : K →* F}
    {Ω : Representation ℂ Kˣ U} {Φ : ComplementaryLemmas.schwartzBruhat K ⊗[ℂ] U}
    (hΦ : Φ ∈ equivariantSchwartz ν Ω) {h : Kˣ} (hh : h ∈ normOne ν) (x : K) :
    Ω h (evalAt (x * h) Φ) = evalAt x Φ := by
  rw [← evalAt_map, hΦ h hh]

end Eval

section Whittaker

variable {F K U : Type*} [Field F] [Ring K] [AddCommGroup U] [Module ℂ U]

/-- `det diag(a, 1) = a`. -/
theorem det_diagPlus (ν : K →* F) (a : (Units.map ν).range) :
    GeneralLinearGroup.det ((diagPlus ν a : gPlus ν) : GL (Fin 2) F) = a := by
  ext; simp [diagPlus, GeneralLinearGroup.val_det_apply, det_fin_two_of]

/-- `diag(a, 1)` has trivial `SL(2, F)`-part. -/
theorem slPart_diagPlus (ν : K →* F) (a : (Units.map ν).range) :
    slPart ((diagPlus ν a : gPlus ν) : GL (Fin 2) F) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slPart, diagPlus, GeneralLinearGroup.val_det_apply, det_fin_two_of]

variable [TopologicalSpace K] [IsTopologicalRing K] [LocallyCompactSpace K] {ν : K →* F}
  (hν : IsCompact (normOne ν : Set Kˣ))
  {r : Representation ℂ (SpecialLinearGroup (Fin 2) F) (ComplementaryLemmas.schwartzBruhat K)}
  (hr : ComplementaryLemmas.Weil.IsCovariant ν r) (Ω : Representation ℂ Kˣ U)

/-- `W_Φ(1) = Φ(1)`. -/
theorem whittaker_one (Φ : equivariantSchwartz ν Ω) :
    whittaker ν hν r hr Ω Φ 1 = evalAt 1 (Φ : ComplementaryLemmas.schwartzBruhat K ⊗[ℂ] U) := by
  simp [whittaker]

/-- `W_Φ(gg′) = W_{r_Ω(g′)Φ}(g)`. -/
theorem whittaker_mul (Φ : equivariantSchwartz ν Ω) (g g' : gPlus ν) :
    whittaker ν hν r hr Ω Φ (g * g') =
      whittaker ν hν r hr Ω (extendedWeil ν hν r hr Ω g' Φ) g := by
  simp [whittaker]

/-- The recovery formula: `φ_Φ(a) = |h|_K^{1/2} Ω(h) Φ(h)` for `a = ν(h)`. -/
theorem kirillovFunction_apply (Φ : equivariantSchwartz ν Ω) {a : (Units.map ν).range} {h : Kˣ}
    (ha : Units.map ν h = a) :
    kirillovFunction ν hν r hr Ω Φ a = ((NNReal.sqrt (distribHaarChar K h) : ℝ) : ℂ) •
      Ω h (evalAt (h : K) (Φ : ComplementaryLemmas.schwartzBruhat K ⊗[ℂ] U)) := by
  show evalAt 1 (extendedWeil ν hν r hr Ω (diagPlus ν a) Φ :
    ComplementaryLemmas.schwartzBruhat K ⊗[ℂ] U) = _
  rw [ComplementaryLemmas.Weil.extendedWeil_apply hν hr Ω (h := h) (by rw [det_diagPlus, ha]),
    ComplementaryLemmas.Weil.extendedOperator, slPart_diagPlus, map_one, LinearMap.smul_apply, map_smul,
    LinearMap.comp_apply, Module.End.one_apply, evalAt_map, one_mul]
  rfl

/-- `φ_Φ = 0` forces `Φ = 0` on `K^×`. -/
theorem evalAt_eq_zero_of_kirillovFunction_eq_zero (Φ : equivariantSchwartz ν Ω)
    (h : kirillovFunction ν hν r hr Ω Φ = 0) (a : Kˣ) :
    evalAt (a : K) (Φ : ComplementaryLemmas.schwartzBruhat K ⊗[ℂ] U) = 0 := by
  have h1 := congrFun h ⟨Units.map ν a, a, rfl⟩
  rw [kirillovFunction_apply hν hr Ω Φ (h := a) rfl] at h1
  have hc : ((NNReal.sqrt (distribHaarChar K a) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (NNReal.coe_ne_zero.mpr (NNReal.sqrt_pos.mpr distribHaarChar_pos).ne')
  have h3 := congrArg (Ω a⁻¹) ((smul_eq_zero.mp h1).resolve_left hc)
  rwa [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
    map_zero] at h3

/-- The Kirillov model carries `r_Ω(b)` to the operator `ξ(b)` for `b = diag(c, 1)`. -/
theorem kirillovFunction_extendedWeil_diagPlus (Φ : equivariantSchwartz ν Ω)
    (a c : (Units.map ν).range) :
    kirillovFunction ν hν r hr Ω (extendedWeil ν hν r hr Ω (diagPlus ν c) Φ) a =
      kirillovFunction ν hν r hr Ω Φ (a * c) := by
  have h : diagPlus ν (a * c) = diagPlus ν a * diagPlus ν c := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diagPlus, mul_apply, Fin.sum_univ_two]
  show whittaker ν hν r hr Ω _ (diagPlus ν a) = whittaker ν hν r hr Ω Φ (diagPlus ν (a * c))
  rw [h, whittaker_mul]

/-- Degenerate case: `S(K, Ω) = 0` gives `V = 0`. -/
theorem kirillovSpace_eq_bot (h : equivariantSchwartz ν Ω = ⊥) : kirillovSpace ν hν r hr Ω = ⊥ := by
  rw [kirillovSpace, LinearMap.range_eq_bot]
  refine LinearMap.ext fun Φ => ?_
  have : Φ = 0 := Subtype.ext ((Submodule.mem_bot ℂ).1 (h ▸ Φ.2))
  rw [this, map_zero, map_zero]

/-- Degenerate case: `S(K, ω) = 0` gives `V_+ = 0`. -/
theorem normKirillovSpace_eq_bot (ω : Kˣ →* ℂˣ) (h : equivariantSchwartz ν (charRep ω) = ⊥) :
    normKirillovSpace ν ω = ⊥ := by
  rw [normKirillovSpace, h, Submodule.map_bot]

end Whittaker

section Character

variable {K : Type*} [Ring K]

/-- The one-dimensional representation acts by `ω(h)`. -/
theorem charRep_apply (ω : Kˣ →* ℂˣ) (h : Kˣ) (z : ℂ) : charRep ω h z = (ω h : ℂ) * z := by
  simp [charRep]

/-- A unitary quasi-character (`|ω| = 1`) gives a unitary `Ω = ω`. -/
theorem isUnitary_charRep (ω : Kˣ →* ℂˣ) (hω : ∀ h, ‖(ω h : ℂ)‖ = 1) : IsUnitary (charRep ω) := by
  refine ⟨innerₛₗ ℂ, fun v w => ?_, fun v hv => ?_, fun h v w => ?_⟩
  · simp only [innerₛₗ_apply_apply]
    exact inner_conj_symm w v
  · have := inner_self_eq_norm_sq (𝕜 := ℂ) v
    rw [RCLike.re_to_complex] at this
    rw [innerₛₗ_apply_apply, this]
    exact pow_pos (norm_pos_iff.mpr hv) 2
  · have hu : (starRingEnd ℂ) (ω h : ℂ) * (ω h : ℂ) = 1 := by
      rw [Complex.conj_mul', hω h]; simp
    simp only [innerₛₗ_apply_apply, charRep_apply, RCLike.inner_apply', map_mul]
    linear_combination ((starRingEnd ℂ) v * w) * hu

/-- Non-instance: `Ω(h) = h` on `ℂ` (`K = ℂ`, a non-unitary quasi-character) is not unitary. -/
theorem not_isUnitary_charRep_id : ¬ IsUnitary (charRep (MonoidHom.id ℂˣ)) := by
  rintro ⟨B, -, hpos, hinv⟩
  have h := hinv (Units.mk0 2 two_ne_zero) 1 1
  have h2 : charRep (MonoidHom.id ℂˣ) (Units.mk0 2 two_ne_zero) 1 = (2 : ℂ) • (1 : ℂ) := by
    simp [charRep_apply]
  rw [h2] at h
  simp only [map_smulₛₗ, LinearMap.smul_apply] at h
  simp only [map_ofNat, smul_eq_mul] at h
  have h0 : B 1 1 = 0 := by linear_combination (1 / 3 : ℂ) * h
  have := hpos 1 one_ne_zero
  rw [h0, Complex.zero_re] at this
  exact lt_irrefl 0 this

variable [TopologicalSpace K] [IsTopologicalRing K]

/-- Non-vanishing at `0`: `S₀(K, Ω) ≤ S(K, Ω)`. -/
theorem vanishingSchwartz_le {F U : Type*} [Field F] [AddCommGroup U] [Module ℂ U] (ν : K →* F)
    (Ω : Representation ℂ Kˣ U) : vanishingSchwartz ν Ω ≤ equivariantSchwartz ν Ω :=
  inf_le_left


/-- On `S(K, ω)` the function `φ_Φ(a) = ω(h) |h|_K^{1/2} Φ(h)`, `a = ν(h)`, of §4 does not depend on
the choice of `h`. -/
theorem normKirillovFunction_apply [LocallyCompactSpace K] {F : Type*} [Field F] {ν : K →* F}
    (hν : IsCompact (normOne ν : Set Kˣ)) (ω : Kˣ →* ℂˣ) {Φ : ComplementaryLemmas.schwartzBruhat K ⊗[ℂ] ℂ}
    (hΦ : Φ ∈ equivariantSchwartz ν (charRep ω)) {a : (Units.map ν).range} {h : Kˣ}
    (ha : Units.map ν h = a) :
    normKirillovFunction ν ω Φ a =
      (ω h : ℂ) * ((NNReal.sqrt (distribHaarChar K h) : ℝ) : ℂ) * evalAt (h : K) Φ := by
  have hc := (MonoidHom.mem_range.mp a.2).choose_spec
  simp only [normKirillovFunction, LinearMap.pi_apply, LinearMap.smul_apply, smul_eq_mul]
  set h' := (MonoidHom.mem_range.mp a.2).choose
  have hk : h⁻¹ * h' ∈ normOne ν := by
    rw [normOne, MonoidHom.mem_ker, map_mul, map_inv, ha, hc, inv_mul_cancel]
  have h1 := apply_evalAt_mul hΦ hk (h : K)
  have h2 : distribHaarChar K h' = distribHaarChar K h := by
    have := ComplementaryLemmas.Weil.distribHaarChar_eq_one_of_isCompact hν hk
    rwa [map_mul, map_inv, inv_mul_eq_one₀ distribHaarChar_pos.ne', eq_comm] at this
  have h3 : (h : K) * ((h⁻¹ * h' : Kˣ) : K) = h' := by
    rw [Units.val_mul, Units.mul_inv_cancel_left]
  rw [h3, charRep_apply, map_mul, map_inv, Units.val_mul] at h1
  rw [h2, ← h1]
  have h4 : (ω h : ℂ) * ((ω h)⁻¹ : ℂˣ) = 1 := (ω h).mul_inv
  linear_combination (- (ω h' : ℂ) * ((NNReal.sqrt (distribHaarChar K h) : ℝ) : ℂ) *
    evalAt (h' : K) Φ) * h4

/-- Agreement: on `S(K, ω)` the formula of §4 for `φ_Φ` is the function `a ↦ W_Φ(diag(a, 1))` of §1
for `Ω = ω`, whatever `r`. -/
theorem normKirillovFunction_eq_kirillovFunction [LocallyCompactSpace K] {F : Type*} [Field F]
    {ν : K →* F} (hν : IsCompact (normOne ν : Set Kˣ))
    {r : Representation ℂ (SpecialLinearGroup (Fin 2) F) (ComplementaryLemmas.schwartzBruhat K)}
    (hr : ComplementaryLemmas.Weil.IsCovariant ν r) (ω : Kˣ →* ℂˣ)
    (Φ : equivariantSchwartz ν (charRep ω)) :
    normKirillovFunction ν ω Φ = kirillovFunction ν hν r hr (charRep ω) Φ := by
  refine funext fun a => ?_
  obtain ⟨h, ha⟩ := a.2
  rw [normKirillovFunction_apply hν ω Φ.2 ha, kirillovFunction_apply hν hr _ Φ ha, charRep_apply,
    smul_eq_mul]
  ring

/-- Agreement: `V_+ = V` for `Ω = ω`. -/
theorem normKirillovSpace_eq_kirillovSpace [LocallyCompactSpace K] {F : Type*} [Field F]
    {ν : K →* F} (hν : IsCompact (normOne ν : Set Kˣ))
    {r : Representation ℂ (SpecialLinearGroup (Fin 2) F) (ComplementaryLemmas.schwartzBruhat K)}
    (hr : ComplementaryLemmas.Weil.IsCovariant ν r) (ω : Kˣ →* ℂˣ) :
    normKirillovSpace ν ω = kirillovSpace ν hν r hr (charRep ω) := by
  ext φ
  rw [normKirillovSpace, kirillovSpace, Submodule.mem_map, LinearMap.mem_range]
  exact ⟨fun ⟨Φ, hΦ, e⟩ => ⟨⟨Φ, hΦ⟩, by rw [← e, ← normKirillovFunction_eq_kirillovFunction]⟩,
    fun ⟨Φ, e⟩ => ⟨Φ, Φ.2, by rw [← e, ← normKirillovFunction_eq_kirillovFunction hν hr]⟩⟩

/-- Agreement with Tate (`Ω = ω`, `K = F`): `Z(ω, Φ) = Z(ω α^0, Φ)`. -/
theorem localZeta_charRep_eq_tateZeta {F : Type*} [Field F] [TopologicalSpace F]
    [IsTopologicalRing F] [LocallyCompactSpace F] [MeasurableSpace Fˣ] (dh : Measure Fˣ)
    (ω : Fˣ →* ℂˣ) (Φ : ComplementaryLemmas.schwartzBruhat F ⊗[ℂ] ℂ) :
    localZeta dh (charRep ω) Φ = tateZeta dh ω 0 (fun x => evalAt x Φ) := by
  simp only [localZeta, tateZeta, Complex.cpow_zero, mul_one, charRep_apply]
  congr 1
  funext h
  ring

end Character

section WeilOfChar

open ComplementaryLemmas.Weil

variable {F K : Type*} [Field F] [Ring K] [Algebra F K] [TopologicalSpace K] [IsTopologicalRing K]
  [LocallyCompactSpace K] [MeasurableSpace K] {ι : Algebra.StandardInvolution F K}
  {ψ : AddChar F Circle}

/-- The Weil representation attached to `ψ` is unique: its formulas for `(1 z; 0 1)` and
`(0 1; -1 0)`, with an unknown constant `γ`, determine it. -/
theorem isWeilRepresentation_unique
    {r r' : Representation ℂ (SpecialLinearGroup (Fin 2) F) (ComplementaryLemmas.schwartzBruhat K)}
    (hr : IsWeilRepresentation ι ψ r) (hr' : IsWeilRepresentation ι ψ r') : r' = r := by
  obtain ⟨γ, hγ⟩ := hr.weyl_apply
  obtain ⟨γ', hγ'⟩ := hr'.weyl_apply
  refine eq_of_weyl_eq_smul (c := γ' / γ) (fun z => ?_) ?_
  · ext Φ x
    rw [hr.upper_apply, hr'.upper_apply]
  · by_cases h0 : γ = 0
    · have h1 : r (weyl F) = 0 := by
        ext Φ x
        rw [hγ, h0, zero_mul]
        rfl
      have h2 : (1 : Module.End ℂ (ComplementaryLemmas.schwartzBruhat K)) = 0 := by
        rw [← map_one r, ← mul_inv_cancel (weyl F), map_mul, h1, zero_mul]
      rw [← mul_one (r' (weyl F)), ← mul_one (r (weyl F)), h2, mul_zero, mul_zero, smul_zero]
    · ext Φ x
      show (r' (weyl F) Φ : K → ℂ) x = γ' / γ * (r (weyl F) Φ : K → ℂ) x
      rw [hγ, hγ', ← mul_assoc, div_mul_cancel₀ _ h0]

variable [BorelSpace K] [SecondCountableTopology K]
  {r : Representation ℂ (SpecialLinearGroup (Fin 2) F) (ComplementaryLemmas.schwartzBruhat K)}
  (hν : IsCompact (normOne ι.norm : Set Kˣ)) (hr : IsWeilRepresentation ι ψ r) (ω : Kˣ →* ℂˣ)
  (Φ : equivariantSchwartz ι.norm (charRep ω))

/-- `π(ω, ψ)(diag(a, 1))Φ(x) = |h|_K^{1/2} ω(h) Φ(xh)` for `a = ν(h)`. -/
theorem weilOfChar_diagPlus_apply {a : (Units.map ι.norm).range} {h : Kˣ}
    (ha : Units.map ι.norm h = a) (x : K) :
    evalAt x (weilOfChar hν hr ω (diagPlus _ a) Φ : ComplementaryLemmas.schwartzBruhat K ⊗[ℂ] ℂ) =
      ((NNReal.sqrt (distribHaarChar K h) : ℝ) : ℂ) * ((ω h : ℂ) *
        evalAt (x * h) (Φ : ComplementaryLemmas.schwartzBruhat K ⊗[ℂ] ℂ)) := by
  rw [weilOfChar, extendedWeil_apply hν hr.isCovariant _ (h := h) (by rw [det_diagPlus, ha]),
    extendedOperator, slPart_diagPlus, map_one, LinearMap.smul_apply, map_smul,
    LinearMap.comp_apply, Module.End.one_apply, evalAt_map, charRep_apply, smul_eq_mul]
  rfl

/-- `π(ω, ψ)((1 z; 0 1))Φ(x) = ψ(zν(x)) Φ(x)`. -/
theorem weilOfChar_unipotent_apply (z : F) (x : K) :
    evalAt x (weilOfChar hν hr ω ⟨unipotent z, (unipotent_mem_mirabolicPlus ι.norm z).1⟩ Φ :
        ComplementaryLemmas.schwartzBruhat K ⊗[ℂ] ℂ) =
      (ψ (z * ι.norm x) : ℂ) * evalAt x (Φ : ComplementaryLemmas.schwartzBruhat K ⊗[ℂ] ℂ) := by
  have hdet : GeneralLinearGroup.det (unipotent z) = 1 := by
    ext; simp [unipotent, GeneralLinearGroup.val_det_apply, det_fin_two_of]
  have hsl : slPart (unipotent z) = upper z := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [slPart, unipotent, upper]
  rw [weilOfChar, extendedWeil_apply hν hr.isCovariant _ (h := 1) (by rw [hdet, map_one])]
  simp only [extendedOperator, hsl, map_one, Units.val_one, one_smul, TensorProduct.map_one,
    LinearMap.comp_apply, Module.End.one_apply]
  generalize (Φ : ComplementaryLemmas.schwartzBruhat K ⊗[ℂ] ℂ) = Ψ
  induction Ψ using TensorProduct.induction_on with
  | zero => simp only [map_zero, mul_zero]
  | tmul φ u =>
    rw [weilTensor, Representation.tprod_apply, TensorProduct.map_tmul, evalAt_tmul, evalAt_tmul,
      hr.upper_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
    rfl
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, mul_add]

end WeilOfChar

/-- The extension `ℂ` of `ℝ`: there is a Weil representation of `SL(2, ℝ)` on the Schwartz functions
of `ℂ`, attached to `ψ(x) = e^{2πix}`, and the group `K′` is compact. -/
theorem exists_isWeilRepresentation_real :
    (∃ r, ComplementaryLemmas.Weil.IsWeilRepresentation ComplementaryLemmas.Weil.complexInvolution
      Real.fourierChar r) ∧
      IsCompact (normOne ComplementaryLemmas.Weil.complexInvolution.norm : Set ℂˣ) :=
  ⟨ComplementaryLemmas.Weil.exists_weil_formulas_complex.imp fun _ h => ⟨h.1, h.2.1, h.2.2⟩,
    ComplementaryLemmas.Weil.isCompact_normOne_complex⟩

section Discrete

variable {F U : Type*} [Field F] [TopologicalSpace F] [DiscreteTopology F] [IsTopologicalRing F]
  [AddCommGroup U] [Module ℂ U]

/-- The indicator `1_{x}` of a point of a discrete field, an element of `S(F)`. -/
def indicatorAt (x : F) : ComplementaryLemmas.schwartzBruhat F :=
  ⟨Set.indicator {x} 1, by
    rw [ComplementaryLemmas.schwartzBruhat_eq_smoothCompactSupportVec]
    exact ⟨IsLocallyConstant.of_discrete _,
      HasCompactSupport.intro isCompact_singleton fun _ hy => Set.indicator_of_notMem hy _⟩⟩

/-- Non-instance: `1_{0} ⊗ u ∈ S(K, Ω)` (`K = F` discrete, `ν = id`) is not in `S₀(K, Ω)` for
`u ≠ 0`, so `S₀ ≠ S`. -/
theorem indicatorAt_zero_tmul_notMem_vanishingSchwartz (Ω : Representation ℂ Fˣ U) {u : U}
    (hu : u ≠ 0) : indicatorAt 0 ⊗ₜ u ∉ vanishingSchwartz (MonoidHom.id F) Ω := by
  intro h
  have h0 := (Submodule.mem_inf.mp h).2
  rw [LinearMap.mem_ker, evalAt_tmul] at h0
  simp [indicatorAt] at h0
  exact hu h0

/-- `1_{1} ⊗ u ∈ S₀(K, Ω)` (`K = F` discrete, `ν = id`). -/
theorem indicatorAt_one_tmul_mem_vanishingSchwartz (Ω : Representation ℂ Fˣ U) (u : U) :
    indicatorAt 1 ⊗ₜ u ∈ vanishingSchwartz (MonoidHom.id F) Ω := by
  refine Submodule.mem_inf.mpr ⟨fun h hh => ?_, ?_⟩
  · have h1 : h = 1 := by simpa [normOne, Units.map_id] using hh
    rw [h1, map_one, map_one, TensorProduct.map_one]
    rfl
  rw [LinearMap.mem_ker, evalAt_tmul]
  simp [indicatorAt]

end Discrete

section Integrals

variable {F K U : Type*} [Field F] [Ring K] [NormedAddCommGroup U] [NormedSpace ℂ U]
  [CompleteSpace U]

/-- The Mellin transform against `δ_u` is `μ(u) φ(u)`. -/
theorem mellinTransform_dirac [MeasurableSpace Fˣ] {ν : K →* F}
    [MeasurableSingletonClass (Units.map ν).range] (u : (Units.map ν).range) (μ : Fˣ →* ℂˣ)
    (φ : (Units.map ν).range → U) :
    mellinTransform (Measure.dirac u) μ φ = ((μ u : ℂˣ) : ℂ) • φ u := by
  rw [mellinTransform, integral_dirac]

omit [CompleteSpace U] in
/-- Twisting: `φ̂(μχ) = (χφ)^(μ)`. -/
theorem mellinTransform_mul [MeasurableSpace Fˣ] {ν : K →* F} (dα : Measure (Units.map ν).range)
    (μ χ : Fˣ →* ℂˣ) (φ : (Units.map ν).range → U) :
    mellinTransform dα (μ * χ) φ = mellinTransform dα μ (fun α => ((χ α : ℂˣ) : ℂ) • φ α) := by
  simp only [mellinTransform, MonoidHom.mul_apply, Units.val_mul, mul_smul]

variable [TopologicalSpace K] [MeasurableSpace Kˣ] [MeasurableSingletonClass Kˣ]

/-- `Z(Ω, Φ)` against `δ_u` is `Ω(u)Φ(u)`. -/
theorem localZeta_dirac (u : Kˣ) (Ω : Representation ℂ Kˣ U)
    (Φ : ComplementaryLemmas.schwartzBruhat K ⊗[ℂ] U) :
    localZeta (Measure.dirac u) Ω Φ = Ω u (evalAt (u : K) Φ) := by
  rw [localZeta, integral_dirac]

/-- `Z(Ω⁻¹, Φ)` against `δ_u` is `Ω(u)⁻¹Φ(u)`. -/
theorem localZetaInv_dirac (u : Kˣ) (Ω : Representation ℂ Kˣ U)
    (Φ : ComplementaryLemmas.schwartzBruhat K ⊗[ℂ] U) :
    localZetaInv (Measure.dirac u) Ω Φ = Ω u⁻¹ (evalAt (u : K) Φ) := by
  rw [localZetaInv, integral_dirac]

end Integrals

end WeilRep.Sanity
