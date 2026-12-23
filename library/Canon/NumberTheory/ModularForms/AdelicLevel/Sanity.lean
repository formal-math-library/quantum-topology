import Canon.NumberTheory.ModularForms.AdelicLevel

open scoped MatrixGroups ModularForm Pointwise

open UpperHalfPlane CongruenceSubgroup ConjAct

noncomputable section

namespace ModularForm.AdelicLevel.Sanity

/-- Auxiliary: if conjugation by `g` preserves `Γ`, then `ΓgΓ = Γg` is one right coset and the
trace to `Γ` of the translate `f ∣[k] g` is `f ∣[k] g` itself.
Catalogue: nt-con-hecke-operator-classical-double-coset. -/
theorem trace_translate_of_normalizes {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (g : GL (Fin 2) ℝ)
    (hg : ∀ x, x ∈ toConjAct g⁻¹ • Γ ↔ x ∈ Γ) {_ : (toConjAct g⁻¹ • Γ).IsFiniteRelIndex Γ}
    (f : CuspForm Γ k) :
    ⇑(CuspForm.trace Γ (CuspForm.translate f g)) = ⇑f ∣[k] g := by
  have : Subsingleton (Γ ⧸ (toConjAct g⁻¹ • Γ).subgroupOf Γ) := ⟨fun a b => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    exact QuotientGroup.eq.2 (by rw [Subgroup.mem_subgroupOf, hg]; exact (a⁻¹ * b).2)⟩
  let := Fintype.ofFinite (Γ ⧸ (toConjAct g⁻¹ • Γ).subgroupOf Γ)
  funext z
  simp only [CuspForm.coe_trace, Finset.sum_apply]
  rw [Fintype.sum_subsingleton _ (QuotientGroup.mk 1)]
  change ((⇑f ∣[k] g) ∣[k] ((1 : Γ) : GL (Fin 2) ℝ)⁻¹) z = (⇑f ∣[k] g) z
  rw [OneMemClass.coe_one, inv_one, SlashAction.slash_one]

/-- The scalar matrix `q · 1 ∈ GL(2, ℚ)` for `q > 0`. -/
def scalarQ (q : ℚ) (hq : 0 < q) : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 q hq.ne')

/-- Auxiliary: `scalarQ q` viewed in `GL(2, ℝ)` is the real scalar matrix `q · 1`.
Catalogue: nt-con-hecke-operator-classical-double-coset. -/
theorem scalarQ_map (q : ℚ) (hq : 0 < q) :
    (scalarQ q hq).map (Rat.castHom ℝ) =
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 (q : ℝ) (by exact_mod_cast hq.ne')) := by
  refine Matrix.GeneralLinearGroup.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [scalarQ, Matrix.GeneralLinearGroup.map, Matrix.scalar_apply]

/-- Test (Getz–Hahn's normalisation): a positive scalar `q · 1` is central, so
`Γ₀(c) q Γ₀(c)` is a single coset, and `T(q · 1) f = f` on `S_k(Γ₀(c))` for every weight `k`
(with Mathlib's `(det)^{k-1}` slash it would be `q^{k-2} f`).
Catalogue: nt-con-hecke-operator-classical-double-coset. -/
theorem heckeGammaZero_scalar (c : ℕ) [NeZero c] (k : ℤ) (q : ℚ) (hq : 0 < q)
    (f : CuspForm (Gamma0 c) k) :
    CuspForm.heckeGammaZero c k (scalarQ q hq) (by
      rw [scalarQ_map, Matrix.GeneralLinearGroup.det_scalar, Units.val_pow_eq_pow_val,
        Units.val_mk0]
      exact pow_pos (by exact_mod_cast hq) _) f = f := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hconj : ∀ x, x ∈ toConjAct ((scalarQ q hq).map (Rat.castHom ℝ))⁻¹ •
      (Gamma0 c : Subgroup (GL (Fin 2) ℝ)) ↔ x ∈ (Gamma0 c : Subgroup (GL (Fin 2) ℝ)) := by
    intro x
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, ConjAct.toConjAct_smul,
      scalarQ_map, Matrix.GeneralLinearGroup.scalar_commute, mul_inv_cancel_right]
  ext z
  simp only [CuspForm.heckeGammaZero, LinearMap.smul_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [smul_apply, trace_translate_of_normalizes _ hconj, scalarQ_map, ModularForm.slash_apply]
  have hq2 : (0 : ℝ) < (q : ℝ) ^ 2 := pow_pos hq' 2
  simp only [Matrix.GeneralLinearGroup.det_scalar, Units.val_pow_eq_pow_val, Units.val_mk0,
    Fintype.card_fin, UpperHalfPlane.glScalar_smul, UpperHalfPlane.denom_scalar, σ, hq2,
    ↓reduceIte, ContinuousAlgEquiv.refl_apply, Real.sqrt_sq hq'.le, abs_of_pos hq2, smul_eq_mul]
  have hq0 : ((q : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hq'.ne'
  have key : ((q : ℝ) : ℂ) ^ (2 - k) * (((q : ℝ) : ℂ) ^ 2) ^ (k - 1) * ((q : ℝ) : ℂ) ^ (-k) = 1 := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
    convert zpow_zero (((q : ℝ) : ℂ)) using 2
    push_cast
    ring
  push_cast at key ⊢
  linear_combination f z * key

/-- Characterisation (`ΓγΓ = Γ` for `γ ∈ Γ`): `T(γ) = id` on `S_k(Γ₀(c))` for `γ ∈ Γ₀(c)`.
Catalogue: nt-con-hecke-operator-classical-double-coset. -/
theorem heckeGammaZero_of_mem (c : ℕ) [NeZero c] (k : ℤ) (δ : SL(2, ℤ)) (hδ : δ ∈ Gamma0 c)
    (f : CuspForm (Gamma0 c) k) :
    CuspForm.heckeGammaZero c k (Matrix.SpecialLinearGroup.mapGL ℚ δ) (by
      rw [Matrix.GeneralLinearGroup.map_det, Matrix.SpecialLinearGroup.det_mapGL, map_one,
        Units.val_one]
      exact one_pos) f = f := by
  have hmap : (Matrix.SpecialLinearGroup.mapGL ℚ δ).map (Rat.castHom ℝ) =
      Matrix.SpecialLinearGroup.mapGL ℝ δ := Matrix.SpecialLinearGroup.map_mapGL δ
  have hmem : Matrix.SpecialLinearGroup.mapGL ℝ δ ∈ (Gamma0 c : Subgroup (GL (Fin 2) ℝ)) :=
    Subgroup.mem_map_of_mem _ hδ
  have hconj : ∀ x, x ∈ toConjAct ((Matrix.SpecialLinearGroup.mapGL ℚ δ).map (Rat.castHom ℝ))⁻¹ •
      (Gamma0 c : Subgroup (GL (Fin 2) ℝ)) ↔ x ∈ (Gamma0 c : Subgroup (GL (Fin 2) ℝ)) := by
    intro x
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, ConjAct.toConjAct_smul,
      hmap]
    constructor
    · intro h
      convert mul_mem (mul_mem (inv_mem hmem) h) hmem using 1
      group
    · intro h
      exact mul_mem (mul_mem hmem h) (inv_mem hmem)
  ext z
  simp only [CuspForm.heckeGammaZero, LinearMap.smul_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [smul_apply, trace_translate_of_normalizes _ hconj, hmap,
    SlashInvariantFormClass.slash_action_eq f _ hmem]
  simp

/-- Characterisation: `Γ_H(N) = Γ₀(N)` for `H = (ℤ/N)ˣ`.
Catalogue: nt-def-h-n. -/
theorem gammaH_top (N : ℕ) : GammaH N ⊤ = Gamma0 N := by
  ext A
  rw [GammaH, Subgroup.mem_map]
  constructor
  · rintro ⟨x, -, rfl⟩
    exact x.2
  · intro h
    exact ⟨⟨A, h⟩, Subgroup.mem_comap.2 (Subgroup.mem_top _), rfl⟩

/-- Characterisation: `Γ_H(N) = Γ₁(N)` for `H = 1` (the map is `d mod N`, and `d ≡ 1`,
`c ≡ 0` force `a ≡ 1`).
Catalogue: nt-def-h-n. -/
theorem gammaH_bot (N : ℕ) : GammaH N ⊥ = Gamma1 N := by
  ext A
  rw [GammaH, Subgroup.mem_map, Gamma1_mem]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Subgroup.mem_comap, Subgroup.mem_bot, Units.ext_iff, MonoidHom.coe_toHomUnits,
      Units.val_one] at hx
    exact (Gamma1_to_Gamma0_mem x).1 (Gamma1_mem'.2 hx)
  · intro h
    refine ⟨⟨A, Gamma0_mem.2 h.2.2⟩, ?_, rfl⟩
    rw [Subgroup.mem_comap, Subgroup.mem_bot, Units.ext_iff, MonoidHom.coe_toHomUnits,
      Units.val_one]
    exact Gamma1_mem'.1 ((Gamma1_to_Gamma0_mem _).2 h)

/-- `H = {±1} ≤ (ℤ/5)ˣ`. -/
def signsFive : Subgroup (ZMod 5)ˣ :=
  Subgroup.zpowers (-1)

/-- Test, an intermediate `H`: `-1 ∈ Γ_{±1}(5)` (its `d = -1 ∈ H`) although `-1 ∉ Γ₁(5)`, so
`Γ_{±1}(5) = ±Γ₁(5)` lies strictly between `Γ₁(5)` and `Γ₀(5)`.
Catalogue: nt-def-h-n. -/
theorem neg_one_mem_gammaH_signsFive :
    (-1 : SL(2, ℤ)) ∈ GammaH 5 signsFive ∧ (-1 : SL(2, ℤ)) ∉ Gamma1 5 := by
  have h0 : (-1 : SL(2, ℤ)) ∈ Gamma0 5 := by
    rw [Gamma0_mem]
    simp
  refine ⟨Subgroup.mem_map.2 ⟨⟨-1, h0⟩, ?_, rfl⟩, ?_⟩
  · have h1 : (Gamma0Map 5).toHomUnits ⟨-1, h0⟩ = -1 := by
      refine Units.ext ?_
      simp [Gamma0Map]
    rw [Subgroup.mem_comap, h1]
    exact Subgroup.mem_zpowers _
  · rw [Gamma1_mem]
    rintro ⟨h, -, -⟩
    simp at h
    exact absurd h (by decide)

/-- `4 ∈ (ℤ/19)ˣ` (inverse `5`), of order `9`. -/
def fourMod19 : (ZMod 19)ˣ :=
  ⟨4, 5, by decide, by decide⟩

/-- `4`, of order `9 = 3²` in `(ℤ/19)ˣ` (order `18`), lies in the `3`-Sylow subgroup;
it is not `3`-torsion (`4³ = 7`), so the Sylow subgroup is not the `ℓ`-torsion.
Catalogue: nt-con-h-the-sylow-subgroup-of-z-mz-and-the-o-h-algebra-structure-o. -/
theorem fourMod19_mem_sylowUnits : fourMod19 ∈ ZMod.sylowUnits 19 3 := by
  unfold ZMod.sylowUnits
  rw [CommGroup.mem_primaryComponent]
  exact ⟨2, Units.ext (by rw [Units.val_pow_eq_pow_val]; decide)⟩

/-- Non-instance: `-1 ∈ (ℤ/7)ˣ`, of order `2`, is not in the `3`-Sylow subgroup.
Catalogue: nt-con-h-the-sylow-subgroup-of-z-mz-and-the-o-h-algebra-structure-o. -/
theorem neg_one_not_mem_sylowUnits : (-1 : (ZMod 7)ˣ) ∉ ZMod.sylowUnits 7 3 := by
  unfold ZMod.sylowUnits
  rw [CommGroup.mem_primaryComponent]
  rintro ⟨n, hn⟩
  rw [Odd.neg_one_pow (Odd.pow (show Odd 3 from ⟨1, rfl⟩))] at hn
  exact absurd (congrArg Units.val hn) (by rw [Units.val_neg, Units.val_one]; decide)

/-- Characterisation: the `O[H]`-algebra structure sends the group element `[h]` to the
diamond operator `⟨h⟩` (not `⟨h⁻¹⟩`).
Catalogue: nt-con-h-the-sylow-subgroup-of-z-mz-and-the-o-h-algebra-structure-o. -/
theorem sylowUnitsAlgHom_of (O T : Type*) [CommRing O] [Ring T] [Algebra O T] (M ℓ : ℕ)
    (diamond : (ZMod M)ˣ →* T) (h : ZMod.sylowUnits M ℓ) :
    ZMod.sylowUnitsAlgHom O T M ℓ diamond (MonoidAlgebra.of O _ h) = diamond h := by
  rw [ZMod.sylowUnitsAlgHom, MonoidAlgebra.lift_of, MonoidHom.comp_apply, Subgroup.coe_subtype]

end ModularForm.AdelicLevel.Sanity
