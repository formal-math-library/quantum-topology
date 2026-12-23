import Canon.NumberTheory.ModularForms.LineBundle
import Mathlib.NumberTheory.ModularForms.SlashActions

open Bundle Filter Set TopologicalSpace UpperHalfPlane RiemannSurface ModularForm
open scoped Manifold MatrixGroups

noncomputable section

namespace LineBundleSanity

/-- The plane `ℂ`, to be charted by `z` and by `w = 2z`. -/
def DoubledPlane : Type := ℂ

/-- The topology of `ℂ`. -/
instance : TopologicalSpace DoubledPlane := inferInstanceAs (TopologicalSpace ℂ)

/-- The coordinate `z`. -/
def idChart : OpenPartialHomeomorph DoubledPlane ℂ := OpenPartialHomeomorph.refl ℂ

/-- The coordinate `w = 2z`. -/
def doublingChart : OpenPartialHomeomorph DoubledPlane ℂ :=
  (Homeomorph.mulLeft₀ (2 : ℂ) two_ne_zero).toOpenPartialHomeomorph

/-- The atlas `{z, 2z}`. -/
instance : ChartedSpace ℂ DoubledPlane where
  atlas := {idChart, doublingChart}
  chartAt _ := idChart
  mem_chart_source _ := trivial
  chart_mem_atlas _ := Or.inl rfl

/-- `z` as a member of the atlas. -/
def idChartA : atlas ℂ DoubledPlane := ⟨idChart, Or.inl rfl⟩

/-- `2z` as a member of the atlas. -/
def doublingChartA : atlas ℂ DoubledPlane := ⟨doublingChart, Or.inr rfl⟩

/-- On `ℂ` with its one chart, every meromorphic `f` is the coefficient of a `k`-fold
differential `f(z) (dz)^k`.
Catalogue: nt-def-k-fold-differential-k-differential. -/
theorem exists_kFoldDifferential_plane (k : ℤ) (f : ℂ → ℂ) (hf : MeromorphicOn f univ) :
    ∃ ω : KFoldDifferential ℂ k, ∀ e, ω.localCoeff e = f := by
  refine ⟨⟨fun _ => f, fun _ x _ => hf x (mem_univ x), fun e e' => ?_⟩, fun _ => rfl⟩
  obtain ⟨e, he⟩ := e
  obtain ⟨e', he'⟩ := e'
  rw [chartedSpaceSelf_atlas] at he he'
  subst he he'
  exact Eventually.of_forall fun z => by simp

/-- In the coordinates `z` and `w = 2z`, the quadratic differential `(dz)^2` is `(1/4) (dw)^2`.
Catalogue: nt-def-k-fold-differential-k-differential. -/
theorem kFoldDifferential_doubling (ω : KFoldDifferential DoubledPlane 2)
    (h : ω.localCoeff idChartA = fun _ => 1) :
    ω.localCoeff doublingChartA =ᶠ[codiscreteWithin univ] fun _ => (1 / 4 : ℂ) := by
  have key : ω.localCoeff doublingChartA =ᶠ[codiscreteWithin
      (doublingChart.symm.trans idChart).source] fun z => ω.localCoeff idChartA
        ((doublingChart.symm.trans idChart) z) * deriv (doublingChart.symm.trans idChart) z ^ 2 :=
    ω.pullback_eq idChartA doublingChartA
  have hfun : ⇑(doublingChart.symm.trans idChart) = fun z => 2⁻¹ * z := rfl
  have hsrc : (doublingChart.symm.trans idChart).source = univ :=
    eq_univ_of_forall fun _ => ⟨trivial, trivial⟩
  have hder : ∀ z, deriv (doublingChart.symm.trans idChart) z = 2⁻¹ := fun z => by
    rw [hfun]; simp
  rw [hsrc] at key
  refine key.trans (Eventually.of_forall fun z => ?_)
  simp only [h, hder]; norm_num

/-- The charts `z` and `2z` differ (at `z = 1`). -/
theorem idChart_ne_doublingChart : idChart ≠ doublingChart := fun h => by
  have h1 := congrArg (fun e : OpenPartialHomeomorph DoubledPlane ℂ => e (1 : ℂ)) h
  change (1 : ℂ) = 2 * 1 at h1
  norm_num at h1

open Classical in
/-- The quadratic differential `(dz)^2` on the plane charted by `z` and `w = 2z`: coefficient `1`
in the coordinate `z` and `1/4` in the coordinate `w`, glued by `f_j = (f_i ∘ w) · (w')^2`.
 -/
def dzSqDoubling : KFoldDifferential DoubledPlane 2 where
  localCoeff e _ := if e.1 = idChart then 1 else 4⁻¹
  meromorphicOn _ := MeromorphicOn.const _
  pullback_eq e e' := by
    obtain ⟨e, he⟩ := e
    obtain ⟨e', he'⟩ := e'
    have hne := idChart_ne_doublingChart
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;>
      refine Eventually.of_forall fun z => ?_
    · have hf : ⇑(idChart.symm.trans idChart) = fun z => z := rfl
      simp [hf]
    · have hf : ⇑(doublingChart.symm.trans idChart) = fun z => 2⁻¹ * z := rfl
      simp only [hf, if_pos, if_neg hne.symm]
      simp; norm_num
    · have hf : ⇑(idChart.symm.trans doublingChart) = fun z => 2 * z := rfl
      simp only [hf, if_pos, if_neg hne.symm]
      simp; norm_num
    · have hf : ⇑(doublingChart.symm.trans doublingChart) = fun z => 2 * (2⁻¹ * z) := rfl
      have hf' : (fun z : ℂ => 2 * (2⁻¹ * z)) = fun z => z :=
        funext fun z => mul_inv_cancel_left₀ two_ne_zero z
      simp only [hf, hf', if_neg hne.symm]
      simp

/-- The differential `(z - 1) (dz)^k` on `ℂ` has a simple zero at `1`: order `1`.
Catalogue: nt-def-order-of-vanishing-of-a-k-fold-differential. -/
theorem order_sub_one (k : ℤ) (ω : KFoldDifferential ℂ k)
    (h : ∀ e, ω.localCoeff e = fun z => z - 1) : ω.order 1 = 1 := by
  rw [KFoldDifferential.order, h, chartAt_self_eq]
  exact meromorphicOrderAt_id_sub_const

/-- The differential `(z - 1)⁻¹ (dz)^k` on `ℂ` has a simple pole at `1`: order `-1`.
Catalogue: nt-def-order-of-vanishing-of-a-k-fold-differential. -/
theorem order_inv_sub_one (k : ℤ) (ω : KFoldDifferential ℂ k)
    (h : ∀ e, ω.localCoeff e = (fun z => z - 1)⁻¹) : ω.order 1 = -1 := by
  rw [KFoldDifferential.order, h, meromorphicOrderAt_inv, chartAt_self_eq]
  exact congrArg Neg.neg meromorphicOrderAt_id_sub_const

/-- The zero differential (coefficient `0` in every chart) has order `⊤` at every point.
Catalogue: nt-def-order-of-vanishing-of-a-k-fold-differential. -/
theorem order_eq_top_of_localCoeff_eq_zero {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {k : ℤ} (ω : KFoldDifferential X k) (h : ∀ e, ω.localCoeff e = 0) (P : X) :
    ω.order P = ⊤ := by
  rw [KFoldDifferential.order, h]
  exact meromorphicOrderAt_eq_top_iff.mpr (Eventually.of_forall fun _ => rfl)

/-- Under `p*(L) ⊆ H × L`, `γ` acts by `(h, l) ↦ (γh, l)`.
Catalogue: nt-con-pullback-of-a-line-bundle. -/
theorem pullbackTotalSpaceEmbedding_smul {G H X F : Type*} {E : X → Type*} [Monoid G]
    [MulAction G H] (p : H → X) (hp : ∀ (γ : G) (h : H), p (γ • h) = p h) (γ : G)
    (v : TotalSpace F (p *ᵖ E)) :
    letI := Bundle.Pullback.mulActionOfInvariant (F := F) (E := E) p hp
    pullbackTotalSpaceEmbedding p (γ • v) = (γ • v.proj, Pullback.lift p v) :=
  Prod.ext rfl (TotalSpace.ext (hp γ v.proj) (cast_heq _ _))

/-- If `G` acts freely on `H`, it acts freely on the pullback `p*(L)`: `γ · v = v` forces `γ = 1`
(the action moves the base point `h` of `v = (h, l)` to `γh`).
Catalogue: nt-con-pullback-of-a-line-bundle. -/
theorem eq_one_of_smul_pullback_eq_self {G H X F : Type*} {E : X → Type*} [Monoid G]
    [MulAction G H] (p : H → X) (hp : ∀ (γ : G) (h : H), p (γ • h) = p h)
    (hfree : ∀ (γ : G) (h : H), γ • h = h → γ = 1) (γ : G) (v : TotalSpace F (p *ᵖ E)) :
    letI := Bundle.Pullback.mulActionOfInvariant (F := F) (E := E) p hp
    γ • v = v → γ = 1 :=
  fun h => hfree γ v.proj (congrArg TotalSpace.proj h)

/-- The automorphy factor `j(γ, τ) = (cτ + d)^{-k}` of `Γ(1) = SL(2, ℤ)` on `ℍ`. -/
def denomZpowFactor (k : ℤ) : AutomorphyFactor SL(2, ℤ) ℍ := by
  have hc : ∀ (γ γ' : SL(2, ℤ)) (τ : ℍ),
      denom ((γ' * γ : SL(2, ℤ)) : GL (Fin 2) ℝ) τ ^ (-k) =
        denom γ' ((γ • τ : ℍ) : ℂ) ^ (-k) * denom γ τ ^ (-k) := by
    intro γ γ' τ
    have h := congrFun (SlashAction.slash_mul k γ' γ (1 : ℍ → ℂ)) τ
    simpa [SL_slash_apply] using h
  refine ⟨fun γ τ => Units.mk0 (denom γ τ ^ (-k)) (zpow_ne_zero _ (denom_ne_zero _ _)),
    fun γ => ?_, fun γ γ' τ => ?_⟩
  · simpa using mdifferentiable_denom_zpow (γ : GL (Fin 2) ℝ) (-k)
  · ext
    simp only [Units.val_mul, Units.val_mk0]
    exact hc γ γ' τ

/-- The weight-`2` automorphy factor `j(γ, τ) = (cτ + d)^{-2}` of `Γ(1) = SL(2, ℤ)` on `ℍ`, the
canonical one `(dγ)_τ` (`canonicalAutomorphyFactor_SL2Z`).
 -/
def denomSqInvFactor : AutomorphyFactor SL(2, ℤ) ℍ := denomZpowFactor 2

/-- `j(γ, τ) = (cτ + d)^{-k}` is an automorphy factor for `Γ(1) = SL(2, ℤ)` on `ℍ`.
Catalogue: nt-def-automorphy-factor-3. -/
theorem exists_automorphyFactor_denom_zpow (k : ℤ) :
    ∃ j : AutomorphyFactor SL(2, ℤ) ℍ, ∀ γ τ, (j.toFun γ τ : ℂ) = denom γ τ ^ (-k) :=
  ⟨denomZpowFactor k, fun _ _ => rfl⟩

/-- An automorphy factor is continuous in `τ` (it is holomorphic).
Catalogue: nt-def-automorphy-factor-3. -/
theorem AutomorphyFactor.continuous_toFun (j : AutomorphyFactor SL(2, ℤ) ℍ) (γ : SL(2, ℤ)) :
    Continuous fun τ => (j.toFun γ τ : ℂ) :=
  (j.mdifferentiable γ).continuous

/-- The inverse law `j(γ⁻¹, τ) = j(γ, γ⁻¹τ)⁻¹`, from the cocycle condition with `j(1, τ) = 1`.
Catalogue: nt-def-automorphy-factor-3. -/
theorem AutomorphyFactor.toFun_inv {G M : Type*} [Group G] [MulAction G M] [TopologicalSpace M]
    [ChartedSpace ℂ M] (j : AutomorphyFactor G M) (γ : G) (τ : M) :
    j.toFun γ⁻¹ τ = (j.toFun γ (γ⁻¹ • τ))⁻¹ := by
  have h1 : j.toFun 1 τ = 1 := by
    have h := j.cocycle 1 1 τ
    simp only [mul_one, one_smul, left_eq_mul] at h
    exact h
  have h := j.cocycle γ⁻¹ γ τ
  rw [mul_inv_cancel, h1] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- For `Γ(1)` on `ℍ` the canonical automorphy factor is `(cτ + d)^{-2}`.
Catalogue: nt-con-canonical-automorphy-factor. -/
theorem canonicalAutomorphyFactor_SL2Z (γ : SL(2, ℤ)) (τ : ℍ) :
    canonicalAutomorphyFactor γ τ = denom γ τ ^ (-2 : ℤ) := by
  have hdet : (γ : GL (Fin 2) ℝ).val.det = 1 :=
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ).2
  have hg : 0 < (γ : GL (Fin 2) ℝ).val.det := by rw [hdet]; exact one_pos
  have hd := hasStrictDerivAt_smul hg τ
  have hw : writtenInExtChartAt 𝓘(ℂ) 𝓘(ℂ) τ (fun z : ℍ => γ • z) =ᶠ[nhds (τ : ℂ)]
      fun z => ((γ • ofComplex z : ℍ) : ℂ) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    have hs : (chartAt ℂ τ).symm z = ofComplex z := by
      rw [ofComplex_apply_of_im_pos hz]
      exact (chartAt ℂ τ).left_inv (mem_chart_source ℂ (⟨z, hz⟩ : ℍ))
    change ((chartAt ℂ (γ • τ)) (γ • (chartAt ℂ τ).symm z) : ℂ) = _
    rw [hs]
    rfl
  set c : ℂ := ((γ : GL (Fin 2) ℝ).val.det : ℂ) / denom γ τ ^ 2 with hc
  have hm : HasMFDerivAt 𝓘(ℂ) 𝓘(ℂ) (fun z : ℍ => γ • z) τ
      (ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) c : ℂ →L[ℂ] ℂ) := by
    refine ⟨(mdifferentiable_smul hg τ).continuousAt, ?_⟩
    exact (hd.hasDerivAt.hasFDerivAt.congr_of_eventuallyEq hw).hasFDerivWithinAt
  rw [show canonicalAutomorphyFactor γ τ =
    mfderiv 𝓘(ℂ) 𝓘(ℂ) (fun z : ℍ => γ • z) τ (1 : ℂ) from rfl, hm.mfderiv]
  rw [hc, hdet]
  simp only [zpow_neg, Complex.ofReal_one, one_div, zpow_ofNat]
  exact one_smul ℂ _

/-- For `Γ(1)` on `ℍ` the canonical factor is an automorphy factor.
Catalogue: nt-con-canonical-automorphy-factor. -/
theorem exists_automorphyFactor_canonical :
    ∃ j : AutomorphyFactor SL(2, ℤ) ℍ, ∀ γ τ,
      (j.toFun γ τ : ℂ) = canonicalAutomorphyFactor γ τ := by
  obtain ⟨j, hj⟩ := exists_automorphyFactor_denom_zpow 2
  exact ⟨j, fun γ τ => by rw [hj, canonicalAutomorphyFactor_SL2Z]⟩

/-- For `Γ(1)` and `j(γ, τ) = (cτ + d)^{-2k}`, every `γ` with `c = 0`, i.e. `γ = ±(1 n; 0 1)`, lies
in the subgroup where `j` is trivial; in particular `z ↦ z + 1` does (`h = 1`) and `-1` does.
Catalogue: nt-def-subgroup-where-an-automorphy-factor-is-trivial. -/
theorem mem_ker_denom_of_lower_left_eq_zero (k : ℤ) (j : AutomorphyFactor SL(2, ℤ) ℍ)
    (hj : ∀ γ τ, (j.toFun γ τ : ℂ) = denom γ τ ^ (-(2 * k))) (γ : SL(2, ℤ)) (hc : γ 1 0 = 0) :
    γ ∈ j.ker := by
  have hmem : γ ∈ j.ker ↔ ∀ τ : ℍ, denom γ τ ^ (-(2 * k)) = 1 :=
    forall_congr' fun τ => by rw [Units.ext_iff, hj, Units.val_one]
  rw [hmem]
  intro τ
  have hdet : γ 0 0 * γ 1 1 = 1 := by
    have := Matrix.SpecialLinearGroup.det_coe γ
    rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at this
    exact this
  rw [ModularGroup.denom_apply, hc]
  have hev : Even (-(2 * k)) := ⟨-k, by ring⟩
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨-, hd⟩ | ⟨-, hd⟩ <;>
    simp [hd, hev.neg_one_zpow]

/-- For `Γ(1)` and `j(γ, τ) = (cτ + d)^{-2k}` with `k ≠ 0`, the subgroup where `j` is trivial is
exactly `{γ | c = 0} = {±(1 n; 0 1)}` (generated by `z ↦ z + 1` modulo `±1`). For the
converse, `|cτ + d| = 1` at `τ = i` and at `τ = 2i` gives `c² + d² = 4c² + d² = 1`, so `c = 0`.
Catalogue: nt-def-subgroup-where-an-automorphy-factor-is-trivial. -/
theorem coe_ker_denom_zpow (k : ℤ) (hk : k ≠ 0) (j : AutomorphyFactor SL(2, ℤ) ℍ)
    (hj : ∀ γ τ, (j.toFun γ τ : ℂ) = denom γ τ ^ (-(2 * k))) :
    (j.ker : Set SL(2, ℤ)) = {γ | γ 1 0 = 0} := by
  refine Set.Subset.antisymm (fun γ hγ => ?_) fun γ hc =>
    mem_ker_denom_of_lower_left_eq_zero k j hj γ hc
  have hn : -(2 * k) ≠ 0 := by omega
  have hsq : ∀ τ : ℍ, Complex.normSq (denom γ τ) = 1 := fun τ => by
    have h := congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) (hγ τ)
    simp only [hj, norm_zpow, Units.val_one, norm_one] at h
    rw [Complex.normSq_eq_norm_sq,
      (zpow_left_inj₀ (norm_nonneg _) zero_le_one hn).mp (by rw [h, one_zpow]), one_pow]
  have h1 := hsq I
  have h2 := hsq ⟨2 * Complex.I, by simp⟩
  rw [ModularGroup.denom_apply] at h1 h2
  simp only [Fin.isValue, coe_I, Complex.normSq_apply, Complex.add_re, Complex.mul_re,
    Complex.intCast_re, Complex.I_re, mul_zero, Complex.intCast_im, Complex.I_im, mul_one, sub_self,
    zero_add, Complex.add_im, Complex.mul_im, add_zero, Complex.re_ofNat, Complex.im_ofNat,
    zero_mul] at h1 h2
  have hc : ((γ 1 0 : ℤ) : ℝ) = 0 := by nlinarith
  exact_mod_cast hc

/-- In weight `0` (`j ≡ 1`) the subgroup where `j` is trivial is all of `Γ(1)`.
Catalogue: nt-def-subgroup-where-an-automorphy-factor-is-trivial. -/
theorem ker_eq_top_of_weight_zero (j : AutomorphyFactor SL(2, ℤ) ℍ)
    (hj : ∀ γ τ, (j.toFun γ τ : ℂ) = denom γ τ ^ (-(0 : ℤ))) : j.ker = ⊤ :=
  eq_top_iff.mpr fun γ _ τ => Units.ext (by simp [hj])

/-- Non-instance: if the transition `w = z_e ∘ z_{e'}⁻¹` is `z ↦ z / 2` on all of `ℂ` and a
quadratic differential has coefficient `1` in the chart `e`, then its coefficient in `e'` is not
`4` (it is `1 · (1/2)^2 = 1/4`). Would fail if the gluing used `(w')^{-k}` in place of `(w')^k`.
Catalogue: nt-def-k-fold-differential-k-differential. -/
theorem localCoeff_ne_four_of_half_transition {X : Type} [TopologicalSpace X]
    [ChartedSpace ℂ X] (e e' : atlas ℂ X) (hs : (e'.1.symm.trans e.1).source = univ)
    (hd : ∀ z, deriv (e'.1.symm.trans e.1) z = 2⁻¹) (ω : KFoldDifferential X 2)
    (h : ω.localCoeff e = fun _ => 1) : ω.localCoeff e' ≠ fun _ => 4 := by
  intro h4
  have key := ω.pullback_eq e e'
  rw [hs, h4, h] at key
  have hN : nhdsWithin (0 : ℂ) {0}ᶜ ≤ codiscreteWithin univ := by
    rw [compl_eq_univ_sdiff]
    exact le_iSup₂_of_le (f := fun x (_ : x ∈ univ) => nhdsWithin x (univ \ {x})) (0 : ℂ)
      (mem_univ _) le_rfl
  obtain ⟨z, hz⟩ := (key.filter_mono hN).exists
  simp only [hd] at hz
  have hr := congrArg Complex.re hz
  norm_num at hr

/-- For `ℕ` acting on itself by multiplication and the pullback of `ℕ → Unit` along
`ℕ → Unit`, `2` moves the base point `1` of `(1, 0)` to `2 · 1 = 2`. Would fail if the action
left the base point in place.
Catalogue: nt-con-pullback-of-a-line-bundle. -/
theorem smul_pullback_proj_nat :
    letI := Bundle.Pullback.mulActionOfInvariant (G := ℕ) (F := ℕ) (E := fun _ : Unit => ℕ)
      (fun _ : ℕ => ()) (fun _ _ => rfl)
    ((2 : ℕ) • (⟨1, (0 : ℕ)⟩ :
      TotalSpace ℕ (Bundle.Pullback (fun _ : ℕ => ()) fun _ : Unit => ℕ))).proj = 2 :=
  rfl

/-- An automorphy factor of `ℂˣ` acting on `ℂ` by multiplication is continuous in `τ` (it is
holomorphic). Would fail without condition (a): `φ(γτ) φ(τ)⁻¹` is a cocycle for any `φ`.
Catalogue: nt-def-automorphy-factor-3. -/
theorem AutomorphyFactor.continuous_toFun_units (j : AutomorphyFactor ℂˣ ℂ) (γ : ℂˣ) :
    Continuous fun τ => (j.toFun γ τ : ℂ) :=
  (j.mdifferentiable γ).continuous

end LineBundleSanity
