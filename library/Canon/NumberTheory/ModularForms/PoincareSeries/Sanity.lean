import Canon.NumberTheory.ModularForms.EisensteinSeries.Poincare
import Canon.NumberTheory.ModularForms.PoincareSeries

open Matrix MeasureTheory
open scoped ComplexConjugate MatrixGroups ModularForm Pointwise Real UpperHalfPlane

noncomputable section

namespace ModularForm.PoincareSeries.Sanity

/-- Degenerate case: for a group acting trivially, `Γ'` is trivial and the averaging sum is `h`
itself (not `|G| · h`, and not `0`).
Catalogue: nt-con-averaging-construction-of-a-invariant-function. -/
theorem averagingSum_of_smul_eq {G X : Type*} [Group G] [MulAction G X]
    (hG : ∀ (g : G) (x : X), g • x = x) (h : X → ℂ) (x : X) :
    MulAction.averagingSum G h x = h x := by
  unfold MulAction.averagingSum
  rw [tsum_eq_single (Quotient.mk _ 1)]
  · simp
  · intro c hc
    exact (hc (Quotient.inductionOn c fun γ ↦ Quotient.sound
      (QuotientGroup.rightRel_apply.mpr ((mem_fixingSubgroup_iff G).mpr fun y _ ↦ hG _ y)))).elim

/-- Characterisation: the averaging sum is `G`-invariant, `f(gx) = f(x)`.
Catalogue: nt-con-averaging-construction-of-a-invariant-function. -/
theorem averagingSum_smul {G X : Type*} [Group G] [MulAction G X] (h : X → ℂ) (g : G) (x : X) :
    MulAction.averagingSum G h (g • x) = MulAction.averagingSum G h x := by
  unfold MulAction.averagingSum
  refine Eq.trans ?_ ((Quotient.congr
    (ra := QuotientGroup.rightRel (fixingSubgroup G (Set.univ : Set X)))
    (Equiv.mulRight g) fun a b ↦ ?_).tsum_eq _)
  · refine tsum_congr fun c ↦ ?_
    induction c using Quotient.inductionOn with
    | h γ => simp [Quotient.congr_mk, mul_smul]
  · simp [QuotientGroup.rightRel_apply, mul_assoc]

/-- Characterisation (agreement with Mathlib): for a faithful action, `Γ' = G` and the averaging
sum is Mathlib's `MulAction.automorphize h`, the sum over all of `G`, at the orbit of `x`. Without
faithfulness `MulAction.automorphize` counts each term once per element of the kernel.
Catalogue: nt-con-averaging-construction-of-a-invariant-function. -/
theorem averagingSum_eq_automorphize {G X : Type*} [Group G] [MulAction G X] [FaithfulSMul G X]
    (h : X → ℂ) (x : X) :
    MulAction.averagingSum G h x =
      MulAction.automorphize h (Quotient.mk (MulAction.orbitRel G X) x) := by
  have hinj : Function.Injective
      (Quotient.mk (QuotientGroup.rightRel (fixingSubgroup G (Set.univ : Set X)))) := by
    intro a b hab
    have hm := (mem_fixingSubgroup_iff G).mp
      (QuotientGroup.rightRel_apply.mp (Quotient.exact hab))
    have h1 : b * a⁻¹ = 1 := eq_of_smul_eq_smul fun y ↦ by rw [hm y trivial, one_smul]
    exact (mul_inv_eq_one.mp h1).symm
  unfold MulAction.averagingSum
  rw [← (Equiv.ofBijective _ ⟨hinj, Quotient.mk_surjective⟩).tsum_eq]
  rfl

section AutomorphyFactor

variable {G M : Type*} [Group G] [MulAction G M] [TopologicalSpace M] [ChartedSpace ℂ M]

/-- Characterisation (the source's conclusion): `f(γz) = j_γ(z) f(z)` for every `γ`.
Catalogue: nt-con-averaging-construction-of-a-series-with-prescribed-automorph. -/
theorem poincareSeries_smul (j : AutomorphyFactor G M) (Γ₀ : Subgroup G) (hΓ₀ : Γ₀ ≤ j.ker)
    (h : M → ℂ) (hh : ∀ σ ∈ Γ₀, ∀ z, h (σ • z) = h z) (γ : G) (z : M) :
    j.poincareSeries Γ₀ hΓ₀ h hh (γ • z) = j.toFun γ z * j.poincareSeries Γ₀ hΓ₀ h hh z := by
  unfold AutomorphyFactor.poincareSeries
  rw [← tsum_mul_left]
  refine Eq.trans ?_ ((Quotient.congr (ra := QuotientGroup.rightRel Γ₀)
    (Equiv.mulRight γ) fun a b ↦ ?_).tsum_eq _)
  · refine tsum_congr fun c ↦ ?_
    induction c using Quotient.inductionOn with
    | h σ =>
      simp only [Quotient.congr_mk, Equiv.coe_mulRight, Quotient.lift_mk, j.cocycle,
        Units.val_mul, mul_smul]
      have h1 := (j.toFun σ (γ • z)).ne_zero
      have h2 := (j.toFun γ z).ne_zero
      field_simp
  · simp [QuotientGroup.rightRel_apply, mul_assoc]

/-- Degenerate case: if `j ≡ 1` on all of `G` and `Γ₀ = G`, there is one coset and `f = h`.
Catalogue: nt-con-averaging-construction-of-a-series-with-prescribed-automorph. -/
theorem poincareSeries_top (j : AutomorphyFactor G M) (hj : (⊤ : Subgroup G) ≤ j.ker)
    (h : M → ℂ) (hh : ∀ σ ∈ (⊤ : Subgroup G), ∀ z, h (σ • z) = h z) (z : M) :
    j.poincareSeries ⊤ hj h hh z = h z := by
  unfold AutomorphyFactor.poincareSeries
  rw [tsum_eq_single (Quotient.mk _ 1)]
  · have h1 : j.toFun 1 z = 1 := hj (Subgroup.mem_top 1) z
    simp [h1]
  · intro c hc
    exact (hc (Quotient.inductionOn c fun σ ↦ Quotient.sound
      (QuotientGroup.rightRel_apply.mpr (Subgroup.mem_top _)))).elim

/-- Degenerate case: for a group acting trivially with `j ≡ 1`, `Γ'` is trivial and the series
is `h` itself (the sum is over `Γ'`, not over `Γ`).
Catalogue: nt-con-poincar-series. -/
theorem averagingSeries_of_trivial (j : AutomorphyFactor G M)
    (hG : ∀ (g : G) (z : M), g • z = z) (hj : ∀ (g : G) (z : M), j.toFun g z = 1)
    (h : M → ℂ) (z : M) : j.averagingSeries h z = h z := by
  unfold AutomorphyFactor.averagingSeries AutomorphyFactor.poincareSeries
  rw [tsum_eq_single (Quotient.mk _ 1)]
  · simp [hj]
  · intro c hc
    exact (hc (Quotient.inductionOn c fun σ ↦ Quotient.sound
      (QuotientGroup.rightRel_apply.mpr (Subgroup.mem_inf.mpr
        ⟨show ∀ τ, j.toFun _ τ = 1 from fun τ ↦ hj _ τ,
          (mem_fixingSubgroup_iff G).mpr fun y _ ↦ hG _ y⟩)))).elim

/-- Characterisation: `f(γz) = j_γ(z) f(z)` for every `γ`.
Catalogue: nt-con-poincar-series. -/
theorem averagingSeries_smul (j : AutomorphyFactor G M) (h : M → ℂ) (γ : G) (z : M) :
    j.averagingSeries h (γ • z) = j.toFun γ z * j.averagingSeries h z :=
  poincareSeries_smul j _ _ h _ γ z

/-- Characterisation: for `j ≡ 1` the series is the averaging sum `∑_{γ ∈ Γ'} h(γz)`. This
separates `Γ'` from `ker j \ G`: for `j ≡ 1`, `ker j = G` and the sum over `ker j \ G` is `h z`.
Catalogue: nt-con-poincar-series. -/
theorem averagingSeries_of_forall_eq_one (j : AutomorphyFactor G M)
    (hj : ∀ (g : G) (z : M), j.toFun g z = 1) (h : M → ℂ) (z : M) :
    j.averagingSeries h z = MulAction.averagingSum G h z := by
  have hk : j.ker ⊓ fixingSubgroup G (Set.univ : Set M) = fixingSubgroup G (Set.univ : Set M) :=
    inf_eq_right.mpr fun g _ τ ↦ hj g τ
  have hcongr : ∀ (Γ₁ Γ₂ : Subgroup G) (_ : Γ₁ = Γ₂) (h₁ : Γ₁ ≤ j.ker) (h₂ : Γ₂ ≤ j.ker) hh₁ hh₂,
      j.poincareSeries Γ₁ h₁ h hh₁ z = j.poincareSeries Γ₂ h₂ h hh₂ z := by
    rintro Γ₁ _ rfl _ _ _ _
    rfl
  unfold AutomorphyFactor.averagingSeries
  rw [hcongr _ _ hk _ (hk ▸ inf_le_left) _ fun σ hσ w ↦ by
    rw [(mem_fixingSubgroup_iff G).mp hσ w trivial]]
  unfold AutomorphyFactor.poincareSeries MulAction.averagingSum
  refine tsum_congr fun c ↦ ?_
  induction c using Quotient.inductionOn with
  | h σ => simp only [Quotient.lift_mk, hj, Units.val_one, div_one]

end AutomorphyFactor

/-- Characterisation: `φ_n` is slash-invariant of weight `2k`, `φ_n(γz) = (cz + d)^{2k} φ_n(z)`
for `γ ∈ Γ`.
Catalogue: nt-def-poincar-series. -/
theorem poincareSeriesExp_smul (Γ : Subgroup SL(2, ℤ)) (k : ℤ) (n : ℕ) (γ : Γ) (z : ℍ) :
    poincareSeriesExp Γ k n ((γ : SL(2, ℤ)) • z) =
      UpperHalfPlane.denom (SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) z ^ (2 * k) *
        poincareSeriesExp Γ k n z :=
  poincareSeries_smul _ _ _ _ _ γ z

/-- Test in its easiest instance: if `Γ` fixes `∞` (so `Γ = Γ_∞`, one coset), then
`φ_n(z) = exp(2πinz/w)` with `w` the width of `∞` for `Γ`.
Catalogue: nt-def-poincar-series. -/
theorem poincareSeriesExp_of_forall_lowerLeft_eq_zero (Γ : Subgroup SL(2, ℤ))
    (hΓ : ∀ γ ∈ Γ, γ 1 0 = 0) (k : ℤ) (n : ℕ) (z : ℍ) :
    poincareSeriesExp Γ k n z =
      Complex.exp (2 * π * Complex.I * n * z / (Γ : Subgroup (GL (Fin 2) ℝ)).widthInfty) := by
  unfold poincareSeriesExp AutomorphyFactor.poincareSeries
  rw [tsum_eq_single (Quotient.mk _ 1)]
  · simp [UpperHalfPlane.denomAutomorphyFactor, UpperHalfPlane.denom]
  · intro c hc
    refine (hc (Quotient.inductionOn c fun σ ↦ (Quotient.sound
      (QuotientGroup.rightRel_apply.mpr ?_)).symm)).elim
    rw [inv_one, mul_one, Subgroup.mem_comap, MulAction.mem_stabilizer_iff,
      OnePoint.smul_infty_eq_self_iff]
    simpa using hΓ _ σ.2

/-- At level one, a subgroup `Γ₀ ≤ ker j` of `SL(2, ℤ)` fixing `h` fixes `h` under `∣[k]`: the
compatibility making the two Poincaré series of the next proposition comparable.
Catalogue: nt-def-poincar-series. -/
theorem slash_eq_of_mem_map_top (k : ℤ) (Γ₀ : Subgroup (⊤ : Subgroup SL(2, ℤ)))
    (hΓ₀ : Γ₀ ≤ (UpperHalfPlane.denomAutomorphyFactor ⊤ k).ker) (h : ℍ → ℂ)
    (hh : ∀ σ ∈ Γ₀, ∀ z, h (σ • z) = h z) :
    ∀ g ∈ Γ₀.map (⊤ : Subgroup SL(2, ℤ)).subtype, h ∣[k] g = h := by
  rintro _ ⟨σ, hσ, rfl⟩
  funext τ
  have hj := congrArg Units.val (hΓ₀ hσ τ)
  simp only [UpperHalfPlane.denomAutomorphyFactor, Units.val_mk0, Units.val_one] at hj
  rw [ModularForm.SL_slash_apply, Subgroup.subtype_apply, ← Subgroup.smul_def, hh σ hσ τ,
    zpow_neg]
  rw [show SpecialLinearGroup.toGL
      ((SpecialLinearGroup.map (Int.castRingHom ℝ)) (σ : SL(2, ℤ))) =
    SpecialLinearGroup.mapGL ℝ (σ : SL(2, ℤ)) from rfl, hj, inv_one, mul_one]

/-- Characterisation (agreement with `nt-def-poincar-series-2`): at level one the series of the
factor `(cz + d)^k` over `Γ₀ \ SL(2, ℤ)` is the slash-action Poincaré series
`ModularForm.poincareSeries k` of the sibling module, over the same cosets.
Catalogue: nt-def-poincar-series. -/
theorem poincareSeries_denomAutomorphyFactor_top (k : ℤ)
    (Γ₀ : Subgroup (⊤ : Subgroup SL(2, ℤ)))
    (hΓ₀ : Γ₀ ≤ (UpperHalfPlane.denomAutomorphyFactor ⊤ k).ker) (h : ℍ → ℂ)
    (hh : ∀ σ ∈ Γ₀, ∀ z, h (σ • z) = h z) (z : ℍ) :
    (UpperHalfPlane.denomAutomorphyFactor ⊤ k).poincareSeries Γ₀ hΓ₀ h hh z =
      ModularForm.poincareSeries k (Γ₀.map (⊤ : Subgroup SL(2, ℤ)).subtype) h
        (slash_eq_of_mem_map_top k Γ₀ hΓ₀ h hh) z := by
  unfold AutomorphyFactor.poincareSeries ModularForm.poincareSeries
  rw [← (Quotient.congr (ra := QuotientGroup.rightRel Γ₀)
    (rb := QuotientGroup.rightRel (Γ₀.map (⊤ : Subgroup SL(2, ℤ)).subtype))
    Subgroup.topEquiv.toEquiv fun a b ↦ ?_).tsum_eq]
  · refine tsum_congr fun c ↦ ?_
    induction c using Quotient.inductionOn with
    | h σ =>
      simp only [Quotient.congr_mk, Quotient.lift_mk, ModularForm.SL_slash_apply,
        UpperHalfPlane.denomAutomorphyFactor, Units.val_mk0, Subgroup.smul_def, zpow_neg,
        div_eq_mul_inv]
      rfl
  · rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
    exact (Subgroup.mem_map_iff_mem (Subgroup.subtype_injective _) (x := b * a⁻¹)).symm

/-- Characterisation (agreement with `nt-def-eisenstein-series-5`): for `Γ = SL(2, ℤ)` and
`n = 0`, `φ_0` is the Eisenstein series `EisensteinSeries.poincareE (2k)` of the sibling module,
`∑_{Γ_∞ \ Γ(1)} 1 ∣[2k] γ`. This pins `Γ_∞`, the coset side and the sign of the weight.
Catalogue: nt-def-poincar-series. -/
theorem poincareSeriesExp_top_zero (k : ℤ) :
    poincareSeriesExp ⊤ k 0 = EisensteinSeries.poincareE (2 * k) (even_two_mul k) := by
  funext z
  unfold poincareSeriesExp
  refine (poincareSeries_denomAutomorphyFactor_top _ _ _ _ _ z).trans ?_
  have hc : ∀ (Γ₁ Γ₂ : Subgroup SL(2, ℤ)) (_ : Γ₁ = Γ₂) (v₁ v₂ : ℍ → ℂ) (_ : v₁ = v₂) hv₁ hv₂,
      ModularForm.poincareSeries (2 * k) Γ₁ v₁ hv₁ z =
        ModularForm.poincareSeries (2 * k) Γ₂ v₂ hv₂ z := by
    rintro Γ₁ _ rfl v₁ _ rfl _ _
    rfl
  unfold EisensteinSeries.poincareE
  refine hc _ _ ?_ _ _ ?_ _ _
  · ext g
    exact ⟨by rintro ⟨σ, hσ, rfl⟩; exact hσ, fun hg ↦ ⟨⟨g, Subgroup.mem_top g⟩, hg, rfl⟩⟩
  · funext τ
    simp only [CharP.cast_eq_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, Pi.one_apply]

/-- Characterisation: `⟨f, g⟩` is linear in the first variable, `⟨cf, g⟩ = c ⟨f, g⟩`.
Catalogue: nt-def-petersson-inner-product-2. -/
theorem peterssonInner_smul_left (k : ℤ) (D : Set ℍ) (c : ℂ) (f g : ℍ → ℂ) :
    UpperHalfPlane.peterssonInner k D (c • f) g = c * UpperHalfPlane.peterssonInner k D f g := by
  unfold UpperHalfPlane.peterssonInner
  rw [← integral_const_mul]
  congr 1
  funext τ
  simp only [UpperHalfPlane.petersson, Pi.smul_apply, smul_eq_mul]
  ring

/-- Characterisation: `⟨f, f⟩` is a non-negative real number, `∬_D |f|² y^{k-2} dx dy`.
Catalogue: nt-def-petersson-inner-product-2. -/
theorem peterssonInner_self_eq_ofReal (k : ℤ) (D : Set ℍ) (f : ℍ → ℂ) :
    ∃ r : ℝ, 0 ≤ r ∧ UpperHalfPlane.peterssonInner k D f f = r := by
  refine ⟨∫ τ in D, ‖f τ‖ ^ 2 * τ.im ^ k, integral_nonneg fun τ ↦ ?_, ?_⟩
  · exact mul_nonneg (sq_nonneg _) (zpow_nonneg τ.im_pos.le _)
  · unfold UpperHalfPlane.peterssonInner
    rw [← integral_complex_ofReal]
    congr 1
    funext τ
    rw [UpperHalfPlane.petersson, Complex.conj_mul']
    push_cast
    ring

/-- Characterisation: invariance under `SL(2, ℤ)`, `⟨f|_k γ, g|_k γ⟩_D = ⟨f, g⟩_{γD}`. This
holds only for the weight `y^k` against the invariant measure `y⁻² dx dy`.
Catalogue: nt-def-petersson-inner-product-2. -/
theorem peterssonInner_slash (k : ℤ) (D : Set ℍ) (f g : ℍ → ℂ) (γ : SL(2, ℤ)) :
    UpperHalfPlane.peterssonInner k D (f ∣[k] γ) (g ∣[k] γ) =
      UpperHalfPlane.peterssonInner k ((γ : GL (Fin 2) ℝ) • D) f g := by
  unfold UpperHalfPlane.peterssonInner
  rw [← Set.image_smul, (measurePreserving_smul (γ : GL (Fin 2) ℝ) volume).setIntegral_image_emb
    (measurableEmbedding_const_smul _)]
  congr 1
  funext τ
  exact UpperHalfPlane.petersson_slash_SL k g f γ τ

/-- `ℍ` has infinite hyperbolic area: the density `y⁻²` is at least `1/4` on the strip
`1 < y < 2`, which has infinite Lebesgue measure.
Catalogue: nt-def-petersson-inner-product-2. -/
theorem volume_univ_eq_top : (volume : Measure ℍ) Set.univ = ⊤ := by
  have hA : MeasurableSet (Complex.im ⁻¹' Set.Ioo (1 : ℝ) 2) :=
    measurableSet_Ioo.preimage Complex.measurable_im
  have hvA : volume (Complex.im ⁻¹' Set.Ioo (1 : ℝ) 2) = ⊤ := by
    have : Complex.im ⁻¹' Set.Ioo (1 : ℝ) 2 =
        Complex.measurableEquivRealProd ⁻¹' (Set.univ ×ˢ Set.Ioo 1 2) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and]
      rfl
    rw [this, Complex.volume_preserving_equiv_real_prod.measure_preimage
      (MeasurableSet.univ.prod measurableSet_Ioo).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_univ, Real.volume_Ioo]
    norm_num
  rw [UpperHalfPlane.volume_eq_lintegral, eq_top_iff]
  calc ⊤ = ∫⁻ _ in Complex.im ⁻¹' Set.Ioo (1 : ℝ) 2, ((1 / 4 : NNReal) : ENNReal) := by
        rw [setLIntegral_const, hvA, ENNReal.mul_top (by norm_num)]
    _ ≤ ∫⁻ z in Complex.im ⁻¹' Set.Ioo (1 : ℝ) 2, ↑((1 / ‖z.im‖₊) ^ 2 : NNReal) := by
        refine setLIntegral_mono' hA fun z hz ↦ ENNReal.coe_le_coe.mpr ?_
        have h0 : 0 < z.im := zero_lt_one.trans hz.1
        rw [← NNReal.coe_le_coe, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_div, coe_nnnorm,
          Real.norm_of_nonneg h0.le, NNReal.coe_one, NNReal.coe_ofNat, one_div_pow]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith [hz.2])
    _ ≤ ∫⁻ z in ((↑) : ℍ → ℂ) '' Set.univ, ↑((1 / ‖z.im‖₊) ^ 2 : NNReal) := by
        refine lintegral_mono_set fun z hz ↦ ⟨⟨z, ?_⟩, trivial, rfl⟩
        exact zero_lt_one.trans hz.1

/-- Degenerate case (the junk-value convention): `⟨1, 1⟩` of weight `0` over all of `ℍ` is the
hyperbolic area of `ℍ`, which is infinite, so the integrand is not integrable and the value is `0`.
Catalogue: nt-def-petersson-inner-product-2. -/
theorem peterssonInner_zero_univ_one_one :
    UpperHalfPlane.peterssonInner 0 Set.univ 1 1 = 0 := by
  rw [UpperHalfPlane.peterssonInner, Measure.restrict_univ]
  simp only [UpperHalfPlane.petersson, Pi.one_apply, map_one, mul_one, zpow_zero]
  rw [integral_const, Measure.real, volume_univ_eq_top, ENNReal.toReal_top, zero_smul]

end ModularForm.PoincareSeries.Sanity
