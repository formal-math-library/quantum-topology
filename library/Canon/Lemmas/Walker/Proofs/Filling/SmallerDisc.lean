/-
Markings of a Heegaard splitting with a smaller disc.
-/
import Canon.Lemmas.Casson.MarkingOfChart
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Walker.Marking.Change
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# A marking with a smaller disc

When the chart of a marking is contracted onto its unit ball, the disc of the marking shrinks and
the punctured surface grows by an annulus.  This does not change its fundamental group, so the loops
of the marking give a marking with the smaller disc, and the chart has its plane in the old disc.

## Main definition

* `ComparisonTheorems.Walker.contraction`: the contraction of three-space onto its open unit ball.

## Main result

* `ComparisonTheorems.Walker.exists_isMarking_comp_contraction`: the marking with the smaller disc.
-/

open Set Topology Function FundamentalGroup
open Casson.IsCassonOrientation
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace ComparisonTheorems.Walker

/-- The contraction of three-space onto its open unit ball. -/
abbrev contraction : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  OpenPartialHomeomorph.univBall 0 1

/-- The contraction is radial. -/
theorem contraction_apply (v : EuclideanSpace ℝ (Fin 3)) :
    contraction v = (√(1 + ‖v‖ ^ 2))⁻¹ • v := by
  simp [contraction, OpenPartialHomeomorph.univBall, OpenPartialHomeomorph.univUnitBall]

/-- The norm of a contracted vector. -/
theorem norm_contraction (v : EuclideanSpace ℝ (Fin 3)) :
    ‖contraction v‖ = ‖v‖ / √(1 + ‖v‖ ^ 2) := by
  rw [contraction_apply, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_eq_inv_mul]

/-- Contracted vectors lie in the open unit ball. -/
theorem norm_contraction_lt_one (v : EuclideanSpace ℝ (Fin 3)) : ‖contraction v‖ < 1 := by
  rw [norm_contraction, div_lt_one (by positivity)]
  exact Real.lt_sqrt_of_sq_lt (lt_one_add _)

/-- The contraction keeps the orientation of space: its differential at `v` is a positive multiple
of the transvection that maps `x` to `x - ⟪v, x⟫ v / (1 + ‖v‖²)`. -/
theorem det_fderiv_contraction_pos (v : EuclideanSpace ℝ (Fin 3)) :
    0 < (fderiv ℝ contraction v).det := by
  have h0 : 0 < 1 + ‖v‖ ^ 2 := by positivity
  have hs := (((hasStrictFDerivAt_norm_sq v).hasFDerivAt.const_add 1).rpow_const
    (p := -(1 / 2)) (.inl h0.ne')).fun_smul (hasFDerivAt_id v)
  rw [show contraction = fun x => (1 + ‖x‖ ^ 2) ^ (-(1 / 2) : ℝ) • id x from funext fun x => by
      rw [contraction_apply, Real.sqrt_eq_rpow, Real.rpow_neg (by positivity), id],
    hs.fderiv, ContinuousLinearMap.det,
    show (_ : _ →L[ℝ] _).toLinearMap = ((1 + ‖v‖ ^ 2) ^ (-(1 / 2) : ℝ)) •
      LinearMap.transvection (-(1 + ‖v‖ ^ 2)⁻¹ • (innerSL ℝ v).toLinearMap) v from ?_,
    LinearMap.det_smul, LinearMap.transvection.det]
  · exact mul_pos (by positivity) (by simp [← div_eq_inv_mul, div_lt_one h0])
  · ext1 x
    simp [LinearMap.transvection.apply, Real.rpow_sub_one h0.ne', smul_smul]
    module

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {H₁ H₂ : Set M} {o : Manifold.Orientation (𝓡 3) M}
  {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-- A contracted chart remains adapted to the splitting. -/
theorem isDiscChart_comp_contraction (h : IsDiscChart o H₁ H₂ ψ) :
    IsDiscChart o H₁ H₂ (ψ ∘ contraction) := by
  have hp : ∀ v : EuclideanSpace ℝ (Fin 3), 0 < (√(1 + ‖v‖ ^ 2))⁻¹ := fun v => by positivity
  have h2 : ∀ v : EuclideanSpace ℝ (Fin 3), contraction v 2 = (√(1 + ‖v‖ ^ 2))⁻¹ * v 2 :=
    fun v => by rw [contraction_apply]; simp
  refine ⟨h.1.comp (OpenPartialHomeomorph.isOpenEmbedding _
    (OpenPartialHomeomorph.univBall_source _ _)), fun v => (h.2.1 _).trans ?_,
    fun v => (h.2.2.1 _).trans ?_, fun v hv => ?_⟩
  · rw [h2, mul_nonpos_iff_pos_imp_nonpos]
    simp [hp]
  · rw [h2, mul_nonneg_iff_of_pos_left (hp v)]
  · obtain ⟨h1, h3⟩ := h.2.2.2 (contraction v) (by rw [h2]; exact mul_neg_of_pos_of_neg (hp v) hv)
    have ht : ContMDiffAt (𝓡 3) (𝓡 3) ∞ contraction v :=
      OpenPartialHomeomorph.contDiff_univBall.contMDiff v
    exact ⟨h1.comp v ht, h3.comp (Manifold.Orientation.preservesAt_ofModel_of_det_pos _
      (det_fderiv_contraction_pos v)) (h1.mdifferentiableAt (by simp))
      (ht.mdifferentiableAt (by simp))⟩

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The smaller disc leaves more of the surface. -/
theorem puncturedSurface_subset_comp_contraction :
    puncturedSurface H₁ H₂ ψ ⊆ puncturedSurface H₁ H₂ (ψ ∘ contraction) := by
  refine sdiff_subset_sdiff_right ?_
  rintro _ ⟨v, ⟨hv, -⟩, rfl⟩
  exact ⟨contraction v, ⟨by rw [contraction_apply]; simp [hv], norm_contraction_lt_one v⟩, rfl⟩

/-- The inclusion of the punctured surface in the one of the smaller disc. -/
abbrev smallerDiscMap (H₁ H₂ : Set M) (ψ : EuclideanSpace ℝ (Fin 3) → M) :
    C(↥(puncturedSurface H₁ H₂ ψ), ↥(puncturedSurface H₁ H₂ (ψ ∘ contraction))) :=
  ⟨Set.inclusion puncturedSurface_subset_comp_contraction, continuous_inclusion _⟩

/-- The boundary circles of the two discs are homotopic off the smaller disc. -/
theorem homotopic_boundaryLoop (hd : IsDiscChart o H₁ H₂ ψ)
    {ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ))} (hℓ : ∀ z, (ℓ z : M) = boundaryLoop ψ z)
    {ℓ' : C(Circle, ↥(puncturedSurface H₁ H₂ (ψ ∘ contraction)))}
    (hℓ' : ∀ z, (ℓ' z : M) = boundaryLoop (ψ ∘ contraction) z) :
    ((smallerDiscMap H₁ H₂ ψ).comp ℓ).Homotopic ℓ' := by
  let w : Circle → EuclideanSpace ℝ (Fin 3) := fun z => !₂[(z : ℂ).re, -(z : ℂ).im, 0]
  have hw : ∀ z, ‖w z‖ = 1 := fun z => by
    have h := Casson.norm_planePoint (starRingEnd ℂ z)
    rwa [Complex.conj_re, Complex.conj_im, Complex.norm_conj, Circle.norm_coe] at h
  have hwc : Continuous w := by fun_prop
  have hr : ∀ s : I, (√2)⁻¹ ≤ 1 - (s : ℝ) + s * (√2)⁻¹ := fun s => by
    have h2 : (√2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 one_le_two)
    nlinarith [s.2.1, s.2.2]
  have hmem : ∀ (s : I) z, ψ ((1 - (s : ℝ) + s * (√2)⁻¹) • w z) ∈
      puncturedSurface H₁ H₂ (ψ ∘ contraction) := fun s z => by
    refine ⟨⟨(hd.2.1 _).2 (by simp [w]), (hd.2.2.1 _).2 (by simp [w])⟩, ?_⟩
    rintro ⟨v, ⟨-, hv⟩, hvs⟩
    have h := congrArg norm (hd.1.injective hvs)
    rw [norm_contraction, norm_smul, hw, mul_one, Real.norm_of_nonneg
      ((inv_nonneg.2 (Real.sqrt_nonneg _)).trans (hr s))] at h
    have h' := (hr s).trans_eq h.symm
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
      ← Real.sqrt_sq (norm_nonneg v), ← Real.sqrt_mul (by positivity)] at h'
    have := (Real.sqrt_le_sqrt_iff (by positivity)).1 h'
    rw [Real.sqrt_sq (norm_nonneg v)] at this
    nlinarith [norm_nonneg v]
  refine ⟨⟨⟨fun q => ⟨_, hmem q.1 q.2⟩, ?_⟩, fun z => ?_, fun z => ?_⟩⟩
  · exact (hd.1.continuous.comp (by fun_prop)).subtype_mk _
  · refine Subtype.ext (Eq.trans ?_ (hℓ z).symm)
    simp [boundaryLoop, w]
  · refine Subtype.ext (Eq.trans ?_ (hℓ' z).symm)
    show ψ ((1 - (1 : ℝ) + 1 * (√2)⁻¹) • w z) = ψ (contraction (w z))
    rw [contraction_apply, hw]
    norm_num

variable [T2Space M]

/-- The inclusion is bijective on fundamental groups. -/
theorem bijective_map_smallerDiscMap (hd : IsDiscChart o H₁ H₂ ψ)
    (x : ↥(puncturedSurface H₁ H₂ ψ)) :
    Bijective (FundamentalGroup.map (smallerDiscMap H₁ H₂ ψ) x) := by
  have hd' := isDiscChart_comp_contraction hd
  set i := smallerDiscMap H₁ H₂ ψ
  have h0 : Casson.planeMap hd 0 = Casson.planeMap hd' 0 := Subtype.ext (by
    rw [Casson.coe_planeMap, Casson.coe_planeMap, comp_apply, contraction_apply]
    congr 1
    ext k
    fin_cases k <;> simp)
  let E := Homeomorph.setCongr (congrArg (fun z : ↥(H₁ ∩ H₂) => ({z}ᶜ : Set ↥(H₁ ∩ H₂))) h0)
  let E' : C(↥({Casson.planeMap hd 0}ᶜ : Set ↥(H₁ ∩ H₂)),
    ↥({Casson.planeMap hd' 0}ᶜ : Set ↥(H₁ ∩ H₂))) := E
  have hE : E (Casson.toCentreCompl hd x) = Casson.toCentreCompl hd' (i x) := rfl
  have hc : (Casson.toCentreCompl hd').comp i = E'.comp (Casson.toCentreCompl hd) :=
    ContinuousMap.ext fun _ => rfl
  refine (Bijective.of_comp_iff' (Casson.bijective_map_toCentreCompl hd' (i x)) _).1
    ((congrArg Bijective (funext fun z => ?_)).mp ((bijective_mapOfEq_of_homotopicRel E' E.symm hE
      (E.symm_apply_eq.2 hE.symm) (E.symm_comp_toContinuousMap ▸ .refl _)
      (E.toContinuousMap_comp_symm ▸ .refl _)).comp (Casson.bijective_map_toCentreCompl hd x)))
  have e₁ := DFunLike.congr_fun (mapOfEq_comp (Casson.toCentreCompl hd) E' rfl hE hE) z
  have e₂ := DFunLike.congr_fun (mapOfEq_comp i (Casson.toCentreCompl hd') rfl rfl rfl) z
  rw [MonoidHom.comp_apply, mapOfEq_rfl_apply i] at e₂
  refine e₁.trans (Eq.trans ?_ e₂.symm)
  simp only [hc]

variable {x₀ : M} {hx₀ : x₀ ∈ H₁ ∩ H₂} {hψ : x₀ ∈ puncturedSurface H₁ H₂ ψ}
  {ℓ : C(Circle, ↥(puncturedSurface H₁ H₂ ψ))}
  {c : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥(puncturedSurface H₁ H₂ ψ) ⟨x₀, hψ⟩)}
  {x₁ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨x₀, hx₀.1⟩)}
  {x₂ : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨x₀, hx₀.2⟩)}

/-- **A marking with a smaller disc.**  The loops of a marking give a marking whose chart is
contracted. -/
theorem exists_isMarking_comp_contraction (hm : IsMarking o H₁ H₂ x₀ hx₀ ψ hψ ℓ c x₁ x₂) :
    let hψ' := puncturedSurface_subset_comp_contraction hψ
    ∃ (ℓ' : C(Circle, ↥(puncturedSurface H₁ H₂ (ψ ∘ contraction))))
      (c' : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup
        ↥(puncturedSurface H₁ H₂ (ψ ∘ contraction)) ⟨x₀, hψ'⟩)),
      IsMarking o H₁ H₂ x₀ hx₀ (ψ ∘ contraction) hψ' ℓ' c' x₁ x₂ ∧
        ∀ k, c' k = FundamentalGroup.map (smallerDiscMap H₁ H₂ ψ) ⟨x₀, hψ⟩ (c k) := by
  intro hψ'
  have hd' := isDiscChart_comp_contraction hm.1
  have hb := bijective_map_smallerDiscMap hm.1 ⟨x₀, hψ⟩
  obtain ⟨ℓ', hℓ'⟩ := Casson.exists_loop_eq_boundaryLoop hd'
  have hc : ∀ k, (c.map (MulEquiv.ofBijective _ hb)) k =
    FundamentalGroup.map (smallerDiscMap H₁ H₂ ψ) ⟨x₀, hψ⟩ (c k) := fun k => c.map_apply _ k
  refine ⟨ℓ', c.map (MulEquiv.ofBijective _ hb), ⟨hd', hℓ', ?_, ?_⟩, hc⟩
  · rw [fromPath_symm_polygonLoop, commutatorWord_map]
    exact (hm.representsLoop_commutatorWord.map _).of_homotopic
      (homotopic_boundaryLoop hm.1 hm.2.1 hℓ')
  · have e : ∀ {H : Set M} (hH : H₁ ∩ H₂ ⊆ H) z, FundamentalGroup.map
        (⟨Set.inclusion fun _ hy => hH hy.1, continuous_inclusion fun _ hy => hH hy.1⟩ :
          C(↥(puncturedSurface H₁ H₂ (ψ ∘ contraction)), ↥H)) ⟨x₀, hψ'⟩
        (FundamentalGroup.map (smallerDiscMap H₁ H₂ ψ) ⟨x₀, hψ⟩ z) = FundamentalGroup.map
          ⟨Set.inclusion fun _ hy => hH hy.1, continuous_inclusion fun _ hy => hH hy.1⟩
            ⟨x₀, hψ⟩ z := fun hH z => by
      induction z using Path.Homotopic.Quotient.ind with | mk γ => rfl
    have h := hm.2.2.2
    have e₁ := e (inter_subset_left : H₁ ∩ H₂ ⊆ H₁)
    have e₂ := e (inter_subset_right : H₁ ∩ H₂ ⊆ H₂)
    unfold IsPositiveBasis at h ⊢
    simpa only [homologyMatrix, hc, e₁, e₂] using h

end ComparisonTheorems.Walker

end
