/-
The fibre integral of the pairing of two states along a seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedState.Frame
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Pushforward
import Canon.Lemmas.FieldTheoryResults.BVBFV.Seam.Contraction

/-!
# The fibre integral of the pairing along a seam

The exponential of the quadratic function of the seam times a factor has a fibre integral with
its Gaussian factor: the frame has a matching with the coordinates and evenly many even lines.
The pairing of two series along a seam keeps a bound on the vertex number by the power of `ħ`,
since every crossing costs one power of `ħ` and adds two seam fields of weight one.

## Main results

* `QuantisationTheory.BVBFV.GluedState.exists_isFibreIntegral_of_frame`: from an average.
* `QuantisationTheory.BVBFV.GluedState.exists_isFibreIntegral_of_factor`: the fibre integral.
* `QuantisationTheory.BVBFV.GluedState.exists_isFibreIntegral_of_identification`,
  `QuantisationTheory.BVBFV.GluedState.exists_isFibreIntegral_of_stripped`: from the contraction.
* `QuantisationTheory.BVBFV.GluedState.hasWeightBound_of_isCompositeSeamPairing`: the bound.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Classical
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.GluedState

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {gf : GaugeFixing P}
  (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂) (c : ResidualBases gf)
  {ι : Type} [Fintype ι]

variable {c₁ c₂ c} in
/-- **An average over a frame of the form of the seam is a fibre integral** of the exponential of
the quadratic function of the seam times the averaged factor, over the span of the first vectors of
the frame. -/
theorem _root_.Supplements.exists_isFibreIntegral_of_frame
    {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
    {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
    {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
    {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g} (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b)
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ) {m : ℕ} {de : Fin m → ℤ}
    {e f : Fin m → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ}
    {q : Matrix (Fin m) (Fin m) ℝ}
    (hdeg : ∀ r y, (coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y ≠ de r →
        e r y = 0) ∧
      (coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y ≠ -1 - de r → f r y = 0))
    (horth : ∀ r x, coordinatePairing n (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (e r)
        (identificationMatrix c₁ c₂ c ι Φ x) = 0 ∧
      coordinatePairing n (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (f r)
        (identificationMatrix c₁ c₂ c ι Φ x) = 0)
    (hdual : ∀ r s,
      coordinatePairing n (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (e r) (e s) = 0 ∧
      coordinatePairing n (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (e r) (f s) =
        if r = s then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range (identificationMatrix c₁ c₂ c ι Φ) ∪ Set.range e ∪
      Set.range f) = ⊤)
    (hdet : q.det ≠ 0)
    (hq : ∀ r s, q r s = ∑ y, ∑ y', e r y * e s y' * seamMatrix G c₁ c₂ y y')
    {R : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hR : R ∈ formalFunctionals (gluedVariables c₁ c₂ G ι) StateRing)
    (hR₂ : ∀ y y', PowerSeries.coeff 0
      (R [residualEntry G c₁ c₂ y, residualEntry G c₁ c₂ y']) = 0)
    {Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing}
    (hΨ₀ : IsSeriesExpectation de q _
      (comap (reductionMap G c₁ c₂ c ι de e (identificationMatrix c₁ c₂ c ι Φ)) R) Ψ₀) :
    ∃ κ₀, IsFibreIntegral n P.aPart (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) c.gaugeData.deg
      (identificationMatrix c₁ c₂ c ι Φ) (Submodule.span ℝ (Set.range e))
        (mul (exp (seamQuadratic G c₁ c₂)) R) Ψ₀ κ₀ := by
  obtain ⟨σ, hpar, heven⟩ :=
    exists_matching_seamFrame G hb₁ hb₂ hb hΦ hdeg horth hdual hspan hdet hq
  set M := identificationMatrix c₁ c₂ c ι Φ with hMdef
  set L := reductionMap G c₁ c₂ c ι de e M
  have hMdeg : ∀ x y, coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y ≠
      coordinateDegree c.gaugeData.deg x → M x y = 0 := fun x y h => by
    rw [hMdef, identificationMatrix_eq hb₁ hb₂ hΦ]
    exact componentCoordinates_eq_zero hb₁ hb₂ _ _ y
      (by rwa [← c.coordinateVector_degree x.2.1])
  refine ⟨_, m, de, e, f, σ, q, comap L R, rfl, hdeg, horth, hdual, hspan, hpar, heven,
    fun r s => ?_, hdet, comap_mem L hR, fun r s => ?_, ?_, hΨ₀, rfl⟩
  · have hzero : ∀ y y', e r y * e s y' ≠ 0 →
        coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y = de r ∧
        coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y' = de s := fun y y' h =>
      ⟨by_contra fun h' => h (by rw [(hdeg r y).1 h', zero_mul]),
        by_contra fun h' => h (by rw [(hdeg s y').1 h', mul_zero])⟩
    constructor
    · rw [hq, hq, Finset.sum_comm (f := fun y y' => e s y * e r y' * seamMatrix G c₁ c₂ y y'),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => ?_
      by_cases h : e r y * e s y' = 0
      · rw [h, mul_comm (e s y'), h, zero_mul, zero_mul, mul_zero]
      · rw [seamMatrix_symm G c₁ c₂ y y', (hzero y y' h).1, (hzero y y' h).2]
        ring
    · refine fun h => (hq r s).trans (Finset.sum_eq_zero fun y _ =>
        Finset.sum_eq_zero fun y' _ => ?_)
      by_cases h' : e r y * e s y' = 0
      · rw [h', zero_mul]
      · rw [seamMatrix_eq_zero_of_degree G c₁ c₂
          (by rw [(hzero y y' h').1, (hzero y y' h').2]; exact h), mul_zero]
  · show PowerSeries.coeff 0 ((L.choices _).map R).sum = 0
    rw [map_list_sum, List.map_map]
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
    obtain ⟨res, hres, k', hk', rfl⟩ := exists_eq_of_mem_choices_reductionMap G de e M [r, s] [] hk
    obtain rfl : k' = [] := by simpa [GradedMap.choices] using hk'
    obtain ⟨y, y', rfl⟩ := List.length_eq_two.1 hres
    exact hR₂ y y'
  · have hL : fibreMap n P.aPart (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) c.gaugeData.deg de e
        M = L := by
      simp only [L, fibreMap, reductionMap]
      congr 1
      funext i
      rcases i with (x | a) | r <;> rfl
    have key : comap L (mul (exp (seamQuadratic G c₁ c₂)) R) =
        mul (exp (seriesQuadratic de q _)) (comap L R) := by
      rw [comap_mul, comap_exp L (twist_seamQuadratic G),
        comap_seamQuadratic G hMdeg (fun r y => (hdeg r y).1)
          (sum_seamMatrix_identificationMatrix G hb₁ hb₂ hΦ) hq]
    exact (congrArg (comap · _) hL).trans key

variable {c₁ c₂ c} in
/-- **An average over a frame of the form of the seam is a fibre integral** of the exponential of
the quadratic function of the seam times the averaged factor. -/
theorem exists_isFibreIntegral_of_frame
    {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
    {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
    {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
    {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g} (hb₁ : IsResidualPairing P₁ b₁)
    (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b)
    (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ) {m : ℕ} {de : Fin m → ℤ}
    {e f : Fin m → Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → ℝ}
    {q : Matrix (Fin m) (Fin m) ℝ}
    (hdeg : ∀ r y, (coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y ≠ de r →
        e r y = 0) ∧
      (coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y ≠ -1 - de r → f r y = 0))
    (horth : ∀ r x, coordinatePairing n (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (e r)
        (identificationMatrix c₁ c₂ c ι Φ x) = 0 ∧
      coordinatePairing n (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (f r)
        (identificationMatrix c₁ c₂ c ι Φ x) = 0)
    (hdual : ∀ r s,
      coordinatePairing n (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (e r) (e s) = 0 ∧
      coordinatePairing n (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) (e r) (f s) =
        if r = s then 1 else 0)
    (hspan : Submodule.span ℝ (Set.range (identificationMatrix c₁ c₂ c ι Φ) ∪ Set.range e ∪
      Set.range f) = ⊤)
    (hdet : q.det ≠ 0)
    (hq : ∀ r s, q r s = ∑ y, ∑ y', e r y * e s y' * seamMatrix G c₁ c₂ y y')
    {R : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hR : R ∈ formalFunctionals (gluedVariables c₁ c₂ G ι) StateRing)
    (hR₂ : ∀ y y', PowerSeries.coeff 0
      (R [residualEntry G c₁ c₂ y, residualEntry G c₁ c₂ y']) = 0)
    {Ψ₀ : List (c.gaugeData.variables ι).Point → StateRing}
    (hΨ₀ : IsSeriesExpectation de q _
      (comap (reductionMap G c₁ c₂ c ι de e (identificationMatrix c₁ c₂ c ι Φ)) R) Ψ₀) :
    ∃ κ₀ L, IsFibreIntegral n P.aPart (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg)
      c.gaugeData.deg (identificationMatrix c₁ c₂ c ι Φ) L (mul (exp (seamQuadratic G c₁ c₂)) R)
        Ψ₀ κ₀ :=
  (Supplements.exists_isFibreIntegral_of_frame G hb₁ hb₂ hb hΦ hdeg horth hdual hspan hdet hq hR
    hR₂ hΨ₀).imp fun _ h => ⟨_, h⟩

section Identification

variable {b₁ : ∀ g h, ResidualFields P₁ g →ₗ[ℝ] ResidualFields P₁ h →ₗ[ℝ] ℝ}
  {b₂ : ∀ g h, ResidualFields P₂ g →ₗ[ℝ] ResidualFields P₂ h →ₗ[ℝ] ℝ}
  {b : ∀ g h, ResidualFields P g →ₗ[ℝ] ResidualFields P h →ₗ[ℝ] ℝ}
  {Φ : ∀ g, ResidualFields P g →ₗ[ℝ] PairResidual P₁ P₂ g} (hb₁ : IsResidualPairing P₁ b₁)
  (hb₂ : IsResidualPairing P₂ b₂) (hb : IsResidualPairing P b)
  (hΦ : IsCompatibleIdentification G b₁ b₂ b Φ)

include hb₁ hb₂ hb hΦ

/-- **The fibre integral of an exponential of the quadratic function of the seam times a factor
exists** over every Lagrangian `L` of the orthogonal of a compatible identification on which the
form of the seam is nondegenerate. -/
theorem _root_.Supplements.exists_isFibreIntegral_of_isLagrangianIn
    {L : ∀ g, Submodule ℝ (PairResidual P₁ P₂ g)}
    (hL : IsLagrangianIn (pairForm b₁ b₂) L
      (orthogonal (pairForm b₁ b₂) fun g => LinearMap.range (Φ g)))
    (hLnd : ∀ g, ∀ v ∈ L g, (∀ h, ∀ w ∈ L h, seamForm G gf₁ gf₂ g h v w = 0) → v = 0)
    {F R : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hR : R ∈ formalFunctionals (gluedVariables c₁ c₂ G ι) StateRing)
    (hF : F = mul (exp (seamQuadratic G c₁ c₂)) R)
    (hR₂ : ∀ y y', PowerSeries.coeff 0
      (R [residualEntry G c₁ c₂ y, residualEntry G c₁ c₂ y']) = 0)
    (hRb : ∀ (l : List (gluedVariables c₁ c₂ G ι).Point) (K : ℕ), ∃ N : ℕ,
      ∀ res : List ((Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) × ℝ), N < res.length →
        PowerSeries.coeff K (R (res.map (residualEntry G c₁ c₂) ++ l)) = 0) :
    ∃ Ψ₀ κ₀, IsFibreIntegral n P.aPart (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg)
      c.gaugeData.deg (identificationMatrix c₁ c₂ c ι Φ)
        (⨆ (i : ι) (g : ℤ), (L g).map (componentCoordinates b₁ b₂ i g)) F Ψ₀ κ₀ := by
  obtain ⟨m, de, e, f, q, hspanL, hdeg, horth, hdual, hspan, -, hdet, hq⟩ :=
    Supplements.exists_frame_of_isLagrangianIn G c₁ c₂ c ι hb₁ hb₂ hb hΦ hL hLnd
  set T := reductionMap G c₁ c₂ c ι de e (identificationMatrix c₁ c₂ c ι Φ)
  have hfin : ∀ (l : List (c.gaugeData.variables ι).Point) (K : ℕ),
      {j : ℕ | PowerSeries.coeff K ((seriesContraction de q _)^[j] (comap T R)
        (l.map fun x => ⟨Sum.inl x.1, x.2⟩)) ≠ 0}.Finite := by
    intro l K
    choose N hN using fun k => hRb k K
    refine (Set.finite_Iic ((T.choices (l.map fun x => ⟨Sum.inl x.1, x.2⟩)).map N).sum).subset
      fun j hj => ?_
    by_contra hlt
    rw [Set.mem_Iic, not_le] at hlt
    refine hj (coeff_iterate_seriesContraction_eq_zero de q _ _ K j fun rs hrs => ?_)
    rw [comap, map_list_sum, List.map_map]
    refine List.sum_eq_zero fun a ha => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
    obtain ⟨res, hres, k', hk', rfl⟩ := exists_eq_of_mem_choices_reductionMap G de e _ rs _ hk
    refine hN k' res ?_
    have : N k' ≤ ((T.choices (l.map fun x => ⟨Sum.inl x.1, x.2⟩)).map N).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hk')
    omega
  subst hF
  exact ⟨fun l => PowerSeries.mk fun K => ∑ᶠ j : ℕ,
      hbarMonomial ((Complex.I / 2) ^ j / (j.factorial : ℂ)) j * PowerSeries.coeff K
        ((seriesContraction de q _)^[j] (comap T R) (l.map fun x => ⟨Sum.inl x.1, x.2⟩)),
    hspanL ▸ Supplements.exists_isFibreIntegral_of_frame G hb₁ hb₂ hb hΦ hdeg horth hdual hspan
      hdet hq hR hR₂
      fun l K => ⟨hfin l K, PowerSeries.coeff_mk _ _⟩⟩

/-- **The fibre integral of an exponential of the quadratic function of the seam times a factor
exists** along every compatible identification, with its Gaussian factor. -/
theorem exists_isFibreIntegral_of_factor
    {F R : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hR : R ∈ formalFunctionals (gluedVariables c₁ c₂ G ι) StateRing)
    (hF : F = mul (exp (seamQuadratic G c₁ c₂)) R)
    (hR₂ : ∀ y y', PowerSeries.coeff 0
      (R [residualEntry G c₁ c₂ y, residualEntry G c₁ c₂ y']) = 0)
    (hRb : ∀ (l : List (gluedVariables c₁ c₂ G ι).Point) (K : ℕ), ∃ N : ℕ,
      ∀ res : List ((Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) × ℝ), N < res.length →
        PowerSeries.coeff K (R (res.map (residualEntry G c₁ c₂) ++ l)) = 0) :
    ∃ Ψ₀ κ₀ L, IsFibreIntegral n P.aPart (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg)
      c.gaugeData.deg (identificationMatrix c₁ c₂ c ι Φ) L F Ψ₀ κ₀ := by
  obtain ⟨D, hD, -⟩ := G.exists_unique_seamDifferential hb₁ hb₂ gf₁ gf₂
  obtain ⟨L, hL, hLnd⟩ := G.exists_seamLagrangian gf₁ gf₂ hb₁ hb₂ hb hD hΦ
  obtain ⟨Ψ₀, κ₀, h⟩ := Supplements.exists_isFibreIntegral_of_isLagrangianIn G c₁ c₂ c hb₁ hb₂ hb
    hΦ hL hLnd hR hF hR₂ hRb
  exact ⟨Ψ₀, κ₀, _, h⟩

/-- **The fibre integral of a pairing along the seam exists** along every compatible identification,
with its Gaussian factor, when the contraction with the pairs of the seam cancelled vanishes at
order zero on two residual coordinates and at every order on long lists of them. -/
theorem exists_isFibreIntegral_of_identification
    {f₁ : List (c₁.gaugeData.variables ι).Point → StateRing}
    {f₂ : List (c₂.gaugeData.variables ι).Point → StateRing}
    {w : List (c₁.gaugeData.variables ι).Point → List (c₂.gaugeData.variables ι).Point → StateRing}
    (hw : IsBiformal w) (hc : ∀ a c, IsCompositeSeamContraction G f₁ f₂ a c (w a c))
    (htwo : ∀ y y', PowerSeries.coeff 0 (strippedAll (seamCross G c₁ c₂)
      ([residualEntry G c₁ c₂ y, residualEntry G c₁ c₂ y'].map (residualSide G c₁ c₂))
        w [] []) = 0)
    (hlong : ∀ a b (K : ℕ), ∃ N : ℕ,
      ∀ res : List ((Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) × ℝ), N < res.length →
        PowerSeries.coeff K (strippedAll (seamCross G c₁ c₂)
          ((res.map (residualEntry G c₁ c₂)).map (residualSide G c₁ c₂)) w a b) = 0)
    {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hF : IsCompositeSeamPairing G f₁ f₂ F) :
    ∃ Ψ₀ κ₀ L, IsFibreIntegral n P.aPart (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg)
      c.gaugeData.deg (identificationMatrix c₁ c₂ c ι Φ) L F Ψ₀ κ₀ := by
  obtain ⟨R, hR, hFR, hR₂, hRb⟩ := exists_factor_of_stripped G c₁ c₂ hw hc htwo hlong hF
  exact exists_isFibreIntegral_of_factor G c₁ c₂ c hb₁ hb₂ hb hΦ hR hFR hR₂ hRb

end Identification

/-- So it does along some compatible identification. -/
theorem exists_isFibreIntegral_of_stripped
    {f₁ : List (c₁.gaugeData.variables ι).Point → StateRing}
    {f₂ : List (c₂.gaugeData.variables ι).Point → StateRing}
    {w : List (c₁.gaugeData.variables ι).Point → List (c₂.gaugeData.variables ι).Point → StateRing}
    (hw : IsBiformal w) (hc : ∀ a c, IsCompositeSeamContraction G f₁ f₂ a c (w a c))
    (htwo : ∀ y y', PowerSeries.coeff 0 (strippedAll (seamCross G c₁ c₂)
      ([residualEntry G c₁ c₂ y, residualEntry G c₁ c₂ y'].map (residualSide G c₁ c₂))
        w [] []) = 0)
    (hlong : ∀ a b (K : ℕ), ∃ N : ℕ,
      ∀ res : List ((Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) × ℝ), N < res.length →
        PowerSeries.coeff K (strippedAll (seamCross G c₁ c₂)
          ((res.map (residualEntry G c₁ c₂)).map (residualSide G c₁ c₂)) w a b) = 0)
    {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hF : IsCompositeSeamPairing G f₁ f₂ F) :
    ∃ b₁ b₂ b Φ, IsResidualPairing P₁ b₁ ∧ IsResidualPairing P₂ b₂ ∧ IsResidualPairing P b ∧
      IsCompatibleIdentification G b₁ b₂ b Φ ∧
      ∃ Ψ₀ κ₀ L, IsFibreIntegral n P.aPart (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg)
        c.gaugeData.deg (identificationMatrix c₁ c₂ c ι Φ) L F Ψ₀ κ₀ := by
  have hb₁ := isResidualPairing_residualPairing P₁
  have hb₂ := isResidualPairing_residualPairing P₂
  have hb := isResidualPairing_residualPairing P
  obtain ⟨Φ, hΦ⟩ := G.exists_compatibleIdentification hb₁ hb₂ hb
  exact ⟨_, _, _, Φ, hb₁, hb₂, hb, hΦ,
    exists_isFibreIntegral_of_identification G c₁ c₂ c hb₁ hb₂ hb hΦ hw hc htwo hlong hF⟩

omit [Fintype ι] in
/-- Seam fields weigh one each. -/
theorem sum_variableWeight_ofFn {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ N] {ρ : Type} {aPart : Set N}
    {deg : ρ → ℕ} {k : ℕ} (x : Fin k → (compositeSpace n N ι ρ aPart deg).Point)
    (hx : ∀ r, variableWeight (x r) = 1) (l : List (compositeSpace n N ι ρ aPart deg).Point) :
    ((List.ofFn x ++ l).map variableWeight).sum = k + (l.map variableWeight).sum := by
  simp [hx, Function.comp_def]

omit [Fintype ι] in
/-- The images of a variable on the two pieces have its weight. -/
theorem sum_variableWeight_filterMap
    {r₁ : (gluedVariables c₁ c₂ G ι).Point → Option (c₁.gaugeData.variables ι).Point}
    {r₂ : (gluedVariables c₁ c₂ G ι).Point → Option (c₂.gaugeData.variables ι).Point}
    (hr : ∀ x, IsVariableRestriction G x (r₁ x) (r₂ x))
    (l : List (gluedVariables c₁ c₂ G ι).Point) :
    ((l.filterMap r₁).map variableWeight).sum ≤ (l.map variableWeight).sum ∧
      ((l.filterMap r₂).map variableWeight).sum ≤ (l.map variableWeight).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨⟨a, i, r | r⟩ | ⟨a, I, q⟩, v⟩ := x
    · obtain ⟨h₁, h₂⟩ := hr ⟨Sum.inl (a, i, Sum.inl r), v⟩
      simp [h₁, h₂, variableWeight] at ih ⊢
      omega
    · obtain ⟨h₁, h₂⟩ := hr ⟨Sum.inl (a, i, Sum.inr r), v⟩
      simp [h₁, h₂, variableWeight] at ih ⊢
      omega
    · obtain ⟨α₁, α₂, h₁, h₂, -⟩ := hr ⟨Sum.inr (a, I, q), v⟩
      simp [h₁, h₂, variableWeight] at ih ⊢
      omega

variable {c₁ c₂}

/-- **The pairing along a seam keeps a bound on the vertex number.** -/
theorem hasWeightBound_of_isCompositeSeamPairing
    {f₁ : List (c₁.gaugeData.variables ι).Point → StateRing}
    {f₂ : List (c₂.gaugeData.variables ι).Point → StateRing} {C₁ C₂ : ℤ}
    (hcon : SeamContractible G f₁ f₂) (h₁ : HasWeightBound variableWeight C₁ f₁)
    (h₂ : HasWeightBound variableWeight C₂ f₂)
    {F : List (gluedVariables c₁ c₂ G ι).Point → StateRing}
    (hF : IsCompositeSeamPairing G f₁ f₂ F) : HasWeightBound variableWeight (C₁ + C₂) F := by
  obtain ⟨-, r₁, r₂, hr, hl⟩ := hF
  intro l
  obtain ⟨w, hw, hw0, hsum⟩ := hl l
  rw [hsum]
  refine HasOrderBound.listSum fun x hx => ?_
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
  obtain ⟨hsw, hsign⟩ := sum_weight_of_mem_splits (w := variableWeight) hs
  rw [← zero_add (((l.map variableWeight).sum : ℤ) + (C₁ + C₂))]
  refine hsign.mul ?_
  by_cases h : (∀ x ∈ s.1, (r₁ x).isSome) ∧ ∀ x ∈ s.2.1, (r₂ x).isSome
  swap
  · rw [hw0 s hs h]
    exact hasOrderBound_zero _
  intro K e he
  obtain ⟨m, hm⟩ := hcon.vanish (s.1.filterMap r₁) K
  rw [coeff_eq_contractionCoeff hcon (hw s hs h) hm, contractionCoeff] at he
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hk)
  obtain ⟨K', hK', hK''⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
  obtain ⟨e₁, he₁⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero hK'')
  obtain ⟨q, β, hβ⟩ : ∃ (q : Fin k → Fin (n + 1))
      (β : ∀ r, formsOn P₁ (Set.range G.seam₁) (q r : ℕ)),
      (PowerSeries.coeff K' (f₁ (List.ofFn (fun r =>
      seamVariableB G (i r) (q := (q r : ℕ)) (β r)) ++ s.1.filterMap r₁))).coeff e₁ ≠ 0 := by
    by_contra! h0
    exact he₁ (seamTerm_eq_zero_left hcon h0)
  obtain ⟨q', α, hα⟩ : ∃ (q : Fin k → Fin (n + 1))
      (α : ∀ r, formsOn P₂ (Set.range G.seam₂) (n - (q r : ℕ))),
      (PowerSeries.coeff (K - K') (f₂ (List.ofFn (fun r =>
      seamVariableA G (i r) (q := n - (q r : ℕ)) (α r)) ++ s.2.1.filterMap r₂))).coeff
        (e - e₁ - k) ≠ 0 := by
    by_contra! h0
    exact he₁ (seamTerm_eq_zero_right hcon h0)
  have hb₁ := h₁ _ K' e₁ hβ
  have hb₂ := h₂ _ (K - K') _ hα
  rw [sum_variableWeight_ofFn _ fun r => rfl] at hb₁ hb₂
  have hw₁ := (sum_variableWeight_filterMap G c₁ c₂ hr s.1).1
  have hw₂ := (sum_variableWeight_filterMap G c₁ c₂ hr s.2.1).2
  rw [Finset.mem_range] at hK'
  omega

end QuantisationTheory.BVBFV.GluedState

end
