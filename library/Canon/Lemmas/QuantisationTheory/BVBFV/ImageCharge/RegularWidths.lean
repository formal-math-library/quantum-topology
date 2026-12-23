/-
The squashed leaves and the regularised propagators of small widths as forms on one complex.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.ShearedForms
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SquashedClasses
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SquashedFamilies
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamRegularisation.RegularisationData

/-!
# The small widths on the complex of one of them

Regularised propagators of two small widths differ by a smooth form with the conditions, and with
the squashed leaves each gives a complex with a propagator on the coordinates of both pieces.  So
the squashed leaves and regularised propagators of all small widths are forms on the complex of
the sheared space of one width, whose classes they have.

## Main results

* `QuantisationTheory.BVBFV.SeamRegularisation.IsRegularisation.isRegular_regularPropagator_sub`
* `QuantisationTheory.BVBFV.IsPropagatedComplex.isComplexForms_of_isRegular_sub`
* `QuantisationTheory.BVBFV.exists_isComplexForms_regularWidths`: **all small widths on one space.**
-/

open Set Filter Function Manifold
open scoped Manifold ContDiff Topology
open _root_.BVBFV FieldTheoryResults.BV Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open SeamRegularisation

namespace SeamRegularisation

variable {n N : ℕ} {P : PolarisedManifold (n + 1)} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) S] [IsManifold (𝓡 (n + 1)) ∞ S] [CompactSpace S]
  {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N} {es : P.M → EuclideanSpace ℝ (Fin N)}
  {t : P.M → ℝ} {ν : EuclideanSpace ℝ (Fin N)} {seam : S → P.M} {V U : Set P.M}
  {B : S × ℝ → P.M} {p : P.M → S} {δ δ' ε ε' : ℝ} {χ ψ : P.M × P.M → ℝ}
  {η R : P.PairForm (n + 1)}
  {Ψ : (z : (S × S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 (n + 1)).prod (𝓡 (n + 1))).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (n + 1)]→L[ℝ] ℝ}
  {C T : P.PairForm (n + 2)}

/-- The summands of the regularised propagator regular on the diagonal are smooth. -/
theorem IsRegularisation.isSmoothForm_sub_chargePart
    (h : IsRegularisation A es t ν seam V B p δ δ' χ ψ η U R Ψ C T) (hε : ε ∈ Ioo 0 (δ' / 32)) :
    IsSmoothForm ((𝓡∂ (n + 2)).prod (𝓡∂ (n + 2)))
      (regularPropagator A es t ν χ ψ η V B p R Ψ T (imageDifferential A es ν χ) ε -
        chargePart A χ ψ η) := by
  obtain ⟨-, hGs, hGc, hG0, himage, -⟩ :=
    h.frame.imageDifferential_properties h.contMDiff_cutOff h.cutOff_support
  have hε8 : ε ∈ Ioo 0 (δ / 8) := ⟨hε.1, by linarith [hε.1, hε.2, h.height_mem.2]⟩
  have hpath : ∀ z, imagePairPath V B p t ε z ∈ imageDomain A es ν χ :=
    imagePairPath_mem_imageDomain h.frame h.cutOff_support h.collar (fun _ hx _ => hx) h.cutOff_one
      h.separated hε8
  have hGU : ∀ z, z.1.1 ∈ U ∨ z.1.2 ∈ U → imageDifferential A es ν χ z = 0 := fun z hz =>
    hG0 z fun hs => hz.elim (fun hu => h.notMem_collar _ hu (h.cutOff_support hs).1)
      fun hu => h.notMem_collar _ hu (h.cutOff_support hs).2
  rw [regularPropagator_eq, add_sub_cancel_left]
  exact (h.collar.isSmoothForm_regularSummands h.height_mem h.isSeamRegular h.isRestBase hε
    (himage ε hε.1).1 h.isOpen_boundaryNhd h.boundary_mem h.isSmoothForm_chargeDifferential
    h.extDeriv_chargeDifferential h.chargeDifferential_eq_zero hGs hGc hpath hGU).1

/-- **Regularised propagators of two small widths differ by a smooth form with the conditions.** -/
theorem IsRegularisation.isRegular_regularPropagator_sub
    (h : IsRegularisation A es t ν seam V B p δ δ' χ ψ η U R Ψ C T) (hε : ε ∈ Ioo 0 (δ' / 32))
    (hε' : ε' ∈ Ioo 0 (δ' / 32)) {ι : Type*} [Fintype ι] {deg : ι → ℕ} (hdeg : ∀ r, deg r ≤ n + 2)
    {chi : (r : ι) → (x : P.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (deg r)]→L[ℝ] ℝ}
    {chi' : (r : ι) → (x : P.M) → TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (n + 2 - deg r)]→L[ℝ] ℝ}
    (hCk : C = leafKernel deg hdeg chi chi') :
    IsRegular P univ
      (regularPropagator A es t ν χ ψ η V B p R Ψ T (imageDifferential A es ν χ) ε' -
        regularPropagator A es t ν χ ψ η V B p R Ψ T (imageDifferential A es ν χ) ε) := by
  refine ⟨?_, (h.regularPropagator_properties hε' hdeg hCk).2.2.2.sub
    (h.regularPropagator_properties hε hdeg hCk).2.2.2⟩
  rw [← sub_sub_sub_cancel_right _ _ (chargePart A χ ψ η)]
  exact ((h.isSmoothForm_sub_chargePart hε').sub
    (h.isSmoothForm_sub_chargePart hε)).isSmoothFormOn _

end SeamRegularisation

section Complex

variable {n : ℕ} {P : PolarisedManifold n} {R : Type} [Fintype R] {deg : R → ℕ}
  {χ χ' : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart (deg r)}
  {ψ ψ' : ∀ r, relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart (n + 1 - deg r)}
  {D : R → R → ℝ} {η η' : P.PairForm n}

/-- **A complex with a propagator is made of forms on the sheared space of another with the same
differential**, when the propagators differ by a smooth form with the conditions. -/
theorem IsPropagatedComplex.isComplexForms_of_isRegular_sub (h : IsPropagatedComplex χ ψ D η)
    (h' : IsPropagatedComplex χ' ψ' D η') (hsub : IsRegular P univ (η' - η)) :
    IsComplexForms h.shearedSpace η' (fun r => (χ' r).1) (fun r => (ψ' r).1) where
  isRegular_sub := by
    rw [← sub_add_sub_cancel η' η h.shearedSpace.propagator]
    exact hsub.add h.isComplexForms.isRegular_sub
  chi_mem r := (χ' r).2
  chiDual_mem r := (ψ' r).2
  extDeriv_chi := h'.extDeriv_fst
  extDeriv_chiDual := h'.extDeriv_snd
  extDeriv_eta := h'.extDeriv_propagator

end Complex

section Widths

variable {n N : ℕ} {P₁ P₂ P : PolarisedManifold (n + 1)} {G : BoundaryGluing P₁ P₂ P}
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} {c₁ : ResidualBases gf₁} {c₂ : ResidualBases gf₂}
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 2)) x [⋀^Fin (n + 2 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : P.PairForm (n + 1)}
  {A : AngularForm.Data (𝓡∂ (n + 2)) P.M N} {es : P.M → EuclideanSpace ℝ (Fin N)}
  {t : P.M → ℝ} {ν : EuclideanSpace ℝ (Fin N)} {V U : Set P.M}
  {B : G.S × ℝ → P.M} {p : P.M → G.S} {δ δ' : ℝ} {χ ψ : P.M × P.M → ℝ}
  {η R : P.PairForm (n + 1)}
  {Ψ : (z : (G.S × G.S) × (ℝ × ℝ × ℝ)) →
    TangentSpace (((𝓡 (n + 1)).prod (𝓡 (n + 1))).prod 𝓘(ℝ, ℝ × ℝ × ℝ)) z [⋀^Fin (n + 1)]→L[ℝ] ℝ}
  {T : P.PairForm (n + 2)}

/-- **The squashed leaves and the regularised propagators of all small widths are forms on the
complex of the sheared space of one of them, with its classes.** -/
theorem exists_isComplexForms_regularWidths (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)
    (hval : IsSeamValued G c₁ c₂ p chi chiDual) (hrep : HasSeamRepresentatives G c₁ c₂ p)
    (hA : ∀ R, IsLeafRegular G.seam V p t δ (chi R) fun y =>
      ∑ K, if h : joinedDegree c₁ c₂ K = joinedDegree c₁ c₂ R + 1 then
        chiDifferential G c₁ c₂ R K • castForm h (chi K) y else 0)
    (hB : ∀ R, IsLeafRegular G.seam V p t δ (chiDual R) fun y =>
      ∑ K, if h : n + 2 - joinedDegree c₁ c₂ K = n + 2 - joinedDegree c₁ c₂ R + 1 then
        chiDualDifferential G c₁ c₂ R K • castForm h (chiDual K) y else 0)
    (h : IsRegularisation A es t ν G.seam V B p δ δ' χ ψ η U R Ψ
      (leafKernel (joinedDegree c₁ c₂) (joinedDegree_le c₁ c₂) chi chiDual) T) :
    ∃ ε₁ > 0, ∃ χ₁ ψ₁, IsRestrictingFamilies G c₁ c₂ χ₁ ψ₁ ∧
      ∃ h₁ : IsPropagatedComplex χ₁ ψ₁ (chiDifferential G c₁ c₂)
          (regularPropagator A es t ν χ ψ η V B p R Ψ T (imageDifferential A es ν χ) ε₁),
        ∀ᶠ ε in 𝓝[>] (0 : ℝ),
          IsComplexForms h₁.shearedSpace
              (regularPropagator A es t ν χ ψ η V B p R Ψ T (imageDifferential A es ν χ) ε)
              (fun r => Manifold.pullback _ _ (seamSquash V B p t ε) (chi r))
              (fun r => Manifold.pullback _ _ (seamSquash V B p t ε) (chiDual r)) ∧
            HasClassesOf h₁.shearedSpace
              (fun r => Manifold.pullback _ _ (seamSquash V B p t ε) (chi r))
              (fun r => Manifold.pullback _ _ (seamSquash V B p t ε) (chiDual r)) := by
  obtain ⟨e, he, -, hfam⟩ :=
    exists_isRestrictingFamilies_squashed h.collar hJ hval hrep hA hB
  have hmin : 0 < min e (δ' / 32) := lt_min he (by linarith [h.height_mem.1])
  have hwid : ∀ ε ∈ Ioo 0 (min e (δ' / 32)), ∃ χ₁ ψ₁, IsRestrictingFamilies G c₁ c₂ χ₁ ψ₁ ∧
      IsPropagatedComplex χ₁ ψ₁ (chiDifferential G c₁ c₂)
        (regularPropagator A es t ν χ ψ η V B p R Ψ T (imageDifferential A es ν χ) ε) ∧
      (∀ r, (χ₁ r).1 = Manifold.pullback _ _ (seamSquash V B p t ε) (chi r)) ∧
      ∀ r, (ψ₁ r).1 = Manifold.pullback _ _ (seamSquash V B p t ε) (chiDual r) := fun ε hε => by
    obtain ⟨χ₁, ψ₁, hF, hχ, hψ⟩ := hfam ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
    obtain ⟨hs, hd, hsph, hpar⟩ := h.regularPropagator_properties
      ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩ (joinedDegree_le c₁ c₂) rfl
    have hv := vanishesOnParts_iff.1 hpar
    have htan : ∀ z (u : TangentSpace (𝓡 (n + 1)) z),
        (show EuclideanSpace ℝ (Fin (n + 2)) from
          mfderiv (𝓡 (n + 1)) (𝓡∂ (n + 2)) P.incl z u) 0 = 0 := fun z u =>
      Manifold.mfderiv_apply_zero_eq_zero (P.smooth_incl.mdifferentiableAt (by simp))
        BoundarylessManifold.isInteriorPoint (isBoundaryPoint_incl P z) u
    refine ⟨χ₁, ψ₁, hF, hF.isPropagatedComplex hs
      (fun z hz y hy u w => hv.1 z hz y hy (mem_univ _) _ fun i => htan z (u i))
      (fun z hz x hx u w => hv.2 z hz x hx (mem_univ _) _ fun i => htan z (u i))
      (fun x hx w => ?_) hsph, hχ, hψ⟩
    rw [hd x hx]
    refine (leafKernel_apply _ _ _ _ _ _).trans ?_
    simp only [hχ, hψ]
  set e₁ := min e (δ' / 32) with he₁
  have hε₁ : e₁ / 2 ∈ Ioo 0 e₁ := ⟨by linarith, by linarith⟩
  obtain ⟨χ₁, ψ₁, hF, h₁, hχ₁, hψ₁⟩ := hwid _ hε₁
  refine ⟨e₁ / 2, hε₁.1, χ₁, ψ₁, hF, h₁, eventually_of_mem (Ioo_mem_nhdsGT hmin) fun ε hε => ?_⟩
  obtain ⟨χ₂, ψ₂, -, h₂, hχ₂, hψ₂⟩ := hwid ε hε
  have hsmall : ∀ x ∈ Ioo 0 e₁, x ∈ Ioo 0 (δ / 8) ∧ x ∈ Ioo 0 (δ' / 32) := fun x hx =>
    ⟨⟨hx.1, by linarith [hx.2, min_le_right e (δ' / 32), h.height_mem.1, h.height_mem.2]⟩,
      hx.1, hx.2.trans_le (min_le_right _ _)⟩
  have hc := h₁.isComplexForms_of_isRegular_sub h₂ (h.isRegular_regularPropagator_sub
    (hsmall _ hε₁).2 (hsmall ε hε).2 (joinedDegree_le c₁ c₂) rfl)
  have hk := hasClassesOf_squashed h.collar hA hB (hsmall _ hε₁).1 (hsmall ε hε).1 hχ₁ hψ₁ hχ₂
    hψ₂ h₁
  rw [funext hχ₂, funext hψ₂] at hc hk
  exact ⟨hc, hk⟩

end Widths

end QuantisationTheory.BVBFV

end
