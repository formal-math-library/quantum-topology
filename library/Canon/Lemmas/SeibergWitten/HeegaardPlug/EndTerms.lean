/-
The static curves of generators on a strip that is a little wider than the pages.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.FrameEnds
import Canon.Lemmas.FloerAnalysis.SquareStrip.PageTerms
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RestPotential
import Canon.Lemmas.SeibergWitten.HeegaardPlug.WideSigns
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedCurves

/-!
# Ends on the wide strip

The lines of the pages are a little longer than the rays of the diagram: the middle of the plug has
width `1 - 2 ε`, and the strip has width `1 - 2 ε + 2 μ`. So the potential of the constant disc of a
generator is a multiple of the one in `StripSigns`, at nearby points, and it comes with the walls of
the plug. For small `μ`, the signs of ends do not see this.

## Main results

* `SeibergWitten.HeegaardPlug.StripSigns.exists_isWideEnd`: **the static curve of a generator is an
  end on the wide strip** (`StripSigns.IsWideEnd`), for all whole turns of its frame.
* `SeibergWitten.HeegaardPlug.isUnitaryFrame_wholeTurn`: the frames on the strip with whole turns.
-/

open Complex FloerAnalysis FloerAnalysis.Orientation FloerAnalysis.TR Filter HeegaardFloer Set
open FurtherProofs.InstantonKnot Topology
open scoped BoundedContinuousFunction ContDiff Manifold

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.HeegaardPlug

private theorem neg_inv_smul {d : ℕ} (T : EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d))
    (k : ℝ) : -(k⁻¹ • (I • T)) = (-(I / k)) • T := by
  ext v i
  change -(((k⁻¹ : ℝ) : ℂ) * (I * T v i)) = -(I / k) * T v i
  push_cast
  ring

/-- **The static potential** `A` on the strip, and the one on the wide strip near it. -/
private theorem exists_potential_of_static {d : ℕ} {A : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : ContinuousOn A (Icc 0 1)) {β : IntervalFunctions d 0 1 →L[ℝ] IntervalFunctions d 0 1}
    (hβ : IsSliceTerm A β) :
    ∃ Q : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d),
      pageStripTerm 0 1 Q = .const ℝ β ∧
      ∀ η > 0, ∃ μ₀ > 0, ∀ μ ∈ Ioc 0 μ₀, ∀ ε ∈ Icc (0 : ℝ) (1 / 4),
        ∃ S : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d),
          (∀ q ∈ strip, S q = -(I / ((1 - 2 * ε + 2 * μ) / (1 - 2 * ε) : ℝ)) •
            onHermitian (A (discPlace ε μ q.1).re)) ∧ ‖S - Q‖ ≤ η := by
  let c (s : ℝ) : ℝ := projIcc 0 1 zero_le_one s
  have hc : Continuous c := continuous_subtype_val.comp continuous_projIcc
  have hcm (s : ℝ) : c s ∈ Icc (0 : ℝ) 1 := (projIcc 0 1 zero_le_one s).2
  have hcs {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : c s = s := congrArg Subtype.val (projIcc_of_mem _ hs)
  let a (s : ℝ) := I • onHermitian (A (c s))
  have ha : Continuous a :=
    (onHermitian.continuous.comp (hA.comp_continuous hc hcm)).const_smul I
  let Q : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d) :=
    (BoundedContinuousFunction.mkOfCompact ⟨fun s : Icc (0 : ℝ) 1 => -a s, by fun_prop⟩)
      |>.compContinuous
        ⟨fun p => projIcc 0 1 zero_le_one p.1, continuous_projIcc.comp continuous_fst⟩
  have hQ (p : ℝ × ℝ) : Q p = -a (c p.1) := rfl
  refine ⟨Q, ?_, fun η hη => ?_⟩
  · ext1 t
    refine IsSliceTerm.eq (A' := A) (isSliceTerm_pageStripTerm_of_eq fun s hs => ?_) hβ
      fun _ _ => rfl
    rw [hQ, hcs hs]
    change -(I • onHermitian (A (c s))) = _
    rw [hcs hs]
  let r (μ ε : ℝ) : ℝ := (1 - 2 * ε) / (1 - 2 * ε + 2 * μ)
  let x (μ ε s : ℝ) : ℝ := ((1 - 2 * ε) * s + μ) / (1 - 2 * ε + 2 * μ)
  have h1 : ∀ᶠ μ in 𝓝 (0 : ℝ), ∀ y ∈ Icc (0 : ℝ) (1 / 4) ×ˢ Icc (0 : ℝ) 1,
      ‖-(r μ y.1 • a (x μ y.1 y.2)) + a y.2‖ ≤ η := by
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually fun y hy => ?_
    have h2 : 1 - 2 * y.1 ≠ 0 := by linarith [hy.1.2]
    have h3 : ContinuousAt (fun z : ℝ × ℝ × ℝ => r z.1 z.2.1) (0, y) :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using h2)
    have h4 : ContinuousAt (fun z : ℝ × ℝ × ℝ => x z.1 z.2.1 z.2.2) (0, y) :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using h2)
    have h5 : ContinuousAt (fun z : ℝ × ℝ × ℝ => a (x z.1 z.2.1 z.2.2)) (0, y) :=
      ha.continuousAt.comp h4
    have h6 : ContinuousAt (fun z : ℝ × ℝ × ℝ => a z.2.2) (0, y) := by fun_prop
    have h7 : r 0 y.1 = 1 := by simp [r, h2]
    have h8 : x 0 y.1 y.2 = y.2 := by simp [x, h2]
    refine ((h3.smul h5).neg.add h6).norm.eventually_le_const ?_
    change ‖-(r 0 y.1 • a (x 0 y.1 y.2)) + a y.2‖ < η
    rwa [h7, h8, one_smul, neg_add_cancel, norm_zero]
  obtain ⟨μ₀, hμ₀, h1⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (h1.filter_mono nhdsWithin_le_nhds)
  refine ⟨μ₀, hμ₀, fun μ hμ ε hε => ?_⟩
  have hax : Continuous fun p : ℝ × ℝ => -(r μ ε • a (x μ ε (c p.1))) + a (c p.1) := by
    have h2 : Continuous (x μ ε) := by fun_prop
    exact ((ha.comp (h2.comp (hc.comp continuous_fst))).const_smul (r μ ε)).neg.add
      (ha.comp (hc.comp continuous_fst))
  refine ⟨Q + .ofNormedAddCommGroup _ hax η fun p => h1 hμ (ε, c p.1) ⟨hε, hcm _⟩,
    fun q hq => ?_, ?_⟩
  · have h2 : 0 < 1 - 2 * ε := by linarith [hε.2]
    have h3 : 0 < 1 - 2 * ε + 2 * μ := by linarith [hμ.1]
    have h4 : x μ ε q.1 ∈ Icc 0 1 := by
      have h5 := mul_nonneg h2.le hq.1.1
      have h6 := mul_le_of_le_one_right h2.le hq.1.2
      exact ⟨div_nonneg (by linarith [hμ.1]) h3.le, (div_le_one h3).2 (by linarith [hμ.1])⟩
    change -a (c q.1) + (-(r μ ε • a (x μ ε (c q.1))) + a (c q.1)) = _
    rw [hcs hq.1, neg_add_eq_sub, add_sub_cancel_right, re_discPlace, ofReal_re]
    refine Eq.trans ?_ (neg_inv_smul _ _)
    rw [inv_div]
    exact congrArg (fun s => -(r μ ε • (I • onHermitian (A s)))) (hcs h4)
  · rw [add_sub_cancel_left]
    exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ hη.le _

/-- Whole turns on the wide strip. -/
theorem isUnitaryFrame_wholeTurn {d : ℕ} (k : ℤ) {ε μ : ℝ} (hε : ε ∈ Icc (0 : ℝ) (1 / 4))
    (hμ : μ ∈ Icc (0 : ℝ) 1) :
    IsUnitaryFrame (d := d) fun s => middleTurn k (discPlace ε μ s).re := by
  have h0 : 0 < 1 - 2 * ε := by linarith [hε.2]
  have h1 : 0 < 1 - 2 * ε + 2 * μ := by linarith [hμ.1]
  have h2 (s : ℝ) : (discPlace ε μ s).re =
      (s - -μ / (1 - 2 * ε)) / ((1 - 2 * ε + 2 * μ) / (1 - 2 * ε)) := by
    rw [re_discPlace, ofReal_re]
    field_simp
    ring
  simp only [h2]
  refine isUnitaryFrame_middleTurn k (div_pos h1 h0) ?_ ?_
  · rw [neg_div, mul_neg, neg_neg, mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right h0]
    linarith [hε.2, hμ.2]
  · rw [mul_div_assoc', div_le_iff₀ h0, neg_div, sub_neg_eq_add, mul_assoc, add_mul, one_mul,
      div_mul_cancel₀ _ h0.ne']
    linarith [hε.2, hμ.2]

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y} {E : AnalyticDiagram o}
  {or : E.Orientations} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {δ ℓ : ℝ}

namespace StripSigns

/-- The potential of the label `l`. -/
private def endPotential (Ω : StripSigns E or P ν δ) (ℓ : ℝ) (l : E.Generator × ℤ) :
    ℝ → (Fin (E.genus + 1 - 1) → ℂ) →L[ℝ] (Fin (E.genus + 1 - 1) → ℂ) :=
  frameEnd (Ω.corner ℓ l.1 l.2 1) (shiftEnd l.2 (Ω.tori.angle l.1))

/-- **The potential of a generator** in frames with whole turns. -/
private theorem eq_endPotential (Ω : StripSigns E or P ν δ) (hℓ : ℓ ∈ Ioc (0 : ℝ) (1 / 2)) {ε μ : ℝ}
    (hε : ε < 1 / 2) (hμ : 0 ≤ μ) {x : E.Generator} {k : ℤ}
    {S S' : ℝ × ℝ →ᵇ EuclideanSpace ℂ (Fin (E.genus + 1 - 1)) →L[ℝ]
      EuclideanSpace ℂ (Fin (E.genus + 1 - 1))}
    (h : IsFramePotential (fun s => middleTurn k (discPlace ε μ s).re) S S') {q : ℝ × ℝ}
    (hq : q ∈ strip) (hS : S q = Ω.restPotential ℓ ε μ x q.1) :
    S' q = -(I / ((1 - 2 * ε + 2 * μ) / (1 - 2 * ε) : ℝ)) •
      onHermitian (Ω.endPotential ℓ (x, k) (discPlace ε μ q.1).re) := by
  have hΓ := Ω.isCornerFrame hℓ
  set p := (discPlace ε μ q.1).re with hp
  have h0 : 0 < 1 - 2 * ε := by linarith
  have h0' : 0 < 1 - 2 * ε + 2 * μ := by linarith
  have hpe (s : ℝ) : (discPlace ε μ s).re = ((1 - 2 * ε) * s + μ) / (1 - 2 * ε + 2 * μ) := by
    rw [re_discPlace, ofReal_re]
  have hp1 : p ∈ Icc (0 : ℝ) 1 := by
    have h5 := mul_nonneg h0.le hq.1.1
    have h6 := mul_le_of_le_one_right h0.le hq.1.2
    rw [hp, hpe]
    exact ⟨div_nonneg (by linarith) h0'.le, (div_le_one h0').2 (by linarith)⟩
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hW (k : ℤ) := hΓ.isFramePath x.2.symm k
  have hm : ContDiff ℝ ∞ (middleTurn k : ℝ → (Fin (E.genus + 1 - 1) → ℂ) →L[ℝ] _) :=
    (contDiff_endRotation _).comp contDiff_middleStep
  have h1 := mul_frameEnd (a := shiftEnd k (Ω.tori.angle x.1)) (a' := shiftEnd 0 (Ω.tori.angle x.1))
    hm.contDiffOn ((hW k).left 1 h1m).contDiffOn_limit ((hW 0).left 1 h1m).contDiffOn_limit
    (fun s hs => ((hW k).isUnit_end 1 h1m s hs).1) (fun s hs => ((hW 0).isUnit_end 1 h1m s hs).1)
    (fun s hs => by
      rw [hΓ.endRotation_mul x.2.symm k 1 hs, movedTurn_of_ge k (by norm_num), shiftEnd_zero]) hp1
  set κ : ℝ := (1 - 2 * ε + 2 * μ) / (1 - 2 * ε) with hκ
  have h2 : deriv (fun s : ℝ => (middleTurn k (discPlace ε μ s).re :
      (Fin (E.genus + 1 - 1) → ℂ) →L[ℝ] _)) q.1 = κ⁻¹ • derivWithin (middleTurn k) (Icc 0 1) p := by
    have h3 : HasDerivAt (fun s : ℝ => (discPlace ε μ s).re) κ⁻¹ q.1 := by
      simp only [hpe]
      refine ((((hasDerivAt_id q.1).const_mul (1 - 2 * ε)).add_const μ).div_const _).congr_deriv ?_
      rw [hκ, inv_div, mul_one]
    have h4 := (hm.differentiable (by simp) p)
    rw [h4.derivWithin (uniqueDiffOn_Icc one_pos p hp1)]
    exact (h4.hasDerivAt.scomp q.1 h3).deriv
  have h3 := h q.1 q.2
  have h4 : S q = -(κ⁻¹ • (I • onHermitian (Ω.endPotential ℓ (x, 0) p))) :=
    hS.trans (neg_inv_smul _ _).symm
  rw [h2, Prod.mk.eta, h4] at h3
  rw [← neg_inv_smul]
  have hu : IsUnit (middleTurn k p : (Fin (E.genus + 1 - 1) → ℂ) →L[ℝ] _) := isUnit_endRotation _ _
  have h5 : onHermitian (middleTurn k p) ∘L S' q = onHermitian (middleTurn k p) ∘L
      (-(κ⁻¹ • (I • onHermitian (Ω.endPotential ℓ (x, k) p)))) := by
    refine h3.trans ?_
    have h6 : onHermitian (middleTurn k p) ∘L onHermitian (Ω.endPotential ℓ (x, k) p) =
        onHermitian (derivWithin (middleTurn k) (Icc 0 1) p) +
          onHermitian (Ω.endPotential ℓ (x, 0) p) ∘L onHermitian (middleTurn k p) := by
      rw [← onHermitian_mul, ← onHermitian_mul, ← map_add]
      exact congrArg onHermitian h1
    rw [ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_smul,
      onHermitian_comp_smul_I (A := middleTurn k p) (commute_endRotation _ _), h6, map_smul,
      smul_add, smul_add, smul_comm I κ⁻¹, neg_add_rev]
    rfl
  have h6 := congrArg (onHermitian (Ring.inverse (middleTurn k p)) ∘L ·) h5
  simpa only [← ContinuousLinearMap.comp_assoc, ← onHermitian_mul, Ring.inverse_mul_cancel _ hu,
    onHermitian_one, ContinuousLinearMap.id_comp] using h6

private theorem continuousOn_endPotential (Ω : StripSigns E or P ν δ)
    (hℓ : ℓ ∈ Ioc (0 : ℝ) (1 / 2)) (l : E.Generator × ℤ) :
    ContinuousOn (Ω.endPotential ℓ l) (Icc 0 1) := by
  have hW := (Ω.isCornerFrame hℓ).isFramePath l.1.2.symm l.2
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hl := (hW.left 1 h1m).contDiffOn_limit
  exact ((contDiffOn_inverse hl fun s hs => (hW.isUnit_end 1 h1m s hs).1).mul
    ((hl.derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).add
      (contDiffOn_const.mul hl))).continuousOn

/-- **The static curves of generators are ends on the wide strip**, also with turns. -/
theorem exists_isWideEnd (Ω : StripSigns E or P ν δ) (hℓ : ℓ ∈ Ioc (0 : ℝ) (1 / 2)) (n : ℕ) :
    ∃ A : ℝ, ∀ η > 0, ∃ μ₀ > 0, ∀ μ ∈ Ioc 0 μ₀, ∀ ε ∈ Icc (0 : ℝ) (1 / 4),
      ∀ {M : Type} {X : VortexSurface.WideCurve M (E.genus + 1 - 1)}
        {Z : VortexSurface.StripSize (E.genus + 1 - 1)} {K κ L : ℝ} {x : E.Generator} {k : ℤ},
        0 < K → 0 ≤ κ → η ≤ L → |k| ≤ n →
        (∀ j, ∃ D, IsThinWall K Z.r Z.α Z.β D (timeSlice (X.m j) 0) (timeSlice (X.c j) 0)) →
        (∀ q ∈ strip, X.S q = Ω.restPotential ℓ ε μ x q.1) →
        Ω.IsWideEnd ℓ n (2 * K) κ Z.r L A (x, k)
          ((X.turned fun s => middleTurn k (discPlace ε μ s).re).stripTerm Z 0) := by
  have h1 (l : {l : E.Generator × ℤ // |l.2| ≤ n}) := exists_potential_of_static
    (Ω.continuousOn_endPotential hℓ l) (Ω.isSliceTerm hℓ l)
  choose Q hQ hQS using h1
  obtain ⟨A, hA⟩ := Finite.exists_le fun l => ‖Q l‖
  refine ⟨A, fun η hη => ?_⟩
  choose μ₀ hμ₀ hS using fun l => hQS l η hη
  obtain ⟨μ₁, hμ, hμ₁⟩ :=
    ((eventually_all.2 fun l => Ioc_mem_nhdsGT (hμ₀ l)).and self_mem_nhdsWithin).exists
  refine ⟨min μ₁ 1, lt_min hμ₁ one_pos, ?_⟩
  intro μ hμ' ε hε M X Z K κ L x k hK hκ hL hk hX hXS
  have hl := isUnitaryFrame_wholeTurn (d := E.genus + 1 - 1) k hε
    ⟨hμ'.1.le, hμ'.2.trans (min_le_right _ _)⟩
  obtain ⟨S, hS1, hS2⟩ :=
    hS ⟨(x, k), hk⟩ μ ⟨hμ'.1, hμ'.2.trans ((min_le_left _ _).trans (hμ _).2)⟩ ε hε
  choose D hD using hX
  choose m' c' hw using fun j => exists_isSlowWall_stripPassage (hD j) (hD j) hK Z.r_pos
    (abs_zero.trans_le hκ)
  refine ⟨hk, Q ⟨(x, k), hk⟩, hA _, hQ _, _, _, m', _, c', S, hw, hS2.trans hL, ?_⟩
  ext1 t
  have h2 : pageStripTerm Z.α Z.β S t =
      pageStripTerm Z.α Z.β (X.turned fun s => middleTurn k (discPlace ε μ s).re).S 0 :=
    pageStripTerm_congr fun s hs => (hS1 (s, t) ⟨hs, mem_univ t⟩).trans
      (Ω.eq_endPotential hℓ (by linarith [hε.2]) hμ'.1.le (X.isFramePotential_turned hl)
        (q := (s, 0)) ⟨hs, mem_univ _⟩ (hXS (s, 0) ⟨hs, mem_univ _⟩)).symm
  have h3 : (sliceTerm Z.α Z.β (wallField X.m X.c) + pageStripTerm Z.α Z.β
      (X.turned fun s => middleTurn k (discPlace ε μ s).re).S) (0 / Z.c) =
        (sliceTerm Z.α Z.β (wallField (fun j => stripPassage 0 (X.m j) (X.m j)) fun j =>
          stripPassage 0 (X.c j) (X.c j)) + pageStripTerm Z.α Z.β S) t := by
    rw [zero_div, BoundedContinuousFunction.add_apply, BoundedContinuousFunction.add_apply, h2,
      wallField_stripPassage, sliceTerm_stripPassage, AffineMap.lineMap_same_apply]
  exact h3

end StripSigns

end SeibergWitten.HeegaardPlug
