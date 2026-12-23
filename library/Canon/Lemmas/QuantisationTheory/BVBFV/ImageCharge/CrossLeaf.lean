/-
The representatives carried across a seam, in collar coordinates.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.WedgeList
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossPullback
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.CollarForm
import Canon.Lemmas.FieldTheoryResults.BVBFV.SwapPairs

/-!
# Representatives carried across the seam

A representative of one piece goes on to the other by the propagator of that piece at a seam point.
In collar coordinates at the seam the propagator is a collar leg, on the first piece after
exchanging its points, so the representative carried across is the integral over the seam of a
polar leg and the pulled back representative, with its regularity and its limit.

## Main results

* `QuantisationTheory.BVBFV.seamReading_collarLeafA`, `seamReading_collarLeafB`: the two integrands.
* `QuantisationTheory.BVBFV.IsPolarLeg.crossLeafA_seam`, `crossLeafB_seam`: regularity and limit.
-/

open MeasureTheory Module Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open _root_.BVBFV
open FieldTheoryResults.BVBFV (transposeForm transposeForm_apply)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ}

/-- The value of a collar leg. -/
theorem collarLeg_apply {Q : PolarisedManifold n} {S : Type} [TopologicalSpace S]
    [ChartedSpace (SeamVector n) S] [IsManifold (𝓡 n) ∞ S] (η : Q.PairForm n) {j : S → Q.M}
    (hj : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j) {x₀ : Q.M} {Φ : PointVector n → PointVector n}
    {c : S} {u : PointVector n} {z : SeamVector n}
    (hu : Φ u ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target) (hz : z ∈ (extChartAt (𝓡 n) c).target) :
    collarLeg η j x₀ Φ c (u, z) =
      (show (PointVector n × PointVector n) [⋀^Fin n]→L[ℝ] ℝ from
        η ((extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ u), j ((extChartAt (𝓡 n) c).symm z))
      ).compContinuousLinearMap ((collarTangent x₀ Φ u).prodMap
        ((show SeamVector n →L[ℝ] PointVector n from
            mfderiv (𝓡 n) (𝓡∂ (n + 1)) j ((extChartAt (𝓡 n) c).symm z)).comp
          (tangentCoordChange (𝓡 n) c ((extChartAt (𝓡 n) c).symm z)
            ((extChartAt (𝓡 n) c).symm z)))) := by
  have hx := (extChartAt (𝓡∂ (n + 1)) x₀).map_target hu
  have hs := (extChartAt (𝓡 n) c).map_target hz
  rw [collarLeg, collarTangent, Manifold.formInChartB,
    show (extChartAt ((𝓡∂ (n + 1)).prod (𝓡 n)) (x₀, c)).symm (Φ u, z) =
      ((extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ u), (extChartAt (𝓡 n) c).symm z) by
      rw [extChartAt_prod]; rfl]
  generalize (extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ u) = x at hx ⊢
  generalize (extChartAt (𝓡 n) c).symm z = s at hs ⊢
  refine ContinuousAlternatingMap.ext fun v => (Manifold.pullback_apply _ _ _ _).trans ?_
  have hv : ∀ w : PointVector n × SeamVector n,
      mfderiv ((𝓡∂ (n + 1)).prod (𝓡 n)) ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))
          (Prod.map id j : Q.M × S → Q.M × Q.M) (x, s)
          (tangentCoordChange ((𝓡∂ (n + 1)).prod (𝓡 n)) (x₀, c) (x, s) (x, s)
            ((fderiv ℝ Φ u).prodMap (ContinuousLinearMap.id ℝ (SeamVector n)) w)) =
        (((tangentCoordChange (𝓡∂ (n + 1)) x₀ x x).comp (fderiv ℝ Φ u)).prodMap
          ((show SeamVector n →L[ℝ] PointVector n from mfderiv (𝓡 n) (𝓡∂ (n + 1)) j s).comp
            (tangentCoordChange (𝓡 n) c s s))) w := fun w => by
    rw [tangentCoordChange_prod (I := 𝓡∂ (n + 1)) (J := 𝓡 n) (p := (x₀, c)) (q := (x, s))
      (z := (x, s)) ⟨hx, mem_extChartAt_source x⟩ ⟨hs, mem_extChartAt_source s⟩,
      mfderiv_prodMap (p := (x, s)) mdifferentiableAt_id (hj.mdifferentiableAt (by simp)),
      mfderiv_id]
    rfl
  exact congrArg (η (x, j s)) (funext fun i => hv (v i))

variable {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)

/-- **The integrand from the first piece to the second** in collar coordinates. -/
theorem seamReading_collarLeafA (r : c₁.gaugeData.Res) {x₀ : P₂.M}
    {Φ : PointVector n → PointVector n} {u : PointVector n}
    (hu : Φ u ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target) {c : G.S} {z : SeamVector n}
    (hz : z ∈ (extChartAt (𝓡 n) c).target) :
    seamReading (c₁.gaugeData.deg r)
        (fun s => (crossLeafA G c₁ c₂ r ((extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ u)) s).map
          (·.comp ((collarTangent x₀ Φ u).prodMap (ContinuousLinearMap.id ℝ (SeamVector n))))) c z =
      wedgeForm (c₁.gaugeData.deg r + n)
        [(⟨n, collarLeg c₂.gaugeData.eta (seamPointSnd G) x₀ Φ c (u, z)⟩ :
            HomForm (PointVector n × SeamVector n)),
          ⟨c₁.gaugeData.deg r, (Manifold.formInChartB (𝓡 n) c
            (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (seamPointFst G) (c₁.gaugeData.chi r))
              z).compContinuousLinearMap
            (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n))⟩] := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [seamReading, ContinuousAlternatingMap.compContinuousLinearMap_apply, wedgeForm_apply,
    wedgeForm_apply, ← wedgeValue_map_comp, List.map_map]
  refine congrArg (fun l => wedgeValue l v) ?_
  simp only [crossLeafA, List.map_cons, List.map_nil, Function.comp_apply, HomForm.comp,
    propagatorAt, representativeAt, formInChartB_representative G,
    collarLeg_apply c₂.gaugeData.eta (contMDiff_seamPointSnd G) hu hz]
  rfl

/-- **The integrand from the second piece to the first** in collar coordinates. -/
theorem seamReading_collarLeafB (r : c₂.gaugeData.Res) {y₀ : P₁.M}
    {Φ : PointVector n → PointVector n} {u : PointVector n}
    (hu : Φ u ∈ (extChartAt (𝓡∂ (n + 1)) y₀).target) {c : G.S} {z : SeamVector n}
    (hz : z ∈ (extChartAt (𝓡 n) c).target) :
    seamReading (n + 1 - c₂.gaugeData.deg r)
        (fun s => (crossLeafB G c₁ c₂ r ((extChartAt (𝓡∂ (n + 1)) y₀).symm (Φ u)) s).map
          (·.comp ((collarTangent y₀ Φ u).prodMap (ContinuousLinearMap.id ℝ (SeamVector n))))) c z =
      wedgeForm (n + 1 - c₂.gaugeData.deg r + n)
        [(⟨n, collarLeg (transposeForm c₁.gaugeData.eta) (seamPointFst G) y₀ Φ c (u, z)⟩ :
            HomForm (PointVector n × SeamVector n)),
          ⟨n + 1 - c₂.gaugeData.deg r,
            (((-1 : ℝ) ^ ((n + 1 - c₂.gaugeData.deg r) * n)) • Manifold.formInChartB (𝓡 n) c
              (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (seamPointSnd G) (c₂.gaugeData.chiDual r))
                z).compContinuousLinearMap
            (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n))⟩] := by
  refine ContinuousAlternatingMap.ext fun v => ?_
  have hsm : ∀ {p : ℕ} (a : ℝ) (β : SeamVector n [⋀^Fin p]→L[ℝ] ℝ),
      (a • β).compContinuousLinearMap (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n)) =
        a • β.compContinuousLinearMap (ContinuousLinearMap.snd ℝ (PointVector n) (SeamVector n)) :=
    fun a β => ContinuousAlternatingMap.ext fun _ => rfl
  rw [seamReading, ContinuousAlternatingMap.compContinuousLinearMap_apply, wedgeForm_apply,
    wedgeForm_apply, ← wedgeValue_map_comp, List.map_map, hsm]
  simp only [crossLeafB, List.map_cons, List.map_nil, Function.comp_apply, HomForm.comp,
    propagatorAt, representativeAt, formInChartB_representative G,
    collarLeg_apply (transposeForm c₁.gaugeData.eta) (contMDiff_seamPointFst G) hu hz]
  rw [wedgeValue_swap]
  refine Eq.trans ?_ (wedgeValue_smul [_] [] _ _ v).symm
  refine congrArg₂ (· * ·) rfl (congrArg (fun l => wedgeValue l v) ?_)
  refine congrArg₂ List.cons ?_ rfl
  refine congrArg (Sigma.mk n) (ContinuousAlternatingMap.ext fun w => ?_)
  exact (transposeForm_apply c₁.gaugeData.eta
    ((extChartAt (𝓡∂ (n + 1)) y₀).symm (Φ u), seamPointFst G ((extChartAt (𝓡 n) c).symm z))
    fun i => ((collarTangent y₀ Φ u).prodMap
      ((seamTangentFst G ((extChartAt (𝓡 n) c).symm z)).comp
        (tangentCoordChange (𝓡 n) c ((extChartAt (𝓡 n) c).symm z)
          ((extChartAt (𝓡 n) c).symm z)))) (w i)).symm

variable {s₀ : G.S} {Φ : PointVector n → PointVector n} {W : Set (SeamVector n)}
  {T : Set (PointVector n)} {κ : PointVector n → ℝ}
  {A : PolarArgument n (SeamVector n) → (PointVector n × SeamVector n) [⋀^Fin n]→L[ℝ] ℝ}

/-- **A representative of the first piece carried to the second, at the seam.** -/
theorem IsPolarLeg.crossLeafA_seam (r : c₁.gaugeData.Res)
    (hL : IsPolarLeg s₀ id W T
      (collarLeg c₂.gaugeData.eta (seamPointSnd G) (seamPointSnd G s₀) Φ) A)
    (hT : ∀ u ∈ T, 0 < u 0 → Φ u ∈ (extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)).target ∧
      (extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)).symm (Φ u) ∉ range (seamPointSnd G))
    (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ) (hκT : tsupport κ ⊆ T) :
    ContDiffOn ℝ ∞ (collarForm κ (seamPointSnd G s₀) Φ fun x =>
        seamFibre G.seamOrientation (c₁.gaugeData.deg r) (crossLeafA G c₁ c₂ r x))
        (univ ×ˢ univ.pi fun _ => Ioi 0) ∧
      (∀ {δ : ℝ} {m : ℕ}, 0 < δ → ∀ v, HasOrder univ m (fun _ => δ) fun z =>
        collarForm κ (seamPointSnd G s₀) Φ (fun x =>
          seamFibre G.seamOrientation (c₁.gaugeData.deg r) (crossLeafA G c₁ c₂ r x)) z v) ∧
      ∀ v : Fin (c₁.gaugeData.deg r) → SeamVector n,
        (∀ {δ : ℝ} {m : ℕ}, 0 < δ → HasOrder univ m (fun _ => δ) (heightDeriv fun z =>
          collarForm κ (seamPointSnd G s₀) Φ (fun x =>
            seamFibre G.seamOrientation (c₁.gaugeData.deg r) (crossLeafA G c₁ c₂ r x)) z
              fun i => (v i, 0))) ∧
        ∀ a, Tendsto (fun t => collarForm κ (seamPointSnd G s₀) Φ (fun x =>
            seamFibre G.seamOrientation (c₁.gaugeData.deg r) (crossLeafA G c₁ c₂ r x))
              (a, fun _ => t) fun i => (v i, 0)) (𝓝[>] 0)
          (𝓝 (κ (seamInclusion a) * (seamParameterSign G.seamOrientation s₀ id a *
            ((-1) ^ (n * c₁.gaugeData.deg r) *
              ((∫ b : EuclideanSpace ℝ (Fin n), (‖polarPoint 1 b‖ ^ n)⁻¹ *
                  A (a, 0, ‖polarPoint 1 b‖⁻¹ • polarPoint 1 b)
                    fun i => ((0 : PointVector n), EuclideanSpace.single i (1 : ℝ))) *
                Manifold.formInChartB (𝓡 n) s₀ (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1))
                  (seamPointFst G) (c₁.gaugeData.chi r)) a v))))) :=
  hL.collarForm_seam (B := fun c => Manifold.formInChartB (𝓡 n) c
      (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (seamPointFst G) (c₁.gaugeData.chi r)))
    (fun c => ((gf₁.repA _ (c₁.basisA r.1 r.2)).1.2.1.pullback (contMDiff_seamPointFst G)) c |>.mono
      subset_rfl)
    hκ hκc hκT (fun u hu hu0 _ _ hz => seamReading_collarLeafA G c₁ c₂ r (hT u hu hu0).1 hz)
    fun u hu hu0 => (seamFibre_crossLeafA_comp G c₁ c₂ r (hT u hu hu0).2 _).symm

/-- **A representative of the second piece carried to the first, at the seam.** -/
theorem IsPolarLeg.crossLeafB_seam (r : c₂.gaugeData.Res)
    (hL : IsPolarLeg s₀ id W T
      (collarLeg (transposeForm c₁.gaugeData.eta) (seamPointFst G) (seamPointFst G s₀) Φ) A)
    (hT : ∀ u ∈ T, 0 < u 0 → Φ u ∈ (extChartAt (𝓡∂ (n + 1)) (seamPointFst G s₀)).target ∧
      (extChartAt (𝓡∂ (n + 1)) (seamPointFst G s₀)).symm (Φ u) ∉ range (seamPointFst G))
    (hκ : ContDiff ℝ ∞ κ) (hκc : HasCompactSupport κ) (hκT : tsupport κ ⊆ T) :
    ContDiffOn ℝ ∞ (collarForm κ (seamPointFst G s₀) Φ fun y =>
        seamFibre G.seamOrientation (n + 1 - c₂.gaugeData.deg r) (crossLeafB G c₁ c₂ r y))
        (univ ×ˢ univ.pi fun _ => Ioi 0) ∧
      (∀ {δ : ℝ} {m : ℕ}, 0 < δ → ∀ v, HasOrder univ m (fun _ => δ) fun z =>
        collarForm κ (seamPointFst G s₀) Φ (fun y =>
          seamFibre G.seamOrientation (n + 1 - c₂.gaugeData.deg r) (crossLeafB G c₁ c₂ r y)) z v) ∧
      ∀ v : Fin (n + 1 - c₂.gaugeData.deg r) → SeamVector n,
        (∀ {δ : ℝ} {m : ℕ}, 0 < δ → HasOrder univ m (fun _ => δ) (heightDeriv fun z =>
          collarForm κ (seamPointFst G s₀) Φ (fun y =>
            seamFibre G.seamOrientation (n + 1 - c₂.gaugeData.deg r) (crossLeafB G c₁ c₂ r y)) z
              fun i => (v i, 0))) ∧
        ∀ a, Tendsto (fun t => collarForm κ (seamPointFst G s₀) Φ (fun y =>
            seamFibre G.seamOrientation (n + 1 - c₂.gaugeData.deg r) (crossLeafB G c₁ c₂ r y))
              (a, fun _ => t) fun i => (v i, 0)) (𝓝[>] 0)
          (𝓝 (κ (seamInclusion a) * (seamParameterSign G.seamOrientation s₀ id a *
            ((∫ b : EuclideanSpace ℝ (Fin n), (‖polarPoint 1 b‖ ^ n)⁻¹ *
                A (a, 0, ‖polarPoint 1 b‖⁻¹ • polarPoint 1 b)
                  fun i => ((0 : PointVector n), EuclideanSpace.single i (1 : ℝ))) *
              Manifold.formInChartB (𝓡 n) s₀ (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1))
                (seamPointSnd G) (c₂.gaugeData.chiDual r)) a v)))) := by
  obtain ⟨h1, h2, h3⟩ := hL.collarForm_seam (oS := G.seamOrientation) (x₀ := seamPointFst G s₀)
    (Φ := Φ) (χ := fun y =>
      seamFibre G.seamOrientation (n + 1 - c₂.gaugeData.deg r) (crossLeafB G c₁ c₂ r y))
    (B := fun c z => ((-1 : ℝ) ^ ((n + 1 - c₂.gaugeData.deg r) * n)) •
      Manifold.formInChartB (𝓡 n) c
        (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (seamPointSnd G) (c₂.gaugeData.chiDual r)) z)
    (fun c => (((gf₂.repB _ (c₂.basisB r.1 r.2)).1.2.1.pullback
      (contMDiff_seamPointSnd G)) c).const_smul _)
    hκ hκc hκT (fun u hu hu0 _ _ hz => seamReading_collarLeafB G c₁ c₂ r (hT u hu hu0).1 hz)
    fun u hu hu0 => (seamFibre_crossLeafB_comp G c₁ c₂ r (hT u hu hu0).2 _).symm
  refine ⟨h1, h2, fun v => ⟨(h3 v).1, fun a => ?_⟩⟩
  convert (h3 v).2 a using 2
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
  generalize (∫ b : EuclideanSpace ℝ (Fin n), _ : ℝ) = I₀
  have hsq : ((-1 : ℝ) ^ (n * (n + 1 - c₂.gaugeData.deg r))) *
      (-1 : ℝ) ^ ((n + 1 - c₂.gaugeData.deg r) * n) = 1 := by
    rw [mul_comm (n + 1 - c₂.gaugeData.deg r), ← mul_pow]; simp
  linear_combination (norm := ring_nf) (-(κ (seamInclusion a) *
    seamParameterSign G.seamOrientation s₀ id a * I₀ * Manifold.formInChartB (𝓡 n) s₀
      (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (seamPointSnd G) (c₂.gaugeData.chiDual r)) a v)) * hsq

end QuantisationTheory.BVBFV

end
