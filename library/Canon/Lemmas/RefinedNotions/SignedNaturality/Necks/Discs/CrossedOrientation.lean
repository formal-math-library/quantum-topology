/-
Orientations of two representatives whose operators differ by a crossing at any angle.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.AngledSigns
import Canon.Lemmas.FloerApplications.Signs.Stabilisation.BlockOrientation
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.SystemSigns

/-!
# Orientations and crossings

Let the operators of a representative in dimension `d + 1` along a family of paths be those of a
representative in dimension `d` along the scaled paths, with a crossing at one angle added, and let
their frames match those of framed tori in the same way.  Then the lifted borders have the signs of
the borders for the restricted system.  Another normalised system of signs changes these signs by
signs of the two ends.

## Main results

* `RefinedNotions.SignedNecks.orientationSign_liftBorder`: the orientation of a lifted border.
* `RefinedNotions.SignedNecks.IsSystemSign.orientationSign_eq`: another system of signs.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs
open Supplements.ContactIndependence (withAngle angleSigns anglePotential isGeneric_withAngle
  shiftEnd_withAngle endRotation_withAngle isPotential_angle isModelFraming_liftBorder_angle
  isModelSign_angleSigns)

noncomputable section

namespace RefinedNotions.SignedNecks

variable {d : ℕ} {ϑ : ℝ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X} {x y : X}
  {φ : WhitneyClass Tα Tβ x y} {F : FramedTori (d := d) Tα Tβ} {r : StripRep d X}

/-- **Another system of signs** changes the orientation of a border by signs of its two ends. -/
theorem IsSystemSign.orientationSign_eq {s s₁ : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
    {μ : (Fin d → ℝ) → ℤˣ} (h : IsSystemSign s s₁ μ) (hs : IsModelSigns s) (hs₁ : IsModelSigns s₁)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally)
    (hr : r.IsOver φ) (b : StripBorder d) :
    orientationSign s₁ F x y J r b =
      μ (F.angle x) * μ (F.angle y) * orientationSign s F x y J r b := by
  obtain ⟨k, G, hG, -⟩ := exists_gauge hF hr
  obtain ⟨f, hf⟩ := hJ.complex.exists_framing hF hr
  obtain ⟨σ, hσ⟩ := exists_transportSign_scaling hJ hF hr f b
  obtain ⟨ha, hb⟩ := isGeneric_ends (F := F) hr k
  have h0 := (isGeneric_ends (F := F) hr 0).2
  rw [shiftEnd_zero] at h0
  rw [Orientation.orientationSign_eq hJ hF hr hs₁ hG hf hσ,
    Orientation.orientationSign_eq hJ hF hr hs hG hf hσ, gaugeSign, gaugeSign, h.2 _ _ ha hb _ _
      (hG.isPotential hr) (hG.isModelFraming hJ.complex hF hr hf), h.1 k _ h0]
  ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (Fin (d + 1) → ℂ) Y]
  [IsManifold 𝓘(ℝ, Fin (d + 1) → ℂ) ∞ Y] [IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω Y]
  {Tα' Tβ' : Set Y} {x' y' : Y} {φ' : WhitneyClass Tα' Tβ' x' y'}
  {F' : FramedTori (d := d + 1) Tα' Tβ'} {r' : StripRep (d + 1) Y}

omit [IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω Y] in
/-- A gauge with the crossing added has at an end the limit of a gauge. -/
theorem convergesAtEnd_crossedGauge (hr : r.IsOver φ)
    (hr' : r'.IsOver φ') {k : ℤ} {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hG : IsGauge F r x y k G) {z : X} {z' : Y} {σ : ℤˣ} (he : r.HasEnd z σ)
    (he' : r'.HasEnd z' σ) {B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {B' : (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ)} {θ : Fin d → ℝ}
    (hend : ∀ l l', EndLimit (r.frameInChart z) l σ → EndLimit (r'.frameInChart z') l' σ →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ L M, l s * L = B * M →
        l' s * blockMap (lastSplitting d) L 1 =
          B' * blockMap (lastSplitting d) M (TR.endRotation (fun _ => ϑ) s))
    (hlim : ConvergesAtEnd (fun p => (r.frameInChart z p).comp (G p))
      (fun s => B.comp (TR.endRotation θ s)) σ) :
    ConvergesAtEnd (fun p => (r'.frameInChart z' p).comp (blockMap (lastSplitting d) (G p) 1))
      (fun s => B'.comp (TR.endRotation (withAngle ϑ θ) s)) σ := by
  obtain ⟨R, l, -, -, -, hl, -⟩ := exists_rep_end hr he
  obtain ⟨R', l', -, -, -, hl', -⟩ := exists_rep_end hr' he'
  obtain ⟨l₀, -, -, -, hm, -⟩ := hG.exists_endLimit hr he
    (H := fun s => B * TR.endRotation θ s) (contDiffOn_const.clm_comp (contDiffOn_rotation _)) hlim
  have heq := eqOn_of_endLimit (hl.mul hm)
    (hG.endLimit_frameInChart_mul hr he (contDiffOn_const.clm_comp (contDiffOn_rotation θ)) hlim)
  refine ((hl'.mul (hm.comp_contDiff (contDiff_blockMap (lastSplitting d) 1))).congr_limit
    (m := fun s => B' * TR.endRotation (withAngle ϑ θ) s) fun s hs => ?_).convergesAtEnd
  beta_reduce
  rw [endRotation_withAngle, hend l l' hl hl' s hs _ _ (heq hs)]

variable {sgn : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) → SignFunction (d + 1)}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {J' : EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) Y}
  {P : ℝ → EndomorphismPath 𝓘(ℝ, Fin (d + 1) → ℂ) Y} {θ : ℝ → ℝ} {b : StripBorder d}

/-- **A lifted border is oriented by the restricted system.** -/
theorem orientationSign_liftBorder (hd : 0 < d) (hϑ : IsGeneric fun _ : Fin 1 => ϑ)
    (hs : IsModelSigns sgn)
    (hJ : IsTamedPath Tα Tβ J) (hF : F.ExtendsLocally) (hr : r.IsOver φ)
    (hJ' : IsTamedPath Tα' Tβ' J') (hF' : F'.ExtendsLocally) (hr' : r'.IsOver φ')
    (hP : ∀ τ ∈ Icc (0 : ℝ) 1, IsTamedPath Tα' Tβ' (P τ)) (hPc : ContinuousOn P (Icc 0 1))
    (hP1 : P 1 = Scaling.scaledPath (fun _ _ => 1) J')
    (hθ : ContDiff ℝ ∞ θ) (hθm : ∀ τ, θ τ ∈ Icc (0 : ℝ) 1) (hθ0 : θ 0 = 0) (hθ1 : θ 1 = 1)
    (hlead : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ HeegaardFloer.strip, lead r' (P τ) p =
      blockMap (lastSplitting d) (lead r (Scaling.scaledPath (fun _ _ => θ τ) J) p)
        (Gauge.mulI 1))
    (hpot : ∀ p ∈ HeegaardFloer.strip,
      r'.potential p = blockMap (lastSplitting d) (r.potential p) (diagI fun _ => ϑ))
    (hlate : ∃ T : ℝ, ∀ p ∈ HeegaardFloer.strip, (p.1 = 0 ∨ p.1 = 1 ∨ T < |p.2|) →
      GLUB.flatPath (P 0) p.1 (r'.map p) = Gauge.mulI (d + 1))
    (hx : F'.angle x' = withAngle ϑ (F.angle x)) (hy : F'.angle y' = withAngle ϑ (F.angle y))
    (hedge0 : ∀ (t : ℝ) (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      (∀ v, r.frame (0, t) (L v) = F.frameβ (r.map (0, t)) v) →
        ∀ w, r'.frame (0, t) (blockMap (lastSplitting d) L 1 w) = F'.frameβ (r'.map (0, t)) w)
    (hedge1 : ∀ (t : ℝ) (L : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      (∀ v, r.frame (1, t) (L v) = F.frameα (r.map (1, t)) v) →
        ∀ w, r'.frame (1, t) (blockMap (lastSplitting d) L 1 w) = F'.frameα (r'.map (1, t)) w)
    (hleft : ∀ l l', EndLimit (r.frameInChart x) l (-1) →
      EndLimit (r'.frameInChart x') l' (-1) → ∀ s ∈ Icc (0 : ℝ) 1, ∀ L M,
        l s * L = (F.frameβ x).restrictScalars ℝ * M →
          l' s * blockMap (lastSplitting d) L 1 = (F'.frameβ x').restrictScalars ℝ *
            blockMap (lastSplitting d) M (TR.endRotation (fun _ => ϑ) s))
    (hright : ∀ l l', EndLimit (r.frameInChart y) l 1 →
      EndLimit (r'.frameInChart y') l' 1 → ∀ s ∈ Icc (0 : ℝ) 1, ∀ L M,
        l s * L = (F.frameβ y).restrictScalars ℝ * M →
          l' s * blockMap (lastSplitting d) L 1 = (F'.frameβ y').restrictScalars ℝ *
            blockMap (lastSplitting d) M (TR.endRotation (fun _ => ϑ) s))
    (hb : b.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    orientationSign sgn F' x' y' J' r' (liftBorder (lastSplitting d) b) =
      orientationSign (angleSigns ϑ sgn) F x y J r b := by
  set e := lastSplitting d
  have hI := hJ.complex
  have hsX : IsModelSigns (angleSigns (d := d) ϑ sgn) := fun a b ha hb =>
    isModelSign_angleSigns hϑ hs ha hb
  obtain ⟨k, G, hG, -⟩ := exists_gauge hF hr
  obtain ⟨f, hf⟩ := hI.exists_framing hF hr
  set Jt : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X := fun τ =>
    Scaling.scaledPath (fun _ _ => θ τ) J with hJt
  have hJt0 : Jt 0 = complexPath d X := by rw [hJt]; simp only [hθ0, scaledPath_zero]
  have hJt1 : r.operator (Jt 1) = r.operator J := by
    rw [hJt]
    simp only [hθ1]
    exact hJ.scalingOperator_one r
  have hJr : ∀ τ ∈ Icc (0 : ℝ) 1, IsTamedPath Tα Tβ (Jt τ) ∧ r.IsOver φ :=
    fun τ _ => ⟨hJ.scaled (hθm τ), hr⟩
  have hc := isContinuousFamily_const hr
  have hJc : ContinuousOn Jt (Icc 0 1) := (continuous_scaledPath hJ hθ hθm).continuousOn
  obtain ⟨σ, hσ⟩ := exists_transportSign_of_tamed hF hJr hJc hc f b
  have hf0 : f.IsFraming (r.operator (Jt 0)) (stripSections d) (stripTargets d) (stripForms d) := by
    rwa [hJt0]
  have hb1 : b.IsFraming (r.operator (Jt 1)) (stripSections d) (stripTargets d) (stripForms d) := by
    rwa [hJt1]
  have hX := orientationSign_transport (x := x) (y := y) hF hsX (J := Jt) (r := fun _ => r) hJr hJc
    hc (fun _ _ _ _ _ _ _ h₀ h₁ hf hg hs' =>
      gaugeSign_transport hI hF hsX (fun _ _ => hr) hc h₀ h₁ hf hg hs') hf0 hb1 hσ
  have hleadop : ∀ τ, r.operator (Jt τ) = fieldOperator (lead r (Jt τ)) r.potential := fun τ =>
    operator_eq_fieldOperator r _
  have hσ' : TransportSign (fun τ => fieldOperator (lead r (Jt τ)) r.potential) (stripSections d)
      (stripTargets d) (stripForms d) f b σ :=
    transportSign_congr (fun τ _ u _ => by rw [hleadop]) hσ
  have hY0 := transportSign_liftBorder e hϑ (A := fun τ => lead r (Jt τ))
    (B := fun _ => r.potential) (A' := fun τ => lead r' (P τ)) (B' := fun _ => r'.potential)
    hlead (fun _ _ p hp => hpot p hp) (by rwa [← hleadop]) (by rwa [← hleadop]) hσ'
  have hσY : TransportSign (fun τ => r'.operator (P τ)) (stripSections (d + 1))
      (stripTargets (d + 1)) (stripForms (d + 1)) (liftBorder e f) (liftBorder e b) σ :=
    transportSign_congr (fun τ _ u _ => by rw [operator_eq_fieldOperator r' (P τ)]) hY0
  have hlift : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ g : StripBorder d,
      g.IsFraming (r.operator (Jt τ)) (stripSections d) (stripTargets d) (stripForms d) →
      (liftBorder e g).IsFraming (r'.operator (P τ)) (stripSections (d + 1)) (stripTargets (d + 1))
        (stripForms (d + 1)) := fun τ hτ g hg => by
    rw [operator_eq_fieldOperator r' (P τ)]
    exact isFraming_liftBorder e hϑ (hlead τ hτ) hpot (by rwa [← hleadop])
  have hI' := (hP 0 (left_mem_Icc.2 zero_le_one)).complex
  have hc' := isContinuousFamily_const hr'
  have hY := orientationSign_transport (x := x') (y := y') hF' hs (J := P) (r := fun _ => r')
    (fun τ hτ => ⟨hP τ hτ, hr'⟩) hPc hc'
    (fun _ _ _ _ _ _ _ h₀ h₁ hf hg hs' =>
      gaugeSign_transport hI' hF' hs (fun _ _ => hr') hc' h₀ h₁ hf hg hs')
    (hlift 0 (left_mem_Icc.2 zero_le_one) f hf0) (hlift 1 (right_mem_Icc.2 zero_le_one) b hb1) hσY
  -- the orientations at the start, in a gauge
  set G' : ℝ × ℝ → (Fin (d + 1) → ℂ) →L[ℝ] (Fin (d + 1) → ℂ) := fun q => blockMap e (G q) 1
  have hG₀ : IsStructureGauge F r (complexPath d X) x y k G :=
    { contDiffOn := hG.contDiffOn
      bijective := hG.bijective
      intertwines := fun p hp => ContinuousLinearMap.ext fun v => by
        show r.coframe p (Complex.I • r.frame p (G p v)) = G p (Complex.I • v)
        rw [← hG.map_smul_I p hp v]
        exact DFunLike.congr_fun (hr.2.1 p hp).2 _
      exists_time := ⟨0, fun _ _ _ => rfl⟩
      edge_zero := hG.edge_zero
      edge_one := hG.edge_one
      left := hG.left
      right := hG.right }
  have hG' : IsStructureGauge F' r' (P 0) x' y' k G' :=
    { contDiffOn := (contDiff_blockMap e 1).comp_contDiffOn hG.contDiffOn
      bijective := fun p hp => ContinuousLinearMap.isUnit_iff_bijective.1
        (inverse_blockMap e (hG.isUnit hp)).1
      intertwines := fun p hp => by
        show lead r' (P 0) p * blockMap e (G p) 1 = blockMap e (G p) 1 * Gauge.mulI (d + 1)
        rw [hlead 0 (left_mem_Icc.2 zero_le_one) p hp, ← blockMap_mulI e, blockMap_mul,
          blockMap_mul, mul_one, one_mul, show lead r (Jt 0) p * G p = G p * Gauge.mulI d by
            rw [hJt0]; exact hG₀.intertwines p hp]
      exists_time := hlate
      edge_zero := fun t w => hedge0 t _ (hG.edge_zero t) w
      edge_one := fun t w => hedge1 t _ (hG.edge_one t) w
      left := by
        rw [hx]
        exact convergesAtEnd_crossedGauge hr hr' hG hr.2.2.2.2.2.1 hr'.2.2.2.2.2.1 hleft hG.left
      right := by
        rw [hy, shiftEnd_withAngle hd]
        exact convergesAtEnd_crossedGauge hr hr' hG hr.2.2.2.2.2.2 hr'.2.2.2.2.2.2 hright hG.right }
  obtain ⟨ha, hb'⟩ := isGeneric_ends (F := F) hr k
  have hS := hG.isPotential hr
  have hM := hG.isModelFraming hI hF hr hf
  have h0 : orientationSign sgn F' x' y' (P 0) r' (liftBorder e f) =
      orientationSign (angleSigns ϑ sgn) F x y (complexPath d X) r f := by
    rw [orientationSign_eq_of_structureGauge (hP 0 (left_mem_Icc.2 zero_le_one)) hr' hG' hF' hs
        (hlift 0 (left_mem_Icc.2 zero_le_one) f hf0),
      orientationSign_eq_of_structureGauge hI hr hG₀ hF hsX hf,
      (hsX _ _ ha hb').congr ha hb' hS (hG.gaugedPotential_eq hr) hM, hx, hy,
      shiftEnd_withAngle hd,
      changeBorder_congr (f := liftBorder e f) (G := G') (G' := G')
        (H := fun q => blockMap e (Ring.inverse (G q)) 1) (H' := fun q => Ring.inverse (G' q))
        (hlift 0 (left_mem_Icc.2 zero_le_one) f hf0).1
        (hlift 0 (left_mem_Icc.2 zero_le_one) f hf0).2.1 (fun _ _ => rfl)
        (fun q hq => (inverse_blockMap e (hG.isUnit hq)).2),
      ← liftBorder_changeBorder]
    exact (hs _ _ (isGeneric_withAngle hϑ ha) (isGeneric_withAngle hϑ hb')).congr
      (isGeneric_withAngle hϑ ha) (isGeneric_withAngle hϑ hb') (isPotential_angle hS)
      (fun q hq => (gaugedPotential_blockMap e hq hG.contDiffOn (hG.isUnit hq) (hpot q hq)).trans
        (congrArg (blockMap e · _) (hG.gaugedPotential_eq hr hq)))
      (isModelFraming_liftBorder_angle hϑ hM)
  rw [hP1, orientationSign_scaledPath_one hJ'] at hY
  have hX1 : orientationSign (angleSigns ϑ sgn) F x y (Jt 1) r b =
      orientationSign (angleSigns ϑ sgn) F x y J r b := by
    rw [hJt]
    simp only [hθ1]
    exact orientationSign_scaledPath_one hJ F _ r b
  rw [hY, h0, ← hX1, hX, hJt0]

end RefinedNotions.SignedNecks

end
