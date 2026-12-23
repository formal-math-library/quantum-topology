/-
Operators along discs whose structures are tamed in turned frames.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Framing.FamilyContinuity
import Canon.Lemmas.RefinedNotions.SignedNaturality.FormTamed.CarriedOver
import Canon.Lemmas.RefinedNotions.SignedNaturality.FormTamed.TurnedFrames

/-!
# Operators in turned frames

Along a class of discs a path of structures is read in a frame.  If turned frames make the members
tamed fields, their operators are a path of Fredholm operators.  Scaling the fields to the complex
structure deforms this path to that of the turned representatives for the complex structure, and if
nothing moves at the two ends the transported signs agree.

## Main result

* `RefinedNotions.SignedNaturality.transportSign_withFrame`: the transported signs agree.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Signs

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ : Set X} {x y : X}
  {φ : WhitneyClass Tα Tβ x y} {F : FramedTori (d := d) Tα Tβ} {r : StripRep d X} {k : ℤ}
  {R R' : ℝ}

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- Being a tamed field depends on the values on the strip only. -/
theorem isTamedField_congr {θm θp : Fin d → ℝ} {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    {Km Kp : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : IsTamedField θm θp A Km Kp)
    (he : EqOn B A strip) : IsTamedField θm θp B Km Kp :=
  ⟨h.contDiffOn.congr he, h.left.congr (T₀ := 0) fun _ hp _ => he hp,
    h.right.congr (T₀ := 0) fun _ hp _ => he hp, fun _ hp => he hp ▸ h.tamed _ hp, h.tamed_left,
    h.tamed_right⟩

/-- **The operator of a tamed field that is turned back** is Fredholm and realised. -/
theorem IsFrameTurn.realises {N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hN : IsFrameTurn (F.angle x) (shiftEnd k (F.angle y)) N R') (hrF : IsFramedRep F r x y k R)
    (hR : R ≤ R') (hr : r.IsOver φ)
    (hS : IsStatic (F.angle x) (shiftEnd k (F.angle y)) 1 r.potential)
    {B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {Km Kp : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hB : IsTamedField (F.angle x) (shiftEnd k (F.angle y)) B Km Kp)
    {A : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : EqOn A (fun p => Ring.inverse (N p) * B p * N p) strip) :
    HasUniformDerivBounds ⊤ (fun _ : Unit => A) strip ∧
    (realisation d).Realises (fieldOperator A r.potential) (TR.linOperator A r.potential) ∧
      (TR.linOperator A r.potential : StripW d →L[ℝ] StripE d).IsFredholm := by
  have hq : (withFrame r N r.potential).IsOver φ := hN.isOver hrF hR hr hr.2.2.2.1 hS
  have hG : IsGauge F (withFrame r N r.potential) x y k fun p => Ring.inverse (N p) :=
    hN.isGauge hrF
  obtain ⟨h₁, h₂⟩ := hG.hasBoundedDeriv hq
  have hinv : ∀ p ∈ strip, Ring.inverse (Ring.inverse (N p)) = N p := fun p hp =>
    Ring.inverse_inverse (hN.isUnit p hp)
  have hb : HasBoundedDeriv A strip := ((h₁.bilinear (ContinuousLinearMap.compL ℝ _ _ _)
    (hasBoundedDeriv_of_endLimits hB.contDiffOn hB.right hB.left) uniqueDiffOn_strip).bilinear
      (ContinuousLinearMap.compL ℝ _ _ _) h₂ uniqueDiffOn_strip).congr fun p hp =>
        (hA hp).trans (congrArg (_ * ·) (hinv p hp).symm)
  have hf : IsTamedField (F.angle x) (shiftEnd k (F.angle y)) (fun p =>
      Ring.inverse (Ring.inverse (N p)) * A p * Ring.inverse (N p)) Km Kp :=
    isTamedField_congr hB fun p hp => by
      have h : A p = Ring.inverse (N p) * B p * N p := hA hp
      simp only [hinv p hp, h, ← mul_assoc]
      rw [Ring.mul_inverse_cancel _ (hN.isUnit p hp), one_mul, mul_assoc,
        Ring.mul_inverse_cancel _ (hN.isUnit p hp), mul_one]
  have hP := (IsGauge.isPotential hr hrF.isGauge).hasUniformDerivBounds
  rw [gaugePotential_one] at hP
  have hF := isFredholm_of_gauge (p := 4) two_lt_four four_ne_top hq hG hb.uniform hP hf
  obtain ⟨c, hc⟩ := exists_edge_bound_of_gauge hq hG hf
  refine ⟨hb.uniform, realises_fieldOperator two_lt_four four_ne_top hb.uniform hP
    (fun p hp v => ?_) hc hF, hF⟩
  obtain ⟨β, hβ, -⟩ := hB.tamed p hp
  have h : A p = Ring.inverse (N p) * B p * N p := hA hp
  have e : ∀ w, N p (Ring.inverse (N p) w) = w :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hN.isUnit p hp))
  have e' : ∀ w, Ring.inverse (N p) (N p w) = w :=
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hN.isUnit p hp))
  have hsq : ∀ w, B p (B p w) = -w := DFunLike.congr_fun hβ.sq
  rw [h]
  show Ring.inverse (N p) (B p (N p (Ring.inverse (N p) (B p (N p v))))) = -v
  rw [e, hsq, map_neg, e']

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- Beyond its time a framed representative reads a structure in a frame at rest. -/
theorem isStill_lead (hrF : IsFramedRep F r x y k R) (hr : r.IsOver φ)
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) : IsStill (lead r J) R := by
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t t', r.map (s, t) = r.map (s, t') →
      r.frame (s, t) = r.frame (s, t') → lead r J (s, t) = lead r J (s, t') :=
    fun s hs t t' hm hf => by
      have hc : r.coframe (s, t) = r.coframe (s, t') :=
        left_inv_eq_right_inv (hr.2.1 (s, t) ⟨hs, mem_univ _⟩).2
          (hf ▸ (hr.2.1 (s, t') ⟨hs, mem_univ _⟩).1)
      simp only [lead, hm, hf, hc]
  exact fun s hs t => ⟨fun ht => key s hs _ _ ((hrF.left s hs t ht).1.trans
      (hrF.left s hs _ le_rfl).1.symm) ((hrF.left s hs t ht).2.trans
      (hrF.left s hs _ le_rfl).2.symm), fun ht => key s hs _ _ ((hrF.right s hs t ht).1.trans
      (hrF.right s hs _ le_rfl).1.symm) ((hrF.right s hs t ht).2.trans
      (hrF.right s hs _ le_rfl).2.symm)⟩

omit [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- The operator depends on the values of the leading field on the strip only. -/
theorem fieldOperator_congr {A A' : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (h : EqOn A A' strip)
    (B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) : fieldOperator A B = fieldOperator A' B := by
  funext ξ p
  by_cases hp : p ∈ strip
  · rw [fieldOperator_apply _ _ _ hp, fieldOperator_apply _ _ _ hp, h hp]
  · rw [fieldOperator_of_notMem _ _ _ hp, fieldOperator_of_notMem _ _ _ hp]

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- **The turned representative** for the complex structure. -/
theorem operator_withFrame_complexPath (hrF : IsFramedRep F r x y k R) (hr : r.IsOver φ)
    (N S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) :
    (withFrame r N S).operator (complexPath d X) =
      fieldOperator (fun p => Ring.inverse (N p) * Gauge.mulI d * N p) S :=
  (operator_eq_fieldOperator _ _).trans <| fieldOperator_congr (fun p hp => by
    rw [← lead_complexPath_eq (hr.2.1 p hp).2 (hrF.map_smul_I p hp)]
    rfl) _

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- It has the operator for a structure that the turn carries to the complex structure. -/
theorem operator_withFrame_eq (hrF : IsFramedRep F r x y k R) (hr : r.IsOver φ)
    {N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hN : ∀ p ∈ strip, IsUnit (N p))
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    (h : ∀ p ∈ strip, N p * lead r J p = Gauge.mulI d * N p) :
    (withFrame r N r.potential).operator (complexPath d X) = r.operator J := by
  rw [operator_withFrame_complexPath hrF hr, operator_eq_fieldOperator]
  refine fieldOperator_congr (fun p hp => ?_) _
  rw [mul_assoc, ← h p hp, ← mul_assoc, Ring.inverse_mul_cancel _ (hN p hp), one_mul]

/-- **Scaling to the complex structure** does not change the transported signs, if turned frames
make the structures along a disc tamed fields, and carry them to the complex structure at both
ends. -/
theorem transportSign_withFrame {L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
    {N : ℝ → ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hrF : IsFramedRep F r x y k R) (hR : R ≤ R')
    (hr : r.IsOver φ) (hS : IsStatic (F.angle x) (shiftEnd k (F.angle y)) 1 r.potential)
    (hLc : ContinuousOn L (Icc 0 1))
    (hL : ∀ τ ∈ Icc (0 : ℝ) 1, IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (L τ))
    (hNc : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => N q.1 q.2) (Icc 0 1 ×ˢ strip))
    (hN : ∀ τ ∈ Icc (0 : ℝ) 1, IsFrameTurn (F.angle x) (shiftEnd k (F.angle y)) (N τ) R' ∧
      ∃ Km Kp, IsTamedField (F.angle x) (shiftEnd k (F.angle y))
        (fun p => N τ p * lead r (L τ) p * Ring.inverse (N τ p)) Km Kp)
    (h₀ : ∀ p ∈ strip, N 0 p * lead r (L 0) p = Gauge.mulI d * N 0 p)
    (h₁ : ∀ p ∈ strip, N 1 p * lead r (L 1) p = Gauge.mulI d * N 1 p) :
    IsRealisedPath (fun τ => r.operator (L τ)) ∧ ∀ (f g : StripBorder d) (σ : ℤ),
      f.IsFraming (r.operator (L 0)) (stripSections d) (stripTargets d) (stripForms d) →
      g.IsFraming (r.operator (L 1)) (stripSections d) (stripTargets d) (stripForms d) →
      TransportSign (fun τ => r.operator (L τ)) (stripSections d) (stripTargets d) (stripForms d)
        f g σ →
      TransportSign (fun τ => (withFrame r (N τ) r.potential).operator (complexPath d X))
        (stripSections d) (stripTargets d) (stripForms d) f g σ := by
  let A (z : ℝ × ℝ) (p : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := Ring.inverse (N z.2 p) *
    Scaling.scaleToI z.1 (N z.2 p * lead r (L z.2) p * Ring.inverse (N z.2 p)) * N z.2 p
  let K := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hA : ∀ z ∈ K, HasUniformDerivBounds ⊤ (fun _ : Unit => A z) strip ∧
      (realisation d).Realises (fieldOperator (A z) r.potential)
        (TR.linOperator (A z) r.potential) ∧
      (TR.linOperator (A z) r.potential : StripW d →L[ℝ] StripE d).IsFredholm := fun z hz => by
    obtain ⟨hz₂, Km, Kp, h⟩ := hN z.2 hz.2
    exact hz₂.realises hrF hR hr hS (h.scale hz.1) fun _ _ => rfl
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hAc : ContinuousOn (fun a : (ℝ × ℝ) × (ℝ × ℝ) => A a.1 a.2) (K ×ˢ strip) := by
    have hm : MapsTo (fun a : (ℝ × ℝ) × (ℝ × ℝ) => (a.1.2, a.2)) (K ×ˢ strip)
        (Icc 0 1 ×ˢ strip) := fun a ha => ⟨ha.1.2, ha.2⟩
    have hc : ContinuousOn (fun a : (ℝ × ℝ) × (ℝ × ℝ) => (a.1.2, a.2)) (K ×ˢ strip) := by
      fun_prop
    have c₁ := hNc.comp hc hm
    have c₂ := (continuousOn_lead_family (r := fun _ => r) continuousOn_id (mapsTo_id (Icc 0 1))
      (fun _ _ => hr) (isContinuousFamily_const hr)
      (continuousOn_coefficients_of_continuousOn hLc hL)).comp hc hm
    have c₃ : ContinuousOn (fun a : (ℝ × ℝ) × (ℝ × ℝ) => Ring.inverse (N a.1.2 a.2))
        (K ×ˢ strip) := fun a ha => by
      obtain ⟨u, hu⟩ := (hN a.1.2 ha.1.2).1.isUnit a.2 ha.2
      exact ContinuousAt.comp_continuousWithinAt (g := Ring.inverse)
        (f := fun a : (ℝ × ℝ) × (ℝ × ℝ) => N a.1.2 a.2) (hu ▸ u.continuousAt_ringInverse) (c₁ a ha)
    refine (c₃.mul fun a ha => ?_).mul c₁
    obtain ⟨-, Km, Kp, h⟩ := hN a.1.2 ha.1.2
    exact (h.contDiffAt_scaleToI ha.1.1 ha.2).continuousAt.comp_continuousWithinAt
      (f := fun a : (ℝ × ℝ) × (ℝ × ℝ) => (a.1.1, N a.1.2 a.2 * lead r (L a.1.2) a.2 *
        Ring.inverse (N a.1.2 a.2)))
      ((continuous_fst.comp continuous_fst).continuousWithinAt.prodMk
        (((c₁.mul c₂).mul c₃) a ha))
  have hsup : IsSupContinuous A K := isSupContinuous_of_uniform_ends hAc fun σ ε hε =>
    ⟨R', fun z hz s hs t t' ht ht' => by
      have e₁ := (hN z.2 hz.2).1.isStill.eq hs ht ht'
      have e₂ := (isStill_lead hrF hr (L z.2)).eq hs (hR.trans ht) (hR.trans ht')
      simp only [A, e₁, e₂, sub_self, norm_zero]
      exact hε.le⟩
  have hP := (hasUniformDerivBounds_coefficients hr (hL 0 h0)).2
  have hTc : ContinuousOn (fun z => (TR.linOperator (A z) r.potential : StripW d →L[ℝ] StripE d))
      K := by
    refine continuousOn_linOperator_of_isSupContinuous
      (fun z hz => ((hA z hz).1.1 ()).continuousOn) (fun _ _ => hr.2.2.2.1.continuousOn)
      (fun z hz => ?_) hsup fun _ _ ε hε => .of_forall fun _ p _ => by simpa using hε.le
    obtain ⟨C, -, hC⟩ := (hA z hz).1.exists_norm_le
    obtain ⟨C', -, hC'⟩ := hP.exists_norm_le
    exact ⟨max C C', fun p hp => ⟨(hC () p hp).trans (le_max_left _ _),
      (hC' () p hp).trans (le_max_right _ _)⟩⟩
  -- the four edges of the square
  have hback : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ p ∈ strip, ∀ B, Ring.inverse (N τ p) *
      (N τ p * B * Ring.inverse (N τ p)) * N τ p = B := fun τ hτ p hp B => by
    have h := Ring.inverse_mul_cancel _ ((hN τ hτ).1.isUnit p hp)
    rw [← mul_assoc, ← mul_assoc, h, one_mul, mul_assoc, h, mul_one]
  have hend : ∀ τ ∈ Icc (0 : ℝ) 1, (∀ p ∈ strip, N τ p * lead r (L τ) p =
      Gauge.mulI d * N τ p) → ∀ c, fieldOperator (A (c, τ)) r.potential = r.operator (L τ) :=
    fun τ hτ h c => by
      rw [operator_eq_fieldOperator]
      refine fieldOperator_congr (fun p hp => ?_) _
      have e : N τ p * lead r (L τ) p * Ring.inverse (N τ p) = Gauge.mulI d := by
        rw [h p hp, mul_assoc, Ring.mul_inverse_cancel _ ((hN τ hτ).1.isUnit p hp), mul_one]
      have e' : Scaling.scaleToI c (Gauge.mulI d) = Gauge.mulI d := Scaling.scaleToI_mulI c
      simp only [A, e, e']
      rw [← e]
      exact hback τ hτ p hp _
  have hone : ∀ τ ∈ Icc (0 : ℝ) 1, fieldOperator (A (1, τ)) r.potential = r.operator (L τ) :=
    fun τ hτ => by
      rw [operator_eq_fieldOperator]
      refine fieldOperator_congr (fun p hp => ?_) _
      obtain ⟨-, Km, Kp, h⟩ := hN τ hτ
      obtain ⟨β, hβ, -⟩ := h.tamed p hp
      simp only [A, Scaling.scaleToI_one hβ.sq (hβ.isUnit h1).1]
      exact hback τ hτ p hp _
  have hzero : ∀ τ, fieldOperator (A (0, τ)) r.potential =
      (withFrame r (N τ) r.potential).operator (complexPath d X) := fun τ => by
    rw [operator_withFrame_complexPath hrF hr]
    refine fieldOperator_congr (fun p _ => ?_) _
    simp only [A, Scaling.scaleToI_zero]
    rfl
  have hrow : ∀ c ∈ Icc (0 : ℝ) 1, IsRealisedPath fun τ => fieldOperator (A (c, τ)) r.potential :=
    fun c hc => ⟨_, hTc.comp (f := fun τ => (c, τ)) (by fun_prop) fun τ hτ => ⟨hc, hτ⟩,
      fun τ hτ => (hA _ ⟨hc, hτ⟩).2⟩
  refine ⟨(hrow 1 h1).imp fun M hM => ⟨hM.1, fun τ hτ => by
    simpa only [hone τ hτ] using hM.2 τ hτ⟩, fun f g σ hf hg hσ => ?_⟩
  obtain ⟨σ', hσ'⟩ := (hrow 0 h0).exists_transportSign f g
  obtain rfl : σ' = σ := (realisation d).transportSign_eq_of_square
    (D := fun z => fieldOperator (A z) r.potential) (fun z hz => (hA z hz).2.1)
    (fun z hz => (hA z hz).2.2) hTc (fun c _ => by rw [hend 0 h0 h₀ c]; exact hf)
    (fun c _ => by rw [hend 1 h1 h₁ c]; exact hg) hσ'
    (transportSign_congr (fun τ hτ u _ => by rw [hone τ hτ]) hσ)
  exact transportSign_congr (fun τ _ u _ => by rw [hzero τ]) hσ'

end RefinedNotions.SignedNaturality

end
