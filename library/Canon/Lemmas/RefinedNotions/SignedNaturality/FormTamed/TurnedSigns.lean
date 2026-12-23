/-
Signs of discs that a diffeomorphism carries, in turned frames.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.FormTamed.TurnedOperators
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.SignedLinks

/-!
# Signs of carried discs

A diffeomorphism that is isotopic to the identity relative to two tori keeps the classes of discs.
If it is the identity near the tori, and a turn of the frames that is one on the edges and at the
ends carries the pulled back structure to the complex structure, then the carried representative has
the sign of the turned one.

## Main results

* `RefinedNotions.SignedNaturality.classImage_eq_self`: the classes of discs are kept.
* `RefinedNotions.SignedNaturality.orientationSign_pushRep`: the signs agree.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer HeegaardFloer.ModuliTransport HeegaardFloer.Conjugation
open FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs FarFloer.Sutured
open FurtherProofs.ContactClass

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}
  {Ψ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X}

/-- **Classes of discs are kept** by a diffeomorphism that is isotopic to the identity relative to
the tori. -/
theorem classImage_eq_self (hΨ : IsIsotopicRel (Tα ∪ Tβ) Ψ) (hα : Ψ '' Tα = Tα)
    (hβ : Ψ '' Tβ = Tβ) (hx : Ψ x = x) (hy : Ψ y = y) (φ : WhitneyClass Tα Tβ x y) :
    classImage hα hβ hx hy φ = φ := by
  obtain ⟨G, hG, hT, h0, h1⟩ := hΨ
  induction φ using Quot.ind with | mk u => ?_
  obtain ⟨u, hu⟩ := u
  have hfix : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      G τ (u z) = u z := fun τ hτ z hz => (hT τ hτ).2 _ <| (le_total 0 (z : ℂ).re).imp
    (hu.2.2.1 z hz) (hu.2.2.2 z hz)
  have hw : ∀ τ : unitInterval, ∀ v : C(Metric.closedBall (0 : ℂ) 1, X),
      (∀ z, v z = G τ (u z)) → IsWhitneyDisk Tα Tβ x y v := fun τ v hv =>
    ⟨fun z hz => by rw [hv, hfix τ τ.2 z (by simp [hz])]; exact hu.1 z hz,
      fun z hz => by rw [hv, hfix τ τ.2 z (by simp [hz])]; exact hu.2.1 z hz,
      fun z hz hz' => by rw [hv, hfix τ τ.2 z hz]; exact hu.2.2.1 z hz hz',
      fun z hz hz' => by rw [hv, hfix τ τ.2 z hz]; exact hu.2.2.2 z hz hz'⟩
  refine (Quot.sound ⟨⟨⟨⟨fun p => G p.1 (u p.2), ?_⟩, fun z => h0 _, fun z => h1 _⟩,
    fun τ => hw τ _ fun _ => rfl⟩⟩).symm
  exact hG.comp_continuous (f := fun p : unitInterval × Metric.closedBall (0 : ℂ) 1 =>
    ((p.1 : ℝ), u p.2)) (by fun_prop) fun p => ⟨p.1.2, mem_univ _⟩

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {F : FramedTori (d := d) Tα Tβ} {r : StripRep d X}
  {k : ℤ} {R R' : ℝ} {N : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}

/-- **The inverse turn** is a gauge of the carried representative. -/
theorem IsFrameTurn.isGauge_pushRep {θm θp : Fin d → ℝ} (hN : IsFrameTurn θm θp N R')
    (hrF : IsFramedRep F r x y k R) (hR : R ≤ R') (hr : r.IsOver φ)
    (hi : Intertwines Ψ J (complexPath d X))
    (hNJ : ∀ p ∈ strip, N p * lead r J p = Gauge.mulI d * N p)
    (hN₁ : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 ∨ R' ≤ |p.2| → N p = 1)
    (hΨ : ∀ z ∈ Tα ∪ Tβ, Ψ =ᶠ[𝓝 z] id) (hρ : (pushRep Ψ r).IsOver φ) :
    IsGauge F (pushRep Ψ r) x y k fun p => Ring.inverse (N p) := by
  have hG := hrF.isGauge
  have hxy := mem_inter_of_isOver hr
  -- near the tori nothing moves
  have hfr : ∀ p, r.map p ∈ Tα ∪ Tβ → (pushRep Ψ r).map p = r.map p ∧
      (pushRep Ψ r).frame p = r.frame p := fun p hp => by
    refine ⟨(hΨ _ hp).self_of_nhds, ?_⟩
    have e : diffeoDeriv Ψ (r.map p) = 1 :=
      ((hΨ _ hp).mfderiv_eq (I := 𝓘(ℝ, Fin d → ℂ)) (I' := 𝓘(ℝ, Fin d → ℂ))).trans mfderiv_id
    show (diffeoDeriv Ψ (r.map p)).comp (r.frame p) = _
    rw [e]
    rfl
  have hone : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 ∨ R' ≤ |p.2| → Ring.inverse (N p) = 1 :=
    fun p hp h => by rw [hN₁ p hp h, Ring.inverse_one]
  have hchart : ∀ z, ∀ p ∈ strip, r.map p ∈ Tα ∪ Tβ → p.1 = 0 ∨ p.1 = 1 ∨ R' ≤ |p.2| →
      ((pushRep Ψ r).frameInChart z p).comp (Ring.inverse (N p)) = (r.frameInChart z p).comp 1 :=
    fun z p hp hm h => by
      rw [hone p hp h, frameInChart_eq, frameInChart_eq, (hfr p hm).1, (hfr p hm).2]
  refine ⟨contDiffOn_inverse hN.contDiffOn hN.isUnit, fun p hp =>
    ContinuousLinearMap.isUnit_iff_bijective.1 (hN.isUnit p hp).ringInverse, fun p hp v => ?_,
    fun t v => ?_, fun t v => ?_, convergesAtEnd_congr_tail (R₀ := R') hG.left fun p hp ht => ?_,
    convergesAtEnd_congr_tail (R₀ := R') hG.right fun p hp ht => ?_⟩
  · have h : lead r J p * Ring.inverse (N p) = Ring.inverse (N p) * Gauge.mulI d := by
      have e := Ring.inverse_mul_cancel _ (hN.isUnit p hp)
      have e' := Ring.mul_inverse_cancel _ (hN.isUnit p hp)
      calc _ = Ring.inverse (N p) * (N p * lead r J p) * Ring.inverse (N p) := by
            rw [← mul_assoc, e, one_mul]
        _ = _ := by rw [hNJ p hp, mul_assoc, mul_assoc, e', mul_one]
    rw [← frame_frameStructure hρ hp, frameStructure_pushRep hi]
    exact congrArg _ (DFunLike.congr_fun h v).symm
  · have hm := hfr (0, t) (.inr (map_edge_mem hr t).2)
    rw [hone _ ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩ (.inl rfl), hm.1, hm.2]
    exact hrF.edge_zero t v
  · have hm := hfr (1, t) (.inl (map_edge_mem hr t).1)
    rw [hone _ ⟨right_mem_Icc.2 zero_le_one, mem_univ _⟩ (.inr (.inl rfl)), hm.1, hm.2]
    exact hrF.edge_one t v
  · have ht' : p.2 ≤ -R' := by simp at ht; linarith
    refine hchart x p hp ?_ (.inr (.inr (le_abs.2 (.inr (by linarith)))))
    rw [(hrF.left p.1 hp.1 p.2 (ht'.trans (neg_le_neg hR))).1]
    exact .inl hxy.1.1
  · have ht' : R' ≤ p.2 := by simp at ht; exact ht.le
    refine hchart y p hp ?_ (.inr (.inr (le_abs.2 (.inl ht'))))
    rw [(hrF.right p.1 hp.1 p.2 (hR.trans ht')).1]
    exact .inl hxy.2.1

/-- **The carried representative** has the sign of the turned one. -/
theorem orientationSign_pushRep [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
    (hI : IsTamedPath Tα Tβ (complexPath d X)) (hF : F.ExtendsLocally)
    {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) →
      StripBorder d → ℤ} (hsgn : IsModelSigns sgn)
    (hN : IsFrameTurn (F.angle x) (shiftEnd k (F.angle y)) N R') (hrF : IsFramedRep F r x y k R)
    (hR : R ≤ R') (hr : r.IsOver φ)
    (hS : IsStatic (F.angle x) (shiftEnd k (F.angle y)) 1 r.potential)
    (hi : Intertwines Ψ J (complexPath d X))
    (hNJ : ∀ p ∈ strip, N p * lead r J p = Gauge.mulI d * N p)
    (hN₁ : ∀ p ∈ strip, p.1 = 0 ∨ p.1 = 1 ∨ R' ≤ |p.2| → N p = 1)
    (hΨ : ∀ z ∈ Tα ∪ Tβ, Ψ =ᶠ[𝓝 z] id) (hρ : (pushRep Ψ r).IsOver φ) {g : StripBorder d}
    (hg : g.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d)) :
    orientationSign sgn F x y (complexPath d X) (pushRep Ψ r) g =
      orientationSign sgn F x y (complexPath d X) (withFrame r N r.potential) g := by
  have hG := hN.isGauge_pushRep hrF hR hr hi hNJ hN₁ hΨ hρ
  have hG' := hN.isGauge (S := r.potential) hrF
  have hq := hN.isOver hrF hR hr hr.2.2.2.1 hS
  have hg' := hg
  rw [← operator_withFrame_eq hrF hr hN.isUnit hNJ] at hg'
  rw [orientationSign_complexPath hI hF hρ hsgn hG (by rwa [operator_pushRep hi]),
    orientationSign_complexPath hI hF hq hsgn hG' hg']
  obtain ⟨ha, hb⟩ := isGeneric_ends (F := F) hr k
  refine (hsgn _ _ ha hb).congr ha hb (hG'.isPotential hq) (fun p hp => ?_)
    (hG'.isModelFraming hI hF hq hg')
  have e : frameStructure (pushRep Ψ r) p = frameStructure (withFrame r N r.potential) p := by
    have h₁ : frameStructure r p = Gauge.mulI d :=
      (congrFun (lead_complexPath r) p).symm.trans
        (lead_complexPath_eq (hr.2.1 p hp).2 (hrF.map_smul_I p hp))
    have h₂ : frameStructure (withFrame r N r.potential) p =
      Ring.inverse (N p) * (frameStructure r p * N p) := rfl
    rw [frameStructure_pushRep hi, h₂, h₁, ← hNJ p hp, ← mul_assoc,
      Ring.inverse_mul_cancel _ (hN.isUnit p hp), one_mul]
  have hp' : ∀ (ρ : StripRep d X) (G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)),
      gaugePotential ρ G p = Ring.inverse (G p) * (fderivWithin ℝ G strip p (1, 0) +
        frameStructure ρ p * fderivWithin ℝ G strip p (0, 1) + ρ.potential p * G p) :=
    fun _ _ => rfl
  rw [hp', hp', e]
  rfl

end RefinedNotions.SignedNaturality

end
