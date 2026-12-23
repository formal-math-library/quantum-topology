/-
Frames of two tori that turn while the angles at the common points rest.
-/
import Canon.Lemmas.FloerApplications.Signs.Transport.TamedPaths
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.FlatCharts
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateFrames.CrossingFields
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.MovingStrips
import Canon.Lemmas.StatementNotions.SignedPerturbation.CarriedSystems

/-!
# Turning frames

Matrices along the tori of two families of circles combine the velocities of the circles to frames.
They may move with a parameter, and at a common point both frames may turn as long as the angles
between them rest.  Then the orientations of the discs do not change.

## Main definitions

* `RefinedNotions.SignedNaturality.TurningFrames`: matrices that move so.

## Main results

* `RefinedNotions.SignedNaturality.TurningFrames.hasSignRatio_tori`: the orientations rest.
-/

open Set Filter HeegaardFloer HeegaardFloer.CurveFamily FarFloer.Signs FarFloer.Sutured
open HeegaardFloer.PathCoefficients
open FloerAnalysis FloerAnalysis.Orientation FloerAnalysis.IndexBridge
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S}

/-- Matrices along the tori of `a` and `b` that move with a parameter and make the velocities frames
which differ at the common points by the rotation with fixed angles. -/
structure TurningFrames (a b : Fin d → Circle → S) where
  /-- The matrices along the torus of `a`. -/
  lower : ℝ → (Fin d → Circle) → Matrix (Fin d) (Fin d) ℝ
  /-- The matrices along the torus of `b`. -/
  upper : ℝ → (Fin d → Circle) → Matrix (Fin d) (Fin d) ℝ
  /-- The angles at the common points. -/
  angle : SymmetricProductSpace S d → Fin d → ℝ
  contDiff_lower : ∀ i j, ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) =>
    lower p.1 (fun k => Circle.exp (p.2 k)) i j
  contDiff_upper : ∀ i j, ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) =>
    upper p.1 (fun k => Circle.exp (p.2 k)) i j
  det_lower_ne_zero : ∀ t σ, (lower t σ).det ≠ 0
  det_upper_ne_zero : ∀ t σ, (upper t σ).det ≠ 0
  isGeneric : ∀ x ∈ torus (range ∘ a) ∩ torus (range ∘ b), IsGeneric (angle x)
  rotation : ∀ t, ∀ x ∈ torus (range ∘ a) ∩ torus (range ∘ b), ∀ v,
    torusFrame a (torusParam a x) (lower t (torusParam a x)) v =
      torusFrame b (torusParam b x) (upper t (torusParam b x)) (TR.endRotation (angle x) 1 v)

section Field

/-- Functions of the angles that are smooth with a parameter are continuous on the torus. -/
theorem continuous_of_contDiff_exp {M : ℝ → (Fin d → Circle) → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i j, ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) => M p.1 (fun k => Circle.exp (p.2 k)) i j) :
    Continuous fun p : ℝ × (Fin d → Circle) => M p.1 p.2 := by
  have h : IsOpenQuotientMap (Prod.map id fun (φ : Fin d → ℝ) k => Circle.exp (φ k) :
      ℝ × (Fin d → ℝ) → ℝ × (Fin d → Circle)) :=
    IsOpenQuotientMap.id.prodMap (IsOpenQuotientMap.piMap fun _ : Fin d =>
      ⟨Circle.exp_surjective, Circle.exp.continuous,
        Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩)
  exact h.isQuotientMap.continuous_iff.2
    (continuous_matrix fun i j => (hM i j).continuous)

/-- Frames along one torus that move with the matrices. -/
theorem isMovingFrame_torusFrame (hc : IsSmoothFamily c)
    {M : ℝ → (Fin d → Circle) → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i j, ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) => M p.1 (fun k => Circle.exp (p.2 k)) i j)
    (hMd : ∀ t σ, (M t σ).det ≠ 0) (t₀ : ℝ) :
    IsMovingFrame (fun _ => Diffeomorph.refl 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) ∞)
      (torus (range ∘ c)) (fun x => torusFrame c (torusParam c x) (M t₀ (torusParam c x)))
      (fun t x => torusFrame c (torusParam c x) (M t (torusParam c x)))
      (fun t x => (M t₀ (torusParam c x))⁻¹ * M t (torusParam c x)) t₀ := by
  refine ⟨fun t x _ v => ?_, ?_, fun x _ => ?_⟩
  · refine Eq.trans ?_ (DFunLike.congr_fun (mfderiv_id (I := 𝓘(ℝ, Fin d → ℂ)) (x := x)) _).symm
    show torusFrame c (torusParam c x) (M t (torusParam c x)) _ = torusFrame c _ _ _
    rw [torusFrame_apply, torusFrame_apply, mulVec_ofReal, mulVec_ofReal, Matrix.mulVec_mulVec,
      ← mul_assoc, Matrix.mul_nonsing_inv _ (hMd _ _).isUnit, one_mul]
  · have hσ : ContinuousOn (torusParam c) (torus (range ∘ c)) :=
      (isClosedEmbedding_torusParam hc.1).isInducing.continuousOn_iff.2
        (continuousOn_id.congr fun x hx => by
          obtain ⟨σ, rfl⟩ := exists_param_of_mem_torus hx
          simp only [Function.comp_apply, torusParam_apply hc.1, id_eq])
    have h := continuous_of_contDiff_exp hM
    have h0 : Continuous (M t₀) := h.comp (continuous_const.prodMk continuous_id)
    have h1 : Continuous fun σ => (M t₀ σ)⁻¹ := by
      simp only [Matrix.inv_def, Ring.inverse_eq_inv']
      exact (h0.matrix_det.inv₀ (hMd t₀)).smul h0.matrix_adjugate
    exact ((h1.comp_continuousOn hσ).comp continuousOn_snd fun p hp => hp.2).mul
      (h.comp_continuousOn (continuousOn_fst.prodMk (hσ.comp continuousOn_snd fun p hp => hp.2)))
  · exact Matrix.nonsing_inv_mul _ (hMd _ _).isUnit

end Field

namespace TurningFrames

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)] (T : TurningFrames a b)
  (ha : IsSmoothFamily a) (hb : IsSmoothFamily b)

/-- The framed tori at one parameter. -/
@[simps] def tori (t : ℝ) : FramedTori (d := d) (torus (range ∘ a)) (torus (range ∘ b)) where
  frameα x := torusFrame a (torusParam a x) (T.lower t (torusParam a x))
  frameβ x := torusFrame b (torusParam b x) (T.upper t (torusParam b x))
  angle := T.angle
  bijective_α _ _ := bijective_torusFrame ha.1 _ (T.det_lower_ne_zero _ _)
  bijective_β _ _ := bijective_torusFrame hb.1 _ (T.det_upper_ne_zero _ _)
  image_α _ hx := image_torusFrame ha.1 ha.2 (T.det_lower_ne_zero t) hx
  image_β _ hx := image_torusFrame hb.1 hb.2 (T.det_upper_ne_zero t) hx
  smooth_α _ _ hγ hm v := contMDiffOn_torusFrame ha.1 ha.2
    (fun i j => (T.contDiff_lower i j).comp (contDiff_const.prodMk contDiff_id)) hγ hm v
  smooth_β _ _ hγ hm v := contMDiffOn_torusFrame hb.1 hb.2
    (fun i j => (T.contDiff_upper i j).comp (contDiff_const.prodMk contDiff_id)) hγ hm v
  isGeneric := T.isGeneric
  rotation := T.rotation t

/-- The frames extend smoothly near each point. -/
theorem extendsLocally_tori (t : ℝ) : (T.tori ha hb t).ExtendsLocally :=
  ⟨extendsLocallyAlong_torusFrame ha.1 ha.2 fun i j =>
      (T.contDiff_lower i j).comp (contDiff_const.prodMk contDiff_id),
    extendsLocallyAlong_torusFrame hb.1 hb.2 fun i j =>
      (T.contDiff_upper i j).comp (contDiff_const.prodMk contDiff_id)⟩

/-- The frames move with the parameter. -/
theorem areMovingFrames_tori (t₀ : ℝ) :
    AreMovingFrames (fun _ => Diffeomorph.refl 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) ∞)
      (T.tori ha hb t₀) (T.tori ha hb)
      (fun t x => (T.lower t₀ (torusParam a x))⁻¹ * T.lower t (torusParam a x))
      (fun t x => (T.upper t₀ (torusParam b x))⁻¹ * T.upper t (torusParam b x)) t₀ where
  image_α _ := image_id _
  image_β _ := image_id _
  extendsLocally := T.extendsLocally_tori ha hb t₀
  extendsLocally' := T.extendsLocally_tori ha hb
  frameα := isMovingFrame_torusFrame ha T.contDiff_lower T.det_lower_ne_zero t₀
  frameβ := isMovingFrame_torusFrame hb T.contDiff_upper T.det_upper_ne_zero t₀
  continuous_angle _ _ := continuous_const
  angle_eq _ _ := rfl

/-- **The orientations of the discs rest** while the frames turn. -/
theorem hasSignRatio_tori [IsManifold 𝓘(ℂ, Fin d → ℂ) ω (SymmetricProductSpace S d)]
    (hab : Crosses a b)
    (hI : IsTamedPath (torus (range ∘ a)) (torus (range ∘ b))
      (complexPath d (SymmetricProductSpace S d)))
    {sgn : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d} (hsys : IsSignSystem sgn)
    (hins : IsNormalised sgn) (hst : IsSteady sgn) (t t' : ℝ)
    {x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))}
    (φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) (x : SymmetricProductSpace S d) y) :
    HasSignRatio (𝒥 := {J | IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J})
      (orientationOfSigns hsys hins (T.extendsLocally_tori ha hb t) fun _ h => h)
      (orientationOfSigns hsys hins (T.extendsLocally_tori ha hb t') fun _ h => h) φ 1 := by
  have hT : HasTransports {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d) |
      IsTamedPath (torus (range ∘ a)) (torus (range ∘ b)) J} _ _ :=
    hasTransports_of_tamed (T.extendsLocally_tori ha hb 0) fun _ h => h
  have hfl := hasFlatCharts_tori ha.1 hb.1 hab ha.2 hb.2
  refine PreconnectedSpace.induction₂' (fun t t' : ℝ => HasSignRatio
      (orientationOfSigns hsys hins (T.extendsLocally_tori ha hb t) fun _ h => h)
      (orientationOfSigns hsys hins (T.extendsLocally_tori ha hb t') fun _ h => h) φ 1)
    (fun t₀ => ?_) ⟨fun t₁ t₂ t₃ h h' J r hJ hr β hβ => ?_⟩ t t'
  · filter_upwards [eventually_orientationSign_eq (T.areMovingFrames_tori ha hb t₀) hst hsys hfl
      (fun _ => StatementNotions.intertwines_refl _) rfl
      (fun z => (contDiffOn_coefficients hI.1.2 z).comp contDiffOn_snd fun p hp => hp.2)
      (Eventually.of_forall fun _ => hI) (fun _ => hI) x.2 y.2 φ] with t ⟨q, β, hq, hβ, h⟩
    obtain ⟨ε, hε⟩ := exists_hasSignRatio hfl hT (fun J hJ => hJ.1)
      (fun J₀ h₀ J₁ h₁ => exists_joiningPath_of_tamed h₀ h₁)
      (orientationOfSigns hsys hins (T.extendsLocally_tori ha hb t₀) fun _ h => h)
      (orientationOfSigns hsys hins (T.extendsLocally_tori ha hb t) fun _ h => h) φ
    rw [StatementNotions.pushRep_refl] at h
    obtain rfl := (hε _ q hI hq).unique
      (isRatioAt_of_framing (ε := 1) hI hq hβ (h.trans (one_mul _).symm)) hI hq hβ
    exact ⟨hε, fun J r hJ hr β hβ =>
      ((one_mul _).symm.trans (hε J r hJ hr β hβ).symm).trans (one_mul _).symm⟩
  · exact (h' J r hJ hr β hβ).trans ((one_mul _).trans (h J r hJ hr β hβ))

end TurningFrames

end RefinedNotions.SignedNaturality

end
