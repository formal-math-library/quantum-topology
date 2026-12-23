import Canon.Other.Proofs.Lemmas.Knot.CurveFamily.CurvedShift
import Canon.Other.Proofs.Lemmas.Knot.SatelliteClosure.LinearFrame
import Canon.Other.Proofs.Lemmas.Knot.Tube.FrameMap
import Canon.Other.Proofs.Lemmas.KnotPolynomial.LinkingHom
import Canon.Other.Proofs.Lemmas.Manifold.TwoComplements

/-!
# The framing number of a Seifert framed tube

A closed curve off a knot that is null-homologous in the complement does not link it. So where a
smooth Seifert framed tube is read in space, the field of the real direction of its disc has
framing number zero.

## Main results

* `Canon.gaussLinkingIntegral_eq_zero_of_isNullHomologousCurve`
* `Canon.hasPushOffLinking_frameField_tubeFrame`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon

open SphereThree

private abbrev E := EuclideanSpace ℝ (Fin 3)

private abbrev cylinder : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × ℂ)
    (ModelProd (EuclideanSpace ℝ (Fin 1)) ℂ) :=
  (𝓡 1).prod 𝓘(ℝ, ℂ)

/-- A closed curve off a knot that is null-homologous in the complement has linking integral zero
with the knot. -/
theorem gaussLinkingIntegral_eq_zero_of_isNullHomologousCurve (K : Knot) {δ : ℝ → E}
    (hδ : ContDiff ℝ ∞ δ) (hδp : Periodic δ 1) (q : C(Circle, ↥K.1.complement))
    (hq : ∀ t, (q (Circle.exp (2 * π * t)) : E) = δ t)
    (hnull : IsNullHomologousCurve (K.1.complementMap.comp q)) :
    gaussLinkingIntegral K.curve δ = 0 := by
  have hloop : ∀ i, AreDisjointLoops δ (K.1.curve i) := fun i =>
    { contDiff_left := hδ.of_le (by simp)
      contDiff_right := (K.1.smooth i).of_le (by simp)
      periodic_left := hδp
      periodic_right := K.1.periodic i
      apply_ne := fun s t e => (q (Circle.exp (2 * π * s))).2
        (by rw [hq, e]; exact mem_iUnion.2 ⟨i, t, rfl⟩) }
  let p : Path (q 1) (q 1) := circlePath.map q.continuous
  have hp : ∀ t : unitInterval, (p t : E) = δ t := fun t => hq t
  let i : Fin K.1.numComponents := ⟨0, Nat.one_pos.trans_eq (K.2 : K.1.numComponents = 1).symm⟩
  have hφ := K.1.isLinkingHom_angleHom (q 1) _ hloop p hp i
  set φ := K.1.angleHom (K.1.complementMap (q 1))
  have h1 : φ (curveClass (K.1.complementMap.comp q)) = 1 := by
    have h' : Abelianization.lift φ
        (Abelianization.of (curveClass (K.1.complementMap.comp q))) = 1 := by
      rw [show Abelianization.of (curveClass (K.1.complementMap.comp q)) = 1 from hnull, map_one]
    rwa [Abelianization.lift_apply_of] at h'
  have h2 : Canon.linkingNumber (hloop i) = 0 := by
    rw [← hφ]
    exact congrFun (congrArg Multiplicative.toAdd h1) i
  have h3 := linkingNumber_cast (hloop i).symm
  rw [← linkingNumber_comm, h2, Knot.curve_apply, Int.cast_zero] at h3
  exact h3.symm

/-- Reflecting the disc keeps the field of its real direction. -/
theorem frameField_conj {G : ℝ → ℂ → E} (hG : ContDiff ℝ ∞ (uncurry G)) :
    frameField (fun x ζ => G x (starRingEnd ℂ ζ)) = frameField G := funext fun x => by
  have h0 : HasFDerivAt (uncurry G) (fderiv ℝ (uncurry G) (x, 0))
      (x, starRingEnd ℂ (0 : ℂ)) := by
    rw [map_zero]; exact (hG.differentiable (by simp) (x, 0)).hasFDerivAt
  have h1 : HasFDerivAt (fun q : ℝ × ℂ => (q.1, starRingEnd ℂ q.2))
      ((ContinuousLinearMap.id ℝ ℝ).prodMap (Complex.conjCLE : ℂ →L[ℝ] ℂ)) (x, 0) :=
    ((ContinuousLinearMap.id ℝ ℝ).prodMap (Complex.conjCLE : ℂ →L[ℝ] ℂ)).hasFDerivAt
  simp only [frameField]
  rw [show (uncurry fun x ζ => G x (starRingEnd ℂ ζ)) =
      uncurry G ∘ fun q => (q.1, starRingEnd ℂ q.2) from rfl,
    (HasFDerivAt.comp (g := uncurry G) (x, 0) h0 h1).fderiv]
  simp

variable {f : Circle × ℂ → SphereThree}

/-- The loop at distance `ε` from the core, seen in the complement of the core. -/
private def shiftedLoop {τ : SolidTorus → SphereThree} (hτ : IsTube τ) {ε : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) : C(Circle, ↥(tubeCore τ)ᶜ) :=
  ⟨fun z => ⟨τ (z, ⟨(ε : ℂ), by simp [abs_of_pos hε.1, hε.2]⟩), by
    rintro ⟨w, hw⟩
    have h := congrArg (fun q : SolidTorus => (q.2 : ℂ)) (hτ.isEmbedding.injective hw)
    exact hε.1.ne' (by simpa [SolidTorus.core] using h.symm)⟩,
    (hτ.isEmbedding.continuous.comp (by fun_prop)).subtype_mk _⟩

private lemma homotopic_shiftedLoop {τ : SolidTorus → SphereThree} (hτ : IsTube τ) {ε : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) : hτ.longitudeLoop.Homotopic (shiftedLoop hτ hε) := by
  have hr : ∀ u : unitInterval, (1 - (u : ℝ)) + u * ε ∈ Ioc (0 : ℝ) 1 := fun u => by
    rcases u.2.2.eq_or_lt with h | h
    · simp [h, hε.1, hε.2]
    · exact ⟨by nlinarith [u.2.1, hε.1], by nlinarith [u.2.1, hε.2]⟩
  refine ⟨⟨⟨fun p => shiftedLoop hτ (hr p.1) p.2, ?_⟩, fun z => ?_, fun z => ?_⟩⟩
  · exact (hτ.isEmbedding.continuous.comp (continuous_snd.prodMk
      ((Complex.continuous_ofReal.comp (by fun_prop)).subtype_mk _))).subtype_mk _
  · refine Subtype.ext (congrArg τ (Prod.ext rfl (Subtype.ext ?_)))
    simp [SolidTorus.boundaryMap]
  · refine Subtype.ext (congrArg τ (Prod.ext rfl (Subtype.ext ?_)))
    simp

/-- In a smooth Seifert framed tube about a knot, read in space, the real direction of the disc is
a field of framing number zero. -/
theorem hasPushOffLinking_frameField_tubeFrame (hfs : ContMDiff cylinder (𝓡 3) ∞ f)
    (hf : Injective f) (hfi : ∀ p, Injective (mfderiv cylinder (𝓡 3) f p)) {ρ : ℝ} (hρ : 0 < ρ)
    (hρf : ∀ z : Circle, ∀ ζ : ℂ, ‖ζ‖ < ρ → f (z, ζ) ≠ northPole)
    {τ : SolidTorus → SphereThree} (hS : IsSeifertFramed τ) (hτf : ∀ p, τ p = f (p.1, p.2))
    (K : Knot) (hK : K.curve = fun x => spaceLift f (x, 0)) :
    HasPushOffLinking K.curve (frameField (tubeFrame f ρ)) 0 := by
  obtain ⟨hτ, hlon⟩ := hS
  set G := tubeFrame f ρ with hG
  have hGs : ContDiff ℝ ∞ (uncurry G) := contDiff_tubeFrame hfs hρ hρf
  have hG0 : ∀ x, G x 0 = K.curve x := fun x => by
    rw [hK]
    simp [hG, tubeFrame, discCutoff_of_le hρ (show ‖(0 : ℂ)‖ ≤ ρ / 2 by simp; linarith)]
  have hper : ∀ x ζ, G (x + 1) ζ = G x ζ := fun x ζ => by
    simpa [hG, tubeFrame] using spaceLift_add_int (f := f) (x, discCutoff ρ ζ) 1
  clear_value G
  let Φ : ℝ × ℝ → E := fun p => G p.2 (p.1 : ℂ)
  have hΦ : ContDiff ℝ ∞ Φ :=
    hGs.comp (contDiff_snd.prodMk (Complex.ofRealCLM.contDiff.comp contDiff_fst))
  have hD : ∀ t, fderiv ℝ Φ (0, t) (1, 0) = frameField G t := fun t => by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => (p.2, (p.1 : ℂ)))
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
          (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))) (0, t) :=
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ))).hasFDerivAt
    have h0 : HasFDerivAt (uncurry G) (fderiv ℝ (uncurry G) (t, 0)) (t, ((0 : ℝ) : ℂ)) := by
      rw [Complex.ofReal_zero]; exact (hGs.differentiable (by simp) (t, 0)).hasFDerivAt
    rw [show Φ = uncurry G ∘ fun p => (p.2, (p.1 : ℂ)) from rfl,
      (HasFDerivAt.comp (g := uncurry G) ((0 : ℝ), t) h0 h1).fderiv]
    simp [frameField]
  have hfr : IsFraming K.curve (frameField G) := by
    have e : K.curve = fun x => G x 0 := funext fun x => (hG0 x).symm
    rcases exists_isFrameMap_tubeFrame hfs hρ hρf hf hfi with h | h <;> rw [← hG] at h
    · rw [e]; exact h.isFraming_frameField
    · have e' : frameField (fun x ζ => G x (starRingEnd ℂ ζ)) = frameField G :=
        frameField_conj hGs
      rw [e, ← e']
      simpa using h.isFraming_frameField
  have hinj : ∀ s t, K.curve s = K.curve t → ∃ k : ℤ, t = s + k := fun s t e => by
    obtain ⟨k, hk⟩ := spaceLift_eq_imp hf (p := (s, 0)) (q := (t, 0))
      (hρf _ _ (by simpa using hρ)) (hρf _ _ (by simpa using hρ)) (by simpa [hK] using e)
    exact ⟨k, by simpa using congrArg Prod.fst hk⟩
  have hreg : ∀ t, deriv K.curve t ≠ 0 := fun t => by
    rw [Knot.curve]; exact K.1.deriv_ne_zero _ t
  filter_upwards [eventually_gaussLinkingIntegral_eq_of_family (Φ := Φ) hΦ
    (fun ε t => hper t _) (fun t => by simpa [Φ] using hG0 t) hD hfr hinj hreg,
    Ioc_mem_nhdsGT (lt_min one_pos (half_pos hρ))] with ε hε ⟨hε0, hε1⟩
  rw [← hε, Int.cast_zero]
  obtain ⟨hε1, hερ⟩ := le_min_iff.1 hε1
  have hcut : discCutoff ρ (ε : ℂ) = ε := discCutoff_of_le hρ (by simpa [abs_of_pos hε0] using hερ)
  have hnp : ∀ z : Circle, f (z, (ε : ℂ)) ≠ northPole := fun z =>
    hρf _ _ (by simp [abs_of_pos hε0]; linarith)
  have hcore : tubeCore τ = K.1.sphereImage := by
    have e : ∀ x : ℝ, toSphereThree (K.curve x) = f (Circle.exp (2 * π * x), 0) := fun x => by
      rw [hK]; exact toSphereThree_ofSphereThree (hρf _ _ (by simpa using hρ))
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
      refine ⟨K.curve (θ / (2 * π)), mem_iUnion.2 ⟨_, θ / (2 * π), rfl⟩, ?_⟩
      rw [e, mul_div_cancel₀ θ (by positivity)]
      simp [hτf, SolidTorus.core]
    · rintro _ ⟨y, hy, rfl⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
      refine ⟨Circle.exp (2 * π * t), ?_⟩
      refine Eq.trans ?_ ((congrArg toSphereThree (congrFun (Knot.curve_apply K i) t)).trans (e t)).symm
      simp [hτf, SolidTorus.core]
  let g : Circle → E := fun z => ofSphereThree (f (z, (ε : ℂ)))
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun z => by
    have h3 : (f (z, (ε : ℂ))).1 3 ≠ 1 := fun e => hnp z ((eq_northPole_iff _).2 e)
    exact (differentiableAt_stereographicExtension h3).continuousAt.comp
      (f := fun z : Circle => (f (z, (ε : ℂ))).1)
      (continuous_subtype_val.comp (hfs.continuous.comp (by fun_prop))).continuousAt
  have hτε : ∀ z, ((shiftedLoop hτ ⟨hε0, hε1⟩ z : ↥(tubeCore τ)ᶜ) : SphereThree) =
      toSphereThree (g z) := fun z => by
    rw [show toSphereThree (g z) = f (z, (ε : ℂ)) from toSphereThree_ofSphereThree (hnp z)]
    exact hτf _
  have hmem : ∀ z, g z ∈ K.1.complement := fun z h =>
    (shiftedLoop hτ ⟨hε0, hε1⟩ z).2 (hcore.superset ((hτε z).symm ▸ mem_image_of_mem toSphereThree h))
  refine gaussLinkingIntegral_eq_zero_of_isNullHomologousCurve K
    (hΦ.comp (contDiff_const.prodMk contDiff_id)) (fun t => hper t _)
    ⟨fun z => ⟨g z, hmem z⟩, hgc.subtype_mk _⟩ (fun t => ?_) ?_
  · simp [Φ, g, hG, tubeFrame, hcut, spaceLift]
  · have key : ∀ (A : Set SphereThree) (h : C(Circle, ↥Aᶜ)), A = tubeCore τ →
        (∀ z, (h z : SphereThree) = toSphereThree (g z)) → IsNullHomologousCurve h := by
      rintro A h rfl hh
      rw [show h = shiftedLoop hτ ⟨hε0, hε1⟩ from
        ContinuousMap.ext fun z => Subtype.ext ((hh z).trans (hτε z).symm)]
      exact hlon.of_homotopic (homotopic_shiftedLoop hτ _)
    exact key _ _ hcore.symm fun z => rfl

end Canon
