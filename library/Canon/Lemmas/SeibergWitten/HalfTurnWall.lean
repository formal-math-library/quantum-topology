/-
The wall of the half-turn manifold in the space of perturbations of the Seiberg-Witten equations.
-/
import Canon.Lemmas.Manifold.Divergence.Frame
import Canon.Lemmas.Manifold.FrameVolumeFinite
import Canon.Lemmas.Manifold.HalfTurnDescent
import Canon.Lemmas.Manifold.HalfTurnFrame
import Canon.Lemmas.SeibergWitten.FrameForm
import Canon.Lemmas.SeibergWitten.HalfTurnPullback
import Canon.Lemmas.SeibergWitten.TorusExactForms
import Canon.SeibergWitten.Count

/-!
# The wall of the half-turn manifold

The half-turn manifold is a closed flat three-manifold with first Betti number one.  With its
twisted frame `e` (`Manifold.HalfTurn.frame`) and the spin-c structure of the field `e 0`, the
base gauge field is flat and the wall in the space of closed two-forms, the set of the
perturbations `η` for which there is a gauge field with `F_A + i η = 0`, is the hyperplane
where the period of `η`, the integral of `η (e 1, e 2)`, vanishes.  One inclusion is Stokes'
theorem.  For the other, a closed form with period zero is pulled back to the three-torus, the
double cover, where its three periods vanish, so that it is the exterior derivative of a
one-form of class `L²_1`; that one-form is averaged over the fibres.

## Main results

* `SeibergWitten.integral_eq_zero_of_curvature_frame_add_eq_zero`: on a compact three-manifold
  with a frame whose fields `e (i + 1)`, `e (i + 2)` commute and are divergence free, for the
  spin-c structure of a field of the frame, a form `η` with `F_A + i η = 0` for some gauge field
  has integral of `η (e (i + 1), e (i + 2))` zero.
* `SeibergWitten.integral_halfTurn_eq_zero_of_notMem_restrictedPerturbations`: on the half-turn
  manifold a closed form on the wall has period zero.
* `SeibergWitten.integral_add_smul_halfTurn`: the period is affine along segments of closed
  forms.
* `SeibergWitten.notMem_restrictedPerturbations_halfTurn_of_integral_eq_zero`: on the half-turn
  manifold a closed form with period zero lies on the wall.
-/

open scoped Manifold ContDiff
open Set MeasureTheory Manifold

noncomputable section

namespace SeibergWitten

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **Stokes' theorem for one-forms of class `L²_1` along a divergence free field.**  On a compact
manifold with a frame, the weak derivative along a divergence free field of the frame of a
component of a one-form of class `L²_1` is integrable with integral zero. -/
theorem integral_frameSobolevJets_snd_apply_eq_zero [CompactSpace M]
    {he : IsLocalFrameOn I E ∞ e univ} (a : ↥(frameSobolevJets (Fin 3 → ℝ) he)) (m l : Fin 3)
    (hd : ∀ x, frameDivergence he m x = 0) :
    Integrable (fun x => (a.1 x).2 m l) (frameVolume e) ∧
      ∫ x, (a.1 x).2 m l ∂frameVolume e = 0 := by
  obtain ⟨h1, -, h3⟩ := ((frameSobolevJetsMap he
    (ContinuousLinearMap.proj l : (Fin 3 → ℝ) →L[ℝ] ℝ) a).2
      m).integral_eq_neg_integral_frameDivergence_smul
  simp only [hd, zero_smul, integral_zero, neg_zero] at h3
  have hcongr : (fun x => ((frameSobolevJetsMap he
      (ContinuousLinearMap.proj l : (Fin 3 → ℝ) →L[ℝ] ℝ) a).1 x).2 m)
      =ᵐ[frameVolume e] fun x => (a.1 x).2 m l := by
    filter_upwards [frameSobolevJetsMap_ae he
      (ContinuousLinearMap.proj l : (Fin 3 → ℝ) →L[ℝ] ℝ) a] with x hx
    rw [hx]
    rfl
  exact ⟨h1.congr hcongr, by rw [← integral_congr_ae hcongr]; exact h3⟩

/-- **A period which vanishes on the wall.**  Let `M` be a compact three-manifold with a frame
`e` such that the fields `e (i + 1)` and `e (i + 2)` commute and are divergence free.  If, for
the spin-c structure of a field of the frame, a two-form `η` admits a gauge field `A₀ + i a`
with `a` of class `L²_1` and `F_A + i η = 0` almost everywhere, then the integral of
`η (e (i + 1), e (i + 2))` over `M` vanishes: this component of `F_A / i` is
`e (i + 1) (a (i + 2)) - e (i + 2) (a (i + 1))`, a sum of derivatives along divergence free
fields. -/
theorem integral_eq_zero_of_curvature_frame_add_eq_zero [CompactSpace M]
    {he : IsLocalFrameOn I E ∞ e univ} (j i : Fin 3)
    (hc : ∀ m x, structureFunction he (i + 1) (i + 2) m x = 0)
    (hd₁ : ∀ x, frameDivergence he (i + 1) x = 0) (hd₂ : ∀ x, frameDivergence he (i + 2) x = 0)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (a : ↥(frameSobolevJets (Fin 3 → ℝ) he))
    (ha : ∀ᵐ x ∂frameVolume e, ∀ i : Fin 3,
      curvature he (e j) x (a.1 x).1 (a.1 x).2 (i + 1) (i + 2)
        + η x ![e (i + 1) x, e (i + 2) x] = 0) :
    ∫ x, η x ![e (i + 1) x, e (i + 2) x] ∂frameVolume e = 0 := by
  obtain ⟨k₁, k₂⟩ := integral_frameSobolevJets_snd_apply_eq_zero a (i + 1) (i + 2) hd₁
  obtain ⟨k₃, k₄⟩ := integral_frameSobolevJets_snd_apply_eq_zero a (i + 2) (i + 1) hd₂
  have h0 : ∀ᵐ x ∂frameVolume e, η x ![e (i + 1) x, e (i + 2) x] =
      (a.1 x).2 (i + 2) (i + 1) - (a.1 x).2 (i + 1) (i + 2) := by
    filter_upwards [ha] with x hx
    have h1 := hx i
    rw [curvature_frame] at h1
    simp only [hc, zero_mul, Finset.sum_const_zero, sub_zero] at h1
    linarith
  rw [integral_congr_ae h0, integral_sub k₃ k₁, k₂, k₄, sub_zero]

end General

section HalfTurn

/-- The volume of the twisted frame of the half-turn manifold is a finite measure: the manifold
is compact. -/
instance isFiniteMeasure_frameVolume_halfTurn : IsFiniteMeasure (frameVolume HalfTurn.frame) := by
  have := isLocallyFiniteMeasure_frameVolume HalfTurn.isLocalFrameOn_frame
  infer_instance

/-- The values on the fields of the twisted frame of a closed two-form of class `L²_k` on the
half-turn manifold are integrable. -/
theorem integrable_apply_halfTurn
    {hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ} {k : ℕ}
    {η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : η ∈ closedTwoForms hframe k) (i j : Fin 3) :
    Integrable (fun Q => η Q ![HalfTurn.frame i Q, HalfTurn.frame j Q])
      (frameVolume HalfTurn.frame) :=
  (hη.1 i j).memLp.integrable (by norm_num)

/-- The period of closed two-forms of the half-turn manifold is affine along a segment: the
period of `(1 - s) η + s η'` is the combination of the periods of `η` and `η'`. -/
theorem integral_add_smul_halfTurn
    {hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ} {k : ℕ}
    {η η' : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : η ∈ closedTwoForms hframe k) (hη' : η' ∈ closedTwoForms hframe k) (s : ℝ) :
    ∫ Q, ((1 - s) • η + s • η') Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
        ∂frameVolume HalfTurn.frame =
      (1 - s) * ∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame +
        s * ∫ Q, η' Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame := by
  have h0 : (fun Q => ((1 - s) • η + s • η') Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]) =
      fun Q => (1 - s) * η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] +
        s * η' Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] := by
    funext Q
    rfl
  rw [h0, integral_add ((integrable_apply_halfTurn hη 1 2).const_mul _)
    ((integrable_apply_halfTurn hη' 1 2).const_mul _), integral_const_mul, integral_const_mul]

/-- **The period vanishes on the wall of the half-turn manifold.**  On the half-turn manifold
with its twisted frame `e`, for the spin-c structure of the field `e 0`, a closed two-form which
is not a restricted perturbation has period zero, the period being the integral of
`η (e 1, e 2)`: for a gauge field `A₀ + i a` the function `(F_A / i) (e 1, e 2)` is
`e 1 (a 2) - e 2 (a 1)`, and the fields `e 1` and `e 2` commute and are divergence free. -/
theorem integral_halfTurn_eq_zero_of_notMem_restrictedPerturbations
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ) (k : ℕ)
    {η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : η ∈ closedTwoForms hframe k)
    (h : η ∉ restrictedPerturbations hframe (HalfTurn.frame 0) k) :
    ∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame = 0 := by
  by_contra hne
  refine h ⟨hη, fun ⟨a, ha⟩ => hne ?_⟩
  exact integral_eq_zero_of_curvature_frame_add_eq_zero 0 0
    (fun m Q => by rw [HalfTurn.structureFunction_frame]; simp [HalfTurn.structureConst])
    (fun Q => HalfTurn.frameDivergence_frame _ Q) (fun Q => HalfTurn.frameDivergence_frame _ Q)
    a ha

/-- **The hyperplane of period zero is the wall of the half-turn manifold.**  On the half-turn
manifold with its twisted frame `e`, for the spin-c structure of the field `e 0`, a closed
two-form of class `L²_k` whose period, the integral of `η (e 1, e 2)`, vanishes is not a
restricted perturbation: there is a gauge field `A₀ + i a` with `a` of class `L²_1` and
`F_A + i η = 0` almost everywhere.  The pull-back of `η` to the three-torus is a closed form of
class `L²` whose three periods vanish, the first being twice the period of `η` and the two
others changing sign under the half turn; so it is minus the exterior derivative of a one-form
of class `L²_1` on the torus, which descends to the half-turn manifold. -/
theorem notMem_restrictedPerturbations_halfTurn_of_integral_eq_zero
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ) (k : ℕ)
    {η : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : η ∈ closedTwoForms hframe k)
    (h : ∫ Q, η Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame = 0) :
    η ∉ restrictedPerturbations hframe (HalfTurn.frame 0) k := by
  have hη0 : η ∈ closedTwoForms hframe 0 := ⟨fun i j => (hη.1 i j).memLp, hη.2⟩
  have he := FlatTorus.isLocalFrameOn_torusFrame (d := 3)
  have hcl := frameTwoForm_torusComponents_mem_closedTwoForms (he := he) hη0
  have hper : ∀ i, ∫ q, HalfTurn.torusComponents
      (fun Q j => η Q ![HalfTurn.frame (j + 1) Q, HalfTurn.frame (j + 2) Q]) q i
        ∂FlatTorus.haar 3 = 0 := by
    intro i
    rw [integral_torusComponents_apply η i, h, mul_zero, ite_self]
  -- the pull-back is not a restricted perturbation of the torus: there is a jet on the torus
  have hnot : frameTwoForm he (HalfTurn.torusComponents
      fun Q j => η Q ![HalfTurn.frame (j + 1) Q, HalfTurn.frame (j + 2) Q]) ∉
        restrictedPerturbations he (FlatTorus.torusFrame 0) 0 := by
    rw [frameTwoForm_mem_restrictedPerturbations_torusFrame_iff he 0 0]
    rintro ⟨-, i, hi⟩
    exact hi (hper i)
  have hex : ∃ ã : ↥(frameSobolevJets (Fin 3 → ℝ) he),
      ∀ᵐ q ∂frameVolume (FlatTorus.torusFrame (d := 3)), ∀ i : Fin 3,
        curvature he (FlatTorus.torusFrame 0) q (ã.1 q).1 (ã.1 q).2 (i + 1) (i + 2)
          + frameTwoForm he (HalfTurn.torusComponents
            fun Q j => η Q ![HalfTurn.frame (j + 1) Q, HalfTurn.frame (j + 2) Q]) q
              ![FlatTorus.torusFrame (i + 1) q, FlatTorus.torusFrame (i + 2) q] = 0 := by
    by_contra hne
    exact hnot ⟨hcl, hne⟩
  obtain ⟨ã, hã⟩ := hex
  have hã' : ∀ᵐ q ∂FlatTorus.haar 3, ∀ i : Fin 3,
      (ã.1 q).2 (i + 1) (i + 2) - (ã.1 q).2 (i + 2) (i + 1) + HalfTurn.torusComponents
        (fun Q j => η Q ![HalfTurn.frame (j + 1) Q, HalfTurn.frame (j + 2) Q]) q i = 0 := by
    rw [← FlatTorus.frameVolume_torusFrame_eq_haar]
    filter_upwards [hã] with q hq i
    have h1 := hq i
    rw [curvature_frame, frameTwoForm_apply_succ] at h1
    simpa [FlatTorus.structureFunction_torusFrame] using h1
  -- the jet descends to the half-turn manifold
  obtain ⟨a, ha⟩ := HalfTurn.exists_frameSobolevJets_of_torus (hframe := hframe) _ ã hã'
  rintro ⟨-, hno⟩
  refine hno ⟨a, ?_⟩
  filter_upwards [ha] with Q hQ i
  rw [curvature_frame]
  simp only [HalfTurn.structureFunction_frame]
  exact hQ i

end HalfTurn

end SeibergWitten
