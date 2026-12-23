/-
Monopoles of data tending to a datum, read in the datum.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndInvariance.ReadConjugation
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Patching
import Canon.Lemmas.SeibergWitten.Cylinder.EndSolutions.Nondegenerate
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Degree
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.EndFields
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.EndGauge
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.Energy
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.SpinorBound
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Nearby.Read
import Mathlib.Data.Nat.Nth

/-!
# Sequences of monopoles of data tending to a datum

Let controlled data tend to a datum by moves to nearby classes and take monopoles of them with
degrees against the classes below a bound.  A subsequence of them is conjugate to monopoles of
fields with the direction of one field of the datum which, read in the frame of the datum, have
bounded spinors, a bounded distance from the reference in square mean with uniformly small tails
and residuals in the equations of the datum tending to zero in square mean.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_rate_representative`: representatives
  with common bounds.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.Shift.degree_eq_of_direction`: fields with one
  direction have one degree.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_subseq_nearby`: the subsequence, in the
  form asked by `PreData.exists_screened_subseq_of_residual`.
-/

open scoped Manifold ContDiff Quaternion Matrix Topology ENNReal NNReal
open Set Quaternion Manifold MeasureTheory Module Filter

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.PreData

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H}

/-- **Representatives with common bounds**: a monopole below a level of a controlled datum is
conjugate to one with the direction of the field of the ends from depth one on and bounded
energy, and to one which has this direction beyond one depth, where it tends to the reference at
one rate, with bounded spinor. -/
theorem exists_rate_representative (hE : P.numEnds ≠ 0) {r : ℝ} (hr : 0 < r)
    {𝓛 : Fin P.numEnds → Set (Set (Fin 3 → ℝ))} (h𝓛 : ∀ i, HasSliceNets (𝓛 i)) (B c : ℝ) :
    ∃ (E M T : ℝ) (tail : ℕ → ℝ≥0∞) (t : ℕ → ℝ),
      0 ≤ M ∧ 0 ≤ T ∧ Tendsto tail atTop (𝓝 0) ∧ Tendsto t atTop (𝓝 0) ∧
      ∀ d : P.PreData b, d.IsControlled r 𝓛 B → ∀ u f,
        IsEndField d.isFrame d.endField u →
        IsEndMonopole d.isFrame u (d.form u) d.reference f →
        ∑ j, d.periods j *
          IsTuraevClass.degree P.orientation d.isFrame (d.circleMap j) u ≤ c →
        ∃ (v₁ : P.Field) (f₁ : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)) (v₂ : P.Field)
          (f₂ : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)),
          IsEndField d.isFrame d.endField v₁ ∧
          IsEndMonopole d.isFrame v₁ (d.form v₁) d.reference f₁ ∧
          (∀ x, 1 < d.exhaustion x →
            direction d.isFrame v₁ x = direction d.isFrame d.endField x) ∧
          IntegrableOn (fun x => ∑ i, ‖spinorDeriv d.isFrame v₁ x (f₁ x).2 (f₁ x).1
              (fun j => (frameDeriv d.frame j f₁ x).1) i‖ ^ 2
            + (‖(f₁ x).1‖ ^ 2 - 4 * d.strength) ^ 2 / 8
            + 2 * d.strength * normalBetaSq (direction d.isFrame v₁ x) (f₁ x).1)
            {x | 0 < d.exhaustion x} (frameVolume d.frame) ∧
          ∫ x in {x | 0 < d.exhaustion x}, (∑ i, ‖spinorDeriv d.isFrame v₁ x (f₁ x).2 (f₁ x).1
              (fun j => (frameDeriv d.frame j f₁ x).1) i‖ ^ 2
            + (‖(f₁ x).1‖ ^ 2 - 4 * d.strength) ^ 2 / 8
            + 2 * d.strength * normalBetaSq (direction d.isFrame v₁ x) (f₁ x).1)
            ∂frameVolume d.frame ≤ E ∧
          ∫ x in {x | d.exhaustion x ≤ 0}, (∑ i, ‖spinorDeriv d.isFrame v₁ x (f₁ x).2 (f₁ x).1
              (fun j => (frameDeriv d.frame j f₁ x).1) i‖ ^ 2 + ‖(f₁ x).1‖ ^ 4)
            ∂frameVolume d.frame ≤ E ∧
          IsConjugate d.isFrame (u, f) (v₂, f₂) ∧ IsConjugate d.isFrame (v₁, f₁) (v₂, f₂) ∧
          IsEndField d.isFrame d.endField v₂ ∧
          IsEndMonopole d.isFrame v₂ (d.form v₂) d.reference f₂ ∧
          (∀ x, T < d.exhaustion x →
            direction d.isFrame v₂ x = direction d.isFrame d.endField x) ∧
          (∀ x, ‖(f₂ x).1‖ ≤ M) ∧
          ∀ m : ℕ,
            eLpNorm (fun x => f₂ x - d.reference x) 2
              ((frameVolume d.frame).restrict {x | T + m < d.exhaustion x}) ≤ tail m ∧
            ∀ x, T + m < d.exhaustion x → ‖f₂ x - d.reference x‖ ≤ t m := by
  obtain ⟨E₁, hE₁⟩ := exists_energy_le_level (b := b) hE r B c
  obtain ⟨E₂, hE₂⟩ := exists_setIntegral_le_level (b := b) hE r B c
  obtain ⟨T, tail, t, htail, ht, hrep⟩ := exists_unitary_representative (b := b) hr h𝓛 B E₁
  set N := 16 * r ^ 2 + (128 * (3 * B + 14 * B ^ 2) ^ 2 + 96 * B ^ 2)
  refine ⟨max E₁ (E₂ + 32 * r ^ 2 * B), 1 + N, max T 0, tail, t, by positivity, le_max_right _ _,
    htail, ht, fun d hd u f hu hf hc => ?_⟩
  obtain ⟨v₁, f₁, h₁, hv₁, hf₁, hd₁⟩ := d.exists_isConjugate_endField hu hf
  have hc₁ : ∑ j, d.periods j *
      IsTuraevClass.degree P.orientation d.isFrame (d.circleMap j) v₁ ≤ c := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) hc
    exact congrArg _ (d.degree_eq_of_isConjugate (p := ⟨(u, f), hu, hf⟩)
      (q := ⟨(v₁, f₁), hv₁, hf₁⟩) h₁ j).symm
  obtain ⟨hi, hI⟩ := hE₁ 𝓛 d hd v₁ f₁ hv₁ hf₁ hd₁ hc₁
  obtain ⟨v₂, f₂, h₂, hv₂, hf₂, hd₂, hrate⟩ := hrep d hd v₁ f₁ hv₁ hf₁ hd₁ hi hI
  have hK := hE₂ 𝓛 d hd _ (d.isCompact_le 0) v₁ f₁ hv₁ hf₁ hc₁
  have := isLocallyFiniteMeasure_frameVolume d.isFrame
  have hV : (frameVolume d.frame).real {x | d.exhaustion x ≤ 0} ≤ B :=
    (measureReal_mono (fun x (hx : d.exhaustion x ≤ 0) =>
        show d.exhaustion x ≤ 1 from hx.trans zero_le_one)
      (d.isCompact_le 1).measure_lt_top.ne).trans hd.volume_le
  have hKE : E₂ + 32 * r ^ 2 * (frameVolume d.frame).real {x | d.exhaustion x ≤ 0} ≤
      E₂ + 32 * r ^ 2 * B :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hV (by positivity))
  refine ⟨v₁, f₁, v₂, f₂, hv₁, hf₁, hd₁, hi, hI.trans (le_max_left _ _),
    (hK.trans hKE).trans (le_max_right _ _), h₁.trans h₂, h₂, hv₂, hf₂,
    fun x hx => hd₂ x (lt_of_le_of_lt (le_max_left _ _) hx), fun x => ?_, fun m => ?_⟩
  · have h := hd.norm_pow_four_le hE hv₂ hf₂ x
    rcases le_or_gt ‖(f₂ x).1‖ 1 with hx | hx
    · linarith [show 0 ≤ N by positivity]
    · linarith [le_self_pow₀ hx.le (by norm_num : (4 : ℕ) ≠ 0)]
  · have hsub : {x | max T 0 + m < d.exhaustion x} ⊆ {x | T + m < d.exhaustion x} :=
      fun x (hx : max T 0 + m < d.exhaustion x) => show T + m < d.exhaustion x by
        linarith [le_max_left T 0]
    exact ⟨(eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans (hrate m).1,
      fun x hx => (hrate m).2.2 x (hsub hx)⟩

variable (d : P.PreData b)

/-- A unit vector which is the direction of the end field off a compact set is the direction of a
field of a structure. -/
private theorem exists_isEndField_direction {v : P.carrier → Fin 3 → ℝ}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ x, v x ⬝ᵥ v x = 1)
    {K : Set P.carrier} (hK : IsCompact K)
    (hvK : ∀ x ∉ K, v x = direction d.isFrame d.endField x) :
    ∃ u, IsEndField d.isFrame d.endField u ∧ direction d.isFrame u = v := by
  obtain ⟨u, hu, hu0, rfl⟩ := exists_field_direction hv hv1 d.isFrame
  exact ⟨u, ⟨hu, hu0, K, hK, hvK⟩, rfl⟩

namespace Shift

variable {d} (S : d.Shift)

/-- A field of a moved datum has the direction of a field of the datum. -/
theorem exists_direction_eq {u' : P.Field} (hu' : IsEndField S.isFrame d.endField u') :
    ∃ u, IsEndField d.isFrame d.endField u ∧
      direction d.isFrame u = direction S.isFrame u' := by
  obtain ⟨K, hK, hKu⟩ := hu'.exists_compact
  exact d.exists_isEndField_direction
    (contMDiff_direction S.isFrame u' hu'.contMDiff hu'.ne_zero)
    (fun x => dotProduct_direction_self S.isFrame u' (hu'.ne_zero x)) hK
    fun x hx => (hKu x hx).trans (congrFun S.direction_eq x)

/-- A field of the datum has the direction of a field of a moved datum. -/
theorem exists_direction_shift_eq (hP : P.numEnds ≠ 0) {u : P.Field}
    (hu : IsEndField d.isFrame d.endField u) :
    ∃ u', IsEndField S.isFrame d.endField u' ∧
      direction S.isFrame u' = direction d.isFrame u := by
  obtain ⟨K, hK, hKu⟩ := hu.exists_compact
  exact (S.preData hP).exists_isEndField_direction
    (contMDiff_direction d.isFrame u hu.contMDiff hu.ne_zero)
    (fun x => dotProduct_direction_self d.isFrame u (hu.ne_zero x)) hK
    fun x hx => (hKu x hx).trans (congrFun S.direction_eq x).symm

/-- **Fields with one direction** in the two frames have one degree. -/
theorem degree_eq_of_direction {u u' : P.Field} (hu : IsEndField d.isFrame d.endField u)
    (hu' : IsEndField S.isFrame d.endField u')
    (h : direction S.isFrame u' = direction d.isFrame u) (j : Fin n) :
    IsTuraevClass.degree P.orientation S.isFrame (d.circleMap j) u' =
      IsTuraevClass.degree P.orientation d.isFrame (d.circleMap j) u := by
  obtain ⟨K, hK, hK2⟩ := d.exists_isCompact_direction_two hu
  rw [d.degree_eq_integral hu, degree_eq_integral_of_horizontal P.orientation d.isFrame
    d.orientation_eq S.isFrame (d.contMDiff_circleMap j) hu'.contMDiff hu'.ne_zero hK
    (h ▸ hK2), h]
  rfl

end Shift

/-- Where the reference is constant, reading moves a configuration at most six times as far. -/
private theorem norm_read_sub_le {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : ∀ i k, |A i k| ≤ 2)
    (p : ℍ[ℝ] × (Fin 3 → ℝ)) (s : ℍ[ℝ]) :
    ‖((p.1, A *ᵥ p.2) : ℍ[ℝ] × (Fin 3 → ℝ)) - (s, 0)‖ ≤ 6 * ‖p - (s, 0)‖ := by
  have h1 : ‖p.1 - s‖ ≤ ‖p - (s, 0)‖ := norm_fst_le (p - (s, 0))
  have h2 : ‖p.2‖ ≤ ‖p - (s, 0)‖ :=
    (congrArg norm (sub_zero p.2)).symm.trans_le (norm_snd_le (p - (s, 0)))
  refine max_le ?_ ?_
  · show ‖p.1 - s‖ ≤ _
    linarith [norm_nonneg (p - (s, 0))]
  · show ‖A *ᵥ p.2 - 0‖ ≤ _
    rw [sub_zero, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Real.norm_eq_abs]
    show |∑ k, A i k * p.2 k| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
      (g := fun _ => 2 * ‖p - (s, 0)‖) fun k _ => ?_).trans ?_)
    · rw [abs_mul]
      exact mul_le_mul (hA i k)
        (((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm p.2 k)).trans h2)
        (abs_nonneg _) zero_le_two
    · simp only [Fin.sum_univ_three]
      linarith

/-- Square means on the ends of configurations read in the frame of the datum. -/
private theorem eLpNorm_read_end_le (S : d.Shift)
    (hν : frameVolume d.frame ≤ ENNReal.ofReal 2 • frameVolume S.frame)
    (hN : ∀ x i k, |frameMatrix S.isFrame d.frame x i k| ≤ 2)
    (f : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)) {A : Set P.carrier} (hA : MeasurableSet A)
    (hA0 : ∀ x ∈ A, 0 < d.exhaustion x) :
    eLpNorm (fun x => ((f x).1, frameMatrix S.isFrame d.frame x *ᵥ (f x).2) - d.reference x) 2
        ((frameVolume d.frame).restrict A) ≤
      12 * eLpNorm (fun x => f x - d.reference x) 2 ((frameVolume S.frame).restrict A) := by
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := 6)
    (g := fun x => f x - d.reference x) (ae_restrict_of_forall_mem hA fun x hx => ?_) 2).trans ?_
  · rw [d.reference_eq (hA0 x hx), ← NNReal.coe_le_coe]
    push_cast
    exact norm_read_sub_le (hN x) _ _
  · refine (mul_le_mul' le_rfl (eLpNorm_le_two_mul ((Measure.restrict_mono subset_rfl hν).trans_eq
      (Measure.restrict_smul _ _ _)) _)).trans (le_of_eq ?_)
    rw [← mul_assoc]
    norm_num

/-- The curvature, from the residual of the equations, the perturbation and the spinor. -/
private theorem abs_curvature_le {e : Fin 3 → P.Field}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {u : P.Field}
    {x : P.carrier} (hn : direction he u x 0 ^ 2 + direction he u x 1 ^ 2 +
      direction he u x 2 ^ 2 = 1) (η : P.TwoForm)
    (J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) (k : Fin 3) :
    |curvature he u x J.1.2 (fun i => (J.2 i).2) (k + 1) (k + 2)| ≤
      ‖seibergWittenAt he u η x J‖ + |η x ![e (k + 1) x, e (k + 2) x]| + ‖J.1.1‖ ^ 2 / 4 := by
  have h2 : |(seibergWittenAt he u η x J).2 k| ≤ ‖seibergWittenAt he u η x J‖ :=
    (norm_le_pi_norm (seibergWittenAt he u η x J).2 k).trans (norm_snd_le _)
  have hval : (seibergWittenAt he u η x J).2 k =
      (1 / 2) * (-(1 / 2) * cliffordCLM k J.1.1 (J.1.1 * imQ (direction he u x))) -
        (curvature he u x J.1.2 (fun i => (J.2 i).2) (k + 1) (k + 2) +
          η x ![e (k + 1) x, e (k + 2) x]) := by
    rw [← im_quadratic_eq_cliffordCLM]
    rfl
  have hβ : |cliffordCLM k J.1.1 (J.1.1 * imQ (direction he u x))| ≤ ‖J.1.1‖ ^ 2 := by
    refine abs_le_of_sq_le_sq ?_ (sq_nonneg _)
    refine (Finset.single_le_sum (f := fun k =>
      cliffordCLM k J.1.1 (J.1.1 * imQ (direction he u x)) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ k)).trans_eq ?_
    rw [sum_cliffordCLM_sq hn]
    ring
  rw [abs_le] at hβ h2 ⊢
  constructor <;>
    linarith [le_abs_self (η x ![e (k + 1) x, e (k + 2) x]),
      neg_abs_le (η x ![e (k + 1) x, e (k + 2) x])]

/-- A continuous function is square integrable on a compact set. -/
private theorem eLpNorm_restrict_ne_top {W : Type*} [NormedAddCommGroup W] {g : P.carrier → W}
    (hg : Continuous g) {K : Set P.carrier} (hK : IsCompact K) :
    eLpNorm g 2 ((frameVolume d.frame).restrict K) ≠ ⊤ := by
  have := isLocallyFiniteMeasure_frameVolume d.isFrame
  have : Fact (frameVolume d.frame K < ⊤) := ⟨hK.measure_lt_top⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.eLpNorm_ne_top (MemLp.of_bound hg.aestronglyMeasurable C
    (ae_restrict_of_forall_mem hK.measurableSet hC))

/-- **A sequence of monopoles of data tending to the datum** below a level has a subsequence
conjugate to monopoles of fields with the direction of one field of the datum, which read in the
frame of the datum almost solve its equations, with bounded spinors and uniform square means. -/
theorem exists_subseq_nearby (hP : P.numEnds ≠ 0) {S : ℕ → d.Shift}
    (hw : ∀ ε > 0, ∀ᶠ m in atTop, ∀ x i, |(S m).weight x i| ≤ ε ∧
      ∀ k, |frameDeriv d.frame k (fun y => (S m).weight y i) x| ≤ ε)
    (hη : ∀ ε > 0, ∀ᶠ m in atTop, ∀ x (k : Fin 3),
      |(S m).form x ![d.frame (k + 1) x, d.frame (k + 2) x] -
        d.form d.endField x ![d.frame (k + 1) x, d.frame (k + 2) x]| ≤ ε)
    {𝓛 : Fin P.numEnds → Set (Set (Fin 3 → ℝ))} (h𝓛 : ∀ i, HasSliceNets (𝓛 i)) {B : ℝ}
    (hctrl : ∀ᶠ m in atTop, ((S m).preData hP).IsControlled d.strength 𝓛 B) (c : ℝ)
    {u : ℕ → P.Field} {f : ℕ → P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hu : ∀ m, IsEndField (S m).isFrame d.endField (u m))
    (hf : ∀ m, IsEndMonopole (S m).isFrame (u m) (S m).form d.reference (f m))
    (hc : ∀ m, ∑ j, (S m).periods j *
      IsTuraevClass.degree P.orientation (S m).isFrame (d.circleMap j) (u m) ≤ c) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (v : P.Field) (v' : ℕ → P.Field)
      (w' : ℕ → P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)) (T M : ℝ) (C : ℝ≥0) (ρ ε : ℕ → ℝ),
      IsEndField d.isFrame d.endField v ∧
      (∀ x, T < d.exhaustion x → direction d.isFrame v x = direction d.isFrame d.endField x) ∧
      Tendsto ρ atTop (𝓝 0) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ m,
        IsEndField (S (φ m)).isFrame d.endField (v' m) ∧
        direction (S (φ m)).isFrame (v' m) = direction d.isFrame v ∧
        IsConjugate (S (φ m)).isFrame (u (φ m), f (φ m)) (v' m, w' m) ∧
        IsEndMonopole (S (φ m)).isFrame (v' m) (S (φ m)).form d.reference (w' m) ∧
        (∀ j, IsTuraevClass.degree P.orientation d.isFrame (d.circleMap j) v =
          IsTuraevClass.degree P.orientation (S (φ m)).isFrame (d.circleMap j) (u (φ m))) ∧
        let w := fun y => ((w' m y).1, frameMatrix (S (φ m)).isFrame d.frame y *ᵥ (w' m y).2)
        ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ w ∧
        (∀ x, ‖(w x).1‖ ≤ M) ∧
        MemLp (fun x => w x - d.reference x) 2 (frameVolume d.frame) ∧
        (∀ i, MemLp (fun x => frameDeriv d.frame i w x - frameDeriv d.frame i d.reference x) 2
          (frameVolume d.frame)) ∧
        eLpNorm (fun x => w x - d.reference x) 2 (frameVolume d.frame) ≤ C ∧
        (∀ k : ℕ, eLpNorm (fun x => w x - d.reference x) 2
          ((frameVolume d.frame).restrict {x | (k : ℝ) < d.exhaustion x}) ≤
            ENNReal.ofReal (ρ k)) ∧
        eLpNorm (fun x => seibergWittenAt d.isFrame v (d.form d.endField) x
            (w x, fun i => frameDeriv d.frame i w x)) 2 (frameVolume d.frame) ≤
          ENNReal.ofReal (ε m) := by
  classical
  have := isLocallyFiniteMeasure_frameVolume d.isFrame
  set τ := d.exhaustion
  set ν := frameVolume d.frame
  set η₀ := d.form d.endField
  have hτ : Continuous τ := d.contMDiff_exhaustion.continuous
  obtain ⟨E, M, T, tail, t, hM, hT, htail, ht, hrep⟩ :=
    exists_rate_representative (b := b) hP d.strength_pos h𝓛 B c
  obtain ⟨m₁, hm₁⟩ := (htail.eventually (gt_mem_nhds one_pos)).exists
  -- what holds far out in the sequence
  have hframes : ∀ᶠ m in atTop, ν ≤ ENNReal.ofReal 2 • frameVolume (S m).frame ∧
      ∀ x i k, |frameMatrix (S m).isFrame d.frame x i k| ≤ 2 := by
    filter_upwards [hw (1 / 12) (by norm_num)] with m hm
    have hbd := fun x => shiftFrame_bounds (S m).isFrame (x := x) fun i => (hm x i).1
    exact ⟨frameVolume_le_smul_of_frameRatio_le (S m).isFrame d.isFrame fun x => (hbd x).2.2.2,
      fun x => (hbd x).2.2.1⟩
  have hres : ∀ ε > 0, ∀ᶠ m in atTop, ∀ U u' f', IsEndField d.isFrame d.endField U →
      direction (S m).isFrame u' = direction d.isFrame U →
      (∀ x, 1 < τ x → direction d.isFrame U x = direction d.isFrame d.endField x) →
      IsEndMonopole (S m).isFrame u' (S m).form d.reference f' →
      IntegrableOn (fun x => ∑ i, ‖spinorDeriv (S m).isFrame u' x (f' x).2 (f' x).1
            (fun j => (frameDeriv (S m).frame j f' x).1) i‖ ^ 2
          + (‖(f' x).1‖ ^ 2 - 4 * d.strength) ^ 2 / 8
          + 2 * d.strength * normalBetaSq (direction (S m).isFrame u' x) (f' x).1)
        {x | 0 < τ x} (frameVolume (S m).frame) →
      ∫ x in {x | 0 < τ x}, (∑ i, ‖spinorDeriv (S m).isFrame u' x (f' x).2 (f' x).1
            (fun j => (frameDeriv (S m).frame j f' x).1) i‖ ^ 2
          + (‖(f' x).1‖ ^ 2 - 4 * d.strength) ^ 2 / 8
          + 2 * d.strength * normalBetaSq (direction (S m).isFrame u' x) (f' x).1)
        ∂frameVolume (S m).frame ≤ E →
      ∫ x in {x | τ x ≤ 0}, (∑ i, ‖spinorDeriv (S m).isFrame u' x (f' x).2 (f' x).1
            (fun j => (frameDeriv (S m).frame j f' x).1) i‖ ^ 2 + ‖(f' x).1‖ ^ 4)
        ∂frameVolume (S m).frame ≤ E →
      eLpNorm (fun x => seibergWittenAt d.isFrame U η₀ x
        (((f' x).1, frameMatrix (S m).isFrame d.frame x *ᵥ (f' x).2), fun i =>
          frameDeriv d.frame i
            (fun y => ((f' y).1, frameMatrix (S m).isFrame d.frame y *ᵥ (f' y).2)) x)) 2 ν ≤
        ENNReal.ofReal ε := by
    intro ε hε
    filter_upwards [d.eventually_residual_le hP hw hη 1 E (ε ^ 2) (by positivity)] with m hm U u'
      f' hU hUd hout hf' hi hI hK
    obtain ⟨hmem, hle⟩ := hm U u' f' hU hUd hout hf' hi hI hK
    rw [d.form_eq hP U] at hmem hle
    rw [hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.2 ⟨hε.le, hle⟩
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (hctrl.and (hframes.and ((d.eventually_read_le hw 1 one_pos).and (hres 1 one_pos))))
  -- the representatives
  choose v₁ f₁ v₂ f₂ hv₁ hf₁ hd₁ hi hI hK h₀₂ h₁₂ hv₂ hf₂ hd₂ hψ hrate using fun k =>
    hrep ((S (k + N₀)).preData hP) (hN₀ _ le_add_self).1 (u (k + N₀)) (f (k + N₀))
      (hu _) (hf _) (hc _)
  choose U hU hUd using fun k => (S (k + N₀)).exists_direction_eq (hv₁ k)
  choose V hV hVd using fun k => (S (k + N₀)).exists_direction_eq (hv₂ k)
  have hν : ∀ k, ν ≤ ENNReal.ofReal 2 • frameVolume (S (k + N₀)).frame := fun k =>
    (hN₀ _ le_add_self).2.1.1
  have hN : ∀ k x i l, |frameMatrix (S (k + N₀)).isFrame d.frame x i l| ≤ 2 := fun k =>
    (hN₀ _ le_add_self).2.1.2
  have hmono : ∀ k, IsEndMonopole (S (k + N₀)).isFrame (v₂ k) (S (k + N₀)).form d.reference
      (f₂ k) := hf₂
  set W : ℕ → P.carrier → ℍ[ℝ] × (Fin 3 → ℝ) := fun k y =>
    ((f₂ k y).1, frameMatrix (S (k + N₀)).isFrame d.frame y *ᵥ (f₂ k y).2)
  have hWs : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ (W k) := fun k =>
    contMDiff_read d.isFrame (S (k + N₀)).isFrame (hmono k).contMDiff
  have hdirs : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction d.isFrame (V k)) := fun k =>
    contMDiff_direction d.isFrame (V k) (hV k).contMDiff (hV k).ne_zero
  have hunit : ∀ k x, direction d.isFrame (V k) x ⬝ᵥ direction d.isFrame (V k) x = 1 := fun k x =>
    dotProduct_direction_self d.isFrame (V k) ((hV k).ne_zero x)
  have hVout : ∀ k x, T < τ x → direction d.isFrame (V k) x = direction d.isFrame d.endField x :=
    fun k x hx => by
      rw [hVd k]
      exact (hd₂ k x hx).trans (congrFun (S (k + N₀)).direction_eq x)
  have hUout : ∀ k x, 1 < τ x → direction d.isFrame (U k) x = direction d.isFrame d.endField x :=
    fun k x hx => by
      rw [hUd k]
      exact (hd₁ k x hx).trans (congrFun (S (k + N₀)).direction_eq x)
  -- the residuals of the representatives
  set R : ℕ → ℝ≥0∞ := fun k => eLpNorm (fun x => seibergWittenAt d.isFrame (V k) η₀ x
    (W k x, fun i => frameDeriv d.frame i (W k) x)) 2 ν
  have hRle : ∀ k, R k ≤ eLpNorm (fun x => seibergWittenAt d.isFrame (U k) η₀ x
      (((f₁ k x).1, frameMatrix (S (k + N₀)).isFrame d.frame x *ᵥ (f₁ k x).2), fun i =>
        frameDeriv d.frame i
          (fun y => ((f₁ k y).1, frameMatrix (S (k + N₀)).isFrame d.frame y *ᵥ (f₁ k y).2)) x))
      2 ν := fun k => (eLpNorm_congr_norm_ae (ae_of_all _ fun x =>
    IsConjugate.norm_seibergWittenAt
      (contMDiff_direction d.isFrame (U k) (hU k).contMDiff (hU k).ne_zero)
      (fun y => dotProduct_direction_self d.isFrame (U k) ((hU k).ne_zero y))
      (contMDiff_read d.isFrame (S (k + N₀)).isFrame (hf₁ k).contMDiff)
      ((h₁₂ k).read (hUd k).symm (hVd k).symm) η₀ x)).le
  have hres1 : ∀ k, R k ≤ ENNReal.ofReal 1 := fun k =>
    (hRle k).trans ((hN₀ (k + N₀) le_add_self).2.2.2 (U k) (v₁ k) (f₁ k) (hU k) (hUd k).symm
      (hUout k) (hf₁ k) (hi k) (hI k) (hK k))
  have hR : Tendsto R atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
      rcases eq_or_ne ε ⊤ with rfl | hε'
      · exact ⟨1, one_pos, le_top⟩
      · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' hε', (ENNReal.ofReal_toReal hε').le⟩
    filter_upwards [(tendsto_add_atTop_nat N₀).eventually (hres δ hδ)] with k hk
    exact ((hRle k).trans (hk (U k) (v₁ k) (f₁ k) (hU k) (hUd k).symm (hUout k) (hf₁ k) (hi k)
      (hI k) (hK k))).trans hδε
  -- one field
  set a : ℕ → P.carrier → Fin 3 → ℝ := fun k x => (W k x).2
  have hsnd : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (a k) := fun k =>
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp (hWs k)
  set V₁ := {x | T + m₁ < τ x}
  set F := {x | T + m₁ + 1 ≤ τ x}
  have hFc : IsCompact (interior F)ᶜ := by
    refine (d.isCompact_le (T + m₁ + 1)).of_isClosed_subset isOpen_interior.isClosed_compl ?_
    intro x hx
    by_contra h
    exact hx (interior_maximal (show {y | T + m₁ + 1 < τ y} ⊆ F from
      fun y (hy : T + m₁ + 1 < τ y) => hy.le) (isOpen_lt continuous_const hτ)
      (show T + m₁ + 1 < τ x from lt_of_not_ge h))
  have htailW : ∀ k (m : ℕ), eLpNorm (fun x => W k x - d.reference x) 2
      (ν.restrict {x | T + m < τ x}) ≤ 12 * tail m := fun k m => by
    refine (d.eLpNorm_read_end_le (S (k + N₀)) (hν k) (hN k) (f₂ k)
      (isOpen_lt continuous_const hτ).measurableSet fun x (hx : T + m < τ x) => ?_).trans
        (mul_le_mul' le_rfl (hrate k m).1)
    show 0 < τ x
    linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
  obtain ⟨Q, j, L, C₁, hQ, -, hL, hg⟩ := exists_infinite_conjugate (he := d.isFrame) (u := V)
    (V := V₁) (F := F) (isOpen_lt continuous_const hτ) (isClosed_le continuous_const hτ)
    (fun x (hx : T + m₁ + 1 ≤ τ x) => show T + m₁ < τ x by linarith) hFc hdirs hunit hsnd
    (fun k x (hx : T + m₁ < τ x) => by
      have h : T < τ x := lt_of_le_of_lt (le_add_of_nonneg_right (Nat.cast_nonneg _)) hx
      rw [hVout k x h, hVout 0 x h])
    (fun K hK => by
      set g := fun x => ∑ l : Fin 3, |η₀ x ![d.frame (l + 1) x, d.frame (l + 2) x]| + M ^ 2 / 4
      have hgc : Continuous g := (continuous_finsetSum _ fun l _ =>
        (IsSmoothForm.contMDiff_apply_vectorFields (d.isSmoothForm_form d.endField)
          (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame (l + 1))
          (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame (l + 2))).continuous.abs).add
        continuous_const
      refine ⟨(ENNReal.ofReal 1 + eLpNorm g 2 (ν.restrict K)).toNNReal, fun k => ?_⟩
      rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.2
        ⟨ENNReal.ofReal_ne_top, d.eLpNorm_restrict_ne_top hgc hK⟩)]
      have hda : ∀ x i, frameDeriv d.frame i (a k) x = (frameDeriv d.frame i (W k) x).2 :=
        fun x i => frameDeriv_clm_apply d.frame i (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
          ((hWs k).mdifferentiableAt (by simp))
      have hη₀ : ∀ i l, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x =>
          η₀ x ![d.frame i x, d.frame l x] := fun i l =>
        IsSmoothForm.contMDiff_apply_vectorFields (d.isSmoothForm_form d.endField)
          (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame i)
          (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame l)
      set res := fun x => seibergWittenAt d.isFrame (V k) η₀ x
        (W k x, fun i => frameDeriv d.frame i (W k) x)
      have hresc : Continuous res :=
        continuous_seibergWittenAt_jet ⟨(hV k).contMDiff, (hV k).ne_zero⟩ hη₀ (hWs k)
      refine (eLpNorm_mono_real (g := fun x => ‖res x‖ + g x) fun x => ?_).trans
        ((eLpNorm_add_le hresc.norm.aestronglyMeasurable hgc.aestronglyMeasurable
          one_le_two).trans (add_le_add ?_ le_rfl))
      · have hg0 : 0 ≤ g x := add_nonneg (Finset.sum_nonneg fun l _ => abs_nonneg _) (by positivity)
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun l => ?_
        rw [Real.norm_eq_abs]
        have h := abs_curvature_le d.isFrame
          (by simpa [dotProduct, Fin.sum_univ_three, sq] using hunit k x) η₀
          (W k x, fun i => frameDeriv d.frame i (W k) x) l (u := V k)
        simp only [hda]
        refine h.trans ?_
        have h1 : |η₀ x ![d.frame (l + 1) x, d.frame (l + 2) x]| ≤
            ∑ l : Fin 3, |η₀ x ![d.frame (l + 1) x, d.frame (l + 2) x]| :=
          Finset.single_le_sum (f := fun l : Fin 3 =>
            |η₀ x ![d.frame (l + 1) x, d.frame (l + 2) x]|) (fun _ _ => abs_nonneg _)
            (Finset.mem_univ l)
        have h2 : ‖(W k x).1‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hψ k x) 2
        simp only [res, g]
        linarith
      · rw [eLpNorm_norm]
        exact (eLpNorm_restrict_le _ _ _ _).trans (hres1 k))
    ⟨24, fun k => by
      have h : (fun x i => a k x i - a 0 x i) = (fun x => (W k x).2 - (d.reference x).2) -
          fun x => (W 0 x).2 - (d.reference x).2 := by
        funext x i
        simp [a]
      have hb : ∀ k, eLpNorm (fun x => (W k x).2 - (d.reference x).2) 2 (ν.restrict V₁) ≤ 12 :=
        fun k => ((eLpNorm_mono fun x => by
          rw [← Prod.snd_sub]
          exact norm_snd_le _).trans (htailW k m₁)).trans
            (mul_le_of_le_one_right zero_le hm₁.le)
      have hm : ∀ k, AEStronglyMeasurable (fun x => (W k x).2 - (d.reference x).2)
          (ν.restrict V₁) := fun k => ((hsnd k).continuous.sub
            (continuous_snd.comp d.contMDiff_reference.continuous)).aestronglyMeasurable
      rw [h]
      exact ((eLpNorm_sub_le (hm k) (hm 0) one_le_two).trans
        (add_le_add (hb k) (hb 0))).trans (by norm_num)⟩
  choose! g hgs hgn hgL hgc hgb using hg
  set σ := Nat.nth (· ∈ Q)
  have hσ : StrictMono σ := Nat.nth_strictMono hQ
  have hσQ : ∀ m, σ m ∈ Q := Nat.nth_mem_of_infinite hQ
  choose v' hv' hv'd using fun m => (S (σ m + N₀)).exists_direction_shift_eq hP (hV j)
  set w' : ℕ → P.carrier → ℍ[ℝ] × (Fin 3 → ℝ) := fun m x =>
    ((f₂ (σ m) x).1 * g (σ m) x,
      (f₂ (σ m) x).2 + conjugationForm (S (σ m + N₀)).isFrame (v₂ (σ m)) (g (σ m)) x)
  have hconj : ∀ m, IsConjugate (S (σ m + N₀)).isFrame (v₂ (σ m), f₂ (σ m)) (v' m, w' m) :=
    fun m => ⟨g (σ m), hgs _ (hσQ m), hgn _ (hσQ m), fun x => by
      show imQ (direction (S (σ m + N₀)).isFrame (v' m) x) = star (g (σ m) x) *
        imQ (direction (S (σ m + N₀)).isFrame (v₂ (σ m)) x) * g (σ m) x
      rw [hv'd m, ← hVd (σ m)]
      exact hgc _ (hσQ m) x, fun x => rfl⟩
  have hw'm : ∀ m, IsEndMonopole (S (σ m + N₀)).isFrame (v' m) (S (σ m + N₀)).form d.reference
      (w' m) := fun m => by
    refine (hmono (σ m)).conjugate_of_eq_one
      (contMDiff_direction _ _ (hv₂ (σ m)).contMDiff (hv₂ (σ m)).ne_zero)
      (fun x => dotProduct_direction_self _ _ ((hv₂ (σ m)).ne_zero x)) (hgs _ (hσQ m))
      (hgn _ (hσQ m)) (fun x => ?_) hL (hgL _ (hσQ m))
    rw [hv'd m, ← hVd (σ m)]
    exact hgc _ (hσQ m) x
  set w : ℕ → P.carrier → ℍ[ℝ] × (Fin 3 → ℝ) := fun m y =>
    ((w' m y).1, frameMatrix (S (σ m + N₀)).isFrame d.frame y *ᵥ (w' m y).2)
  have hws : ∀ m, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ (w m) := fun m =>
    contMDiff_read d.isFrame (S (σ m + N₀)).isFrame (hw'm m).contMDiff
  have hwψ : ∀ m x, ‖(w m x).1‖ ≤ M := fun m x => by
    show ‖(f₂ (σ m) x).1 * g (σ m) x‖ ≤ M
    have h2 := (Quaternion.normSq_eq_norm_mul_self (g (σ m) x)).symm.trans (hgn _ (hσQ m) x)
    rw [norm_mul, show ‖g (σ m) x‖ = 1 by nlinarith [norm_nonneg (g (σ m) x)], mul_one]
    exact hψ _ x
  have hw2 : ∀ m x, (w m x).2 =
      a (σ m) x + conjugationForm d.isFrame (V (σ m)) (g (σ m)) x := fun m x => by
    show _ *ᵥ ((f₂ (σ m) x).2 + _) = _
    rw [Matrix.mulVec_add, frameMatrix_mulVec_conjugationForm (hVd (σ m)).symm]
  -- beyond the compact set the representatives are not moved
  obtain ⟨R₀, hR₀⟩ := (hL.image hτ).bddAbove
  obtain ⟨N₁, hN₁⟩ := exists_nat_ge (max R₀ T)
  set T' : ℝ := (N₁ : ℝ)
  have hwW : ∀ m x, T' < τ x → w m x = W (σ m) x := fun m x hx => by
    have hxL : x ∉ L := fun h => by
      linarith [hR₀ (mem_image_of_mem _ h), le_max_left R₀ T]
    have hev : g (σ m) =ᶠ[𝓝 x] fun _ => 1 :=
      eventually_of_mem (hL.isClosed.isOpen_compl.mem_nhds hxL) (hgL _ (hσQ m))
    refine Prod.ext ?_ ?_
    · show (f₂ (σ m) x).1 * g (σ m) x = _
      rw [hgL _ (hσQ m) x hxL, mul_one]
    · rw [hw2, conjugationForm_congr hev, conjugationForm_one, add_zero]
  have htailw : ∀ m (k : ℕ), eLpNorm (fun x => w m x - d.reference x) 2
      (ν.restrict {x | T' + k < τ x}) ≤ 12 * tail k := fun m k => by
    have hsub : {x | T' + k < τ x} ⊆ {x | T + k < τ x} := fun x (hx : T' + k < τ x) =>
      show T + k < τ x by linarith [le_max_right R₀ T]
    refine le_of_eq_of_le (eLpNorm_congr_ae (ae_restrict_of_forall_mem
      (isOpen_lt continuous_const hτ).measurableSet fun x (hx : T' + k < τ x) => ?_))
      ((eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl)).trans (htailW (σ m) k))
    simp only [hwW m x (by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k])]
  -- the square means
  set K' := {x | τ x ≤ T' + m₁}
  have hK' : IsCompact K' := d.isCompact_le _
  set q := fun x => M + ‖(d.reference x).1‖ + ‖a j x - (d.reference x).2‖
  have hqc : Continuous q := (continuous_const.add
    (continuous_fst.comp d.contMDiff_reference.continuous).norm).add
      ((hsnd j).continuous.sub (continuous_snd.comp d.contMDiff_reference.continuous)).norm
  set Ctot : ℝ≥0∞ := 12 + (C₁ + eLpNorm q 2 (ν.restrict K'))
  have hCtot : Ctot ≠ ⊤ := ENNReal.add_ne_top.2 ⟨by norm_num,
    ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top, d.eLpNorm_restrict_ne_top hqc hK'⟩⟩
  have hbound : ∀ m, eLpNorm (fun x => w m x - d.reference x) 2 ν ≤ Ctot := fun m => by
    have hwc : Continuous fun x => w m x - d.reference x :=
      (hws m).continuous.sub d.contMDiff_reference.continuous
    set p := fun x i => a (σ m) x i + conjugationForm d.isFrame (V (σ m)) (g (σ m)) x i - a j x i
    have hpc : Continuous p := continuous_pi fun i => (((continuous_apply i).comp
      (hsnd (σ m)).continuous).add ((continuous_apply i).comp
        (contMDiff_conjugationForm (hdirs (σ m)) (hgs _ (hσQ m))).continuous)).sub
          ((continuous_apply i).comp (hsnd j).continuous)
    rw [← indicator_compl_add_self K' fun x => w m x - d.reference x]
    refine (eLpNorm_add_le (hwc.aestronglyMeasurable.indicator hK'.measurableSet.compl)
      (hwc.aestronglyMeasurable.indicator hK'.measurableSet) one_le_two).trans ?_
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hK'.measurableSet.compl,
      eLpNorm_indicator_eq_eLpNorm_restrict hK'.measurableSet]
    refine add_le_add ?_ ?_
    · rw [show K'ᶜ = {x | T' + m₁ < τ x} from ext fun x => by simp [K']]
      exact (htailw m m₁).trans (mul_le_of_le_one_right zero_le hm₁.le)
    · refine (eLpNorm_mono_real (g := fun x => ‖p x‖ + q x) fun x => ?_).trans
        ((eLpNorm_add_le hpc.norm.aestronglyMeasurable hqc.aestronglyMeasurable one_le_two).trans
          (add_le_add ?_ le_rfl))
      · refine max_le ?_ ?_
        · show ‖(w m x).1 - (d.reference x).1‖ ≤ _
          simp only [q]
          linarith [norm_sub_le (w m x).1 (d.reference x).1, hwψ m x, norm_nonneg (p x),
            norm_nonneg (a j x - (d.reference x).2)]
        · show ‖(w m x).2 - (d.reference x).2‖ ≤ _
          rw [show (w m x).2 - (d.reference x).2 = p x + (a j x - (d.reference x).2) from by
            funext i
            simp [hw2, p]]
          simp only [q]
          linarith [norm_add_le (p x) (a j x - (d.reference x).2),
            norm_nonneg (d.reference x).1, hM]
      · rw [eLpNorm_norm]
        exact (eLpNorm_restrict_le _ _ _ _).trans (hgb _ (hσQ m))
  set ρ : ℕ → ℝ := fun k =>
    if N₁ ≤ k then (min (12 * tail (k - N₁)) Ctot).toReal else Ctot.toReal
  have hρ : Tendsto ρ atTop (𝓝 0) := by
    have h0 : Tendsto (fun k => 12 * tail (k - N₁)) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul (a := 12) (htail.comp (tendsto_sub_atTop_nat N₁))
        (Or.inr (by norm_num))
    have h1 : Tendsto (fun k => min (12 * tail (k - N₁)) Ctot) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
        (fun _ => zero_le) fun _ => min_le_left _ _
    refine ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1).congr' ?_
    filter_upwards [eventually_ge_atTop N₁] with k hk
    simp [ρ, hk]
  refine ⟨fun m => σ m + N₀, fun m m' h => Nat.add_lt_add_right (hσ h) _, V j, v', w', T, M,
    Ctot.toNNReal, ρ, fun m => (R (σ m)).toReal, hV j, hVout j, hρ,
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hR.comp hσ.tendsto_atTop),
    fun m => ⟨hv' m, hv'd m, (h₀₂ (σ m)).trans (hconj m), hw'm m, fun i => ?_, hws m, hwψ m, ?_⟩⟩
  · rw [← (S (σ m + N₀)).degree_eq_of_direction (hV j) (hv' m) (hv'd m)]
    exact (((S (σ m + N₀)).preData hP).degree_eq_of_isConjugate
      (p := ⟨(u (σ m + N₀), f (σ m + N₀)), hu _, hf _⟩) (q := ⟨(v' m, w' m), hv' m, hw'm m⟩)
      ((h₀₂ (σ m)).trans (hconj m)) i).symm
  · obtain ⟨hm1, hm2⟩ := ((hN₀ (σ m + N₀) le_add_self).2.2.1 (w' m) (hw'm m).contMDiff
      (hw'm m).memLp_sub (hw'm m).memLp_frameDeriv_sub).1
    refine ⟨hm1, hm2, (hbound m).trans (ENNReal.coe_toNNReal hCtot).ge, fun k => ?_, ?_⟩
    · by_cases hk : N₁ ≤ k
      · simp only [ρ, if_pos hk]
        rw [ENNReal.ofReal_toReal (min_lt_of_right_lt hCtot.lt_top).ne]
        refine le_min ?_ ((eLpNorm_restrict_le _ _ _ _).trans (hbound m))
        refine le_trans (eLpNorm_mono_measure _ (Measure.restrict_mono (fun x hx => ?_) le_rfl))
          (htailw m (k - N₁))
        show (N₁ : ℝ) + ((k - N₁ : ℕ) : ℝ) < τ x
        rw [Nat.cast_sub hk, add_sub_cancel]
        exact hx
      · simp only [ρ, if_neg hk]
        rw [ENNReal.ofReal_toReal hCtot]
        exact (eLpNorm_restrict_le _ _ _ _).trans (hbound m)
    · rw [ENNReal.ofReal_toReal ((hres1 (σ m)).trans_lt ENNReal.ofReal_lt_top).ne]
      exact (eLpNorm_congr_norm_ae (ae_of_all _ fun x => IsConjugate.norm_seibergWittenAt
        (hdirs (σ m)) (hunit (σ m)) (hWs (σ m))
        ((hconj m).read (hVd (σ m)).symm (hv'd m)) η₀ x)).le

end SeibergWitten.TorsionSide.TorusManifold.PreData

end
