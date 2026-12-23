/-
The subsequence along which the necks and the phases of the capping converge.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.Middle
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.PeriodicPhases
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.UnitaryCap
import Canon.Lemmas.SeibergWitten.Cylinder.EndLimit.Windows

/-!
# The subsequence

Monopoles of longer and longer necks with bounded curvature on the seams are close to the constant
solution in the unitary gauge at a fixed depth.  Along a subsequence their fields there converge in
windows at every depth, their gauge images converge off a strip, and the angular forms of these
gauge transformations against the phases are differentials of periodic phases, which converge.

## Main definitions

* `SeibergWitten.Cylinder.IsUnitarySequence`: a sequence with these properties.

## Main results

* `SeibergWitten.Cylinder.exists_shifted_field`: the fields read in the chart of a fixed neck.
* `SeibergWitten.Cylinder.exists_isUnitarySequence`: the subsequence.
-/

open scoped Manifold ContDiff Quaternion Topology ComplexConjugate
open Set Filter Quaternion Manifold MeasureTheory Module
open Manifold.FrameHodge Manifold.SobolevEmbedding

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.Cylinder

private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {V : Set M} {τ : M → ℝ}

/-- Near a point outside the thinner strip the field in the unitary gauge read on the shorter neck
is that read on the longer one, shifted. -/
theorem readingUnitaryField_eventuallyEq_shift (r : ℝ) (v : M → C₇) (Φ : (Fin 3 → ℝ) → M)
    {m n : ℝ} (hm : 4 ≤ m) (hmn : m ≤ n) {y : Fin 3 → ℝ} (hy : |y 2| < neckLength m)
    (h : 1 / m < |neckTime (cappedProfile m) (y 2)|) :
    readingUnitaryField he u r (neckChart Φ m) v =ᶠ[𝓝 y] fun z =>
      readingUnitaryField he u r (neckChart Φ n) v
        (z + Pi.single 2 ((if 0 ≤ y 2 then 1 else -1) * (neckLength n - neckLength m))) := by
  filter_upwards [(neckChart_eventuallyEq_shift Φ hm hmn hy h).eventually_nhds] with z hz
  simp only [readingUnitaryField]
  rw [← unitaryField_comp_add]
  exact (unitaryField_congr (EventuallyEq.fun_comp hz fun x => (flatReading he u v x).1)
    (by rw [hz.self_of_nhds])).symm

/-- The field of a longer neck, shifted, is that of the unitary gauge of the shorter one near the
points at some depth outside its thinner strip. -/
theorem shift_eventuallyEq_readingUnitaryField {Φ : (Fin 3 → ℝ) → M} {r D : ℝ} {m n : ℝ}
    (hD : 0 ≤ D) (hm : 4 ≤ m) (hmn : m ≤ n) {v : M → C₇} {W : (Fin 3 → ℝ) → C₇}
    (heq : ∀ y : Fin 3 → ℝ, |y 2| < neckLength n - D →
      W =ᶠ[𝓝 y] readingUnitaryField he u r (neckChart Φ n) v)
    {y : Fin 3 → ℝ} (hy : |y 2| < neckLength m - D)
    (h : 1 / m < |neckTime (cappedProfile m) (y 2)|) {c : ℝ}
    (hc : c = (if 0 ≤ y 2 then (1 : ℝ) else -1) * (neckLength n - neckLength m)) :
    |(y + Pi.single 2 c : Fin 3 → ℝ) 2| < neckLength n - D ∧
      (fun z => W (z + Pi.single 2 c)) =ᶠ[𝓝 y] readingUnitaryField he u r (neckChart Φ m) v := by
  have hy' : |(y + Pi.single 2 c : Fin 3 → ℝ) 2| < neckLength n - D := by
    obtain ⟨h3, h4⟩ := abs_lt.1 hy
    have h5 : neckLength m - stripDepth m < |y 2| :=
      not_le.1 fun h' => (not_le.2 h) ((abs_neckTime_le_iff hm le_rfl).2 h')
    have h7 := stripDepth_le_neckLength (hm.trans hmn)
    have h8 := stripDepth_le_stripDepth (by linarith : (0 : ℝ) < m) hmn
    simp only [Pi.add_apply, Pi.single_eq_same, hc]
    split_ifs with h0
    · rw [abs_of_nonneg h0] at h5
      rw [abs_lt]
      constructor <;> linarith
    · rw [abs_of_neg (not_le.1 h0)] at h5
      rw [abs_lt]
      constructor <;> linarith
  have hsh := readingUnitaryField_eventuallyEq_shift (he := he) (u := u) r v Φ hm hmn
    (show |y 2| < neckLength m by linarith) h
  rw [← hc] at hsh
  exact ⟨hy', EventuallyEq.trans (((continuous_id.add continuous_const).tendsto y).eventually
    (heq _ hy')) hsh.symm⟩

/-- **The fields of longer necks read in the chart of a fixed neck**: on a window at depths
between a fixed one and that of the strip they are translates of periodic fields, uniformly small
and convergent with their differentials. -/
theorem exists_shifted_field {Φ : (Fin 3 → ℝ) → M} {A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}
    (hA2 : ∀ y, A y 2 = y 2) {r D δ : ℝ} {n : ℕ → ℝ} {v : ℕ → M → C₇}
    {W : ℕ → (Fin 3 → ℝ) → C₇} (hW : ∀ k, ContDiff ℝ 2 (W k))
    (heq : ∀ k (y : Fin 3 → ℝ), |y 2| < neckLength (n k) - D →
      W k =ᶠ[𝓝 y] readingUnitaryField he u r (neckChart Φ (n k)) (v k))
    (hδ : ∀ k (y : Fin 3 → ℝ), |y 2| < neckLength (n k) - D → pairing (W k y) (W k y) ≤ δ)
    (hwin : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ p d R : ℝ, 0 ≤ R → D + 4 ≤ d - R →
      SquareMeanCauchy (volume.restrict (A '' neckBox (p - R) (p + R)))
          (fun k y => W k (y + Pi.single 2 (s * (neckLength (n k) - d) - p))) ∧
        SquareMeanCauchy (volume.restrict (A '' neckBox (p - R) (p + R)))
          fun k => fderiv ℝ fun y => W k (y + Pi.single 2 (s * (neckLength (n k) - d) - p)))
    (hD : 0 ≤ D) {m : ℝ} (hm : 4 ≤ m) (hn : ∀ k, m ≤ n k) {p R : ℝ} (hR : 0 ≤ R)
    (hrange : ∀ t ∈ Icc (p - R) (p + R), D + 4 ≤ neckLength m - |t| ∧
      neckLength m - |t| < stripDepth m) :
    ∃ (O : Set (Fin 3 → ℝ)) (W' : ℕ → (Fin 3 → ℝ) → C₇), IsOpen O ∧
      A '' neckBox (p - R) (p + R) ⊆ O ∧
      (∀ y ∈ O, |y 2| < neckLength m - D ∧ 1 / m < |neckTime (cappedProfile m) (y 2)|) ∧
      (∀ k, ContDiff ℝ 2 (W' k)) ∧
      (∀ k, ∀ y ∈ O, W' k =ᶠ[𝓝 y] readingUnitaryField he u r (neckChart Φ m) (v k)) ∧
      (∀ k, ∀ y ∈ O, pairing (W' k y) (W' k y) ≤ δ) ∧
      SquareMeanCauchy (volume.restrict (A '' neckBox (p - R) (p + R))) W' ∧
      SquareMeanCauchy (volume.restrict (A '' neckBox (p - R) (p + R))) fun k =>
        fderiv ℝ (W' k) := by
  set ℓ := neckLength m
  have hmℓ : stripDepth m ≤ ℓ := stripDepth_le_neckLength hm
  set s : ℝ := if 0 ≤ p then 1 else -1
  have hs : s = 1 ∨ s = -1 := by
    by_cases h : 0 ≤ p <;> simp [s, h]
  have hsgn : ∀ t ∈ Icc (p - R) (p + R), s * t = |t| := by
    intro t ht
    have h0 : (0 : ℝ) ∉ Icc (p - R) (p + R) := fun h0 => by
      have := (hrange 0 h0).2
      rw [abs_zero] at this
      linarith
    by_cases hp : 0 ≤ p <;> simp only [s, hp, if_true, if_false]
    · rw [one_mul, abs_of_pos (not_le.1 fun h => h0 ⟨by linarith [ht.1], by linarith⟩)]
    · rw [abs_of_neg (not_le.1 fun h => h0 ⟨by linarith [not_le.1 hp], by linarith [ht.2]⟩)]
      ring
  refine ⟨{y | |y 2| < ℓ - D ∧ ℓ - stripDepth m < s * y 2},
    fun k y => W k (y + Pi.single 2 (s * (neckLength (n k) - ℓ))), ?_, ?_, ?_⟩
  · exact (isOpen_lt (continuous_apply 2).abs continuous_const).inter
      (isOpen_lt (g := fun y : Fin 3 → ℝ => s * y 2) continuous_const (by fun_prop))
  · rintro _ ⟨y, hy, rfl⟩
    have ht := (mem_neckBox.1 hy).2.2
    simp only [mem_ofPred_eq, hA2, hsgn _ ht]
    exact ⟨by linarith [(hrange _ ht).1], by linarith [(hrange _ ht).2]⟩
  have hout : ∀ y : Fin 3 → ℝ, |y 2| < ℓ - D → ℓ - stripDepth m < s * y 2 →
      1 / m < |neckTime (cappedProfile m) (y 2)| ∧ ∀ k,
        |(y + Pi.single 2 (s * (neckLength (n k) - ℓ)) : Fin 3 → ℝ) 2| < neckLength (n k) - D ∧
        (fun z => W k (z + Pi.single 2 (s * (neckLength (n k) - ℓ)))) =ᶠ[𝓝 y]
          readingUnitaryField he u r (neckChart Φ m) (v k) := by
    intro y h1 h2
    have habs : s * y 2 ≤ |y 2| := by
      rcases hs with h | h <;> rw [h] <;> linarith [le_abs_self (y 2), neg_abs_le (y 2)]
    have h3 : 1 / m < |neckTime (cappedProfile m) (y 2)| :=
      lt_of_not_ge fun h => by linarith [(abs_neckTime_le_iff hm le_rfl).1 h]
    refine ⟨h3, fun k => shift_eventuallyEq_readingUnitaryField hD hm (hn k) (heq k) h1 h3 ?_⟩
    congr 1
    rcases hs with h | h <;> rw [h] at h2 ⊢ <;> split_ifs <;> linarith
  refine ⟨fun y hy => ⟨hy.1, (hout y hy.1 hy.2).1⟩,
    fun k => (hW k).comp (contDiff_id.add contDiff_const),
    fun k y hy => ((hout y hy.1 hy.2).2 k).2, fun k y hy => hδ k _ ((hout y hy.1 hy.2).2 k).1, ?_⟩
  have hd : D + 4 ≤ ℓ - s * p - R := by
    rcases le_or_gt 0 p with hp | hp
    · have := (hrange (p + R) ⟨by linarith, le_rfl⟩).1
      rw [abs_of_nonneg (by linarith)] at this
      simp only [s, if_pos hp]
      linarith
    · have := (hrange (p - R) ⟨le_rfl, by linarith⟩).1
      rw [abs_of_neg (by linarith)] at this
      simp only [s, if_neg (not_le.2 hp)]
      linarith
  have hshift : ∀ k, s * (neckLength (n k) - (ℓ - s * p)) - p = s * (neckLength (n k) - ℓ) :=
    fun k => by rcases hs with h | h <;> rw [h] <;> ring
  simpa only [hshift] using hwin s hs p (ℓ - s * p) R hR hd

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {ι : Type*} {U : ι → Set M} {Φ : ι → (Fin 3 → ℝ) → M} {L : ι → AddSubgroup (Fin 3 → ℝ)}
  {A : ι → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)}

/-- A sequence of monopoles of necks of parameters at least `N 9`, in gauge images which converge
off the level `5`, with the fields `W` in the unitary gauge of the necks and the phases `θ` of the
gauge transformations against those of the monopoles. -/
structure IsUnitarySequence (hU : IsCollar he u V τ) (Φ : ι → (Fin 3 → ℝ) → M)
    (A : ι → (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ)) (r D δ : ℝ) (N : ℕ → ℕ) (n : ℕ → ℝ)
    (v : ℕ → M → C₇) (g : ℕ → M → ℂ) (W : ι → ℕ → (Fin 3 → ℝ) → C₇)
    (θ : ι → ℕ → (Fin 3 → ℝ) → ℝ) : Prop where
  /-- The levels are at least four. -/
  four_le : ∀ i, 4 ≤ N i
  /-- They increase. -/
  strictMono : StrictMono N
  /-- Their depths are apart. -/
  gap : ∀ i, stripDepth (N i) + 5 ≤ stripDepth (N (i + 1))
  /-- The depth of closeness is not negative. -/
  nonneg : 0 ≤ D
  /-- The levels are deeper than it. -/
  depth_le : D + 5 ≤ stripDepth (N 0)
  /-- The necks are at least as long as that of the last level. -/
  le_param : ∀ k, (N 9 : ℝ) ≤ n k
  /-- They get longer. -/
  tendsto : Tendsto n atTop atTop
  /-- The configurations are smooth. -/
  contMDiff_config : ∀ k, ContMDiff I 𝓘(ℝ, C₇) ∞ (v k)
  /-- The gauge transformations are smooth. -/
  contMDiff_gauge : ∀ k, ContMDiff I 𝓘(ℝ, ℂ) ∞ (g k)
  /-- They are circle valued. -/
  norm_gauge : ∀ k x, ‖g k x‖ = 1
  /-- The phases are defined in the strip of the first level. -/
  alphaSq_ne_zero : ∀ k, ∀ x ∈ V, |τ x| < 1 / N 0 → alphaSq (flatReading he u (v k) x).1 ≠ 0
  /-- The fields are twice differentiable. -/
  contDiff_field : ∀ a k, ContDiff ℝ 2 (W a k)
  /-- They are those of the unitary gauge of the necks. -/
  field_eq : ∀ a k (y : Fin 3 → ℝ), |y 2| < neckLength (n k) - D →
    W a k =ᶠ[𝓝 y] readingUnitaryField he u r (neckChart (Φ a) (n k)) (v k)
  /-- They are small. -/
  pairing_le : ∀ a k (y : Fin 3 → ℝ), |y 2| < neckLength (n k) - D →
    pairing (W a k y) (W a k y) ≤ δ
  /-- Their energy far from the ends is uniformly small. -/
  tail : ∀ a, ∀ ε > 0, ∃ T₀ : ℝ, ∀ k, T₀ ≤ neckLength (n k) →
    neckEnergy (A a) (W a k) (-(neckLength (n k) - T₀)) (neckLength (n k) - T₀) ≤ ε
  /-- They converge in windows at every depth. -/
  window : ∀ a (s : ℝ), s = 1 ∨ s = -1 → ∀ p d R : ℝ, 0 ≤ R → D + 4 ≤ d - R →
    SquareMeanCauchy (volume.restrict (A a '' neckBox (p - R) (p + R)))
        (fun k y => W a k (y + Pi.single 2 (s * (neckLength (n k) - d) - p))) ∧
      SquareMeanCauchy (volume.restrict (A a '' neckBox (p - R) (p + R)))
        fun k => fderiv ℝ fun y => W a k (y + Pi.single 2 (s * (neckLength (n k) - d) - p))
  /-- The gauge images converge off the fifth level. -/
  cauchy_off_strip : ∀ ε > 0, ∃ K, ∀ i ≥ K, ∀ j ≥ K,
    ∫ x in (V ∩ τ ⁻¹' Icc (-(1 / (N 5 : ℝ))) (1 / N 5))ᶜ,
      ‖((gaugeField (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (N 9))) u
          (g i) (v i) x -
        gaugeField (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (N 9))) u
          (g j) (v j) x,
        fun l => frameDeriv (stretchFrame V τ (cappedProfile (N 9)) e) l (fun z =>
          gaugeField (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (N 9))) u
            (g i) (v i) z -
          gaugeField (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile (N 9))) u
            (g j) (v j) z) x) : C₇ × (Fin 3 → C₇))‖ ^ 2
      ∂frameVolume (stretchFrame V τ (cappedProfile (N 9)) e) ≤ ε
  /-- The phases are smooth inside the first level. -/
  contDiffOn_phase : ∀ a k,
    ContDiffOn ℝ ∞ (θ a k) (slab (neckLength (N 9) - stripDepth (N 1)))
  /-- They are periodic. -/
  phase_periodic : ∀ a k (i : Fin 3), i ≠ 2 → ∀ y,
    θ a k (y + A a (Pi.single i 1)) = θ a k y
  /-- They are the phases of the gauge transformations against those of the monopoles. -/
  phase_eq : ∀ a k, ∀ y ∈ slab (neckLength (N 9) - stripDepth (N 1)),
    g k (neckChart (Φ a) (N 9) y) *
        conj (unitaryPhase (flatReading he u (v k) (neckChart (Φ a) (N 9) y)).1) =
      g 0 (neckChart (Φ a) (N 9) y) *
        conj (unitaryPhase (flatReading he u (v 0) (neckChart (Φ a) (N 9) y)).1) *
          Complex.exp (θ a k y * Complex.I)
  /-- They converge with two derivatives between the second and the fifth level. -/
  phase_cauchy : ∀ a (p R : ℝ), 0 ≤ R → (∀ t ∈ Icc (p - R) (p + R),
      stripDepth (N 2) ≤ neckLength (N 9) - |t| ∧
        neckLength (N 9) - |t| ≤ stripDepth (N 5) - 1) →
    SquareMeanCauchy (volume.restrict (A a '' neckBox (p - R) (p + R))) (θ a) ∧
      SquareMeanCauchy (volume.restrict (A a '' neckBox (p - R) (p + R)))
        (fun k => fderiv ℝ (θ a k)) ∧
      SquareMeanCauchy (volume.restrict (A a '' neckBox (p - R) (p + R)))
        fun k => fderiv ℝ (fderiv ℝ (θ a k))

/-- The pairing of a vector with its coordinates. -/
private def coordForm : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ∑ i, (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ).smulRight
    (ContinuousLinearMap.proj i : (Fin 3 → ℝ) →L[ℝ] ℝ)

/-- A differential is the pairing with its partial derivatives. -/
private theorem eq_coordForm {l : (Fin 3 → ℝ) →L[ℝ] ℝ} {d : Fin 3 → ℝ}
    (h : ∀ i, l (Pi.single i 1) = d i) : l = coordForm d := by
  ext1 x
  conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
  simp [coordForm, h, mul_comm]

/-- Periodic phases with bounded square means and bounded differentials subconverge, two
derivatives with the angular forms. -/
private theorem exists_subseq_phases [Finite ι] (hA2 : ∀ a y, A a y 2 = y 2) {L₁ T : ℝ}
    (hT0 : 0 < T) (hTL : T < L₁) {Y : ι → ℕ → (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hY : ∀ a k, ContDiffOn ℝ ∞ (Y a k) (slab L₁)) {B : ι → ℝ}
    (hB : ∀ a k, ∫ y in A a '' neckBox (-T) T, ‖Y a k y‖ ^ 2 ≤ B a) {N₀ : ℕ}
    {θ : ι → ℕ → (Fin 3 → ℝ) → ℝ} {C : ι → ℝ}
    (hθ : ∀ a k, ContDiffOn ℝ ∞ (θ a k) (slab L₁))
    (hd : ∀ a k, ∀ y ∈ slab L₁, ∀ i,
      fderiv ℝ (θ a k) y (Pi.single i 1) = Y a k y i - Y a N₀ y i)
    (hC : ∀ a k, N₀ ≤ k → ∫ y in A a '' neckBox (-T) T, θ a k y ^ 2 ≤ C a) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k, N₀ ≤ φ k) ∧
      ∀ a, SquareMeanCauchy (volume.restrict (A a '' neckBox (-T) T)) fun k => θ a (φ k) := by
  have _ := Fintype.ofFinite ι
  set dt : ι → ℝ := fun a => |LinearMap.det (A a : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ))|
  set nA : ι → ℝ := fun a => ‖(A a : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ)‖
  have hdt : ∀ a, 0 < dt a := fun a => abs_pos.2 (A a).toLinearEquiv.isUnit_det'.ne_zero
  set BOX : Set (Fin 3 → ℝ) := neckBox (-T) T
  have hBOX : IsCompact BOX := isCompact_Icc
  have hAB : ∀ a, ∀ z ∈ BOX, A a z ∈ slab L₁ := fun a z hz => by
    rw [mem_slab, hA2]
    exact (abs_le.2 (mem_neckBox.1 hz).2.2).trans_lt hTL
  have hint : ∀ a (f : (Fin 3 → ℝ) → ℝ), ContinuousOn f (slab L₁) →
      IntegrableOn (fun z => f (A a z)) BOX := fun a f hf =>
    (hf.comp (A a).continuous.continuousOn (hAB a)).integrableOn_compact hBOX
  set CB : ι → ℝ := fun a => (dt a)⁻¹ * (|C a| + (3 * nA a) ^ 2 * (2 * B a + 2 * B a))
  obtain ⟨φ, hφ, hcauchy⟩ := BoxRellich.exists_subseq_l2_cauchy
    (a := fun _ : ι => ![0, 0, -T]) (b := fun _ : ι => ![1, 1, T])
    (fun _ k => by fin_cases k <;> simp; linarith)
    (f := fun a k z => θ a (k + N₀) (A a z)) (C := CB)
    (fun a => Eventually.of_forall fun k => ⟨{z | A a z ∈ slab L₁},
      (isOpen_slab _).preimage (A a).continuous, hAB a,
      ((hθ a _).of_le (by simp)).comp (A a).contDiff.contDiffOn fun z hz => hz⟩)
    (fun a => Eventually.of_forall fun k => by
      have hB0 : ∀ j, ∫ z in BOX, ‖Y a j (A a z)‖ ^ 2 ≤ (dt a)⁻¹ * B a := fun j => by
        rw [le_inv_mul_iff₀ (hdt a), show dt a * _ = _ from
          (setIntegral_linearImage (A a) hBOX.measurableSet fun y => ‖Y a j y‖ ^ 2).symm]
        exact hB a j
      have hBnn : 0 ≤ B a := (setIntegral_nonneg_ae (((A a).toHomeomorph.isClosedEmbedding
        |>.isClosedMap _ hBOX.isClosed).measurableSet) (ae_of_all _ fun y _ => sq_nonneg _)).trans
          (hB a 0)
      refine ⟨le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
        (inv_nonneg.2 (hdt a).le)), ?_⟩
      · rw [le_inv_mul_iff₀ (hdt a)]
        change dt a * ∫ x in BOX, _ ≤ _
        rw [show dt a * _ = _ from
          (setIntegral_linearImage (A a) hBOX.measurableSet fun y => ‖θ a (k + N₀) y‖ ^ 2).symm]
        simp only [Real.norm_eq_abs, sq_abs]
        exact (hC a _ (Nat.le_add_left _ _)).trans (le_abs_self _)
      have hpt : ∀ z ∈ BOX, ‖fderiv ℝ (fun z => θ a (k + N₀) (A a z)) z‖ ^ 2 ≤
          (3 * nA a) ^ 2 * (2 * ‖Y a (k + N₀) (A a z)‖ ^ 2 + 2 * ‖Y a N₀ (A a z)‖ ^ 2) := by
        intro z hz
        have hdiff : DifferentiableAt ℝ (θ a (k + N₀)) (A a z) :=
          ((hθ a _).differentiableOn (by simp)).differentiableAt
            ((isOpen_slab _).mem_nhds (hAB a z hz))
        rw [show fderiv ℝ (fun z => θ a (k + N₀) (A a z)) z = (fderiv ℝ (θ a (k + N₀)) (A a z)).comp
          (A a : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ) from
          (hdiff.hasFDerivAt.comp z (A a).hasFDerivAt).fderiv]
        set d := fun i => Y a (k + N₀) (A a z) i - Y a N₀ (A a z) i
        have hl : ‖fderiv ℝ (θ a (k + N₀)) (A a z)‖ ≤ 3 * ‖d‖ := by
          refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
          rw [eq_coordForm fun i => hd a (k + N₀) _ (hAB a z hz) i]
          simp only [coordForm, FunLike.coe_sum, Finset.sum_apply,
            ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
            smul_apply, smul_eq_mul]
          refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (‖d‖ * ‖w‖)
            fun i _ => ?_).trans_eq (by simp; ring))
          exact (norm_mul_le _ _).trans
            (mul_le_mul (norm_le_pi_norm d i) (norm_le_pi_norm w i) (norm_nonneg _) (norm_nonneg _))
        have h1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right hl (norm_nonneg (A a : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ)))
        have h2 : ‖d‖ ≤ ‖Y a (k + N₀) (A a z)‖ + ‖Y a N₀ (A a z)‖ := norm_sub_le _ _
        refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
        rw [show 3 * ‖d‖ * nA a = 3 * nA a * ‖d‖ by ring, mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        nlinarith [pow_le_pow_left₀ (norm_nonneg _) h2 2,
          sq_nonneg (‖Y a (k + N₀) (A a z)‖ - ‖Y a N₀ (A a z)‖)]
      have hY2 : ∀ j, IntegrableOn (fun z => ‖Y a j (A a z)‖ ^ 2) BOX := fun j =>
        hint a _ ((hY a j).continuousOn.norm.pow 2)
      refine (integral_mono_of_nonneg (ae_of_all _ fun z => sq_nonneg _)
        ((((hY2 _).const_mul 2).add ((hY2 _).const_mul 2)).const_mul _)
        (ae_restrict_of_forall_mem measurableSet_Icc hpt)).trans ?_
      simp only [Pi.add_apply]
      rw [integral_const_mul, integral_add ((hY2 _).const_mul 2) ((hY2 _).const_mul 2),
        integral_const_mul, integral_const_mul]
      refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left (hB0 _) two_pos.le)
        (mul_le_mul_of_nonneg_left (hB0 _) two_pos.le)) (sq_nonneg _)).trans ?_
      have := mul_nonneg (inv_nonneg.2 (hdt a).le) (abs_nonneg (C a))
      simp only [CB]
      linarith)
  refine ⟨fun k => φ k + N₀, fun i j h => Nat.add_lt_add_right (hφ h) _,
    fun k => Nat.le_add_left _ _, fun a => ?_⟩
  refine squareMeanCauchy_image (A a) (fun k => (hθ a _).continuousOn.mono ?_) (hcauchy a)
  rintro _ ⟨z, hz, rfl⟩
  exact hAB a z hz

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- Points deeper than a level which is below the first lie in coordinates in the strip. -/
private theorem exists_chart_point (hΦ : ∀ a, IsNeckCoordinates he u (U a) τ (Φ a) (L a) (A a))
    (hcov : ∀ x ∈ V, |τ x| < 1 / 4 → ∃ a, x ∈ U a) {m n : ℝ} (hm : 4 ≤ m) (hmn : m ≤ n)
    {x : M} (hx : x ∈ V) (h : |τ x| < 1 / m) :
    ∃ a, ∃ y : Fin 3 → ℝ, |y 2| < neckLength n - stripDepth m ∧ neckChart (Φ a) n y = x := by
  have h4 : |τ x| < 1 / 4 := h.trans_le (one_div_le_one_div_of_le four_pos hm)
  obtain ⟨a, ha⟩ := hcov x hx h4
  obtain ⟨y, hy, rfl⟩ := (hΦ a).exists_neckChart_eq n ha h4
  refine ⟨a, y, (abs_neckTime_lt_iff hm hmn).1 ?_, rfl⟩
  rwa [← ((hΦ a).neckChart_mem hy).2]

/-- **The subsequence.** -/
theorem exists_isUnitarySequence [Finite ι] (hE : finrank ℝ E = 3)
    (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
    (hU : IsCollar he u V τ) (hΦ : ∀ a, IsNeckCoordinates he u (U a) τ (Φ a) (L a) (A a))
    (hUV : ∀ a, U a ⊆ V) (hcov : ∀ x ∈ V, |τ x| < 1 / 4 → ∃ a, x ∈ U a)
    (hdense : ∀ a, Dense ((fun l : Fin 3 → ℝ => l 1) '' (L a : Set (Fin 3 → ℝ))))
    {r : ℝ} (hr : 0 < r) {η : ℝ → (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hη : ∀ n, 4 ≤ n → ∀ x ∈ V, |τ x| < 1 / 4 → ∀ k, η n x
      ![flatField (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile n)) u (k + 1) x,
        flatField (hU.isLocalFrameOn_stretchFrame (isNeckProfile_cappedProfile n)) u (k + 2) x] =
        r * (Pi.single 0 1 : Fin 3 → ℝ) k)
    (hηeq : ∀ m n x, neckScale V τ (cappedProfile m) x = neckScale V τ (cappedProfile n) x →
      η m x = η n x)
    (hηL : ∀ n, 4 ≤ n → ∀ k : Fin 3, MemLp (fun x => η n x
      ![stretchFrame V τ (cappedProfile n) e (k + 1) x,
        stretchFrame V τ (cappedProfile n) e (k + 2) x]) 2
      (frameVolume (stretchFrame V τ (cappedProfile n) e)))
    {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {v : ℕ → M → C₇}
    (hv : ∀ k, ContMDiff I 𝓘(ℝ, C₇) ∞ (v k))
    (hsol : ∀ k x, seibergWittenAt (hU.isLocalFrameOn_stretchFrame
      (isNeckProfile_cappedProfile (n k))) u (η (n k)) x
        (v k x, fun i => frameDeriv (stretchFrame V τ (cappedProfile (n k)) e) i (v k) x) = 0)
    {E₀ : ℝ} (hE₀ : ∀ a k, ∫ x in {x ∈ U a | |τ x| < 1 / 4},
      ((‖(v k x).1‖ ^ 2 - 2 * normalBetaSq (direction he u x) (v k x).1) / 4 - r) ^ 2
        ∂frameVolume (stretchFrame V τ (cappedProfile (n k)) e) ≤ E₀) :
    ∃ (D δ : ℝ) (N : ℕ → ℕ) (ψ : ℕ → ℕ) (g : ℕ → M → ℂ) (W : ι → ℕ → (Fin 3 → ℝ) → C₇)
      (θ : ι → ℕ → (Fin 3 → ℝ) → ℝ), StrictMono ψ ∧
      IsUnitarySequence hU Φ A r D δ N (fun k => n (ψ k)) (fun k => v (ψ k)) g W θ := by
  have _ := Fintype.ofFinite ι
  set η₀ := frameTwoForm isLocalFrameOn_stdFrame fun (_ : Fin 3 → ℝ) =>
    r • (Pi.single 0 1 : Fin 3 → ℝ)
  have hη₀ : ∀ y k, η₀ y ![stdFrame (k + 1) y, stdFrame (k + 2) y] =
      r * (Pi.single 0 1 : Fin 3 → ℝ) k := fun y k => by
    rw [frameTwoForm_apply_succ]
    rfl
  -- the constants
  obtain ⟨δw, hδw, hwindows⟩ := exists_subseq_windows A (fun a y => (hΦ a).apply_two y)
    (fun a y c => (hΦ a).apply_add_single y c) hr hη₀
  choose δm θm Bm hδm hθm hθm1 hBm hmid using fun a =>
    (hΦ a).exists_middle hU (hUV a) hu.1 hu.2 hr (hdense a) hη₀
  have h0 : ∀ᶠ ε in 𝓝 (0 : ℝ), (∀ a, ε ≤ δm a) ∧ ε ≤ δw / (5 + 12 / r) ∧ ε ≤ r :=
    (eventually_all.2 fun a => eventually_le_nhds (hδm a)).and
      ((eventually_le_nhds (div_pos hδw (by positivity))).and (eventually_le_nhds hr))
  obtain ⟨ε, ⟨hεm, hεw, hεr⟩, hε⟩ := ((h0.filter_mono nhdsWithin_le_nhds).and
    (eventually_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi 0)).exists
  replace hε : 0 < ε := hε
  replace hεw : (5 + 12 / r) * ε ≤ δw := by
    rw [le_div_iff₀' (by positivity)] at hεw
    exact hεw
  choose Dm hDm using fun a => hmid a ε hε (hεm a) E₀
  obtain ⟨Dmax, hDmax⟩ := Finite.exists_le Dm
  set D := max Dmax 0
  have hD : ∀ a, Dm a ≤ D := fun a => (hDmax a).trans (le_max_left _ _)
  obtain ⟨N, hN4, hNs, hND, hgap⟩ := exists_levels (D + 5)
  have hN4' : ∀ i, (4 : ℝ) ≤ N i := fun i => by exact_mod_cast hN4 i
  have hNmono : ∀ {i j}, i ≤ j → (N i : ℝ) ≤ N j := fun h => by exact_mod_cast hNs.monotone h
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 ((hn.eventually_ge_atTop (N 9 : ℝ)).and
    ((tendsto_neckLength.comp hn).eventually_ge_atTop (D + 2)))
  set n' := fun k => n (k + K₀)
  set v' := fun k => v (k + K₀)
  have hn' : ∀ k, (N 9 : ℝ) ≤ n' k := fun k => (hK₀ _ (Nat.le_add_left _ _)).1
  have hn'4 : ∀ k, 4 ≤ n' k := fun k => (hN4' 9).trans (hn' k)
  have hℓ : ∀ k, D + 2 ≤ neckLength (n' k) := fun k => (hK₀ _ (Nat.le_add_left _ _)).2
  have hn't : Tendsto n' atTop atTop := hn.comp (tendsto_add_atTop_nat K₀)
  -- the middle of the necks
  choose hclose W hW hWper hWloc hWen using fun a k => hDm a (n' k) (η (n' k))
    (fun x hx h4 j => hη _ (hn'4 k) x (hUV a hx) h4 j) (v' k) (hv _)
    (fun x _ _ => hsol _ x) (hE₀ a _)
  have hα : ∀ k, ∀ x ∈ V, |τ x| < 1 / N 0 → alphaSq (flatReading he u (v' k) x).1 ≠ 0 := by
    intro k x hx h0 hα0
    obtain ⟨a, y, hy, rfl⟩ := exists_chart_point hΦ hcov (hN4' 0)
      ((hNmono (Nat.zero_le 9)).trans (hn' k)) hx h0
    have h := (hclose a k y (by linarith [hD a])).1
    rw [hα0] at h
    linarith [abs_le.1 h]
  have hWeq : ∀ a k (y : Fin 3 → ℝ), |y 2| < neckLength (n' k) - D →
      W a k =ᶠ[𝓝 y] readingUnitaryField he u r (neckChart (Φ a) (n' k)) (v' k) :=
    fun a k y hy => (hWloc a k y (by linarith [hD a])).1
  have hWδ : ∀ a k (y : Fin 3 → ℝ), |y 2| < neckLength (n' k) - D →
      pairing (W a k y) (W a k y) ≤ (5 + 12 / r) * ε :=
    fun a k y hy => (hWloc a k y (by linarith [hD a])).2.2.1
  obtain ⟨Bmax, hBmax⟩ := Finite.exists_le fun a => Bm a * θm a ^ 1 * ε
  obtain ⟨ψ₁, hψ₁, hwin⟩ := hwindows Bmax D (fun k => neckLength (n' k))
    (tendsto_neckLength.comp hn't) W hW hWper
    (fun a k y hy => by
      obtain ⟨-, h1, h2, h3, h4⟩ := hWloc a k y (by linarith [hD a])
      exact ⟨h1, h2.trans hεw, h3.trans hεw, h4⟩)
    (fun a => Eventually.of_forall fun k => (hWen a k 1 _ le_rfl (by linarith [hℓ k])
      (by push_cast; linarith [hD a])).trans (hBmax a))
  -- the capping
  set m : ℝ := (N 9 : ℝ) with hm_def
  have hm : 4 ≤ m := hN4' 9
  have hdep : ∀ {i j : ℕ}, i ≤ j → stripDepth (N i) ≤ stripDepth (N j) := fun {i _} h =>
    stripDepth_le_stripDepth (by linarith [hN4' i]) (hNmono h)
  have hD0 : 0 ≤ D := le_max_right _ _
  have hUF : ∀ a k (y : Fin 3 → ℝ), 1 / m < |neckTime (cappedProfile m) (y 2)| →
      |y 2| < neckLength m - stripDepth (N 0) →
      pairing (readingUnitaryField he u r (neckChart (Φ a) m) (v' (ψ₁ k)) y)
          (readingUnitaryField he u r (neckChart (Φ a) m) (v' (ψ₁ k)) y) ≤ (5 + 12 / r) * ε ∧
        DifferentiableAt ℝ (readingUnitaryField he u r (neckChart (Φ a) m) (v' (ψ₁ k))) y := by
    intro a k y h1 h2
    obtain ⟨hy', hev⟩ := shift_eventuallyEq_readingUnitaryField hD0 hm (hn' (ψ₁ k))
      (hWeq a (ψ₁ k)) (show |y 2| < neckLength m - D by linarith) h1 rfl
    exact ⟨hev.eq_of_nhds ▸ hWδ a _ _ hy',
      (((hW a (ψ₁ k)).comp (contDiff_id.add contDiff_const)).differentiable
        (by norm_num) y).congr_of_eventuallyEq hev.symm⟩
  have hUFc : ∀ a (p R : ℝ), 0 ≤ R → (∀ t ∈ Icc (p - R) (p + R),
        stripDepth (N 1) ≤ neckLength m - |t| ∧ neckLength m - |t| ≤ stripDepth (N 7)) →
      SquareMeanCauchy (volume.restrict (A a '' neckBox (p - R) (p + R)))
          (fun k => readingUnitaryField he u r (neckChart (Φ a) m) (v' (ψ₁ k))) ∧
        SquareMeanCauchy (volume.restrict (A a '' neckBox (p - R) (p + R)))
          fun k => fderiv ℝ (readingUnitaryField he u r (neckChart (Φ a) m) (v' (ψ₁ k))) := by
    intro a p R hR hrange
    have hm79 : stripDepth (N 7) < stripDepth (N 9) :=
      (by linarith [hgap 7] : stripDepth (N 7) < stripDepth (N 8)).trans_le
        (hdep (show 8 ≤ 9 by norm_num))
    obtain ⟨O, W', hO, hKO, -, -, hW', -, hc0, hc1⟩ := exists_shifted_field
      (fun y => (hΦ a).apply_two y) (fun k => hW a (ψ₁ k)) (fun k => hWeq a (ψ₁ k))
      (fun k => hWδ a (ψ₁ k)) (fun s hs => hwin a s hs) hD0 hm (fun k => hn' (ψ₁ k)) hR
      fun t ht => ⟨by linarith [(hrange t ht).1, hgap 0],
        ((hrange t ht).2.trans_lt hm79)⟩
    have hK : MeasurableSet (A a '' neckBox (p - R) (p + R)) :=
      (isCompact_Icc.image (A a).continuous).measurableSet
    exact ⟨hc0.congr fun k => ae_restrict_of_forall_mem hK fun y hy =>
        (hW' k y (hKO hy)).eq_of_nhds,
      hc1.congr fun k => ae_restrict_of_forall_mem hK fun y hy => (hW' k y (hKO hy)).fderiv_eq⟩
  obtain ⟨φ, g, hφ, hg, hg1, hcap, hY⟩ := exists_subseq_unitary_cap hE hu hU hΦ hUV hcov hr.le
    hηeq hN4 hNs hgap (hη _ hm) (hηL _ hm) (fun k => hn' (ψ₁ k)) (fun k => hv _)
    (fun k => hsol _) (fun k => hα (ψ₁ k)) hUF hUFc
  choose Y hYeq hYB hYc using hY
  choose B hB using hYB
  -- the phases
  set ν := fun k => ψ₁ (φ k)
  have hν : StrictMono ν := hψ₁.comp hφ
  set ℓ := neckLength m
  set L₁ := ℓ - stripDepth (N 1)
  set Q : ι → ℕ → (Fin 3 → ℝ) → ℂ := fun a k y => g k (neckChart (Φ a) m y) *
    conj (unitaryPhase (flatReading he u (v' (ν k)) (neckChart (Φ a) m y)).1)
  have hL₁ : ∀ y : Fin 3 → ℝ, y ∈ slab L₁ → y ∈ slab ℓ ∧ ∀ a, neckChart (Φ a) m y ∈ V ∧
      |τ (neckChart (Φ a) m y)| < 1 / N 0 := by
    intro y hy
    have h1 := (abs_neckTime_lt_iff (hN4' 1) (hNmono (show 1 ≤ 9 by norm_num))).2 (mem_slab.1 hy)
    have hys : y ∈ slab ℓ := mem_slab.2 ((abs_neckTime_lt m).1
      (h1.trans_le (one_div_le_one_div_of_le four_pos (hN4' 1))))
    refine ⟨hys, fun a => ⟨hUV a ((hΦ a).neckChart_mem hys).1, ?_⟩⟩
    rw [((hΦ a).neckChart_mem hys).2]
    exact h1.trans_le (one_div_le_one_div_of_le (by linarith [hN4' 0])
      (hNmono (show 0 ≤ 1 by norm_num)))
  have hQC : ∀ a k, ContDiffOn ℝ ∞ (Q a k) (slab L₁) := fun a k => fun y hy => by
    obtain ⟨hys, hyV⟩ := hL₁ y hy
    have hT := ((hΦ a).isTorusCollar_neckChart m).contMDiffAt hys
    have hP : ContMDiffAt I 𝓘(ℝ, ℂ) ∞
        (fun x => unitaryPhase (flatReading he u (v' (ν k)) x).1) (neckChart (Φ a) m y) :=
      (contDiffAt_unitaryPhase (hα (ν k) _ (hyV a).1 (hyV a).2)).contMDiffAt.comp
        (neckChart (Φ a) m y)
        ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contDiff.contMDiff.contMDiffAt.comp
          (neckChart (Φ a) m y)
          ((hU.toIsRotatedFlatRegion.contMDiffOn_flatReading hu.1 hu.2
            (show ContMDiff I 𝓘(ℝ, C₇) ∞ (v' (ν k)) from hv _).contMDiffOn).contMDiffAt
              (hU.isOpen.mem_nhds (hyV a).1)))
    exact (((contMDiffAt_iff_contDiffAt.1 ((hg k).contMDiffAt.comp y hT)).mul
      (Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp y
        (contMDiffAt_iff_contDiffAt.1 (hP.comp y hT)))) :
          ContDiffAt ℝ ∞ (Q a k) y).contDiffWithinAt
  have hQ1 : ∀ a k, ∀ y ∈ slab L₁, ‖Q a k y‖ = 1 := fun a k y hy => by
    obtain ⟨-, hyV⟩ := hL₁ y hy
    simp [Q, hg1, norm_unitaryPhase (hα (ν k) _ (hyV a).1 (hyV a).2)]
  have hQper : ∀ a k (i : Fin 3), i ≠ 2 → ∀ y ∈ slab L₁,
      Q a k (y + A a (Pi.single i 1)) = Q a k y := fun a k i hi y hy => by
    simp only [Q, ((hΦ a).isTorusCollar_neckChart m).apply_add ((hΦ a).single_mem_periods hi)
      (hL₁ y hy).1]
  have hYQ : ∀ a k, ∀ y ∈ slab L₁, ∀ i,
      (conj (Q a k y) * fderiv ℝ (Q a k) y (Pi.single i 1)).im = Y a k y i :=
    fun a k y hy i => hYeq a k y (mem_slab.1 hy) i
  have hYC : ∀ a k, ContDiffOn ℝ ∞ (Y a k) (slab L₁) := fun a k =>
    (contDiffOn_pi.2 fun i => Complex.imCLM.contDiff.comp_contDiffOn
      ((Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn (hQC a k)).mul
        (((hQC a k).fderiv_of_isOpen (isOpen_slab _) (by simp)).clm_apply
          contDiffOn_const))).congr fun y hy => funext fun i => (hYQ a k y hy i).symm
  set T := ℓ - stripDepth (N 2)
  have h9 : stripDepth (N 9) ≤ ℓ := stripDepth_le_neckLength hm
  have hT : T < L₁ := by linarith [hgap 1]
  set c := ℓ - stripDepth (N 4) - 2
  have hc4 : stripDepth (N 4) + 5 ≤ ℓ :=
    (hgap 4).trans ((hdep (show 5 ≤ 9 by norm_num)).trans h9)
  have hc2 : stripDepth (N 2) + 10 ≤ stripDepth (N 4) := by linarith [hgap 2, hgap 3]
  choose K hK using fun a => exists_periodic_phases (fun y => (hΦ a).apply_two y) hT
    (show -T ≤ c - 1 by linarith) (show c + 2 ≤ T by linarith) (hQC a) (hQ1 a) (hQper a) (hYQ a)
    (hB a) (by
      have h := hYc a (c + 1 / 2) (3 / 2) (by norm_num) fun t ht => by
        rw [abs_of_nonneg (by linarith [ht.1])]
        constructor <;> linarith [ht.1, ht.2, hgap 4]
      rw [show c + 1 / 2 - 3 / 2 = c - 1 by ring, show c + 1 / 2 + 3 / 2 = c + 2 by ring] at h
      exact h.1)
  obtain ⟨N₀, hN₀⟩ := Finite.exists_le K
  choose θ C hθ using fun a => hK a N₀ (hN₀ a)
  set θ' : ι → ℕ → (Fin 3 → ℝ) → ℝ := fun a k => θ a (max k N₀)
  obtain ⟨φ₂, hφ₂, hφ₂N, hθc⟩ := exists_subseq_phases (A := A) (fun a y => (hΦ a).apply_two y)
    (show 0 < T by linarith [hdep (show 2 ≤ 4 by norm_num)]) hT
    (fun a k => hYC a (max k N₀)) (fun a k => hB a (max k N₀))
    (N₀ := N₀) (θ := θ') (C := C) (fun a k => (hθ a _ (le_max_right _ _)).1)
    (fun a k y hy i => by
      rw [max_self]
      exact (hθ a _ (le_max_right _ _)).2.2.2.1 y hy i)
    (fun a k _ => (hθ a _ (le_max_right _ _)).2.2.2.2)
  have hθ' : ∀ a k, θ' a (φ₂ k) = θ a (φ₂ k) := fun a k => by simp [θ', max_eq_left (hφ₂N k)]
  simp only [hθ'] at hθc
  set κ := fun k => ν (φ₂ k)
  have hκ : StrictMono κ := hν.comp hφ₂
  refine ⟨D, (5 + 12 / r) * ε, N, fun k => κ k + K₀, fun k => g (φ₂ k), fun a k => W a (κ k),
    fun a k y => θ a (φ₂ k) y - θ a (φ₂ 0) y, fun i j h => Nat.add_lt_add_right (hκ h) _, ?_⟩
  refine
    { four_le := hN4, strictMono := hNs, gap := hgap, nonneg := hD0, depth_le := hND
      le_param := fun k => hn' _
      tendsto := hn't.comp hκ.tendsto_atTop
      contMDiff_config := fun k => hv _
      contMDiff_gauge := fun k => hg _
      norm_gauge := fun k => hg1 _
      alphaSq_ne_zero := fun k => hα _
      contDiff_field := fun a k => hW a _
      field_eq := fun a k => hWeq a _
      pairing_le := fun a k => hWδ a _
      tail := fun a ε' hε' => ?_
      window := fun a s hs p d R hR hd =>
        ⟨(hwin a s hs p d R hR hd).1.comp (hφ.comp hφ₂),
          (hwin a s hs p d R hR hd).2.comp (hφ.comp hφ₂)⟩
      cauchy_off_strip := fun ε' hε' => ?_
      contDiffOn_phase := fun a k => (hθ a _ (hφ₂N k)).1.sub (hθ a _ (hφ₂N 0)).1
      phase_periodic := fun a k i hi y => by
        rw [(hθ a _ (hφ₂N k)).2.1 i hi, (hθ a _ (hφ₂N 0)).2.1 i hi]
      phase_eq := fun a k y hy => ?_
      phase_cauchy := fun a p R hR hrange => ?_ }
  · -- the tails
    obtain ⟨j, hj⟩ : ∃ j : ℕ, Bm a * θm a ^ (j + 1) * ε ≤ ε' := by
      have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one (hθm a).le (hθm1 a)).comp
        (tendsto_add_atTop_nat 1)).const_mul (Bm a) |>.mul_const ε
      rw [mul_zero, zero_mul] at h
      exact (h.eventually (Iic_mem_nhds hε')).exists
    exact ⟨D + 2 * (j + 1 : ℕ), fun k hk =>
      (hWen a (κ k) (j + 1) _ (Nat.le_add_left _ _) (sub_nonneg.2 hk)
        (by linarith [hD a])).trans hj⟩
  · obtain ⟨K', hK'⟩ := hcap ε' hε'
    exact ⟨K', fun i hi j hj => hK' _ (hi.trans (hφ₂.id_le i)) _ (hj.trans (hφ₂.id_le j))⟩
  · obtain ⟨-, -, hk, -, -⟩ := hθ a _ (hφ₂N k)
    obtain ⟨-, -, h0, -, -⟩ := hθ a _ (hφ₂N 0)
    have hk' : Q a (φ₂ k) y = Q a N₀ y * Complex.exp (θ a (φ₂ k) y * Complex.I) := hk y hy
    have h0' : Q a (φ₂ 0) y = Q a N₀ y * Complex.exp (θ a (φ₂ 0) y * Complex.I) := h0 y hy
    show Q a (φ₂ k) y = Q a (φ₂ 0) y * _
    rw [hk', h0', mul_assoc (Q a N₀ y), ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · set S := A a '' neckBox (p - R) (p + R)
    have hS : IsCompact S := isCompact_Icc.image (A a).continuous
    have hsub : S ⊆ A a '' neckBox (-T) T := image_mono fun z hz => by
      obtain ⟨h0, h1, h2⟩ := mem_neckBox.1 hz
      exact mem_neckBox.2 ⟨h0, h1, abs_le.1 (by linarith [(hrange _ h2).1])⟩
    have hSL : S ⊆ slab L₁ := fun z hz => by
      obtain ⟨w, hw, rfl⟩ := hsub hz
      rw [mem_slab, (hΦ a).apply_two]
      exact (abs_le.2 (mem_neckBox.1 hw).2.2).trans_lt hT
    obtain ⟨hY0, hY1⟩ := hYc a p R hR hrange
    have hθd : ∀ j, N₀ ≤ j → ∀ z ∈ slab L₁,
        fderiv ℝ (θ a j) z = coordForm (fun i => Y a j z i - Y a N₀ z i) := fun j hj z hz =>
      eq_coordForm fun i => (hθ a j hj).2.2.2.1 z hz i
    have hdiff : ∀ k, ∀ z ∈ slab L₁,
        fderiv ℝ (fun y => θ a (φ₂ k) y - θ a (φ₂ 0) y) z =
          coordForm (Y a (φ₂ k) z) + -coordForm (Y a (φ₂ 0) z) := fun k z hz => by
      have hd : ∀ j, N₀ ≤ j → DifferentiableAt ℝ (θ a j) z := fun j hj =>
        ((hθ a j hj).1.differentiableOn (by simp)).differentiableAt ((isOpen_slab _).mem_nhds hz)
      rw [fderiv_fun_sub (hd _ (hφ₂N k)) (hd _ (hφ₂N 0)), hθd _ (hφ₂N k) z hz,
        hθd _ (hφ₂N 0) z hz, ← map_sub, ← map_neg, ← map_add]
      congr 1
      funext i
      simp [sub_eq_add_neg]
    have hmem : ∀ {Z : Type} [NormedAddCommGroup Z] {f : (Fin 3 → ℝ) → Z},
        ContinuousOn f (slab L₁) → MemLp f 2 (volume.restrict S) := fun hf =>
      (memLp_restrict_of_continuousOn hS (hf.mono hSL)).1
    set Z := (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)
    set C₁ : Z →L[ℝ] (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.compL ℝ (Fin 3 → ℝ) (Fin 3 → ℝ) ((Fin 3 → ℝ) →L[ℝ] ℝ) coordForm
    have hYd : ∀ j, ContinuousOn (fderiv ℝ (Y a j)) (slab L₁) := fun j =>
      (hYC a j).continuousOn_fderiv_of_isOpen (isOpen_slab _) (by simp)
    refine ⟨?_, ?_, ?_⟩
    · have h1 := hθc a
      refine (SquareMeanCauchy.mk (fun k => (h1.memLp k).mono_measure
          (Measure.restrict_mono hsub le_rfl)) fun ε' hε' => ?_).add
        (SquareMeanCauchy.const ((hmem (hθ a _ (hφ₂N 0)).1.continuousOn).neg)) |>.congr
          fun k => ae_of_all _ fun z => by simp [sub_eq_add_neg]
      obtain ⟨K', hK'⟩ := h1.cauchy ε' hε'
      exact ⟨K', fun i hi j hj => (integral_mono_measure (Measure.restrict_mono hsub le_rfl)
        (ae_of_all _ fun z => sq_nonneg _) (h1.integrable_sub i j)).trans (hK' i hi j hj)⟩
    · exact ((hY0.comp hφ₂).clm coordForm).add (SquareMeanCauchy.const
        ((hmem (coordForm.continuous.comp_continuousOn (hYC a (φ₂ 0)).continuousOn)).neg)) |>.congr
          fun k => ae_restrict_of_forall_mem hS.measurableSet fun z hz => (hdiff k z (hSL hz)).symm
    · refine ((hY1.comp hφ₂).clm C₁).add (SquareMeanCauchy.const
        ((hmem (C₁.continuous.comp_continuousOn (hYd (φ₂ 0)))).neg)) |>.congr
          fun k => ae_restrict_of_forall_mem hS.measurableSet fun z hz => ?_
      have hev : fderiv ℝ (fun y => θ a (φ₂ k) y - θ a (φ₂ 0) y) =ᶠ[𝓝 z]
          fun y => coordForm (Y a (φ₂ k) y) + -coordForm (Y a (φ₂ 0) y) :=
        eventually_of_mem ((isOpen_slab _).mem_nhds (hSL hz)) (hdiff k)
      have hd : ∀ j, HasFDerivAt (fun y => coordForm (Y a j y))
          (coordForm.comp (fderiv ℝ (Y a j) z)) z := fun j =>
        coordForm.hasFDerivAt.comp z (((hYC a j).differentiableOn (by simp)).differentiableAt
          ((isOpen_slab _).mem_nhds (hSL hz))).hasFDerivAt
      rw [hev.fderiv_eq]
      exact ((hd (φ₂ k)).add (hd (φ₂ 0)).neg).fderiv.symm

end SeibergWitten.Cylinder

end
