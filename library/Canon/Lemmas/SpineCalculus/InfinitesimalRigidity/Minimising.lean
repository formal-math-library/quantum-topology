/-
Near minimisers of the energy among the maps equivariant for a cocycle.
-/
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.AverageBound
import Canon.Lemmas.SpineCalculus.InfinitesimalRigidity.Periodize

/-!
# Minimising sequences of the energy

Along a sequence of equivariant maps whose energy tends to the infimum the differentials form a
Cauchy sequence in square mean, their pairing with every periodic variation tends to zero, and so
the codifferential of each average of the framed differentials tends to zero.

## Main definitions

* `SpineCalculus.InfinitesimalRigidity.IsMinimising`: a minimising sequence.

## Main results

* `SpineCalculus.InfinitesimalRigidity.IsMinimising.tendsto_codiff_averagedField`
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal MatrixGroups

namespace SpineCalculus.InfinitesimalRigidity

open Hyperbolic Hyperbolic.UpperHalfSpace

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {F : Set UpperHalfSpace}
  {L : Γ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} {c : Γ → Fin 3 → ℂ}

/-- A sequence of equivariant maps of finite energy whose `n`th energy exceeds that of every
competitor by at most `1 / (n + 1)`. -/
structure IsMinimising (F : Set UpperHalfSpace)
    (L : Γ →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) (c : Γ → Fin 3 → ℂ)
    (u : ℕ → ℂ × ℝ → Fin 3 → ℂ) : Prop where
  /-- The maps are equivariant for the cocycle. -/
  isEquivariant : ∀ n, IsEquivariant L c (u n)
  /-- The maps have finite energy. -/
  energy_ne_top : ∀ n, energy F (u n) ≠ ⊤
  /-- The energies are nearly least. -/
  energy_le : ∀ n g, IsEquivariant L c g → energy F g ≠ ⊤ →
    (energy F (u n)).toReal ≤ (energy F g).toReal + 1 / (n + 1)

/-- A cocycle with an equivariant map of finite energy has a minimising sequence. -/
theorem exists_isMinimising {f : ℂ × ℝ → Fin 3 → ℂ} (hf : IsEquivariant L c f)
    (hfE : energy F f ≠ ⊤) : ∃ u, IsMinimising F L c u := by
  set S : Set ℝ := (fun g => (energy F g).toReal) ''
    {g | IsEquivariant L c g ∧ energy F g ≠ ⊤}
  have hne : S.Nonempty := ⟨_, f, ⟨hf, hfE⟩, rfl⟩
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨g, -, rfl⟩; exact ENNReal.toReal_nonneg⟩
  have h : ∀ n : ℕ, ∃ g, (IsEquivariant L c g ∧ energy F g ≠ ⊤) ∧
      (energy F g).toReal < sInf S + 1 / (n + 1) := fun n => by
    obtain ⟨_, ⟨g, hg, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne
      (lt_add_of_pos_right (sInf S) (show (0 : ℝ) < 1 / (n + 1) by positivity))
    exact ⟨g, hg, hlt⟩
  choose u hu hlt using h
  exact ⟨u, fun n => (hu n).1, fun n => (hu n).2, fun n g hg hgE =>
    (hlt n).le.trans (add_le_add (csInf_le hbdd ⟨g, ⟨hg, hgE⟩, rfl⟩) le_rfl)⟩

/-- On a compact set the square of the framed differential integrates to at most a multiple of
the energy. -/
theorem exists_setIntegral_norm_sq_frameField_le (hL : IsLift L) (h : IsUnfolding Γ F)
    {K : Set (ℂ × ℝ)} (hK : IsCompact K) (hKU : K ⊆ {y | 0 < y.2}) :
    ∃ C, 0 ≤ C ∧ ∀ (d : Γ → Fin 3 → ℂ) f, IsEquivariant L d f → energy F f ≠ ⊤ →
      ∫ y in K, ‖frameField f y‖ ^ 2 ≤ C * (energy F f).toReal := by
  have hC := isCompact_preimage_coords hK hKU
  obtain ⟨N, hN⟩ := h.exists_setLIntegral_le hC
  obtain ⟨T, hT⟩ := hK.exists_bound_of_continuousOn
    (show ContinuousOn (fun y : ℂ × ℝ => y.2 ^ 3) K by fun_prop)
  refine ⟨|T| * N, by positivity, fun d f hf hfE => ?_⟩
  have ha : ContinuousOn (frameField f) K :=
    (contDiffOn_frameField hf.contDiffOn).continuousOn.mono hKU
  have hcont := continuous_energyPair hf.contDiffOn hf.contDiffOn
  have hint : ∫ p in coords ⁻¹' K, energyPair f f (coords p) =
      ∫ y in K, (1 / y.2 ^ 3) * energyPair f f y :=
    setIntegral_preimage_coords hK.measurableSet hKU _
  have hle : ∫ p in coords ⁻¹' K, energyPair f f (coords p) ≤ N * (energy F f).toReal := by
    have hb := hN (fun p => ENNReal.ofReal (energyPair f f (coords p)))
      hcont.measurable.ennreal_ofReal fun γ p => by rw [hf.energyPair_smul hL hf]
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun p => energyPair_nonneg _ _)
      hcont.aestronglyMeasurable.restrict]
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) hfE) hb).trans_eq ?_
    simp [energy]
  have hpt : ∀ y ∈ K, ‖frameField f y‖ ^ 2 ≤ |T| * ((1 / y.2 ^ 3) * energyPair f f y) := by
    intro y hy
    have hy0 : (0 : ℝ) < y.2 := hKU hy
    have h1 : (1 : ℝ) ≤ |T| * (1 / y.2 ^ 3) := by
      rw [mul_one_div, le_div_iff₀ (pow_pos hy0 3), one_mul]
      exact (le_abs_self _).trans ((hT y hy).trans (le_abs_self _))
    calc ‖frameField f y‖ ^ 2 ≤ energyPair f f y := norm_sq_le_tripleNormSq _
      _ ≤ |T| * (1 / y.2 ^ 3) * energyPair f f y :=
          le_mul_of_one_le_left (energyPair_nonneg f y) h1
      _ = _ := mul_assoc _ _ _
  have hi : IntegrableOn (fun y => |T| * ((1 / y.2 ^ 3) * energyPair f f y)) K := by
    refine ContinuousOn.integrableOn_compact hK (continuousOn_const.mul ?_)
    refine (continuousOn_const.div (by fun_prop) fun y hy => pow_ne_zero 3
      (ne_of_gt (show (0 : ℝ) < y.2 from hKU hy))).mul ?_
    exact continuous_tripleNormSq.comp_continuousOn ha
  refine (setIntegral_mono_on ((ha.norm.pow 2).integrableOn_compact hK) hi hK.measurableSet
    hpt).trans ?_
  rw [integral_const_mul, ← hint, mul_assoc]
  exact mul_le_mul_of_nonneg_left hle (abs_nonneg T)

namespace IsMinimising

variable {u : ℕ → ℂ × ℝ → Fin 3 → ℂ} (hu : IsMinimising F L c u)
include hu

/-- The energies of a minimising sequence are bounded by the first one plus one. -/
theorem energy_le_succ (n : ℕ) : (energy F (u n)).toReal ≤ (energy F (u 0)).toReal + 1 := by
  refine (hu.energy_le n _ (hu.isEquivariant 0) (hu.energy_ne_top 0)).trans
    (add_le_add le_rfl ?_)
  rw [div_le_one (by positivity)]
  simp

/-- **First variation**: the pairing with a linearly equivariant map is small. -/
theorem energyInner_sq_le (n : ℕ) {g : ℂ × ℝ → Fin 3 → ℂ}
    (hg : IsEquivariant L (0 : Γ → Fin 3 → ℂ) g) (hgE : energy F g ≠ ⊤) :
    energyInner F (u n) g ^ 2 ≤ (energy F g).toReal / (n + 1) := by
  have h : ∀ r : ℝ, 0 ≤ (energy F g).toReal * (r * r) + 2 * energyInner F (u n) g * r +
      1 / (n + 1) := by
    intro r
    obtain ⟨h1, h2⟩ := energy_add_smul (hu.isEquivariant n).contDiffOn hg.contDiffOn
      (hu.energy_ne_top n) hgE r
    have := hu.energy_le n _ (by simpa using (hu.isEquivariant n).add_smul hg r) h1
    rw [h2] at this
    linarith
  have := discrim_le_zero h
  rw [discrim] at this
  rw [div_eq_mul_one_div]
  linarith

/-- **The sequence is Cauchy**: the energy of a difference is small. -/
theorem energy_sub_le (n m : ℕ) : energy F (u n + (-1 : ℝ) • u m) ≠ ⊤ ∧
    (energy F (u n + (-1 : ℝ) • u m)).toReal ≤ 2 / (n + 1) + 2 / (m + 1) := by
  obtain ⟨h1, h2⟩ := energy_add_smul (hu.isEquivariant n).contDiffOn
    (hu.isEquivariant m).contDiffOn (hu.energy_ne_top n) (hu.energy_ne_top m) (-1)
  refine ⟨h1, ?_⟩
  have hd := (hu.isEquivariant n).add_smul (hu.isEquivariant m) (-1)
  obtain ⟨h3, h4⟩ := energy_add_smul (hu.isEquivariant n).contDiffOn hd.contDiffOn
    (hu.energy_ne_top n) h1 (-(1 / 2))
  have hmid : IsEquivariant L c (u n + (-(1 / 2) : ℝ) • (u n + (-1 : ℝ) • u m)) := by
    have := (hu.isEquivariant n).add_smul hd (-(1 / 2))
    simpa using this
  have e : u n + (-1 : ℝ) • (u n + (-1 : ℝ) • u m) = u m := by
    simp
  obtain ⟨-, h5⟩ := energy_add_smul (hu.isEquivariant n).contDiffOn hd.contDiffOn
    (hu.energy_ne_top n) h1 (-1)
  rw [e] at h5
  have hn := hu.energy_le n _ hmid h3
  have hm := hu.energy_le m _ hmid h3
  rw [h4] at hn hm
  rw [show (2 : ℝ) / (n + 1) = 2 * (1 / (n + 1)) by ring,
    show (2 : ℝ) / (m + 1) = 2 * (1 / (m + 1)) by ring]
  linarith

/-- The codifferential of an average of the framed differentials tends to zero at every point. -/
theorem tendsto_codiff_averagedField (hL : IsLift L) (h : IsUnfolding Γ F) {ρ : ℂ × ℝ → ℝ}
    (hρ : IsWeight ρ) {y : ℂ × ℝ} (hy : 0 < y.2) :
    Tendsto (fun n => codiff (averagedField ρ (frameField (u n)) y)
      (scaledDeriv (averagedField ρ (frameField (u n))) y)) atTop (𝓝 0) := by
  set v : ℕ → Fin 3 → ℂ := fun n => codiff (averagedField ρ (frameField (u n)) y)
    (scaledDeriv (averagedField ρ (frameField (u n))) y)
  have hw : ∀ w, Tendsto (fun n => frobInner (v n) w) atTop (𝓝 0) := by
    intro w
    have hK := isCompact_averageTestSupport hρ y
    have hKU := averageTestSupport_subset hρ hy
    have h0 : ∀ x ∉ averageTestSupport ρ y, averageTest ρ y w x = 0 := fun x hx =>
      averageTest_eq_zero hy hx
    have hψ := (contDiff_averageTest hρ hy w).contDiffOn (s := {x | 0 < x.2})
    have hg := isEquivariant_periodize (L := L) h hψ hK hKU h0
    have hgE := energy_periodize_ne_top (L := L) hL h hψ hK hKU h0
    have hv : ∀ n, frobInner (v n) w = energyInner F (u n) (periodize L (averageTest ρ y w)) := by
      intro n
      rw [energyInner_periodize hL h (hu.isEquivariant n) hψ hK hKU h0, integral_comp_coords,
        frobInner_codiff_averagedField hρ (contDiffOn_frameField (hu.isEquivariant n).contDiffOn)
          hy w]
      refine setIntegral_congr_fun (isOpen_lt continuous_const continuous_snd).measurableSet
        fun x _ => ?_
      simp [energyPair, div_eq_inv_mul]
    refine squeeze_zero_norm (a := fun n : ℕ =>
      Real.sqrt ((energy F (periodize L (averageTest ρ y w))).toReal / (n + 1))) (fun n => ?_) ?_
    · rw [Real.norm_eq_abs, hv]
      exact Real.abs_le_sqrt (hu.energyInner_sq_le n hg hgE)
    · have := ((tendsto_const_div_atTop_nhds_zero_nat
        (energy F (periodize L (averageTest ρ y w))).toReal).comp (tendsto_add_atTop_nat 1)).sqrt
      simpa [Function.comp_def] using this
  refine tendsto_pi_nhds.2 fun l => ?_
  set k : Fin 3 → ℂ := ![1, 1 / 2, 1]
  have hsplit : ∀ n, v n l = (frobInner (v n) (Pi.single l (k l)) : ℂ) +
      (frobInner (v n) (Pi.single l (k l * Complex.I)) : ℂ) * Complex.I := fun n => by
    fin_cases l <;> apply Complex.ext <;> simp [frobInner, k] <;> ring
  refine Tendsto.congr (fun n => (hsplit n).symm) ?_
  have hc := fun w => (Complex.continuous_ofReal.tendsto 0).comp (hw w)
  simpa using
    (hc (Pi.single l (k l))).add ((hc (Pi.single l (k l * Complex.I))).mul_const Complex.I)

end IsMinimising

end SpineCalculus.InfinitesimalRigidity

end
