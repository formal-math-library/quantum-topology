/-
The monopoles below a level lie in finitely many structures.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Patching
import Canon.Lemmas.SeibergWitten.Cylinder.EndSolutions.Conjugate
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Degree
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.EndFields
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.EndGauge
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.Energy

/-!
# A sequence of monopoles below a level has a subsequence in one field

For regular data of a piece with ends take monopoles with degrees against the class below a
bound.  Each is conjugate to one whose field has the direction of the field of the ends there, the
energies on the ends of these are bounded, and in the unitary gauge they tend to the reference at
one rate.  Their curvatures are bounded on compact sets, so infinitely many are conjugate, by maps
which are one off a compact set, to monopoles of one field.  These keep the rate along the ends
and have one-forms at a bounded distance from the reference in the square mean.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.exists_infinite_isConjugate_field`: the
  subsequence.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.Data

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.Data b)

/-- The gauge field of a representative is near that of the reference where the pair is. -/
private theorem eLpNorm_snd_sub_le (f : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)) (V : Set P.carrier) :
    eLpNorm (fun x => (f x).2 - (d.reference x).2) 2 ((frameVolume d.frame).restrict V) ≤
      eLpNorm (fun x => f x - d.reference x) 2 ((frameVolume d.frame).restrict V) :=
  eLpNorm_mono fun x => by
    rw [← Prod.snd_sub]
    exact norm_snd_le _

/-- **One field for infinitely many monopoles below a level**, with one rate along the ends and
one-forms at a bounded distance from that of the reference. -/
theorem exists_infinite_isConjugate_field (hE : P.numEnds ≠ 0) (c : ℝ) {u : ℕ → P.Field}
    {f : ℕ → P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hu : ∀ k, IsEndField d.isFrame d.endField (u k))
    (hf : ∀ k, IsEndMonopole d.isFrame (u k) (d.form (u k)) d.reference (f k))
    (hc : ∀ k, ∑ j, d.periods j * d.degree (u k) j ≤ c) :
    ∃ (S : Set ℕ) (v : P.Field) (w : ℕ → P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)) (T : ℝ)
      (tail : ℕ → ℝ≥0∞) (t : ℕ → ℝ) (C : ℝ≥0),
      S.Infinite ∧ IsEndField d.isFrame d.endField v ∧
      (∀ x, T < d.exhaustion x → direction d.isFrame v x = direction d.isFrame d.endField x) ∧
      ∑ j, d.periods j * d.degree v j ≤ c ∧
      Tendsto tail atTop (𝓝 0) ∧ Tendsto t atTop (𝓝 0) ∧
      ∀ k ∈ S, IsConjugate d.isFrame (u k, f k) (v, w k) ∧
        IsEndMonopole d.isFrame v (d.form v) d.reference (w k) ∧
        eLpNorm (fun x => (w k x).2 - (d.reference x).2) 2 (frameVolume d.frame) ≤ C ∧
        ∀ m : ℕ,
          eLpNorm (fun x => w k x - d.reference x) 2
            ((frameVolume d.frame).restrict {x | T + m < d.exhaustion x}) ≤ tail m ∧
          (∀ i, eLpNorm (fun x => frameDeriv d.frame i (w k) x -
              frameDeriv d.frame i d.reference x)
            2 ((frameVolume d.frame).restrict {x | T + m < d.exhaustion x}) ≤ tail m) ∧
          ∀ x, T + m < d.exhaustion x → ‖w k x - d.reference x‖ ≤ t m := by
  classical
  have := isLocallyFiniteMeasure_frameVolume d.isFrame
  obtain ⟨𝓛, B₀, h𝓛, hd₀⟩ := d.exists_isControlled
  obtain ⟨B, hB'⟩ := PreData.exists_energy_le_level (b := b) hE d.strength B₀ c
  obtain ⟨T, tail, t, htail, ht, hrep'⟩ :=
    PreData.exists_unitary_representative (b := b) d.strength_pos h𝓛 B₀ B
  have hB := hB' 𝓛 d.toPreData hd₀
  have hrep := hrep' d.toPreData hd₀
  -- representatives with one rate along the ends
  have hex : ∀ k, ∃ (v : P.Field) (f' : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)),
      IsConjugate d.isFrame (u k, f k) (v, f') ∧ IsEndField d.isFrame d.endField v ∧
      IsEndMonopole d.isFrame v (d.form v) d.reference f' ∧
      ∑ j, d.periods j * d.degree v j ≤ c ∧
      (∀ x, T < d.exhaustion x →
        direction d.isFrame v x = direction d.isFrame d.endField x) ∧
      ∀ m : ℕ,
        eLpNorm (fun x => f' x - d.reference x) 2
          ((frameVolume d.frame).restrict {x | T + m < d.exhaustion x}) ≤ tail m ∧
        (∀ i, eLpNorm (fun x => frameDeriv d.frame i f' x - frameDeriv d.frame i d.reference x)
          2 ((frameVolume d.frame).restrict {x | T + m < d.exhaustion x}) ≤ tail m) ∧
        ∀ x, T + m < d.exhaustion x → ‖f' x - d.reference x‖ ≤ t m := fun k => by
    obtain ⟨v₁, f₁, h₁, hv₁, hf₁, hd₁⟩ := d.exists_isConjugate_endField (hu k) (hf k)
    have hc₁ : ∑ j, d.periods j * d.degree v₁ j ≤ c := by
      refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) (hc k)
      exact congrArg _ (d.degree_eq_of_isConjugate (p := ⟨(u k, f k), hu k, hf k⟩)
        (q := ⟨(v₁, f₁), hv₁, hf₁⟩) h₁ j).symm
    obtain ⟨hi, hI⟩ := hB v₁ f₁ hv₁ hf₁ hd₁ hc₁
    obtain ⟨v, f', h, hv, hf', hd, hrate⟩ := hrep v₁ f₁ hv₁ hf₁ hd₁ hi hI
    refine ⟨v, f', h₁.trans h, hv, hf', ?_, hd, hrate⟩
    refine le_of_eq_of_le (Finset.sum_congr rfl fun j _ => ?_) hc₁
    exact congrArg _ (d.degree_eq_of_isConjugate (p := ⟨(v₁, f₁), hv₁, hf₁⟩)
      (q := ⟨(v, f'), hv, hf'⟩) h j).symm
  choose v f' hconj hv hf' hlev hdir hrate using hex
  have hdirs : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction d.isFrame (v k)) := fun k =>
    contMDiff_direction d.isFrame (v k) (hv k).contMDiff (hv k).ne_zero
  have hunit : ∀ k x, direction d.isFrame (v k) x ⬝ᵥ direction d.isFrame (v k) x = 1 := fun k x =>
    dotProduct_direction_self d.isFrame (v k) ((hv k).ne_zero x)
  -- a depth from which on the distances are finite
  obtain ⟨m₁, hm₁⟩ := eventually_atTop.1 (htail.eventually (gt_mem_nhds one_pos))
  set τ := d.exhaustion
  have hτ : Continuous τ := d.contMDiff_exhaustion.continuous
  set V := {x | T + m₁ < τ x}
  set F := {x | T + m₁ + 1 ≤ τ x}
  have hK : IsCompact (interior F)ᶜ := by
    refine (d.isCompact_le (T + m₁ + 1)).of_isClosed_subset isOpen_interior.isClosed_compl ?_
    intro x hx
    by_contra h
    exact hx (interior_maximal (show {y | T + m₁ + 1 < τ y} ⊆ F from
      fun y (hy : T + m₁ + 1 < τ y) => hy.le) (isOpen_lt continuous_const hτ)
      (show T + m₁ + 1 < τ x from lt_of_not_ge h))
  set a : ℕ → P.carrier → Fin 3 → ℝ := fun k x => (f' k x).2
  have hsnd : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (a k) := fun k =>
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp (hf' k).contMDiff
  have hda : ∀ k x, (fun i => frameDeriv d.frame i (a k) x) =
      fun i => (frameDeriv d.frame i (f' k) x).2 := fun k x => funext fun i =>
    frameDeriv_clm_apply d.frame i (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
      ((hf' k).contMDiff.mdifferentiableAt (by simp))
  have haR : ∀ k, AEStronglyMeasurable (fun x => (f' k x).2 - (d.reference x).2)
      ((frameVolume d.frame).restrict V) := fun k =>
    ((hsnd k).continuous.sub
      (continuous_snd.comp d.contMDiff_reference.continuous)).aestronglyMeasurable
  have hbd : ∀ k, eLpNorm (fun x => (f' k x).2 - (d.reference x).2) 2
      ((frameVolume d.frame).restrict V) ≤ 1 := fun k =>
    (d.eLpNorm_snd_sub_le (f' k) V).trans (((hrate k m₁).1).trans (hm₁ m₁ le_rfl).le)
  obtain ⟨S, j, L, C, hS, -, hL, hg⟩ := exists_infinite_conjugate (he := d.isFrame) (u := v)
    (V := V) (F := F) (isOpen_lt continuous_const hτ) (isClosed_le continuous_const hτ)
    (fun x (hx : T + m₁ + 1 ≤ τ x) => show T + m₁ < τ x by linarith) hK hdirs hunit hsnd
    (fun k x (hx : T + m₁ < τ x) => by
      have h : T < τ x := lt_of_le_of_lt (le_add_of_nonneg_right (Nat.cast_nonneg _)) hx
      rw [hdir k x h, hdir 0 x h])
    (fun K hK => by
      obtain ⟨C, hC⟩ := d.exists_eLpNorm_curvature_le_level hE c hK
      exact ⟨C, fun k => by
        simp only [hda]
        exact hC (v k) (f' k) (hv k) (hf' k) (hlev k)⟩)
    ⟨2, fun k => by
      have h : (fun x i => a k x i - a 0 x i) = (fun x => (f' k x).2 - (d.reference x).2) -
          fun x => (f' 0 x).2 - (d.reference x).2 := by
        funext x i
        simp [a]
      rw [h]
      refine (eLpNorm_sub_le (haR k) (haR 0) one_le_two).trans ?_
      exact (add_le_add (hbd k) (hbd 0)).trans (by norm_num)⟩
  choose! g hgs hgn hgL hgc hgb using hg
  obtain ⟨M, hM⟩ := (hL.image hτ).bddAbove
  obtain ⟨m₀, hm₀⟩ := exists_nat_ge (M - T)
  set w : ℕ → P.carrier → ℍ[ℝ] × (Fin 3 → ℝ) := fun k x =>
    ((f' k x).1 * g k x, (f' k x).2 + conjugationForm d.isFrame (v k) (g k) x)
  set aj := fun x => (f' j x).2 - (d.reference x).2
  have haj : MemLp aj 2 (frameVolume d.frame) := (hf' j).memLp_sub.snd
  refine ⟨S, v j, w, T + m₀, fun m => tail (m₀ + m), fun m => t (m₀ + m),
    C + (eLpNorm aj 2 (frameVolume d.frame)).toNNReal, hS, hv j,
    fun x hx => hdir j x (lt_of_le_of_lt (le_add_of_nonneg_right (Nat.cast_nonneg _)) hx), hlev j,
    htail.comp (tendsto_atTop_mono (fun m => Nat.le_add_left m m₀) tendsto_id),
    ht.comp (tendsto_atTop_mono (fun m => Nat.le_add_left m m₀) tendsto_id),
    fun k hk => ?_⟩
  have hc' : IsConjugate d.isFrame (v k, f' k) (v j, w k) :=
    ⟨g k, hgs k hk, hgn k hk, hgc k hk, fun x => rfl⟩
  have hw : IsEndMonopole d.isFrame (v j) (d.form (v j)) d.reference (w k) := by
    rw [show d.form (v j) = d.form (v k) from (d.form_conjugate _ _ hc').symm]
    exact (hf' k).conjugate_of_eq_one (hdirs k) (hunit k) (hgs k hk) (hgn k hk) (hgc k hk) hL
      (hgL k hk)
  refine ⟨(hconj k).trans hc', hw, ?_, fun m => ?_⟩
  · have h : (fun x => (w k x).2 - (d.reference x).2) =
        (fun x i => a k x i + conjugationForm d.isFrame (v k) (g k) x i - a j x i) + aj := by
      funext x i
      simp [w, a, aj]
    have hm := ((continuous_snd.comp hw.contMDiff.continuous).sub (hsnd j).continuous)
    rw [h]
    refine (eLpNorm_add_le ?_ haj.1 one_le_two).trans ?_
    · exact hm.aestronglyMeasurable.congr (ae_of_all _ fun x => funext fun i => by simp [w, a])
    · rw [ENNReal.coe_add, ENNReal.coe_toNNReal haj.eLpNorm_ne_top]
      exact add_le_add (hgb k hk) le_rfl
  · set W := {x | T + m₀ + m < τ x}
    have hW : W = {x | T + (m₀ + m : ℕ) < τ x} := by simp [W, add_assoc]
    have hWo : IsOpen W := isOpen_lt continuous_const hτ
    have heq : ∀ x ∈ W, w k =ᶠ[𝓝 x] f' k := fun x hx => by
      have hxL : x ∉ L := fun h => by
        have := hM (mem_image_of_mem _ h)
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        linarith [show T + m₀ + m < τ x from hx]
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hxL] with y hy
      have h0 : ∀ i, frameDeriv d.frame i (g k) y = 0 := fun i =>
        frameDeriv_eq_zero_of_eqOn hL.isClosed.isOpen_compl (fun z hz => hgL k hk z hz) hy i
      have hθ : conjugationForm d.isFrame (v k) (g k) y = 0 := by
        funext i
        simp [conjugationForm, mulFrameVec, h0, imVec, dotProduct, Fin.sum_univ_three]
      simp [w, hgL k hk y hy, hθ]
    obtain ⟨r₁, r₂, r₃⟩ := hrate k (m₀ + m)
    rw [← hW] at r₁ r₂
    refine ⟨le_of_eq_of_le (eLpNorm_congr_ae ?_) r₁, fun i =>
      le_of_eq_of_le (eLpNorm_congr_ae ?_) (r₂ i), fun x hx => ?_⟩
    · exact ae_restrict_of_forall_mem hWo.measurableSet fun x hx => by
        simp only [(heq x hx).eq_of_nhds]
    · exact ae_restrict_of_forall_mem hWo.measurableSet fun x hx => by
        simp only [frameDeriv, (heq x hx).mfderiv_eq]
        rfl
    · rw [(heq x hx).eq_of_nhds]
      exact r₃ x (by push_cast; linarith [show T + m₀ + m < τ x from hx])

end SeibergWitten.TorsionSide.TorusManifold.Data

end
