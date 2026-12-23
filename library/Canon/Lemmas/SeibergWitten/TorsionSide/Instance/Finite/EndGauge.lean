/-
Representatives of monopoles of a datum in the unitary gauge along the ends.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Phase
import Canon.Lemmas.SeibergWitten.Cylinder.NeckBridge.UnitaryConjugation
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.EndDecay
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Finite.EndTail

/-!
# The unitary gauge along the ends

A monopole of a datum whose energy on the ends is at most a given number is conjugate to one
which beyond a depth depending on that number only is in the unitary gauge.  The field of this
representative has there the direction of the field of the ends, and its distance to the reference
tends to zero along the ends, in the square mean with the derivatives and pointwise, at rates
which depend on the bound only and are common to all data with common bounds.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_unitary_representative`: the
  representative.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.PreData

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.PreData b)

/-- The derivative of the distance to the reference. -/
theorem frameDeriv_sub_reference {f : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ f) (k : Fin 3) (x : P.carrier) :
    frameDeriv d.frame k (fun y => f y - d.reference y) x =
      frameDeriv d.frame k f x - frameDeriv d.frame k d.reference x := by
  refine eq_sub_of_add_eq ?_
  rw [← frameDeriv_fun_add d.frame k ((hf.sub d.contMDiff_reference).mdifferentiableAt (by simp))
    (d.contMDiff_reference.mdifferentiableAt (by simp))]
  simp only [sub_add_cancel]

/-- **The conjugation to the unitary gauge**: beyond a depth from which on `α` has no zero the
conjugated monopole, less the reference, is the monopole in the unitary gauge. -/
theorem exists_conjugate_reading {u : P.Field} {f : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hu : IsEndField d.isFrame d.endField u)
    (hf : IsEndMonopole d.isFrame u (d.form u) d.reference f)
    (hdir : ∀ x, 1 < d.exhaustion x → direction d.isFrame u x = direction d.isFrame d.endField x)
    {T : ℝ} (hT : 1 ≤ T) (hα : ∀ x, T < d.exhaustion x →
      alphaSq (flatReading d.isFrame d.endField f x).1 ≠ 0) :
    ∃ (v : P.Field) (f' : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)),
      IsConjugate d.isFrame (u, f) (v, f') ∧ IsEndField d.isFrame d.endField v ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ f' ∧
      (∀ x, seibergWittenAt d.isFrame v (d.form v) x
        (f' x, fun k => frameDeriv d.frame k f' x) = 0) ∧
      (∀ x, T + 1 < d.exhaustion x →
        direction d.isFrame v x = direction d.isFrame d.endField x) ∧
      ∀ i (y : Fin 3 → ℝ), T < y 2 →
        flatReading d.isFrame d.endField (fun x => f' x - d.reference x) (d.endChart i y) =
          unitaryField d.strength
            (fun z => (flatReading d.isFrame d.endField f (d.endChart i z)).1)
            (fun z => (flatReading d.isFrame d.endField f (d.endChart i z)).2) y := by
  have hn : ∀ x, direction d.isFrame u x ⬝ᵥ direction d.isFrame u x = 1 := fun x =>
    dotProduct_direction_self d.isFrame u (hu.ne_zero x)
  have hns := contMDiff_direction d.isFrame u hu.contMDiff hu.ne_zero
  have hU := d.isRotatedFlatRegion
  have hflat : ∀ x, 1 < d.exhaustion x →
      flatReading d.isFrame u f x = flatReading d.isFrame d.endField f x := fun x hx =>
    flatReading_congr (hdir x hx) f
  obtain ⟨g, hg, hg1, hgp⟩ := exists_conjugation_unitaryPhase (he := d.isFrame) (u := u)
    finrank_euclideanSpace_fin hns hn d.contMDiff_exhaustion hf.contMDiff (T := T)
    (fun x hx => by rw [hdir x (hT.trans_lt hx)]; exact d.direction_two x (by linarith))
    (fun x hx => by rw [hflat x (hT.trans_lt hx)]; exact hα x hx)
  set m : P.carrier → Fin 3 → ℝ := fun x => conjVec (g x) (direction d.isFrame u x)
  have hms : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m :=
    imVecCLM.contMDiff.comp (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
      (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (contMDiff_star_quaternion hg)
        (imQCLM.contMDiff.comp hns)) hg)
  obtain ⟨v, hvs, hv0, hv⟩ := exists_field_direction hms (fun x => by
    rw [conjVec_dotProduct_conjVec, hg1, hn]; norm_num) d.isFrame
  have hconj : ∀ x, imQ (direction d.isFrame v x) =
      star (g x) * imQ (direction d.isFrame u x) * g x := fun x => by
    rw [hv]
    exact imQ_conjVec _ _
  have hfar : ∀ x, T + 1 < d.exhaustion x →
      direction d.isFrame v x = direction d.isFrame d.endField x := fun x hx => by
    rw [hv, ← hdir x (by linarith)]
    show imVec (star (g x) * imQ (direction d.isFrame u x) * g x) = _
    rw [hgp x hx.le, star_spinorSMul_one_mul (hn x) (norm_unitaryPhase (by
      rw [hflat x (by linarith)]; exact hα x (by linarith))), imVec_imQ]
  set f' : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ) := fun x =>
    ((f x).1 * g x, (f x).2 + conjugationForm d.isFrame u g x)
  have h1 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => (f x).1 :=
    (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contDiff.contMDiff.comp hf.contMDiff
  have h2 : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun x => (f x).2 :=
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).contDiff.contMDiff.comp hf.contMDiff
  have hg' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => (f x).1 * g x :=
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) h1 hg
  have hc := contMDiff_conjugationForm hns hg
  have hf' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ f' :=
    hg'.prodMk_space (h2.add hc)
  have hcj : IsConjugate d.isFrame (u, f) (v, f') := ⟨g, hg, hg1, hconj, fun x => rfl⟩
  refine ⟨v, f', hcj, ⟨hvs, hv0, {x | d.exhaustion x ≤ T + 1}, d.isCompact_le _,
    fun x hx => hfar x (not_le.1 hx)⟩, hf', fun x => ?_, hfar, fun i y hy => ?_⟩
  · have hJ : ((f' x, fun k => frameDeriv d.frame k f' x) :
        (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) =
        conjugationJet d.isFrame u g x (f x, fun k => frameDeriv d.frame k f x) := by
      refine Prod.ext rfl (funext fun k => Prod.ext ?_ ?_)
      · refine (frameDeriv_clm_apply d.frame k (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))
          (hf'.mdifferentiableAt (by simp))).symm.trans ?_
        show frameDeriv d.frame k (fun z => (f z).1 * g z) x =
          (frameDeriv d.frame k f x).1 * g x + (f x).1 * frameDeriv d.frame k g x
        rw [frameDeriv_fun_mul d.frame k (h1.mdifferentiableAt (by simp))
          (hg.mdifferentiableAt (by simp)),
          show frameDeriv d.frame k (fun z => (f z).1) x = (frameDeriv d.frame k f x).1 from
            frameDeriv_clm_apply d.frame k (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ))
              (hf.contMDiff.mdifferentiableAt (by simp)), add_comm]
      · refine (frameDeriv_clm_apply d.frame k (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
          (hf'.mdifferentiableAt (by simp))).symm.trans ?_
        show frameDeriv d.frame k (fun z => (f z).2 + conjugationForm d.isFrame u g z) x = _
        rw [frameDeriv_fun_add d.frame k (h2.mdifferentiableAt (by simp))
          (hc.mdifferentiableAt (by simp)),
          show frameDeriv d.frame k (fun z => (f z).2) x = (frameDeriv d.frame k f x).2 from
            frameDeriv_clm_apply d.frame k (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
              (hf.contMDiff.mdifferentiableAt (by simp))]
        rfl
    rw [← d.form_conjugate (u, f) (v, f') hcj, hJ, seibergWittenAt_conjugationJet hns hn hg hg1
      hconj, hf.equation x]
    simp
  set Φ := d.endChart i
  have hO : IsOpen {z : Fin 3 → ℝ | 0 < z 2} := isOpen_lt continuous_const (continuous_apply 2)
  have hΦ := (d.contMDiff_endChart i).contMDiffOn (s := {z : Fin 3 → ℝ | 0 < z 2})
  have hy0 : 0 < y 2 := by linarith
  have hΦU : MapsTo Φ {z : Fin 3 → ℝ | 0 < z 2} {x | 0 < d.exhaustion x} := fun z hz =>
    show 0 < d.exhaustion (Φ z) by
      linarith [show 1 < d.exhaustion (Φ z) from d.mapsTo_endChart i hz]
  have hτ : T + 1 < d.exhaustion (Φ y) := by
    rw [d.exhaustion_endChart i hy0]
    linarith
  have hgev : g =ᶠ[𝓝 (Φ y)] fun x => spinorSMul (direction d.isFrame d.endField x)
      (unitaryPhase (flatReading d.isFrame d.endField f x).1)⁻¹ 1 := by
    filter_upwards [(isOpen_lt continuous_const d.contMDiff_exhaustion.continuous).mem_nhds hτ]
      with x (hx : T + 1 < d.exhaustion x)
    rw [hgp x hx.le, hdir x (by linarith), hflat x (by linarith)]
  have hread : flatReading d.isFrame d.endField f' (Φ y) = flatReading d.isFrame d.endField
      (fun x => ((f x).1 * g x, (f x).2 + conjugationForm d.isFrame d.endField g x)) (Φ y) := by
    simp only [flatReading, f', conjugationForm_congr_direction (g := g)
      (hdir (Φ y) (by linarith : (1 : ℝ) < d.exhaustion (Φ y)))]
  have href := (hU.flatReading_reference d.isEndField.contMDiff d.isEndField.ne_zero hO hΦ hΦU
    (fun z hz => d.mfderiv_endChart i hz) d.contMDiff_reference.contMDiffOn d.reference_equation
    d.strength_pos d.reference_spinor hy0).1
  rw [flatReading_sub, hread, href, hU.flatReading_conjugate d.isEndField.contMDiff
    d.isEndField.ne_zero hO hΦ hΦU (fun z hz => d.mfderiv_endChart i hz) d.strength
    hf.contMDiff.contMDiffOn hy0 (hα _ (by linarith)) hgev]
  simp [Φ]

/-- **Monopoles of bounded energy in the unitary gauge along the ends**: beyond one depth the
conjugate has the direction of the field of the ends and tends to the reference at one rate. -/
theorem exists_unitary_representative {r : ℝ} (hr : 0 < r)
    {𝓛 : Fin P.numEnds → Set (Set (Fin 3 → ℝ))} (h𝓛 : ∀ i, HasSliceNets (𝓛 i)) (B₀ E₀ : ℝ) :
    ∃ (T : ℝ) (tail : ℕ → ℝ≥0∞) (t : ℕ → ℝ),
      Tendsto tail atTop (𝓝 0) ∧ Tendsto t atTop (𝓝 0) ∧
      ∀ d : P.PreData b, d.IsControlled r 𝓛 B₀ → ∀ (u : P.Field) (f : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)),
        IsEndField d.isFrame d.endField u →
        IsEndMonopole d.isFrame u (d.form u) d.reference f →
        (∀ x, 1 < d.exhaustion x →
          direction d.isFrame u x = direction d.isFrame d.endField x) →
        IntegrableOn (fun x => ∑ j, ‖spinorDeriv d.isFrame u x (f x).2 (f x).1
            (fun l => (frameDeriv d.frame l f x).1) j‖ ^ 2
          + (‖(f x).1‖ ^ 2 - 4 * d.strength) ^ 2 / 8
          + 2 * d.strength * normalBetaSq (direction d.isFrame u x) (f x).1)
          {x | 0 < d.exhaustion x} (frameVolume d.frame) →
        ∫ x in {x | 0 < d.exhaustion x}, (∑ j, ‖spinorDeriv d.isFrame u x (f x).2 (f x).1
            (fun l => (frameDeriv d.frame l f x).1) j‖ ^ 2
          + (‖(f x).1‖ ^ 2 - 4 * d.strength) ^ 2 / 8
          + 2 * d.strength * normalBetaSq (direction d.isFrame u x) (f x).1)
          ∂frameVolume d.frame ≤ E₀ →
        ∃ (v : P.Field) (f' : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)),
          IsConjugate d.isFrame (u, f) (v, f') ∧ IsEndField d.isFrame d.endField v ∧
          IsEndMonopole d.isFrame v (d.form v) d.reference f' ∧
          (∀ x, T < d.exhaustion x →
            direction d.isFrame v x = direction d.isFrame d.endField x) ∧
          ∀ m : ℕ,
            eLpNorm (fun x => f' x - d.reference x) 2
              ((frameVolume d.frame).restrict {x | T + m < d.exhaustion x}) ≤ tail m ∧
            (∀ k, eLpNorm (fun x => frameDeriv d.frame k f' x - frameDeriv d.frame k d.reference x)
              2 ((frameVolume d.frame).restrict {x | T + m < d.exhaustion x}) ≤ tail m) ∧
            ∀ x, T + m < d.exhaustion x → ‖f' x - d.reference x‖ ≤ t m := by
  classical
  choose δ θ B hδ hθ hθ1 hB h using fun i : Fin P.numEnds =>
    exists_decay_endChart (b := b) hr i (h𝓛 i) B₀
  obtain ⟨C₀, hC0, hC'⟩ := exists_tail_le (P := P) (b := b) B₀
  set C : Fin P.numEnds → ℝ := fun _ => C₀
  obtain ⟨ε, ⟨hεr, hεδ⟩, hε⟩ := ((((eventually_lt_nhds (show (0 : ℝ) < 4 * r by
    positivity)).and (eventually_all.2 fun i => eventually_le_nhds (hδ i))).filter_mono
      nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ))).exists
  replace hε : 0 < ε := hε
  have hεk : ∀ k : ℕ, ε / (k + 1 : ℝ) ≤ ε := fun k =>
    div_le_self hε.le (le_add_of_nonneg_left (Nat.cast_nonneg k))
  choose D hD using fun i (k : ℕ) =>
    h i (ε / (k + 1 : ℝ)) (by positivity) ((hεk k).trans (hεδ i)) E₀
  set Ds : ℕ → ℝ := fun k => ∑ i, max (D i k) 0
  have hDs : ∀ i k, D i k ≤ Ds k := fun i k => (le_max_left _ _).trans
    (Finset.single_le_sum (f := fun i => max (D i k) 0) (fun _ _ => le_max_right _ _)
      (Finset.mem_univ i))
  have hDs0 : 0 ≤ Ds 0 := Finset.sum_nonneg fun _ _ => le_max_right _ _
  set S : Fin P.numEnds → ℕ → ℝ≥0∞ := fun i k => ENNReal.ofReal (C i) *
    ∑' m : ℕ, ENNReal.ofReal (B i * θ i ^ (m + k) * ε)
  have hsum : ∀ i, Summable fun m => B i * θ i ^ m * ε := fun i =>
    ((summable_geometric_of_lt_one (hθ i).le (hθ1 i)).mul_left (B i)).mul_right ε
  have hS : ∀ i k, S i k ≠ ⊤ := fun i k => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ((summable_nat_add_iff k).2 (hsum i)).tsum_ofReal_lt_top.ne
  set tail : ℕ → ℝ≥0∞ := fun m => (∑ i, S i (m / 2 + 1)) ^ (1 / 2 : ℝ)
  have hhalf : Tendsto (fun m : ℕ => m / 2 + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (Nat.tendsto_div_const_atTop two_ne_zero)
  set K : ℕ → ℕ := fun m => Nat.findGreatest (fun j => Ds j ≤ Ds 0 + 5 + m) m
  have hK : Tendsto K atTop atTop := tendsto_atTop.2 fun j => by
    filter_upwards [eventually_ge_atTop j, eventually_ge_atTop ⌈Ds j⌉₊] with m h1 h2
    refine Nat.le_findGreatest h1 ?_
    linarith [Nat.ceil_le.1 h2]
  have hK1 : ∀ m, Ds (K m) ≤ Ds 0 + 5 + m := fun m =>
    Nat.findGreatest_spec (P := fun j => Ds j ≤ Ds 0 + 5 + m) (Nat.zero_le m)
      (by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith)
  refine ⟨Ds 0 + 6, tail, fun m => √((5 + 12 / r) * (ε / (K m + 1 : ℝ))), ?_, ?_,
    fun d hd₀ u f hu hf hdir hint hE => ?_⟩
  · have h0 : Tendsto (fun m => ∑ i, S i (m / 2 + 1)) atTop (𝓝 0) := by
      rw [show (0 : ℝ≥0∞) = ∑ _i : Fin P.numEnds, (0 : ℝ≥0∞) from Finset.sum_const_zero.symm]
      refine tendsto_finsetSum _ fun i _ => ?_
      rw [← mul_zero (ENNReal.ofReal (C i))]
      exact ENNReal.Tendsto.const_mul ((ENNReal.tendsto_sum_nat_add _
        (hsum i).tsum_ofReal_lt_top.ne).comp hhalf) (Or.inr ENNReal.ofReal_ne_top)
    simpa [tail, Function.comp_def] using ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp h0
  · have h1 : Tendsto (fun m => ε / (K m + 1 : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1
        (tendsto_natCast_atTop_atTop.comp hK))
    simpa using ((h1.const_mul (5 + 12 / r)).sqrt)
  have hd := fun i k => hD i k d hd₀ u f hu hf hdir hint hE
  have hC := hC' r 𝓛 d hd₀
  obtain rfl := hd₀.strength_eq
  have hcov : ∀ {x}, 1 < d.exhaustion x →
      ∃ i y, d.endChart i y = x ∧ 0 < y 2 ∧ y 2 = d.exhaustion x - 1 := fun {x} hx => by
    obtain ⟨i, y, hy, rfl⟩ := d.exists_endChart_eq hx
    exact ⟨i, y, rfl, hy, by rw [d.exhaustion_endChart i hy]; ring⟩
  have hα : ∀ x, Ds 0 + 2 < d.exhaustion x →
      alphaSq (flatReading d.isFrame d.endField f x).1 ≠ 0 := fun x hx h0 => by
    obtain ⟨i, y, rfl, -, hy⟩ := hcov (show 1 < d.exhaustion x by linarith)
    have h1 := ((hd i 0).1 y (by linarith [hDs i 0])).1
    rw [h0, zero_sub, abs_neg, abs_of_pos (by positivity)] at h1
    linarith [h1.trans (hεk 0)]
  obtain ⟨v, f', hcj, hv, hf', heq, hfar, hW⟩ :=
    d.exists_conjugate_reading hu hf hdir (T := Ds 0 + 2) (by linarith) hα
  set p : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ) := fun x => f' x - d.reference x
  have hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ p := hf'.sub d.contMDiff_reference
  have hdp : ∀ k, (fun x => frameDeriv d.frame k f' x - frameDeriv d.frame k d.reference x) =
      frameDeriv d.frame k p := fun k => funext fun x => (d.frameDeriv_sub_reference hf' k x).symm
  have hbd : ∀ i (m : ℕ), ∀ q ∈ insert p (range fun k => frameDeriv d.frame k p),
      ∫⁻ x in d.endChart i '' {y | Ds 0 + 5 + m ≤ y 2}, ‖q x‖ₑ ^ 2 ∂frameVolume d.frame ≤
        S i (m / 2 + 1) := by
    intro i m q hq
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hm2 : 2 * ((m / 2 : ℕ) : ℝ) ≤ m := by
      exact_mod_cast Nat.mul_div_le m 2
    obtain ⟨h1, h2⟩ := hC i p hp _ (Ds 0 + 2) (by linarith) (hW i) (Ds 0 + 5 + m) (by linarith)
      (fun j : ℕ => B i * θ i ^ (j + (m / 2 + 1)) * ε) fun j => by
        refine ((hd i 0).2 (j + (m / 2 + 1)) _ (by omega) ?_).trans (le_of_eq (by simp))
        push_cast
        linarith [hDs i 0]
    rcases hq with rfl | ⟨k, rfl⟩
    exacts [h1, h2 k]
  have hnorm : ∀ (m : ℕ), ∀ q ∈ insert p (range fun k => frameDeriv d.frame k p),
      eLpNorm q 2 ((frameVolume d.frame).restrict
        {x | Ds 0 + 6 + m < d.exhaustion x}) ≤ tail m := by
    intro m q hq
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    have hsub : {x | Ds 0 + 6 + m < d.exhaustion x} ⊆
        ⋃ i, d.endChart i '' {y | Ds 0 + 5 + m ≤ y 2} := fun x hx => by
      have hx : Ds 0 + 6 + m < d.exhaustion x := hx
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      obtain ⟨i, y, rfl, -, hy⟩ := hcov (show 1 < d.exhaustion x by linarith)
      exact mem_iUnion.2 ⟨i, y, show _ ≤ y 2 by linarith, rfl⟩
    refine (lintegral_mono_set hsub).trans ((lintegral_iUnion_le _ _).trans ?_)
    rw [tsum_fintype]
    exact Finset.sum_le_sum fun i _ => hbd i m q hq
  have hmem : ∀ q ∈ insert p (range fun k => frameDeriv d.frame k p), Continuous q →
      MemLp q 2 (frameVolume d.frame) := fun q hq hqc => by
    have := isLocallyFiniteMeasure_frameVolume d.isFrame
    set Q := {x | d.exhaustion x ≤ Ds 0 + 6}
    have hQ : MeasurableSet Q := (d.isCompact_le _).measurableSet
    have := isFiniteMeasure_restrict.2
      ((d.isCompact_le (Ds 0 + 6)).measure_lt_top (μ := frameVolume d.frame)).ne
    obtain ⟨c, hc⟩ := (d.isCompact_le (Ds 0 + 6)).exists_bound_of_continuousOn hqc.continuousOn
    have h1 : MemLp (Q.indicator q) 2 (frameVolume d.frame) :=
      (memLp_indicator_iff_restrict hQ).2
        (MemLp.of_bound hqc.aestronglyMeasurable c (ae_restrict_of_forall_mem hQ hc))
    have h2 : MemLp (Qᶜ.indicator q) 2 (frameVolume d.frame) := by
      refine (memLp_indicator_iff_restrict hQ.compl).2 ⟨hqc.aestronglyMeasurable.restrict, ?_⟩
      rw [show Qᶜ = {x | Ds 0 + 6 + ((0 : ℕ) : ℝ) < d.exhaustion x} by ext x; simp [Q]]
      exact (hnorm 0 q hq).trans_lt (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
        (ENNReal.sum_ne_top.2 fun i _ => hS i _))
    simpa [Set.indicator_self_add_compl] using h1.add h2
  have hq : ∀ k, frameDeriv d.frame k p ∈ insert p (range fun k => frameDeriv d.frame k p) :=
    fun k => Or.inr ⟨k, rfl⟩
  refine ⟨v, f', hcj, hv, ⟨hf', heq, hmem p (Or.inl rfl) hp.continuous, fun k => ?_⟩,
    fun x hx => hfar x (by linarith), fun m => ⟨hnorm m p (Or.inl rfl), fun k => ?_,
      fun x hx => ?_⟩⟩
  · rw [hdp]
    exact hmem _ (hq k) (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame k)
      hp).continuous
  · rw [hdp]
    exact hnorm m _ (hq k)
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  obtain ⟨i, y, rfl, hy0, hy⟩ := hcov (show 1 < d.exhaustion x by linarith)
  refine (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (Real.sqrt_le_sqrt ?_)
  have hxU : 0 < d.exhaustion (d.endChart i y) := by linarith
  refine (norm_sq_le_pairing _).trans ?_
  rw [show f' (d.endChart i y) - d.reference (d.endChart i y) = p (d.endChart i y) from rfl,
    ← d.isRotatedFlatRegion.pairing_flatReading p hxU, hW i y (by linarith)]
  exact ((hd i (K m)).1 y (by linarith [hDs i (K m), hK1 m])).2

end SeibergWitten.TorsionSide.TorusManifold.PreData
