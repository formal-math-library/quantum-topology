/-
The logarithm of a holomorphic function with finitely many boundary zeros of sector type.
-/
import Canon.Lemmas.RiemannSurface.SectorPuncture
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Separation.Lemmas
import Mathlib.Topology.Algebra.Module.LocallyConvex

/-!
# Logarithms near several boundary punctures with values in sectors

A function on a part of the closed upper half-plane that is holomorphic inside and whose zeros are
finitely many points `q` of the axis, at each of which it is a power `κ q` of a real coordinate, is
the exponential of a function continuous up to the axis plus the sum of `κ q` times the upper
logarithm of `z - q`.  If the values on the axis lie on finitely many rays, the imaginary part of
this function is constant on the intervals of the axis, so on a half disc it continues to a
holomorphic function on the disc that is real on the axis, up to a constant.

## Main definitions

* `SectorPuncture.IsSectorZero`: a boundary zero of sector type.

## Main results

* `SectorPuncture.isSectorZero_of_argument`: the criterion by a continuous argument.
* `SectorPuncture.exists_log_sum`: the logarithm.
* `SectorPuncture.exists_eq_exp_sum`: the normal form on a half disc.
* `SectorPuncture.exp_argument_eq`: the arguments at the zeros in the normal form.
-/

open Set Filter Metric Complex
open scoped ComplexConjugate Real Topology

noncomputable section

namespace SectorPuncture

/-- Near the real point `q` the function is `exp (i a)` times the power `κ` of a holomorphic
coordinate that is real on the axis and increases along it. -/
def IsSectorZero (f : ℂ → ℂ) (q a κ : ℝ) : Prop :=
  ∃ (ρ : ℝ) (φ : ℂ → ℂ), 0 < ρ ∧ DifferentiableOn ℂ φ (ball (q : ℂ) ρ) ∧ φ q = 0 ∧
    0 < (deriv φ q).re ∧ (deriv φ q).im = 0 ∧
    ∀ z ∈ ball (q : ℂ) ρ, 0 ≤ z.im → z ≠ q → f z = exp ((a : ℂ) * I + κ * upperLog (φ z))

/-- The difference of a point and a real number is in the closed upper half-plane with it. -/
theorem sub_ofReal_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) (q : ℝ) : 0 ≤ (z - q).im := by
  simpa using hz

/-- A continuous argument with values in `[a, b]`, taking both on the axis, gives a zero of sector
type. -/
theorem isSectorZero_of_argument {f : ℂ → ℂ} {θ : ℂ → ℝ} {q r a b : ℝ} {Φ : Set ℝ} (hr : 0 < r)
    (hf : ContinuousOn f (ball (q : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hd : DifferentiableOn ℂ f (ball (q : ℂ) r ∩ {z | 0 < z.im})) (h0 : f q = 0)
    (hne : ∀ z ∈ ball (q : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}, z ≠ q → f z ≠ 0)
    (hθ : ContinuousOn θ ((ball (q : ℂ) r ∩ {z | 0 ≤ z.im}) \ {(q : ℂ)}))
    (hpolar : ∀ z ∈ ball (q : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}, z ≠ q →
      f z = (‖f z‖ : ℂ) * exp ((θ z : ℂ) * I) ∧ θ z ∈ Icc a b)
    (hΦ : Φ.Finite) (hreal : ∀ z ∈ ball (q : ℂ) r, z.im = 0 → z ≠ q → θ z ∈ Φ) (hab : a < b)
    (hboth : ∀ ε > 0, ∀ c, c = a ∨ c = b →
      ∃ z ∈ ball (q : ℂ) ε, z.im = 0 ∧ z ≠ q ∧ θ z = c) :
    IsSectorZero f q a ((b - a) / π) := by
  have hball : ∀ {ε : ℝ} {z : ℂ}, z + q ∈ ball (q : ℂ) ε ↔ z ∈ ball (0 : ℂ) ε := by
    simp [dist_eq_norm]
  have hm : ∀ z ∈ ball (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im},
      z + q ∈ ball (q : ℂ) r ∩ {z : ℂ | 0 ≤ z.im} := fun z hz =>
    ⟨hball.2 hz.1, show (0 : ℝ) ≤ (z + q).im by simpa using hz.2⟩
  have hne' : ∀ z : ℂ, z ≠ 0 → z + q ≠ q := fun z hz h => hz (by simpa using h)
  obtain ⟨ρ, φ, hρ, hρr, hφd, hφ0, hφ', hφs, hφf⟩ :=
    exists_sector_coordinate (f := fun z => f (z + q)) (θ := fun z => θ (z + q)) hr
      (hf.comp (by fun_prop) hm)
      (hd.comp (by fun_prop) fun z hz => ⟨hball.2 hz.1, show (0 : ℝ) < (z + q).im by
        simpa using hz.2⟩)
      (by simpa using h0) (fun z hz hz0 => hne _ (hm z hz) (hne' z hz0))
      (hθ.comp (by fun_prop) fun z hz => ⟨hm z hz.1, hne' z hz.2⟩)
      (fun z hz hz0 => hpolar _ (hm z hz) (hne' z hz0)) hΦ
      (fun z hz him hz0 => hreal _ (hball.2 hz) (by simpa using him) (hne' z hz0)) hab
      fun ε hε c hc => by
        obtain ⟨z, hz, him, hzq, rfl⟩ := hboth ε hε c hc
        exact ⟨z - q, hball.1 (by simpa using hz), by simpa using him,
          fun h => hzq (sub_eq_zero.1 h), by simp⟩
  have hd0 : HasDerivAt φ (deriv φ 0) 0 :=
    (hφd.differentiableAt (ball_mem_nhds 0 hρ)).hasDerivAt
  have him : (deriv φ 0).im = 0 := by
    have hconj : HasDerivAt (conj ∘ φ ∘ conj) (conj (deriv φ 0)) (conj 0) := hd0.conj_conj
    rw [map_zero] at hconj
    refine conj_eq_iff_im.1 ((hd0.unique (hconj.congr_of_eventuallyEq ?_)).symm)
    filter_upwards [ball_mem_nhds (0 : ℂ) hρ] with z hz
    simp [hφs z hz]
  have hpos : 0 < (deriv φ 0).re := by
    refine lt_of_le_of_ne ?_ fun h => hφ' (Complex.ext h.symm him)
    have hin : HasDerivAt (fun t : ℂ => t * I) I 0 := hasDerivAt_mul_const I
    have hc : HasDerivAt (fun t : ℂ => φ (t * I)) (deriv φ 0 * I) 0 :=
      HasDerivAt.comp (h₂ := φ) (0 : ℂ) (by simpa using hd0) hin
    have ht : Tendsto (fun t : ℂ => (t⁻¹ * φ (t * I)).im) (𝓝[≠] 0) (𝓝 (deriv φ 0 * I).im) := by
      refine ((continuous_im.tendsto _).comp hc.tendsto_slope).congr fun t => ?_
      simp [slope, hφ0]
    have hray : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_ofReal.tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds, by
          filter_upwards [self_mem_nhdsWithin] with s hs
          exact ofReal_ne_zero.2 (mem_Ioi.1 hs).ne'⟩
    have := ge_of_tendsto (b := (0 : ℝ)) (ht.comp hray) (by
      filter_upwards [Ioo_mem_nhdsGT hρ] with s hs
      have hsI : (s : ℂ) * I ∈ ball (0 : ℂ) ρ := by simp [abs_of_pos hs.1, hs.2]
      have := (hφf _ hsI (by simpa using hs.1.le) (by simp [hs.1.ne'])).2.1
      simp only [Function.comp_apply, ← ofReal_inv, im_ofReal_mul]
      exact mul_nonneg (inv_nonneg.2 hs.1.le) this)
    simpa using this
  have hdq : deriv (fun z => φ (z - q)) q = deriv φ 0 := by
    rw [deriv_comp_sub_const, sub_self]
  refine ⟨ρ, fun z => φ (z - q), hρ, hφd.comp (by fun_prop) fun z hz => hball.1 (by simpa using hz),
    by simpa using hφ0, hdq ▸ hpos, hdq ▸ him, fun z hz hzim hzq => ?_⟩
  have := (hφf (z - q) (hball.1 (by simpa using hz)) (sub_ofReal_im_nonneg hzim q)
    (sub_ne_zero.2 hzq)).2.2
  simpa using this

/-- On a convex set a nonvanishing continuous function has a continuous logarithm. -/
theorem exists_log_of_convex {S : Set ℂ} (hS : Convex ℝ S) (F : ℂ → ℂ) (hF : ContinuousOn F S)
    (h0 : ∀ z ∈ S, F z ≠ 0) :
    ∃ L : ℂ → ℂ, ContinuousOn L S ∧ ∀ z ∈ S, exp (L z) = F z := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨0, continuousOn_empty _, by simp⟩
  have := hS.contractibleSpace ⟨z₀, hz₀⟩
  have := hS.locallyPathConnectedSpace
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts
    ⟨S.domRestrict F, hF.domRestrict⟩ (a₀ := ⟨z₀, hz₀⟩) (e₀ := log (F z₀))
    (exp_log (h0 _ hz₀)) fun z => h0 z z.2
  classical
  refine ⟨fun z => if hz : z ∈ S then L ⟨z, hz⟩ else 0, ?_, fun z hz => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert L.continuous using 1
    ext z
    simp [Set.domRestrict, z.2]
  · show exp (if hz : z ∈ S then L ⟨z, hz⟩ else 0) = F z
    rw [dif_pos hz]
    exact congrFun hL ⟨z, hz⟩

/-- Multiplying a point of the closed upper half-plane by a number with small argument adds its
logarithm. -/
theorem upperLog_mul {w m : ℂ} (hw : 0 ≤ w.im) (hw0 : w ≠ 0) (hm : 0 < m.re) :
    upperLog (w * m) = upperLog w + log m := by
  have hm0 : m ≠ 0 := fun h => by simp [h] at hm
  have harg := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hm))
  obtain ⟨h1, h2⟩ := upperLog_im_mem hw
  have him : (upperLog w + log m).im = (upperLog w).im + arg m := by simp [log_im]
  conv_lhs => rw [← exp_upperLog hw0, ← exp_log hm0, ← Complex.exp_add]
  exact upperLog_exp (by rw [him]; linarith) (by rw [him]; linarith)

/-- **The logarithm near several zeros of sector type.** -/
theorem exists_log_sum {U : Set ℂ} (hU : IsOpen U)
    (hlog : ∀ F : ℂ → ℂ, ContinuousOn F (U ∩ {z | 0 ≤ z.im}) →
      (∀ z ∈ U ∩ {z : ℂ | 0 ≤ z.im}, F z ≠ 0) →
      ∃ L : ℂ → ℂ, ContinuousOn L (U ∩ {z | 0 ≤ z.im}) ∧
        ∀ z ∈ U ∩ {z : ℂ | 0 ≤ z.im}, exp (L z) = F z)
    {f : ℂ → ℂ} {Q : Finset ℝ} {a κ : ℝ → ℝ} (hf : ContinuousOn f (U ∩ {z | 0 ≤ z.im}))
    (hd : DifferentiableOn ℂ f (U ∩ {z | 0 < z.im}))
    (hne : ∀ z ∈ U ∩ {z : ℂ | 0 ≤ z.im}, (∀ q ∈ Q, z ≠ q) → f z ≠ 0)
    (hz : ∀ q ∈ Q, IsSectorZero f q (a q) (κ q)) :
    ∃ L : ℂ → ℂ, ContinuousOn L (U ∩ {z | 0 ≤ z.im}) ∧
      DifferentiableOn ℂ L (U ∩ {z | 0 < z.im}) ∧
      ∀ z ∈ U ∩ {z : ℂ | 0 ≤ z.im}, (∀ q ∈ Q, z ≠ q) →
        f z = exp (L z + ∑ q ∈ Q, κ q * upperLog (z - q)) := by
  classical
  choose! ρ φ hρ hφd hφq hφre hφim hφf using hz
  set S : ℂ → ℂ := fun z => ∑ q ∈ Q, κ q * upperLog (z - q) with hS
  set V : ℝ → ℂ := fun q => exp ((a q : ℂ) * I + κ q * log (deriv (φ q) q) -
    ∑ q' ∈ Q.erase q, κ q' * upperLog ((q : ℂ) - q')) with hV
  set F : ℂ → ℂ := fun z =>
    if (z.im = 0 ∧ z.re ∈ Q) then V z.re else f z * exp (-S z) with hF
  have hiff : ∀ z : ℂ, (z.im = 0 ∧ z.re ∈ Q) ↔ ∃ q ∈ Q, z = q := fun z =>
    ⟨fun h => ⟨z.re, h.2, Complex.ext rfl (by simp [h.1])⟩,
      fun ⟨q, hq, e⟩ => by simp [e, hq]⟩
  have hFoff : ∀ z : ℂ, (∀ q ∈ Q, z ≠ (q : ℂ)) → F z = f z * exp (-S z) := fun z hz =>
    if_neg fun h => by
      obtain ⟨q, hq, e⟩ := (hiff z).1 h
      exact hz q hq e
  have hFq : ∀ q ∈ Q, F q = V q := fun q hq => by
    simp [hF, hq]
  have hFc : ContinuousOn F (U ∩ {z | 0 ≤ z.im}) := by
    intro z hzm
    by_cases hzQ : ∃ q ∈ Q, z = q
    · obtain ⟨q, hq, rfl⟩ := hzQ
      set m := dslope (φ q) (q : ℂ) with hm
      have hmc : ContinuousAt m (q : ℂ) :=
        continuousAt_dslope_same.2 ((hφd q hq).differentiableAt (ball_mem_nhds _ (hρ q hq)))
      have hm0 : m q = deriv (φ q) q := dslope_same _ _
      have hpos : 0 < (m q).re := hm0 ▸ hφre q hq
      set G : ℂ → ℂ := fun w => exp ((a q : ℂ) * I + κ q * log (m w) -
        ∑ q' ∈ Q.erase q, κ q' * upperLog (w - q')) with hG
      have hGc : ContinuousAt G q := by
        have h1 : ContinuousAt (fun w => log (m w)) (q : ℂ) :=
          hmc.clog (Or.inl hpos)
        have h2 : ContinuousAt (fun w => ∑ q' ∈ Q.erase q, (κ q' : ℂ) * upperLog (w - q'))
            (q : ℂ) := by
          refine tendsto_finsetSum _ fun q' hq' => ?_
          refine ((differentiableAt_upperLog (z := (q : ℂ) - q') (by simp) ?_).continuousAt.comp'
            (f := fun w : ℂ => w - q') (by fun_prop)).const_mul _
          exact sub_ne_zero.2 fun h => Finset.ne_of_mem_erase hq' (ofReal_injective h).symm
        fun_prop
      refine hGc.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
      · have hfin : ∀ᶠ w : ℂ in 𝓝 (q : ℂ), ∀ q' ∈ Q.erase q, w ≠ (q' : ℂ) :=
          (Q.erase q).eventually_all.2 fun q' hq' => eventually_ne_nhds fun h =>
            Finset.ne_of_mem_erase hq' (ofReal_injective h).symm
        filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (q : ℂ) (hρ q hq)),
          nhdsWithin_le_nhds hfin,
          nhdsWithin_le_nhds ((continuous_re.continuousAt.comp hmc).eventually (lt_mem_nhds hpos)),
          self_mem_nhdsWithin] with w hwb hwf hwm hwU
        rcases eq_or_ne w (q : ℂ) with rfl | hwq
        · simp only [hFq q hq, hG, hV, hm0]
        have hall : ∀ q' ∈ Q, w ≠ q' := fun q' hq' => by
          rcases eq_or_ne q' q with rfl | h
          exacts [hwq, hwf q' (Finset.mem_erase.2 ⟨h, hq'⟩)]
        have hsplit : φ q w = (w - q) * m w := by
          have := sub_smul_dslope (φ q) (q : ℂ) w
          rw [smul_eq_mul, hφq q hq, sub_zero] at this
          exact this.symm
        rw [hFoff w hall, hφf q hq w hwb hwU.2 hwq, hsplit,
          upperLog_mul (sub_ofReal_im_nonneg hwU.2 q) (sub_ne_zero.2 hwq) hwm, ← Complex.exp_add]
        simp only [hG, hS, ← Finset.add_sum_erase Q (fun q' => (κ q' : ℂ) * upperLog (w - q')) hq]
        congr 1
        ring
      · simp only [hFq q hq, hG, hV, hm0]
    · push Not at hzQ
      have hSc : ContinuousAt S z := by
        refine tendsto_finsetSum _ fun q hq => ?_
        exact ((differentiableAt_upperLog (sub_ofReal_im_nonneg hzm.2 q)
          (sub_ne_zero.2 (hzQ q hq))).continuousAt.comp' (f := fun w : ℂ => w - q)
            (by fun_prop)).const_mul _
      refine ((hf z hzm).mul (hSc.neg.cexp.continuousWithinAt)).congr_of_eventuallyEq ?_
        (hFoff z hzQ)
      filter_upwards [nhdsWithin_le_nhds (Q.eventually_all.2 fun q hq =>
        eventually_ne_nhds (hzQ q hq))] with w hw using hFoff w hw
  have hF0 : ∀ z ∈ U ∩ {z : ℂ | 0 ≤ z.im}, F z ≠ 0 := fun z hzm => by
    by_cases hzQ : ∃ q ∈ Q, z = q
    · obtain ⟨q, hq, rfl⟩ := hzQ
      rw [hFq q hq]
      exact exp_ne_zero _
    · push Not at hzQ
      rw [hFoff z hzQ]
      exact mul_ne_zero (hne z hzm hzQ) (exp_ne_zero _)
  obtain ⟨L, hLc, hLe⟩ := hlog F hFc hF0
  refine ⟨L, hLc, fun z hzm => ?_, fun z hzm hzQ => ?_⟩
  · have ho : IsOpen (U ∩ {z | 0 < z.im}) := hU.inter (isOpen_lt continuous_const continuous_im)
    have hsub : U ∩ {z | 0 < z.im} ⊆ U ∩ {z | 0 ≤ z.im} := fun w hw =>
      ⟨hw.1, show (0 : ℝ) ≤ w.im from le_of_lt hw.2⟩
    have hoff : ∀ w ∈ U ∩ {z : ℂ | 0 < z.im}, ∀ q ∈ Q, w ≠ q := fun w hw q _ e => by
      simpa [e] using hw.2
    have hSd : DifferentiableAt ℂ S z := DifferentiableAt.fun_sum fun q hq =>
      ((differentiableAt_upperLog (sub_ofReal_im_nonneg (le_of_lt hzm.2) q)
        (sub_ne_zero.2 (hoff z hzm q hq))).comp z (f := fun w : ℂ => w - q) (by fun_prop)).const_mul _
    refine (differentiableAt_of_exp ((hd.differentiableAt (ho.mem_nhds hzm)).mul hSd.neg.cexp)
      ((hLc.mono hsub).continuousAt (ho.mem_nhds hzm)) ?_).differentiableWithinAt
    filter_upwards [ho.mem_nhds hzm] with w hw
    rw [hLe w (hsub hw), hFoff w (hoff w hw)]
    rfl
  · rw [Complex.exp_add, hLe z hzm, hFoff z hzQ, mul_assoc, ← Complex.exp_add]
    simp [hS]

/-- With boundary values on finitely many rays the imaginary part of the logarithm is constant on
a connected set of real points. -/
theorem im_eq_of_isPreconnected {f L : ℂ → ℂ} {Q : Finset ℝ} {κ : ℝ → ℝ} {Φ : Set ℝ}
    (hΦ : Φ.Countable) {s : Set ℝ} (hs : IsPreconnected s)
    (hL : ContinuousOn (fun x : ℝ => L x) s)
    (he : ∀ x ∈ s, x ∉ Q → f x = exp (L x + ∑ q ∈ Q, κ q * upperLog ((x : ℂ) - q)))
    (hray : ∀ x ∈ s, x ∉ Q → ∃ t ∈ Φ, f x = (‖f x‖ : ℂ) * exp ((t : ℂ) * I)) {x y : ℝ}
    (hx : x ∈ s) (hy : y ∈ s) : (L x).im = (L y).im := by
  classical
  set C : Set ℝ := (fun p : ℝ × ℤ × {T // T ∈ Q.powerset} =>
    p.1 + p.2.1 * (2 * π) - π * ∑ q ∈ p.2.2.1, κ q) '' (Φ ×ˢ univ) ∪
    (fun q : ℝ => (L q).im) '' (Q : Set ℝ) with hC
  have hCc : C.Countable :=
    ((hΦ.prod countable_univ).image _).union (Q.countable_toSet.image _)
  have hmem : MapsTo (fun z : ℝ => (L z).im) s C := fun z hz => by
    by_cases hzQ : z ∈ Q
    · exact Or.inr ⟨z, hzQ, rfl⟩
    obtain ⟨t, ht, hft⟩ := hray z hz hzQ
    set T := Q.filter fun q => z < q with hT
    have hS : (∑ q ∈ Q, (κ q : ℂ) * upperLog ((z : ℂ) - q)).im = π * ∑ q ∈ T, κ q := by
      rw [Complex.im_sum, hT, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [im_ofReal_mul]
      rcases lt_or_gt_of_ne (fun e : z = q => hzQ (e ▸ hq)) with h | h
      · rw [upperLog_im_of_neg (by simp) (by simpa using h), if_pos h]
        ring
      · rw [upperLog_im_of_pos (by simp) (by simpa using h), if_neg (not_lt.2 h.le)]
        ring
    set w := L z + ∑ q ∈ Q, (κ q : ℂ) * upperLog ((z : ℂ) - q) with hw
    have hw' : exp ((w.im : ℂ) * I) = exp ((t : ℂ) * I) := by
      have h1 : f z = exp w := he z hz hzQ
      have h2 : exp w = (Real.exp w.re : ℂ) * exp ((w.im : ℂ) * I) := by
        rw [ofReal_exp, ← Complex.exp_add, re_add_im]
      rw [h1, Complex.norm_exp] at hft
      exact mul_left_cancel₀ (ofReal_ne_zero.2 (Real.exp_ne_zero _)) (h2.symm.trans hft)
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 hw'
    have hwt : w.im = t + n * (2 * π) := by simpa [mul_assoc] using congrArg Complex.im hn
    refine Or.inl ⟨(t, n, ⟨T, Finset.mem_powerset.2 (Finset.filter_subset _ _)⟩),
      ⟨ht, mem_univ _⟩, ?_⟩
    rw [hw, add_im, hS] at hwt
    show t + n * (2 * π) - π * ∑ q ∈ T, κ q = (L z).im
    linarith
  exact (hCc.mono hmem.image_subset).isTotallyDisconnected _ subset_rfl
    (hs.image _ (continuous_im.comp_continuousOn hL)) (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)

/-- **The normal form on a half disc.**  A holomorphic function with values on finitely many rays
along the diameter, with zeros there of sector type only, is `exp` of a constant argument, the
logarithms at the zeros and a function holomorphic on the disc that commutes with conjugation. -/
theorem exists_eq_exp_sum {f : ℂ → ℂ} {r : ℝ} {Q : Finset ℝ} {a κ : ℝ → ℝ} {Φ : Set ℝ}
    (hΦ : Φ.Countable) (hf : ContinuousOn f (ball (0 : ℂ) r ∩ {z | 0 ≤ z.im}))
    (hd : DifferentiableOn ℂ f (ball (0 : ℂ) r ∩ {z | 0 < z.im}))
    (hne : ∀ z ∈ ball (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}, (∀ q ∈ Q, z ≠ q) → f z ≠ 0)
    (hz : ∀ q ∈ Q, IsSectorZero f q (a q) (κ q))
    (hray : ∀ x : ℝ, |x| < r → x ∉ Q → ∃ t ∈ Φ, f x = (‖f x‖ : ℂ) * exp ((t : ℂ) * I)) :
    ∃ (θ : ℝ) (g : ℂ → ℂ), DifferentiableOn ℂ g (ball 0 r) ∧
      (∀ z ∈ ball (0 : ℂ) r, g (conj z) = conj (g z)) ∧
      ∀ z ∈ ball (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}, (∀ q ∈ Q, z ≠ q) →
        f z = exp ((θ : ℂ) * I + (∑ q ∈ Q, κ q * upperLog (z - q)) + g z) := by
  obtain ⟨L, hLc, hLd, hLe⟩ := exists_log_sum isOpen_ball
    (fun F => exists_log_of_convex ((convex_ball _ _).inter (convex_halfSpace_im_ge 0)) F)
    hf hd hne hz
  rcases le_or_gt r 0 with hr | hr
  · exact ⟨0, 0, differentiableOn_const 0, by simp, by simp [ball_eq_empty.2 hr]⟩
  set s : Set ℝ := Ioo (-r) r with hs
  have hsmem : ∀ x ∈ s, (x : ℂ) ∈ ball (0 : ℂ) r ∩ {z | 0 ≤ z.im} := fun x hx =>
    ⟨by simpa [abs_lt, hs] using hx, show (0 : ℝ) ≤ (x : ℂ).im by simp⟩
  have hLs : ContinuousOn (fun x : ℝ => L x) s := hLc.comp (by fun_prop) hsmem
  have hconst : ∀ x ∈ s, (L x).im = (L (0 : ℝ)).im := fun x hx =>
    im_eq_of_isPreconnected hΦ isPreconnected_Ioo hLs
      (fun y hy hyQ => hLe _ (hsmem y hy) fun q hq e => hyQ (ofReal_injective e ▸ hq))
      (fun y hy => hray y (abs_lt.2 hy)) hx ⟨by linarith, hr⟩
  set θ := (L (0 : ℝ)).im with hθ
  obtain ⟨g, hgd, hge, hgs⟩ := exists_differentiableOn_eqOn_conj_symm
    (f := fun z => L z - (θ : ℂ) * I) (U := ball (0 : ℂ) r) isOpen_ball
    (fun z hz => by simpa using hz) (hLc.sub continuousOn_const) (hLd.sub_const _)
    fun z hz him => by
      have hz' : z = (z.re : ℂ) := Complex.ext rfl (by simp [him])
      have : z.re ∈ s := abs_lt.1 ((abs_re_le_norm z).trans_lt (mem_ball_zero_iff.1 hz))
      rw [hz', sub_im, hconst _ this]
      simp
  refine ⟨θ, g, hgd, hgs, fun z hz hzQ => ?_⟩
  rw [hLe z hz hzQ, hge hz]
  congr 1
  ring

/-- Where a function keeps one argument to the right of a zero of sector type, that is the
argument of the zero. -/
theorem exp_argument_eq_of_eventually {f : ℂ → ℂ} {q a' κ T : ℝ} (hz : IsSectorZero f q a' κ)
    (h : ∀ᶠ x : ℝ in 𝓝[>] q, ∃ W : ℂ, f x = exp W ∧ W.im = T) :
    exp ((a' : ℂ) * I) = exp ((T : ℂ) * I) := by
  obtain ⟨ρ, φ, hρ, hφd, hφq, hre, him, hf⟩ := hz
  set m := dslope φ (q : ℂ) with hm
  have hmc : ContinuousAt (fun x : ℝ => m x) q := by
    have h1 : ContinuousAt m (q : ℂ) :=
      continuousAt_dslope_same.2 (hφd.differentiableAt (ball_mem_nhds _ hρ))
    exact h1.comp continuous_ofReal.continuousAt
  have hm0 : m q = deriv φ q := dslope_same _ _
  have hlim : Tendsto (fun x : ℝ => exp (((a' + κ * (log (m x)).im : ℝ) : ℂ) * I)) (𝓝[>] q)
      (𝓝 (exp ((a' : ℂ) * I))) := by
    have h1 : ContinuousAt (fun x : ℝ => exp (((a' + κ * (log (m x)).im : ℝ) : ℂ) * I)) q := by
      have h2 : ContinuousAt (fun x : ℝ => log (m x)) q :=
        hmc.clog (Or.inl (by rw [hm0]; exact hre))
      have h4 : ContinuousAt (fun x : ℝ => a' + κ * (log (m x)).im) q :=
        continuousAt_const.add ((continuous_im.continuousAt.comp h2).const_mul _)
      exact ((continuous_ofReal.continuousAt.comp h4).mul continuousAt_const).cexp
    have h3 : (log (m q)).im = 0 := by
      rw [log_im, hm0, arg_eq_zero_iff.2 ⟨hre.le, him⟩]
    simpa [h3] using h1.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  have hev : ∀ᶠ x in 𝓝 q, |x - q| < ρ ∧ 0 < (m x).re :=
    ((continuousAt_id.sub continuousAt_const).abs.eventually_lt continuousAt_const
      (by simpa using hρ)).and ((continuous_re.continuousAt.comp hmc).eventually
        (lt_mem_nhds (by show 0 < (m q).re; rw [hm0]; exact hre)))
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin, h] with x ⟨hxρ, hxm⟩ hx ⟨W, hW, hWim⟩
  have hx' : (0 : ℝ) < x - q := sub_pos.2 hx
  have hxq : (x : ℂ) ≠ q := fun e => hx.ne' (ofReal_injective e)
  have hxρ' : (x : ℂ) ∈ ball (q : ℂ) ρ := by
    rw [mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs]
    exact hxρ
  have hlog : (upperLog (φ x)).im = (log (m x)).im := by
    have hsplit : φ x = ((x : ℂ) - q) * m x := by
      have := sub_smul_dslope φ (q : ℂ) x
      rw [smul_eq_mul, hφq, sub_zero] at this
      exact this.symm
    rw [hsplit, upperLog_mul (by simp) (sub_ne_zero.2 hxq) hxm, add_im,
      upperLog_im_of_pos (by simp) (by simpa using hx'), zero_add]
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 ((hf x hxρ' (by simp) hxq).symm.trans hW)
  refine (exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩).symm
  have := congrArg Complex.im hn
  simp [mul_assoc, hlog, hWim] at this
  rw [this]
  push_cast
  ring

/-- In the normal form the argument just after a zero is the constant one and the jumps of the
zeros after it. -/
theorem exp_argument_eq {f g : ℂ → ℂ} {r θ a' : ℝ} {Q : Finset ℝ} {κ : ℝ → ℝ} {q : ℝ}
    (hq : q ∈ Q) (hqr : |q| < r) (hgs : ∀ z ∈ ball (0 : ℂ) r, g (conj z) = conj (g z))
    (he : ∀ z ∈ ball (0 : ℂ) r ∩ {z : ℂ | 0 ≤ z.im}, (∀ q' ∈ Q, z ≠ q') →
      f z = exp ((θ : ℂ) * I + (∑ q' ∈ Q, κ q' * upperLog (z - q')) + g z))
    (hz : IsSectorZero f q a' (κ q)) :
    exp ((a' : ℂ) * I) = exp (((θ + π * ∑ q' ∈ Q.filter (q < ·), κ q' : ℝ) : ℂ) * I) := by
  refine exp_argument_eq_of_eventually hz ?_
  have hev : ∀ᶠ x in 𝓝 q, |x| < r ∧ ∀ q' ∈ Q.erase q, (x < q' ↔ q < q') ∧ x ≠ q' := by
    refine (continuousAt_id.abs.eventually_lt continuousAt_const hqr).and
      ((Q.erase q).eventually_all.2 fun q' hq' => ?_)
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hq') with h | h
    · filter_upwards [lt_mem_nhds h] with x hx
      exact ⟨⟨fun e => absurd e (not_lt.2 hx.le), fun e => absurd e (not_lt.2 h.le)⟩, hx.ne'⟩
    · filter_upwards [gt_mem_nhds h] with x hx using ⟨⟨fun _ => h, fun _ => hx⟩, hx.ne⟩
  filter_upwards [nhdsWithin_le_nhds hev, self_mem_nhdsWithin] with x ⟨hxr, hxQ⟩ hx
  have hx' : (0 : ℝ) < x - q := sub_pos.2 hx
  have hall : ∀ q' ∈ Q, (x : ℂ) ≠ q' := fun q' hq' => by
    rcases eq_or_ne q' q with rfl | h
    · exact fun e => hx.ne' (ofReal_injective e)
    · exact fun e => (hxQ q' (Finset.mem_erase.2 ⟨h, hq'⟩)).2 (ofReal_injective e)
  have hxball : (x : ℂ) ∈ ball (0 : ℂ) r := by simpa using hxr
  have hgim : (g x).im = 0 := by
    have := hgs x hxball
    rw [conj_ofReal] at this
    exact conj_eq_iff_im.1 this.symm
  have hS : (∑ q' ∈ Q, (κ q' : ℂ) * upperLog ((x : ℂ) - q')).im =
      π * ∑ q' ∈ Q.filter (q < ·), κ q' := by
    rw [Complex.im_sum, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q' hq' => ?_
    rw [im_ofReal_mul]
    rcases eq_or_ne q' q with rfl | h
    · rw [upperLog_im_of_pos (by simp) (by simpa using hx'), if_neg (lt_irrefl _)]
      ring
    obtain ⟨hiff, -⟩ := hxQ q' (Finset.mem_erase.2 ⟨h, hq'⟩)
    rcases lt_or_gt_of_ne h with h' | h'
    · rw [upperLog_im_of_pos (by simp) (by simpa using h'.trans hx), if_neg (not_lt.2 h'.le)]
      ring
    · rw [upperLog_im_of_neg (by simp) (by simpa using hiff.2 h'), if_pos h']
      ring
  exact ⟨_, he x ⟨hxball, show (0 : ℝ) ≤ (x : ℂ).im by simp⟩ hall, by simp [hgim, hS]⟩

/-- A zero of sector type pulled back by a holomorphic map that keeps the upper half-plane and has
positive derivative at the point. -/
theorem IsSectorZero.comp {F f ψ : ℂ → ℂ} {q s a κ : ℝ} (hF : IsSectorZero F q a κ)
    (hψ : ∀ᶠ z in 𝓝 (s : ℂ), DifferentiableAt ℂ ψ z) (hq : ψ s = q)
    (hre : 0 < (deriv ψ s).re) (him : (deriv ψ s).im = 0)
    (hf : ∀ᶠ z : ℂ in 𝓝 (s : ℂ), 0 ≤ z.im → z ≠ s → 0 ≤ (ψ z).im ∧ ψ z ≠ q ∧ f z = F (ψ z)) :
    IsSectorZero f s a κ := by
  obtain ⟨ρ, φ, hρ, hφd, hφq, hφre, hφim, hFφ⟩ := hF
  have hψc : ∀ᶠ z in 𝓝 (s : ℂ), ψ z ∈ ball (q : ℂ) ρ :=
    hψ.self_of_nhds.continuousAt.eventually_mem (hq.symm ▸ ball_mem_nhds _ hρ)
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 (hψ.and (hψc.and hf))
  have hφd' : DifferentiableAt ℂ φ (ψ s) := by
    rw [hq]
    exact hφd.differentiableAt (ball_mem_nhds _ hρ)
  refine ⟨δ, φ ∘ ψ, hδ, fun z hz => ?_, by rw [Function.comp_apply, hq, hφq], ?_, ?_,
    fun z hz hz0 hne => ?_⟩
  · obtain ⟨h1, h2, -⟩ := hδs (mem_ball.1 hz)
    exact ((hφd.differentiableAt (isOpen_ball.mem_nhds h2)).comp z h1).differentiableWithinAt
  · rw [deriv_comp (s : ℂ) hφd' hψ.self_of_nhds, hq, mul_re, him, hφim, mul_zero, sub_zero]
    exact mul_pos hφre hre
  · rw [deriv_comp (s : ℂ) hφd' hψ.self_of_nhds, hq, mul_im, him, hφim]
    ring
  · obtain ⟨-, h2, h3⟩ := hδs (mem_ball.1 hz)
    obtain ⟨h4, h5, h6⟩ := h3 hz0 hne
    rw [h6, hFφ _ h2 h4 h5]
    rfl

/-- An exponential of a constant argument, a logarithm and a function real on the axis has a zero
of sector type at the origin. -/
theorem isSectorZero_of_log {f g : ℂ → ℂ} {r a κ : ℝ} (hr : 0 < r) (hκ : κ ≠ 0)
    (hg : DifferentiableOn ℂ g (ball 0 r)) (hg0 : (g 0).im = 0)
    (hf : ∀ z ∈ ball (0 : ℂ) r, 0 ≤ z.im → z ≠ 0 →
      f z = exp ((a : ℂ) * I + κ * upperLog z + g z)) :
    IsSectorZero f 0 a κ := by
  have hgc : ContinuousAt g 0 := (hg.differentiableAt (ball_mem_nhds _ hr)).continuousAt
  have hev : ∀ᶠ z in 𝓝 (0 : ℂ), |(g z / κ).im| < π / 2 :=
    (((continuous_im.continuousAt).comp (hgc.div_const (κ : ℂ))).abs).eventually_lt
      continuousAt_const (by simp [Complex.div_ofReal_im, hg0, Real.pi_pos])
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 hev
  have hd : DifferentiableAt ℂ (fun z => exp (g z / κ)) 0 :=
    ((hg.differentiableAt (ball_mem_nhds _ hr)).div_const _).cexp
  have hder : deriv (fun z => z * exp (g z / κ)) ((0 : ℝ) : ℂ) = exp (g 0 / κ) := by
    rw [ofReal_zero]
    refine ((hasDerivAt_id' (0 : ℂ)).mul hd.hasDerivAt).deriv.trans ?_
    simp
  refine ⟨min r δ, fun z => z * exp (g z / κ), lt_min hr hδ, ?_, by simp, ?_, ?_,
    fun z hz hz0 hne => ?_⟩
  · rw [ofReal_zero]
    exact differentiableOn_id.mul
      (((hg.mono (ball_subset_ball (min_le_left _ _))).div_const _).cexp)
  · rw [hder, exp_re, Complex.div_ofReal_im, hg0, zero_div, Real.cos_zero, mul_one]
    exact Real.exp_pos _
  · rw [hder, exp_im, Complex.div_ofReal_im, hg0, zero_div, Real.sin_zero, mul_zero]
  · rw [ofReal_zero] at hz hne
    have him := abs_lt.1 (hδs (mem_ball.1 (ball_subset_ball (min_le_right _ _) hz)))
    have hlog : log (exp (g z / κ)) = g z / κ :=
      log_exp (by linarith [Real.pi_pos, him.1]) (by linarith [Real.pi_pos, him.2])
    have hpos : 0 < (exp (g z / κ)).re := by
      rw [exp_re]
      exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ⟨him.1, him.2⟩)
    rw [upperLog_mul hz0 hne hpos, hlog,
      hf z (ball_subset_ball (min_le_left _ _) hz) hz0 hne, mul_add, mul_div_cancel₀ _
      (ofReal_ne_zero.2 hκ), add_assoc]

end SectorPuncture
