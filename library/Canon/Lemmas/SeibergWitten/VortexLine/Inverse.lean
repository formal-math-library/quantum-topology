/-
Decaying solutions of the linearised vortex equation and of its formal adjoint.
-/
import Canon.Lemmas.SeibergWitten.PlaneVortex.LinearisedDecay
import Canon.Lemmas.SeibergWitten.VortexLine.Profile

/-!
# Decaying solutions of the linearised vortex equation

At a radial vortex of degree one the linearised equation takes odd pairs of functions to even ones,
and the variation under translations, which spans its kernel, is even. So the equation is an
isomorphism from the odd pairs to the even ones, and its formal adjoint is one from the even pairs
to the odd ones. Both inverses keep the functions of a time and a point that decay exponentially off
the line with all their derivatives. Complex conjugation exchanges the two operators.

## Main definition

* `SeibergWitten.VortexLine.conjPair`: complex conjugation of pairs.

## Main results

* `SeibergWitten.VortexLine.exists_isDecaying_linearised_eq`: decaying solutions from lower bounds.
* `SeibergWitten.VortexLine.IsProfile.exists_linearised_eq`: solutions of the linearised equation.
* `SeibergWitten.VortexLine.IsProfile.exists_adjointLinearised_eq`: solutions of the adjoint one.
-/

open Complex DominatedFamily MeasureTheory SeibergWitten.PlaneVortex StableMappingClass.Moduli
open scoped ComplexConjugate ContDiff

noncomputable section

namespace SeibergWitten.VortexLine

variable {κ l s C C' : ℝ} {q α : ℂ → ℂ} {g : ℂ → ℝ} {f : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)}

/-- **Decaying solutions with a parity** of the linearised equation, for odd functions `q` and `α`
with bounded derivatives, if the equation and its formal adjoint are bounded below on the test
functions with the parities of the solution and of the right hand side. -/
theorem exists_isDecaying_linearised_eq (hq : IsDominated (fun _ => 1) fun _ : Unit => q)
    (hα : IsDominated (fun _ => 1) fun _ : Unit => α) (hqo : ∀ z, q (-z) = -q z)
    (hαo : ∀ z, α (-z) = -α z) (hs : s * s = 1) (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (h1 : ∀ x : ℂ → EuclideanSpace ℂ (Fin 2), ContDiff ℝ ∞ x → HasCompactSupport x →
      (∀ z, x (-z) = -s • x z) → ∫ z, ‖x z‖ ^ 2 ≤ C * ∫ z, ‖linearised κ q α x z‖ ^ 2)
    (h2 : ∀ y : ℂ → EuclideanSpace ℂ (Fin 2), ContDiff ℝ ∞ y → HasCompactSupport y →
      (∀ z, y (-z) = s • y z) → ∫ z, ‖y z‖ ^ 2 ≤ C' * ∫ z, ‖adjointLinearised κ q α y z‖ ^ 2)
    (hf : IsDecaying f) (hfs : ∀ t z, f t (-z) = s • f t z) (hl : ∀ t, f (t + l) = f t) :
    ∃ x, IsDecaying x ∧ (∀ t z, x t (-z) = -s • x t z) ∧ (∀ t, x (t + l) = x t) ∧
      ∀ t z, linearised κ q α (x t) z = f t z := by
  obtain ⟨hfc, c, hc, hfn⟩ := hf
  set b : ℂ → ℝ := fun z => Real.exp (-c * ‖z‖)
  have hb0 : ∀ z, 0 ≤ b z := fun z => (Real.exp_pos _).le
  have hfb : IsDominated (fun p : ℝ × ℂ => b p.2) fun _ : Unit => fun p : ℝ × ℂ => f p.1 p.2 :=
    ⟨fun _ => hfc, fun n => (hfn n).imp fun C hC _ => hC⟩
  have hp : ∀ {ι : Type} {g : ι → ℂ → EuclideanSpace ℂ (Fin 2)}, IsDominated b g →
      IsDominated b fun i => parityPart s (g i) := fun hg => by
    have h3 := (hg.comp_neg (by simp [b])).clm_comp (s • ContinuousLinearMap.id ℝ _)
    exact (hg.add h3).clm_comp ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ _)
  -- the rate of decay of the solutions
  obtain ⟨ε, hε0, hεc, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ 2 * ε ≤ c ∧ 32 * C * ε ^ 2 ≤ 1 := by
    have h3 : (32 * C + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    refine ⟨min (c / 2) (32 * C + 1)⁻¹, by positivity, by
      linarith [min_le_left (c / 2) (32 * C + 1)⁻¹], ?_⟩
    have h4 := min_le_right (c / 2) (32 * C + 1)⁻¹
    have h5 : 0 < min (c / 2) (32 * C + 1)⁻¹ := by positivity
    generalize min (c / 2) (32 * C + 1)⁻¹ = ε at *
    have h6 : ε * (32 * C + 1) ≤ 1 := (le_div_iff₀ (by positivity)).1 (by rwa [one_div])
    nlinarith
  have hi : ∀ {ι : Type} {g : ι → ℂ → EuclideanSpace ℂ (Fin 2)}, IsDominated b g → _ :=
    exists_integral_decayWeight_le hc hε0.le hεc
  have hw1 : ∀ z, decayWeight ε z ≤ 1 := fun z => (decayWeight_bounds hε0.le z).2.trans
    (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hε0.le) (norm_nonneg z)))
  have hm : ∀ {g : ℂ → EuclideanSpace ℂ (Fin 2)}, IsDominated b (fun _ : Unit => g) →
      MemLp g 2 := fun {g} hg => by
    obtain ⟨M, hM⟩ := hi hg
    refine (memLp_two_iff_integrable_sq_norm (hg.1 ()).continuous.aestronglyMeasurable).2
      ((hM ()).1.mono' ((hg.1 ()).continuous.norm.pow 2).aestronglyMeasurable
        (ae_of_all _ fun z => ?_))
    rw [Real.norm_of_nonneg (by positivity)]
    exact le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ ((one_le_inv₀ (Real.exp_pos _)).2 (hw1 z)))
  have hT : ∀ g : ℂ → EuclideanSpace ℂ (Fin 2), ∃ x : ℂ → EuclideanSpace ℂ (Fin 2),
      IsDominated b (fun _ : Unit => g) → ContDiff ℝ ∞ x ∧ MemLp x 2 ∧ (∀ z, x (-z) = -s • x z) ∧
        ∀ z, linearised κ q α x z = parityPart s g z := fun g => by
    by_cases hg : IsDominated b fun _ : Unit => g
    · obtain ⟨x, hx⟩ := exists_linearised_eq_of_parity (hq.1 ()) (hα.1 ()) hqo hαo hs hC' h2
        ((hp hg).1 ()) (hm (hp hg)) (parityPart_neg hs g)
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hg⟩
  choose T hT using hT
  have hs1 : ∀ {ι : Type} {g : ι → ℂ → EuclideanSpace ℂ (Fin 2)}, IsDominated b g →
      ∀ i, IsDominated b fun _ : Unit => g i := fun hg i =>
    ⟨fun _ => hg.1 i, fun n => (hg.2 n).imp fun C hC _ => hC i⟩
  have h3 := contDiff_map (b := b) (b' := decayWeight ε) (fun z => (Real.exp_pos _).le) hw1 (T := T)
    (fun {ι g} hg => ?_) (fun {g g'} hg hg' r => ?_) hfb
  · have h4 : ∀ t, IsDominated b fun _ : Unit => f t := fun t => hs1 hfb.slice t
    refine ⟨fun t => T (f t), ⟨h3.1 (), ε, hε0, fun n => ?_⟩, fun t => (hT _ (h4 t)).2.2.1,
      fun t => congrArg T (hl t), fun t z => ?_⟩
    · obtain ⟨K, hK⟩ := h3.2 n
      exact ⟨|K|, fun p => (hK () p).trans (mul_le_mul (le_abs_self K)
        (decayWeight_bounds hε0.le _).2 (Real.exp_pos _).le (abs_nonneg K))⟩
    · rw [(hT _ (h4 t)).2.2.2, parityPart_eq hs (hfs t)]
  · obtain ⟨M, hM⟩ := hi (hp hg)
    have h4 := fun i => hT _ (hs1 hg i)
    refine isDominated_of_linearised hε0.le hq hα ((hp hg).mono hb0 (K := Real.exp ε) fun z => ?_)
      (fun i => (h4 i).1) (fun i => (h4 i).2.2.2)
        (C := (Real.exp (3 * ε) + 1) ^ 2 * (4 * C * M)) fun i z => ?_
    · refine le_trans (Real.exp_le_exp.2 ?_) (decayWeight_bounds hε0.le z).1
      nlinarith [norm_nonneg z]
    · have h5 := funext (h4 i).2.2.2
      have h6 := setIntegral_norm_sq_le hC h1 hε0.le hε (h4 i).1 (h4 i).2.1 (h4 i).2.2.1
        (h5 ▸ ((hp hg).1 i).continuous) (by simpa only [h5] using (hM i).1) z
      rw [h5] at h6
      refine h6.trans ?_
      gcongr
      exact (hM i).2
  · obtain ⟨u1, u2, u3, u4⟩ := hT _ hg
    obtain ⟨v1, v2, v3, v4⟩ := hT _ hg'
    obtain ⟨w1, w2, w3, w4⟩ := hT (fun z => g z + r • g' z)
      (hg.add (hg'.clm_comp (r • ContinuousLinearMap.id ℝ _)))
    have d1 : ContDiff ℝ ∞ (T g + (r : ℂ) • T g') := u1.add (v1.const_smul (r : ℂ))
    funext z
    have h4 := eq_zero_of_linearised_eq_zero_of_parity (κ := κ) (q := q) (α := α) hC h1
      (x := T (fun z => g z + r • g' z) + (-1 : ℂ) • (T g + (r : ℂ) • T g'))
      (w1.add (d1.const_smul (-1 : ℂ)))
      (w2.add ((u2.add (v2.const_smul (r : ℂ))).const_smul (-1 : ℂ)))
      (fun z => ?_) (fun z => ?_) z
    · rw [Pi.add_apply, Pi.smul_apply, neg_one_smul, add_neg_eq_zero] at h4
      simpa using h4
    · simp only [Pi.add_apply, Pi.smul_apply, w3, u3, v3]
      module
    · rw [linearised_add_smul w1 d1, linearised_add_smul u1 v1, w4, u4, v4]
      simp only [parityPart, ← Complex.coe_smul]
      module

/-- The complex conjugate of a pair. -/
def conjPair : EuclideanSpace ℂ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin 2) :=
  .piLpCongrRight 2 fun _ => conjLIE

/-- Complex conjugation exchanges the linearised equation and its formal adjoint. -/
theorem linearised_conj {x : ℂ → EuclideanSpace ℂ (Fin 2)} {z : ℂ} (hx : DifferentiableAt ℝ x z) :
    linearised κ (fun w => -q w) (fun w => conj (α w)) x z =
      -conjPair (adjointLinearised κ q α (fun w => conjPair (x w)) z) ∧
    adjointLinearised κ (fun w => -q w) (fun w => conj (α w)) x z =
      -conjPair (linearised κ q α (fun w => conjPair (x w)) z) := by
  have hx' (i : Fin 2) : DifferentiableAt ℝ (fun w => x w i) z :=
    ((EuclideanSpace.proj i : EuclideanSpace ℂ (Fin 2) →L[ℂ] ℂ).restrictScalars
      ℝ).differentiableAt.comp z hx
  constructor <;> ext i <;> fin_cases i
  · simp [linearised, adjointLinearised, conjPair, conj_ofNat, (wirtinger_conj (hx' 0)).2]
    ring
  · simp [linearised, adjointLinearised, conjPair, conj_ofNat, dbar, del,
      (wirtinger_conj (hx' 1)).1]
    ring
  · simp [linearised, adjointLinearised, conjPair, conj_ofNat, (wirtinger_conj (hx' 0)).1]
    ring
  · simp [linearised, adjointLinearised, conjPair, conj_ofNat, dbar, del,
      (wirtinger_conj (hx' 1)).2]
    ring

namespace IsProfile

variable (hg : IsProfile κ g)
include hg

/-- The connection and the section of a radial vortex of degree one are odd. -/
theorem neg (z : ℂ) : realConnection g (-z) = -realConnection g z ∧
    profileSection g (-z) = -profileSection g z := by
  have h1 (w : ℂ) : g (-w) = g w := hg.eq_of_norm_eq _ _ (norm_neg w)
  refine ⟨?_, by simp [profileSection, h1]⟩
  have h2 := (wirtinger_comp_neg (fun w => (g w : ℂ)) z).2
  simp only [h1] at h2
  rw [realConnection, realConnection, h2]
  ring

/-- The variation under translations is even. -/
theorem translationMode_neg (z : ℂ) :
    translationMode κ (realConnection g) (profileSection g) (-z) =
      translationMode κ (realConnection g) (profileSection g) z := by
  have h1 := (wirtinger_comp_neg (profileSection g) z).1
  simp only [(hg.neg _).2] at h1
  have h2 := (wirtinger_const_mul (-1)
    (hg.isVortex.contDiff_section.differentiable (by simp) z)).1
  simp only [neg_one_mul] at h2
  rw [h2, neg_inj] at h1
  simp [translationMode, del, h1, hg.neg]

variable (hκ : 0 < κ)
include hκ

/-- The formal adjoint is bounded below. -/
theorem exists_integral_le : ∃ C, 0 ≤ C ∧ ∀ y : ℂ → EuclideanSpace ℂ (Fin 2), ContDiff ℝ ∞ y →
    HasCompactSupport y → ∫ z, ‖y z‖ ^ 2 ≤
      C * ∫ z, ‖adjointLinearised κ (realConnection g) (profileSection g) y z‖ ^ 2 := by
  obtain ⟨C, -, hle⟩ := exists_norm_testMap_le hκ (∫ z, (1 - ‖profileSection g z‖ ^ 2))
  refine ⟨C ^ 2, sq_nonneg C, fun y hy hc => ?_⟩
  have h1 := pow_le_pow_left₀ (norm_nonneg _)
    (hle hg.isVortex le_rfl ⟨y, hy, hc, Set.subset_univ _⟩) 2
  rw [mul_pow] at h1
  exact ((norm_toLp_sq (memLp_test _)).symm.trans_le h1).trans_eq
    (congrArg (C ^ 2 * ·) (norm_toLp_sq (memLp_adjointLinearised hg.isVortex.contDiff_connection
      hg.isVortex.contDiff_section _)))

/-- The linearised equation is bounded below on odd functions. -/
theorem exists_integral_le_of_odd : ∃ C, 0 ≤ C ∧ ∀ x : ℂ → EuclideanSpace ℂ (Fin 2),
    ContDiff ℝ ∞ x → HasCompactSupport x → (∀ z, x (-z) = -x z) → ∫ z, ‖x z‖ ^ 2 ≤
      C * ∫ z, ‖linearised κ (realConnection g) (profileSection g) x z‖ ^ 2 := by
  obtain ⟨c, hc, hle⟩ := hg.isVortex.exists_le_linearised hκ (hg.integral_eq hκ)
  refine ⟨c⁻¹, by positivity, fun x hx hxc hxo => ?_⟩
  have h1 : ∫ z, inner ℂ (translationMode κ (realConnection g) (profileSection g) z) (x z) = 0 := by
    have h1 := integral_neg_eq_self (μ := volume) fun z =>
      inner ℂ (translationMode κ (realConnection g) (profileSection g) z) (x z)
    simp only [hg.translationMode_neg, hxo, inner_neg_right, integral_neg] at h1
    exact self_eq_neg.1 h1.symm
  have h2 := hle x hx hxc
  rw [h1, norm_zero, zero_pow two_ne_zero, add_zero] at h2
  rw [inv_mul_eq_div, le_div_iff₀' hc]
  refine le_trans (mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
    (ae_of_all _ fun z => by positivity) (integrable_graph hg.isVortex.contDiff_connection hx hxc)
      (ae_of_all _ fun z => ?_)) hc.le) h2
  dsimp only
  rw [add_assoc, add_assoc, add_assoc]
  exact le_add_of_nonneg_right (by positivity)

/-- The derivatives of the connection and of the section are bounded. -/
theorem isDominated : IsDominated (fun _ => 1) (fun _ : Unit => realConnection g) ∧
    IsDominated (fun _ => 1) fun _ : Unit => profileSection g := by
  refine ⟨⟨fun _ => hg.isVortex.contDiff_connection, fun n => ?_⟩,
    fun _ => hg.isVortex.contDiff_section, fun n => ?_⟩ <;>
  obtain ⟨C, hC⟩ := hg.exists_bound hκ n
  · exact ⟨C, fun _ z => (hC z).1.trans_eq (mul_one C).symm⟩
  · exact ⟨C, fun _ z => (hC z).2.trans_eq (mul_one C).symm⟩

/-- **The linearised equation** has odd decaying solutions for even decaying right hand sides. -/
theorem exists_linearised_eq (hf : IsDecaying f) (heven : ∀ t z, f t (-z) = f t z)
    (hl : ∀ t, f (t + l) = f t) : ∃ x, IsDecaying x ∧ (∀ t z, x t (-z) = -x t z) ∧
      (∀ t, x (t + l) = x t) ∧
        ∀ t z, linearised κ (realConnection g) (profileSection g) (x t) z = f t z := by
  obtain ⟨C, hC, h1⟩ := hg.exists_integral_le_of_odd hκ
  obtain ⟨C', hC', h2⟩ := hg.exists_integral_le hκ
  obtain ⟨hq, hα⟩ := hg.isDominated hκ
  simpa only [neg_smul, one_smul] using exists_isDecaying_linearised_eq hq hα
    (fun z => (hg.neg z).1) (fun z => (hg.neg z).2) (mul_one 1) hC hC'
    (by simpa only [neg_smul, one_smul] using h1) (fun y hy hc _ => h2 y hy hc) hf
    (by simpa only [one_smul] using heven) hl

/-- **The adjoint equation** has even decaying solutions for odd decaying right hand sides. -/
theorem exists_adjointLinearised_eq (hf : IsDecaying f) (hodd : ∀ t z, f t (-z) = -f t z)
    (hl : ∀ t, f (t + l) = f t) : ∃ y, IsDecaying y ∧ (∀ t z, y t (-z) = y t z) ∧
      (∀ t, y (t + l) = y t) ∧
        ∀ t z, adjointLinearised κ (realConnection g) (profileSection g) (y t) z = f t z := by
  obtain ⟨C, hC, h1⟩ := hg.exists_integral_le hκ
  obtain ⟨C', hC', h2⟩ := hg.exists_integral_le_of_odd hκ
  obtain ⟨hq, hα⟩ := hg.isDominated hκ
  have hc {x : ℂ → EuclideanSpace ℂ (Fin 2)} (hx : ContDiff ℝ ∞ x) :
      ContDiff ℝ ∞ fun z => conjPair (x z) := conjPair.contDiff.comp hx
  have hs {x : ℂ → EuclideanSpace ℂ (Fin 2)} (hx : HasCompactSupport x) :
      HasCompactSupport fun z => conjPair (x z) := hx.comp_left (map_zero conjPair)
  have hd {x : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} (hx : IsDecaying x) :
      IsDecaying fun t z => conjPair (x t z) :=
    isDecaying_iff.2
      ((isDecaying_iff.1 hx).clm conjPair.toContinuousLinearEquiv.toContinuousLinearMap)
  have h3 (x : ℂ → EuclideanSpace ℂ (Fin 2)) (hx : ContDiff ℝ ∞ x) (hxc : HasCompactSupport x) :
      ∫ z, ‖x z‖ ^ 2 ≤ C * ∫ z, ‖linearised κ (fun w => -realConnection g w)
        (fun w => conj (profileSection g w)) x z‖ ^ 2 := by
    simpa only [(linearised_conj (hx.differentiable (by simp) _)).1, norm_neg,
      LinearIsometryEquiv.norm_map] using h1 _ (hc hx) (hs hxc)
  have h4 (y : ℂ → EuclideanSpace ℂ (Fin 2)) (hy : ContDiff ℝ ∞ y) (hyc : HasCompactSupport y)
      (hyo : ∀ z, y (-z) = (-1 : ℝ) • y z) :
      ∫ z, ‖y z‖ ^ 2 ≤ C' * ∫ z, ‖adjointLinearised κ (fun w => -realConnection g w)
        (fun w => conj (profileSection g w)) y z‖ ^ 2 := by
    simpa only [(linearised_conj (hy.differentiable (by simp) _)).2, norm_neg,
      LinearIsometryEquiv.norm_map] using h2 _ (hc hy) (hs hyc) fun z => by simp [hyo]
  have h5 : IsDominated (fun _ => 1) fun (_ : Unit) w => -realConnection g w :=
    hq.clm_comp (-.id ℝ ℂ)
  have h6 : IsDominated (fun _ => 1) fun (_ : Unit) w => conj (profileSection g w) :=
    hα.clm_comp conjCLE.toContinuousLinearMap
  obtain ⟨x, hx, hxs, hxl, hxf⟩ := exists_isDecaying_linearised_eq (κ := κ) (s := -1) (l := l)
    (f := fun t z => -conjPair (f t z)) h5 h6 (fun z => by simp [hg.neg])
    (fun z => by simp [hg.neg]) (by norm_num) hC hC' (fun x hx hxc _ => h3 x hx hxc) h4
    (isDecaying_iff.2 (isDecaying_iff.1 (hd hf)).neg) (by simp [hodd]) (by simp [hl])
  refine ⟨_, hd hx, fun t z => by simp [hxs], fun t => by simp [hxl], fun t z => ?_⟩
  have h5 := (linearised_conj (κ := κ) (q := realConnection g) (α := profileSection g)
    ((isDecaying_iff.1 hx).contDiff.comp (contDiff_prodMk_right t) |>.differentiable (by simp) z)).1
  exact conjPair.injective (neg_injective (h5.symm.trans (hxf t z)))

end IsProfile

end SeibergWitten.VortexLine
