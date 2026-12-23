import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Normal.StraightBand
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.Generic
import Canon.Other.Proofs.Lemmas.Topology.IntegerValued
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Climbing in a band

A function that is a whole number in two strips beside the sutures is changed in the band between
them into one that is a whole number near the sutures and climbs from one strip to the other on a
given side of each suture, by at least one. A sheet multiplied by the exponential of a climb along
the fibres of a straight band is transversal on the edge.

## Main definitions

* `Canon.Sutured.bandClimb`

## Main results

* `Canon.Sutured.Piece.IsSheet.surjective_mfderiv_climb`
* `Canon.Sutured.Piece.IsBandChart.exists_climb`
-/

noncomputable section

open Set Filter Function Topology Real
open scoped Manifold ContDiff

namespace Canon.Sutured

/-- A step from zero to one in the band of width `δ`: for `o = 0` between `δ / 16` and `δ / 8`,
for `o = 1` between `-δ / 8` and `-δ / 16`. -/
def bandClimb (δ o t : ℝ) : ℝ :=
  (1 - o) * smoothTransition ((t - δ / 16) / (δ / 16)) +
    o * smoothTransition ((t + δ / 8) / (δ / 16))

variable {δ o t : ℝ}

theorem contDiff_bandClimb (δ : ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℝ => bandClimb δ p.1 p.2 :=
  ((contDiff_const.sub contDiff_fst).mul (smoothTransition.contDiff.comp
    ((contDiff_snd.sub contDiff_const).div_const _))).add
    (contDiff_fst.mul (smoothTransition.contDiff.comp
      ((contDiff_snd.add contDiff_const).div_const _)))

theorem monotone_bandClimb (hδ : 0 < δ) (ho : o ∈ Icc (0 : ℝ) 1) : Monotone (bandClimb δ o) :=
  fun a b hab => add_le_add
    (mul_le_mul_of_nonneg_left (smoothTransition.monotone (by gcongr)) (by linarith [ho.2]))
    (mul_le_mul_of_nonneg_left (smoothTransition.monotone (by gcongr)) ho.1)

theorem bandClimb_eq_one (hδ : 0 < δ) (o : ℝ) (ht : δ / 8 ≤ t) : bandClimb δ o t = 1 := by
  have h : ∀ c, δ / 16 ≤ c → smoothTransition (c / (δ / 16)) = 1 := fun c hc =>
    smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)
  rw [bandClimb, h _ (by linarith), h _ (by linarith)]
  ring

theorem bandClimb_eq_zero (hδ : 0 < δ) (o : ℝ) (ht : t ≤ -(δ / 8)) : bandClimb δ o t = 0 := by
  have h : ∀ c, c ≤ 0 → smoothTransition (c / (δ / 16)) = 0 := fun c hc =>
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hc (by linarith))
  rw [bandClimb, h _ (by linarith), h _ (by linarith)]
  ring

theorem bandClimb_eq_self (hδ : 0 < δ) (o : ℝ) (ht : |t| ≤ δ / 16) : bandClimb δ o t = o := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  rw [bandClimb, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith)), smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by linarith)]; linarith)]
  ring

/-- A step on one side has slope zero only where it is zero or one. -/
theorem bandClimb_of_deriv_eq_zero (hδ : 0 < δ) (ho : o = 0 ∨ o = 1)
    (hd : deriv (bandClimb δ o) t = 0) : bandClimb δ o t = 0 ∨ bandClimb δ o t = 1 := by
  have key : ∀ c : ℝ, bandClimb δ o = (fun s => smoothTransition ((s + c) / (δ / 16))) →
      bandClimb δ o t = 0 ∨ bandClimb δ o t = 1 := fun c hc => by
    rw [congrFun hc t]
    rcases le_or_gt ((t + c) / (δ / 16)) 0 with h | h
    · exact .inl (smoothTransition.zero_of_nonpos h)
    rcases le_or_gt 1 ((t + c) / (δ / 16)) with h' | h'
    · exact .inr (smoothTransition.one_of_one_le h')
    have hD : HasDerivAt (fun s => smoothTransition ((s + c) / (δ / 16)))
        (deriv smoothTransition ((t + c) / (δ / 16)) * (1 / (δ / 16))) t :=
      ((smoothTransition.contDiff (n := 1)).differentiable (by simp) _).hasDerivAt.comp t
        (((hasDerivAt_id t).add_const c).div_const (δ / 16))
    rw [hc, hD.deriv] at hd
    have : 0 < deriv smoothTransition ((t + c) / (δ / 16)) * (1 / (δ / 16)) :=
      mul_pos (deriv_smoothTransition_pos h h') (by positivity)
    linarith
  rcases ho with rfl | rfl
  · exact key (-(δ / 16)) (funext fun s => by simp [bandClimb, sub_eq_add_neg])
  · exact key (δ / 8) (funext fun s => by simp [bandClimb])

namespace Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ}

/-- A sheet times the exponential of a function of the suture function is transversal on a
straight band where the function has slope or leaves the sheet as it is. -/
theorem IsSheet.surjective_mfderiv_climb (hφ : P.IsSheet φ) (hs : P.IsStraight φ δ) {x : N}
    (hx : x ∈ P.edge) (ht : |P.sign x| < δ) {Q : ℝ → ℝ} (hQ : ContDiff ℝ ∞ Q)
    (hQ0 : deriv Q (P.sign x) = 0 → Circle.exp (2 * π * Q (P.sign x)) = 1)
    (h1 : φ x * (Circle.exp (2 * π * Q (P.sign x)) : ℂ) = 1) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => (P.height y, (φ y * (Circle.exp (2 * π * Q (P.sign y)) : ℂ)).im)) x) := by
  set Φ : ℂ × ℝ → ℝ := fun p => (p.1 * Circle.exp (2 * π * Q p.2)).im
  have hΦ : ContDiff ℝ ∞ Φ := by
    simp only [Φ, Circle.coe_exp]
    exact Complex.imCLM.contDiff.comp (contDiff_fst.mul ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul (hQ.comp contDiff_snd))).mul contDiff_const).cexp)
  have hdQ : ∀ s, HasDerivAt Q (deriv Q s) s := fun s =>
    (hQ.differentiable (by simp) s).hasDerivAt
  have hE : ∀ s, HasDerivAt (fun s => (Circle.exp (2 * π * Q s) : ℂ))
      ((Circle.exp (2 * π * Q s) : ℂ) * (((2 * π * deriv Q s : ℝ) : ℂ) * Complex.I)) s := by
    intro s
    simp only [Circle.coe_exp]
    exact ((((hdQ s).const_mul (2 * π)).ofReal_comp).mul_const Complex.I).cexp
  have hh := (P.isCompactSide.contMDiff x).mdifferentiableAt (n := ∞) (by simp)
  by_cases hd : deriv Q (P.sign x) = 0
  · have hc : (Circle.exp (2 * π * Q (P.sign x)) : ℂ) = 1 := by rw [hQ0 hd, Circle.coe_one]
    set L : ℝ × ℂ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℂ × ℝ)).prod
      (Complex.imCLM.comp ((ContinuousLinearMap.fst ℝ ℂ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℂ × ℝ))))
    set K : N → ℝ × ℂ × ℝ := fun y => (P.height y, φ y, P.sign y)
    have hK : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ × ℝ) K x :=
      hh.prodMk_space (((hφ.contMDiff x).mdifferentiableAt (by simp)).prodMk_space
        ((P.contMDiff_sign x).mdifferentiableAt (by simp)))
    have hΦd : HasFDerivAt Φ (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ))
        (φ x, P.sign x) := by
      have h0 : HasDerivAt (fun s => (Circle.exp (2 * π * Q s) : ℂ)) 0
          ((φ x, P.sign x) : ℂ × ℝ).2 :=
        (hE (P.sign x)).congr_deriv (by simp [hd])
      have he := h0.hasFDerivAt.comp (φ x, P.sign x)
        ((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt (x := (φ x, P.sign x)))
      exact (Complex.imCLM.hasFDerivAt.comp (φ x, P.sign x)
        (hasFDerivAt_fst.mul he)).congr_fderiv
          (ContinuousLinearMap.ext fun p => by simp [hc, -Circle.coe_exp])
    have hΨ : HasFDerivAt (fun p : ℝ × ℂ × ℝ => (p.1, Φ p.2)) L (K x) :=
      hasFDerivAt_fst.prodMk (hΦd.comp (f := fun p : ℝ × ℂ × ℝ => p.2)
        ((P.height x, φ x, P.sign x) : ℝ × ℂ × ℝ) hasFDerivAt_snd)
    rw [show (fun y => (P.height y, (φ y * (Circle.exp (2 * π * Q (P.sign y)) : ℂ)).im)) =
      (fun p : ℝ × ℂ × ℝ => (p.1, Φ p.2)) ∘ K from rfl,
      (hΨ.hasMFDerivAt.comp x hK.hasMFDerivAt).mfderiv]
    have hφ1 : φ x = 1 := by rwa [hc, mul_one] at h1
    have h := hφ.transverse x hx hφ1
    rw [show (fun y => (P.height y, (φ y).im)) = L ∘ K from rfl,
      (L.hasMFDerivAt.comp x hK.hasMFDerivAt).mfderiv] at h
    exact h
  · obtain ⟨γ, hγ0, hγc, hγ⟩ := hs.exists_fibre hx ht.le
    obtain ⟨ht1, ht2⟩ := abs_lt.1 ht
    set I := Ioo (-δ - P.sign x) (δ - P.sign x)
    have h0 : (0 : ℝ) ∈ I := ⟨by linarith, by linarith⟩
    have hI : ∀ τ ∈ I, P.sign x + τ ∈ Icc (-δ) δ := fun τ hτ =>
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hγd := (hγc 0).mdifferentiableAt (n := ∞) (by simp)
    have hG : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => Φ (φ y, P.sign y)) x :=
      (hΦ.contMDiff.comp (hφ.contMDiff.prodMk_space P.contMDiff_sign) x).mdifferentiableAt
        (by simp)
    refine surjective_mfderiv_pair hh hG (P.isCompactSide.regular x hx)
      (v := (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 (1 : ℝ))) ?_ ?_
    · subst hγ0
      exact mfderiv_curve_apply hγd hh (isOpen_Ioo.uniqueDiffWithinAt h0) h0
        (fun τ hτ => (hγ τ (hI τ hτ)).1) (hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt
    · have hg : HasDerivAt (fun τ => (φ x * (Circle.exp (2 * π * Q (P.sign x + τ)) : ℂ)).im)
          (2 * π * deriv Q (P.sign x)) 0 := by
        have he := HasDerivAt.comp_const_add (P.sign x) 0 (hE (P.sign x + 0))
        refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
          (he.const_mul (φ x))).congr_deriv ?_
        rw [Complex.imCLM_apply, add_zero, ← mul_assoc, h1, one_mul]
        simp
      subst hγ0
      intro hv
      have h := mfderiv_curve_apply hγd hG (isOpen_Ioo.uniqueDiffWithinAt h0) h0
        (fun τ hτ => ?_) hg.hasDerivWithinAt
      · exact mul_ne_zero Real.two_pi_pos.ne' hd (h.symm.trans hv)
      · obtain ⟨-, h2, h3⟩ := hγ τ (hI τ hτ)
        simp only [Φ, h2, h3]

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- An integer-valued continuous function on a closed set extends to a smooth function. -/
private theorem exists_extension_of_int {B : Set N} (hB : IsClosed B) {q : N → ℝ}
    (hq : ContinuousOn q B) (hint : ∀ x ∈ B, ∃ n : ℤ, q x = n) :
    ∃ g : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ EqOn g q B := by
  classical
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := (⊤ : ℕ∞)) (𝓡 3)
    (t := fun x : N => if x ∈ B then {q x} else (univ : Set ℝ))
    (fun x => by split_ifs; exacts [convex_singleton _, convex_univ]) fun x => by
      by_cases hx : x ∈ B
      · refine ⟨q x, ?_⟩
        filter_upwards [eventually_nhdsWithin_iff.1 (eventually_eq_of_int (hq x hx) hint hx)]
          with y hy
        split_ifs with hyB
        · exact (hy hyB).symm
        · exact mem_univ _
      · exact ⟨0, mem_of_superset (hB.isOpen_compl.mem_nhds hx) fun y hy => by
          simp [show y ∉ B from hy]⟩
  exact ⟨g, g.contMDiff, fun x hx => by simpa [hx] using hg x⟩

/-- A function that is a whole number in the strips `δ / 4 ≤ |sign| ≤ δ / 2` is changed by whole
numbers off the band, and inside climbs by a whole number on the side `o`. -/
theorem IsBandChart.exists_climb {e : N × ℝ → N} (he : P.IsBandChart δ e) (hδ : 0 < δ)
    {o d : N → ℝ} (ho : P.IsSideChoice δ o) (hd : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ d)
    (hint : ∀ x ∈ P.edge, δ / 4 ≤ |P.sign x| → |P.sign x| ≤ δ / 2 →
      ∃ n : ℤ, ∀ᶠ y in 𝓝 x, d y = n) :
    ∃ u : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u ∧
      (∀ y ∈ P.edge, δ / 4 ≤ |P.sign y| → ∃ m : ℤ, u y = d y + m) ∧
      (∀ y ∈ P.edge, |P.sign y| ≤ δ / 4 → δ / 8 ≤ |P.sign y| ∨ |P.sign y| ≤ δ / 16 →
        ∃ m : ℤ, u y = m) ∧
      (∀ x ∈ P.edge, |P.sign x| < δ / 4 → ∃ n j : ℤ, 0 < j ∧
        ∀ᶠ y in 𝓝[P.edge] x, u y = n + j * bandClimb δ (o x) (P.sign y)) ∧
      ∀ x ∈ P.sutures, ∃ n j : ℤ, 0 < j ∧ ∀ y ∈ connectedComponentIn P.sutures x,
        ∀ t ∈ Icc (-(δ / 2)) (δ / 2),
          o (e (y, t)) = o x ∧ u (e (y, t)) = n + j * bandClimb δ (o x) t := by
  classical
  rcases P.sutures.eq_empty_or_nonempty with hemp | hne
  · have hno : ∀ x ∈ P.edge, δ < |P.sign x| := fun x hx => not_le.1 fun h => by
      obtain ⟨p, hp, -⟩ := he.bijOn.surjOn (show x ∈ {x | x ∈ P.edge ∧ |P.sign x| ≤ δ} from ⟨hx, h⟩)
      exact hemp.le hp.1
    exact ⟨d, hd, fun y _ _ => ⟨0, by simp⟩, fun y hy h => absurd (hno y hy) (by linarith),
      fun x hx h => absurd (hno x hx) (by linarith), fun x hx => (hemp.le hx).elim⟩
  have : Nonempty N := ⟨hne.some⟩
  set B := {x | x ∈ P.edge ∧ |P.sign x| ≤ δ}
  have hBc : IsCompact B := P.isCompact_edge.inter_right
    (isClosed_le P.continuous_sign.abs continuous_const)
  set p := invFunOn e (P.sutures ×ˢ Icc (-δ) δ)
  have hp : ContinuousOn p B := (continuousOn_invFunOn (P.isCompact_sutures.prod isCompact_Icc)
    he.continuousOn he.bijOn.injOn).mono he.bijOn.surjOn
  have hp1 : MapsTo (fun x => (p x).1) B P.sutures := fun x hx =>
    (invFunOn_mem (he.bijOn.surjOn hx)).1
  have hpe : ∀ x ∈ B, e ((p x).1, P.sign x) = x := fun x hx => by
    have hm := invFunOn_mem (he.bijOn.surjOn hx)
    have h := invFunOn_eq (he.bijOn.surjOn hx)
    have h2 : (p x).2 = P.sign x := by
      rw [← he.sign _ hm.1 _ hm.2]
      exact congrArg P.sign h
    rw [← h2]
    exact h
  -- the values in the strips
  set q : ℝ → N → ℝ := fun t x => d (e ((p x).1, t))
  have hI : ∀ t : ℝ, |t| ≤ δ → t ∈ Icc (-δ) δ := fun t h => abs_le.1 h
  have hstrip : ∀ z ∈ P.sutures, ∀ t : ℝ, δ / 4 ≤ |t| → |t| ≤ δ / 2 →
      ∃ n : ℤ, d (e (z, t)) = n := fun z hz t h1 h2 => by
    have hm := he.bijOn.mapsTo (mk_mem_prod hz (hI t (by linarith)))
    obtain ⟨n, hn⟩ := hint _ hm.1 (by rwa [he.sign z hz t (hI t (by linarith))])
      (by rwa [he.sign z hz t (hI t (by linarith))])
    exact ⟨n, hn.self_of_nhds⟩
  have hqc : ∀ t, |t| ≤ δ → ContinuousOn (q t) B := fun t ht =>
    hd.continuous.comp_continuousOn (he.continuousOn.comp
      ((continuous_fst.comp_continuousOn hp).prodMk continuousOn_const)
      fun x hx => ⟨hp1 hx, hI t ht⟩)
  have hqi : ∀ t, δ / 4 ≤ |t| → |t| ≤ δ / 2 → ∀ x ∈ B, ∃ n : ℤ, q t x = n :=
    fun t h1 h2 x hx => hstrip _ (hp1 hx) t h1 h2
  set τ := 3 * δ / 8
  have hτ : |τ| = τ := abs_of_pos (by positivity)
  have hτ' : |-τ| = τ := by rw [abs_neg, hτ]
  have hP : ∀ x ∈ B, δ / 4 ≤ P.sign x → P.sign x ≤ δ / 2 → d x = q τ x := fun x hx h1 h2 => by
    refine (congrArg d (hpe x hx)).symm.trans (eq_of_isPreconnected_of_int
      (S := Icc (δ / 4) (δ / 2)) (f := fun t => d (e ((p x).1, t))) isPreconnected_Icc
      (hd.continuous.comp_continuousOn (he.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn fun t ht => ⟨hp1 hx,
          by constructor <;> linarith [ht.1, ht.2]⟩))
      (fun t ht => hstrip _ (hp1 hx) t (le_abs.2 (.inl ht.1)) (abs_le.2 ⟨by linarith [ht.1], ht.2⟩))
      ⟨h1, h2⟩ ⟨by simp only [τ]; linarith, by simp only [τ]; linarith⟩)
  have hM' : ∀ x ∈ B, P.sign x ≤ -(δ / 4) → -(δ / 2) ≤ P.sign x → d x = q (-τ) x :=
      fun x hx h1 h2 => by
    refine (congrArg d (hpe x hx)).symm.trans (eq_of_isPreconnected_of_int
      (S := Icc (-(δ / 2)) (-(δ / 4))) (f := fun t => d (e ((p x).1, t))) isPreconnected_Icc
      (hd.continuous.comp_continuousOn (he.continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn fun t ht => ⟨hp1 hx,
          by constructor <;> linarith [ht.1, ht.2]⟩))
      (fun t ht => hstrip _ (hp1 hx) t (le_abs.2 (.inr (by linarith [ht.2])))
        (abs_le.2 ⟨ht.1, by linarith [ht.2]⟩))
      ⟨h2, h1⟩ ⟨by simp only [τ]; linarith, by simp only [τ]; linarith⟩)
  have hτ1 : δ / 4 ≤ τ ∧ τ ≤ δ / 2 := by constructor <;> simp only [τ] <;> linarith
  have hqPi := hqi τ (by rw [hτ]; exact hτ1.1) (by rw [hτ]; exact hτ1.2)
  have hqMi := hqi (-τ) (by rw [hτ']; exact hτ1.1) (by rw [hτ']; exact hτ1.2)
  have hqPc := hqc τ (by rw [hτ]; linarith [hτ1.2])
  have hqMc := hqc (-τ) (by rw [hτ']; linarith [hτ1.2])
  obtain ⟨gP, hgP, hgPq⟩ := exists_extension_of_int hBc.isClosed hqPc hqPi
  obtain ⟨gM, hgM, hgMq⟩ := exists_extension_of_int hBc.isClosed hqMc hqMi
  obtain ⟨C, hC⟩ := hBc.exists_bound_of_continuousOn (hqPc.sub hqMc)
  obtain ⟨M, hM⟩ := exists_nat_gt C
  -- the cutoff
  set β : ℝ → ℝ := fun t =>
    1 - smoothTransition ((t ^ 2 - (δ / 4) ^ 2) / ((δ / 2) ^ 2 - (δ / 4) ^ 2))
  have hden : 0 < (δ / 2) ^ 2 - (δ / 4) ^ 2 := by nlinarith
  have hβ1 : ∀ t, |t| ≤ δ / 4 → β t = 1 := fun t ht => by
    simp only [β]
    rw [smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ hden.le), sub_zero]
    nlinarith [sq_abs t, abs_nonneg t]
  have hβ0 : ∀ t, δ / 2 ≤ |t| → β t = 0 := fun t ht => by
    simp only [β]
    rw [smoothTransition.one_of_one_le ?_, sub_self]
    rw [le_div_iff₀ hden]
    nlinarith [sq_abs t, abs_nonneg t]
  have hβs : ContDiff ℝ ∞ β := contDiff_const.sub (smoothTransition.contDiff.comp
    (((contDiff_id.pow 2).sub contDiff_const).div_const _))
  set H : N → ℝ := fun y => bandClimb δ (o y) (P.sign y)
  have hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H :=
    (contDiff_bandClimb δ).contMDiff.comp (ho.contMDiff.prodMk_space P.contMDiff_sign)
  set u : N → ℝ := fun y =>
    d y + β (P.sign y) * (gM y + (gP y - gM y) * H y - d y) + (M : ℝ) * H y
  have hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u :=
    (hd.add ((hβs.contMDiff.comp P.contMDiff_sign).mul
      ((hgM.add ((hgP.sub hgM).mul hH)).sub hd))).add (contMDiff_const.mul hH)
  have hsmall : ∀ y ∈ P.edge, |P.sign y| ≤ δ / 2 →
      u y = q (-τ) y + (q τ y - q (-τ) y + M) * H y := fun y hy h => by
    have hyB : y ∈ B := ⟨hy, by linarith⟩
    simp only [u]
    rw [hgPq hyB, hgMq hyB]
    rcases le_or_gt |P.sign y| (δ / 4) with h4 | h4
    · rw [hβ1 _ h4]; ring
    obtain ⟨h5, h6⟩ := abs_le.1 h
    rcases lt_abs.1 h4 with hp4 | hn4
    · rw [hP y hyB hp4.le h6,
        show H y = 1 from bandClimb_eq_one hδ _ (by linarith)]
      ring
    · rw [hM' y hyB (by linarith) h5,
        show H y = 0 from bandClimb_eq_zero hδ _ (by linarith)]
      ring
  have hHint : ∀ y ∈ P.edge, δ / 8 ≤ |P.sign y| ∨ |P.sign y| ≤ δ / 16 → |P.sign y| ≤ δ →
      ∃ m : ℤ, H y = m := fun y hy h hle => by
    rcases h with h | h
    · rcases le_abs.1 h with h | h
      · exact ⟨1, by rw [Int.cast_one]; exact bandClimb_eq_one hδ _ h⟩
      · exact ⟨0, by rw [Int.cast_zero]; exact bandClimb_eq_zero hδ _ (by linarith)⟩
    · rcases ho.eq_zero_or_one hy hle with h0 | h0
      · exact ⟨0, by rw [Int.cast_zero, ← h0]; exact bandClimb_eq_self hδ _ h⟩
      · exact ⟨1, by rw [Int.cast_one, ← h0]; exact bandClimb_eq_self hδ _ h⟩
  have hj : ∀ y ∈ B, ∃ n j : ℤ, 0 < j ∧ q (-τ) y = n ∧ q τ y - q (-τ) y + M = j := fun y hy => by
    obtain ⟨a, ha⟩ := hqPi y hy
    obtain ⟨b, hb⟩ := hqMi y hy
    refine ⟨b, a - b + M, ?_, hb, by push_cast; rw [ha, hb]⟩
    have h := (abs_le.1 (hC y hy)).1
    have : (0 : ℝ) < ((a - b + M : ℤ) : ℝ) := by
      push_cast
      rw [← ha, ← hb]
      simp only [Pi.sub_apply] at h
      linarith
    exact_mod_cast this
  refine ⟨u, hu, fun y hy h4 => ?_, fun y hy h4 h => ?_, fun x hx h4 => ?_, fun x hx => ?_⟩
  · rcases le_or_gt |P.sign y| (δ / 2) with h2 | h2
    · obtain ⟨n, j, -, hn, hj'⟩ := hj y ⟨hy, by linarith⟩
      obtain ⟨m, hm⟩ := hHint y hy (.inl (by linarith)) (by linarith)
      obtain ⟨k, hk⟩ := hint y hy h4 h2
      exact ⟨n + j * m - k, by rw [hsmall y hy h2, hj', hn, hm, hk.self_of_nhds]; push_cast; ring⟩
    · simp only [u]
      rw [hβ0 _ h2.le, zero_mul, add_zero]
      rcases lt_abs.1 h2 with h | h
      · exact ⟨M, by rw [show H y = 1 from bandClimb_eq_one hδ _ (by linarith)]; push_cast; ring⟩
      · exact ⟨0, by rw [show H y = 0 from bandClimb_eq_zero hδ _ (by linarith)]; push_cast; ring⟩
  · obtain ⟨n, j, -, hn, hj'⟩ := hj y ⟨hy, by linarith⟩
    obtain ⟨m, hm⟩ := hHint y hy h (by linarith)
    exact ⟨n + j * m, by rw [hsmall y hy (by linarith), hj', hn, hm]; push_cast; ring⟩
  · obtain ⟨n, j, hj0, hn, hj'⟩ := hj x ⟨hx, by linarith⟩
    refine ⟨n, j, hj0, ?_⟩
    have hev : ∀ᶠ y in 𝓝[P.edge] x, y ∈ P.edge ∧ |P.sign y| < δ / 4 :=
      inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt P.continuous_sign.abs continuous_const).mem_nhds h4))
    have hB' : B ∈ 𝓝[P.edge] x := hev.mono fun y hy => ⟨hy.1, by linarith [hy.2]⟩
    have hxB : x ∈ B := ⟨hx, by linarith⟩
    have hoe : ∀ᶠ y in 𝓝 x, o y = o x := by
      rcases ho.eventually_eq x hx (by linarith) with h | h <;>
        exact h.mono fun y hy => hy.trans h.self_of_nhds.symm
    filter_upwards [hev, mem_nhdsWithin_of_mem_nhds hoe,
      (eventually_eq_of_int (hqPc x hxB) hqPi hxB).filter_mono (nhdsWithin_le_of_mem hB'),
      (eventually_eq_of_int (hqMc x hxB) hqMi hxB).filter_mono (nhdsWithin_le_of_mem hB')]
      with y hy hyo h1 h2
    rw [hsmall y hy.1 (by linarith [hy.2]), h1, h2, hn, ← hj', hn]
    simp only [H, show o y = o x from hyo]
  · have hxB : x ∈ B := ⟨hx.1, by rw [hx.2, abs_zero]; exact hδ.le⟩
    obtain ⟨n, j, hj0, hn, hj'⟩ := hj x hxB
    refine ⟨n, j, hj0, fun y hy t ht => ?_⟩
    have hsub : connectedComponentIn P.sutures x ⊆ P.sutures := connectedComponentIn_subset _ _
    have hyS := hsub hy
    have htI : t ∈ Icc (-δ) δ := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hz : e (y, t) ∈ B := he.bijOn.mapsTo (mk_mem_prod hyS htI)
    have hSB : P.sutures ⊆ B := fun w hw => ⟨hw.1, by rw [hw.2, abs_zero]; exact hδ.le⟩
    have hqe : ∀ r, q r (e (y, t)) = q r y := fun r => by
      have h1 : p (e (y, t)) = (y, t) := he.bijOn.injOn.leftInvOn_invFunOn (mk_mem_prod hyS htI)
      have h0 : p y = (y, (0 : ℝ)) := by
        have := he.bijOn.injOn.leftInvOn_invFunOn
          (mk_mem_prod hyS (show (0 : ℝ) ∈ Icc (-δ) δ from ⟨by linarith, hδ.le⟩))
        rwa [he.zero y hyS] at this
      simp only [q, h1, h0]
    have hC' : IsPreconnected (connectedComponentIn P.sutures x) :=
      isPreconnected_connectedComponentIn
    have hxC := mem_connectedComponentIn hx
    have hqC : ∀ r, (∀ w ∈ B, ∃ n : ℤ, q r w = n) → ContinuousOn (q r) B → q r y = q r x :=
      fun r h1 h2 => eq_of_isPreconnected_of_int hC' (h2.mono (hsub.trans hSB))
        (fun w hw => h1 w (hSB (hsub hw))) hy hxC
    have hoB : ∀ w ∈ B, ∃ n : ℤ, o w = n := fun w hw =>
      (ho.eq_zero_or_one hw.1 hw.2).elim (fun h => ⟨0, by simp [h]⟩) fun h => ⟨1, by simp [h]⟩
    have hoy : o (e (y, t)) = o x := by
      refine Eq.trans ?_ (eq_of_isPreconnected_of_int hC' ho.contMDiff.continuous.continuousOn
        (fun w hw => hoB w (hSB (hsub hw))) hy hxC)
      conv_rhs => rw [← he.zero y hyS]
      exact eq_of_isPreconnected_of_int (f := fun s => o (e (y, s))) isPreconnected_Icc
        (ho.contMDiff.continuous.comp_continuousOn (he.continuousOn.comp
          (continuous_const.prodMk continuous_id).continuousOn fun s hs => ⟨hyS, hs⟩))
        (fun s hs => hoB _ (he.bijOn.mapsTo (mk_mem_prod hyS hs))) htI
        ⟨by linarith, hδ.le⟩
    refine ⟨hoy, ?_⟩
    rw [hsmall _ hz.1 (by rw [he.sign y hyS t htI]; exact abs_le.2 ht), hqe, hqe,
      hqC τ hqPi hqPc, hqC (-τ) hqMi hqMc, hn, ← hj', hn]
    simp only [H, hoy, he.sign y hyS t htI]

end Piece

end Canon.Sutured

end
