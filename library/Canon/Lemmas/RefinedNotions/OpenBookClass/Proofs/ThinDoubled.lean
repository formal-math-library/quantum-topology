/-
Thin circles of a book cross its lower circles over the tunnels once.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ThinAngles
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ThinPoints
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.DoubledFamily

/-!
# The crossings of thin circles near the belts

On the surface of a book the circles made of thin arcs cross the lower circles of the tunnels once
near the upper halves of the belts.  On the belts they miss the lower circles.

## Main results

* `RefinedNotions.OpenBookClass.mem_thinCircle_iff`: the circles near the crossing.
* `RefinedNotions.OpenBookClass.thinCircle_notMem_core`: there are no triple points.
-/

open Set Function Topology Manifold3 FloerAnalysis HeegaardFloer Metric
open FloerAnalysis.Surgery hiding endHeight
open FurtherProofs.ContactClass FurtherProofs.ContactClass.BookFrame
open Isotopy (IsBand bandDeriv)
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {b δ R : ℝ} {a : Fin B.number × Bool → ℝ → ℝ}
  {f : Fin B.number → ℝ → ℝ} {κ : Fin B.number → ℝ} {A : Fin B.number × Bool → ℝ}
  {c : Fin B.number → Circle → B.Surface} {γ : Fin B.number → ℝ → B.Surface}

variable (ha : ∀ (k : Fin B.number × Bool) x,
    B.strip k.1 (x, endHeight k.2) = rimPoint B.tube (a k x, 0))
  (hD : IsLegData b δ R a fun j => thinAngle (f j) (κ j) R fun s => A (j, s))
  (hfeet : ∀ p : ℝ × ℝ, |p.1 - b| ≤ 2 * δ → rimPoint B.tube p ∉ ⋃ i, B.tunnel i '' closedFeet)
  (hγ : ∀ j, ∀ t ∈ Icc (-3 : ℝ) 3, B.inclusion (γ j t) = thinArc B.tube B.turn B.strip b δ R a
    (fun j => thinAngle (f j) (κ j) R fun s => A (j, s)) j t)
  (hc : ∀ j p, p ∈ range (c j) ↔ p ∈ γ j '' Icc (-3) 3 ∨
    ∃ t ∈ Icc (-3 : ℝ) 3, B.inclusion p = mirror ρ B.turn (B.inclusion (γ j t)))
  (hκ : ∀ j, κ j ^ 2 = 1) (hA4 : ∀ k, 1 / 4 < Real.cos (A k))
include ha hD hfeet hγ hc hκ hA4

/-- **The circles near the crossing** with a lower circle. -/
theorem mem_thinCircle_iff {i j : Fin B.number} {p : B.Surface} {s z : ℝ}
    (hs : s ∈ Icc (-(π / 2)) (π / 2)) (hz : z ∈ ball (R / 4) (R / 8))
    (he : B.inclusion p = B.tunnel j (sidePoint (z / 2) (Circle.exp s))) :
    p ∈ range (c i) ↔ i = j ∧ s = f j z + κ j * (z - R / 4) := by
  have hR := hD.radius_mem.1
  rw [Real.ball_eq_Ioo] at hz
  have hz' : z / (2 * R) ∈ Icc (1 / 16 : ℝ) (3 / 16) := by
    constructor
    · rw [le_div_iff₀ (by linarith)]
      linarith [hz.1]
    · rw [div_le_iff₀ (by linarith)]
      linarith [hz.2]
  have hz2 : 2 * R * (z / (2 * R)) = z := mul_div_cancel₀ z (by linarith)
  have hg : thinAngle (f j) (κ j) R (fun s => A (j, s)) (z / (2 * R)) =
      f j z + κ j * (z - R / 4) := by rw [thinAngle_of_mem hz', hz2]
  constructor
  · intro hp
    obtain ⟨rfl, t, ht, h1, h2⟩ := exists_of_mem_thinCircle ha hD hfeet hγ hc hp he fun k => by
      have h3 := cos_thinAngle_of_le (f := f i) (R := R) (A := fun s => A (i, s)) (hκ i) k
        (y := 1) (by norm_num)
      rw [mul_one] at h3
      rw [h3, abs_of_pos (by linarith [hz.1])]
      nlinarith [mul_lt_mul_of_pos_left (hA4 (i, k)) hR, hz.2]
    obtain rfl : t = z / (2 * R) := by
      rw [eq_div_iff (by linarith)]
      linarith
    have h3 := abs_lt.1 (hD.abs_lt i _ ht)
    rw [hg] at h2 h3
    refine ⟨rfl, ?_⟩
    rcases h2 with h2 | h2
    · rw [← Circle.arg_exp (x := s) (by linarith [hs.1]) (by linarith [hs.2]), h2,
        Circle.arg_exp (by linarith) (by linarith)]
    · have h4 := congrArg (fun u : Circle => (u : ℂ).re) h2
      simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_pi_sub] at h4
      linarith [Real.cos_nonneg_of_mem_Icc hs, Real.cos_pos_of_mem_Ioo h3]
  · rintro ⟨rfl, rfl⟩
    have h1 : z / (2 * R) ∈ Icc (-3 : ℝ) 3 := ⟨by linarith [hz'.1], by linarith [hz'.2]⟩
    refine (hc i p).2 (Or.inl ⟨_, h1, B.injective_inclusion ?_⟩)
    rw [hγ _ _ h1, thinArc, if_pos (abs_le.2 ⟨by linarith [hz'.1], by linarith [hz'.2]⟩), hg, he]
    congr 2
    linarith

/-- **There are no triple points**: the circles miss the lower ones on the belts. -/
theorem thinCircle_notMem_core {F : WindingFrame B.Surface (B.number + 1)} (hF : B.IsFrame F)
    (hA : ∀ k, A k ∈ Icc (1 : ℝ) (11 / 8)) (hμ : F.μ = Fin.last B.number)
    (hband : ∀ j s, ∀ t ∈ Icc (-(1 / 32) : ℝ) (7 / 8), F.band F.μ (s, t) ∉ range (c j))
    (hB : ∀ i j p, B.inclusion p = B.tunnel j (sidePoint 0 (Circle.exp (π + κ j * A (j, false)))) →
      p ∉ range (F.lower i)) {i : Fin B.number} {j k : Fin (B.number + 1)} {p : B.Surface}
    (hp : p ∈ range (c i)) (hj : p ∈ range (F.lower j)) : p ∉ range (F.core k) := fun hk => by
  induction k using Fin.lastCases with
  | last =>
    obtain ⟨u, rfl⟩ := hk
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    exact hband i s 0 (by norm_num) (hμ ▸ F.core_exp _ s ▸ hp)
  | cast k =>
    obtain ⟨u, hu⟩ := (hF.range_core k).subset (mem_image_of_mem _ hk)
    have hR := hD.radius_mem.1
    obtain ⟨rfl, t, -, h1, h2⟩ := exists_of_mem_thinCircle ha hD hfeet hγ hc hp hu.symm fun k => by
      have h3 := cos_thinAngle_of_le (f := f i) (R := R) (A := fun s => A (i, s)) (hκ i) k
        (y := 1) (by norm_num)
      rw [mul_one] at h3
      rw [h3, abs_zero]
      exact mul_pos hR (lt_trans (by norm_num) (hA4 (i, k)))
    obtain rfl : t = 0 := (mul_eq_zero.1 h1.symm).resolve_left hR.ne'
    rw [thinAngle_of_nonpos le_rfl, neg_mul, sub_neg_eq_add] at h2
    rcases h2 with rfl | rfl
    · have h3 : (Circle.exp (-(κ i * A (i, false))) : ℂ).re = Real.cos (A (i, false)) := by
        rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
        rcases mul_self_eq_one_iff.1 (sq (κ i) ▸ hκ i) with h | h <;> simp [h]
      have h4 : 0 < Real.cos (A (i, false)) := lt_trans (by norm_num) (hA4 (i, false))
      induction j using Fin.lastCases with
      | last =>
        rw [hF.mem_last_iff, ← hu, B.angle_sidePoint_eq_neg_one_iff i (by simp), h3] at hj
        exact h4.ne' hj
      | cast j =>
        have h5 := ((hF.mem_lower_belt_iff (h3 ▸ h4.le) hu.symm).1 hj).2
        have h6 := hA (i, false)
        have h7 := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (y := A (i, false))
          (by linarith [h6.2, Real.pi_gt_three]) (by linarith [h6.1])
        rw [← h3, h5, Real.cos_zero] at h7
        exact lt_irrefl _ h7
    · exact hB j i p hu.symm hj

end RefinedNotions.OpenBookClass

end
