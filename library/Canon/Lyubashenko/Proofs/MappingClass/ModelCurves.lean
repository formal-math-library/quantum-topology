/-
Disjoint meridians of the handles of the standard surface.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.BandClass
import Canon.Surface.Wajnryb.Proofs.Relations.ModelNeighbourhood
import Canon.Surface.Wajnryb.Proofs.Relations.ModelRealised
import Canon.Surface.Wajnryb.Proofs.Stabiliser.ModelGeneration

/-!
# The curves of the handles on the standard surface

The circle of the lower sheet round the first `k` holes, taken at its own height in its band,
crosses once the oval over the gap after them and misses the other ovals and the circles of the
other numbers of holes. It is isotopic to the image of the round circle under the half turn, so
its twist is a word in the twists of the configuration.

## Main definitions

* `Lyubashenko.MappingClass.sideBand`, `Lyubashenko.MappingClass.sideCurve`

## Main results

* `Lyubashenko.MappingClass.crossOnce_sideCurve`, `Lyubashenko.MappingClass.disjoint_sideCurve`
* `Lyubashenko.MappingClass.isLeftDehnTwist_sideCurve`
-/

open Set Function
open Canon Canon.StandardSurface Canon.HandlebodyProfile Canon.RegularFunction
open scoped Manifold ContDiff Real

noncomputable section

namespace Lyubashenko.MappingClass

variable {g k l : ℕ}

/-- The band about the round circle of the first `k` holes, moved to the height `k`. -/
def sideBand (g k : ℕ) (u : ℝ × ℝ) : HandlebodyProfile.Surface g :=
  holesBand g 0 k (u.1, u.2 + k)

/-- The circle of the lower sheet round the first `k` holes at the height `k`. -/
def sideCurve (g k : ℕ) : Set (HandlebodyProfile.Surface g) :=
  halfTurn g '' range fun x : ℝ => sideBand g k (x, 0)

/-- The moved band is one. -/
theorem isAnnularBand_sideBand (hk : 1 ≤ k) (hk' : k ≤ g) :
    IsAnnularBand (𝓡 2) (sideBand g k) := by
  have h := (isAnnularBand_holesBand (g := g) (i := 0) hk hk').comp_planeMap
    (G := fun u => u + ((0 : ℝ), (k : ℝ))) (contDiff_id.add contDiff_const)
    (fun q => add_right_comm q _ _) (fun _ _ h => add_right_cancel h) fun q => by
      rw [fderiv_add_const, fderiv_fun_id]
      exact Function.bijective_id
  exact (show sideBand g k = holesBand g 0 k ∘ fun u => u + ((0 : ℝ), (k : ℝ)) from
    funext fun u => congrArg (holesBand g 0 k) (Prod.ext (add_zero _).symm rfl)) ▸ h

/-- The horizontal place of a point of the moved circle. -/
theorem incl_sideBand (hk : 1 ≤ k) (hk' : k ≤ g) (u : ℝ × ℝ) :
    incl (sideBand g k u) 0 =
        centreBetween 0 k + roundRadius 0 k (u.2 + k) * Real.cos (2 * π * u.1) ∧
      incl (sideBand g k u) 1 = -(roundRadius 0 k (u.2 + k) * Real.sin (2 * π * u.1)) := by
  simp [sideBand, incl_holesBand (i := 0) hk hk', roundPlane]

/-- Where the moved circle meets the axis. -/
theorem sideBand_axis (hk : 1 ≤ k) (hk' : k ≤ g) {x : ℝ} (hy : incl (sideBand g k (x, 0)) 1 = 0) :
    (Real.cos (2 * π * x) = 1 ∧ sideBand g k (x, 0) ∈ gap g k) ∨
      sideBand g k (x, 0) ∈ gap g 0 := by
  obtain ⟨hr, h1, h2⟩ := roundRadius_mem (i := 0) hk (((x, (0 : ℝ)) : ℝ × ℝ).2 + k)
  obtain ⟨hx, hs'⟩ := incl_sideBand hk hk' (x, 0)
  have hs : Real.sin (2 * π * x) = 0 :=
    (mul_eq_zero.1 (neg_eq_zero.1 (hs'.symm.trans hy))).resolve_left hr.ne'
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [middleRadius, innerRadius, outerRadius, centreBetween, Nat.cast_zero, mul_zero,
    zero_add] at hx h1 h2
  have hc : Real.cos (2 * π * x) = 1 ∨ Real.cos (2 * π * x) = -1 := by
    rw [← sq_eq_one_iff]
    nlinarith [Real.sin_sq_add_cos_sq (2 * π * x)]
  rcases hc with hc | hc <;> rw [hc] at hx
  · exact .inl ⟨hc, mem_gap hk' (by rw [hy]; norm_num) (fun _ => by linarith)
      fun _ => by linarith⟩
  · exact .inr (mem_gap (Nat.zero_le g) (by rw [hy]; norm_num) (fun h => absurd rfl h)
      fun _ => by push_cast; linarith)

/-- The circle crosses once the oval after its holes. -/
theorem crossOnce_sideCurve (hk : 1 ≤ k) (hk' : k ≤ g) :
    Surface.CrossOnce (sideCurve g k) (gapOval g k) := by
  rw [sideCurve, ← halfTurn_image_gapOval g k]
  refine (Surface.crossOnce_image_homeomorph (halfTurn g)).2
    (crossOnce_bandCore (isAnnularBand_sideBand hk hk') 0 (fun σ t hσ => ?_) ?_)
  · obtain ⟨hr, h1, h2⟩ := roundRadius_mem (i := 0) hk (((0 + σ, t) : ℝ × ℝ).2 + k)
    obtain ⟨hx, hy⟩ := incl_sideBand (g := g) hk hk' (0 + σ, t)
    constructor
    · rintro ⟨-, hm⟩
      refine (sin_turn_eq_zero_iff (s₀ := 0) (.inl rfl) hσ).1 ?_
      exact (mul_eq_zero.1 (neg_eq_zero.1 (hy.symm.trans hm))).resolve_left hr.ne'
    · rintro rfl
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      simp only [middleRadius, innerRadius, outerRadius, centreBetween, Nat.cast_zero, mul_zero,
        zero_add, mul_one, Real.cos_zero, Real.sin_zero, neg_zero] at hx hy h1 h2 ⊢
      exact ⟨mem_gap hk' (by rw [hy]; norm_num) (fun _ => by linarith) fun _ => by linarith, hy⟩
  · rintro _ ⟨⟨x, rfl⟩, hp⟩
    refine mem_singleton_iff.2 ?_
    rcases sideBand_axis hk hk' hp.2 with ⟨hc, -⟩ | hg
    · have hs : Real.sin (2 * π * x) = 0 := by
        nlinarith [Real.sin_sq_add_cos_sq (2 * π * x), sq_nonneg (Real.sin (2 * π * x))]
      simp [sideBand, holesBand, roundPlane, hc, hs]
    · exact absurd (gap_unique hk' (Nat.zero_le g) hp.1 hg) (by omega)

/-- The circle misses the other ovals. -/
theorem disjoint_sideCurve_gapOval (hk : 1 ≤ k) (hk' : k ≤ g) (hl : 1 ≤ l) (hl' : l ≤ g)
    (h : k ≠ l) : Disjoint (sideCurve g k) (gapOval g l) := by
  rw [sideCurve, ← halfTurn_image_gapOval g l]
  refine (disjoint_image_iff (halfTurn g).injective).2 (disjoint_left.2 ?_)
  rintro _ ⟨x, rfl⟩ hp
  rcases sideBand_axis hk hk' hp.2 with ⟨-, hg⟩ | hg
  · exact h (gap_unique hk' hl' hg hp.1)
  · exact absurd (gap_unique hl' (Nat.zero_le g) hp.1 hg) (by omega)

/-- The circles of two numbers of holes are disjoint. -/
theorem disjoint_sideCurve (hk : 1 ≤ k) (hk' : k ≤ g) (hl : 1 ≤ l) (hl' : l ≤ g) (h : k ≠ l) :
    Disjoint (sideCurve g k) (sideCurve g l) := by
  wlog hkl : k < l generalizing k l
  · exact (this hl hl' hk hk' (Ne.symm h) (by omega)).symm
  refine (disjoint_image_iff (halfTurn g).injective).2 (disjoint_left.2 ?_)
  rintro p ⟨x, rfl⟩ ⟨y, hy⟩
  have e : roundPlane 0 k (x, (0 : ℝ) + k) = roundPlane 0 l (y, (0 : ℝ) + l) := by
    rw [← plane_holesBand (i := 0) hk hk', ← plane_holesBand (i := 0) hl hl']
    exact congrArg plane hy.symm
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  have hR : ringRadius ((0 : ℝ) + k) < ringRadius ((0 : ℝ) + l) :=
    strictMono_ringRadius (by simpa using hkl)
  obtain ⟨hR1, -⟩ := ringRadius_mem ((0 : ℝ) + k)
  have hkl' : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simp only [roundPlane, roundRadius, middleRadius, innerRadius, outerRadius, centreBetween,
    Nat.cast_zero, mul_zero, zero_add, neg_inj] at e1 e2 hR hR1
  have hx := Real.sin_sq_add_cos_sq (2 * π * x)
  have hy' := Real.sin_sq_add_cos_sq (2 * π * y)
  have hc := Real.neg_one_le_cos (2 * π * x)
  generalize ringRadius (k : ℝ) = A, ringRadius (l : ℝ) = B, Real.cos (2 * π * x) = c,
    Real.sin (2 * π * x) = s, Real.cos (2 * π * y) = c', Real.sin (2 * π * y) = s'
    at e1 e2 hR hR1 hx hy' hc
  ring_nf at e1 e2
  obtain ⟨R, hRdef⟩ : ∃ R, R = 3 / 2 * (k : ℝ) - 3 / 2 + A := ⟨_, rfl⟩
  obtain ⟨R', hR'def⟩ : ∃ R', R' = 3 / 2 * (l : ℝ) - 3 / 2 + B := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, D = 3 / 2 * ((l : ℝ) - k) := ⟨_, rfl⟩
  have k1 : R' * c' = R * c - D := by subst hRdef hR'def hD; linarith
  have k2 : R' * s' = R * s := by subst hRdef hR'def; linarith
  have k3 : R' * R' = R * R - 2 * D * (R * c) + D * D := by
    linear_combination (R' * c' + (R * c - D)) * k1 + (R' * s' + R * s) * k2
      - R' * R' * hy' + R * R * hx
  have hR0 : 0 < R := by linarith
  have hD0 : 0 < D := by linarith
  have hlt : R + D < R' := by linarith
  nlinarith [mul_pos hR0 hD0, mul_le_mul_of_nonneg_left hc (mul_pos hR0 hD0).le]

/-- The circle is smooth, so it has a Dehn twist. -/
theorem exists_isDehnTwist_sideCurve (hk : 1 ≤ k) (hk' : k ≤ g) :
    ∃ τ, Surface.IsDehnTwist (leftOrientation g) ∅ (sideCurve g k) τ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  let a := (isAnnularBand_sideBand (g := g) hk hk').parallel 0
  let b := a.mapDiffeomorph (halfTurnDiffeo g)
  obtain ⟨e, he, hcore, hpos⟩ :=
    b.exists_band (StandardCollar.orientation g) Skein.Torus.planeOrientation
  have hb : (range fun x : ℝ => e (x, 0)) = sideCurve g k :=
    (congrArg range (funext hcore)).trans
      (range_comp (halfTurn g) fun x : ℝ => sideBand g k (x, 0))
  rw [← hb]
  exact Surface.exists_isDehnTwist_of_band (leftOrientation g) he
    (by rw [toOther_leftOrientation]; exact hpos) (disjoint_empty _)

/-- An oval is smooth, so it has a Dehn twist. -/
theorem exists_isDehnTwist_gapOval (hk : 1 ≤ k) (hk' : k ≤ g) :
    ∃ τ, Surface.IsDehnTwist (leftOrientation g) ∅ (gapOval g k) τ := by
  obtain ⟨e, he, hpos, -, hcore, -⟩ := exists_gapTwist (g := g) hk' hk
  rw [show gapOval g k = range fun x : ℝ => e (x, 0) from hcore.symm]
  exact Surface.exists_isDehnTwist_of_band (leftOrientation g) he
    (by rw [toOther_leftOrientation]; exact hpos) (disjoint_empty _)

/-- The twist about the circle is the conjugate by the word of the involution of the twist round
the first holes. -/
theorem isLeftDehnTwist_sideCurve (D : TwistPairs g) (hg : 2 ≤ g) (hk : 1 ≤ k) (hk' : k ≤ g) :
    Surface.IsLeftDehnTwist (leftOrientation g) (sideCurve g k)
      (Surface.Wajnryb.hyperWord g D.twist * Surface.Wajnryb.holesWord D.twist k *
        (Surface.Wajnryb.hyperWord g D.twist)⁻¹) := by
  rw [← D.hyperWord_eq hg]
  refine (((D.holes hg k hk hk').1.conj (halfTurnHomeo g))).of_isotopic ?_
  have h := (isotopic_bandCore_level (isAnnularBand_holesBand (g := g) (i := 0) hk hk')
    (k : ℝ)).image (halfTurn g)
  rw [show (fun x : ℝ => holesBand g 0 k (x, (k : ℝ))) = fun x => sideBand g k (x, 0) from
    funext fun x => by simp [sideBand]] at h
  exact h

end Lyubashenko.MappingClass
