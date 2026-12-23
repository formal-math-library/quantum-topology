/-
Winding numbers of maps of the plane times the line, periodic along the line, far from the axis.
-/
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Windings far from the axis

Let `P : ℂ × ℝ → ℂ` have period `1` in the second variable and no zero for `R ≤ ‖z‖`.  There it is
read in logarithmic coordinates: a continuous `G` with `exp (G (ζ, t)) = P (exp ζ, t)`.  It changes
by `2πi d` around the axis and by `2πi e` along it, `d` and `e` integers, the windings of `P`.

## Main results

* `NormalSurfaces.SeifertClass.exists_logLift`: the lift and its two windings.
* `NormalSurfaces.SeifertClass.IsLogLift.shift`: the change under all translations.
* `NormalSurfaces.SeifertClass.IsLogLift.axis_eq_zero`: one loop with a logarithm makes `e = 0`.
-/

open Complex Set Function

namespace NormalSurfaces.SeifertClass

/-- `G` is a logarithm of `P` on `R ≤ ‖z‖` in the coordinates `z = exp ζ`, with winding `d` around
the axis and `e` along it. -/
structure IsLogLift (P : ℂ × ℝ → ℂ) (R : ℝ) (G : ℂ × ℝ → ℂ) (d e : ℤ) : Prop where
  continuous : Continuous G
  exp_eq : ∀ ζ t, R ≤ ‖exp ζ‖ → exp (G (ζ, t)) = P (exp ζ, t)
  around : ∀ ζ t, G (ζ + 2 * Real.pi * I, t) = G (ζ, t) + d * (2 * Real.pi * I)
  along : ∀ ζ t, G (ζ, t + 1) = G (ζ, t) + e * (2 * Real.pi * I)

/-- Two logarithms of one function on a preconnected space differ by one integral period. -/
theorem exists_int_sub_eq {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] [Nonempty X]
    {f g : X → ℂ} (hf : Continuous f) (hg : Continuous g) (h : ∀ x, exp (f x) = exp (g x)) :
    ∃ m : ℤ, ∀ x, f x = g x + m * (2 * Real.pi * I) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  choose n hn using fun x => exp_eq_exp_iff_exists_int.1 (h x)
  have hc : Continuous fun x => ((n x : ℤ) : ℝ) := by
    refine (continuous_im.comp ((hf.sub hg).div_const (2 * Real.pi))).congr fun x => ?_
    simp only [comp_apply, Pi.sub_apply, hn x, add_sub_cancel_left]
    rw [show (n x : ℂ) * (2 * Real.pi * I) / (2 * Real.pi) = (n x : ℂ) * I by field_simp]
    simp
  have hn' : Continuous n := Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 hc
  exact ⟨n x₀, fun x => by rw [hn x, PreconnectedSpace.constant inferInstance hn' (x := x₀)]⟩

/-- The winding of a periodic map without zeros far from the axis. -/
theorem exists_logLift {P : ℂ × ℝ → ℂ} (hP : Continuous P) {R : ℝ} (hR : 0 < R)
    (hne : ∀ z t, R ≤ ‖z‖ → P (z, t) ≠ 0) (hper : ∀ z t, P (z, t + 1) = P (z, t)) :
    ∃ G d e, IsLogLift P R G d e := by
  set q : ℂ × ℝ → ℂ × ℝ :=
    fun x => (exp ((max (Real.log R) x.1.re : ℝ) + x.1.im * I), x.2)
  have hq : ∀ x, R ≤ ‖(q x).1‖ := fun x => by
    simp only [q, norm_exp, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero]
    rw [← Real.exp_log hR]
    exact Real.exp_le_exp.2 (by rw [Real.exp_log hR]; exact le_max_left _ _)
  have hqc : Continuous q := by fun_prop
  obtain ⟨G, -, hG⟩ := (Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    (⟨fun x => ⟨P (q x), hne _ _ (hq x)⟩, (hP.comp hqc).subtype_mk _⟩ : C(ℂ × ℝ, {z : ℂ // z ≠ 0}))
    (0, 0) (log (P (q (0, 0)))) (Subtype.ext (exp_log (hne _ _ (hq _))))).exists
  have hG' : ∀ x, exp (G x) = P (q x) := fun x => congrArg Subtype.val (congrFun hG x)
  have ha : ∀ x : ℂ × ℝ, exp (G (x.1 + 2 * Real.pi * I, x.2)) = exp (G x) := fun x => by
    rw [hG', hG']
    congr 1
    simp only [q, Prod.mk.injEq, and_true]
    rw [exp_eq_exp_iff_exists_int]
    exact ⟨1, by simp; ring⟩
  obtain ⟨d, hd⟩ := exists_int_sub_eq (by fun_prop) G.continuous ha
  obtain ⟨e, he⟩ := exists_int_sub_eq (f := fun x : ℂ × ℝ => G (x.1, x.2 + 1)) (by fun_prop)
    G.continuous fun x => by
    rw [hG', hG']
    exact hper _ _
  refine ⟨G, d, e, G.continuous, fun ζ t hζ => ?_, fun ζ t => hd (ζ, t), fun ζ t => he (ζ, t)⟩
  rw [hG']
  congr 1
  rw [norm_exp, ← Real.exp_log hR, Real.exp_le_exp] at hζ
  simp only [q, max_eq_right hζ, re_add_im]

/-- A function with a quasi-period has all its multiples as quasi-periods. -/
theorem map_add_zsmul_of_map_add {X : Type*} [AddCommGroup X] {f : X → ℂ} {v : X} {c : ℂ}
    (h : ∀ x, f (x + v) = f x + c) (x : X) (k : ℤ) : f (x + k • v) = f x + k • c := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [add_smul, add_smul, one_smul, one_smul, ← add_assoc, h, ih, add_assoc]
  | pred k ih =>
    rw [sub_smul, sub_smul, one_smul, one_smul, ← add_sub_assoc, ← add_sub_assoc,
      eq_sub_iff_add_eq, ← ih, ← h, sub_add_cancel]

namespace IsLogLift

variable {P : ℂ × ℝ → ℂ} {R : ℝ} {G : ℂ × ℝ → ℂ} {d e : ℤ}

/-- The change of the logarithm under all translations. -/
theorem shift (h : IsLogLift P R G d e) (ζ : ℂ) (t : ℝ) (m n : ℤ) :
    G (ζ + m * (2 * Real.pi * I), t + n) =
      G (ζ, t) + (d * m + e * n : ℤ) * (2 * Real.pi * I) := by
  have h₁ := map_add_zsmul_of_map_add (f := G) (v := ((2 * Real.pi * I : ℂ), (0 : ℝ)))
    (c := d * (2 * Real.pi * I)) (fun x => by simpa [Prod.add_def] using h.around x.1 x.2)
    (ζ, t + n) m
  have h₂ := map_add_zsmul_of_map_add (f := G) (v := ((0 : ℂ), (1 : ℝ)))
    (c := e * (2 * Real.pi * I)) (fun x => by simpa [Prod.add_def] using h.along x.1 x.2) (ζ, t) n
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero, zsmul_eq_mul, mul_one] at h₁ h₂
  rw [h₁, h₂]
  push_cast
  ring

/-- A loop along the axis with a logarithm far from it forces the winding along the axis to
vanish. -/
theorem axis_eq_zero (h : IsLogLift P R G d e) {z : ℂ} (hz : R ≤ ‖z‖) (hz0 : z ≠ 0) {g : ℝ → ℂ}
    (hg : Continuous g) (hper : g 1 = g 0) (hexp : ∀ t, exp (g t) = P (z, t)) : e = 0 := by
  obtain ⟨m, hm⟩ := exists_int_sub_eq (f := fun t => G (log z, t))
    (h.continuous.comp (by fun_prop)) hg fun t => by
    rw [h.exp_eq _ _ (by rwa [exp_log hz0]), exp_log hz0, hexp]
  have h1 := h.along (log z) 0
  rw [zero_add, hm, hm, hper, left_eq_add] at h1
  simpa [Real.pi_ne_zero] using h1

end IsLogLift

end NormalSurfaces.SeifertClass
