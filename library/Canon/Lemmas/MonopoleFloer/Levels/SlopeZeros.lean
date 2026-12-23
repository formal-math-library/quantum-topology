/-
The slopes of the levels of Floer complexes for a growing perturbation along a field with zeros.
-/
import Canon.Lemmas.MonopoleFloer.Levels.StationaryValue
import Canon.Lemmas.MonopoleFloer.Levels.Transfer
import Canon.Lemmas.MonopoleFloer.Levels.ZerosValue
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.ZerosSlope

/-!
# The slopes of the levels for a field with zeros

Let the perturbations be `r v - b` for exact forms, where the field `v` may vanish along curves.
The levels of stationary pairs are nearly integrals of the curvature against a primitive of `v`,
which do not depend on `r`, so the levels change slowly with `r`.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.levelAt_eq`: the levels.
* `FurtherProofs.MonopoleKnot.DataPath.exists_slope_le_of_zeros`: their slopes.
-/

open scoped ContDiff
open Set Manifold MeasureTheory MonopoleFloer SeibergWitten.LargeField
open FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- The exterior derivative of a combination of one-forms. -/
theorem frameCurl_smul_sub {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {l ξ : Y → Fin 3 → ℝ}
    (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l) (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ) (t : ℝ)
    (k : Fin 3) (y : Y) : frameCurl he (fun k y => (t • l y - ξ y) k) k y =
      t * frameCurl he (fun k y => l y k) k y - frameCurl he (fun k y => ξ y k) k y := by
  have h (i j : Fin 3) : frameDeriv e i (fun y => (t • l y - ξ y) j) y =
      t * frameDeriv e i (fun y => l y j) y - frameDeriv e i (fun y => ξ y j) y :=
    congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] ℝ => L (e i y))
      ((((contMDiff_pi_space.1 hl j).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul t).sub
        ((contMDiff_pi_space.1 hξ j).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  simp only [frameCurl, h]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
    mul_left_comm _ t, ← Finset.mul_sum]
  ring

/-- The product of the curvature with a combination of forms. -/
theorem integral_smul_sub_dotProduct {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {l ξ F : Y → Fin 3 → ℝ}
    (hl : Continuous l) (hξ : Continuous ξ) (hF : Continuous F) (t : ℝ) :
    ∫ y, (t • l y - ξ y) ⬝ᵥ F y ∂frameVolume e =
      t * ∫ y, l y ⬝ᵥ F y ∂frameVolume e - ∫ y, ξ y ⬝ᵥ F y ∂frameVolume e := by
  rw [← integral_const_mul, ← integral_sub ((integrable_frameVolume he
    (hl.dotProduct hF)).const_mul t) (integrable_frameVolume he (hξ.dotProduct hF))]
  simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul]

theorem continuous_starCurvature_sub {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {a : Y → Fin 3 → ℝ}
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (SeibergWitten.direction he u))
    (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) :
    Continuous fun y => starCurvature he u a y - starCurvature he u 0 y := by
  have h {a : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a) :
      Continuous (starCurvature he u a) := continuous_pi fun k =>
    ((isSmoothFunctionFamily_starCurvature hdir
      (SeibergWitten.LargeField.isSmoothFunctionFamily_const ha) k).contMDiff 0).continuous
  exact (h ha).sub (h contMDiff_const)

namespace DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}

/-- The levels for the perturbations `t v - b`, which have the primitives `t l - ξ`. -/
theorem levelAt_eq {v b l ξ : Y → Fin 3 → ℝ} (hP : ∀ t, P.frame t = P.frame 0)
    (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l) (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ)
    (hdl : ∀ y k, frameCurl (P.isLocalFrameOn 0) (fun k y => l y k) k y = v y k)
    (hdξ : ∀ y k, frameCurl (P.isLocalFrameOn 0) (fun k y => ξ y k) k y = b y k)
    (hform : ∀ t y k, P.form t y k = t * v y k - b y k) (κ c : ℝ → ℝ) (r t : ℝ)
    {x : MonopoleFloer.Field (P.datum 0).Slice} (hx : IsSmoothField x)
    (hD : diracOperator (P.datum 0).isLocalFrameOn (P.datum 0).field x.1 x.2 = 0) (m k : ℤ) :
    let J (l : (P.datum 0).Slice → Fin 3 → ℝ) :=
      1 / 4 * ∫ y, l y ⬝ᵥ (starCurvature (P.datum 0).isLocalFrameOn (P.datum 0).field x.1 y -
        starCurvature (P.datum 0).isLocalFrameOn (P.datum 0).field 0 y)
          ∂frameVolume (P.datum 0).frame
    P.levelAt κ c r x (m - k) t = κ t * (chernSimonsDirac (P.datum 0).isLocalFrameOn
      (P.datum 0).field (x.1, 0) + 2 * Real.pi ^ 2 * m - 2 * Real.pi ^ 2 * k - J ξ + t * J l) +
        c t := by
  obtain ⟨f, he, hf, n, hn, hn0, q, hq, ht⟩ := P
  obtain ⟨e, rfl⟩ : ∃ e, f = fun _ => e := ⟨f 0, funext hP⟩
  obtain rfl : q = fun t y k => t * v y k - b y k :=
    funext fun t => funext fun y => funext fun k => hform t y k
  intro J
  let Q : DataPath Y := ⟨fun _ => e, he, hf, n, hn, hn0, fun t y k => t * v y k - b y k, hq, ht⟩
  have hlt : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y => t • l y - ξ y :=
    ((t • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp hl).sub hξ
  have h1 : Q.transfer r t x = x := transfer_self (P := Q) (t := t)
  have h2 := SliceDatum.value_eq_integral (D := Q.datum t) (c := fun y k => t * v y k - b y k)
    (l := fun y => t • l y - ξ y) (x := x) rfl hlt (fun y k =>
      (frameCurl_smul_sub (he 0) hl hξ t k y).trans
        (congrArg₂ (fun a b => t * a - b) (hdl y k) (hdξ y k))) hx hD (m - k)
  have hdir := SeibergWitten.contMDiff_direction (Q.datum 0).isLocalFrameOn (Q.datum 0).field
    (Q.datum 0).contMDiff_field (Q.datum 0).field_ne_zero
  have h3 := integral_smul_sub_dotProduct (he := (Q.datum 0).isLocalFrameOn) hl.continuous
    hξ.continuous (continuous_starCurvature_sub hdir hx.1) t
  change κ t * (Q.datum t).value (Q.transfer r t x) (m - k) + c t = _
  rw [h1, h2]
  have h4 (a X L : ℝ) : a + 2 * Real.pi ^ 2 * (m - k : ℤ) + 1 / 4 * (t * L - X) =
      a + 2 * Real.pi ^ 2 * m - 2 * Real.pi ^ 2 * k - 1 / 4 * X + t * (1 / 4 * L) := by
    push_cast
    ring
  exact congrArg (fun z => κ t * z + c t)
    ((congrArg (fun z => _ + _ + 1 / 4 * z) h3).trans (h4 _ _ _))

/-- **The slopes of the levels** for a growing perturbation along a field with zeros. -/
theorem exists_slope_le_of_zeros [MeasurableSpace Y] [BorelSpace Y]
    {v b l ξ : Y → Fin 3 → ℝ} (hP : ∀ t, P.frame t = P.frame 0)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l)
    {M c : ℝ} (hc : 0 < c) (hg : ∀ ε > 0, ∃ g : Y → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ ∀ y,
      ‖-l y + fun i => frameDeriv (P.frame 0) i g y‖ ≤ M ∧
        c * √(v y ⬝ᵥ v y) - ε ≤ (-l y + fun i => frameDeriv (P.frame 0) i g y) ⬝ᵥ v y)
    (hvol : ∃ C, ∀ ε > 0, (frameVolume (P.frame 0)).real {y | √(v y ⬝ᵥ v y) ≤ ε} ≤ C * ε ^ 2)
    (hdl : ∀ y k, frameCurl (P.isLocalFrameOn 0) (fun k y => l y k) k y = v y k)
    (hξ : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ ξ)
    (hdξ : ∀ y k, frameCurl (P.isLocalFrameOn 0) (fun k y => ξ y k) k y = b y k)
    (hform : ∀ t y k, P.form t y k = t * v y k - b y k) {S : Set ℤ} (hS : S.Finite) (c₀ : ℝ) :
    ∃ C, ∀ r ≥ C, ∀ x, IsStationary (P.datum r).isLocalFrameOn (P.datum r).field
        (P.datum r).perturbation x → ∀ T ∈ symmOps _, ‖T - (P.datum r).zeroPart x‖ ≤ 1 →
      ∀ m, (P.datum r).HasFlow T m → ∀ k ∈ S,
        let w := P.levelAt (fun r => (Real.pi * r)⁻¹) (fun _ => c₀) r x (m - k)
        |w r| ≤ C * r ∧ |deriv w r| ≤ C * (max (w r) 0 + 1) / r ^ (49 / 48 : ℝ) := by
  borelize Y
  have hw := P.levelAt_eq hP hl hξ hdl hdξ hform (fun r => (Real.pi * r)⁻¹) fun _ => c₀
  obtain ⟨N, hN⟩ := (hS.image fun k : ℤ => 2 * Real.pi ^ 2 * |(k : ℝ)|).bddAbove
  have hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b := by
    refine (contMDiff_slice P.contMDiff_form 0).neg.congr fun y => funext fun k => ?_
    simp [hform]
  have hq' (r : ℝ) : (P.datum r).perturbation = SeibergWitten.LargeField.perturbation v b r :=
    funext fun _ => Prod.ext (funext fun y => funext fun k => hform r y k) rfl
  obtain ⟨C₁, hC₁, h1⟩ := P.exists_abs_chernSimonsDirac_add_le_of_zeros (M := {0})
    isCompact_singleton (v := fun _ => v) (b := fun _ => b) (isSmoothFunctionFamily_const hv)
    (isSmoothFunctionFamily_const hb) (by simpa using hvol)
  replace h1 := fun r hr => h1 0 rfl r hr P r (hP r) rfl
  obtain ⟨C, hC⟩ := SeibergWitten.FlowAsymptotics.exists_slope_le (M := Y)
    (SeibergWitten.contMDiff_direction (P.isLocalFrameOn 0) (P.datum 0).field
      (P.datum 0).contMDiff_field (P.datum 0).field_ne_zero)
    (fun y => SeibergWitten.dotProduct_direction_self (P.isLocalFrameOn 0) (P.datum 0).field
      ((P.datum 0).field_ne_zero y)) hv hb hl hξ.continuous hc hg hvol hC₁.le (abs_nonneg N) c₀
  obtain ⟨f, he, hf, n, hn, hn0, q, hq, ht⟩ := P
  obtain ⟨e, rfl⟩ : ∃ e, f = fun _ => e := ⟨f 0, funext hP⟩
  refine ⟨max 1 (max C C₁), fun r hr x hx T hT hTZ m hm k hk => ?_⟩
  have hr1 : 1 ≤ r := (le_max_left _ _).trans hr
  have hrC : C ≤ r := (le_max_left _ _).trans ((le_max_right _ _).trans hr)
  have hrC₁ : C₁ ≤ r := (le_max_right _ _).trans ((le_max_right _ _).trans hr)
  have hx' := isPath_of_isStationary (by linarith) (hq' r ▸ hx)
  have h2 := h1 r hrC₁ x hx.smooth hx' T hT hTZ m hm
  have h3 : |2 * Real.pi ^ 2 * (k : ℝ)| ≤ |N| := by
    rw [abs_mul, abs_of_pos (by positivity)]
    exact (hN ⟨k, hk, rfl⟩).trans (le_abs_self N)
  have h4 := funext fun t => hw r t hx.smooth (funext fun y =>
    (add_zero _).symm.trans (congrFun (congrArg Prod.snd hx.gradient_eq_zero) y)) m k
  rw [h4]
  exact hC _ ((le_max_left _ _).trans (le_max_right 1 (max C C₁))) r hrC hr1 _ hx' _ _ h2 h3

end DataPath

end FurtherProofs.MonopoleKnot
