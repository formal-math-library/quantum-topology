/-
Replacing a periodic map of the strip inside finitely many short windows.
-/
import Canon.Lemmas.Skein.StripSurgery

/-!
# Maps of the strip filled in on windows

Let `f` be a map of the strip of period `1` and let finitely many windows
`τ ↦ coord (s j) (c j) τ`, `|coord| < r`, along it be pairwise disjoint.  The map
`Skein.KCF.windowFill` is `F j` on the window `j`, in the window coordinate, and `f` off the
windows.  Where the maps `F j` agree with `f` near the ends of the windows, it depends smoothly
on the strip variables and on further parameters.

## Main definitions and results

* `Skein.KCF.windowFill`, its values and its period.
* `Skein.KCF.contMDiff_windowFill`: smoothness.
* `Skein.KCF.injective_mfderiv_windowFill_of_lt`: immersion inside a window.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open Skein.StripSurgery (coord gap round_eq_of_abs_sub_lt eventually_round_eq abs_coord mul_coord
  coord_add_one coord_apply)

noncomputable section

namespace Skein.KCF

variable {J : Type*} {M : Type*}

open Classical in
/-- The map `f` of the strip with the maps `F j` in the window coordinates inserted on the
windows `|coord (s j) (c j) τ| < r`. -/
def windowFill (s c : J → ℝ) (r : ℝ) (F : J → ℝ × ℝ → M) (f : ℝ × ℝ → M) (p : ℝ × ℝ) : M :=
  if h : ∃ j, |coord (s j) (c j) p.1| < r then F h.choose (coord (s h.choose) (c h.choose) p.1, p.2)
  else f p

variable {s c : J → ℝ} {r : ℝ}

/-- Inside a window the filled map is the inserted map. -/
theorem windowFill_of_lt {F : J → ℝ × ℝ → M} {f : ℝ × ℝ → M}
    (hdisj : ∀ j j' τ, |coord (s j) (c j) τ| < r → |coord (s j') (c j') τ| < r → j = j')
    {j : J} {τ : ℝ} (h : |coord (s j) (c j) τ| < r) (t : ℝ) :
    windowFill s c r F f (τ, t) = F j (coord (s j) (c j) τ, t) := by
  have hex : ∃ j, |coord (s j) (c j) τ| < r := ⟨j, h⟩
  rw [windowFill, dif_pos hex]
  rw [hdisj _ _ _ hex.choose_spec h]

/-- Off the windows the filled map is the given map. -/
theorem windowFill_of_forall_le {F : J → ℝ × ℝ → M} {f : ℝ × ℝ → M} {τ : ℝ}
    (h : ∀ j, r ≤ |coord (s j) (c j) τ|) (t : ℝ) : windowFill s c r F f (τ, t) = f (τ, t) := by
  rw [windowFill, dif_neg]
  rintro ⟨j, hj⟩
  exact absurd hj (not_lt.2 (h j))

/-- The filled map of a periodic map is periodic. -/
theorem windowFill_add_one {F : J → ℝ × ℝ → M} {f : ℝ × ℝ → M}
    (hdisj : ∀ j j' τ, |coord (s j) (c j) τ| < r → |coord (s j') (c j') τ| < r → j = j')
    (hper : ∀ τ t, f (τ + 1, t) = f (τ, t)) (τ t : ℝ) :
    windowFill s c r F f (τ + 1, t) = windowFill s c r F f (τ, t) := by
  by_cases h : ∃ j, |coord (s j) (c j) τ| < r
  · obtain ⟨j, hj⟩ := h
    have hj' : |coord (s j) (c j) (τ + 1)| < r := by rwa [coord_add_one]
    rw [windowFill_of_lt hdisj hj, windowFill_of_lt hdisj hj', coord_add_one]
  · push Not at h
    rw [windowFill_of_forall_le h,
      windowFill_of_forall_le (fun j => by rw [coord_add_one]; exact h j), hper]

/-- At a parameter of a window the window coordinate is, nearby, an affine function. -/
theorem eventually_coord_eq_affine {s₀ c₀ τ₀ : ℝ} (hc : c₀ ≠ 0)
    (h : |coord s₀ c₀ τ₀| * |c₀| < 1 / 2) :
    ∀ᶠ τ in 𝓝 τ₀, coord s₀ c₀ τ = (τ - (s₀ + round (τ₀ - s₀))) / c₀ := by
  rw [abs_coord, div_mul_cancel₀ _ (abs_ne_zero.2 hc)] at h
  have hev : ∀ᶠ x in 𝓝 (τ₀ - s₀), round x = round (τ₀ - s₀) := eventually_round_eq h
  have hcont : ContinuousAt (fun τ : ℝ => τ - s₀) τ₀ := by fun_prop
  filter_upwards [hcont.eventually hev] with τ hτ
  rw [coord, hτ, sub_sub]

/-- The size of the window coordinate is continuous. -/
theorem continuous_abs_coord' (s₀ c₀ : ℝ) : Continuous fun τ : ℝ => |coord s₀ c₀ τ| := by
  simp only [abs_coord]
  exact (StripSurgery.continuous_gap.comp (by fun_prop)).div_const _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The filled map is smooth.**  The inserted maps are smooth inside the windows, the given
map is smooth and periodic, and they agree near the ends of the windows. -/
theorem contMDiff_windowFill [Finite J] {F : J → V × ℝ × ℝ → M} {f : V × ℝ × ℝ → M} {r' : ℝ}
    (hr : r' < r) (hc : ∀ j, c j ≠ 0) (hsmall : ∀ j, r * |c j| < 1 / 2)
    (hdisj : ∀ j j' τ, |coord (s j) (c j) τ| < r → |coord (s j') (c j') τ| < r → j = j')
    (hF : ∀ j x, |x.2.1| < r → ContMDiffAt 𝓘(ℝ, V × ℝ × ℝ) I ∞ (F j) x)
    (hf : ContMDiff 𝓘(ℝ, V × ℝ × ℝ) I ∞ f) (hper : ∀ a τ t, f (a, τ + 1, t) = f (a, τ, t))
    (hagree : ∀ j a x t, r' < |x| → |x| < r → F j (a, x, t) = f (a, s j + c j * x, t)) :
    ContMDiff 𝓘(ℝ, V × ℝ × ℝ) I ∞ fun x : V × ℝ × ℝ =>
      windowFill s c r (fun j q => F j (x.1, q)) (fun q => f (x.1, q)) x.2 := by
  rintro ⟨a₀, τ₀, t₀⟩
  by_cases h : ∃ j, |coord (s j) (c j) τ₀| < r
  · obtain ⟨j, hj⟩ := h
    have hjc : |coord (s j) (c j) τ₀| * |c j| < 1 / 2 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hj.le (abs_nonneg _)) (hsmall j)
    have hev1 : ∀ᶠ τ in 𝓝 τ₀,
        coord (s j) (c j) τ = (τ - (s j + round (τ₀ - s j))) / c j :=
      eventually_coord_eq_affine (hc j) hjc
    have hev2 : ∀ᶠ τ in 𝓝 τ₀, |coord (s j) (c j) τ| < r :=
      (continuous_abs_coord' _ _).continuousAt.eventually (eventually_lt_nhds hj)
    have hsnd : Tendsto (fun x : V × ℝ × ℝ => x.2.1) (𝓝 (a₀, τ₀, t₀)) (𝓝 τ₀) :=
      (continuous_fst.comp continuous_snd).tendsto _
    have hlin : ContDiff ℝ ∞ fun x : V × ℝ × ℝ =>
        ((x.1, (x.2.1 - (s j + round (τ₀ - s j))) / c j, x.2.2) : V × ℝ × ℝ) :=
      contDiff_fst.prodMk ((((contDiff_fst.comp contDiff_snd).sub contDiff_const).div_const _).prodMk
        (contDiff_snd.comp contDiff_snd))
    have hFat : ContMDiffAt 𝓘(ℝ, V × ℝ × ℝ) I ∞ (fun x : V × ℝ × ℝ =>
        F j (x.1, (x.2.1 - (s j + round (τ₀ - s j))) / c j, x.2.2)) (a₀, τ₀, t₀) := by
      refine ContMDiffAt.comp (a₀, τ₀, t₀) (hF j _ ?_) hlin.contMDiff.contMDiffAt
      show |(τ₀ - (s j + round (τ₀ - s j))) / c j| < r
      rw [← hev1.self_of_nhds]
      exact hj
    refine hFat.congr_of_eventuallyEq ?_
    filter_upwards [hsnd.eventually hev1, hsnd.eventually hev2] with x hx1 hx2
    obtain ⟨a, τ, t⟩ := x
    rw [windowFill_of_lt hdisj hx2, hx1]
  · push Not at h
    have hev : ∀ᶠ τ in 𝓝 τ₀, ∀ j, r' < |coord (s j) (c j) τ| :=
      eventually_all.2 fun j => (continuous_abs_coord' _ _).continuousAt.eventually
        (eventually_gt_nhds (hr.trans_le (h j)))
    have hsnd : Tendsto (fun x : V × ℝ × ℝ => x.2.1) (𝓝 (a₀, τ₀, t₀)) (𝓝 τ₀) :=
      (continuous_fst.comp continuous_snd).tendsto _
    refine hf.contMDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hsnd.eventually hev] with x hx
    obtain ⟨a, τ, t⟩ := x
    by_cases h' : ∃ j, |coord (s j) (c j) τ| < r
    · obtain ⟨j, hj⟩ := h'
      rw [windowFill_of_lt hdisj hj, hagree j a _ t (hx j) hj]
      have hper' : Function.Periodic (fun τ' : ℝ => f (a, τ', t)) 1 := fun τ' => hper a τ' t
      have := (hper'.int_mul (round (τ - s j))) (s j + c j * coord (s j) (c j) τ)
      rw [mul_one, mul_coord (hc j)] at this
      exact this.symm
    · push Not at h'
      rw [windowFill_of_forall_le h']

/-- Inside a window the filled map is immersed where the inserted map is. -/
theorem injective_mfderiv_windowFill_of_lt {F : J → ℝ × ℝ → M} {f : ℝ × ℝ → M} {j : J}
    (hc : c j ≠ 0) (hsmall : r * |c j| < 1 / 2)
    (hdisj : ∀ j j' τ, |coord (s j) (c j) τ| < r → |coord (s j') (c j') τ| < r → j = j')
    {τ t : ℝ} (hj : |coord (s j) (c j) τ| < r)
    (hF : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (F j) (coord (s j) (c j) τ, t))
    (hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (F j) (coord (s j) (c j) τ, t))) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (windowFill s c r F f) (τ, t)) := by
  have hjc : |coord (s j) (c j) τ| * |c j| < 1 / 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hj.le (abs_nonneg _)) hsmall
  have hev1 := eventually_coord_eq_affine hc hjc
  have hev2 : ∀ᶠ τ' in 𝓝 τ, |coord (s j) (c j) τ'| < r :=
    (continuous_abs_coord' _ _).continuousAt.eventually (eventually_lt_nhds hj)
  set a : ℝ := s j + round (τ - s j) with ha
  set A : ℝ × ℝ → ℝ × ℝ := fun q => ((q.1 - a) / c j, q.2) with hA
  have heq : windowFill s c r F f =ᶠ[𝓝 (τ, t)] fun q => F j (A q) := by
    have hfst : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (𝓝 (τ, t)) (𝓝 τ) := continuous_fst.tendsto _
    filter_upwards [hfst.eventually hev1, hfst.eventually hev2] with q hq1 hq2
    show windowFill s c r F f (q.1, q.2) = _
    rw [windowFill_of_lt hdisj hq2, hq1]
  rw [heq.mfderiv_eq]
  have hA0 : A (τ, t) = (coord (s j) (c j) τ, t) := by
    show ((τ - a) / c j, t) = _
    rw [hev1.self_of_nhds]
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    ((c j)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) with hL
  have hAd : HasFDerivAt A L (τ, t) := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => (q.1 - a) / c j)
        ((c j)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ) (τ, t) := by
      have := ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (τ, t))).sub_const a).const_mul
        (c j)⁻¹
      simpa [div_eq_inv_mul] using this
    exact h1.prodMk hasFDerivAt_snd
  have hLinj : Function.Injective L := by
    intro x y hxy
    have h1 := congrArg Prod.fst hxy
    have h2 := congrArg Prod.snd hxy
    simp only [hL, ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] at h1 h2
    exact Prod.ext (mul_left_cancel₀ (inv_ne_zero hc) h1) h2
  have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => F j (A q)) (τ, t) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (F j) (A (τ, t))).comp (fderiv ℝ A (τ, t)) := by
    have := mfderiv_comp (τ, t) (hA0 ▸ hF : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I (F j) (A (τ, t)))
      hAd.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv] at this
    exact this
  rw [hcomp]
  refine (hA0 ▸ hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (F j) (A (τ, t)))).comp ?_
  show Injective ⇑(fderiv ℝ A (τ, t))
  rw [hAd.fderiv]
  exact hLinj

end Skein.KCF
