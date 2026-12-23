import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.Basic
import Canon.Lemmas.Covering.PuncturedPlane

/-!
# Metric neighbourhoods of a point, of a cone and of the unit circle

The open `ε`-neighbourhoods of a point of a normed space are balls, and any two of them are
diffeomorphic.  More generally the open `ε`-neighbourhoods of a cone, a set stable under the
homotheties of positive ratio, are diffeomorphic to each other; those of the two coordinate axes
of the complex plane and of its non-negative real half-line are computed.  The open
`ε`-neighbourhood of the unit circle of the complex plane is an annulus for `0 < ε < 1`, a
punctured disc for `ε = 1` and a disc for `ε > 1`; the neighbourhoods with `0 < ε ≤ 1` are
diffeomorphic to each other, and none of them is homeomorphic to one with `ε > 1`.

## Main results

* `Manifold.nonempty_diffeomorph_opens_of_contDiffOn`: open subsets of a normed space are
  diffeomorphic when two smooth maps restrict to mutually inverse bijections between them.
* `Manifold.nonempty_diffeomorph_thickening_singleton`: the neighbourhoods of a point.
* `Manifold.nonempty_diffeomorph_thickening_of_smul_mem`: the neighbourhoods of a cone.
* `Complex.thickening_axes`, `Complex.thickening_ray`: the neighbourhoods of the two coordinate
  axes and of the non-negative real half-line.
* `Complex.thickening_sphere_zero_one`: the neighbourhoods of the unit circle.
* `Complex.nonempty_diffeomorph_thickening_sphere`: those with `0 < ε ≤ 1` are diffeomorphic.
* `Complex.not_nonempty_homeomorph_thickening_sphere`: an annulus is not a disc.
-/

open scoped Manifold ContDiff
open Set Metric TopologicalSpace

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two open subsets of a normed space are diffeomorphic as soon as two maps of the ambient
space are smooth on them and restrict to mutually inverse bijections between them. -/
theorem nonempty_diffeomorph_opens_of_contDiffOn {U V : Opens E} {f g : E → E}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g V) (hfU : MapsTo f U V)
    (hgV : MapsTo g V U) (hgf : ∀ x ∈ U, g (f x) = x) (hfg : ∀ y ∈ V, f (g y) = y) :
    Nonempty (U ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ V) := by
  have key : ∀ {U V : Opens E} {f : E → E} (_ : ContDiffOn ℝ ∞ f U) (hfU : MapsTo f U V),
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (fun x : U => (⟨f x, hfU x.2⟩ : V)) := by
    intro U V f hf hfU
    rw [← ContMDiff.subtypeVal_comp_iff]
    have h1 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f U := contMDiffOn_iff_contDiffOn.2 hf
    exact h1.comp_contMDiff contMDiff_subtype_val (fun x => x.2)
  exact ⟨{ toFun := fun x => ⟨f x, hfU x.2⟩
           invFun := fun y => ⟨g y, hgV y.2⟩
           left_inv := fun x => Subtype.ext (hgf x x.2)
           right_inv := fun y => Subtype.ext (hfg y y.2)
           contMDiff_toFun := key hf hfU
           contMDiff_invFun := key hg hgV }⟩

/-- The open metric neighbourhoods of a point of a normed space, of any two positive radii, are
diffeomorphic: rescale about the point. -/
theorem nonempty_diffeomorph_thickening_singleton (c : E) {ε ε' : ℝ} (hε : 0 < ε)
    (hε' : 0 < ε') :
    Nonempty ((⟨thickening ε {c}, isOpen_thickening⟩ : Opens E) ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯
      (⟨thickening ε' {c}, isOpen_thickening⟩ : Opens E)) := by
  have key : ∀ {r r' : ℝ}, 0 < r → 0 < r' →
      MapsTo (fun x : E => c + (r' / r) • (x - c)) (thickening r {c}) (thickening r' {c}) := by
    intro r r' hr hr' x hx
    rw [thickening_singleton, mem_ball, dist_eq_norm] at hx ⊢
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr' hr),
      div_mul_eq_mul_div, div_lt_iff₀ hr]
    exact mul_lt_mul_of_pos_left hx hr'
  have inv : ∀ {r r' : ℝ}, 0 < r → 0 < r' → ∀ x : E,
      c + (r / r') • ((c + (r' / r) • (x - c)) - c) = x := by
    intro r r' hr hr' x
    rw [add_sub_cancel_left, smul_smul, div_mul_div_cancel₀ hr'.ne', div_self hr.ne', one_smul,
      add_sub_cancel]
  refine nonempty_diffeomorph_opens_of_contDiffOn
    (f := fun x : E => c + (ε' / ε) • (x - c)) (g := fun x : E => c + (ε / ε') • (x - c))
    ?_ ?_ (key hε hε') (key hε' hε) (fun x _ => inv hε hε' x) (fun x _ => inv hε' hε x)
  · fun_prop
  · fun_prop

/-- The open metric neighbourhoods of a cone of a normed space, a set stable under the
homotheties of positive ratio about the origin, are diffeomorphic to each other for any two
positive radii: rescale about the origin. -/
theorem nonempty_diffeomorph_thickening_of_smul_mem {Γ : Set E}
    (hΓ : ∀ c : ℝ, 0 < c → ∀ x ∈ Γ, c • x ∈ Γ) {ε ε' : ℝ} (hε : 0 < ε) (hε' : 0 < ε') :
    Nonempty ((⟨thickening ε Γ, isOpen_thickening⟩ : Opens E) ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯
      (⟨thickening ε' Γ, isOpen_thickening⟩ : Opens E)) := by
  have key : ∀ {r r' : ℝ}, 0 < r → 0 < r' →
      MapsTo (fun x : E => (r' / r) • x) (thickening r Γ) (thickening r' Γ) := by
    intro r r' hr hr' x hx
    rw [mem_thickening_iff] at hx ⊢
    obtain ⟨y, hy, hxy⟩ := hx
    refine ⟨(r' / r) • y, hΓ _ (div_pos hr' hr) y hy, ?_⟩
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (div_pos hr' hr), div_mul_eq_mul_div,
      div_lt_iff₀ hr]
    exact mul_lt_mul_of_pos_left hxy hr'
  have inv : ∀ {r r' : ℝ}, 0 < r → 0 < r' → ∀ x : E, (r / r') • (r' / r) • x = x := by
    intro r r' hr hr' x
    rw [smul_smul, div_mul_div_cancel₀ hr'.ne', div_self hr.ne', one_smul]
  refine nonempty_diffeomorph_opens_of_contDiffOn
    (f := fun x : E => (ε' / ε) • x) (g := fun x : E => (ε / ε') • x)
    ?_ ?_ (key hε hε') (key hε' hε) (fun x _ => inv hε hε' x) (fun x _ => inv hε' hε x)
  · fun_prop
  · fun_prop

end Manifold

namespace Complex

/-- The open `ε`-neighbourhood of the unit circle of the complex plane is the set of points
whose modulus differs from `1` by less than `ε`. -/
theorem thickening_sphere_zero_one (ε : ℝ) :
    thickening ε (sphere (0 : ℂ) 1) = {z : ℂ | |‖z‖ - 1| < ε} := by
  ext z
  rw [mem_thickening_iff]
  constructor
  · rintro ⟨y, hy, hzy⟩
    have hy1 : ‖y‖ = 1 := by simpa using hy
    calc |‖z‖ - 1| = |‖z‖ - ‖y‖| := by rw [hy1]
      _ ≤ ‖z - y‖ := abs_norm_sub_norm_le z y
      _ = dist z y := (dist_eq_norm z y).symm
      _ < ε := hzy
  · intro h
    have h' : |‖z‖ - 1| < ε := h
    by_cases hz : z = 0
    · subst hz
      refine ⟨1, by simp, ?_⟩
      simpa using h'
    · have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
      refine ⟨(‖z‖⁻¹ : ℝ) • z, by simp [hn.ne'], ?_⟩
      rw [dist_eq_norm]
      have h1 : z - (‖z‖⁻¹ : ℝ) • z = ((1 - ‖z‖⁻¹ : ℝ)) • z := by rw [sub_smul, one_smul]
      have h2 : |1 - ‖z‖⁻¹| * ‖z‖ = |‖z‖ - 1| := by
        rw [← abs_of_pos hn, ← abs_mul, abs_of_pos hn]
        congr 1
        field_simp
      rw [h1, norm_smul, Real.norm_eq_abs, h2]
      exact h'

/-- For `ε > 1` the open `ε`-neighbourhood of the unit circle is the open disc of radius
`1 + ε`. -/
theorem thickening_sphere_zero_one_of_one_lt {ε : ℝ} (hε : 1 < ε) :
    thickening ε (sphere (0 : ℂ) 1) = ball (0 : ℂ) (1 + ε) := by
  rw [thickening_sphere_zero_one]
  ext z
  rw [mem_ball_zero_iff]
  show |‖z‖ - 1| < ε ↔ _
  rw [abs_lt]
  constructor
  · intro h
    linarith [h.2]
  · intro h
    exact ⟨by linarith [norm_nonneg z], by linarith⟩

/-- The open `1`-neighbourhood of the unit circle is the punctured open disc of radius `2`. -/
theorem thickening_one_sphere_zero_one :
    thickening 1 (sphere (0 : ℂ) 1) = ball (0 : ℂ) 2 \ {0} := by
  rw [thickening_sphere_zero_one]
  ext z
  rw [mem_sdiff, mem_ball_zero_iff, mem_singleton_iff]
  show |‖z‖ - 1| < 1 ↔ _
  rw [abs_lt]
  constructor
  · intro h
    exact ⟨by linarith [h.2], fun h0 => by simp [h0] at h⟩
  · intro h
    exact ⟨by linarith [norm_pos_iff.2 h.2], by linarith [h.1]⟩

/-- For `0 < ε ≤ 1` the open `ε`-neighbourhood of the unit circle misses the origin. -/
theorem ne_zero_of_mem_thickening_sphere {ε : ℝ} (hε : ε ≤ 1) {z : ℂ}
    (hz : z ∈ thickening ε (sphere (0 : ℂ) 1)) : z ≠ 0 := by
  intro h0
  rw [thickening_sphere_zero_one] at hz
  have hz' : |‖z‖ - 1| < ε := hz
  rw [h0] at hz'
  simp at hz'
  linarith

/-- The radial map `z ↦ (1 + c (|z| - 1)) z / |z|` of the punctured plane multiplies the signed
distance to the unit circle by `c`, as long as the new distance from the origin is not
negative. -/
theorem norm_radial_smul {c : ℝ} {z : ℂ} (hz : z ≠ 0) (h : 0 ≤ 1 + c * (‖z‖ - 1)) :
    ‖((1 + c * (‖z‖ - 1)) / ‖z‖ : ℝ) • z‖ = 1 + c * (‖z‖ - 1) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg h hn.le), div_mul_cancel₀ _ hn.ne']

/-- The radial map `z ↦ (1 + c (|z| - 1)) z / |z|` is smooth on the punctured plane. -/
theorem contDiffOn_radial_smul (c : ℝ) :
    ContDiffOn ℝ ∞ (fun z : ℂ => ((1 + c * (‖z‖ - 1)) / ‖z‖ : ℝ) • z) {0}ᶜ := by
  intro z hz
  have hz0 : z ≠ 0 := hz
  have hnorm : ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖) z := contDiffAt_norm (E := ℂ) ℝ hz0
  have hnum : ContDiffAt ℝ ∞ (fun z : ℂ => 1 + c * (‖z‖ - 1)) z :=
    contDiffAt_const.add (contDiffAt_const.mul (hnorm.sub contDiffAt_const))
  exact ((hnum.div hnorm (norm_ne_zero_iff.2 hz0)).smul contDiffAt_id).contDiffWithinAt

/-- The open `ε`-neighbourhoods of the unit circle of the complex plane with `0 < ε ≤ 1` are
diffeomorphic to each other: a radial map rescales the distance to the circle. -/
theorem nonempty_diffeomorph_thickening_sphere {ε ε' : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1)
    (hε' : ε' ∈ Ioc (0 : ℝ) 1) :
    Nonempty ((⟨thickening ε (sphere (0 : ℂ) 1), isOpen_thickening⟩ : Opens ℂ)
      ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯
      (⟨thickening ε' (sphere (0 : ℂ) 1), isOpen_thickening⟩ : Opens ℂ)) := by
  have key : ∀ {r r' : ℝ}, r ∈ Ioc (0 : ℝ) 1 → r' ∈ Ioc (0 : ℝ) 1 →
      ∀ z ∈ thickening r (sphere (0 : ℂ) 1),
        ‖((1 + r' / r * (‖z‖ - 1)) / ‖z‖ : ℝ) • z‖ = 1 + r' / r * (‖z‖ - 1) ∧
          |r' / r * (‖z‖ - 1)| < r' := by
    intro r r' hr hr' z hz
    have hz0 := ne_zero_of_mem_thickening_sphere hr.2 hz
    rw [thickening_sphere_zero_one] at hz
    have hz' : |‖z‖ - 1| < r := hz
    have h1 : |r' / r * (‖z‖ - 1)| < r' := by
      rw [abs_mul, abs_of_pos (div_pos hr'.1 hr.1), div_mul_eq_mul_div, div_lt_iff₀ hr.1]
      exact mul_lt_mul_of_pos_left hz' hr'.1
    refine ⟨norm_radial_smul hz0 ?_, h1⟩
    linarith [(abs_lt.1 h1).1, hr'.2]
  have maps : ∀ {r r' : ℝ}, r ∈ Ioc (0 : ℝ) 1 → r' ∈ Ioc (0 : ℝ) 1 →
      MapsTo (fun z : ℂ => ((1 + r' / r * (‖z‖ - 1)) / ‖z‖ : ℝ) • z)
        (thickening r (sphere (0 : ℂ) 1)) (thickening r' (sphere (0 : ℂ) 1)) := by
    intro r r' hr hr' z hz
    obtain ⟨h1, h2⟩ := key hr hr' z hz
    rw [thickening_sphere_zero_one]
    show |‖((1 + r' / r * (‖z‖ - 1)) / ‖z‖ : ℝ) • z‖ - 1| < r'
    rw [h1, add_sub_cancel_left]
    exact h2
  have inv : ∀ {r r' : ℝ}, r ∈ Ioc (0 : ℝ) 1 → r' ∈ Ioc (0 : ℝ) 1 →
      ∀ z ∈ thickening r (sphere (0 : ℂ) 1),
        ((1 + r / r' * (‖((1 + r' / r * (‖z‖ - 1)) / ‖z‖ : ℝ) • z‖ - 1)) /
          ‖((1 + r' / r * (‖z‖ - 1)) / ‖z‖ : ℝ) • z‖ : ℝ) •
            ((1 + r' / r * (‖z‖ - 1)) / ‖z‖ : ℝ) • z = z := by
    intro r r' hr hr' z hz
    obtain ⟨h1, h2⟩ := key hr hr' z hz
    have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 (ne_zero_of_mem_thickening_sphere hr.2 hz)
    have hpos : 0 < 1 + r' / r * (‖z‖ - 1) := by linarith [(abs_lt.1 h2).1, hr'.2]
    have h3 : r / r' * (r' / r * (‖z‖ - 1)) = ‖z‖ - 1 := by
      rw [← mul_assoc, div_mul_div_cancel₀ hr'.1.ne', div_self hr.1.ne', one_mul]
    rw [h1, smul_smul, add_sub_cancel_left, h3, add_sub_cancel, div_mul_div_cancel₀ hpos.ne',
      div_self hn, one_smul]
  exact Manifold.nonempty_diffeomorph_opens_of_contDiffOn
    (f := fun z : ℂ => ((1 + ε' / ε * (‖z‖ - 1)) / ‖z‖ : ℝ) • z)
    (g := fun z : ℂ => ((1 + ε / ε' * (‖z‖ - 1)) / ‖z‖ : ℝ) • z)
    ((contDiffOn_radial_smul _).mono fun _ hz => ne_zero_of_mem_thickening_sphere hε.2 hz)
    ((contDiffOn_radial_smul _).mono fun _ hz => ne_zero_of_mem_thickening_sphere hε'.2 hz)
    (maps hε hε') (maps hε' hε) (inv hε hε') (inv hε' hε)

/-- The open `ε`-neighbourhood of the unit circle of the complex plane with `0 < ε ≤ 1` is not
simply connected: the exponential restricts to a covering of it by a vertical strip, and this
covering is not injective. -/
theorem not_simplyConnectedSpace_thickening_sphere {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    ¬ SimplyConnectedSpace (thickening ε (sphere (0 : ℂ) 1)) := by
  intro h
  have hmem : ∀ w : ℂ, w ∈ exp ⁻¹' thickening ε (sphere (0 : ℂ) 1) ↔
      |Real.exp w.re - 1| < ε := by
    intro w
    rw [mem_preimage, thickening_sphere_zero_one]
    show |‖exp w‖ - 1| < ε ↔ _
    rw [norm_exp]
  have hcov : IsCoveringMap ((thickening ε (sphere (0 : ℂ) 1)).restrictPreimage exp) :=
    (isCoveringMapOn_exp.mono fun _ hz =>
      ne_zero_of_mem_thickening_sphere hε.2 hz).isCoveringMap_restrictPreimage
  have hconv : Convex ℝ (exp ⁻¹' thickening ε (sphere (0 : ℂ) 1)) := by
    have hJ : Convex ℝ {x : ℝ | |Real.exp x - 1| < ε} := by
      refine Set.OrdConnected.convex ⟨fun x hx y hy t ht => ?_⟩
      have hx' : |Real.exp x - 1| < ε := hx
      have hy' : |Real.exp y - 1| < ε := hy
      show |Real.exp t - 1| < ε
      rw [abs_lt] at hx' hy' ⊢
      have h1 := Real.exp_le_exp.2 ht.1
      have h2 := Real.exp_le_exp.2 ht.2
      exact ⟨by linarith, by linarith⟩
    have hpre : exp ⁻¹' thickening ε (sphere (0 : ℂ) 1) =
        reLm ⁻¹' {x : ℝ | |Real.exp x - 1| < ε} := by
      ext w
      rw [hmem]
      rfl
    rw [hpre]
    exact hJ.linear_preimage reLm
  have h0 : (0 : ℂ) ∈ exp ⁻¹' thickening ε (sphere (0 : ℂ) 1) := by
    rw [hmem]
    simpa using hε.1
  have h1 : (2 * Real.pi * I : ℂ) ∈ exp ⁻¹' thickening ε (sphere (0 : ℂ) 1) := by
    rw [hmem]
    simpa using hε.1
  have : PathConnectedSpace (exp ⁻¹' thickening ε (sphere (0 : ℂ) 1)) :=
    isPathConnected_iff_pathConnectedSpace.1 (hconv.isPathConnected ⟨0, h0⟩)
  have hinj := hcov.injective_of_simplyConnectedSpace
  have h01 : (⟨0, h0⟩ : exp ⁻¹' thickening ε (sphere (0 : ℂ) 1)) = ⟨2 * Real.pi * I, h1⟩ :=
    hinj (Subtype.ext (by simp [exp_two_pi_mul_I]))
  have hre := congrArg (fun w : exp ⁻¹' thickening ε (sphere (0 : ℂ) 1) => (w : ℂ).im) h01
  simp at hre

/-- An open `ε`-neighbourhood of the unit circle with `0 < ε ≤ 1`, which is an annulus, is not
homeomorphic to one with `ε > 1`, which is a disc. -/
theorem not_nonempty_homeomorph_thickening_sphere {ε ε' : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1)
    (hε' : 1 < ε') :
    ¬ Nonempty (thickening ε (sphere (0 : ℂ) 1) ≃ₜ thickening ε' (sphere (0 : ℂ) 1)) := by
  rintro ⟨e⟩
  rw [thickening_sphere_zero_one_of_one_lt hε'] at e
  have : ContractibleSpace (ball (0 : ℂ) (1 + ε')) :=
    (convex_ball (0 : ℂ) (1 + ε')).contractibleSpace ⟨0, mem_ball_self (by linarith)⟩
  exact not_simplyConnectedSpace_thickening_sphere hε e.toHomotopyEquiv.simplyConnectedSpace

/-- The open `ε`-neighbourhood of the union of the two coordinate axes of the complex plane is
the cross of the points whose real or imaginary part is less than `ε` in absolute value. -/
theorem thickening_axes (ε : ℝ) :
    thickening ε {z : ℂ | z.re = 0 ∨ z.im = 0} = {z : ℂ | |z.re| < ε ∨ |z.im| < ε} := by
  ext z
  rw [mem_thickening_iff]
  constructor
  · rintro ⟨w, hw | hw, hzw⟩
    · refine Or.inl (lt_of_le_of_lt ?_ hzw)
      rw [dist_eq_norm]
      have h := abs_re_le_norm (z - w)
      rwa [sub_re, hw, sub_zero] at h
    · refine Or.inr (lt_of_le_of_lt ?_ hzw)
      rw [dist_eq_norm]
      have h := abs_im_le_norm (z - w)
      rwa [sub_im, hw, sub_zero] at h
  · rintro (h | h)
    · refine ⟨⟨0, z.im⟩, Or.inl rfl, ?_⟩
      have h1 : z - ⟨0, z.im⟩ = (z.re : ℂ) := Complex.ext (by simp) (by simp)
      rw [dist_eq_norm, h1, norm_real, Real.norm_eq_abs]
      exact h
    · refine ⟨(z.re : ℂ), Or.inr (ofReal_im _), ?_⟩
      have h1 : z - (z.re : ℂ) = (z.im : ℂ) * I := Complex.ext (by simp) (by simp)
      rw [dist_eq_norm, h1, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
      exact h

/-- The open `ε`-neighbourhood of the non-negative real half-line of the complex plane is a
half-strip with a round end: the points with non-negative real part and imaginary part less than
`ε` in absolute value, together with the open disc of radius `ε` about the origin. -/
theorem thickening_ray (ε : ℝ) :
    thickening ε {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} =
      {z : ℂ | (0 ≤ z.re ∧ |z.im| < ε) ∨ ‖z‖ < ε} := by
  ext z
  rw [mem_thickening_iff]
  constructor
  · rintro ⟨w, ⟨hw, hw0⟩, hzw⟩
    rw [dist_eq_norm] at hzw
    rcases le_or_gt 0 z.re with hz | hz
    · refine Or.inl ⟨hz, lt_of_le_of_lt ?_ hzw⟩
      have h := abs_im_le_norm (z - w)
      rwa [sub_im, hw, sub_zero] at h
    · refine Or.inr (lt_of_le_of_lt ?_ hzw)
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
        normSq_apply, normSq_apply, sub_re, sub_im, hw, sub_zero]
      nlinarith
  · rintro (⟨hz, h⟩ | h)
    · refine ⟨(z.re : ℂ), ⟨ofReal_im _, by rwa [ofReal_re]⟩, ?_⟩
      have h1 : z - (z.re : ℂ) = (z.im : ℂ) * I := Complex.ext (by simp) (by simp)
      rw [dist_eq_norm, h1, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs]
      exact h
    · exact ⟨0, ⟨rfl, le_rfl⟩, by rwa [dist_zero_right]⟩

end Complex
