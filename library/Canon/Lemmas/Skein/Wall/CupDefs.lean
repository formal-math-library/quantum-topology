import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Analysis.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Shears across the wall and the needle

The ambient maps which carry a strand of a tangle through a wall of the surface are, in a wall
chart `(x, y, z)` with the wall at `x = 0` and `z` the height, *shears along the first
coordinate*: maps `(x, y, z) ↦ (g (x, y, z), y, z)` with `g` increasing in `x`.  This file holds
the definitions shared by the files on the tangency of a strand with the wall.

* `Skein.KRel.xShear`: the shear with the profile `g`.
* `Skein.KRel.IsXShearFamily`: the profiles of a smooth family of shears with compact support.
* `Skein.KRel.fingerPush`: an increasing diffeomorphism of the line, the identity outside
  `(-3, 3)`, which takes `-1` to `1` (`Skein.KRel.exists_fingerPush`).
* `Skein.KRel.hill`, `Skein.KRel.heightCut`: the two cut-off functions of the standard finger.
* `Skein.KRel.needleProfile`: the profile of the needle, the shear which pushes a piece of the
  plane `x = xa` beside the wall through the wall.
-/

open scoped ContDiff Topology
open Set Function

noncomputable section

namespace Skein.KRel

/-! ## Shears along the first coordinate -/

/-- The shear of `ℝ³` along the first coordinate with the profile `g`: the point `q` goes to
`(g q, q₁, q₂)`. -/
def xShear (g : EuclideanSpace ℝ (Fin 3) → ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[g q, q 1, q 2]

/-- The first coordinate of a sheared point is the value of the profile. -/
@[simp]
theorem xShear_apply_zero (g : EuclideanSpace ℝ (Fin 3) → ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    xShear g q 0 = g q :=
  rfl

/-- A shear along the first coordinate keeps the second coordinate. -/
@[simp]
theorem xShear_apply_one (g : EuclideanSpace ℝ (Fin 3) → ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    xShear g q 1 = q 1 :=
  rfl

/-- A shear along the first coordinate keeps the third coordinate, the height. -/
@[simp]
theorem xShear_apply_two (g : EuclideanSpace ℝ (Fin 3) → ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    xShear g q 2 = q 2 :=
  rfl

/-- A point of `ℝ³` is the triple of its coordinates. -/
theorem eq_vec3 (q : EuclideanSpace ℝ (Fin 3)) : q = !₂[q 0, q 1, q 2] := by
  ext i
  fin_cases i <;> rfl

/-- The shear whose profile is the first coordinate is the identity. -/
@[simp]
theorem xShear_proj_zero : xShear (fun q => q 0) = id :=
  funext fun q => (eq_vec3 q).symm

/-- A shear fixes the points where its profile is the first coordinate. -/
theorem xShear_of_eq {g : EuclideanSpace ℝ (Fin 3) → ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (h : g q = q 0) : xShear g q = q := by
  rw [xShear, h]
  exact (eq_vec3 q).symm

/-- Three smooth functions are the coordinates of a smooth map into `ℝ³`. -/
theorem contDiff_vec3 {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {f₀ f₁ f₂ : P → ℝ}
    (h₀ : ContDiff ℝ ∞ f₀) (h₁ : ContDiff ℝ ∞ f₁) (h₂ : ContDiff ℝ ∞ f₂) :
    ContDiff ℝ ∞ fun a => (!₂[f₀ a, f₁ a, f₂ a] : EuclideanSpace ℝ (Fin 3)) := by
  refine contDiff_piLp' (p := 2) fun i => ?_
  fin_cases i
  · exact h₀
  · exact h₁
  · exact h₂

/-- The coordinates of `ℝ³` are smooth. -/
theorem contDiff_coord (i : Fin 3) : ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q i :=
  contDiff_piLp_apply (p := 2)

/-- The shears of a smooth family of profiles are a smooth family of maps. -/
theorem contDiff_xShear {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {g : P × EuclideanSpace ℝ (Fin 3) → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun z : P × EuclideanSpace ℝ (Fin 3) => xShear (fun q => g (z.1, q)) z.2 :=
  contDiff_vec3 hg ((contDiff_coord 1).comp contDiff_snd) ((contDiff_coord 2).comp contDiff_snd)

/-- The functions `g (a, ·)` are the profiles of a smooth family of shears of `ℝ³` along the
first coordinate with support in the compact set `K`: `g` is smooth, `g (a, q) = q₀` outside
`K`, and `g (a, ·)` increases strictly, with positive derivative, along the lines parallel to
the first axis. -/
structure IsXShearFamily {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (g : P × EuclideanSpace ℝ (Fin 3) → ℝ) (K : Set (EuclideanSpace ℝ (Fin 3))) : Prop where
  /-- The profiles are jointly smooth. -/
  contDiff : ContDiff ℝ ∞ g
  /-- The support is compact. -/
  isCompact : IsCompact K
  /-- Outside the support the shears are the identity. -/
  eq_of_notMem : ∀ a q, q ∉ K → g (a, q) = q 0
  /-- The profiles increase along the first coordinate. -/
  deriv_pos : ∀ a (q : EuclideanSpace ℝ (Fin 3)),
    0 < deriv (fun x : ℝ => g (a, !₂[x, q 1, q 2])) (q 0)

namespace IsXShearFamily

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {g : P × EuclideanSpace ℝ (Fin 3) → ℝ} {K : Set (EuclideanSpace ℝ (Fin 3))}

/-- The restriction of a profile to a line parallel to the first axis is smooth. -/
theorem contDiff_line (hg : IsXShearFamily g K) (a : P) (y z : ℝ) :
    ContDiff ℝ ∞ fun x : ℝ => g (a, !₂[x, y, z]) :=
  hg.contDiff.comp (contDiff_const.prodMk (contDiff_vec3 contDiff_id contDiff_const contDiff_const))

/-- The restriction of a profile to a line parallel to the first axis has positive derivative. -/
theorem deriv_line_pos (hg : IsXShearFamily g K) (a : P) (x y z : ℝ) :
    0 < deriv (fun x : ℝ => g (a, !₂[x, y, z])) x :=
  hg.deriv_pos a !₂[x, y, z]

/-- The profiles increase strictly along the lines parallel to the first axis. -/
theorem strictMono_line (hg : IsXShearFamily g K) (a : P) (y z : ℝ) :
    StrictMono fun x : ℝ => g (a, !₂[x, y, z]) :=
  strictMono_of_deriv_pos fun x => hg.deriv_line_pos a x y z

/-- A shear of the family fixes the points outside the support. -/
theorem xShear_of_notMem (hg : IsXShearFamily g K) (a : P) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∉ K) : xShear (fun q => g (a, q)) q = q :=
  xShear_of_eq (hg.eq_of_notMem a q hq)

/-- The shears of a family are injective. -/
theorem injective_xShear (hg : IsXShearFamily g K) (a : P) :
    Injective (xShear fun q => g (a, q)) := by
  intro q q' h
  have h1 : q 1 = q' 1 := by simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h
  have h2 : q 2 = q' 2 := by simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 2) h
  have h0 : g (a, q) = g (a, q') := by
    simpa using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h
  rw [eq_vec3 q, eq_vec3 q', ← h1, ← h2] at h0
  rw [eq_vec3 q, eq_vec3 q', ← h1, ← h2, (hg.strictMono_line a (q 1) (q 2)).injective h0]

end IsXShearFamily

/-! ## The push of the standard finger -/

/-- There is an increasing diffeomorphism of the line which is the identity outside `(-3, 3)`
and takes `-1` to `1`. -/
theorem exists_fingerPush :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ (∀ x, 0 < deriv φ x) ∧ (∀ x, 3 ≤ |x| → φ x = x) ∧
      φ (-1) = 1 := by
  have hsub : ContDiff ℝ ∞ fun x : ℝ => x - 2 := contDiff_id.sub contDiff_const
  have hsub' : ∀ t : ℝ, 0 < deriv (fun x : ℝ => x - 2) t := fun t => by
    rw [deriv_sub_const]; simp
  have hid' : ∀ t : ℝ, 0 < deriv (fun x : ℝ => x) t := fun t => by simp
  -- `φ₁` is `x - 2` up to `-3` and `x` from `-2` on
  obtain ⟨φ₁, hφ₁, hφ₁', hφ₁l, hφ₁r⟩ :=
    MonotoneInterpolation.exists_contDiff_deriv_pos_of_le (a := -3) (b := -2) (by norm_num)
      (f₀ := fun x => x - 2) (f₁ := fun x => x) isOpen_univ isOpen_univ (subset_univ _)
      (subset_univ _) hsub.contDiffOn contDiff_id.contDiffOn (fun t _ => hsub' t)
      (fun t _ => hid' t) fun t _ => by linarith
  -- `χ` is `x - 2` up to `2` and `x` from `3` on
  obtain ⟨χ, hχ, hχ', hχl, hχr⟩ :=
    MonotoneInterpolation.exists_contDiff_deriv_pos_of_le (a := 2) (b := 3) (by norm_num)
      (f₀ := fun x => x - 2) (f₁ := fun x => x) isOpen_univ isOpen_univ (subset_univ _)
      (subset_univ _) hsub.contDiffOn contDiff_id.contDiffOn (fun t _ => hsub' t)
      (fun t _ => hid' t) fun t _ => by linarith
  have hsurj : Surjective χ := by
    intro y
    rcases le_or_gt 3 y with h3 | h3
    · exact ⟨y, hχr y h3⟩
    rcases le_or_gt y 0 with h0 | h0
    · exact ⟨y + 2, by rw [hχl _ (by linarith)]; ring⟩
    · have hivt := intermediate_value_Icc (a := (2 : ℝ)) (b := 3) (by norm_num)
        hχ.continuous.continuousOn
      rw [hχl 2 le_rfl, hχr 3 le_rfl] at hivt
      obtain ⟨x, -, hx⟩ := hivt ⟨by linarith, h3.le⟩
      exact ⟨x, hx⟩
  have hrange : ∀ y, y ∈ range χ := fun y => hsurj y
  have hinv : ContDiff ℝ ∞ (invFun χ) :=
    contDiffOn_univ.1 (by
      simpa [hsurj.range_eq] using MonotoneInterpolation.contDiffOn_invFun hχ hχ')
  refine ⟨fun x => invFun χ (φ₁ x), hinv.comp hφ₁, fun x => ?_, fun x hx => ?_, ?_⟩
  · have h1 := (MonotoneInterpolation.hasDerivAt_of_contDiff hinv (φ₁ x)).comp x
      (MonotoneInterpolation.hasDerivAt_of_contDiff hφ₁ x)
    rw [show (fun x => invFun χ (φ₁ x)) = invFun χ ∘ φ₁ from rfl, h1.deriv]
    exact mul_pos (MonotoneInterpolation.deriv_invFun_pos hχ hχ' (hrange _)) (hφ₁' x)
  · rcases le_abs.1 hx with h | h
    · have : φ₁ x = χ x := by rw [hφ₁r x (by linarith), hχr x h]
      simp only [this]
      exact MonotoneInterpolation.invFun_apply hχ' x
    · have : φ₁ x = χ x := by rw [hφ₁l x (by linarith), hχl x (by linarith)]
      simp only [this]
      exact MonotoneInterpolation.invFun_apply hχ' x
  · have : φ₁ (-1) = χ 1 := by rw [hφ₁r _ (by norm_num), hχl _ (by norm_num)]; norm_num
    simp only [this]
    exact MonotoneInterpolation.invFun_apply hχ' 1

/-- An increasing diffeomorphism of the line which is the identity outside `(-3, 3)` and takes
`-1` to `1`: the push of the standard finger along the first coordinate. -/
def fingerPush : ℝ → ℝ :=
  Classical.choose exists_fingerPush

/-- The push of the standard finger is smooth. -/
theorem contDiff_fingerPush : ContDiff ℝ ∞ fingerPush :=
  (Classical.choose_spec exists_fingerPush).1

/-- The push of the standard finger has positive derivative. -/
theorem deriv_fingerPush_pos (x : ℝ) : 0 < deriv fingerPush x :=
  (Classical.choose_spec exists_fingerPush).2.1 x

/-- The push of the standard finger is the identity outside `(-3, 3)`. -/
theorem fingerPush_of_three_le_abs {x : ℝ} (hx : 3 ≤ |x|) : fingerPush x = x :=
  (Classical.choose_spec exists_fingerPush).2.2.1 x hx

/-- The push of the standard finger takes `-1` to `1`. -/
@[simp]
theorem fingerPush_neg_one : fingerPush (-1) = 1 :=
  (Classical.choose_spec exists_fingerPush).2.2.2

/-- The push of the standard finger is strictly increasing. -/
theorem strictMono_fingerPush : StrictMono fingerPush :=
  strictMono_of_deriv_pos deriv_fingerPush_pos

/-- The push of the standard finger moves the points of `(-3, 3)` inside `(-3, 3)`. -/
theorem abs_fingerPush_lt {x : ℝ} (hx : |x| < 3) : |fingerPush x| < 3 := by
  rw [abs_lt] at hx ⊢
  have h1 := strictMono_fingerPush hx.1
  have h2 := strictMono_fingerPush hx.2
  rw [fingerPush_of_three_le_abs (x := -3) (by norm_num)] at h1
  rw [fingerPush_of_three_le_abs (x := 3) (by norm_num)] at h2
  exact ⟨h1, h2⟩

/-! ## The hill and the cut-off of the heights -/

/-- The hill `x ↦ smoothTransition (1 - x²)` of the standard finger: `1` at `0`, `1/2` exactly
at `± 1/√2`, `0` for `|x| ≥ 1`. -/
def hill (x : ℝ) : ℝ :=
  Real.smoothTransition (1 - x * x)

/-- The hill is smooth. -/
theorem contDiff_hill : ContDiff ℝ ∞ hill :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.mul contDiff_id))

/-- The hill is nonnegative. -/
theorem hill_nonneg (x : ℝ) : 0 ≤ hill x :=
  Real.smoothTransition.nonneg _

/-- The hill is at most `1`. -/
theorem hill_le_one (x : ℝ) : hill x ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The hill is even. -/
@[simp]
theorem hill_neg (x : ℝ) : hill (-x) = hill x := by
  simp [hill]

/-- The top of the hill. -/
@[simp]
theorem hill_zero : hill 0 = 1 := by
  simp [hill, Real.smoothTransition.one]

/-- The hill vanishes outside `(-1, 1)`. -/
theorem hill_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) : hill x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 1 ≤ |x| * |x| := one_le_mul_of_one_le_of_one_le hx hx
  rw [abs_mul_abs_self] at this
  linarith

/-- The hill is `1/2` exactly at the two points with `x² = 1/2`. -/
theorem hill_eq_half_iff {x : ℝ} : hill x = 1 / 2 ↔ x * x = 1 / 2 := by
  rw [hill, Real.smoothTransition_eq_half_iff]
  constructor <;> intro h <;> linarith

/-- The hill is above `1/2` exactly between the two points with `x² = 1/2`. -/
theorem half_lt_hill_iff {x : ℝ} : 1 / 2 < hill x ↔ x * x < 1 / 2 := by
  constructor
  · intro h
    by_contra hx
    rcases (not_lt.1 hx).eq_or_lt with h' | h'
    · rw [hill_eq_half_iff.2 h'.symm] at h
      exact lt_irrefl _ h
    · exact lt_asymm h (Real.smoothTransition_lt_half (by linarith))
  · intro h
    exact Real.half_lt_smoothTransition (by linarith)

/-- At a point with `x² = 1/2` the hill has slope `-4 x`. -/
theorem hasDerivAt_hill_of_sq_eq_half {x : ℝ} (hx : x * x = 1 / 2) :
    HasDerivAt hill (-4 * x) x := by
  have h1 : HasDerivAt (fun x : ℝ => 1 - x * x) (-(1 * x + x * 1)) x :=
    ((hasDerivAt_id x).mul (hasDerivAt_id x)).const_sub 1
  have h2 : HasDerivAt Real.smoothTransition 2 (1 - x * x) := by
    rw [show 1 - x * x = 1 / 2 by linarith]
    exact Real.smoothTransition_hasDerivAt_half
  have h3 : HasDerivAt hill (2 * -(1 * x + x * 1)) x := h2.comp x h1
  rwa [show -4 * x = 2 * -(1 * x + x * 1) by ring]

/-- The cut-off of the heights of the standard box: `1` for `|z| ≤ 1`, `0` for `|z| ≥ 3`. -/
def heightCut (z : ℝ) : ℝ :=
  Real.smoothTransition ((9 - z * z) / 8)

/-- The cut-off of the heights is smooth. -/
theorem contDiff_heightCut : ContDiff ℝ ∞ heightCut :=
  Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub (contDiff_id.mul contDiff_id)).div_const 8)

/-- The cut-off of the heights is nonnegative. -/
theorem heightCut_nonneg (z : ℝ) : 0 ≤ heightCut z :=
  Real.smoothTransition.nonneg _

/-- The cut-off of the heights is at most `1`. -/
theorem heightCut_le_one (z : ℝ) : heightCut z ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The cut-off of the heights is `1` on `[-1, 1]`. -/
theorem heightCut_of_abs_le_one {z : ℝ} (hz : |z| ≤ 1) : heightCut z = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : |z| * |z| ≤ 1 := mul_le_one₀ hz (abs_nonneg z) hz
  rw [abs_mul_abs_self] at this
  linarith

/-- The cut-off of the heights vanishes outside `(-3, 3)`. -/
theorem heightCut_of_three_le_abs {z : ℝ} (hz : 3 ≤ |z|) : heightCut z = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 3 * 3 ≤ |z| * |z| := mul_le_mul hz hz (by norm_num) (abs_nonneg z)
  rw [abs_mul_abs_self] at this
  linarith

/-! ## The needle -/

/-- The profile of the **needle**: the shear along the first coordinate which pushes the plane
`x = xa` through the wall `x = 0` to the plane `x = -xa`, with the amplitude
`hill (κ y) * χ y * ζ z` in `[0, 1]` at the point `(x, y, z)`: the convex combination of the
identity and of the push `x ↦ -xa * fingerPush (x / -xa)`. -/
def needleProfile (xa : ℝ) (κ χ ζ : ℝ → ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 - hill (κ (q 1)) * χ (q 1) * ζ (q 2)) * q 0 +
    hill (κ (q 1)) * χ (q 1) * ζ (q 2) * (-xa * fingerPush (q 0 / -xa))

/-- Where the amplitude vanishes the needle is the identity. -/
theorem needleProfile_of_amplitude_eq_zero (xa : ℝ) {κ χ ζ : ℝ → ℝ}
    {q : EuclideanSpace ℝ (Fin 3)} (h : hill (κ (q 1)) * χ (q 1) * ζ (q 2) = 0) :
    needleProfile xa κ χ ζ q = q 0 := by
  simp [needleProfile, h]

/-- Outside the slab `|x| < 3 |xa|` the needle is the identity. -/
theorem needleProfile_of_le_abs {xa : ℝ} (hxa : xa ≠ 0) (κ χ ζ : ℝ → ℝ)
    {q : EuclideanSpace ℝ (Fin 3)} (h : 3 * |xa| ≤ |q 0|) : needleProfile xa κ χ ζ q = q 0 := by
  have h3 : 3 ≤ |q 0 / -xa| := by
    rw [abs_div, abs_neg, le_div_iff₀ (abs_pos.2 hxa)]
    exact h
  rw [needleProfile, fingerPush_of_three_le_abs h3]
  field_simp
  ring

/-- On the plane `x = xa`, the needle pushes the points of amplitude `A` to the plane
`x = (1 - 2 A) xa`: across the wall exactly when `A > 1/2`. -/
theorem needleProfile_plane {xa : ℝ} (hxa : xa ≠ 0) (κ χ ζ : ℝ → ℝ)
    {q : EuclideanSpace ℝ (Fin 3)} (h : q 0 = xa) :
    needleProfile xa κ χ ζ q = (1 - 2 * (hill (κ (q 1)) * χ (q 1) * ζ (q 2))) * xa := by
  have h1 : q 0 / -xa = -1 := by
    rw [h]
    field_simp
  rw [needleProfile, h1, fingerPush_neg_one, h]
  ring

end Skein.KRel
