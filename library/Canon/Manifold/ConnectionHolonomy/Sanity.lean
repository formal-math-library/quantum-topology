/-
Tests for the holonomy of an algebra-valued connection along a path: exponentials on the real
line, a quaternion-valued connection, an exact form along the unit circle of the complex plane,
and cases in which no holonomy is defined.
-/
import Canon.Manifold.ConnectionHolonomy
import Canon.Lemmas.Manifold.ConnectionHolonomy
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Tests for the holonomy of an algebra-valued connection along a path

For the one-form `c dt` on the real line and the path `t ↦ t` the equation of the holonomy reads
`h' = c * h`.  So a constant `c` of a Banach algebra has the holonomy `t ↦ exp ((t - a) • c)`, and
a quaternion-valued example shows that the product is `Ω (Ḃ t) * h t` in this order.  Along the
unit circle of the complex plane the exact form `z dz` has a holonomy that comes back to `1`.
In a normed algebra a solution of the equation is unique as soon as the coefficients are bounded;
in an algebra with the indiscrete topology it never is, and no holonomy is defined.  Nor is one
defined for a one-form on the line that is not continuous and for which the equation has no
solution.
-/

namespace Manifold

open scoped Manifold Topology ContDiff Quaternion

open Set

/-! ### General properties -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {A : Type*} [Ring A] [Algebra ℝ A] [TopologicalSpace A] [IsTopologicalRing A]
  [ContinuousSMul ℝ A] {Ω : (x : X) → TangentSpace I x →L[ℝ] A} {a b : ℝ} {B : ℝ → X}
  {h g : ℝ → A}

/-- The holonomy has the value `1` at the left end point. -/
theorem IsHolonomy.apply_left (hh : IsHolonomy I Ω a b B h) : h a = 1 :=
  hh.2.2.1

/-- The holonomy is unique: two holonomies of a connection along a path agree on `[a, b]`. -/
theorem IsHolonomy.eqOn (hh : IsHolonomy I Ω a b B h) (hg : IsHolonomy I Ω a b B g) :
    EqOn g h (Icc a b) :=
  hh.2.2.2.2 g hg.2.2.1 hg.2.2.2.1

/-- Only the restriction of the map `h` to `[a, b]` matters. -/
theorem IsHolonomy.congr (hh : IsHolonomy I Ω a b B h) (hg : EqOn g h (Icc a b)) :
    IsHolonomy I Ω a b B g := by
  refine ⟨hh.1, hh.2.1, (hg (left_mem_Icc.2 hh.1.le)).trans hh.2.2.1, fun t ht => ?_,
    fun k hk hk' t ht => (hh.2.2.2.2 k hk hk' ht).trans (hg ht).symm⟩
  rw [hg ht]
  exact hasDerivWithinAt_iff_hasFDerivWithinAt.2
    ((hh.2.2.2.1 t ht).hasFDerivWithinAt.congr hg (hg ht))

omit [IsManifold I ∞ X] [IsTopologicalRing A] [ContinuousSMul ℝ A] in
/-- The coefficient `Ω (Ḃ t)` of the equation is the same for two paths that agree on
`[a, b]`. -/
theorem apply_mfderivWithin_congr {B₁ : ℝ → X} (Ω : (x : X) → TangentSpace I x →L[ℝ] A)
    (hB : EqOn B₁ B (Icc a b)) {t : ℝ} (ht : t ∈ Icc a b) :
    Ω (B₁ t) (mfderivWithin 𝓘(ℝ, ℝ) I B₁ (Icc a b) t (1 : ℝ)) =
      Ω (B t) (mfderivWithin 𝓘(ℝ, ℝ) I B (Icc a b) t (1 : ℝ)) := by
  have h1 : ∀ (x y : X) (v w : E), x = y → v = w →
      Ω x (show TangentSpace I x from v) = Ω y (show TangentSpace I y from w) := by
    rintro x y v w rfl rfl
    rfl
  refine h1 _ _ _ _ (hB ht) ?_
  exact congrArg (fun L : ℝ →L[ℝ] E => L (1 : ℝ)) (mfderivWithin_congr hB (hB ht))

/-- Only the restriction of the path to `[a, b]` matters. -/
theorem IsHolonomy.congr_path {B₁ : ℝ → X} (hh : IsHolonomy I Ω a b B h)
    (hB : EqOn B₁ B (Icc a b)) : IsHolonomy I Ω a b B₁ h := by
  have key : ∀ k : ℝ → A,
      (∀ t ∈ Icc a b, HasDerivWithinAt k
        (Ω (B₁ t) (mfderivWithin 𝓘(ℝ, ℝ) I B₁ (Icc a b) t (1 : ℝ)) * k t) (Icc a b) t) ↔
      ∀ t ∈ Icc a b, HasDerivWithinAt k
        (Ω (B t) (mfderivWithin 𝓘(ℝ, ℝ) I B (Icc a b) t (1 : ℝ)) * k t) (Icc a b) t :=
    fun k => forall₂_congr fun t ht => by rw [apply_mfderivWithin_congr Ω hB ht]
  exact ⟨hh.1, hh.2.1.congr hB, hh.2.2.1, (key h).2 hh.2.2.2.1,
    fun k hk hk' => hh.2.2.2.2 k hk ((key k).1 hk')⟩

/-- For a smooth path of a normed space the velocity is the usual derivative `B'` of the path:
the map `h` is the holonomy if and only if `h a = 1`, `h' t = Ω (B' t) * h t` on `[a, b]`, and
every map with these two properties agrees with `h` on `[a, b]`. -/
theorem isHolonomy_iff_of_hasDerivWithinAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {Ω : (x : F) → TangentSpace 𝓘(ℝ, F) x →L[ℝ] A} {B B' : ℝ → F} (hab : a < b)
    (hB : ContDiffOn ℝ ∞ B (Icc a b))
    (hB' : ∀ t ∈ Icc a b, HasDerivWithinAt B (B' t) (Icc a b) t) :
    IsHolonomy 𝓘(ℝ, F) Ω a b B h ↔ h a = 1 ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt h (Ω (B t) (B' t) * h t) (Icc a b) t) ∧
      ∀ g : ℝ → A, g a = 1 →
        (∀ t ∈ Icc a b, HasDerivWithinAt g (Ω (B t) (B' t) * g t) (Icc a b) t) →
        EqOn g h (Icc a b) := by
  have key : ∀ k : ℝ → A,
      (∀ t ∈ Icc a b, HasDerivWithinAt k
        (Ω (B t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, F) B (Icc a b) t (1 : ℝ)) * k t) (Icc a b) t) ↔
      ∀ t ∈ Icc a b, HasDerivWithinAt k (Ω (B t) (B' t) * k t) (Icc a b) t :=
    fun k => forall₂_congr fun t ht => by
      have h1 : Ω (B t) (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, F) B (Icc a b) t (1 : ℝ)) = Ω (B t) (B' t) :=
        congrArg (Ω (B t)) (mfderivWithin_Icc_one hab ht (hB' t ht))
      rw [h1]
  constructor
  · exact fun hh => ⟨hh.2.2.1, (key h).1 hh.2.2.2.1,
      fun k hk hk' => hh.2.2.2.2 k hk ((key k).2 hk')⟩
  · exact fun hh => ⟨hab, contMDiffOn_iff_contDiffOn.2 hB, hh.1, (key h).2 hh.2.1,
      fun k hk hk' => hh.2.2 k hk ((key k).1 hk')⟩

/-- On the real line, for the one-form `c dt` and the path `t ↦ t`, the holonomy solves
`h' t = c t * h t`. -/
theorem IsHolonomy.hasDerivWithinAt_dtForm {c : ℝ → A}
    (hh : IsHolonomy 𝓘(ℝ, ℝ) (dtForm c) a b id h) {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt h (c t * h t) (Icc a b) t := by
  have h1 := ((isHolonomy_iff_of_hasDerivWithinAt (B' := fun _ => 1) hh.1 contDiffOn_id
    fun t _ => (hasDerivAt_id t).hasDerivWithinAt).1 hh).2.1 t ht
  simpa [dtForm_apply] using h1

end General

/-! ### Normed algebras: a solution is unique -/

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [IsManifold I ∞ X] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {Ω : (x : X) → TangentSpace I x →L[ℝ] A} {a b : ℝ} {B : ℝ → X} {h : ℝ → A}

/-- In a normed algebra, a solution of the equation along a smooth path is the holonomy as soon
as the coefficients `Ω (Ḃ t)` are bounded on `[a, b]`: it is then the only solution. -/
theorem isHolonomy_of_norm_le {K : ℝ} (hab : a < b) (hB : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ B (Icc a b))
    (hK : ∀ t ∈ Icc a b, ‖Ω (B t) (mfderivWithin 𝓘(ℝ, ℝ) I B (Icc a b) t (1 : ℝ))‖ ≤ K)
    (h0 : h a = 1)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt h
      (Ω (B t) (mfderivWithin 𝓘(ℝ, ℝ) I B (Icc a b) t (1 : ℝ)) * h t) (Icc a b) t) :
    IsHolonomy I Ω a b B h :=
  ⟨hab, hB, h0, hd, fun _ hg hg' => eqOn_Icc_of_hasDerivWithinAt_mul hK hg' hd (hg.trans h0.symm)⟩

/-- The holonomy of the zero connection along any smooth path is constantly `1`. -/
theorem isHolonomy_zero (hab : a < b) (hB : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ B (Icc a b)) :
    IsHolonomy I (fun x => (0 : TangentSpace I x →L[ℝ] A)) a b B fun _ => 1 := by
  refine isHolonomy_of_norm_le (K := 0) hab hB (fun t _ => by simp) rfl fun t _ => ?_
  simpa using hasDerivWithinAt_const t (Icc a b) (1 : A)

/-- The holonomy of any connection along a constant path is constantly `1`. -/
theorem isHolonomy_const_path (Ω : (x : X) → TangentSpace I x →L[ℝ] A) (hab : a < b) (x : X) :
    IsHolonomy I Ω a b (fun _ => x) fun _ => 1 := by
  have h0 : ∀ t : ℝ, Ω x (mfderivWithin 𝓘(ℝ, ℝ) I (fun _ : ℝ => x) (Icc a b) t (1 : ℝ)) = 0 := by
    intro t
    rw [mfderivWithin_const]
    exact map_zero (Ω x)
  refine isHolonomy_of_norm_le (K := 0) hab contMDiffOn_const
    (fun t _ => by rw [h0 t, norm_zero]) rfl fun t _ => ?_
  rw [h0 t, zero_mul]
  exact hasDerivWithinAt_const t (Icc a b) (1 : A)

/-- In a normed algebra, for a smooth path of a normed space with derivative `B'`: a map `h` with
`h a = 1` and `h' t = Ω (B' t) * h t` on `[a, b]` is the holonomy, when the coefficients
`Ω (B' t)` are bounded on `[a, b]`. -/
theorem isHolonomy_of_hasDerivWithinAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : (x : F) → TangentSpace 𝓘(ℝ, F) x →L[ℝ] A} {B B' : ℝ → F} {K : ℝ} (hab : a < b)
    (hB : ContDiffOn ℝ ∞ B (Icc a b))
    (hB' : ∀ t ∈ Icc a b, HasDerivWithinAt B (B' t) (Icc a b) t)
    (hK : ∀ t ∈ Icc a b, ‖Ω (B t) (B' t)‖ ≤ K) (h0 : h a = 1)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt h (Ω (B t) (B' t) * h t) (Icc a b) t) :
    IsHolonomy 𝓘(ℝ, F) Ω a b B h :=
  (isHolonomy_iff_of_hasDerivWithinAt hab hB hB').2 ⟨h0, hd, fun _ hg hg' =>
    eqOn_Icc_of_hasDerivWithinAt_mul hK hg' hd (hg.trans h0.symm)⟩

/-- On the real line, in a normed algebra: a map `h` with `h a = 1` and `h' t = c t * h t` on
`[a, b]` is the holonomy of the connection `c dt` along the path `t ↦ t`, when the coefficient
`c` is bounded on `[a, b]`. -/
theorem isHolonomy_dtForm_of_hasDerivWithinAt {c : ℝ → A} {K : ℝ} (hab : a < b)
    (hK : ∀ t ∈ Icc a b, ‖c t‖ ≤ K) (h0 : h a = 1)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt h (c t * h t) (Icc a b) t) :
    IsHolonomy 𝓘(ℝ, ℝ) (dtForm c) a b id h :=
  isHolonomy_of_hasDerivWithinAt (B' := fun _ => 1) (K := K) hab contDiffOn_id
    (fun t _ => (hasDerivAt_id t).hasDerivWithinAt) (fun t ht => by simpa [dtForm_apply] using hK t ht)
    h0 fun t ht => by simpa [dtForm_apply] using hd t ht

end Normed

/-! ### The real line -/

section Line

/-- In a Banach algebra, the holonomy of the connection `c dt` with a constant coefficient `c`
along the path `t ↦ t` of `[a, b]` is `t ↦ exp ((t - a) • c)`. -/
theorem isHolonomy_dtForm_exp {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (c : A) {a b : ℝ} (hab : a < b) :
    IsHolonomy 𝓘(ℝ, ℝ) (dtForm fun _ => c) a b id fun t => NormedSpace.exp ((t - a) • c) := by
  refine isHolonomy_dtForm_of_hasDerivWithinAt (K := ‖c‖) hab (fun _ _ => le_rfl) (by simp)
    fun t _ => ?_
  have h1 : HasDerivAt (fun s : ℝ => s - a) 1 t := (hasDerivAt_id t).sub_const a
  have h2 := (hasDerivAt_exp_smul_const' c (t - a)).scomp t h1
  rw [one_smul] at h2
  exact h2.hasDerivWithinAt

/-- The holonomy of the connection `dt` with real values along `[0, 1]` is the exponential. -/
theorem isHolonomy_dtForm_one_exp :
    IsHolonomy 𝓘(ℝ, ℝ) (dtForm fun _ => (1 : ℝ)) 0 1 id Real.exp :=
  isHolonomy_dtForm_of_hasDerivWithinAt (K := 1) zero_lt_one (fun _ _ => by simp) Real.exp_zero
    fun t _ => by simpa using (Real.hasDerivAt_exp t).hasDerivWithinAt

/-- A complex algebra: the holonomy of the connection `i dt` with complex values along
`[0, 2 π]` is `t ↦ exp (t i)`. -/
theorem isHolonomy_dtForm_I_cexp :
    IsHolonomy 𝓘(ℝ, ℝ) (dtForm fun _ => Complex.I) 0 (2 * Real.pi) id
      fun t => Complex.exp (t * Complex.I) :=
  isHolonomy_dtForm_of_hasDerivWithinAt (K := 1) Real.two_pi_pos (fun _ _ => by simp) (by simp)
    fun t _ => (hasDerivAt_cexp_mul_I t).hasDerivWithinAt

/-- The order of the product: the map `t ↦ (cos t + sin t i) (cos t + sin t j)` is the holonomy of
the quaternion-valued connection `(i + cos (2 t) j + sin (2 t) k) dt` along `[0, 2]`. -/
theorem isHolonomy_dtForm_quatCoeff : IsHolonomy 𝓘(ℝ, ℝ) (dtForm quatCoeff) 0 2 id quatHol :=
  isHolonomy_dtForm_of_hasDerivWithinAt (K := 2) zero_lt_two (fun t _ => norm_quatCoeff_le t)
    quatHol_zero fun t _ => (hasDerivAt_quatHol t).hasDerivWithinAt

/-- The derivative at the end points is one-sided: on `[0, 1]` the path `t ↦ |t|` is the path
`t ↦ t`, and has the same holonomy. -/
theorem isHolonomy_dtForm_one_abs :
    IsHolonomy 𝓘(ℝ, ℝ) (dtForm fun _ => (1 : ℝ)) 0 1 (fun t => |t|) Real.exp :=
  isHolonomy_dtForm_one_exp.congr_path fun _ ht => abs_of_nonneg ht.1

/-- The constant map `1` is not the holonomy of the connection `dt`. -/
theorem not_isHolonomy_dtForm_one_const :
    ¬IsHolonomy 𝓘(ℝ, ℝ) (dtForm fun _ => (1 : ℝ)) 0 1 id fun _ => 1 := by
  intro hh
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 := hh.hasDerivWithinAt_dtForm h0
  have h2 := (uniqueDiffOn_Icc zero_lt_one 0 h0).eq_deriv _ h1 (hasDerivWithinAt_const 0 _ 1)
  norm_num at h2

/-- No holonomy is defined on an interval `[a, a]`. -/
theorem not_isHolonomy_Icc_self :
    ¬IsHolonomy 𝓘(ℝ, ℝ) (dtForm fun _ => (1 : ℝ)) 0 0 id fun _ => 1 :=
  fun hh => lt_irrefl _ hh.1

/-- No holonomy is defined along a path that is not smooth, here a path with a jump. -/
theorem not_isHolonomy_hopPath (h : ℝ → ℝ) :
    ¬IsHolonomy 𝓘(ℝ, ℝ) (dtForm fun _ => (1 : ℝ)) 0 1 hopPath h :=
  fun hh => not_continuousOn_hopPath hh.2.1.continuousOn

/-- No holonomy is defined when the equation has more than one solution: in the algebra of the
real numbers with the indiscrete topology every map with the value `1` at `0` solves the
equation. -/
theorem not_isHolonomy_indiscreteReal (h : ℝ → IndiscreteReal) :
    ¬IsHolonomy 𝓘(ℝ, ℝ) (dtForm fun _ => (1 : IndiscreteReal)) 0 1 id h := by
  intro hh
  have h1 := hh.2.2.2.2 (Function.update h 1 (h 1 + 1))
    (by rw [Function.update_of_ne zero_ne_one]; exact hh.apply_left)
    (fun t _ => IndiscreteReal.hasDerivWithinAt _ _ _ _) (right_mem_Icc.2 zero_le_one)
  rw [Function.update_self] at h1
  exact IndiscreteReal.zero_ne_one (add_eq_left.1 h1).symm

/-- No holonomy is defined when the equation has no solution: for the one-form `c dt` with the
coefficient `c` that is `1` at the time `1 / 2` and `0` elsewhere, a solution would be constant
on `[0, 1 / 2]` and have the derivative `1` at `1 / 2`. -/
theorem not_isHolonomy_dtForm_hopPath (h : ℝ → ℝ) :
    ¬IsHolonomy 𝓘(ℝ, ℝ) (dtForm hopPath) 0 1 id h :=
  fun hh => not_hasDerivWithinAt_hopPath_mul h hh.apply_left fun _ ht =>
    hh.hasDerivWithinAt_dtForm ht

end Line

/-! ### The complex plane -/

section Plane

/-- Along the unit circle `t ↦ exp (t i)` of the complex plane, the holonomy of the connection
`z dz` with complex values is `t ↦ exp ((exp (t i) ^ 2 - 1) / 2)`. -/
theorem isHolonomy_fdzForm_circle :
    IsHolonomy 𝓘(ℝ, ℂ) (fdzForm fun z => z) 0 (2 * Real.pi)
      (fun t => Complex.exp (t * Complex.I))
      fun t => Complex.exp ((Complex.exp (t * Complex.I) ^ 2 - 1) / 2) := by
  refine isHolonomy_of_hasDerivWithinAt
    (B' := fun t => Complex.I * Complex.exp (t * Complex.I)) (K := 1) Real.two_pi_pos
    contDiff_cexp_mul_I.contDiffOn (fun t _ => (hasDerivAt_cexp_mul_I t).hasDerivWithinAt)
    (fun t _ => ?_) (by simp) fun t _ => (hasDerivAt_cexp_circle t).hasDerivWithinAt
  simp [fdzForm_apply, Complex.norm_exp_ofReal_mul_I]

/-- The form `z dz` is exact, and its holonomy around the unit circle comes back to `1`. -/
theorem cexp_circle_two_pi :
    Complex.exp ((Complex.exp ((2 * Real.pi : ℝ) * Complex.I) ^ 2 - 1) / 2) = 1 := by
  have h : Complex.exp ((2 * Real.pi : ℝ) * Complex.I) = 1 := by
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I]
  simp

end Plane

end Manifold
