import Canon.Other.Proofs.Lemmas.Analysis.SpecialUnitaryExtension
import Canon.Other.Proofs.Lemmas.Manifold.PeriodicSurface.BandForm

/-!
# Flat forms on the plane with periods

Bands above marked points and one full band give a flat form on the plane which is periodic in
both directions, with prescribed diagonal residue at the points, once the product round a period is
conjugate to the step of the full band: a periodic gauge, spread over a strip through a disc, makes
the top of the period agree with the bottom.

## Main results

* `Canon.exists_periodicForm`
-/

noncomputable section

open Matrix Set Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {n : ℕ}

/-- A periodic smooth path in `SU(n)` spreads to a periodic smooth map of the plane which is one
low down and is the path high up. -/
theorem exists_periodicSpread {L : ℝ} (hL : 0 < L) {g : ℝ → Matrix (Fin n) (Fin n) ℂ}
    (hg : ∀ a b, ContDiff ℝ ∞ fun x ↦ g x a b) (hper : Function.Periodic g L)
    (hm : ∀ x, g x ∈ specialUnitaryGroup (Fin n) ℂ) :
    ∃ G : ℂ → Matrix (Fin n) (Fin n) ℂ, (∀ a b, ContDiff ℝ ∞ fun z ↦ G z a b) ∧
      (∀ z, G z ∈ specialUnitaryGroup (Fin n) ℂ) ∧ (∀ z : ℂ, G (z + L) = G z) ∧
      (∀ z : ℂ, z.im ≤ 3 → G z = 1) ∧ ∀ z : ℂ, 4 ≤ z.im → G z = g z.re := by
  set κ : ℝ := L / (2 * Real.pi) with hκ
  have hκπ : κ * (2 * Real.pi) = L := div_mul_cancel₀ _ Real.two_pi_pos.ne'
  have harg : ∀ z : ℂ, z ∈ Complex.slitPlane → ContDiffAt ℝ ∞ Complex.arg z := fun z hz ↦
    ((Complex.imCLM.contDiff (n := ∞)).contDiffAt.comp z
      ((Complex.contDiffAt_log hz (n := ∞)).restrict_scalars ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ (Complex.log_im y).symm)
  have hg₀ : ∀ a b, ContDiffOn ℝ ∞ (fun z : ℂ ↦ g (κ * Complex.arg z) a b) {0}ᶜ := by
    intro a b z hz
    refine ContDiffAt.contDiffWithinAt ?_
    by_cases hs : z ∈ Complex.slitPlane
    · exact (hg a b).contDiffAt.comp z (contDiffAt_const.mul (harg z hs))
    have hneg : -z ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at hs
      refine Complex.mem_slitPlane_iff.2 (.inl ?_)
      simp only [Complex.neg_re, neg_pos]
      exact lt_of_le_of_ne hs.1 fun h ↦ hz (Complex.ext h hs.2)
    refine ((hg a b).contDiffAt.comp z ((contDiffAt_const (c := κ)).mul
      (((harg (-z) hneg).comp z contDiff_neg.contDiffAt).add
        (contDiffAt_const (c := Real.pi))))).congr_of_eventuallyEq
      (eventually_of_mem ((Complex.isOpen_slitPlane.preimage continuous_neg).mem_nhds hneg)
        fun y hy ↦ ?_)
    show g (κ * y.arg) a b = g (κ * ((-y).arg + Real.pi)) a b
    rcases lt_trichotomy y.im 0 with h | h | h
    · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h,
        show κ * (y.arg + Real.pi + Real.pi) = κ * y.arg + L by linear_combination hκπ, hper]
    · have hre : y.re < 0 := by simpa [Complex.mem_slitPlane_iff, h] using hy
      rw [Complex.arg_eq_pi_iff.2 ⟨hre, h⟩,
        Complex.arg_eq_zero_iff.2 ⟨by simp; linarith, by simp [h]⟩, zero_add]
    · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos h, sub_add_cancel]
  obtain ⟨K, hK, hKm, hKg⟩ := exists_extension_specialUnitary hg₀ fun z _ ↦ hm _
  obtain ⟨V, η, hV, hη, hK0⟩ := exists_unitaryArc_eq (hKm 0)
  let φ : ℂ → ℝ := fun z ↦ Real.smoothTransition (z.im - 3)
  let e : ℂ → ℂ := fun z ↦ (φ z : ℂ) * Complex.exp (((z.re / κ : ℝ) : ℂ) * Complex.I)
  have hφ : ContDiff ℝ ∞ φ :=
    Real.smoothTransition.contDiff.comp (Complex.imCLM.contDiff.sub contDiff_const)
  have he : ContDiff ℝ ∞ e := (Complex.ofRealCLM.contDiff.comp hφ).mul
    ((Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.div_const κ)).mul
      contDiff_const).cexp
  refine ⟨fun z ↦ K (e z) * (K 0)ᴴ * unitaryArc V η (φ z), fun a b ↦ ?_, fun z ↦
    mul_mem (mul_mem (hKm _) ?_) (unitaryArc_mem hV hη _), fun z ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · simp only [Matrix.mul_apply]
    exact ContDiff.sum fun c _ ↦ (ContDiff.sum fun d _ ↦ ((hK a d).comp he).mul contDiff_const).mul
      ((contDiff_unitaryArc c b).comp hφ)
  · obtain ⟨hu, hd⟩ := mem_specialUnitaryGroup_iff.1 (hKm 0)
    exact mem_specialUnitaryGroup_iff.2 ⟨Unitary.star_mem hu, by simp [det_conjTranspose, hd]⟩
  · have hez : e (z + L) = e z := by
      simp only [e, φ, Complex.add_im, Complex.ofReal_im, add_zero, Complex.add_re,
        Complex.ofReal_re]
      rw [add_div, show L / κ = 2 * Real.pi by rw [hκ]; field_simp, Complex.ofReal_add, add_mul,
        Complex.exp_add, show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by
          push_cast; ring, Complex.exp_two_pi_mul_I, mul_one]
    simp only [hez, φ, Complex.add_im, Complex.ofReal_im, add_zero]
  · have h0 : φ z = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [e, h0, Complex.ofReal_zero, zero_mul, unitaryArc_zero hV, mul_one]
    exact mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 (hKm 0)).1
  · have h1 : φ z = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have hκ0 : κ ≠ 0 := div_ne_zero hL.ne' Real.two_pi_pos.ne'
    simp only [e, h1, Complex.ofReal_one, one_mul, hK0, mul_assoc]
    rw [show (K 0)ᴴ * K 0 = 1 from
        mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 (hKm 0)).1,
      mul_one, hKg _ (Complex.norm_exp_ofReal_mul_I _).ge]
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (show Complex.exp ((Complex.arg (Complex.exp (((z.re / κ : ℝ) : ℂ) * Complex.I)) : ℝ) *
          Complex.I) = Complex.exp (((z.re / κ : ℝ) : ℂ) * Complex.I) by
        have h := Complex.norm_mul_exp_arg_mul_I
          (Complex.exp (((z.re / κ : ℝ) : ℂ) * Complex.I))
        rwa [Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one, one_mul] at h)
    have hk' := congrArg Complex.im hk
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re, mul_one, mul_zero,
      zero_mul, add_zero, sub_zero, Complex.re_ofNat, Complex.im_ofNat] at hk'
    rw [hk', mul_add, mul_div_cancel₀ _ hκ0,
      show κ * ((k : ℝ) * (2 * Real.pi)) = k * L by linear_combination (k : ℝ) * hκπ]
    exact hper.int_mul k _

/-- The differential of a matrix of functions on the plane, by ordinary derivatives. -/
theorem matrixDifferential_complex_apply (g : ℂ → Matrix (Fin n) (Fin n) ℂ) (z v : ℂ)
    (a b : Fin n) : matrixDifferential 𝓘(ℝ, ℂ) g z v a b = fderiv ℝ (fun y ↦ g y a b) z v :=
  (congrArg (fun L ↦ L v) (mfderiv_eq_fderiv (𝕜 := ℝ) (f := fun y ↦ g y a b) (x := z)) :)

/-- The value of a transformed form of the plane on a vector. -/
theorem gaugeTransform_complex_apply (g : ℂ → Matrix (Fin n) (Fin n) ℂ)
    (A : MatrixOneForm 𝓘(ℝ, ℂ) ℂ n) (z w : ℂ) : gaugeTransform g A z w =
      (g z)ᴴ * (A z w * g z + matrixDifferential 𝓘(ℝ, ℂ) g z w) :=
  rfl

/-- A gauge transformed form at a point depends on the transformation near it and the form there. -/
theorem gaugeTransform_eq_of_eventuallyEq {g g' : ℂ → Matrix (Fin n) (Fin n) ℂ}
    {A A' : MatrixOneForm 𝓘(ℝ, ℂ) ℂ n} {z c : ℂ} (hA : A (z + c) = A' z)
    (hg : (fun y ↦ g (y + c)) =ᶠ[𝓝 z] g') :
    gaugeTransform g A (z + c) = gaugeTransform g' A' z := by
  refine LinearMap.ext fun (v : ℂ) ↦ ?_
  have hd : matrixDifferential 𝓘(ℝ, ℂ) g (z + c) v = matrixDifferential 𝓘(ℝ, ℂ) g' z v := by
    ext a b
    have h : (fun y ↦ g (y + c) a b) =ᶠ[𝓝 z] fun y ↦ g' y a b :=
      hg.mono fun y hy ↦ congrFun (congrFun hy a) b
    rw [matrixDifferential_complex_apply, matrixDifferential_complex_apply, ← h.fderiv_eq]
    rw [show fderiv ℝ (fun y ↦ g (y + c) a b) z = fderiv ℝ (fun y ↦ g y a b) (z + c) from
      fderiv_comp_add_right (f := fun y ↦ g y a b) c]
  have hgz : g (z + c) = g' z := hg.self_of_nhds
  have hAv : A (z + c) v = A' z v := congrArg (fun L : ℂ →ₗ[ℝ] _ ↦ L v) hA
  show (g (z + c))ᴴ * (A (z + c) v * g (z + c) + matrixDifferential 𝓘(ℝ, ℂ) g (z + c) v) =
    (g' z)ᴴ * (A' z v * g' z + matrixDifferential 𝓘(ℝ, ℂ) g' z v)
  rw [hgz, hd, hAv]

/-- A form of the plane which agrees at both sides of a period cell extends periodically. -/
theorem exists_periodisation {L : ℝ} (hL : 4 < L) {A₁ : MatrixOneForm 𝓘(ℝ, ℂ) ℂ n} {S : Set ℂ}
    (hflat : IsFlatFormOn A₁ S)
    (h1 : ∀ z : ℂ, -2 < z.re → z.re < 2 → A₁ (z + L) = A₁ z)
    (h2 : ∀ z : ℂ, -2 < z.re → z.re < L + 2 → -L / 2 - 1 < z.im → z.im < -L / 2 + 1 →
      A₁ (z + L * Complex.I) = A₁ z) :
    ∃ F : MatrixOneForm 𝓘(ℝ, ℂ) ℂ n,
      (∀ (a b : ℤ) (z : ℂ), F (z + (a * L + b * L * Complex.I)) = F z) ∧
      (∀ z : ℂ, -1 < z.re → z.re < L → -L / 2 - 1 < z.im → z.im < L / 2 → F z = A₁ z) ∧
      IsFlatFormOn F {z | ∀ a b : ℤ, z - (a * L + b * L * Complex.I) ∈ S} := by
  have hLpos : 0 < L := by linarith
  let A : ℂ → ℂ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ := A₁
  let red : ℂ → ℂ := fun z ↦
    z - ((⌊z.re / L⌋ : ℝ) * L + (⌊z.im / L + 1 / 2⌋ : ℝ) * L * Complex.I)
  have hred : ∀ (a b : ℤ) (z : ℂ), red (z + (a * L + b * L * Complex.I)) = red z := by
    intro a b z
    have e1 : (z + ((a : ℂ) * L + b * L * Complex.I)).re / L = z.re / L + a := by
      simp [add_div, hLpos.ne']
    have e2 : (z + ((a : ℂ) * L + b * L * Complex.I)).im / L + 1 / 2 =
        z.im / L + 1 / 2 + b := by
      simp [add_div, hLpos.ne']
      ring
    simp only [red, e1, e2, Int.floor_add_intCast]
    push_cast
    ring
  let F : MatrixOneForm 𝓘(ℝ, ℂ) ℂ n := fun z ↦ (A (red z) : ℂ →ₗ[ℝ] _)
  have hper : ∀ (a b : ℤ) (z : ℂ), F (z + (a * L + b * L * Complex.I)) = F z := fun a b z ↦
    congrArg A (hred a b z)
  have hcell : ∀ z : ℂ, -1 < z.re → z.re < L → -L / 2 - 1 < z.im → z.im < L / 2 →
      F z = A₁ z := by
    intro z a1 a2 a3 a4
    have fa : ⌊z.re / L⌋ = if z.re < 0 then -1 else 0 := by
      rw [Int.floor_eq_iff]
      split_ifs with h <;> push_cast <;> constructor <;>
        first
        | (rw [le_div_iff₀ hLpos]; linarith)
        | (rw [div_lt_iff₀ hLpos]; linarith)
    have fb : ⌊z.im / L + 1 / 2⌋ = if z.im < -L / 2 then -1 else 0 := by
      rw [Int.floor_eq_iff]
      have hdiv : z.im / L * L = z.im := div_mul_cancel₀ _ hLpos.ne'
      split_ifs with h <;> push_cast <;> constructor <;> nlinarith
    show A (red z) = A z
    by_cases hb : z.im < -L / 2
    · have hred' : red z = if z.re < 0 then z + L + L * Complex.I else z + L * Complex.I := by
        simp only [red, fa, fb, if_pos hb]
        split_ifs <;> push_cast <;> ring
      rw [hred']
      split_ifs with h
      · refine (h2 (z + L) ?_ ?_ ?_ ?_).trans (h1 z (by linarith) (by linarith)) <;> simp <;>
          linarith
      · exact h2 z (by linarith) (by linarith) (by linarith) (by linarith)
    · have hred' : red z = if z.re < 0 then z + L else z := by
        simp only [red, fa, fb, if_neg hb]
        split_ifs <;> simp
      rw [hred']
      split_ifs with h
      · exact h1 z (by linarith) (by linarith)
      · rfl
  refine ⟨F, hper, hcell, fun z hz ↦ ?_⟩
  set a := ⌊z.re / L⌋ with ha
  set b := ⌊z.im / L + 1 / 2⌋ with hb
  set c : ℂ := a * L + b * L * Complex.I with hc
  have hcre : c.re = a * L := by simp [hc]
  have hcim : c.im = b * L := by simp [hc]
  have a1 := Int.floor_le (z.re / L)
  have a2 := Int.lt_floor_add_one (z.re / L)
  have b1 := Int.floor_le (z.im / L + 1 / 2)
  have b2 := Int.lt_floor_add_one (z.im / L + 1 / 2)
  rw [← ha] at a1 a2
  rw [← hb] at b1 b2
  rw [le_div_iff₀ hLpos] at a1
  rw [div_lt_iff₀ hLpos] at a2
  have hdiv : z.im / L * L = z.im := div_mul_cancel₀ _ hLpos.ne'
  let W : Set ℂ := {y | -1 < y.re - c.re} ∩ {y | y.re - c.re < L} ∩
    ({y | -L / 2 - 1 < y.im - c.im} ∩ {y | y.im - c.im < L / 2})
  have hW : IsOpen W := by
    have hr := Complex.continuous_re.sub (continuous_const (y := c.re))
    have hi := Complex.continuous_im.sub (continuous_const (y := c.im))
    exact ((isOpen_lt continuous_const hr).inter (isOpen_lt hr continuous_const)).inter
      ((isOpen_lt continuous_const hi).inter (isOpen_lt hi continuous_const))
  have hzW : z ∈ W := ⟨⟨show -1 < z.re - c.re by linarith, show z.re - c.re < L by linarith⟩,
    show -L / 2 - 1 < z.im - c.im by nlinarith, show z.im - c.im < L / 2 by nlinarith⟩
  refine hflat.comap (f := fun y ↦ y - c) (S := {z}) hW (singleton_subset_iff.2 ⟨hzW, hz a b⟩)
    (contDiff_id.sub contDiff_const).contMDiff.contMDiffOn (fun y hy v ↦ ?_) z rfl
  obtain ⟨⟨w1, w2⟩, w3, w4⟩ := hy
  have hsh : F y = A (y - c) := by
    rw [← hper (-a) (-b) y,
      show y + (((-a : ℤ) : ℂ) * L + ((-b : ℤ) : ℂ) * L * Complex.I) = y - c by
      simp [hc]; ring]
    exact hcell (y - c) (by simpa using w1) (by simpa using w2) (by simpa using w3)
      (by simpa using w4)
  rw [mfderiv_eq_fderiv, fderiv_sub_const, fderiv_fun_id]
  exact (congrArg (fun L : ℂ →ₗ[ℝ] _ ↦ L v) hsh :)

variable {s : ℕ} {L : ℝ}

/-- The centre of the `l`-th band. -/
def bandCentre (l : ℕ) : ℝ := 5 * (l + 1)

theorem five_le_abs_bandCentre_sub {k l : ℕ} (h : k ≠ l) :
    5 ≤ |bandCentre k - bandCentre l| := by
  have h1 : (1 : ℝ) ≤ |(k : ℝ) - l| := by
    have : (1 : ℤ) ≤ |(k : ℤ) - l| := Int.one_le_abs (by omega)
    exact_mod_cast this
  rw [bandCentre, bandCentre, show (5 : ℝ) * (k + 1) - 5 * (l + 1) = 5 * ((k : ℝ) - l) by ring,
    abs_mul, abs_of_pos (show (0 : ℝ) < 5 by norm_num)]
  linarith

theorem bandCentre_mem (hL : L = 5 * (s + 4)) (l : Fin (s + 1)) :
    5 ≤ bandCentre l ∧ bandCentre l ≤ L - 15 := by
  have h1 : ((l : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.lt_succ_iff.1 l.2
  have h0 : (0 : ℝ) ≤ (l : ℕ) := Nat.cast_nonneg _
  constructor <;> simp only [bandCentre] <;> linarith

/-- The generator of all bands at a height where they are steps. -/
def bandSpeed (U : Fin (s + 1) → Matrix (Fin n) (Fin n) ℂ) (θ : Fin (s + 1) → Fin n → ℝ) (x : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ∑ l : Fin (s + 1), deriv bandStep (x - bandCentre l) • arcGenerator (U l) (θ l)

/-- The generator of the full band. -/
def lastSpeed (U : Fin (s + 1) → Matrix (Fin n) (Fin n) ℂ) (θ : Fin (s + 1) → Fin n → ℝ) (x : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  deriv bandStep (x - bandCentre s) • arcGenerator (U (Fin.last s)) (θ (Fin.last s))

theorem lastSpeed_eq_zero (hL : L = 5 * (s + 4)) (U : Fin (s + 1) → Matrix (Fin n) (Fin n) ℂ)
    (θ : Fin (s + 1) → Fin n → ℝ) {x : ℝ} (hx : x ≤ 3 ∨ L - 12 ≤ x) :
    lastSpeed U θ x = 0 := by
  have h := bandCentre_mem hL (Fin.last s)
  rw [Fin.val_last] at h
  rw [lastSpeed, deriv_bandStep_of_one_lt_abs, zero_smul]
  rcases hx with hx | hx
  · rw [abs_of_neg] <;> linarith
  · rw [abs_of_pos] <;> linarith

/-- A periodic path in `SU(n)` carrying the form of all bands to that of the full band. -/
theorem exists_bandTransition (hL : L = 5 * (s + 4)) (U : Fin (s + 1) → Matrix (Fin n) (Fin n) ℂ)
    (θ : Fin (s + 1) → Fin n → ℝ) (hU : ∀ l, U l ∈ unitaryGroup (Fin n) ℂ)
    (hθ : ∀ l, ∑ j, θ l j = 0) {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q ∈ specialUnitaryGroup (Fin n) ℂ)
    (hrel : (List.ofFn fun l ↦ unitaryArc (U l) (θ l) 1).prod =
      Q * unitaryArc (U (Fin.last s)) (θ (Fin.last s)) 1 * Qᴴ) :
    ∃ g : ℝ → Matrix (Fin n) (Fin n) ℂ, Function.Periodic g L ∧
      (∀ x, g x ∈ specialUnitaryGroup (Fin n) ℂ) ∧ (∀ a b, ContDiff ℝ ∞ fun x ↦ g x a b) ∧
      ∀ x, -2 < x → x < L + 2 → ∀ a b, HasDerivAt (fun y ↦ g y a b)
        ((-(bandSpeed U θ x * g x) + g x * lastSpeed U θ x) a b) x := by
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hLpos : 0 < L := by linarith
  let φ : Fin (s + 1) → ℝ → ℝ := fun l x ↦ bandStep (x - bandCentre l)
  have hφs : ∀ l, ContDiff ℝ ∞ (φ l) := fun l ↦
    contDiff_bandStep.comp (contDiff_id.sub contDiff_const)
  have hφd : ∀ l x, deriv (φ l) x = deriv bandStep (x - bandCentre l) := fun l x ↦
    deriv_comp_sub_const bandStep _ x
  have hφsep : ∀ x l k, l < k → φ k x = 0 ∨ deriv (φ l) x = 0 := by
    intro x l k hlk
    have h5 : bandCentre l + 5 ≤ bandCentre k := by
      have : ((l : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast hlk
      simp only [bandCentre]
      linarith
    by_cases h : x - bandCentre k ≤ -1
    · exact .inl (bandStep_of_le h)
    · refine .inr ?_
      rw [hφd]
      refine deriv_bandStep_of_one_lt_abs (lt_of_lt_of_le ?_ (le_abs_self _))
      linarith
  obtain ⟨Ft, hFtm, hFts, hFtd, hFt0, hFt1⟩ := exists_orderedArcs U θ φ hU hθ hφs hφsep
  let Fb : ℝ → Matrix (Fin n) (Fin n) ℂ := fun x ↦
    unitaryArc (U (Fin.last s)) (θ (Fin.last s)) (φ (Fin.last s) x)
  let g : ℝ → Matrix (Fin n) (Fin n) ℂ := fun x ↦ (Ft x)ᴴ * Q * Fb x
  have hgm : ∀ x, g x ∈ specialUnitaryGroup (Fin n) ℂ := fun x ↦ by
    obtain ⟨hu, hd⟩ := mem_specialUnitaryGroup_iff.1 (hFtm x)
    exact mul_mem (mul_mem (mem_specialUnitaryGroup_iff.2
      ⟨Unitary.star_mem hu, by simp [det_conjTranspose, hd]⟩) hQ) (unitaryArc_mem (hU _) (hθ _) _)
  have hgQ : ∀ x, (x ≤ 3 ∨ L - 12 ≤ x) → g x = Q := by
    rintro x (hx | hx)
    · have h0 : ∀ l, φ l x = 0 := fun l ↦ bandStep_of_le (by linarith [bandCentre_mem hL l])
      simp [g, Fb, hFt0 x h0, h0, unitaryArc_zero (hU _)]
    · have h1 : ∀ l, φ l x = 1 := fun l ↦ bandStep_of_ge (by linarith [bandCentre_mem hL l])
      have hD : (unitaryArc (U (Fin.last s)) (θ (Fin.last s)) 1)ᴴ *
          unitaryArc (U (Fin.last s)) (θ (Fin.last s)) 1 = 1 :=
        mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 (unitaryArc_mem (hU _) (hθ _) _)).1
      have hQQ : Qᴴ * Q = 1 := mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 hQ).1
      simp only [g, Fb, hFt1 x h1, h1, hrel, conjTranspose_mul, conjTranspose_conjTranspose,
        mul_assoc]
      rw [← mul_assoc Qᴴ Q, hQQ, one_mul, hD, mul_one]
  have hgs : ∀ a b, ContDiff ℝ ∞ fun x ↦ g x a b := by
    intro a b
    simp only [g, Fb, Matrix.mul_apply, conjTranspose_apply]
    exact ContDiff.sum fun c _ ↦ (ContDiff.sum fun d _ ↦
      (Complex.conjCLE.toContinuousLinearMap.contDiff.comp (hFts d a)).mul contDiff_const).mul
        ((contDiff_unitaryArc c b).comp (hφs _))
  let gp : ℝ → Matrix (Fin n) (Fin n) ℂ := fun x ↦ g (x - ⌊x / L⌋ * L)
  have hgp : ∀ (x : ℝ) (k : ℤ), -2 < x - k * L → x - k * L < L + 2 → gp x = g (x - k * L) := by
    intro x k h1 h2
    have hf1 : ⌊x / L⌋ * L ≤ x := (le_div_iff₀ hLpos).1 (Int.floor_le (x / L))
    have hf2 : x < (⌊x / L⌋ + 1) * L := (div_lt_iff₀ hLpos).1 (Int.lt_floor_add_one (x / L))
    rcases lt_trichotomy ⌊x / L⌋ k with hlt | heq | hgt
    · have hk2 : k ≤ ⌊x / L⌋ + 1 := by
        by_contra hne
        have : (⌊x / L⌋ : ℝ) + 2 ≤ k := by exact_mod_cast (by omega : ⌊x / L⌋ + 2 ≤ k)
        nlinarith
      have hkk : (k : ℝ) = ⌊x / L⌋ + 1 := by exact_mod_cast (by omega : k = ⌊x / L⌋ + 1)
      simp only [gp]
      rw [hgQ _ (.inr (by rw [hkk] at h1; linarith)), hgQ _ (.inl (by rw [hkk]; linarith))]
    · simp [gp, heq]
    · have hk2 : ⌊x / L⌋ ≤ k + 1 := by
        by_contra hne
        have : (k : ℝ) + 2 ≤ ⌊x / L⌋ := by exact_mod_cast (by omega : k + 2 ≤ ⌊x / L⌋)
        nlinarith
      have hkk : (⌊x / L⌋ : ℝ) = k + 1 := by exact_mod_cast (by omega : ⌊x / L⌋ = k + 1)
      simp only [gp]
      rw [hgQ _ (.inl (by rw [hkk]; linarith)), hgQ _ (.inr (by rw [hkk] at hf1; linarith))]
  refine ⟨gp, fun x ↦ ?_, fun x ↦ hgm _, fun a b ↦ contDiff_iff_contDiffAt.2 fun x ↦ ?_,
    fun x hx1 hx2 a b ↦ ?_⟩
  · simp only [gp, add_div, div_self hLpos.ne', Int.floor_add_one, Int.cast_add, Int.cast_one]
    congr 1
    ring
  · have hf1 := (le_div_iff₀ hLpos).1 (Int.floor_le (x / L))
    have hf2 := (div_lt_iff₀ hLpos).1 (Int.lt_floor_add_one (x / L))
    refine ((hgs a b).comp (contDiff_id.sub (contDiff_const (c := (⌊x / L⌋ : ℝ) * L)))
      ).contDiffAt.congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds
        (show ⌊x / L⌋ * L - 2 < x by linarith)
        (show x < (⌊x / L⌋ + 1) * L + 2 by linarith)) fun y hy ↦ ?_)
    show gp y a b = g (y - ⌊x / L⌋ * L) a b
    rw [hgp y ⌊x / L⌋ (by linarith [hy.1]) (by linarith [hy.2])]
  · have he : (fun y ↦ gp y a b) =ᶠ[𝓝 x] fun y ↦ g y a b :=
      eventually_of_mem (Ioo_mem_nhds hx1 hx2) fun y hy ↦ by
        simpa using congrFun (congrFun (hgp y 0 (by simpa using hy.1) (by simpa using hy.2)) a) b
    rw [show gp x = g x by simpa using hgp x 0 (by simpa using hx1) (by simpa using hx2)]
    refine HasDerivAt.congr_of_eventuallyEq ?_ he
    have hDc : (bandSpeed U θ x)ᴴ = -bandSpeed U θ x := by
      simp [bandSpeed, conjTranspose_sum, conjTranspose_smul, conjTranspose_arcGenerator]
    have hFd : ∀ c d, HasDerivAt (fun y ↦ Ft y c d) ((Ft x * bandSpeed U θ x) c d) x := fun c d ↦
      by simpa [bandSpeed, hφd] using hFtd x c d
    have hc : ∀ d, HasDerivAt (fun y ↦ ((Ft y)ᴴ * Q) a d)
        (((Ft x * bandSpeed U θ x)ᴴ * Q) a d) x := by
      intro d
      simp only [Matrix.mul_apply, conjTranspose_apply]
      exact HasDerivAt.fun_sum fun e _ ↦
        ((Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x
          (hFd e a)).mul_const _)
    have h := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin n))) fun d _ ↦
      HasDerivAt.fun_mul (hc d) (hasDerivAt_unitaryArc_comp (θ := θ (Fin.last s))
        (hU (Fin.last s))
        (((hφs (Fin.last s)).differentiable (by simp)) x).hasDerivAt d b)
    have e : -(bandSpeed U θ x * g x) + g x * lastSpeed U θ x =
        (Ft x * bandSpeed U θ x)ᴴ * Q * Fb x +
          (Ft x)ᴴ * Q * (Fb x * (deriv (φ (Fin.last s)) x •
            arcGenerator (U (Fin.last s)) (θ (Fin.last s)))) := by
      simp [g, lastSpeed, hφd, conjTranspose_mul, hDc, mul_assoc]
    rw [e, Matrix.add_apply, Matrix.mul_apply (M := (Ft x * bandSpeed U θ x)ᴴ * Q),
      Matrix.mul_apply (M := (Ft x)ᴴ * Q), ← Finset.sum_add_distrib]
    exact h

/-- A map to `SU(n)` which is one away from the points on the axis and is prescribed, up to a
scalar, near each. -/
theorem exists_pointGauge (U : Fin s → Matrix (Fin n) (Fin n) ℂ)
    (hU : ∀ l, U l ∈ unitaryGroup (Fin n) ℂ) :
    ∃ G : ℂ → Matrix (Fin n) (Fin n) ℂ, (∀ a b, ContDiff ℝ ∞ fun z ↦ G z a b) ∧
      (∀ z, G z ∈ specialUnitaryGroup (Fin n) ℂ) ∧
      (∀ z : ℂ, (∀ l : Fin s, 1 ≤ |z.im| ∨ 1 ≤ |z.re - bandCentre l|) → G z = 1) ∧
      ∀ l : Fin s, ∃ c : ℂ, star c * c = 1 ∧
        ∀ z : ℂ, Complex.normSq (z - bandCentre l) ≤ 1 / 4 → G z = c • U l := by
  have hcor : ∀ l : Fin s, ∃ (V : Matrix (Fin n) (Fin n) ℂ) (η : Fin n → ℝ) (c : ℂ),
      V ∈ unitaryGroup (Fin n) ℂ ∧ ∑ j, η j = 0 ∧ star c * c = 1 ∧
        unitaryArc V η 1 = c • U l := fun l ↦ by
    obtain ⟨c, hc, hcU⟩ := exists_smul_mem_specialUnitaryGroup (hU l)
    obtain ⟨V, η, hV, hη, h⟩ := exists_unitaryArc_eq hcU
    exact ⟨V, η, c, hV, hη, hc, h⟩
  choose V η cst hV hη hcst hVU using hcor
  let β : Fin s → ℂ → ℝ := fun l z ↦
    1 - Real.smoothTransition ((Complex.normSq (z - bandCentre l) - 1 / 4) * 4)
  have hfar : ∀ (l : Fin s) (z : ℂ), (1 ≤ |z.im| ∨ 1 ≤ |z.re - bandCentre l|) → β l z = 0 := by
    intro l z hz
    have h : 1 / 2 ≤ Complex.normSq (z - bandCentre l) := by
      rw [Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
      rcases hz with h | h <;>
        nlinarith [abs_mul_abs_self z.im, abs_mul_abs_self (z.re - bandCentre l)]
    simp only [β, Real.smoothTransition.one_of_one_le
      (show 1 ≤ (Complex.normSq (z - bandCentre l) - 1 / 4) * 4 by linarith), sub_self]
  have hβs : ∀ l, ContDiff ℝ ∞ (β l) := fun l ↦ by
    have : β l = fun z ↦ 1 - Real.smoothTransition
        (((z - (bandCentre l : ℂ)).re * (z - (bandCentre l : ℂ)).re +
          (z - (bandCentre l : ℂ)).im * (z - (bandCentre l : ℂ)).im - 1 / 4) * 4) := by
      funext z
      simp only [β, Complex.normSq_apply]
    rw [this]
    have hre := Complex.reCLM.contDiff (n := ∞).comp
      (contDiff_id.sub (contDiff_const (c := (bandCentre l : ℂ))))
    have him := Complex.imCLM.contDiff (n := ∞).comp
      (contDiff_id.sub (contDiff_const (c := (bandCentre l : ℂ))))
    exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
      ((((hre.mul hre).add (him.mul him)).sub contDiff_const).mul contDiff_const))
  let G : ℂ → Matrix (Fin n) (Fin n) ℂ := fun z ↦
    1 + ∑ l, (unitaryArc (V l) (η l) (β l z) - 1)
  have hone : ∀ z, (∀ l, β l z = 0) → G z = 1 := fun z hz ↦ by
    simp [G, hz, unitaryArc_zero (hV _)]
  have heq : ∀ (l : Fin s) (z : ℂ), |z.re - bandCentre l| < 2 →
      G z = unitaryArc (V l) (η l) (β l z) := by
    intro l z hz
    simp only [G]
    rw [Finset.sum_eq_single l (fun k _ hk ↦ ?_) (by simp), add_sub_cancel]
    rw [hfar k z (.inr ?_), unitaryArc_zero (hV k), sub_self]
    have h5 := five_le_abs_bandCentre_sub (Fin.val_ne_of_ne hk)
    have h3 := abs_sub_le (bandCentre k) z.re (bandCentre l)
    rw [abs_sub_comm (bandCentre k) z.re] at h3
    linarith
  refine ⟨G, fun a b ↦ ?_, fun z ↦ ?_, fun z hz ↦ hone z fun l ↦ hfar l z (hz l),
    fun l ↦ ⟨cst l, hcst l, fun z hz ↦ ?_⟩⟩
  · simp only [G, Matrix.add_apply, Matrix.sum_apply, Matrix.sub_apply]
    exact contDiff_const.add
      (ContDiff.sum fun l _ ↦ ((contDiff_unitaryArc a b).comp (hβs l)).sub contDiff_const)
  · by_cases h : ∃ l : Fin s, |z.re - bandCentre l| < 2
    · obtain ⟨l, hl⟩ := h
      rw [heq l z hl]
      exact unitaryArc_mem (hV l) (hη l) _
    · push Not at h
      rw [hone z fun l ↦ hfar l z (.inr (by linarith [h l]))]
      exact one_mem _
  · have h2 : |z.re - bandCentre l| < 2 := by
      rw [Complex.normSq_apply] at hz
      simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        sub_zero] at hz
      rw [abs_lt]
      constructor <;> nlinarith [mul_self_nonneg (z.re - bandCentre l + 2),
        mul_self_nonneg (z.re - bandCentre l - 2), mul_self_nonneg z.im]
    rw [heq l z h2, show β l z = 1 by
      simp only [β, Real.smoothTransition.zero_of_nonpos
        (show (Complex.normSq (z - bandCentre l) - 1 / 4) * 4 ≤ 0 by linarith), sub_zero], hVU]

/-- A flat form on the plane with periods `L` and `L i`, with diagonal residue at the band
centres below `s`; it vanishes about the corner of the period cell, and near its lower edge when
the last generator is zero. -/
theorem exists_periodicForm (hL : L = 5 * (s + 4)) (U : Fin (s + 1) → Matrix (Fin n) (Fin n) ℂ)
    (θ : Fin (s + 1) → Fin n → ℝ) (hU : ∀ l, U l ∈ unitaryGroup (Fin n) ℂ)
    (hθ : ∀ l, ∑ j, θ l j = 0) {Q : Matrix (Fin n) (Fin n) ℂ}
    (hQ : Q ∈ specialUnitaryGroup (Fin n) ℂ)
    (hrel : (List.ofFn fun l ↦ unitaryArc (U l) (θ l) 1).prod =
      Q * unitaryArc (U (Fin.last s)) (θ (Fin.last s)) 1 * Qᴴ) :
    ∃ F : MatrixOneForm 𝓘(ℝ, ℂ) ℂ n,
      (∀ (a b : ℤ) (z : ℂ), F (z + (a * L + b * L * Complex.I)) = F z) ∧
      IsFlatFormOn F
        {z | ∀ (l : Fin s) (a b : ℤ), z ≠ bandCentre l + (a * L + b * L * Complex.I)} ∧
      (∀ (l : Fin s) (z : ℂ), Complex.normSq z < 1 / 4 → ∀ w : ℂ,
        F ((bandCentre l : ℂ) + z) w = diagonal fun j ↦
          ((-(w / z).im / (2 * Real.pi) * θ l.castSucc j : ℝ) : ℂ) * Complex.I) ∧
      (∀ z : ℂ, |z.re| < 1 → |z.im + L / 2| < 1 → F z = 0) ∧
      (θ (Fin.last s) = 0 → ∀ z : ℂ, |z.im + L / 2| < 1 → F z = 0) := by
  obtain ⟨ν, hν0, hνzero, hνtop, hνp⟩ := exists_bandForm
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  have hLpos : 0 < L := by linarith
  let ctr : Fin (s + 1) → ℝ := fun l ↦ bandCentre l
  let μ : Fin (s + 1) → ℂ → ℂ →L[ℝ] ℝ := Fin.lastCases
    (fun z ↦ deriv bandStep (z.re - bandCentre s) • Complex.reCLM)
    (fun l z ↦ ν (z - bandCentre l))
  have hμlast : ∀ z, μ (Fin.last s) z =
      deriv bandStep (z.re - bandCentre s) • Complex.reCLM := fun z ↦ by simp [μ]
  have hμcast : ∀ (l : Fin s) z, μ l.castSucc z = ν (z - bandCentre l) := fun l z ↦ by simp [μ]
  have hμzero : ∀ l (z : ℂ), 2 ≤ |z.re - ctr l| → μ l z = 0 := by
    intro l z hz
    refine Fin.lastCases ?_ (fun i hz ↦ ?_) l hz
    · intro hz
      rw [hμlast, deriv_bandStep_of_one_lt_abs (by simp [ctr] at hz; linarith), zero_smul]
    · rw [hμcast]
      exact hνzero _ (.inl (by simpa [ctr] using hz))
  obtain ⟨A₀, hA₀, hflat₀⟩ := exists_bandSum U θ hU hθ μ ctr
    (fun k l h ↦ five_le_abs_bandCentre_sub (Fin.val_ne_of_ne h)) hμzero
    {z | ∀ l : Fin s, z ≠ bandCentre l} <| by
    intro l z hz _
    refine Fin.lastCases ?_ (fun i ↦ ?_) l
    · refine ⟨univ, fun y ↦ bandStep (y.re - bandCentre s), isOpen_univ, mem_univ z,
        ((contDiff_bandStep.comp (Complex.reCLM.contDiff.sub contDiff_const))).contDiffOn,
        fun y _ ↦ ?_⟩
      have h := (contDiff_bandStep.differentiable (by simp)
        (y.re - bandCentre s)).hasDerivAt.comp_hasFDerivAt y
        (Complex.reCLM.hasFDerivAt.sub_const (bandCentre s))
      rw [hμlast]
      exact h.fderiv
    · obtain ⟨W, Φ, hW, hzW, hΦ, hd⟩ := hνp (z - bandCentre i) (sub_ne_zero.2 (hz i))
      refine ⟨(fun y ↦ y - (bandCentre i : ℂ)) ⁻¹' W, fun y ↦ Φ (y - bandCentre i),
        hW.preimage (continuous_sub_right _), hzW,
        hΦ.comp (contDiff_id.sub contDiff_const).contDiffOn fun y hy ↦ hy, fun y hy ↦ ?_⟩
      rw [hμcast, fderiv_comp_sub, hd _ hy]
  obtain ⟨g, hgp, hgm, hgs, hgd⟩ := exists_bandTransition hL U θ hU hθ hQ hrel
  obtain ⟨G₁, hG₁s, hG₁m, hG₁p, hG₁0, hG₁1⟩ := exists_periodicSpread hLpos hgs hgp hgm
  obtain ⟨G₂, hG₂s, hG₂m, hG₂one, hG₂eq⟩ :=
    exists_pointGauge (fun l ↦ U l.castSucc) fun l ↦ hU l.castSucc
  let G : ℂ → Matrix (Fin n) (Fin n) ℂ := fun z ↦ G₁ z * G₂ z
  have hGs : ∀ a b, ContDiff ℝ ∞ fun z ↦ G z a b := by
    intro a b
    simp only [G, Matrix.mul_apply]
    exact ContDiff.sum fun c _ ↦ (hG₁s a c).mul (hG₂s c b)
  have hflat₁ : IsFlatFormOn (gaugeTransform G A₀) {z | ∀ l : Fin s, z ≠ bandCentre l} :=
    hflat₀.gaugeTransform isOpen_univ (subset_univ _) (fun a b ↦ (hGs a b).contMDiff.contMDiffOn)
      fun z _ ↦ mul_mem (hG₁m z) (hG₂m z)
  have hdiff : ∀ {z : ℂ} {T : Matrix (Fin n) (Fin n) ℂ}, G =ᶠ[𝓝 z] (fun _ ↦ T) → ∀ w : ℂ,
      matrixDifferential 𝓘(ℝ, ℂ) G z w = 0 := by
    intro z T hT w
    ext a b
    have h : (fun y ↦ G y a b) =ᶠ[𝓝 z] fun _ ↦ T a b :=
      hT.mono fun y hy ↦ congrFun (congrFun hy a) b
    rw [matrixDifferential_complex_apply, h.fderiv_eq]
    simp
  have hbot : ∀ z : ℂ, -2 < z.re → z.re < L + 2 → (z.im ≤ -2 ∨ 5 ≤ z.im) →
      ∀ w : ℂ, gaugeTransform G A₀ z w = w.re • lastSpeed U θ z.re := by
    intro z hz1 hz2 hy w
    rw [gaugeTransform_complex_apply, hA₀]
    rcases hy with hy | hy
    · have hG1 : G =ᶠ[𝓝 z] fun _ ↦ 1 := eventually_of_mem
        ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds
          (show z.im < -1 by linarith)) fun y hy ↦ by
          have hy' : y.im < -1 := hy
          simp only [G, hG₁0 y (by linarith), hG₂one y fun l ↦
            .inl (by rw [abs_of_neg (by linarith)]; linarith), mul_one]
      rw [hdiff hG1, hG1.self_of_nhds, add_zero, conjTranspose_one, one_mul, mul_one,
        Fin.sum_univ_castSucc, hμlast]
      simp only [hμcast, hνzero _ (.inr (show (z - ((_ : ℝ) : ℂ)).im ≤ -2 by simpa using hy)),
        _root_.zero_apply, zero_smul, Finset.sum_const_zero, zero_add, lastSpeed]
      simp [smul_smul, mul_comm]
    · have hG1 : G =ᶠ[𝓝 z] fun y ↦ g y.re := by
        refine eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
            (show 4 < z.im by linarith)) fun y hy ↦ ?_
        have hy4 : 4 < y.im := hy
        simp only [G, hG₁1 y hy4.le, hG₂one y fun l ↦
          .inl (by rw [abs_of_pos (by linarith)]; linarith), mul_one]
      have hsum : ∑ l, μ l z w • arcGenerator (U l) (θ l) = w.re • bandSpeed U θ z.re := by
        rw [bandSpeed, Finset.smul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [smul_smul]
        congr 1
        refine Fin.lastCases ?_ (fun i ↦ ?_) l
        · rw [hμlast]
          simp [mul_comm]
        · rw [hμcast, hνtop _ (by simp; linarith)]
          simp [mul_comm]
      have hd : matrixDifferential 𝓘(ℝ, ℂ) G z w =
          w.re • (-(bandSpeed U θ z.re * g z.re) + g z.re * lastSpeed U θ z.re) := by
        ext a b
        have h : (fun y ↦ G y a b) =ᶠ[𝓝 z] fun y ↦ g y.re a b :=
          hG1.mono fun y hy ↦ congrFun (congrFun hy a) b
        rw [matrixDifferential_complex_apply, h.fderiv_eq,
          show fderiv ℝ (fun y : ℂ ↦ g y.re a b) z = _ from
            ((hgd z.re hz1 hz2 a b).hasFDerivAt.comp z Complex.reCLM.hasFDerivAt).fderiv]
        simp
      rw [hsum, hd, hG1.self_of_nhds, smul_mul_assoc, ← smul_add, add_neg_cancel_left,
        mul_smul_comm, ← mul_assoc,
        show (g z.re)ᴴ * g z.re = 1 from
          mem_unitaryGroup_iff'.1 (mem_specialUnitaryGroup_iff.1 (hgm _)).1, one_mul]
  have h1 : ∀ z : ℂ, -2 < z.re → z.re < 2 →
      gaugeTransform G A₀ (z + L) = gaugeTransform G A₀ z := by
    intro z hz1 hz2
    refine gaugeTransform_eq_of_eventuallyEq (c := (L : ℂ)) ?_ ?_
    · refine LinearMap.ext fun (w : ℂ) ↦ ?_
      show A₀ (z + L) w = A₀ z w
      rw [hA₀, hA₀]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hb := bandCentre_mem hL l
      rw [hμzero l z, hμzero l (z + L)] <;> simp only [ctr, Complex.add_re, Complex.ofReal_re]
      · rw [abs_of_pos] <;> linarith
      · rw [abs_of_neg] <;> linarith
    · refine eventually_of_mem (((isOpen_Ioo (a := (-2 : ℝ)) (b := 2)).preimage
        Complex.continuous_re).mem_nhds ⟨hz1, hz2⟩) fun y hy ↦ ?_
      have hy' : -2 < y.re ∧ y.re < 2 := hy
      simp only [G, hG₁p]
      rw [hG₂one, hG₂one] <;> intro l <;> have hb := bandCentre_mem hL l.castSucc <;>
        rw [Fin.val_castSucc] at hb
      · exact .inr (by rw [abs_of_neg] <;> linarith)
      · refine .inr ?_
        simp only [Complex.add_re, Complex.ofReal_re]
        rw [abs_of_pos] <;> linarith
  have h2 : ∀ z : ℂ, -2 < z.re → z.re < L + 2 → -L / 2 - 1 < z.im → z.im < -L / 2 + 1 →
      gaugeTransform G A₀ (z + L * Complex.I) = gaugeTransform G A₀ z := by
    intro z a1 a2 a3 a4
    refine LinearMap.ext fun (w : ℂ) ↦ ?_
    have hre : (z + L * Complex.I).re = z.re := by simp
    have him : (z + L * Complex.I).im = z.im + L := by simp
    show gaugeTransform G A₀ (z + L * Complex.I) w = gaugeTransform G A₀ z w
    rw [hbot _ (by linarith) (by linarith) (.inr (by linarith)) w,
      hbot z a1 a2 (.inl (by linarith)) w, hre]
  obtain ⟨F, hper, hcell, hflat⟩ := exists_periodisation (by linarith) hflat₁ h1 h2
  refine ⟨F, hper, hflat.mono fun z hz a b l hl ↦ hz l a b (by rw [← hl]; ring),
    fun l z hz w ↦ ?_, fun z h1 h2 ↦ ?_, fun h0 z h2 ↦ ?_⟩
  · obtain ⟨c, hc, hcG⟩ := hG₂eq l
    have hb := bandCentre_mem hL l.castSucc
    rw [Fin.val_castSucc] at hb
    have hsq : z.re * z.re + z.im * z.im < 1 / 4 := by rwa [← Complex.normSq_apply]
    have hre : |z.re| < 1 := abs_lt.2
      ⟨by nlinarith [mul_self_nonneg (z.re + 1), mul_self_nonneg z.im],
      by nlinarith [mul_self_nonneg (z.re - 1), mul_self_nonneg z.im]⟩
    have him : |z.im| < 1 := abs_lt.2
      ⟨by nlinarith [mul_self_nonneg (z.im + 1), mul_self_nonneg z.re],
      by nlinarith [mul_self_nonneg (z.im - 1), mul_self_nonneg z.re]⟩
    rw [abs_lt] at hre him
    set q : ℂ := (bandCentre l : ℂ) + z with hq
    have hqre : q.re = bandCentre l + z.re := by simp [hq]
    have hqim : q.im = z.im := by simp [hq]
    refine (congrArg (fun L : ℂ →ₗ[ℝ] _ ↦ L w)
      (hcell q (by linarith) (by linarith) (by linarith) (by linarith))).trans ?_
    show gaugeTransform G A₀ q w = _
    have hG1 : G =ᶠ[𝓝 q] fun _ ↦ c • U l.castSucc := by
      refine eventually_of_mem ((isOpen_lt (Complex.continuous_normSq.comp
        (continuous_sub_right (bandCentre l : ℂ))) continuous_const).mem_nhds
          (show Complex.normSq (q - bandCentre l) < 1 / 4 by simpa [hq] using hz)) fun y hy ↦ ?_
      have hy' : Complex.normSq (y - bandCentre l) < 1 / 4 := hy
      have h1 : y.im ≤ 3 := by
        rw [Complex.normSq_apply] at hy'
        simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
          sub_zero] at hy'
        nlinarith [mul_self_nonneg (y.im - 3), mul_self_nonneg (y.re - bandCentre l)]
      simp only [G, hG₁0 y h1, hcG y hy'.le, one_mul]
    rw [gaugeTransform_complex_apply, hdiff hG1, hG1.self_of_nhds, hA₀,
      Finset.sum_eq_single l.castSucc (fun k _ hk ↦ ?_) (by simp), hμcast, hq,
      add_sub_cancel_left, hν0 z (by linarith) w, add_zero]
    · have hu : (U l.castSucc)ᴴ * U l.castSucc = 1 := mem_unitaryGroup_iff'.1 (hU _)
      simp only [arcGenerator, conjTranspose_smul, smul_mul_assoc, mul_smul_comm, mul_assoc, hu,
        mul_one]
      rw [smul_comm c, smul_smul c, mul_comm c, hc, one_smul, ← mul_assoc (U l.castSucc)ᴴ, hu,
        one_mul, ← diagonal_smul]
      congr 1
      funext j
      simp [mul_assoc]
    · rw [hμzero k q ?_]
      · simp
      have h5 := five_le_abs_bandCentre_sub
        (show (k : ℕ) ≠ (l : ℕ) from fun h ↦ hk (Fin.ext (by simpa using h)))
      have h3 := abs_sub_le (bandCentre k) q.re (bandCentre l)
      rw [hqre, show |bandCentre l + z.re - bandCentre l| = |z.re| by rw [add_sub_cancel_left],
        abs_sub_comm (bandCentre k) (bandCentre l + z.re)] at h3
      have hre' : |z.re| < 1 := abs_lt.2 hre
      simp only [ctr, hqre]
      linarith
  · refine LinearMap.ext fun (w : ℂ) ↦ ?_
    rw [abs_lt] at h1 h2
    refine (congrArg (fun L : ℂ →ₗ[ℝ] _ ↦ L w)
      (hcell z (by linarith) (by linarith) (by linarith) (by linarith))).trans ?_
    show gaugeTransform G A₀ z w = 0
    rw [hbot z (by linarith) (by linarith) (.inl (by linarith)) w,
      lastSpeed_eq_zero hL U θ (.inl (by linarith)), smul_zero]
  · refine LinearMap.ext fun (w : ℂ) ↦ ?_
    rw [abs_lt] at h2
    have a1 := (le_div_iff₀ hLpos).1 (Int.floor_le (z.re / L))
    have a2 := (div_lt_iff₀ hLpos).1 (Int.lt_floor_add_one (z.re / L))
    set y : ℂ := z + (((-⌊z.re / L⌋ : ℤ) : ℂ) * L + ((0 : ℤ) : ℂ) * L * Complex.I) with hy
    have hyre : y.re = z.re - ⌊z.re / L⌋ * L := by simp [hy]; ring
    have hyim : y.im = z.im := by simp [hy]
    refine (congrArg (fun L : ℂ →ₗ[ℝ] _ ↦ L w) ((hper (-⌊z.re / L⌋) 0 z).symm.trans
      (hcell y (by linarith) (by linarith) (by linarith) (by linarith)))).trans ?_
    show gaugeTransform G A₀ y w = 0
    rw [hbot y (by linarith) (by linarith) (.inl (by linarith)) w]
    simp [lastSpeed, arcGenerator, h0]

end Canon

end
