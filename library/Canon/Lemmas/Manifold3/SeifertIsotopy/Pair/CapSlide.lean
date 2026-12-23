/-
Sliding an arc of the rim of a thick disc across the disc.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Pair.HalfDiscPush
import Mathlib.Analysis.Complex.Circle

/-!
# Sliding a cap of a rim

The rim of a thick disc is cut at the two points of equal real part in some rotation into two
caps. An isotopy carries either cap onto the other and fixes every closed set that meets the disc
only at the two points: the disc is a half disc in the coordinates of a Möbius map.

## Main results

* `Manifold3.SeifertIsotopy.exists_isotopicThrough_cap`
-/

open Set Function Topology Metric
open scoped ComplexConjugate

noncomputable section

namespace Manifold3.SeifertIsotopy

open HalfDiscPush (chordHeight halfDisc)

/-- The fold of the half disc onto the disc, the diameter onto the right half circle. -/
def capFold (x y : ℝ) : ℂ :=
  ⟨chordHeight x - 2 * y, x⟩

/-- The Möbius map of the disc that moves `± I` to the points of real part `2r / (1 + r²)`. -/
def capMove (r : ℝ) (z : ℂ) : ℂ :=
  (z + r) / (1 + r * z)

theorem one_add_mul_ne_zero {r : ℝ} (hr : |r| < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 + (r : ℂ) * z ≠ 0 := fun h => by
  have h1 : ‖(r : ℂ) * z‖ = 1 := by
    rw [show (r : ℂ) * z = -1 by linear_combination h, norm_neg, norm_one]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
  nlinarith [abs_nonneg r, norm_nonneg z]

theorem capMove_data {r : ℝ} (hr : |r| < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖capMove r z‖ ≤ 1 ∧ (‖z‖ = 1 → ‖capMove r z‖ = 1) ∧ (‖capMove r z‖ = 1 → ‖z‖ = 1) := by
  have hne := one_add_mul_ne_zero hr hz
  have hpos : 0 < ‖1 + (r : ℂ) * z‖ := norm_pos_iff.2 hne
  have hid : ‖1 + (r : ℂ) * z‖ ^ 2 - ‖z + r‖ ^ 2 = (1 - r ^ 2) * (1 - ‖z‖ ^ 2) := by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re,
      Complex.one_im]
    ring
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith [abs_lt.1 hr]
  have hz2 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  rw [capMove, norm_div, div_le_one hpos, div_eq_one_iff_eq hpos.ne']
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · nlinarith [norm_nonneg (z + (r : ℂ)), mul_nonneg hr2.le hz2]
  · rw [h] at hid
    nlinarith [norm_nonneg (z + (r : ℂ))]
  · rw [h, sub_self, eq_comm, mul_eq_zero, or_iff_right hr2.ne'] at hid
    nlinarith [norm_nonneg z]

/-- On the circle the map keeps the side of the two marked points. -/
theorem capMove_re {r : ℝ} (hr : |r| < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ k : ℝ, 0 < k ∧ (capMove r z).re - 2 * r / (1 + r ^ 2) = k * z.re := by
  have hne := one_add_mul_ne_zero hr hz.le
  have hn : 0 < Complex.normSq (1 + (r : ℂ) * z) := Complex.normSq_pos.2 hne
  have h1 : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  have hr2 : 0 < 1 - r ^ 2 := by nlinarith [abs_lt.1 hr]
  refine ⟨(1 - r ^ 2) ^ 2 / ((1 + r ^ 2) * Complex.normSq (1 + (r : ℂ) * z)), by positivity, ?_⟩
  rw [capMove, Complex.div_re]
  set N := Complex.normSq (1 + (r : ℂ) * z) with hN
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im] at hN ⊢
  field_simp
  rw [hN]
  linear_combination (r * (1 + r ^ 2) - 2 * r ^ 3) * h1

/-- The maps of opposite parameters are inverse off the pole, and avoid each other's poles. -/
theorem capMove_capMove {r : ℝ} (hr : |r| < 1) {z : ℂ} (hz : 1 + (r : ℂ) * z ≠ 0) :
    1 + ((-r : ℝ) : ℂ) * capMove r z ≠ 0 ∧ capMove (-r) (capMove r z) = z := by
  have h2 : (1 - (r : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast (by nlinarith [abs_lt.1 hr] : (0 : ℝ) < 1 - r ^ 2).ne'
  have hd : 1 + ((-r : ℝ) : ℂ) * capMove r z = (1 - (r : ℂ) ^ 2) / (1 + r * z) := by
    rw [capMove, eq_div_iff hz, add_mul, mul_assoc, div_mul_cancel₀ _ hz]
    push_cast
    ring
  have hn : capMove r z + ((-r : ℝ) : ℂ) = z * (1 - (r : ℂ) ^ 2) / (1 + r * z) := by
    rw [capMove, eq_div_iff hz, add_mul, div_mul_cancel₀ _ hz]
    push_cast
    ring
  refine ⟨hd ▸ div_ne_zero h2 hz, ?_⟩
  show (capMove r z + _) / _ = z
  rw [hd, hn, div_div_div_cancel_right₀ hz, mul_div_assoc, div_self h2, mul_one]

/-- The Möbius map and its inverse off their poles. -/
def capChart {r : ℝ} (hr : |r| < 1) : OpenPartialHomeomorph ℂ ℂ where
  toFun := capMove r
  invFun := capMove (-r)
  source := {z | 1 + (r : ℂ) * z ≠ 0}
  target := {z | 1 + ((-r : ℝ) : ℂ) * z ≠ 0}
  map_source' z hz := (capMove_capMove hr hz).1
  map_target' z hz := by
    simpa using (capMove_capMove (r := -r) (by rwa [abs_neg]) hz).1
  left_inv' z hz := (capMove_capMove hr hz).2
  right_inv' z hz := by simpa using (capMove_capMove (r := -r) (by rwa [abs_neg]) hz).2
  open_source := isOpen_ne_fun (by fun_prop) continuous_const
  open_target := isOpen_ne_fun (by fun_prop) continuous_const
  continuousOn_toFun := ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => hz
  continuousOn_invFun := ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => hz

/-- **A cap of the rim slides across the disc.** -/
theorem exists_isotopicThrough_cap {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    {d : ℂ × ℝ → M} (hd : IsOpenEmbedding d) {C : Set M} (hC : IsClosed C) (ζ : Circle) {c : ℝ}
    (hc : c ∈ Ioo (-1 : ℝ) 1)
    (hCd : ∀ z : ℂ, ‖z‖ ≤ 1 → d (z, 0) ∈ C → ‖z‖ = 1 ∧ (conj (ζ : ℂ) * z).re = c) :
    ∃ f : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ f 1 ∧ EqOn f id C ∧
      ∀ z : ℂ, ‖z‖ = 1 → c ≤ (conj (ζ : ℂ) * z).re →
        ∃ w : ℂ, ‖w‖ = 1 ∧ (conj (ζ : ℂ) * w).re ≤ c ∧ f (d (z, 0)) = d (w, 0) := by
  obtain ⟨r, hr, hrc⟩ : ∃ r : ℝ, |r| < 1 ∧ 2 * r / (1 + r ^ 2) = c := by
    have hf : Continuous fun r : ℝ => 2 * r / (1 + r ^ 2) :=
      Continuous.div (by fun_prop) (by fun_prop) fun r => by positivity
    obtain ⟨r, hr, hrc⟩ := intermediate_value_Ioo (show (-1 : ℝ) ≤ 1 by norm_num) hf.continuousOn
      (show c ∈ Ioo _ _ by norm_num; exact hc)
    exact ⟨r, abs_lt.2 hr, hrc⟩
  have hfold : ∀ x y : ℝ, (x, y) ∈ halfDisc →
      ‖capFold x y‖ ≤ 1 ∧ (‖capFold x y‖ = 1 → y = 0 ∨ y = chordHeight x) := by
    rintro x y ⟨⟨hx, hx'⟩, hy, hy'⟩
    have hsq : chordHeight x ^ 2 = 1 - x ^ 2 := Real.sq_sqrt (by nlinarith)
    have hn : ‖capFold x y‖ ^ 2 = 1 - 4 * (y * (chordHeight x - y)) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [capFold]
      linear_combination hsq
    refine ⟨?_, fun h => ?_⟩
    · nlinarith [norm_nonneg (capFold x y), mul_nonneg hy (sub_nonneg.2 hy')]
    · rw [h, one_pow] at hn
      rcases mul_eq_zero.1 (show y * (chordHeight x - y) = 0 by linarith) with h' | h'
      · exact Or.inl h'
      · exact Or.inr (by linarith)
  have hh : Continuous chordHeight := by unfold HalfDiscPush.chordHeight; fun_prop
  let E : (ℝ × ℝ × ℝ) ≃ₜ ℂ × ℝ :=
    { toFun := fun p => (capFold p.1 p.2.1, p.2.2)
      invFun := fun q => (q.1.im, (chordHeight q.1.im - q.1.re) / 2, q.2)
      left_inv := fun p => by simp [capFold]
      right_inv := fun q => by
        refine Prod.ext (Complex.ext ?_ rfl) rfl
        simp only [capFold]
        ring
      continuous_toFun := by
        refine Continuous.prodMk ?_ (by fun_prop)
        simp only [capFold, Complex.mk_eq_add_mul_I]
        fun_prop
      continuous_invFun := by fun_prop }
  let R : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ (ζ : ℂ) (Circle.coe_ne_zero ζ)
  let S := (capChart hr).source
  have hSo : IsOpen S := (capChart hr).open_source
  let W : Set (ℝ × ℝ × ℝ) := E ⁻¹' (S ×ˢ univ)
  let Φ : ℝ × ℝ × ℝ → M := fun p => d (R (capMove r (E p).1), (E p).2)
  have hW : IsOpen W := (hSo.prod isOpen_univ).preimage E.continuous
  have hΦ : IsOpenEmbedding (W.domRestrict Φ) := by
    refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
    · refine hd.continuous.comp (Continuous.prodMk (R.continuous.comp ?_) (by fun_prop))
      exact (capChart hr).continuousOn.comp_continuous (by fun_prop) fun p => p.2.1
    · intro p q h
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hd.injective h)
      exact Subtype.ext (E.injective (Prod.ext
        ((capChart hr).injOn p.2.1 q.2.1 (R.injective h1)) h2))
    · intro U hU
      set V := E '' (Subtype.val '' U)
      have hV : IsOpen V := E.isOpenMap _ (hW.isOpenEmbedding_subtypeVal.isOpenMap _ hU)
      have hVS : V ⊆ S ×ˢ univ := by
        rintro _ ⟨_, ⟨p, -, rfl⟩, rfl⟩
        exact p.2
      let T := (capChart hr).prod (OpenPartialHomeomorph.refl ℝ)
      have himg : W.domRestrict Φ '' U = d '' ((R.prodCongr (Homeomorph.refl ℝ)) '' (T '' V)) := by
        simp only [V, image_image]
        rfl
      rw [himg]
      exact hd.isOpenMap _ ((R.prodCongr _).isOpenMap _
        (T.isOpen_image_of_subset_source hV (by simpa [T] using hVS)))
  have hζ : ∀ v : ℂ, conj (ζ : ℂ) * R v = v := fun v => by
    show conj (ζ : ℂ) * ((ζ : ℂ) * v) = v
    rw [← mul_assoc, ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe]
    simp
  have hRn : ∀ v : ℂ, ‖R v‖ = ‖v‖ := fun v => by
    show ‖(ζ : ℂ) * v‖ = ‖v‖
    rw [norm_mul, Circle.norm_coe, one_mul]
  obtain ⟨f, hf, hfC, hpush⟩ := HalfDiscPush.exists_isotopicThrough_push hW hΦ
    (fun q hq => ⟨one_add_mul_ne_zero hr (hfold q.1 q.2 hq).1, trivial⟩) hC fun x hx y hy hmem => by
      have hq : (x, y) ∈ halfDisc := ⟨Ioo_subset_Icc_self hx, hy⟩
      have hz := (hfold x y hq).1
      obtain ⟨h1, h2⟩ := hCd _ (by rw [hRn]; exact (capMove_data hr hz).1) hmem
      rw [hRn] at h1
      have h1' := (capMove_data hr hz).2.2 h1
      obtain ⟨k, hk, hke⟩ := capMove_re hr h1'
      rw [hrc] at hke
      have h0 : k * (capFold x y).re = 0 := by
        rw [← hke]
        have := hζ (capMove r (capFold x y))
        exact sub_eq_zero.2 ((congrArg Complex.re this).symm.trans h2)
      have hre : chordHeight x - 2 * y = 0 := (mul_eq_zero.1 h0).resolve_left hk.ne'
      have hpos : 0 < chordHeight x := HalfDiscPush.chordHeight_pos_iff.2 hx
      rcases (hfold x y hq).2 h1' with h | h <;> linarith
  refine ⟨f, hf, hfC, fun z hz hzc => ?_⟩
  set v := conj (ζ : ℂ) * z
  have hvn : ‖v‖ = 1 := by rw [norm_mul, Complex.norm_conj, Circle.norm_coe, hz, one_mul]
  have hzv : R v = z := by
    show (ζ : ℂ) * (conj (ζ : ℂ) * z) = z
    rw [← mul_assoc, mul_comm (ζ : ℂ), ← Complex.normSq_eq_conj_mul_self, Circle.normSq_coe]
    simp
  set u := capMove (-r) v
  have hr' : |-r| < 1 := by rwa [abs_neg]
  have hun : ‖u‖ = 1 := (capMove_data hr' hvn.le).2.1 hvn
  have huv : capMove r u = v := (capChart hr).right_inv
    (show v ∈ (capChart hr).target from one_add_mul_ne_zero hr' hvn.le)
  have hure : 0 ≤ u.re := by
    obtain ⟨k, hk, hke⟩ := capMove_re hr hun
    rw [hrc, huv] at hke
    have : 0 ≤ k * u.re := by linarith
    exact nonneg_of_mul_nonneg_right this hk
  have hx : u.im ∈ Icc (-1 : ℝ) 1 := abs_le.1 ((Complex.abs_im_le_norm u).trans hun.le)
  have hheight : chordHeight u.im = u.re := by
    rw [HalfDiscPush.chordHeight, ← Real.sqrt_sq hure]
    congr 1
    have h1 : u.re * u.re + u.im * u.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hun, one_pow]
    linarith
  have hlow : capFold u.im 0 = u := Complex.ext (by simp [capFold, hheight]) rfl
  set u' : ℂ := capFold u.im (chordHeight u.im)
  have hu' : u' = -conj u := Complex.ext (by simp [u', capFold, hheight]; ring) (by simp [u', capFold])
  have hu'n : ‖u'‖ = 1 := by rw [hu', norm_neg, Complex.norm_conj, hun]
  have hzΦ : d (z, 0) = Φ (u.im, 0, 0) := by
    show d (z, 0) = d (R (capMove r (capFold u.im 0)), 0)
    rw [hlow, huv, hzv]
  refine ⟨R (capMove r u'), by rw [hRn]; exact (capMove_data hr hu'n.le).2.1 hu'n, ?_, ?_⟩
  · rw [hζ]
    obtain ⟨k, hk, hke⟩ := capMove_re hr hu'n
    rw [hrc, show u'.re = -u.re by rw [hu']; simp] at hke
    nlinarith
  · rw [hzΦ, hpush _ hx]
    rfl

end Manifold3.SeifertIsotopy
