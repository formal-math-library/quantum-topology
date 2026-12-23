/-
Absorbing the collar of a core of residue one into the middle slab.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.BlocksFibration
import Canon.Lemmas.Manifold3.SeifertIsotopy.CableCore
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.Profiles
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.SideSet

/-!
# Absorbing a collar

When `α j = ± 1` the meridian discs of the `j`th solid torus turned along the core see the half of
the fibre as a half plane. A push across it carries a half plane with the disc about the core to
the half plane less that disc, so the standard side of `S ∪ {j}` to that of `S`.

## Main results

* `Manifold3.SeifertBlocks.exists_stage_absorb`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology Metric unitInterval
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace Manifold3.SeifertBlocks

open SeifertIsotopy

/-- Half the chord of the disc of radius `ρ` at the height `y`. -/
def halfChord (ρ y : ℝ) : ℝ :=
  √(max 0 (ρ ^ 2 - y ^ 2))

theorem halfChord_mem {ρ : ℝ} (hρ : 0 ≤ ρ) (y : ℝ) : halfChord ρ y ∈ Icc 0 ρ :=
  ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.2 ⟨hρ, max_le (sq_nonneg ρ) (by nlinarith)⟩⟩

theorem half_plane_union_disc_iff {ρ : ℝ} (hρ : 0 ≤ ρ) (x y : ℝ) :
    (√(x ^ 2 + y ^ 2) ≤ ρ ∨ 0 ≤ x) ↔ -halfChord ρ y ≤ x := by
  obtain ⟨h0, -⟩ := halfChord_mem hρ y
  rcases le_or_gt 0 x with hx | hx
  · exact iff_of_true (Or.inr hx) (by linarith)
  rw [Real.sqrt_le_left hρ, halfChord, neg_le, Real.le_sqrt (by linarith) (le_max_left _ _),
    le_max_iff]
  refine ⟨fun h => Or.inr ?_, fun h => Or.inl ?_⟩
  · linarith [h.resolve_right hx.not_ge]
  · rcases h with h | h
    · nlinarith
    · linarith

theorem half_plane_sdiff_disc_iff {ρ : ℝ} (hρ : 0 ≤ ρ) (x y : ℝ) :
    (ρ ≤ √(x ^ 2 + y ^ 2) ∧ 0 ≤ x) ↔ halfChord ρ y ≤ x := by
  obtain ⟨h0, -⟩ := halfChord_mem hρ y
  rcases lt_or_ge x 0 with hx | hx
  · exact iff_of_false (fun h => h.2.not_gt hx) (by linarith)
  rw [Real.le_sqrt hρ (by positivity), halfChord, Real.sqrt_le_left hx, max_le_iff]
  exact ⟨fun h => ⟨sq_nonneg x, by linarith [h.1]⟩, fun h => ⟨by linarith [h.2], hx⟩⟩

/-- The push of the plane across the line `re ζ = 0`, in the sense of `h`. -/
def absorbPush (ρ h : ℝ) (t : ℝ) (ζ : ℂ) : ℂ :=
  ⟨-h * centredShift (-halfChord ρ ζ.im) ((2 * t - 1) * halfChord ρ ζ.im) (4 * ρ) (-h * ζ.re),
    ζ.im⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b)

/-- The standard sides in a solid torus, turned along its core. -/
theorem torus_mem_stdSide_iff {j : Fin 3} (hα : α j = 1 ∨ α j = -1) {u : ℝ} (hu : u ≤ -2)
    {h : ℝ} {S : Set (Fin 3)} (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ Real.exp (-2)) :
    B.torus j (t, w) ∈ B.stdSide u S h ↔ (j ∈ S ∧ ‖w‖ ≤ Real.exp u) ∨ (Real.exp u ≤ ‖w‖ ∧
      h * (w * Complex.exp (((α j * a j : ℤ) * t : ℝ) * Complex.I)).re ≤ 0) := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp [B.core_mem_stdSide_iff, (Real.exp_pos u).le, (Real.exp_pos u).not_ge]
  obtain ⟨v, θ, rfl⟩ : ∃ v θ : ℝ, w = Complex.exp ((v : ℂ) + (θ : ℂ) * Complex.I) :=
    ⟨(Complex.log w).re, (Complex.log w).im, by rw [Complex.re_add_im, Complex.exp_log hw0]⟩
  have hn : ‖Complex.exp ((v : ℂ) + (θ : ℂ) * Complex.I)‖ = Real.exp v := by
    simp [Complex.norm_exp]
  rw [hn, Real.exp_le_exp] at hw
  rw [B.torus_exp, B.pants_mem_stdSide_iff (ring_mem_domain _ _ _), hn, Real.exp_le_exp,
    Real.exp_le_exp, ring_mem_middleRegion_iff hu hw]
  refine or_congr ⟨fun ⟨i, hi, hc⟩ => ?_, fun hc => ⟨j, hc.1, ?_⟩⟩ (and_congr_right fun _ => ?_)
  · obtain ⟨rfl, h'⟩ := (collarEnd_ring_iff hu hw i j _).1 hc
    exact ⟨hi, h'⟩
  · exact (collarEnd_ring_iff hu hw j j _).2 ⟨rfl, hc.2⟩
  have hre : (Complex.exp ((v : ℂ) + (θ : ℂ) * Complex.I) *
      Complex.exp (((α j * a j : ℤ) * t : ℝ) * Complex.I)).re =
        Real.exp v * Real.cos (θ + (α j * a j : ℤ) * t) := by
    rw [← Complex.exp_add, Complex.exp_re]
    simp
  have hcos : Real.cos (θ + (α j * a j : ℤ) * t) =
      Real.cos ((α j : ℝ) * θ + (a j : ℝ) * t) := by
    rcases hα with e | e <;> simp only [e] <;> push_cast
    · ring_nf
    · rw [← Real.cos_neg]
      ring_nf
  rw [hre, hcos]
  have he := Real.exp_pos v
  exact ⟨fun h' => by nlinarith, fun h' => by nlinarith⟩

/-- **Absorbing a collar.** For `α j = ± 1` an isotopy supported in the solid torus `j` carries
the standard side with the collar `j` to that without, and the opposite one back. On the wall of
the collar it turns the half `h cos φ ≥ 0` over, and it fixes the middle of the pants over the
two angles with `cos φ = 0`. -/
theorem exists_stage_absorb [T2Space M] {j : Fin 3} (hα : α j = 1 ∨ α j = -1) {u : ℝ} (hu : u ≤ -4) {h : ℝ}
    (hh : h = 1 ∨ h = -1) :
    ∃ k : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ k 1 ∧
      (∀ S, j ∉ S → k '' B.stdSide u (insert j S) h = B.stdSide u S h ∧
        k '' B.stdSide u S (-h) = B.stdSide u (insert j S) (-h)) ∧
      (∀ φ, ∀ z ∈ domain, ¬collarEnd (-2) j z ∨ (z ∈ middleRegion u ∧ Real.cos φ = 0) →
        k (B.pants (φ, z)) = B.pants (φ, z)) ∧
      ∀ φ χ, 0 ≤ h * Real.cos φ → k (B.pants (φ, ring j u χ)) =
        B.pants (π - φ, ring j u (χ + (α j * β j : ℤ) * (π - 2 * φ))) := by
  classical
  set n : ℤ := α j * a j with hn
  set ρ := Real.exp u with hρdef
  have hρ0 : 0 < ρ := Real.exp_pos u
  have h2 : 5 * ρ < Real.exp (-2) := by
    have he : Real.exp u ≤ Real.exp (-2) * Real.exp (-2) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have h5 : Real.exp (-2) < 1 / 5 := by
      rw [Real.exp_neg, ← one_div]
      refine one_div_lt_one_div_of_lt (by norm_num) ?_
      rw [show (2 : ℝ) = (2 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      nlinarith [Real.exp_one_gt_d9, Real.exp_pos 1]
    nlinarith [Real.exp_pos (-2)]
  have hhh : h * h = 1 := by rcases hh with rfl | rfl <;> norm_num
  let T : ℝ → ℂ → ℂ := absorbPush ρ h
  have hs : ∀ y, |(-halfChord ρ y : ℝ)| < 4 * ρ := fun y => by
    rw [abs_neg, abs_of_nonneg (halfChord_mem hρ0.le y).1]
    linarith [(halfChord_mem hρ0.le y).2]
  have hst : ∀ (t : I) y, |(2 * (t : ℝ) - 1) * halfChord ρ y| < 4 * ρ := fun t y => by
    obtain ⟨h0, h1⟩ := halfChord_mem hρ0.le y
    rw [abs_mul, abs_of_nonneg h0]
    have : |2 * (t : ℝ) - 1| ≤ 1 := abs_le.2 ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    nlinarith [abs_nonneg (2 * (t : ℝ) - 1)]
  have hmono : ∀ (t : I) y, StrictMono
      (centredShift (-halfChord ρ y) ((2 * (t : ℝ) - 1) * halfChord ρ y) (4 * ρ)) := fun t y =>
    strictMono_centredShift (hs y) (hst t y)
  have hTc : Continuous fun x : I × ℂ => T x.1 x.2 := by
    have hc : Continuous fun x : I × ℂ => halfChord ρ x.2.im := by
      unfold halfChord
      fun_prop
    have k := continuous_centredShift (R := 4 * ρ) (a := fun x : I × ℂ => -halfChord ρ x.2.im)
      (b := fun x : I × ℂ => (2 * (x.1 : ℝ) - 1) * halfChord ρ x.2.im)
      (s := fun x : I × ℂ => -h * x.2.re) hc.neg (Continuous.mul (by fun_prop) hc) (by fun_prop)
      fun x => hs x.2.im
    exact Complex.equivRealProdCLM.symm.continuous.comp
      ((continuous_const.mul k).prodMk (Complex.continuous_im.comp continuous_snd))
  have hTb : ∀ t : I, Bijective (T t) := fun t => by
    have hb : ∀ y, Bijective
        (centredShift (-halfChord ρ y) ((2 * (t : ℝ) - 1) * halfChord ρ y) (4 * ρ)) := fun y =>
      bijective_of_strictMono_of_eq_id
        (continuous_centredShift continuous_const continuous_const continuous_id fun _ => hs y)
        (hmono t y) (by linarith) fun s hs' => centredShift_of_ge (hs y) hs'
    refine ⟨fun ζ η he => ?_, fun η => ?_⟩
    · have h1 := congrArg Complex.re he
      have him : ζ.im = η.im := (congrArg Complex.im he :)
      simp only [T, absorbPush, him] at h1
      have h3 := (hb η.im).1 (mul_left_cancel₀ (neg_ne_zero.2 (left_ne_zero_of_mul_eq_one hhh)) h1)
      exact Complex.ext (mul_left_cancel₀ (neg_ne_zero.2 (left_ne_zero_of_mul_eq_one hhh)) h3) him
    · obtain ⟨s, hs'⟩ := (hb η.im).2 (-h * η.re)
      refine ⟨⟨-h * s, η.im⟩, Complex.ext ?_ rfl⟩
      show -h * centredShift _ _ _ (-h * (-h * s)) = η.re
      rw [show -h * (-h * s) = s by linear_combination s * hhh, hs']
      linear_combination η.re * hhh
  have hT0 : ∀ ζ, T 0 ζ = ζ := fun ζ => by
    refine Complex.ext ?_ rfl
    show -h * centredShift _ _ _ (-h * ζ.re) = ζ.re
    rw [show (2 * (0 : ℝ) - 1) * halfChord ρ ζ.im = -halfChord ρ ζ.im by ring, centredShift_self]
    linear_combination ζ.re * hhh
  have hTfix : ∀ (t : I) ζ, Real.exp (-2) ≤ ‖ζ‖ → T t ζ = ζ := fun t ζ hζ => by
    refine Complex.ext ?_ rfl
    show -h * centredShift _ _ _ (-h * ζ.re) = ζ.re
    rcases le_or_gt (4 * ρ) |ζ.re| with h4 | h4
    · rw [centredShift_of_ge (hs _) (by
        rcases hh with rfl | rfl <;> simpa using h4)]
      linear_combination ζ.re * hhh
    · have hz : halfChord ρ ζ.im = 0 := by
        rw [halfChord, Real.sqrt_eq_zero', max_le_iff]
        refine ⟨le_rfl, ?_⟩
        have h' := Complex.norm_le_abs_re_add_abs_im ζ
        have : ρ < |ζ.im| := by linarith
        nlinarith [sq_abs ζ.im]
      rw [hz, neg_zero, mul_zero, centredShift_self]
      linear_combination ζ.re * hhh
  let G : I × (ℂ × Circle) → ℂ × Circle := fun q =>
    (T q.1 (q.2.1 * ((q.2.2 ^ n : Circle) : ℂ)) * ((q.2.2 ^ (-n) : Circle) : ℂ), q.2.2)
  have hcancel : ∀ (d : Circle) (w : ℂ),
      w * ((d ^ (-n) : Circle) : ℂ) * ((d ^ n : Circle) : ℂ) = w := fun d w => by
    rw [mul_assoc, ← Circle.coe_mul, ← zpow_add]
    simp
  have hcancel' : ∀ (d : Circle) (w : ℂ),
      w * ((d ^ n : Circle) : ℂ) * ((d ^ (-n) : Circle) : ℂ) = w := fun d w => by
    rw [mul_assoc, ← Circle.coe_mul, ← zpow_add]
    simp
  obtain ⟨k, hk, hke, hko⟩ := exists_isotopicThrough_of_supported (B.isOpenEmbedding_openTorus j)
    (G := G) (by
      have hzp : ∀ m : ℤ, Continuous fun q : I × (ℂ × Circle) => ((q.2.2 ^ m : Circle) : ℂ) :=
        fun m => by
          have h : Continuous fun q : I × (ℂ × Circle) => q.2.2 ^ m :=
            (show Continuous fun q : I × (ℂ × Circle) => q.2.2 by fun_prop).zpow m
          exact continuous_subtype_val.comp h
      refine Continuous.prodMk (Continuous.mul ?_ (hzp _)) (continuous_snd.comp continuous_snd)
      exact hTc.comp (f := fun q : I × (ℂ × Circle) =>
        (q.1, q.2.1 * ((q.2.2 ^ n : Circle) : ℂ)))
        (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).mul (hzp n))))
    (fun t => ⟨fun x y he => by
      obtain ⟨h1, hd⟩ := Prod.ext_iff.1 he
      simp only [G] at h1 hd
      rw [← hd] at h1
      have h3 := (hTb t).1 (mul_right_cancel₀ (Circle.coe_ne_zero _) h1)
      exact Prod.ext (mul_right_cancel₀ (Circle.coe_ne_zero _) h3) hd, fun y => by
      obtain ⟨ζ, hζ⟩ := (hTb t).2 (y.1 * ((y.2 ^ n : Circle) : ℂ))
      exact ⟨(ζ * ((y.2 ^ (-n) : Circle) : ℂ), y.2), by simp only [G, hcancel, hζ, hcancel']⟩⟩)
    (fun x => by simp only [G, Set.Icc.coe_zero, hT0, hcancel'])
    ((isCompact_closedBall (0 : ℂ) (Real.exp (-2))).prod (isCompact_univ (X := Circle)))
    (fun t x hx => by
      have : Real.exp (-2) ≤ ‖x.1 * ((x.2 ^ n : Circle) : ℂ)‖ := by
        rw [norm_mul, Circle.norm_coe, mul_one]
        by_contra hlt
        exact hx ⟨mem_closedBall_zero_iff.2 (not_le.1 hlt).le, mem_univ _⟩
      simp only [G, hTfix t _ this, hcancel'])
  have hexp : ∀ t : ℝ, ((Circle.exp t ^ n : Circle) : ℂ) =
      Complex.exp (((n : ℝ) * t : ℝ) * Complex.I) := fun t => by
    rw [← Circle.exp_intCast_mul, Circle.coe_exp]
  have hktorus : ∀ t w, k (B.torus j (t, w)) =
      B.torus j (t, T (1 : I) (w * Complex.exp (((n : ℝ) * t : ℝ) * Complex.I)) *
        ((Circle.exp t ^ (-n) : Circle) : ℂ)) := fun t w => by
    have h' := hke (w, Circle.exp t)
    simp only [G, hexp] at h'
    rwa [B.openTorus_exp, B.openTorus_exp] at h'
  have hout : ∀ x, (∀ t w, ‖w‖ ≤ Real.exp (-2) → B.torus j (t, w) ≠ x) → k x = x := fun x hx =>
    hko x (by
      rintro ⟨⟨w, d⟩, ⟨hw, -⟩, rfl⟩
      exact hx _ w (mem_closedBall_zero_iff.1 hw) rfl)
  -- the image of a set read in the torus and fixed outside
  have himage : ∀ P Q : Set M,
      (∀ t w, ‖w‖ ≤ Real.exp (-2) → (k (B.torus j (t, w)) ∈ Q ↔ B.torus j (t, w) ∈ P)) →
      (∀ x, (∀ t w, ‖w‖ ≤ Real.exp (-2) → B.torus j (t, w) ≠ x) → (x ∈ Q ↔ x ∈ P)) →
      k '' P = Q := by
    intro P Q hin hext
    have key : ∀ x, k x ∈ Q ↔ x ∈ P := fun x => by
      by_cases hx : ∀ t w, ‖w‖ ≤ Real.exp (-2) → B.torus j (t, w) ≠ x
      · rw [hout x hx]
        exact hext x hx
      · push Not at hx
        obtain ⟨t, w, hw, rfl⟩ := hx
        exact hin t w hw
    refine Subset.antisymm (image_subset_iff.2 fun x hx => (key x).2 hx) fun y hy => ?_
    obtain ⟨x, rfl⟩ := k.surjective y
    exact mem_image_of_mem k ((key x).1 hy)
  have hrot : ∀ (ζ : ℂ) (t : ℝ), ‖ζ * ((Circle.exp t ^ (-n) : Circle) : ℂ)‖ = ‖ζ‖ ∧
      ζ * ((Circle.exp t ^ (-n) : Circle) : ℂ) *
        Complex.exp (((n : ℝ) * t : ℝ) * Complex.I) = ζ := fun ζ t =>
    ⟨by rw [norm_mul, Circle.norm_coe, mul_one], by rw [← hexp]; exact hcancel _ ζ⟩
  have hball : ∀ t w, ‖w‖ ≤ Real.exp (-2) →
      ‖T (1 : I) (w * Complex.exp (((n : ℝ) * t : ℝ) * Complex.I))‖ ≤ Real.exp (-2) := by
    intro t w hw
    set ζ := w * Complex.exp (((n : ℝ) * t : ℝ) * Complex.I)
    have hζ : ‖ζ‖ = ‖w‖ := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    by_contra hlt
    have := (hTb 1).1 (hTfix 1 _ (not_le.1 hlt).le)
    rw [this, hζ] at hlt
    exact hlt hw
  have hu2 : u ≤ -2 := by linarith
  have hgeom : ∀ ζ : ℂ,
      ((ρ ≤ ‖T (1 : I) ζ‖ ∧ h * (T (1 : I) ζ).re ≤ 0) ↔ (‖ζ‖ ≤ ρ ∨ h * ζ.re ≤ 0)) ∧
        ((‖T (1 : I) ζ‖ ≤ ρ ∨ -h * (T (1 : I) ζ).re ≤ 0) ↔ (ρ ≤ ‖ζ‖ ∧ -h * ζ.re ≤ 0)) := by
    intro ζ
    set y := ζ.im
    set x := -h * ζ.re
    set x' := centredShift (-halfChord ρ y) (halfChord ρ y) (4 * ρ) x with hx'
    have hT : T (1 : I) ζ = ⟨-h * x', y⟩ := by
      refine Complex.ext ?_ rfl
      show -h * centredShift _ _ _ _ = -h * x'
      rw [hx']
      norm_num [y, x]
    have hnζ : ‖ζ‖ = √(x ^ 2 + y ^ 2) := by
      rw [Complex.norm_def, Complex.normSq_apply]
      congr 1
      linear_combination -(ζ.re ^ 2) * hhh
    have hnT : ‖T (1 : I) ζ‖ = √(x' ^ 2 + y ^ 2) := by
      rw [hT, Complex.norm_def, Complex.normSq_apply]
      congr 1
      linear_combination (x' ^ 2) * hhh
    have e1 : ∀ v : ℝ, h * (-h * v) ≤ 0 ↔ 0 ≤ v := fun v => by
      rw [show h * (-h * v) = -v by linear_combination -v * hhh]
      exact neg_nonpos
    have e2 : ∀ v : ℝ, -h * (-h * v) ≤ 0 ↔ v ≤ 0 := fun v => by
      rw [show -h * (-h * v) = v by linear_combination v * hhh]
    have hre : h * ζ.re = -x ∧ -h * ζ.re = x := ⟨by simp [x], rfl⟩
    have hm : StrictMono (centredShift (-halfChord ρ y) (halfChord ρ y) (4 * ρ)) := by
      have := strictMono_centredShift (hs y) (hst 1 y)
      rwa [Set.Icc.coe_one, show ((2 : ℝ) * 1 - 1) = 1 by norm_num, one_mul] at this
    have hx0 : centredShift (-halfChord ρ y) (halfChord ρ y) (4 * ρ) (-halfChord ρ y) =
        halfChord ρ y := centredShift_apply (hs y)
    have hneg : ∀ v : ℝ, √(v ^ 2 + y ^ 2) = √((-v) ^ 2 + y ^ 2) := fun v => by rw [neg_sq]
    rw [hnT, hnζ, hT, e1, e2, hre.1, neg_nonpos,
      half_plane_sdiff_disc_iff hρ0.le, half_plane_union_disc_iff hρ0.le]
    refine ⟨?_, ?_⟩
    · exact Iff.trans (by rw [hx', hx0]) hm.le_iff_le
    · rw [hneg x', hneg x, ← neg_nonneg (a := x'), ← neg_nonneg (a := x),
        half_plane_sdiff_disc_iff hρ0.le, half_plane_union_disc_iff hρ0.le, neg_le_neg_iff,
        le_neg]
      exact Iff.trans (by rw [hx', hx0]) hm.le_iff_le
  refine ⟨k, hk, fun S hjS => ?_, fun φ z hz hnot => ?_, fun φ χ hφ => ?_⟩
  · have hins : ∀ (g : ℝ) x, (∀ t w, ‖w‖ ≤ Real.exp (-2) → B.torus j (t, w) ≠ x) →
        (x ∈ B.stdSide u S g ↔ x ∈ B.stdSide u (insert j S) g) := by
      intro g x hx
      rcases B.cover x with ⟨φ, z, hz, rfl⟩ | ⟨i, t, rfl⟩
      · have hnot : ¬collarEnd u j z := fun hc => by
          obtain ⟨v, hv, χ, rfl⟩ := exists_ring_of_collarEnd hu2 hz hc
          have hd : (α j : ℝ) * b j - (β j : ℝ) * a j = 1 := by exact_mod_cast B.det j
          refine hx ((α j : ℝ) * χ - (β j : ℝ) * φ) (Complex.exp ((v : ℂ) +
            ((((b j : ℝ) * φ - (a j : ℝ) * χ : ℝ)) : ℂ) * Complex.I)) ?_ ?_
          · rw [Complex.norm_exp]
            exact Real.exp_le_exp.2 (by simp; linarith)
          · rw [B.torus_exp]
            congr 2
            · linear_combination φ * hd
            · congr 1
              linear_combination χ * hd
        rw [B.pants_mem_stdSide_iff hz, B.pants_mem_stdSide_iff hz]
        refine or_congr_left ⟨fun ⟨i, hi, hc⟩ => ⟨i, mem_insert_of_mem j hi, hc⟩, ?_⟩
        rintro ⟨i, rfl | hi, hc⟩
        · exact absurd hc hnot
        · exact ⟨i, hi, hc⟩
      · have hij : i ≠ j := fun e => hx t 0 (by simpa using (Real.exp_pos _).le) (e ▸ rfl)
        simp [B.core_mem_stdSide_iff, hij]
    constructor
    · refine himage _ _ (fun t w hw => ?_) (hins h)
      rw [hktorus, B.torus_mem_stdSide_iff hα hu2 t ((hrot _ t).1.le.trans (hball t w hw)),
        B.torus_mem_stdSide_iff hα hu2 t hw, ← hn, (hrot _ t).1, (hrot _ t).2]
      simp only [hjS, false_and, false_or, mem_insert_iff, true_or, true_and]
      rw [(hgeom _).1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      constructor
      · rintro (h' | h')
        · exact Or.inl h'
        · exact (le_total ‖w‖ ρ).imp id fun hle => ⟨hle, h'⟩
      · exact Or.imp id And.right
    · refine himage _ _ (fun t w hw => ?_) fun x hx => (hins (-h) x hx).symm
      rw [hktorus, B.torus_mem_stdSide_iff hα hu2 t ((hrot _ t).1.le.trans (hball t w hw)),
        B.torus_mem_stdSide_iff hα hu2 t hw, ← hn, (hrot _ t).1, (hrot _ t).2]
      simp only [hjS, false_and, false_or, mem_insert_iff, true_or, true_and]
      refine Iff.trans ?_
        (Iff.trans (hgeom (w * Complex.exp (((n : ℝ) * t : ℝ) * Complex.I))).2 ?_)
      · constructor
        · exact Or.imp id And.right
        · rintro (h' | h')
          · exact Or.inl h'
          · exact (le_total _ ρ).imp id fun hle => ⟨hle, h'⟩
      · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  · have hoff : ¬collarEnd (-2) j z → k (B.pants (φ, z)) = B.pants (φ, z) := fun hnot => by
      refine hout _ fun t w hw he => ?_
      rcases eq_or_ne w 0 with rfl | hw0
      · exact B.torus_zero_ne j t φ z hz he
      obtain ⟨v, θ, rfl⟩ : ∃ v θ : ℝ, w = Complex.exp ((v : ℂ) + (θ : ℂ) * Complex.I) :=
        ⟨(Complex.log w).re, (Complex.log w).im, by rw [Complex.re_add_im, Complex.exp_log hw0]⟩
      rw [B.torus_exp] at he
      obtain ⟨rfl, -⟩ := (B.pants_eq_iff _ _ _ _ (ring_mem_domain _ _ _) hz).1 he
      rw [Complex.norm_exp] at hw
      exact hnot ((collarEnd_ring_iff le_rfl (by simpa using hw) j j _).2
        ⟨rfl, by simpa using hw⟩)
    rcases hnot with hnot | ⟨hmid, hc0⟩
    · exact hoff hnot
    · by_cases hend : collarEnd (-2) j z
      swap
      · exact hoff hend
      obtain ⟨v, hv, χ, rfl⟩ := exists_ring_of_collarEnd le_rfl hz hend
      have huv := (ring_mem_middleRegion_iff hu2 hv j χ).1 hmid
      have hd : (α j : ℝ) * b j - (β j : ℝ) * a j = 1 := by exact_mod_cast B.det j
      have hαα : (α j : ℝ) * α j = 1 := by rcases hα with e | e <;> simp [e]
      set θ := (b j : ℝ) * φ - (a j : ℝ) * χ
      set t := (α j : ℝ) * χ - (β j : ℝ) * φ
      have hpre : B.pants (φ, ring j v χ) =
          B.torus j (t, Complex.exp ((v : ℂ) + (θ : ℂ) * Complex.I)) := by
        rw [B.torus_exp]
        congr 2
        · linear_combination -φ * hd
        · congr 1
          linear_combination -χ * hd
      have hη : Real.cos (θ + (n : ℝ) * t) = 0 := by
        have : θ + (n : ℝ) * t = (α j : ℝ) * φ := by
          rw [hn]
          push_cast
          linear_combination φ * (α j : ℝ) * hd + ((a j : ℝ) * χ - (b j : ℝ) * φ) * hαα
        rw [this]
        rcases hα with e | e <;> simp [e, hc0]
      set ζ := Complex.exp ((v : ℂ) + (θ : ℂ) * Complex.I) *
        Complex.exp (((n : ℝ) * t : ℝ) * Complex.I) with hζ
      have hre : ζ.re = 0 := by
        rw [hζ, ← Complex.exp_add, Complex.exp_re]
        simp [hη]
      have hzero : halfChord ρ ζ.im = 0 := by
        have hn' : ‖ζ‖ = Real.exp v := by
          rw [hζ, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp]
          simp
        rw [halfChord, Real.sqrt_eq_zero', max_le_iff]
        refine ⟨le_rfl, sub_nonpos.2 ?_⟩
        calc ρ ^ 2 ≤ ‖ζ‖ ^ 2 := by
              rw [hn']
              exact pow_le_pow_left₀ hρ0.le (Real.exp_le_exp.2 huv) 2
          _ = ζ.im ^ 2 := by
              rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre]
              ring
      have hT : T (1 : I) ζ = ζ := by
        refine Complex.ext ?_ rfl
        show -h * centredShift _ _ _ _ = ζ.re
        rw [hzero, neg_zero, mul_zero, centredShift_self]
        linear_combination ζ.re * hhh
      rw [hpre, hktorus, ← hζ, hT, hζ, mul_assoc, ← hexp, ← Circle.coe_mul, ← zpow_add]
      simp
  · -- the wall of the collar
    have hd : (α j : ℝ) * b j - (β j : ℝ) * a j = 1 := by exact_mod_cast B.det j
    have hαα : (α j : ℝ) * α j = 1 := by rcases hα with e | e <;> simp [e]
    set θ := (b j : ℝ) * φ - (a j : ℝ) * χ
    set t := (α j : ℝ) * χ - (β j : ℝ) * φ
    set θ' := (b j : ℝ) * (π - φ) - (a j : ℝ) * (χ + (α j * β j : ℤ) * (π - 2 * φ)) with hθ'
    have ht' : (α j : ℝ) * (χ + (α j * β j : ℤ) * (π - 2 * φ)) - (β j : ℝ) * (π - φ) = t := by
      push_cast
      linear_combination ((β j : ℝ) * (π - 2 * φ)) * hαα
    have hpre : B.pants (φ, ring j u χ) =
        B.torus j (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) := by
      rw [B.torus_exp]
      congr 2
      · linear_combination -φ * hd
      · congr 1
        linear_combination -χ * hd
    have hpost : B.pants (π - φ, ring j u (χ + (α j * β j : ℤ) * (π - 2 * φ))) =
        B.torus j (t, Complex.exp ((u : ℂ) + (θ' : ℂ) * Complex.I)) := by
      rw [B.torus_exp, ← ht', hθ']
      congr 2
      · linear_combination -(π - φ) * hd
      · congr 1
        linear_combination -(χ + (α j * β j : ℤ) * (π - 2 * φ)) * hd
    rw [hpre, hpost, hktorus]
    congr 2
    set η := θ + (n : ℝ) * t with hη
    have hζ : Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) *
        Complex.exp (((n : ℝ) * t : ℝ) * Complex.I) = ⟨ρ * Real.cos η, ρ * Real.sin η⟩ := by
      rw [← Complex.exp_add]
      apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im, η, ρ]
    have hηφ : η = (α j : ℝ) * φ := by
      rw [hη, hn]
      push_cast
      linear_combination φ * (α j : ℝ) * hd + ((a j : ℝ) * χ - (b j : ℝ) * φ) * hαα
    have hcosη : Real.cos η = Real.cos φ := by
      rw [hηφ]
      rcases hα with e | e <;> simp [e]
    have hc : halfChord ρ (ρ * Real.sin η) = ρ * |Real.cos η| := by
      rw [halfChord, show ρ ^ 2 - (ρ * Real.sin η) ^ 2 = (ρ * Real.cos η) ^ 2 by
        linear_combination -ρ ^ 2 * Real.sin_sq_add_cos_sq η, max_eq_right (sq_nonneg _),
        Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos hρ0]
    have hcos : ρ * |Real.cos η| = h * (ρ * Real.cos η) := by
      rw [hcosη]
      rcases hh with rfl | rfl
      · rw [abs_of_nonneg (by linarith), one_mul]
      · rw [abs_of_nonpos (by linarith)]
        ring
    have hTζ : T (1 : I) ⟨ρ * Real.cos η, ρ * Real.sin η⟩ =
        ⟨-(ρ * Real.cos η), ρ * Real.sin η⟩ := by
      refine Complex.ext ?_ rfl
      show -h * centredShift _ _ _ _ = _
      simp only [Set.Icc.coe_one]
      have h4 := hs (ρ * Real.sin η)
      rw [hc, hcos] at h4 ⊢
      rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num, one_mul,
        show -h * (ρ * Real.cos η) = -(h * (ρ * Real.cos η)) by ring, centredShift_apply h4]
      linear_combination -(ρ * Real.cos η) * hhh
    rw [hζ, hTζ]
    refine mul_right_cancel₀ (Complex.exp_ne_zero (((n : ℝ) * t : ℝ) * Complex.I)) ?_
    rw [(hrot _ t).2, ← Complex.exp_add]
    have hη' : θ' + (n : ℝ) * t = (α j : ℝ) * (π - φ) := by
      rw [← ht', hn, hθ']
      push_cast
      linear_combination (π - φ) * (α j : ℝ) * hd +
        ((a j : ℝ) * (χ + (α j : ℝ) * (β j : ℝ) * (π - 2 * φ)) - (b j : ℝ) * (π - φ)) * hαα
    have hre : Real.cos (θ' + (n : ℝ) * t) = -Real.cos η ∧
        Real.sin (θ' + (n : ℝ) * t) = Real.sin η := by
      rw [hη', hηφ]
      rcases hα with e | e <;> simp [e]
    obtain ⟨hr1, hr2⟩ := hre
    apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im, ρ, hr1, hr2]

end Manifold3.SeifertBlocks

end
