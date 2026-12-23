/-
Pieces of the middle level off one of the two standard circles go onto round tori.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.RoundPush
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Pieces of the middle level off a standard circle

In the coordinates `(c, s)` of the middle level the dividing circle is `re s = 0` and the bottom
circle is the real segment `|s| < 1`. A connected compact piece off the first goes by an isotopy
onto a round torus about one of the top cores, a compact piece off the second onto one about the
bottom core: pushed first along the rays of `1 - s²` or of a root of `s² - 1`, then along those
from an end of the pants.

## Main results

* `Manifold3.SeifertBlocks.exists_round_of_re_ne_zero`
* `Manifold3.SeifertBlocks.exists_round_of_off_segment`
-/

open Set Function Filter Topology Complex
open scoped Manifold ContDiff
open Jordan (dir)

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The inverse of a point of the slit plane is in it. -/
theorem inv_mem_slitPlane {z : ℂ} (hz : z ∈ slitPlane) : z⁻¹ ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hz ⊢
  have hn : 0 < normSq z := normSq_pos.2 fun h => by simp [h] at hz
  rcases hz with h | h
  · exact Or.inl (by rw [inv_re]; positivity)
  · exact Or.inr (by rw [inv_im]; exact div_ne_zero (neg_ne_zero.2 h) hn.ne')

/-- The principal roots of a point of the slit plane and of its inverse are inverse. -/
theorem halfPower_mul_halfPower_inv {z : ℂ} (hz : z ∈ slitPlane) :
    halfPower z * halfPower z⁻¹ = 1 := by
  have hz0 := slitPlane_ne_zero hz
  have h : (halfPower z * halfPower z⁻¹) ^ 2 = 1 := by
    rw [mul_pow, halfPower_sq, halfPower_sq, mul_inv_cancel₀ hz0]
  rcases sq_eq_one_iff.1 h with h1 | h1
  · exact h1
  exfalso
  have ha := halfPower_re_pos hz
  have hb := halfPower_re_pos (inv_mem_slitPlane hz)
  have ha0 : halfPower z ≠ 0 := fun h0 => by simp [h0] at ha
  have : halfPower z⁻¹ = -(halfPower z)⁻¹ := by
    rw [← inv_mul_cancel_left₀ ha0 (halfPower z⁻¹), h1, mul_neg, mul_one]
  rw [this, neg_re, inv_re] at hb
  have : 0 < (halfPower z).re / normSq (halfPower z) := div_pos ha (normSq_pos.2 ha0)
  linarith

/-- The root `x √(1 + e/x²)` of `x² + e` gives back `x` with `-e` in place of `e`. -/
theorem root_shift {x e : ℂ} (hx : x ≠ 0) (h : 1 + e / x ^ 2 ∈ slitPlane) :
    x * halfPower (1 + e / x ^ 2) ≠ 0 ∧ (x * halfPower (1 + e / x ^ 2)) ^ 2 = x ^ 2 + e ∧
      1 + -e / (x * halfPower (1 + e / x ^ 2)) ^ 2 ∈ slitPlane ∧
      x * halfPower (1 + e / x ^ 2) *
        halfPower (1 + -e / (x * halfPower (1 + e / x ^ 2)) ^ 2) = x := by
  have hsq : (x * halfPower (1 + e / x ^ 2)) ^ 2 = x ^ 2 + e := by
    rw [mul_pow, halfPower_sq]
    field_simp
  have he : x ^ 2 + e ≠ 0 := fun h0 => slitPlane_ne_zero h (by field_simp; linear_combination h0)
  have hinv : 1 + -e / (x * halfPower (1 + e / x ^ 2)) ^ 2 = (1 + e / x ^ 2)⁻¹ := by
    rw [hsq]
    field_simp
    ring
  refine ⟨fun h0 => he ?_, hsq, hinv ▸ inv_mem_slitPlane h, ?_⟩
  · rw [← hsq, h0, zero_pow two_ne_zero]
  · rw [hinv, mul_assoc, halfPower_mul_halfPower_inv h, mul_one]

/-- A real point outside the slit plane is not positive. -/
theorem exists_real_of_notMem_slitPlane {z : ℂ} (h : z ∉ slitPlane) :
    ∃ r : ℝ, r ≤ 0 ∧ z = r := by
  rw [mem_slitPlane_iff, not_or, not_lt, ne_eq, not_not] at h
  exact ⟨z.re, h.1, Complex.ext rfl (by simp [h.2])⟩

/-- Close to an end the distance to it and that to the other determine each other on a ray. -/
theorem eq_of_radial {l m k : ℝ} (hl : 0 < l) (hm : 0 < m) (hl' : l ≤ 3 / 64) (hm' : m ≤ 3 / 64)
    (hk : -(3 / 4) ≤ k) (h : l ^ 2 * (9 / 16 + 2 * l * k + l ^ 2) =
      m ^ 2 * (9 / 16 + 2 * m * k + m ^ 2)) : l = m := by
  have h2 : m * m + m * l + l * l ≤ (3 / 32) * (m + l) := by nlinarith
  have hpos : 0 < (m + l) * (9 / 16) + 2 * k * (m * m + m * l + l * l) +
      (m + l) * (m * m + l * l) := by
    have h3 : 0 ≤ (k + 3 / 4) * (m * m + m * l + l * l) := mul_nonneg (by linarith) (by positivity)
    have h4 : 0 ≤ (m + l) * (m * m + l * l) := by positivity
    linarith
  have hz : (m - l) * ((m + l) * (9 / 16) + 2 * k * (m * m + m * l + l * l) +
      (m + l) * (m * m + l * l)) = 0 := by linear_combination -h
  linarith [(mul_eq_zero.1 hz).resolve_right hpos.ne']

/-- Farther from an end than the other end is, the same holds. -/
theorem eq_of_radial_far {l m k : ℝ} (hl : 3 / 4 < l) (hm : 3 / 4 < m) (hk : -(3 / 4) ≤ k)
    (h : l ^ 2 * (9 / 16 + 2 * l * k + l ^ 2) = m ^ 2 * (9 / 16 + 2 * m * k + m ^ 2)) : l = m := by
  have h1 : 0 ≤ (k + 3 / 4) * (m * m + m * l + l * l) :=
    mul_nonneg (by linarith) (by nlinarith)
  have hpos : 0 < (m + l) * (9 / 16) + 2 * k * (m * m + m * l + l * l) +
      (m + l) * (m * m + l * l) := by
    nlinarith [mul_pos (sub_pos.2 hl) (sub_pos.2 hm), sq_nonneg (l - m),
      mul_nonneg (sq_nonneg (l - m)) (add_nonneg (sub_pos.2 hl).le (sub_pos.2 hm).le)]
  have hz : (m - l) * ((m + l) * (9 / 16) + 2 * k * (m * m + m * l + l * l) +
      (m + l) * (m * m + l * l)) = 0 := by linear_combination -h
  linarith [(mul_eq_zero.1 hz).resolve_right hpos.ne']

/-- Near one of two ends, or far from it, the direction to it and the product of the distances to
both determine the point. -/
theorem eq_of_norm_mul_norm {p q z z' : ℂ} (hpq : ‖p - q‖ = 3 / 4) (hz : z - p ≠ 0)
    (hz' : z' - p ≠ 0) (hdir : dir (z - p) = dir (z' - p))
    (h : ‖z - p‖ * ‖z - q‖ = ‖z' - p‖ * ‖z' - q‖)
    (hrange : ‖z - p‖ ≤ 3 / 64 ∧ ‖z' - p‖ ≤ 3 / 64 ∨ 3 / 4 < ‖z - p‖ ∧ 3 / 4 < ‖z' - p‖) :
    z = z' := by
  set ζ := dir (z - p) with hζdef
  have hkey : ∀ v, v - p ≠ 0 → dir (v - p) = ζ → v - q = (p - q) + (‖v - p‖ : ℂ) * ζ :=
    fun v hv he => by
      rw [← he, Jordan.norm_mul_dir hv]
      ring
  rw [hkey _ hz rfl, hkey _ hz' hdir.symm] at h
  have hζ : normSq (ζ : ℂ) = 1 := Circle.normSq_coe ζ
  have hexp : ∀ l : ℝ, ‖(p - q) + (l : ℂ) * ζ‖ ^ 2 =
      9 / 16 + 2 * l * ((p - q) * (starRingEnd ℂ) (ζ : ℂ)).re + l ^ 2 := fun l => by
    rw [Complex.sq_norm, normSq_add, map_mul, hζ, normSq_ofReal, ← Complex.sq_norm, hpq,
      map_mul, conj_ofReal, mul_left_comm, re_ofReal_mul]
    ring
  have hk : |((p - q) * (starRingEnd ℂ) (ζ : ℂ)).re| ≤ 3 / 4 := by
    refine (abs_re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, hpq, RCLike.norm_conj, Circle.norm_coe, mul_one]
  have hsq := congrArg (· ^ 2) h
  simp only [mul_pow, hexp] at hsq
  have hl : ‖z - p‖ = ‖z' - p‖ := by
    rcases hrange with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact eq_of_radial (norm_pos_iff.2 hz) (norm_pos_iff.2 hz') h1 h2 (abs_le.1 hk).1 hsq
    · exact eq_of_radial_far h1 h2 (abs_le.1 hk).1 hsq
  rw [← sub_left_inj (a := p), ← Jordan.norm_mul_dir hz, ← Jordan.norm_mul_dir hz', hl, ← hζdef,
    hdir]

/-- The root `x √(1 + e/x²)` is continuous where it is taken. -/
theorem continuousAt_root_shift {x e : ℂ} (hx : x ≠ 0) (h : 1 + e / x ^ 2 ∈ slitPlane) :
    ContinuousAt (fun x => x * halfPower (1 + e / x ^ 2)) x :=
  continuousAt_id.mul (ContinuousAt.cpow (continuousAt_const.add
    (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hx))) continuousAt_const h)

namespace IsSaddleProfile

variable {g : ℂ → ℝ} (hg : IsSaddleProfile g)
include hg

/-- On the surface the direction of `1 - s²` over an angle determines `1 - s²`. -/
theorem one_sub_sq_eq {c : Circle} {s s' : ℂ} (h : (c, s) ∈ saddleSurface g)
    (h' : (c, s') ∈ saddleSurface g) (hdir : dir (1 - s ^ 2) = dir (1 - s' ^ 2)) :
    1 - s ^ 2 = 1 - s' ^ 2 := by
  have hpol : ∀ {t : ℂ}, (c, t) ∈ saddleSurface g → dir (1 - t ^ 2) = dir (1 - s ^ 2) →
      1 - t ^ 2 = hg.value c (arg (dir (1 - s ^ 2) : ℂ)) := fun {t} ht he => hg.eq_value ht (by
    conv_lhs => rw [← Jordan.norm_mul_dir (norm_ne_zero (p := (c, t)) ht), he]
    congr 1
    rw [← Circle.coe_exp, Circle.exp_arg])
  rw [hpol h rfl, hpol h' hdir.symm]

/-- On the surface `‖1 - s²‖` is between `1/2` and `2`. -/
theorem norm_one_sub_sq_mem {p : Circle × ℂ} (h : p ∈ saddleSurface g) :
    ‖1 - p.2 ^ 2‖ ∈ Ioo (1 / 2 : ℝ) 2 := by
  have h' : ‖1 - p.2 ^ 2‖ = Real.exp _ := h
  have hb : |g (p.2 ^ 2) * (p.1 : ℂ).re| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_nonneg (hg.nonneg _)]
    calc _ ≤ (1 / 4 : ℝ) * 1 := mul_le_mul (hg.le _)
          ((abs_re_le_norm _).trans (le_of_eq (Circle.norm_coe p.1))) (abs_nonneg _) (by norm_num)
      _ = _ := mul_one _
  obtain ⟨h1, h2⟩ := abs_le.1 hb
  have e1 := Real.exp_bound_div_one_sub_of_interval (x := 1 / 4) (by norm_num) (by norm_num)
  rw [h']
  constructor
  · exact lt_of_lt_of_le (by linarith) (Real.add_one_le_exp _)
  · exact lt_of_le_of_lt ((Real.exp_le_exp.2 h2).trans e1) (by norm_num)

end IsSaddleProfile

end Manifold3.SeifertIsotopy

namespace Manifold3.SeifertBlocks

open SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) {ε : ℝ}

/-- The circles of radius one about a core lie over the boundary circle of its end. -/
theorem pants_ring_mem_round (i : Fin 3) (φ χ : ℝ) :
    B.pants (φ, ring i 0 χ) ∈ B.openTorus i '' {c | ‖c.1‖ = 1} := by
  have hd : (α i : ℝ) * b i - (β i : ℝ) * a i = 1 := by exact_mod_cast B.det i
  set θ : ℝ := b i * φ - a i * χ
  set t : ℝ := α i * χ - β i * φ
  refine ⟨(Complex.exp ((0 : ℝ) + (θ : ℂ) * I), Circle.exp t), ?_, ?_⟩
  · show ‖Complex.exp (((0 : ℝ) : ℂ) + (θ : ℂ) * I)‖ = 1
    rw [Complex.norm_exp]
    simp
  · rw [B.openTorus_exp, B.torus_exp]
    refine congrArg B.pants (Prod.ext ?_ (congrArg (ring i 0) ?_))
    · show (α i : ℝ) * θ + a i * t = φ
      linear_combination φ * hd
    · linear_combination χ * hd

/-- A saddle point of the pants. -/
theorem saddlePoint_mem_domain {s : ℂ} (hs : 1 - s ^ 2 ≠ 0) (hb : ‖s‖ < 9) :
    Sweep.saddlePoint s ∈ domain := by
  have hm := Sweep.norm_mul_saddlePoint s
  have hpos : (0 : ℝ) < 9 / 64 * ‖1 - s ^ 2‖ := by positivity
  refine ⟨mem_ball_zero_iff.2 ?_, ?_⟩
  · have := norm_add_le Sweep.saddle (((3 / 8 : ℝ) : ℂ) * s)
    rw [norm_mul, Sweep.saddle, norm_real, Real.norm_of_nonneg (by norm_num)] at this
    rw [Sweep.saddlePoint, Sweep.saddle]
    linarith
  · rintro (h | h)
    · rw [h, norm_zero, zero_mul] at hm
      exact hpos.ne hm
    · rw [show Sweep.saddlePoint s = Sweep.hole from h, sub_self, norm_zero, mul_zero] at hm
      exact hpos.ne hm

variable [T2Space M]

/-- The second push: from the rays of a coordinate to those from an end. -/
theorem exists_round_of_push (i : Fin 3) {p : ℂ} {r : ℝ} {V : Set ℂ} (hV : IsOpen V)
    (h0 : (0 : ℂ) ∉ V) (hVd : ∀ w ∈ V, p + w ∈ domain) {K : Set (Circle × ℂ)} (hK : IsCompact K)
    (hKV : ∀ x ∈ K, x.2 - p ∈ V) (hinj : InjOn (fun x => (x.1, dir (x.2 - p))) K)
    (hray : ∀ x ∈ K, ∀ ρ ∈ uIcc ‖x.2 - p‖ r, (ρ : ℂ) * dir (x.2 - p) ∈ V)
    (hring : ∀ ζ : Circle, ∃ χ, ring i 0 χ = p + (r : ℂ) * ζ) :
    ∃ h : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ h 1 ∧ ∀ x ∈ K,
      h (B.pants (arg (x.1 : ℂ), x.2)) ∈ B.openTorus i '' {c | ‖c.1‖ = 1} := by
  obtain ⟨h, hh, hhe⟩ := B.exists_isotopic_ray_push hV h0 (g := fun w => p + w) (by fun_prop)
    (fun v _ w _ e => add_left_cancel e) hVd
    (K := (fun x : Circle × ℂ => (x.1, x.2 - p)) '' K) (hK.image (by fun_prop))
    (by rintro _ ⟨x, hx, rfl⟩; exact hKV x hx)
    (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
      rw [hinj hx hy e])
    (τ := r) (by rintro _ ⟨x, hx, rfl⟩; exact hray x hx)
  refine ⟨h, hh, fun x hx => ?_⟩
  have := hhe _ ⟨x, hx, rfl⟩
  simp only [add_sub_cancel] at this
  obtain ⟨χ, hχ⟩ := hring (dir (x.2 - p))
  rw [this, ← hχ]
  exact B.pants_ring_mem_round i _ _

/-- **Off the dividing circle.** A connected compact piece of the middle level with `re s ≠ 0`
goes onto a round torus about the second or the third core. -/
theorem exists_round_of_re_ne_zero (hg : IsSaddleProfile (Sweep.profile ε)) {K : Set (Circle × ℂ)}
    (hK : IsCompact K) (hKc : IsPreconnected K) (hsub : K ⊆ saddleSurface (Sweep.profile ε))
    (hoff : ∀ x ∈ K, x.2.re ≠ 0) :
    ∃ h : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ h 1 ∧ ∃ i ∈ ({1, 2} : Set (Fin 3)), ∀ x ∈ K,
      h (B.pants (arg (x.1 : ℂ), Sweep.saddlePoint x.2)) ∈
        B.openTorus i '' {c | ‖c.1‖ = 1} := by
  obtain ⟨σ, hσK⟩ : ∃ σ : Bool, ∀ x ∈ K, decide (0 < x.2.re) = σ := by
    rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨true, by simp⟩
    have hf : ContinuousOn (fun x : Circle × ℂ => decide (0 < x.2.re)) K :=
      continuousOn_iff_continuous_domRestrict.2 (continuous_decide_pos
        (X := K) (f := fun x => (x.1.2).re) (by fun_prop) fun x => hoff _ x.2)
    exact ⟨_, fun x hx => hKc.constant hf hx hx₀⟩
  let S : ℂ → ℂ := fun u => sheetSign σ * halfPower (1 - u)
  have hS2 : ∀ u, S u ^ 2 = 1 - u := fun u => by simp [S, mul_pow, sheetSign_sq, halfPower_sq]
  let V : Set ℂ := {u | u ≠ 0 ∧ 1 - u ∈ slitPlane ∧ ‖u‖ < 2}
  have hV : IsOpen V := isOpen_ne.inter ((isOpen_slitPlane.preimage (by fun_prop)).inter
    (isOpen_lt continuous_norm continuous_const))
  have hSV : ∀ u ∈ V, S u ^ 2 = 1 - u ∧ ‖S u‖ < 9 ∧ decide (0 < (S u).re) = σ := fun u hu => by
    refine ⟨hS2 u, ?_, decide_re_sheetSign_mul hu.2.1⟩
    have : ‖S u‖ ^ 2 ≤ 3 := by
      rw [← norm_pow, hS2]
      linarith [norm_sub_le (1 : ℂ) u, hu.2.2, norm_one (α := ℂ)]
    nlinarith [norm_nonneg (S u)]
  have hKV : ∀ x ∈ K, 1 - x.2 ^ 2 ∈ V ∧ S (1 - x.2 ^ 2) = x.2 := fun x hx => by
    obtain ⟨h1, h2⟩ := hg.norm_one_sub_sq_mem (hsub hx)
    have hsl : x.2 ^ 2 ∈ slitPlane := by
      by_contra hns
      obtain ⟨r, hr, he⟩ := exists_real_of_notMem_slitPlane hns
      have hre := congrArg re he
      have him := congrArg im he
      simp [sq] at hre him
      have hi : x.2.im = 0 := by
        have : x.2.re * x.2.im = 0 := by linarith [him]
        exact (mul_eq_zero.1 this).resolve_left (hoff x hx)
      rw [hi] at hre
      nlinarith [mul_self_pos.2 (hoff x hx)]
    refine ⟨⟨IsSaddleProfile.norm_ne_zero (hsub hx), by rwa [sub_sub_cancel], h2⟩, ?_⟩
    simp only [S, sub_sub_cancel]
    rw [← hσK x hx]
    exact (eq_sheetSign_mul_halfPower hsl rfl).1.symm
  have hgc : ContinuousOn (fun u => Sweep.saddlePoint (S u)) V := fun u hu => by
    refine (continuousAt_const.add (continuousAt_const.mul (continuousAt_const.mul
      ?_))).continuousWithinAt
    exact ContinuousAt.cpow (continuousAt_const.sub continuousAt_id) continuousAt_const hu.2.1
  obtain ⟨h₁, hh₁, hh₁e⟩ := B.exists_isotopic_ray_push hV (fun h => h.1 rfl)
    (g := fun u => Sweep.saddlePoint (S u)) hgc
    (fun u hu v hv e => by
      have : S u = S v := by simpa [Sweep.saddlePoint] using e
      have := congrArg (· ^ 2) this
      simpa [hS2] using this)
    (fun u hu => saddlePoint_mem_domain (by rw [hS2, sub_sub_cancel]; exact hu.1) (hSV u hu).2.1)
    (K := (fun x : Circle × ℂ => (x.1, 1 - x.2 ^ 2)) '' K) (hK.image (by fun_prop))
    (by rintro _ ⟨x, hx, rfl⟩; exact (hKV x hx).1)
    (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
      obtain ⟨hc, hd⟩ : x.1 = y.1 ∧ dir (1 - x.2 ^ 2) = dir (1 - y.2 ^ 2) := by
        simpa using e
      refine Prod.ext hc ?_
      have hy' : (x.1, y.2) ∈ saddleSurface (Sweep.profile ε) := by rw [hc]; exact hsub hy
      exact hg.one_sub_sq_eq (hsub hx) hy' hd)
    (τ := 1 / 8) (by
      rintro _ ⟨x, hx, rfl⟩ ρ hρ
      obtain ⟨⟨hu0, hu1, hu2⟩, -⟩ := hKV x hx
      obtain ⟨h1, h2⟩ := hg.norm_one_sub_sq_mem (hsub hx)
      set u := 1 - x.2 ^ 2
      rw [uIcc_of_ge (by linarith)] at hρ
      refine ⟨mul_ne_zero (ofReal_ne_zero.2 (by linarith [hρ.1] : ρ ≠ 0)) (Circle.coe_ne_zero _),
        ?_, ?_⟩
      · by_contra hns
        obtain ⟨r, hr, he⟩ := exists_real_of_notMem_slitPlane hns
        have hn : |1 - r| = ρ := by
          have := congrArg norm (show (ρ : ℂ) * dir u = ((1 - r : ℝ) : ℂ) by
            push_cast; linear_combination -he)
          rw [Jordan.norm_ofReal_mul_circle (by linarith [hρ.1]), norm_real, Real.norm_eq_abs] at this
          exact this.symm
        rw [abs_of_nonneg (by linarith)] at hn
        have hd : (dir u : ℂ) = 1 := by
          have hρ0 : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith [hρ.1])
          refine mul_left_cancel₀ hρ0 ?_
          rw [← hn] at he ⊢
          push_cast at he ⊢
          linear_combination -he
        have : 1 - u = ((1 - ‖u‖ : ℝ) : ℂ) := by
          conv_lhs => rw [← Jordan.norm_mul_dir hu0, hd]
          push_cast
          ring
        rw [this, ofReal_mem_slitPlane] at hu1
        linarith [hρ.2]
      · rw [Jordan.norm_ofReal_mul_circle (by linarith [hρ.1])]
        linarith [hρ.2])
  -- the rays from the end
  let p : ℂ := if σ then Sweep.hole else 0
  let q : ℂ := if σ then 0 else Sweep.hole
  have hpq : ‖p - q‖ = 3 / 4 := by cases σ <;> simp [p, q, Sweep.norm_hole]
  let z : Circle × ℂ → ℂ := fun x =>
    Sweep.saddlePoint (S (((1 / 8 : ℝ) : ℂ) * dir (1 - x.2 ^ 2)))
  have hsmall : ∀ ζ : Circle, ((1 / 8 : ℝ) : ℂ) * (ζ : ℂ) ∈ V := fun ζ => by
    have hn : ‖((1 / 8 : ℝ) : ℂ) * (ζ : ℂ)‖ = 1 / 8 := Jordan.norm_ofReal_mul_circle (by norm_num) _
    refine ⟨norm_ne_zero_iff.1 (by rw [hn]; norm_num), mem_slitPlane_iff.2 (Or.inl ?_),
      by rw [hn]; norm_num⟩
    have := re_le_norm (((1 / 8 : ℝ) : ℂ) * (ζ : ℂ))
    rw [hn] at this
    simp only [sub_re, one_re]
    linarith
  have hzmem : ∀ x, ‖z x - p‖ * ‖z x - q‖ = 9 / 512 ∧ ‖z x - p‖ ≤ 3 / 64 := fun x => by
    obtain ⟨hs2, -, hsg⟩ := hSV _ (hsmall (dir (1 - x.2 ^ 2)))
    set s := S (((1 / 8 : ℝ) : ℂ) * dir (1 - x.2 ^ 2))
    have hm := Sweep.norm_mul_saddlePoint s
    rw [hs2, sub_sub_cancel, Jordan.norm_ofReal_mul_circle (by norm_num)] at hm
    have hre : (Sweep.saddlePoint s).re = 3 / 8 + 3 / 8 * s.re := by
      simp [Sweep.saddlePoint, Sweep.saddle]
    have hz : z x = Sweep.saddlePoint s := rfl
    rw [hz]
    cases σ
    · have hneg : s.re ≤ 0 := by simpa using hsg
      have hfar : 3 / 8 ≤ ‖Sweep.saddlePoint s - Sweep.hole‖ := by
        refine le_trans ?_ ((neg_le_abs _).trans (abs_re_le_norm _))
        simp only [sub_re, hre, Sweep.hole, ofReal_re]
        linarith
      simp only [p, q, Bool.false_eq_true, if_false, sub_zero]
      exact ⟨by linarith, by nlinarith [norm_nonneg (Sweep.saddlePoint s)]⟩
    · have hpos : 0 < s.re := by simpa using hsg
      have hfar : 3 / 8 ≤ ‖Sweep.saddlePoint s‖ := by
        refine le_trans ?_ (re_le_norm _)
        rw [hre]
        linarith
      simp only [p, q, if_true, sub_zero]
      exact ⟨by linarith,
        by nlinarith [norm_nonneg (Sweep.saddlePoint s - Sweep.hole)]⟩
  have hzc : ContinuousOn (fun x : Circle × ℂ => (x.1, z x)) K :=
    continuousOn_fst.prodMk (hgc.comp ((continuousOn_const.mul
      ((continuous_subtype_val.comp_continuousOn (Jordan.continuousOn_dir.comp
        (by fun_prop) fun x hx => IsSaddleProfile.norm_ne_zero (hsub hx))))))
      fun x _ => hsmall _)
  let W : Set ℂ := {w | w ≠ 0 ∧ ‖w‖ < 3 / 4}
  have hpd : ∀ w ∈ W, p + w ∈ domain := fun w ⟨hw0, hw⟩ => by
    have hhole := Sweep.norm_hole
    refine ⟨mem_ball_zero_iff.2 ?_, ?_⟩
    · have := norm_add_le p w
      have : ‖p‖ ≤ 3 / 4 := by cases σ <;> norm_num [p, hhole]
      linarith
    · have hne : ∀ e : ℂ, ‖e‖ = 3 / 4 → w ≠ e := fun e he h => by rw [h, he] at hw; linarith
      rintro (h | h) <;> cases σ
      · exact hw0 (by simpa [p] using h)
      · exact hne (-Sweep.hole) (by simpa using hhole) (by
          simp only [p, if_true] at h; linear_combination h)
      · exact hne Sweep.hole hhole (by simpa [p, Sweep.hole] using h)
      · exact hw0 (by simpa [p, Sweep.hole] using h)
  obtain ⟨h₂, hh₂, hh₂e⟩ := B.exists_round_of_push (if σ then 2 else 1) (p := p) (r := 1 / 4)
    (V := W)
    (isOpen_ne.inter (isOpen_lt continuous_norm continuous_const)) (fun h => h.1 rfl) hpd
    (K := (fun x => (x.1, z x)) '' K) (hK.image_of_continuousOn hzc)
    (by
      rintro _ ⟨x, -, rfl⟩
      obtain ⟨h1, h2⟩ := hzmem x
      exact ⟨fun h => by rw [h, norm_zero, zero_mul] at h1; norm_num at h1, by linarith⟩)
    (by
      rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ e
      obtain ⟨hc, hd⟩ : x.1 = y.1 ∧ dir (z x - p) = dir (z y - p) := by
        simpa using e
      refine Prod.ext hc ?_
      obtain ⟨hx1, hx2⟩ := hzmem x
      obtain ⟨hy1, hy2⟩ := hzmem y
      exact eq_of_norm_mul_norm hpq
        (fun h => by rw [h, norm_zero, zero_mul] at hx1; norm_num at hx1)
        (fun h => by rw [h, norm_zero, zero_mul] at hy1; norm_num at hy1)
        hd (hx1.trans hy1.symm) (Or.inl ⟨hx2, hy2⟩))
    (by
      rintro _ ⟨x, -, rfl⟩ ρ hρ
      obtain ⟨hx1, hx2⟩ := hzmem x
      have hpos : 0 < ‖z x - p‖ := norm_pos_iff.2 fun h => by
        rw [h, norm_zero, zero_mul] at hx1; norm_num at hx1
      rw [uIcc_of_le (by linarith)] at hρ
      refine ⟨mul_ne_zero (ofReal_ne_zero.2 (by linarith [hρ.1] : ρ ≠ 0)) (Circle.coe_ne_zero _),
        ?_⟩
      rw [Jordan.norm_ofReal_mul_circle (by linarith [hρ.1])]
      linarith [hρ.2])
    (fun ζ => ⟨-arg (ζ : ℂ), by
      have hζ : (ζ : ℂ) = Complex.exp ((arg (ζ : ℂ) : ℂ) * I) := by
        rw [← Circle.coe_exp, Circle.exp_arg]
      conv_rhs => rw [hζ]
      cases σ <;> simp [p, ring, innerRadius_zero, Sweep.hole, neg_mul]⟩)
  refine ⟨h₂ * h₁, by simpa using hh₂.mul hh₁, if σ then 2 else 1, by cases σ <;> simp,
    fun x hx => ?_⟩
  have := hh₁e _ ⟨x, hx, rfl⟩
  simp only [(hKV x hx).2] at this
  show h₂ (h₁ _) ∈ _
  rw [this]
  exact hh₂e (x.1, z x) ⟨x, hx, rfl⟩

/-- **Off the bottom circle.** A compact piece of the middle level off the real segment
`|s| < 1` goes onto a round torus about the bottom core. -/
theorem exists_round_of_off_segment (hg : IsSaddleProfile (Sweep.profile ε))
    {K : Set (Circle × ℂ)} (hK : IsCompact K) (hsub : K ⊆ saddleSurface (Sweep.profile ε))
    (hoff : ∀ x ∈ K, x.2.im ≠ 0 ∨ 1 ≤ |x.2.re|) :
    ∃ h : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ h 1 ∧ ∀ x ∈ K,
      h (B.pants (arg (x.1 : ℂ), Sweep.saddlePoint x.2)) ∈
        B.openTorus 0 '' {c | ‖c.1‖ = 1} := by
  let T : ℂ → ℂ := fun v => v * halfPower (1 + 1 / v ^ 2)
  let R : ℂ → ℂ := fun s => s * halfPower (1 + -1 / s ^ 2)
  let V : Set ℂ := {v | (v ≠ 0 ∧ 1 + 1 / v ^ 2 ∈ slitPlane) ∧ ‖v‖ < 6}
  have hKs : ∀ x ∈ K, x.2 ≠ 0 ∧ 1 + -1 / x.2 ^ 2 ∈ slitPlane := fun x hx => by
    have hs0 : x.2 ≠ 0 := fun h0 => by
      have := hoff x hx
      norm_num [h0] at this
    refine ⟨hs0, ?_⟩
    by_contra hns
    obtain ⟨r, hr, he⟩ := exists_real_of_notMem_slitPlane hns
    have hne := IsSaddleProfile.norm_ne_zero (hsub hx)
    have he' : ((1 - r : ℝ) : ℂ) * x.2 ^ 2 = 1 := by
      field_simp at he
      push_cast
      linear_combination he
    have hre := congrArg re he'
    have him := congrArg im he'
    simp [sq] at hre him
    have hprod : x.2.re * x.2.im = 0 := by
      rcases him with h | h
      · linarith
      · linarith
    rcases mul_eq_zero.1 hprod with h | h
    · rw [h] at hre
      nlinarith [mul_self_nonneg x.2.im]
    · have h1 : 1 ≤ x.2.re * x.2.re := by
        have := (hoff x hx).resolve_left (by simp [h])
        nlinarith [abs_mul_abs_self x.2.re]
      rw [h] at hre
      have hr0 : r = 0 := le_antisymm hr (by nlinarith)
      apply hne
      rw [hr0] at he'
      push_cast at he'
      linear_combination -he'
  have hR : ∀ x ∈ K, R x.2 ≠ 0 ∧ 1 + 1 / R x.2 ^ 2 ∈ slitPlane ∧ T (R x.2) = x.2 ∧
      R x.2 ^ 2 = x.2 ^ 2 - 1 ∧ ‖R x.2‖ < 2 := fun x hx => by
    obtain ⟨hv0, hv2, hv1, hv⟩ := root_shift (hKs x hx).1 (hKs x hx).2
    rw [neg_neg] at hv1 hv
    have h2 : R x.2 ^ 2 = x.2 ^ 2 - 1 := by rw [hv2]; ring
    refine ⟨hv0, hv1, hv, h2, ?_⟩
    have hn := (hg.norm_one_sub_sq_mem (hsub hx)).2
    rw [← norm_neg, neg_sub, ← h2, norm_pow] at hn
    nlinarith [norm_nonneg (R x.2)]
  have hT : ∀ v ∈ V, T v ^ 2 = v ^ 2 + 1 ∧ ‖T v‖ < 9 ∧
      T v * halfPower (1 + -1 / T v ^ 2) = v := fun v ⟨⟨hv0, hv1⟩, hv⟩ => by
    obtain ⟨-, h2, -, h3⟩ := root_shift hv0 hv1
    refine ⟨h2, ?_, h3⟩
    have : ‖T v‖ ^ 2 ≤ ‖v‖ ^ 2 + 1 := by
      rw [← norm_pow, h2, ← norm_pow]
      exact (norm_add_le _ _).trans_eq (by rw [norm_one])
    nlinarith [norm_nonneg (T v), norm_nonneg v]
  have hV : IsOpen V := (ContinuousOn.isOpen_inter_preimage (f := fun v : ℂ => 1 + 1 / v ^ 2)
    (continuousOn_const.add (continuousOn_const.div (continuousOn_id.pow 2)
      fun v hv => pow_ne_zero 2 hv)) isOpen_ne isOpen_slitPlane).inter
    (isOpen_lt continuous_norm continuous_const)
  have hgc : ContinuousOn (fun v => Sweep.saddlePoint (T v)) V := fun v hv =>
    (continuousAt_const.add (continuousAt_const.mul
      (continuousAt_root_shift hv.1.1 hv.1.2))).continuousWithinAt
  have hRc : ContinuousOn (fun x : Circle × ℂ => R x.2) K := fun x hx =>
    ((continuousAt_root_shift (hKs x hx).1 (hKs x hx).2).comp
      continuousAt_snd).continuousWithinAt
  obtain ⟨h₁, hh₁, hh₁e⟩ := B.exists_isotopic_ray_push hV (fun h => h.1.1 rfl)
    (g := fun v => Sweep.saddlePoint (T v)) hgc
    (fun u hu v hv e => by
      have he : T u = T v := by simpa [Sweep.saddlePoint] using e
      rw [← (hT u hu).2.2, ← (hT v hv).2.2, he])
    (fun v hv => saddlePoint_mem_domain (by
      rw [(hT v hv).1, sub_add_cancel_right]
      exact neg_ne_zero.2 (pow_ne_zero 2 hv.1.1)) (hT v hv).2.1)
    (K := (fun x : Circle × ℂ => (x.1, R x.2)) '' K)
    (hK.image_of_continuousOn (continuousOn_fst.prodMk hRc))
    (by
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨h0, h1, -, -, hn⟩ := hR x hx
      exact ⟨⟨h0, h1⟩, by linarith⟩)
    (by
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
      obtain ⟨hc, hd⟩ : x.1 = y.1 ∧ dir (R x.2) = dir (R y.2) := by simpa using e
      refine Prod.ext hc ?_
      obtain ⟨hx0, -, -, hx2, -⟩ := hR x hx
      obtain ⟨hy0, -, -, hy2, -⟩ := hR y hy
      have hdd : ∀ v : ℂ, v ≠ 0 → (dir (-(v ^ 2)) : ℂ) = -((dir v : ℂ) ^ 2) := fun v hv => by
        rw [Jordan.coe_dir (neg_ne_zero.2 (pow_ne_zero 2 hv)), Jordan.coe_dir hv, norm_neg,
          norm_pow, ofReal_pow, neg_div, div_pow]
      have hy' : (x.1, y.2) ∈ saddleSurface (Sweep.profile ε) := by rw [hc]; exact hsub hy
      have hsq : R x.2 ^ 2 = R y.2 ^ 2 := by
        have := hg.one_sub_sq_eq (hsub hx) hy' (Circle.coe_injective (by
          rw [show 1 - x.2 ^ 2 = -(R x.2 ^ 2) by rw [hx2]; ring,
            show 1 - y.2 ^ 2 = -(R y.2 ^ 2) by rw [hy2]; ring, hdd _ hx0, hdd _ hy0, hd]))
        rw [hx2, hy2]
        linear_combination -this
      have hn : ‖R x.2‖ = ‖R y.2‖ := by
        have := congrArg norm hsq
        simpa [norm_pow] using this
      show R x.2 = R y.2
      rw [← Jordan.norm_mul_dir hx0, ← Jordan.norm_mul_dir hy0, hn, hd])
    (τ := 4) (by
      rintro _ ⟨x, hx, rfl⟩ ρ hρ
      obtain ⟨h0, h1, -, -, hn⟩ := hR x hx
      set v := R x.2
      rw [uIcc_of_le (by linarith)] at hρ
      have hρ0 : 0 < ρ := lt_of_lt_of_le (norm_pos_iff.2 h0) hρ.1
      refine ⟨⟨mul_ne_zero (ofReal_ne_zero.2 hρ0.ne') (Circle.coe_ne_zero _), ?_⟩, ?_⟩
      · have ht : (‖v‖ / ρ) ^ 2 ≤ 1 :=
          pow_le_one₀ (by positivity) ((div_le_one hρ0).2 hρ.1)
        convert StarConvex.add_smul_mem starConvex_one_slitPlane h1
          (sq_nonneg (‖v‖ / ρ)) ht using 1
        have hv' : (ρ : ℂ) * dir v = ((ρ / ‖v‖ : ℝ) : ℂ) * v := by
          conv_rhs => arg 2; rw [← Jordan.norm_mul_dir h0]
          push_cast
          have : (‖v‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 h0)
          field_simp
        rw [hv', Complex.real_smul]
        push_cast
        field_simp
      · rw [Jordan.norm_ofReal_mul_circle hρ0.le]
        linarith [hρ.2])
  -- the rays from the outer end
  have hfour : ∀ ζ : Circle, ((4 : ℝ) : ℂ) * (ζ : ℂ) ∈ V := fun ζ => by
    have hn : ‖((4 : ℝ) : ℂ) * (ζ : ℂ)‖ = 4 := Jordan.norm_ofReal_mul_circle (by norm_num) _
    refine ⟨⟨norm_ne_zero_iff.1 (by rw [hn]; norm_num), mem_slitPlane_of_norm_lt_one ?_⟩,
      by rw [hn]; norm_num⟩
    rw [norm_div, norm_one, norm_pow, hn]
    norm_num
  let z : Circle × ℂ → ℂ := fun x =>
    Sweep.saddlePoint (T (((4 : ℝ) : ℂ) * dir (R x.2)))
  have hzmem : ∀ x, ‖z x‖ * ‖z x - Sweep.hole‖ = 9 / 4 ∧ ‖z x‖ ∈ Ioo (3 / 4 : ℝ) 4 := fun x => by
    have hm := Sweep.norm_mul_saddlePoint (T (((4 : ℝ) : ℂ) * dir (R x.2)))
    rw [(hT _ (hfour _)).1, sub_add_cancel_right, norm_neg, norm_pow,
      Jordan.norm_ofReal_mul_circle (by norm_num)] at hm
    have h1 := norm_sub_le (z x) Sweep.hole
    have h2 := norm_sub_norm_le (z x) Sweep.hole
    rw [Sweep.norm_hole] at h1 h2
    change ‖z x‖ * ‖z x - Sweep.hole‖ = _ at hm
    have h0 := norm_nonneg (z x)
    norm_num at hm
    exact ⟨hm, by nlinarith, by nlinarith⟩
  have hzc : ContinuousOn (fun x : Circle × ℂ => (x.1, z x)) K :=
    continuousOn_fst.prodMk (hgc.comp (continuousOn_const.mul
      (continuous_subtype_val.comp_continuousOn (Jordan.continuousOn_dir.comp hRc
        fun x hx => (hR x hx).1))) fun x _ => hfour _)
  have hne : ∀ x, z x - 0 ≠ 0 := fun x h => by
    have := (hzmem x).2.1
    rw [sub_zero] at h
    norm_num [h] at this
  obtain ⟨h₂, hh₂, hh₂e⟩ := B.exists_round_of_push 0 (p := 0) (r := 2)
    (V := {w | 3 / 4 < ‖w‖ ∧ ‖w‖ < 4})
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
    (fun h => by have := h.1; norm_num at this)
    (fun w ⟨hw, hw4⟩ => by
      refine ⟨mem_ball_zero_iff.2 (by simpa using hw4), ?_⟩
      rintro (h | h)
      · rw [zero_add] at h
        norm_num [h] at hw
      · rw [zero_add, mem_singleton_iff] at h
        rw [h, show ((3 / 4 : ℝ) : ℂ) = Sweep.hole from rfl, Sweep.norm_hole] at hw
        exact lt_irrefl _ hw)
    (K := (fun x => (x.1, z x)) '' K) (hK.image_of_continuousOn hzc)
    (by
      rintro _ ⟨x, -, rfl⟩
      simpa using (hzmem x).2)
    (by
      rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ e
      obtain ⟨hc, hd⟩ : x.1 = y.1 ∧ dir (z x - 0) = dir (z y - 0) := by simpa using e
      refine Prod.ext hc ?_
      exact eq_of_norm_mul_norm (q := Sweep.hole) (by simp [Sweep.norm_hole]) (hne x) (hne y) hd
        (by simp only [sub_zero]; exact (hzmem x).1.trans (hzmem y).1.symm)
        (Or.inr ⟨by simpa using (hzmem x).2.1, by simpa using (hzmem y).2.1⟩))
    (by
      rintro _ ⟨x, -, rfl⟩ ρ hρ
      obtain ⟨-, hx⟩ := hzmem x
      have hI : ρ ∈ Ioo (3 / 4 : ℝ) 4 :=
        (convex_Ioo (3 / 4 : ℝ) 4).ordConnected.uIcc_subset hx
          (show (2 : ℝ) ∈ Ioo (3 / 4 : ℝ) 4 from ⟨by norm_num, by norm_num⟩) (by simpa using hρ)
      simp only [mem_ofPred_eq, Jordan.norm_ofReal_mul_circle (by linarith [hI.1] : 0 ≤ ρ)]
      exact hI)
    (fun ζ => ⟨arg (ζ : ℂ), by
      simp only [ring, Matrix.cons_val_zero, outerRadius_zero, zero_add]
      rw [← Circle.coe_exp, Circle.exp_arg]⟩)
  refine ⟨h₂ * h₁, by simpa using hh₂.mul hh₁, fun x hx => ?_⟩
  have := hh₁e _ ⟨x, hx, rfl⟩
  simp only [(hR x hx).2.2.1] at this
  show h₂ (h₁ _) ∈ _
  rw [this]
  exact hh₂e (x.1, z x) ⟨x, hx, rfl⟩

end Manifold3.SeifertBlocks

end
