/-
Two annuli with no homotopic powers in a non-orientable surface with two or more crosscaps.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.CurvePairs.Basic
import Canon.Lemmas.NormalSurfaces.SeifertClass.CrosscapBasis
import Canon.Lemmas.Surface.CrosscapPolygon

/-!
# Unmatched annuli in a non-orientable surface

In the polygon with sides `a₁ a₁ a₂ a₂ ⋯` two half circles about the first vertex close up to the
circle of the square of `a₁`, and two about the second to the circle of `a₁ a₂`. A height on the
rim tells the first from the trivial one. The second is then followed on the double cover that
unfolds the first letter, where a second height winds once along it.

## Main results

* `Manifold3.SeifertIsotopy.exists_annuli_of_isNonorientableOfGenus`
-/

open Set Function Topology Metric
open NormalSurfaces.SeifertClass.Crosscap
open Surface.CrosscapPolygon (edgePoint)
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {g : ℕ} {B : Type*} {f : closedBall (0 : ℂ) 1 → B}

/-- The radius of the small half circle at the height `v`. -/
def bendRadius (v : ℝ) : ℝ := 1 / 8 + Real.arctan v / (8 * π)

theorem bendRadius_mem (v : ℝ) : bendRadius v ∈ Ioo (1 / 16 : ℝ) (3 / 16) := by
  have h1 := Real.neg_pi_div_two_lt_arctan v
  have h2 := Real.arctan_lt_pi_div_two v
  have hpi := Real.pi_pos
  have hlo : -(1 / 16 : ℝ) < Real.arctan v / (8 * π) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hhi : Real.arctan v / (8 * π) < 1 / 16 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  constructor <;> unfold bendRadius <;> linarith

theorem continuous_bendRadius : Continuous bendRadius :=
  continuous_const.add (Real.continuous_arctan.div_const _)

theorem bendRadius_injective : Injective bendRadius := fun a b h => Real.arctan_injective (by
  have := add_left_cancel h
  field_simp at this
  exact this)

/-- The point of the half circle about the vertex `c` with signed radius `r`. -/
def bendPoint (g c : ℕ) (r : ℝ) (z : Circle) : closedBall (0 : ℂ) 1 :=
  point g (1 - |r| * |(z : ℂ).im| / 2) (c + r * (z : ℂ).re)

/-- The two half circles: the small one above, the one with signed radius `R` below. -/
def bentMap (f : closedBall (0 : ℂ) 1 → B) (g c : ℕ) (R : ℝ → ℝ) (p : Circle × ℝ) : B :=
  if 0 ≤ (p.1 : ℂ).im then f (bendPoint g c (-bendRadius p.2) p.1)
  else f (bendPoint g c (R (bendRadius p.2)) p.1)

variable (hfib : ∀ z w, f z = f w ↔ Relation.EqvGen (Surface.CrosscapRel g) z w)

omit hfib in
theorem circle_re_of_im_eq_zero {z : Circle} (h : (z : ℂ).im = 0) :
    (z : ℂ).re = 1 ∨ (z : ℂ).re = -1 := by
  have h2 := Circle.normSq_coe z
  rw [Complex.normSq_apply, h, mul_zero, add_zero] at h2
  exact mul_self_eq_one_iff.1 h2

variable [TopologicalSpace B]

omit hfib in
/-- The half circles with ends glued make a map of the annulus. -/
theorem continuous_bentMap (hf : Continuous f) (c : ℕ) {R : ℝ → ℝ} (hR : Continuous R)
    (hglue : ∀ d ∈ Ioo (1 / 16 : ℝ) (3 / 16), ∀ x : ℝ, (x = 1 ∨ x = -1) →
      f (edgePoint g (c + -d * x)) = f (edgePoint g (c + R d * x))) :
    Continuous (bentMap f g c R) := by
  have hd := continuous_bendRadius
  have hpt : ∀ r : ℝ → ℝ, Continuous r →
      Continuous fun p : Circle × ℝ => f (bendPoint g c (r p.2) p.1) := fun r hr =>
    hf.comp ((continuous_point g).comp₂ (by fun_prop) (by fun_prop))
  refine Continuous.if (fun p hp => ?_) (hpt (fun v => -bendRadius v) hd.neg)
    (hpt (fun v => R (bendRadius v)) (hR.comp hd))
  have h0 : (p.1 : ℂ).im = 0 :=
    ((frontier_le_subset_eq continuous_const (by fun_prop)) hp).symm
  show f (bendPoint _ _ _ _) = f (bendPoint _ _ _ _)
  simp only [bendPoint, h0, abs_zero, mul_zero, zero_div, sub_zero, point_one]
  exact hglue _ (bendRadius_mem p.2) _ (circle_re_of_im_eq_zero h0)

include hfib

omit [TopologicalSpace B] in
/-- Points with one image, off the vertices and near one another on the rim, are equal. -/
theorem coord_eq_of_apply_point_eq (hg : 0 < g) {h h' u u' : ℝ} (hh : h ∈ Ico (0 : ℝ) 1)
    (hh' : h' ∈ Ico (0 : ℝ) 1) (hu : u ∈ Ioo (0 : ℝ) (2 * g)) (hu' : u' ∈ Ioo (0 : ℝ) (2 * g))
    (hrim : h = 0 → |u - u'| < 1 ∧ ∀ m : ℤ, u ≠ m)
    (e : f (point g (1 - h) u) = f (point g (1 - h') u')) : h = h' ∧ u = u' := by
  have hr : ∀ {h : ℝ}, h ∈ Ico (0 : ℝ) 1 → 1 - h ∈ Ioc (0 : ℝ) 1 := fun hh =>
    ⟨by linarith [hh.2], by linarith [hh.1]⟩
  have hlt : |u - u'| < 2 * g := abs_lt.2 ⟨by linarith [hu.1, hu'.2], by linarith [hu.2, hu'.1]⟩
  have hrad := radius_eq_of_apply_point_eq hg hfib (hr hh) (hr hh') e
  obtain rfl : h = h' := by linarith
  refine ⟨rfl, ?_⟩
  by_cases h0 : h = 0
  · subst h0
    obtain ⟨hnear, hint⟩ := hrim rfl
    obtain ⟨m, hm⟩ | ⟨j, a, s, hs, rfl⟩ := exists_int_or_side (Ioo_subset_Icc_self hu)
    · exact absurd hm (hint m)
    obtain ⟨m, hm⟩ | ⟨i, b, t, ht, rfl⟩ := exists_int_or_side (Ioo_subset_Icc_self hu')
    · obtain ⟨k, hk⟩ := exists_int_of_apply_point_eq hg hfib (hr hh) (hr hh) hm e
      exact absurd hk (hint k)
    obtain ⟨rfl, rfl, -, hab⟩ := (apply_point_side_eq_iff hg hfib (hr hh) (hr hh) hs ht).1 e
    obtain rfl | hne := eq_or_ne a b
    · rfl
    · exfalso
      have : |((a : ℕ) : ℝ) - (b : ℕ)| < 1 := by
        convert hnear using 2; ring
      fin_cases a <;> fin_cases b <;> simp at this hne
  · have hn : ‖(point g (1 - h) u : ℂ)‖ < 1 := by
      rw [norm_point (Ioc_subset_Icc_self (hr hh))]
      linarith [lt_of_le_of_ne hh.1 (Ne.symm h0)]
    rcases (eqvGen_crosscapRel_iff hg _ _).1 ((hfib _ _).1 e) with e' | ⟨⟨m, hm⟩, -⟩ | e' | e'
    · obtain ⟨-, k, hk⟩ := point_eq_point hg (hr hh) (hr hh) e'
      exact eq_of_eq_add_mul hk hlt
    · rw [hm] at hn
      exact absurd hn (not_lt.2 (Circle.norm_coe _).ge)
    · obtain ⟨_, _, _, hz, -⟩ := e'
      rw [hz, Circle.norm_coe] at hn
      exact absurd hn (lt_irrefl 1)
    · obtain ⟨_, _, _, -, hw⟩ := e'
      rw [hw, Circle.norm_coe] at hn
      exact absurd hn (lt_irrefl 1)

omit [TopologicalSpace B] in
/-- The half circles are disjoint and embedded. -/
theorem bentMap_injective (hg : 2 ≤ g) {c : ℕ} (hc : c = 1 ∨ c = 2) {R : ℝ → ℝ}
    (hRlt : ∀ d ∈ Ioo (1 / 16 : ℝ) (3 / 16), 3 / 4 < |R d| ∧ |R d| < 19 / 16 ∧
      |R d| < c ∧ c + |R d| < 2 * g)
    (hRinj : ∀ d ∈ Ioo (1 / 16 : ℝ) (3 / 16), ∀ d' ∈ Ioo (1 / 16 : ℝ) (3 / 16),
      R d ^ 2 = R d' ^ 2 → R d = R d' ∧ d = d') :
    Injective (bentMap f g c R) := by
  have hc1 : (1 : ℝ) ≤ c := by rcases hc with rfl | rfl <;> norm_num
  have hgR : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hc2 : (c : ℝ) + 3 / 16 < 2 * g := by rcases hc with rfl | rfl <;> push_cast <;> linarith
  intro p q e
  obtain ⟨z, v⟩ := p
  obtain ⟨w, v'⟩ := q
  simp only [bentMap] at e
  have hd := bendRadius_mem v
  have hd' := bendRadius_mem v'
  have hfinal : bendRadius v = bendRadius v' → v = v' := fun h => bendRadius_injective h
  generalize bendRadius v = d at e hd hfinal
  generalize bendRadius v' = d' at e hd' hfinal
  have hz := Circle.normSq_coe z
  have hw := Circle.normSq_coe w
  rw [Complex.normSq_apply] at hz hw
  have hre : ∀ x : Circle, |(x : ℂ).re| ≤ 1 ∧ |(x : ℂ).im| ≤ 1 := fun x =>
    ⟨(Complex.abs_re_le_norm _).trans (Circle.norm_coe x).le,
      (Complex.abs_im_le_norm _).trans (Circle.norm_coe x).le⟩
  -- coordinates in range
  have hcoord : ∀ (x : Circle) (r : ℝ), |r| < 2 → |r| < c → c + |r| < 2 * g →
      |r| * |(x : ℂ).im| / 2 ∈ Ico (0 : ℝ) 1 ∧
        (c : ℝ) + r * (x : ℂ).re ∈ Ioo (0 : ℝ) (2 * g) := fun x r h2 h3 h4 => by
    have h5 : |r * (x : ℂ).re| ≤ |r| := by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg r) (hre x).1
    obtain ⟨h6, h7⟩ := abs_le.1 h5
    refine ⟨⟨by positivity, ?_⟩, ⟨by linarith, by linarith⟩⟩
    nlinarith [(hre x).2, abs_nonneg r, abs_nonneg (x : ℂ).im]
  have hsmall : ∀ {d : ℝ}, d ∈ Ioo (1 / 16 : ℝ) (3 / 16) → |(-d)| = d := fun hd => by
    rw [abs_neg, abs_of_pos (by linarith [hd.1])]
  have key : ∀ (r r' : ℝ), |r| < 2 → |r| < c → c + |r| < 2 * g → |r'| < 2 → |r'| < c →
      c + |r'| < 2 * g → r ≠ 0 → r' ≠ 0 →
      ((z : ℂ).im = 0 → |r| < 1 / 4 ∧ |r'| < 1 / 4) →
      f (bendPoint g c r z) = f (bendPoint g c r' w) →
      |r| * |(z : ℂ).im| = |r'| * |(w : ℂ).im| ∧ r * (z : ℂ).re = r' * (w : ℂ).re ∧
        r ^ 2 = r' ^ 2 := by
    intro r r' a1 a2 a3 b1 b2 b3 hr0 hr0' hsm e
    obtain ⟨hh, hu⟩ := hcoord z r a1 a2 a3
    obtain ⟨hh', hu'⟩ := hcoord w r' b1 b2 b3
    have hrim : |r| * |(z : ℂ).im| / 2 = 0 →
        |(c : ℝ) + r * (z : ℂ).re - (c + r' * (w : ℂ).re)| < 1 ∧
          ∀ m : ℤ, (c : ℝ) + r * (z : ℂ).re ≠ m := fun h0 => by
      have him : (z : ℂ).im = 0 := by
        simpa [hr0] using h0
      obtain ⟨s1, s2⟩ := hsm him
      have hzre : |r * (z : ℂ).re| = |r| := by
        rcases circle_re_of_im_eq_zero him with h | h <;> simp [h]
      have h5 : |r' * (w : ℂ).re| ≤ |r'| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg r') (hre w).1
      refine ⟨?_, fun m hm => ?_⟩
      · rw [show (c : ℝ) + r * (z : ℂ).re - (c + r' * (w : ℂ).re) =
          r * (z : ℂ).re - r' * (w : ℂ).re by ring]
        linarith [abs_sub (r * (z : ℂ).re) (r' * (w : ℂ).re)]
      · have h1 : |((m - c : ℤ) : ℝ)| < 1 := by
          push_cast; rw [← hm, add_sub_cancel_left, hzre]; linarith
        have h2 : m - c = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
        have h3 : r * (z : ℂ).re = 0 := by
          have : (m : ℝ) = c := by exact_mod_cast (by omega : m = (c : ℤ))
          linarith
        rw [h3, abs_zero] at hzre
        exact hr0 (abs_eq_zero.1 hzre.symm)
    obtain ⟨e1, e2⟩ := coord_eq_of_apply_point_eq hfib (by omega) hh hh' hu hu' hrim e
    have e1' : |r| * |(z : ℂ).im| = |r'| * |(w : ℂ).im| := by linarith
    have e2' : r * (z : ℂ).re = r' * (w : ℂ).re := by linarith
    refine ⟨e1', e2', ?_⟩
    have s1 := congrArg (fun x : ℝ => x ^ 2) e1'
    have s2 := congrArg (fun x : ℝ => x ^ 2) e2'
    simp only [mul_pow, sq_abs] at s1 s2
    linear_combination s1 + s2 - r ^ 2 * hz + r' ^ 2 * hw
  have hd2 : ∀ {d : ℝ}, d ∈ Ioo (1 / 16 : ℝ) (3 / 16) →
      |(-d)| < 2 ∧ |(-d)| < c ∧ c + |(-d)| < 2 * g ∧ -d ≠ 0 := fun hd => by
    rw [hsmall hd]
    refine ⟨by linarith [hd.2], by linarith [hd.2], by linarith [hd.2], ?_⟩
    linarith [hd.1]
  have hR2 : ∀ {d : ℝ}, d ∈ Ioo (1 / 16 : ℝ) (3 / 16) →
      |R d| < 2 ∧ |R d| < c ∧ c + |R d| < 2 * g ∧ R d ≠ 0 := fun hd => by
    obtain ⟨h1, h2, h3, h4⟩ := hRlt _ hd
    exact ⟨by linarith, h3, h4, fun h => by rw [h, abs_zero] at h1; linarith⟩
  have hmixed : ∀ {r d : ℝ}, d ∈ Ioo (1 / 16 : ℝ) (3 / 16) → 3 / 4 < |r| →
      (-d) ^ 2 ≠ r ^ 2 := fun {r d} hd hr h => by
    rw [neg_sq, ← sq_abs r] at h
    nlinarith [hd.1, hd.2]
  have hfin : ∀ (r : ℝ), r ≠ 0 → (0 ≤ (z : ℂ).im ↔ 0 ≤ (w : ℂ).im) →
      |r| * |(z : ℂ).im| = |r| * |(w : ℂ).im| → r * (z : ℂ).re = r * (w : ℂ).re → z = w :=
    fun r hr0 hs h1 h2 => Circle.ext (Complex.ext (mul_left_cancel₀ hr0 h2) (by
      have h3 := mul_left_cancel₀ (abs_ne_zero.2 hr0) h1
      by_cases h : 0 ≤ (z : ℂ).im
      · rwa [abs_of_nonneg h, abs_of_nonneg (hs.1 h)] at h3
      · rw [abs_of_neg (not_le.1 h), abs_of_neg (not_le.1 (mt hs.2 h))] at h3
        linarith))
  obtain ⟨a1, a2, a3, a0⟩ := hd2 hd
  obtain ⟨a1', a2', a3', a0'⟩ := hd2 hd'
  obtain ⟨b1, b2, b3, b0⟩ := hR2 hd
  obtain ⟨b1', b2', b3', b0'⟩ := hR2 hd'
  by_cases hz0 : 0 ≤ (z : ℂ).im <;> by_cases hw0 : 0 ≤ (w : ℂ).im
  · rw [if_pos hz0, if_pos hw0] at e
    obtain ⟨e1, e2, e3⟩ := key _ _ a1 a2 a3 a1' a2' a3' a0 a0' (fun _ => by
      rw [hsmall hd, hsmall hd']; exact ⟨by linarith [hd.2], by linarith [hd'.2]⟩) e
    rw [neg_sq, neg_sq] at e3
    obtain hv : d = d' := (sq_eq_sq₀ (by linarith [hd.1]) (by linarith [hd'.1])).1 e3
    rw [← hv] at e1 e2
    exact Prod.ext (hfin _ a0 (by simp [hz0, hw0]) e1 e2) (hfinal hv)
  · rw [if_pos hz0, if_neg hw0] at e
    by_cases him : (z : ℂ).im = 0
    · have hh := (hcoord z _ a1 a2 a3)
      have hh' := (hcoord w _ b1' b2' b3')
      have hrad := radius_eq_of_apply_point_eq (by omega : 0 < g) hfib
        (r := 1 - |(-d)| * |(z : ℂ).im| / 2) (r' := 1 - |R d'| * |(w : ℂ).im| / 2)
        ⟨by linarith [hh.1.2], by linarith [hh.1.1]⟩
        ⟨by linarith [hh'.1.2], by linarith [hh'.1.1]⟩ e
      rw [him, abs_zero, mul_zero, zero_div] at hrad
      have : 0 < |R d'| * |(w : ℂ).im| :=
        mul_pos (abs_pos.2 b0') (abs_pos.2 (not_le.1 hw0).ne)
      linarith
    · exact absurd (key _ _ a1 a2 a3 b1' b2' b3' a0 b0' (fun h => absurd h him) e).2.2
        (hmixed hd (hRlt _ hd').1)
  · rw [if_neg hz0, if_pos hw0] at e
    exact absurd (key _ _ b1 b2 b3 a1' a2' a3' b0 a0'
      (fun h => absurd h.ge hz0) e).2.2.symm (hmixed hd' (hRlt _ hd).1)
  · rw [if_neg hz0, if_neg hw0] at e
    obtain ⟨e1, e2, e3⟩ := key _ _ b1 b2 b3 b1' b2' b3' b0 b0' (fun h => absurd h.ge hz0) e
    obtain ⟨hRR, hv⟩ := hRinj d hd d' hd' e3
    rw [← hRR] at e1 e2
    exact Prod.ext (hfin _ b0 (by simp [hz0, hw0]) e1 e2) (hfinal hv)

omit hfib in
/-- An injective map of the annulus to a surface is an open embedding. -/
theorem isOpenEmbedding_annulus (hplanar : ∀ x : B, Surface.IsPlanarAt x)
    {e : C(Circle × ℝ, B)} (he : Injective e) : IsOpenEmbedding e := by
  let G : ℝ × ℝ → B := fun p => e (Circle.exp p.1, p.2)
  have hG : Continuous G := e.continuous.comp (by fun_prop)
  have hloc : IsLocallyInjective G := fun p => by
    obtain ⟨h, hp, hh⟩ := Circle.isCoveringMap_exp.isLocalHomeomorph p.1
    refine ⟨h.source ×ˢ univ, h.open_source.prod isOpen_univ, ⟨hp, trivial⟩,
      fun a ha b hb hab => ?_⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (he hab)
    exact Prod.ext (h.injOn ha.1 hb.1 (by rwa [← hh])) h2
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap e.continuous he fun W hW => ?_
  have hs : Surjective fun p : ℝ × ℝ => (Circle.exp p.1, p.2) := fun q => by
    obtain ⟨t, ht⟩ := Circle.exp_surjective q.1
    exact ⟨(t, q.2), Prod.ext ht rfl⟩
  have himage : e '' W = G '' ((fun p : ℝ × ℝ => (Circle.exp p.1, p.2)) ⁻¹' W) := by
    rw [show G = e ∘ fun p : ℝ × ℝ => (Circle.exp p.1, p.2) from rfl, image_comp,
      image_preimage_eq W hs]
  rw [himage]
  exact isOpenMap_of_isLocallyInjective hplanar hG hloc _ (hW.preimage (by fun_prop))

omit hfib in
/-- Along a circle of a bent annulus a map to the circle with real logarithms `F` and `F'` on the
two halves winds as often as their changes say. -/
theorem degree_bentMap {χ : C(Circle, Circle)} {F F' : ℝ → ℝ} (hF : Continuous F)
    (hF' : Continuous F') (hmid : F π = F' π)
    (h : ∀ t ∈ Icc (0 : ℝ) π, Circle.exp (F t) = χ (Circle.exp t))
    (h' : ∀ t ∈ Ioo π (2 * π), Circle.exp (F' t) = χ (Circle.exp t))
    (h'' : Circle.exp (F' (2 * π)) = χ 1) :
    (Circle.degree χ : ℝ) * (2 * π) = F' (2 * π) - F 0 := by
  have hG : Continuous fun t => if t ≤ π then F t else F' t :=
    hF.if_le hF' continuous_id continuous_const fun t ht => by
      obtain rfl : t = π := ht
      exact hmid
  have hpi := Real.pi_pos
  have := Circle.degree_mul_two_pi_of_lift_Icc (f := χ) hG fun t ht => by
    split_ifs with hle
    · exact h t ⟨ht.1, hle⟩
    · rcases ht.2.lt_or_eq with h2 | h2
      · exact h' t ⟨not_le.1 hle, h2⟩
      · rw [h2, Circle.exp_two_pi]; exact h''
  rwa [if_pos hpi.le, if_neg (by linarith)] at this

omit hfib in
/-- The height on the rim that climbs to `k` at the vertex `k` and falls back. -/
def tentHeight (k t : ℝ) : ℝ := max 0 (k - |t - k|)

omit hfib in
/-- Two maps of the disc with the tents as values on the rim. -/
theorem exists_tents (hg : 2 ≤ g) :
    ∃ P Q : C(closedBall (0 : ℂ) 1, ℝ),
      ∀ t ∈ Icc (0 : ℝ) (2 * g), P (edgePoint g t) = tentHeight 2 t ∧
        Q (edgePoint g t) = tentHeight 1 t := by
  have hgR : (2 : ℝ) ≤ g := by exact_mod_cast hg
  have hends : ∀ k : ℝ, 0 ≤ k → k ≤ 2 → tentHeight k 0 = tentHeight k (2 * g) := fun k h0 h1 => by
    unfold tentHeight
    rw [zero_sub, abs_neg, abs_of_nonneg h0, sub_self, abs_of_nonneg (by linarith),
      max_eq_left le_rfl, max_eq_left (by linarith)]
  obtain ⟨P, hP, -⟩ := Surface.CrosscapPolygon.exists_extension_rim (E := ℝ) (by omega : 0 < g)
    (tentHeight 2) (by unfold tentHeight; fun_prop) (hends 2 (by norm_num) le_rfl)
  obtain ⟨Q, hQ, -⟩ := Surface.CrosscapPolygon.exists_extension_rim (E := ℝ) (by omega : 0 < g)
    (tentHeight 1) (by unfold tentHeight; fun_prop) (hends 1 zero_le_one (by norm_num))
  exact ⟨P, Q, fun t ht => ⟨hP t ht, hQ t ht⟩⟩

omit hfib in
/-- The circle with the height `P`. -/
def heightAngle (P : C(closedBall (0 : ℂ) 1, ℝ)) : C(closedBall (0 : ℂ) 1, Circle) :=
  ⟨fun z => Circle.exp (2 * π * P z), by fun_prop⟩

omit hfib in
/-- The circle of half the height `P`. -/
def halfAngle (P : C(closedBall (0 : ℂ) 1, ℝ)) : C(closedBall (0 : ℂ) 1, Circle) :=
  ⟨fun z => Circle.exp (π * P z), by fun_prop⟩

omit hfib in
/-- The values of the two circles that agree on related points. -/
def foldValue (P Q : C(closedBall (0 : ℂ) 1, ℝ)) :
    C(closedBall (0 : ℂ) 1, Circle × ℝ × ℂ) :=
  ⟨fun z => (heightAngle P z, (heightAngle Q z : ℂ).re,
    (halfAngle P z : ℂ) * ((heightAngle Q z : ℂ).im : ℂ)), by fun_prop⟩

omit hfib in
/-- The heights of the two sides of a letter. -/
theorem tentHeight_side (j : Fin g) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (j : ℕ) = 0 ∧ tentHeight 2 (2 * (j : ℕ) + 1 + s) = tentHeight 2 (2 * (j : ℕ) + s) + 1 ∧
        tentHeight 1 (2 * (j : ℕ) + 1 + s) = 1 - tentHeight 1 (2 * (j : ℕ) + s) ∨
      (j : ℕ) = 1 ∧ tentHeight 2 (2 * (j : ℕ) + 1 + s) = tentHeight 2 (2 * (j : ℕ) + s) - 1 ∧
        tentHeight 1 (2 * (j : ℕ) + 1 + s) = 0 ∧ tentHeight 1 (2 * (j : ℕ) + s) = 0 ∨
      tentHeight 2 (2 * (j : ℕ) + 1 + s) = 0 ∧ tentHeight 2 (2 * (j : ℕ) + s) = 0 ∧
        tentHeight 1 (2 * (j : ℕ) + 1 + s) = 0 ∧ tentHeight 1 (2 * (j : ℕ) + s) = 0 := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain hj | hj | hj : (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ 2 ≤ (j : ℕ) := by omega
  · refine Or.inl ⟨hj, ?_, ?_⟩ <;> simp only [hj, tentHeight, Nat.cast_zero, mul_zero, zero_add]
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), max_eq_right (by linarith),
        max_eq_right (by linarith)]
      ring
    · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), max_eq_right (by linarith),
        max_eq_right (by linarith)]
      ring
  · refine Or.inr (Or.inl ⟨hj, ?_, ?_, ?_⟩) <;>
      simp only [hj, tentHeight, Nat.cast_one, mul_one]
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), max_eq_right (by linarith),
        max_eq_right (by linarith)]
      ring
    all_goals rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]
  · have h : (2 : ℝ) ≤ (j : ℕ) := by exact_mod_cast hj
    refine Or.inr (Or.inr ⟨?_, ?_, ?_, ?_⟩) <;> unfold tentHeight <;>
      rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]

omit [TopologicalSpace B] in
/-- The values agree on points with one image. -/
theorem foldValue_eq {P Q : C(closedBall (0 : ℂ) 1, ℝ)}
    (hPQ : ∀ t ∈ Icc (0 : ℝ) (2 * g), P (edgePoint g t) = tentHeight 2 t ∧
      Q (edgePoint g t) = tentHeight 1 t) {z w : closedBall (0 : ℂ) 1} (h : f z = f w) :
    foldValue P Q z = foldValue P Q w := by
  have key : ∀ z w, Surface.CrosscapRel g z w → foldValue P Q z = foldValue P Q w := fun z w h => by
    obtain ⟨j, s, hs, rfl, rfl⟩ := exists_of_crosscapRel h
    have hj : ((j : ℕ) : ℝ) + 1 ≤ g := by exact_mod_cast j.isLt
    have hj0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
    obtain ⟨p1, q1⟩ := hPQ (2 * (j : ℕ) + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    obtain ⟨p2, q2⟩ := hPQ (2 * (j : ℕ) + 1 + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    simp only [foldValue, heightAngle, halfAngle, ContinuousMap.coe_mk, p1, q1, p2, q2]
    rcases tentHeight_side j hs with ⟨-, h1, h2⟩ | ⟨-, h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
    · rw [h1, h2]
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only
      · rw [mul_add, Circle.exp_add, mul_one, Circle.exp_two_pi, mul_one]
      · rw [mul_sub, Circle.exp_sub, mul_one, Circle.exp_two_pi, one_div,
          Circle.coe_inv_eq_conj, Complex.conj_re]
      · rw [mul_sub, Circle.exp_sub, mul_one, Circle.exp_two_pi, one_div,
          Circle.coe_inv_eq_conj, Complex.conj_im, mul_add, Circle.exp_add, mul_one,
          Circle.coe_mul, Circle.coe_exp π, Complex.exp_pi_mul_I]
        push_cast
        ring
    · rw [h1, h2, h3]
      refine Prod.ext ?_ (Prod.ext rfl (by simp))
      rw [mul_sub, Circle.exp_sub, mul_one, Circle.exp_two_pi, div_one]
    · rw [h1, h2, h3, h4]
  have h' := (hfib z w).1 h
  induction h' with
  | rel a b hab => exact key a b hab
  | refl => rfl
  | symm a b _ ih => exact (ih ((hfib _ _).2 ‹_›)).symm
  | trans a b c h₁ h₂ ih₁ ih₂ => exact (ih₁ ((hfib _ _).2 h₁)).trans (ih₂ ((hfib _ _).2 h₂))

omit hfib in
/-- **The double cover.** A loop with values lifted to the torus that dies in the base lifts with
second winding zero. -/
theorem degree_eq_zero_of_nullhomotopic {Ψ : C(B, Circle × ℝ × ℂ)}
    (hΨ : ∀ b, ∃ z w : Circle, Ψ b = (z * z, (w : ℂ).re, (z : ℂ) * ((w : ℂ).im : ℂ)))
    {γ : C(Circle, B)} (hγ : γ.Nullhomotopic) {z w : C(Circle, Circle)}
    (hval : ∀ x, Ψ (γ x) = (z x * z x, (w x : ℂ).re, (z x : ℂ) * ((w x : ℂ).im : ℂ))) :
    Circle.degree w = 0 := by
  obtain ⟨b, ⟨H⟩⟩ := hγ
  let A : C(unitInterval × Circle, Circle) :=
    ⟨fun p => (Ψ (H p)).1, continuous_fst.comp (Ψ.continuous.comp H.continuous)⟩
  let A₀ : C(Circle, Circle) := A.comp ⟨fun x => (0, x), by fun_prop⟩
  have hA₀ : Circle.degree A₀ = 0 := by
    have h : A₀.Homotopic (ContinuousMap.const Circle (A (1, 1))) :=
      ⟨{ toContinuousMap := A
         map_zero_left := fun x => rfl
         map_one_left := fun x => by simp [A] }⟩
    rw [Circle.degree_eq_of_homotopic h, Circle.degree_const]
  obtain ⟨θ₀, hθ₀⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero hA₀
  let θ := Circle.isCoveringMap_exp.liftHomotopy A θ₀ fun x => hθ₀ x
  have hθ : ∀ p, Circle.exp (θ p) = A p := fun p =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts A θ₀ fun x => hθ₀ x) p
  let Z : C(unitInterval × Circle, Circle) := ⟨fun p => Circle.exp (θ p / 2), by fun_prop⟩
  have hZ : ∀ p, Z p * Z p = (Ψ (H p)).1 := fun p => by
    show Circle.exp (θ p / 2) * Circle.exp (θ p / 2) = A p
    rw [← Circle.exp_add, add_halves, hθ]
  let W : unitInterval × Circle → ℂ := fun p =>
    ((Ψ (H p)).2.1 : ℂ) + Complex.I * ((Ψ (H p)).2.2 / (Z p : ℂ))
  have hWc : Continuous W :=
    (Complex.continuous_ofReal.comp ((continuous_fst.comp continuous_snd).comp
      (Ψ.continuous.comp H.continuous))).add (continuous_const.mul
        (((continuous_snd.comp continuous_snd).comp (Ψ.continuous.comp H.continuous)).div
          (continuous_subtype_val.comp Z.continuous) fun p => Circle.coe_ne_zero _))
  have hsign : ∀ {a c : Circle}, a * a = c * c → (a : ℂ) = (c : ℂ) ∨ (a : ℂ) = -(c : ℂ) :=
    fun {a c} h => mul_self_eq_mul_self_iff.1 (by rw [← Circle.coe_mul, h, Circle.coe_mul])
  have hW : ∀ p, ∀ a c : Circle, Ψ (H p) = (a * a, (c : ℂ).re, (a : ℂ) * ((c : ℂ).im : ℂ)) →
      ((a : ℂ) = (Z p : ℂ) → W p = (c : ℂ)) ∧
        ((a : ℂ) = -(Z p : ℂ) → W p = (starRingEnd ℂ) (c : ℂ)) := fun p a c h => by
    constructor <;> intro e <;> simp only [W, h, e]
    · rw [mul_div_cancel_left₀ _ (Circle.coe_ne_zero _), mul_comm Complex.I, Complex.re_add_im]
    · rw [neg_mul, neg_div, mul_div_cancel_left₀ _ (Circle.coe_ne_zero _)]
      apply Complex.ext <;> simp
  have hWn : ∀ p, ‖W p‖ = 1 := fun p => by
    obtain ⟨a, c, h⟩ := hΨ (H p)
    have hsq : a * a = Z p * Z p := by rw [hZ, h]
    rcases hsign hsq with e | e
    · rw [(hW p a c h).1 e, Circle.norm_coe]
    · rw [(hW p a c h).2 e, Complex.norm_conj, Circle.norm_coe]
  let K : C(unitInterval × Circle, Circle) :=
    ⟨fun p => ⟨W p, mem_sphere_zero_iff_norm.2 (hWn p)⟩, hWc.subtype_mk _⟩
  let K₀ : C(Circle, Circle) := K.comp ⟨fun x => (0, x), by fun_prop⟩
  let K₁ : C(Circle, Circle) := K.comp ⟨fun x => (1, x), by fun_prop⟩
  have hK₀ : Circle.degree K₀ = Circle.degree K₁ := Circle.degree_eq_of_homotopic
    ⟨{ toContinuousMap := K
       map_zero_left := fun x => rfl
       map_one_left := fun x => rfl }⟩
  have hK₁ : Circle.degree K₁ = 0 := by
    have hz : ∀ x, Z (1, x) = Z (1, 1) := fun x => by
      have h1 := Circle.eq_of_exp_eq (F := fun x => θ (1, x)) (G := fun _ => θ (1, 1))
        (by fun_prop) continuous_const (fun x => by
          rw [hθ, hθ]; simp [A]) 1 rfl
      simp [Z, congrFun h1 x]
    rw [show K₁ = ContinuousMap.const Circle (K₁ 1) from ContinuousMap.ext fun x =>
      Circle.ext (by
        show W (1, x) = W (1, 1)
        simp only [W, hz x, H.apply_one]
        rfl), Circle.degree_const]
  have hsq : ∀ x, ((z x : ℂ) / (Z (0, x) : ℂ)) ^ 2 = 1 := fun x => by
    rw [div_pow, pow_two, pow_two, ← Circle.coe_mul, ← Circle.coe_mul, hZ, H.apply_zero, hval,
      div_self (Circle.coe_ne_zero _)]
  have hK : K₀ = w ∨ K₀ = ⟨fun x => (w x)⁻¹, (w.continuous).inv⟩ := by
    have hcase := isPreconnected_univ.eq_one_or_eq_neg_one_of_sq_eq
      (f := fun x => (z x : ℂ) / (Z (0, x) : ℂ))
      (((continuous_subtype_val.comp z.continuous).div
        (continuous_subtype_val.comp (Z.continuous.comp (by fun_prop)))
        fun x => Circle.coe_ne_zero _).continuousOn) fun x _ => hsq x
    refine hcase.imp (fun h => ?_) fun h => ?_ <;>
      refine ContinuousMap.ext fun x => Circle.ext ?_
    · exact (hW (0, x) (z x) (w x) (by rw [H.apply_zero, hval])).1
        (by simpa [div_eq_one_iff_eq (Circle.coe_ne_zero _)] using h (mem_univ x))
    · refine ((hW (0, x) (z x) (w x) (by rw [H.apply_zero, hval])).2 ?_).trans
        (Circle.coe_inv_eq_conj _).symm
      have := h (mem_univ x)
      simp only [Pi.neg_apply, Pi.one_apply] at this
      rwa [div_eq_iff (Circle.coe_ne_zero _), neg_one_mul] at this
  rcases hK with h | h
  · rw [← h, hK₀, hK₁]
  · have e : (⟨fun x => (w x)⁻¹, (w.continuous).inv⟩ : C(Circle, Circle)) =
        (⟨fun x => x ^ (-1 : ℤ), continuous_zpow _⟩ : C(Circle, Circle)).comp w :=
      ContinuousMap.ext fun x => (zpow_neg_one (w x)).symm
    rw [h, e, Circle.degree_comp, Circle.degree_zpow] at hK₀
    omega

omit hfib in
/-- **Non-orientable surfaces with two or more crosscaps.** -/
theorem exists_annuli_of_isNonorientableOfGenus [T2Space B]
    (hB : Surface.IsNonorientableOfGenus B g) (hplanar : ∀ x : B, Surface.IsPlanarAt x)
    (hg : 2 ≤ g) :
    ∃ e₁ e₂ : C(Circle × ℝ, B), IsOpenEmbedding e₁ ∧ IsOpenEmbedding e₂ ∧
      ∀ (v w : ℝ) (n m : ℤ), (annulusLoop e₁ v n).Homotopic (annulusLoop e₂ w m) →
        n = 0 ∧ m = 0 := by
  obtain ⟨hg0, f, hf, hfib⟩ := hB
  obtain ⟨P, Q, hPQ⟩ := exists_tents hg
  have hgR : (2 : ℝ) ≤ g := by exact_mod_cast hg
  -- the glued ends
  have side : ∀ (j : Fin g) (s : ℝ), s ∈ Icc (0 : ℝ) 1 →
      f (edgePoint g (2 * (j : ℕ) + s)) = f (edgePoint g (2 * (j : ℕ) + 1 + s)) :=
    fun j s hs => (hfib _ _).2 (.rel _ _ ⟨j, s, hs, rfl, rfl⟩)
  let R₁ : ℝ → ℝ := fun d => 1 - d
  let R₂ : ℝ → ℝ := fun d => -(1 + d)
  have hglue₁ : ∀ d ∈ Ioo (1 / 16 : ℝ) (3 / 16), ∀ x : ℝ, (x = 1 ∨ x = -1) →
      f (edgePoint g ((1 : ℕ) + -d * x)) = f (edgePoint g ((1 : ℕ) + R₁ d * x)) := by
    rintro d hd x (rfl | rfl)
    all_goals
      have hs₁ : 1 - d ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hd.2], by linarith [hd.1]⟩
      have hs₀ : d ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hd.1], by linarith [hd.2]⟩
    · convert side ⟨0, by omega⟩ (1 - d) hs₁ using 3 <;>
        simp [R₁] <;> ring
    · convert (side ⟨0, by omega⟩ d hs₀).symm using 3 <;>
        simp [R₁]
  have hglue₂ : ∀ d ∈ Ioo (1 / 16 : ℝ) (3 / 16), ∀ x : ℝ, (x = 1 ∨ x = -1) →
      f (edgePoint g ((2 : ℕ) + -d * x)) = f (edgePoint g ((2 : ℕ) + R₂ d * x)) := by
    rintro d hd x (rfl | rfl)
    all_goals
      have hs₁ : 1 - d ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hd.2], by linarith [hd.1]⟩
      have hs₀ : d ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hd.1], by linarith [hd.2]⟩
    · convert (side ⟨0, by omega⟩ (1 - d) hs₁).symm
        using 3 <;> simp [R₂] <;> ring
    · convert side ⟨1, by omega⟩ d hs₀ using 3 <;>
        simp [R₂] <;> ring
  let e₁ : C(Circle × ℝ, B) :=
    ⟨bentMap f g 1 R₁, continuous_bentMap hf.continuous 1 (by fun_prop) hglue₁⟩
  let e₂ : C(Circle × ℝ, B) :=
    ⟨bentMap f g 2 R₂, continuous_bentMap hf.continuous 2 (by fun_prop) hglue₂⟩
  have hi₁ : Injective e₁ := bentMap_injective hfib hg (Or.inl rfl) (R := R₁) (fun d hd => by
      rw [abs_of_pos (by simp only [R₁]; linarith [hd.1, hd.2])]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [R₁] <;> push_cast <;> linarith [hd.1, hd.2])
    fun d hd d' hd' h => by
      have := (sq_eq_sq₀ (by simp only [R₁]; linarith [hd.1, hd.2])
        (by simp only [R₁]; linarith [hd'.2])).1 h
      exact ⟨this, by simp only [R₁] at this; linarith⟩
  have hi₂ : Injective e₂ := bentMap_injective hfib hg (Or.inr rfl) (R := R₂) (fun d hd => by
      rw [abs_of_neg (by simp only [R₂]; linarith [hd.1, hd.2])]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [R₂] <;> push_cast <;> linarith [hd.1, hd.2])
    fun d hd d' hd' h => by
      simp only [R₂, neg_sq] at h
      have := (sq_eq_sq₀ (by linarith [hd.1, hd.2]) (by linarith [hd'.1])).1 h
      exact ⟨by simp only [R₂]; linarith, by linarith⟩
  -- maps out of the surface
  have hfac : FactorsThrough (foldValue P Q) f := fun a b h => foldValue_eq hfib hPQ h
  let Ψ : C(B, Circle × ℝ × ℂ) := IsQuotientMap.lift (f := (⟨f, hf.continuous⟩ : C(_, B))) hf
    (foldValue P Q) hfac
  have hΨ : ∀ z, Ψ (f z) = foldValue P Q z := fun z => congrFun
    (congrArg DFunLike.coe (IsQuotientMap.lift_comp (f := (⟨f, hf.continuous⟩ : C(_, B))) hf
      (foldValue P Q) hfac)) z
  let χ : C(B, Circle) := ⟨fun b => (Ψ b).1, by fun_prop⟩
  -- the glued ends on the rim
  have hbend : ∀ (c : ℕ) (r : ℝ) (t : ℝ), Real.sin t = 0 →
      bendPoint g c r (Circle.exp t) = edgePoint g (c + r * Real.cos t) := fun c r t ht => by
    simp [bendPoint, point_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, ht]
  have him : ∀ t : ℝ, (Circle.exp t : ℂ).im = Real.sin t := fun t => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  have hneg : ∀ t ∈ Ioo π (2 * π), ¬ 0 ≤ (Circle.exp t : ℂ).im := fun t ht h => by
    rw [him, ← neg_neg (Real.sin t), neg_nonneg, ← Real.sin_sub_pi] at h
    linarith [Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 ht.1) (by linarith [ht.2] : t - π < π)]
  have hpos : ∀ t ∈ Icc (0 : ℝ) π, 0 ≤ (Circle.exp t : ℂ).im := fun t ht => by
    rw [him]; exact Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
  -- the degree of the height along the first annulus, and along the second
  have hdeg : ∀ (c : ℕ) (R : ℝ → ℝ) (e : C(Circle × ℝ, B)), ⇑e = bentMap f g c R → ∀ v,
      f (edgePoint g (c + -bendRadius v * 1)) = f (edgePoint g (c + R (bendRadius v) * 1)) →
      P (edgePoint g (c + -bendRadius v * -1)) =
        P (edgePoint g (c + R (bendRadius v) * -1)) + 1 →
      (Circle.degree (χ.comp (annulusLoop e v 1)) : ℝ) * (2 * π) = 2 * π *
        (P (edgePoint g (c + R (bendRadius v) * 1)) + 1 -
          P (edgePoint g (c + -bendRadius v * 1))) := fun c R e he v hs hmid => by
    have hval : ∀ t, (χ.comp (annulusLoop e v 1)) (Circle.exp t) =
        (foldValue P Q (if 0 ≤ (Circle.exp t : ℂ).im then
          bendPoint g c (-bendRadius v) (Circle.exp t) else
            bendPoint g c (R (bendRadius v)) (Circle.exp t))).1 := fun t => by
      show (Ψ (e (Circle.exp t ^ (1 : ℤ), v))).1 = _
      rw [zpow_one, he]
      unfold bentMap
      split_ifs <;> rw [hΨ]
    rw [degree_bentMap (χ := χ.comp (annulusLoop e v 1))
      (F := fun t => 2 * π * P (bendPoint g c (-bendRadius v) (Circle.exp t)))
      (F' := fun t => 2 * π * (P (bendPoint g c (R (bendRadius v)) (Circle.exp t)) + 1))
      (continuous_const.mul (P.continuous.comp ((continuous_point g).comp₂ (by fun_prop)
        (by fun_prop))))
      (continuous_const.mul ((P.continuous.comp ((continuous_point g).comp₂ (by fun_prop)
        (by fun_prop))).add continuous_const)) ?_ ?_ ?_ ?_]
    · rw [hbend _ _ _ (by simp), hbend _ _ _ (by simp), Real.cos_zero, Real.cos_two_pi]
      ring
    · rw [hbend _ _ _ Real.sin_pi, hbend _ _ _ Real.sin_pi, Real.cos_pi, hmid]
    · intro t ht
      rw [hval, if_pos (hpos t ht)]
      rfl
    · intro t ht
      rw [hval, if_neg (hneg t ht), mul_add, Circle.exp_add, mul_one, Circle.exp_two_pi, mul_one]
      rfl
    · show _ = (Ψ (e ((1 : Circle) ^ (1 : ℤ), v))).1
      rw [one_zpow, he]
      unfold bentMap
      rw [if_pos (by simp), hΨ, mul_add, Circle.exp_add, mul_one, Circle.exp_two_pi, mul_one]
      have hb := hbend c (R (bendRadius v)) (2 * π) (by simp)
      rw [Real.cos_two_pi, Circle.exp_two_pi] at hb
      have hb' := hbend c (-bendRadius v) 0 (by simp)
      rw [Real.cos_zero, Circle.exp_zero] at hb'
      dsimp only
      rw [hb, hb']
      exact (congrArg Prod.fst (foldValue_eq hfib hPQ hs)).symm
  have t2 : ∀ u : ℝ, |u - 2| ≤ 2 → tentHeight 2 u = 2 - |u - 2| := fun u hu => by
    rw [tentHeight, max_eq_right (by linarith)]
  have hdeg₁ : ∀ v, Circle.degree (χ.comp (annulusLoop e₁ v 1)) = 2 := fun v => by
    have hd := bendRadius_mem v
    generalize hdv : bendRadius v = d at hd
    have h := hdeg 1 R₁ e₁ rfl v (by rw [hdv]; exact hglue₁ d hd 1 (Or.inl rfl))
    rw [hdv] at h
    simp only [R₁, Nat.cast_one] at h
    have v1 : ∀ u : ℝ, 0 ≤ u → u ≤ 2 → P (edgePoint g u) = u := fun u h0 h2 => by
      rw [(hPQ u ⟨h0, by linarith⟩).1, t2 u (by rw [abs_le]; constructor <;> linarith),
        abs_of_nonpos (by linarith)]
      ring
    simp only [v1 _ (by linarith [hd.1, hd.2] : (0 : ℝ) ≤ 1 + -d * -1)
      (by linarith [hd.1, hd.2] : 1 + -d * -1 ≤ (2 : ℝ)),
      v1 _ (by linarith [hd.1, hd.2] : (0 : ℝ) ≤ 1 + (1 - d) * -1)
      (by linarith [hd.1, hd.2] : 1 + (1 - d) * -1 ≤ (2 : ℝ)),
      v1 _ (by linarith [hd.1, hd.2] : (0 : ℝ) ≤ 1 + (1 - d) * 1)
      (by linarith [hd.1, hd.2] : 1 + (1 - d) * 1 ≤ (2 : ℝ)),
      v1 _ (by linarith [hd.1, hd.2] : (0 : ℝ) ≤ 1 + -d * 1)
      (by linarith [hd.1, hd.2] : 1 + -d * 1 ≤ (2 : ℝ))] at h
    have h' := h (by ring)
    have : ((Circle.degree (χ.comp (annulusLoop e₁ v 1)) : ℤ) : ℝ) = (2 : ℤ) :=
      mul_right_cancel₀ (by positivity : (2 * π) ≠ 0) (h'.trans (by push_cast; ring))
    exact_mod_cast this
  have v2 : ∀ u : ℝ, 0 ≤ u → u ≤ 2 → P (edgePoint g u) = u := fun u h0 h2 => by
    rw [(hPQ u ⟨h0, by linarith⟩).1, t2 u (by rw [abs_le]; constructor <;> linarith),
      abs_of_nonpos (by linarith)]
    ring
  have v4 : ∀ u : ℝ, 2 ≤ u → u ≤ 4 → P (edgePoint g u) = 4 - u := fun u h0 h2 => by
    rw [(hPQ u ⟨by linarith, by linarith⟩).1, t2 u (by rw [abs_le]; constructor <;> linarith),
      abs_of_nonneg (by linarith)]
    ring
  have hdeg₂ : ∀ v, Circle.degree (χ.comp (annulusLoop e₂ v 1)) = 0 := fun v => by
    have hd := bendRadius_mem v
    generalize hdv : bendRadius v = d at hd
    have h := hdeg 2 R₂ e₂ rfl v (by rw [hdv]; exact hglue₂ d hd 1 (Or.inl rfl))
    rw [hdv] at h
    simp only [R₂, Nat.cast_ofNat] at h
    simp only [v4 _ (by linarith [hd.1, hd.2] : (2 : ℝ) ≤ 2 + -d * -1)
      (by linarith [hd.1, hd.2] : 2 + -d * -1 ≤ (4 : ℝ)),
      v4 _ (by linarith [hd.1, hd.2] : (2 : ℝ) ≤ 2 + -(1 + d) * -1)
      (by linarith [hd.1, hd.2] : 2 + -(1 + d) * -1 ≤ (4 : ℝ)),
      v2 _ (by linarith [hd.1, hd.2] : (0 : ℝ) ≤ 2 + -(1 + d) * 1)
      (by linarith [hd.1, hd.2] : 2 + -(1 + d) * 1 ≤ (2 : ℝ)),
      v2 _ (by linarith [hd.1, hd.2] : (0 : ℝ) ≤ 2 + -d * 1)
      (by linarith [hd.1, hd.2] : 2 + -d * 1 ≤ (2 : ℝ))] at h
    have h' := h (by ring)
    have : ((Circle.degree (χ.comp (annulusLoop e₂ v 1)) : ℤ) : ℝ) = (0 : ℤ) :=
      mul_right_cancel₀ (by positivity : (2 * π) ≠ 0) (h'.trans (by push_cast; ring))
    exact_mod_cast this
  refine ⟨e₁, e₂, isOpenEmbedding_annulus hplanar hi₁, isOpenEmbedding_annulus hplanar hi₂,
    fun v w n m h => ?_⟩
  have h1 := degree_mul_eq_of_homotopic χ h
  rw [hdeg₁, hdeg₂] at h1
  obtain rfl : n = 0 := by omega
  refine ⟨rfl, ?_⟩
  -- the lift of the second circle to the torus
  have hd := bendRadius_mem w
  generalize hdv : bendRadius w = d at hd
  let up : Circle → closedBall (0 : ℂ) 1 := bendPoint g 2 (-d)
  let low : Circle → closedBall (0 : ℂ) 1 := bendPoint g 2 (R₂ d)
  have hu : Continuous up := (continuous_point g).comp₂ (by fun_prop) (by fun_prop)
  have hl : Continuous low := (continuous_point g).comp₂ (by fun_prop) (by fun_prop)
  have hends : ∀ x : Circle, (x : ℂ).im = 0 →
      halfAngle P (up x) = Circle.exp π * halfAngle P (low x) ∧
        heightAngle Q (up x) = (heightAngle Q (low x))⁻¹ := fun x hx => by
    have hb : ∀ r, bendPoint g 2 r x = edgePoint g (2 + r * (x : ℂ).re) := fun r => by
      simp [bendPoint, hx, point_one]
    have q1 : ∀ u : ℝ, 0 ≤ u → u ≤ 4 → Q (edgePoint g u) = max 0 (1 - |u - 1|) := fun u h0 h4 =>
      (hPQ u ⟨h0, by linarith⟩).2
    simp only [halfAngle, heightAngle, ContinuousMap.coe_mk, up, low, hb, R₂]
    rcases circle_re_of_im_eq_zero hx with e | e <;> rw [e]
    · rw [v2 _ (by linarith [hd.1, hd.2]) (by linarith [hd.1, hd.2]),
        v2 _ (by linarith [hd.1, hd.2])
        (by linarith [hd.1, hd.2]), q1 _ (by linarith [hd.1, hd.2]) (by linarith [hd.1, hd.2]),
        q1 _ (by linarith [hd.1, hd.2]) (by linarith [hd.1, hd.2]),
        abs_of_nonneg (by linarith [hd.1, hd.2]),
        abs_of_nonpos (by linarith [hd.1, hd.2]), max_eq_right (by linarith [hd.1, hd.2]),
        max_eq_right (by linarith [hd.1, hd.2]), ← Circle.exp_add, ← Circle.exp_neg,
        Circle.exp_eq_exp,
        Circle.exp_eq_exp]
      exact ⟨⟨0, by push_cast; ring⟩, ⟨1, by push_cast; ring⟩⟩
    · rw [v4 _ (by linarith [hd.1, hd.2]) (by linarith [hd.1, hd.2]),
        v4 _ (by linarith [hd.1, hd.2])
        (by linarith [hd.1, hd.2]), q1 _ (by linarith [hd.1, hd.2]) (by linarith [hd.1, hd.2]),
        q1 _ (by linarith [hd.1, hd.2]) (by linarith [hd.1, hd.2]),
        abs_of_nonneg (by linarith [hd.1, hd.2]),
        abs_of_nonneg (by linarith [hd.1, hd.2]), max_eq_left (by linarith [hd.1, hd.2]),
        max_eq_left (by linarith [hd.1, hd.2]), ← Circle.exp_add, ← Circle.exp_neg,
        Circle.exp_eq_exp,
        Circle.exp_eq_exp]
      exact ⟨⟨0, by push_cast; ring⟩, ⟨0, by push_cast; ring⟩⟩
  have hfr : ∀ x : Circle, x ∈ frontier {x : Circle | 0 ≤ (x : ℂ).im} → (x : ℂ).im = 0 :=
    fun x hx => ((frontier_le_subset_eq continuous_const (by fun_prop)) hx).symm
  let z : C(Circle, Circle) :=
    ⟨fun x => if 0 ≤ (x : ℂ).im then halfAngle P (up x) else Circle.exp π * halfAngle P (low x),
      Continuous.if (fun x hx => (hends x (hfr x hx)).1) ((halfAngle P).continuous.comp hu)
        (continuous_const.mul ((halfAngle P).continuous.comp hl))⟩
  let k : C(Circle, Circle) :=
    ⟨fun x => if 0 ≤ (x : ℂ).im then heightAngle Q (up x) else (heightAngle Q (low x))⁻¹,
      Continuous.if (fun x hx => (hends x (hfr x hx)).2) ((heightAngle Q).continuous.comp hu)
        ((heightAngle Q).continuous.comp hl).inv⟩
  have hsq : ∀ y, halfAngle P y * halfAngle P y = heightAngle P y := fun y => by
    simp only [halfAngle, heightAngle, ContinuousMap.coe_mk, ← Circle.exp_add]
    ring_nf
  have hval : ∀ x, Ψ (e₂ (x, w)) =
      (z x * z x, (k x : ℂ).re, (z x : ℂ) * ((k x : ℂ).im : ℂ)) := fun x => by
    have hπ : Circle.exp π * Circle.exp π = 1 := by
      rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
    show Ψ (bentMap f g 2 R₂ (x, w)) = _
    simp only [bentMap, hdv, z, k, ContinuousMap.coe_mk]
    split_ifs with hx <;> rw [hΨ]
    · simp only [foldValue, ContinuousMap.coe_mk, hsq]
      rfl
    · refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · rw [mul_mul_mul_comm, hπ, one_mul, hsq]
        rfl
      · simp [foldValue, low]
      · simp [foldValue, low, Circle.coe_exp, Complex.exp_pi_mul_I]
  have hnull : (annulusLoop e₂ w m).Nullhomotopic :=
    ⟨e₁ (1, v), h.symm.trans (by
      rw [show annulusLoop e₁ v 0 = ContinuousMap.const Circle (e₁ (1, v)) from
        ContinuousMap.ext fun x => by simp])⟩
  have hk : Circle.degree (k.comp ⟨fun x => x ^ m, continuous_zpow m⟩) = 0 := by
    refine degree_eq_zero_of_nullhomotopic (Ψ := Ψ) (fun b => ?_) hnull
      (z := z.comp ⟨fun x => x ^ m, continuous_zpow m⟩) fun x => hval _
    obtain ⟨y, rfl⟩ := hf.surjective b
    exact ⟨halfAngle P y, heightAngle Q y, by rw [hΨ, hsq]; rfl⟩
  rw [Circle.degree_comp, Circle.degree_zpow] at hk
  refine (mul_eq_zero.1 hk).resolve_left fun h0 => ?_
  have hc : Continuous fun t => bendPoint g 2 (-d) (Circle.exp t) := hu.comp Circle.exp.continuous
  have hc' : Continuous fun t => bendPoint g 2 (R₂ d) (Circle.exp t) :=
    hl.comp Circle.exp.continuous
  have q : ∀ u : ℝ, 0 ≤ u → u ≤ 4 → Q (edgePoint g u) = max 0 (1 - |u - 1|) := fun u h0 h4 =>
    (hPQ u ⟨h0, by linarith⟩).2
  have := degree_bentMap (χ := k) (F := fun t => 2 * π * Q (bendPoint g 2 (-d) (Circle.exp t)))
    (F' := fun t => -(2 * π * Q (bendPoint g 2 (R₂ d) (Circle.exp t))))
    (continuous_const.mul (Q.continuous.comp hc))
    (continuous_const.mul (Q.continuous.comp hc')).neg
    (by
      rw [hbend _ _ _ Real.sin_pi, hbend _ _ _ Real.sin_pi, Real.cos_pi]
      simp only [R₂, Nat.cast_ofNat]
      rw [q _ (by linarith [hd.1, hd.2]) (by linarith [hd.1, hd.2]), q _ (by linarith [hd.1, hd.2])
        (by linarith [hd.1, hd.2]), abs_of_nonneg (by linarith [hd.1, hd.2]),
        abs_of_nonneg (by linarith [hd.1, hd.2]), max_eq_left (by linarith [hd.1, hd.2]),
        max_eq_left (by linarith [hd.1, hd.2])]
      ring)
    (fun t ht => by
      show _ = (if 0 ≤ (Circle.exp t : ℂ).im then _ else _)
      rw [if_pos (hpos t ht)]
      rfl)
    (fun t ht => by
      show _ = (if 0 ≤ (Circle.exp t : ℂ).im then _ else _)
      rw [if_neg (hneg t ht), Circle.exp_neg]
      rfl)
    (by
      have h1 := (hends 1 (by simp)).2
      show _ = (if 0 ≤ ((1 : Circle) : ℂ).im then _ else _)
      rw [if_pos (by simp), h1, Circle.exp_two_pi, Circle.exp_neg]
      rfl)
  rw [h0, Int.cast_zero, zero_mul, hbend _ _ _ (by simp : Real.sin (2 * π) = 0),
    hbend _ _ _ Real.sin_zero, Real.cos_two_pi, Real.cos_zero] at this
  simp only [R₂, Nat.cast_ofNat] at this
  rw [q _ (by linarith [hd.1, hd.2]) (by linarith [hd.1, hd.2]), q _ (by linarith [hd.1, hd.2])
    (by linarith [hd.1, hd.2]), abs_of_nonpos (by linarith [hd.1, hd.2]),
    abs_of_nonneg (by linarith [hd.1, hd.2]),
    max_eq_right (by linarith [hd.1, hd.2]), max_eq_right (by linarith [hd.1, hd.2])] at this
  nlinarith [Real.pi_pos]

end Manifold3.SeifertIsotopy

end
