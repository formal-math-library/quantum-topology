import Canon.Other.Proofs.Lemmas.Knot.ConnectedSumSurface.Splitting
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior

/-!
# The collar of the seam of a split exterior

When an exterior is split along an annulus into two others, the seam has a bicollar: a collar
coordinate of the boundary torus on each side, folded at the two corner circles so that the ends
of the seam run along the boundary torus of the whole exterior.

## Main results

* `Canon.IsExteriorSplitting.exists_seamCollar`
-/

noncomputable section

open Set Topology Real
open scoped ComplexConjugate

namespace Canon

/-- The parameter space of a seam: an interval times a circle. -/
abbrev SeamAnnulus : Type := Icc (-1 : ℝ) 1 × Circle

/-- A continuous map of a compact space times the line into a Hausdorff space is an open embedding
over `(-1, 1)` when it is injective there and each `(-ρ, ρ)` with `ρ < 1` has open image. -/
lemma isOpenEmbedding_of_isOpen_image {A X : Type*} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace X] [T2Space X] {F : A × ℝ → X} (hc : Continuous F)
    (hinj : InjOn F {p | p.2 ∈ Ioo (-1 : ℝ) 1})
    (hopen : ∀ ρ, 0 < ρ → ρ < 1 → IsOpen (F '' {p | p.2 ∈ Ioo (-ρ) ρ})) :
    IsOpenEmbedding fun p : A × Ioo (-1 : ℝ) 1 => F (p.1, p.2) := by
  have hc' : Continuous fun p : A × Ioo (-1 : ℝ) 1 => F (p.1, p.2) := hc.comp (by fun_prop)
  have hi : Function.Injective fun p : A × Ioo (-1 : ℝ) 1 => F (p.1, p.2) := fun p q e => by
    have := hinj (x₁ := (p.1, p.2)) (x₂ := (q.1, q.2)) p.2.2 q.2.2 e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 this
    exact Prod.ext e1 (Subtype.ext e2)
  refine .of_continuous_injective_isOpenMap hc' hi fun U hU => isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨⟨a, t⟩, haU, rfl⟩
  obtain ⟨ρ, hρ, hρ1⟩ := exists_between (abs_lt.2 t.2)
  have hρ0 : 0 < ρ := (abs_nonneg _).trans_lt hρ
  set K : Set (A × Ioo (-1 : ℝ) 1) := {p | (p.2 : ℝ) ∈ Icc (-ρ) ρ} with hKdef
  have hK : IsCompact K := by
    have : K = univ ×ˢ ((↑) ⁻¹' Icc (-ρ) ρ) := by ext; simp [hKdef]
    rw [this]
    exact isCompact_univ.prod (Subtype.isCompact_iff.2 (by
      rw [image_preimage_eq_of_subset (by
        rw [Subtype.range_coe]; exact Icc_subset_Ioo (by linarith) hρ1)]
      exact isCompact_Icc))
  have hclosed : IsClosed ((fun p : A × Ioo (-1 : ℝ) 1 => F (p.1, p.2)) '' (K \ U)) :=
    ((hK.diff hU).image hc').isClosed
  have hmem : F (a, t) ∈ F '' {p | p.2 ∈ Ioo (-ρ) ρ} \
      (fun p : A × Ioo (-1 : ℝ) 1 => F (p.1, p.2)) '' (K \ U) := by
    refine ⟨⟨(a, t), abs_lt.1 hρ, rfl⟩, ?_⟩
    rintro ⟨p, hp, e⟩
    exact hp.2 (hi (a₁ := p) (a₂ := (a, t)) e ▸ haU)
  refine Filter.mem_of_superset (((hopen ρ hρ0 hρ1).sdiff hclosed).mem_nhds hmem) ?_
  rintro _ ⟨⟨⟨b, s⟩, hs, rfl⟩, hnot⟩
  have hs' : s ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  refine ⟨(b, ⟨s, hs'⟩), by_contra fun h => hnot ⟨(b, ⟨s, hs'⟩), ⟨?_, h⟩, rfl⟩, rfl⟩
  exact ⟨hs.1.le, hs.2.le⟩

/-- The angle, in quarter turns, at distance `t` from the seam. -/
def foldAngle (x t : ℝ) : ℝ := x * (1 + t)

/-- The depth at distance `t` from the seam. -/
def foldDepth (x t : ℝ) : ℝ := min t ((1 + t) * (1 - |x|))

lemma foldDepth_nonneg {x t : ℝ} (hx : |x| ≤ 1) (ht : 0 ≤ t) : 0 ≤ foldDepth x t :=
  le_min ht (mul_nonneg (by linarith) (by linarith))

lemma fold_dist (x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    max (|foldAngle x t| - 1) 0 + foldDepth x t = t := by
  rw [foldAngle, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + t), foldDepth]
  rcases le_total (|x| * (1 + t)) 1 with h | h
  · rw [max_eq_right (by linarith), min_eq_left (by linarith)]; ring
  · rw [max_eq_left (by linarith), min_eq_right (by linarith)]; ring

lemma abs_foldAngle_lt_two {x t : ℝ} (hx : |x| ≤ 1) (ht : 0 ≤ t) (ht1 : t < 1) :
    |foldAngle x t| < 2 := by
  linarith [fold_dist x ht, foldDepth_nonneg hx ht, le_max_left (|foldAngle x t| - 1) 0]

/-- Every angle and depth are those of a point at their distance. -/
lemma exists_fold {X s : ℝ} (hs : 0 ≤ s) :
    ∃ x, |x| ≤ 1 ∧ foldAngle x (max (|X| - 1) 0 + s) = X ∧
      foldDepth x (max (|X| - 1) 0 + s) = s := by
  set t := max (|X| - 1) 0 + s
  have h0 : 0 ≤ max (|X| - 1) 0 := le_max_right _ _
  have ht : 0 < 1 + t := by linarith
  have h1 : |X| - 1 ≤ max (|X| - 1) 0 := le_max_left _ _
  have hx : |X / (1 + t)| = |X| / (1 + t) := by rw [abs_div, abs_of_pos ht]
  refine ⟨X / (1 + t), by rw [hx, div_le_one ht]; linarith, by rw [foldAngle]; field_simp, ?_⟩
  rw [foldDepth, hx, show (1 + t) * (1 - |X| / (1 + t)) = 1 + t - |X| by field_simp]
  rcases le_total |X| 1 with h | h
  · rw [min_eq_left (by linarith)]
    simp [t, max_eq_right (sub_nonpos.2 h)]
  · rw [min_eq_right (by linarith)]
    simp [t, max_eq_left (sub_nonneg.2 h)]; ring

lemma exp_half_pi_inj {X Y : ℝ} (hX : |X| < 2) (hY : |Y| < 2)
    (h : Circle.exp (π / 2 * X) = Circle.exp (π / 2 * Y)) : X = Y := by
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
  have hπ := pi_pos
  have hn' : X - Y = 4 * n := by nlinarith
  obtain rfl : n = 0 := by
    refine Int.abs_lt_one_iff.1 ?_
    have : |(n : ℝ)| < 1 := by
      have := abs_sub X Y
      rw [hn', abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at this
      linarith
    exact_mod_cast this
  simp at hn'
  linarith

lemma isOpenMap_exp_half_pi : IsOpenMap fun X : ℝ => Circle.exp (π / 2 * X) :=
  Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.comp
    (Homeomorph.mulLeft₀ (π / 2) (by positivity)).isOpenMap

lemma re_exp_half_pi (X : ℝ) : ((Circle.exp (π / 2 * X) : Circle) : ℂ).re = cos (π / 2 * X) := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- Half of the bicollar: the neighbourhood in an exterior of the half of the boundary torus
that a homeomorphism `e` of the circle names. -/
lemma IsTube.exists_halfCollar {τ : SolidTorus → SphereThree} (h : IsTube τ)
    (e : Circle ≃ₜ Circle) :
    ∃ q : SeamAnnulus × ℝ → knotExterior τ, Continuous q ∧
      InjOn q {p | p.2 ∈ Ico 0 1} ∧
      (∀ a t, 0 ≤ t → |(a : SeamAnnulus).1.1| = 1 ∨ t = 0 →
        q (a, t) = h.isTubeFamily.boundaryTorus ()
          (e (Circle.exp (π / 2 * (a.1.1 * (1 + t)))), a.2)) ∧
      (∀ a t z w, 0 ≤ t → t < 1 → q (a, t) = h.isTubeFamily.boundaryTorus () (e z, w) →
        0 ≤ (z : ℂ).re → t = 0) ∧
      (∀ z w : Circle, 0 ≤ (z : ℂ).re → ∃ a, h.isTubeFamily.boundaryTorus () (e z, w) = q (a, 0)) ∧
      ∀ ρ, 0 < ρ → ρ < 1 → IsOpen (q '' {p | p.2 ∈ Ico 0 ρ}) := by
  obtain ⟨f, hf, hτ⟩ := id h
  have hout : ∀ p : Circle × ℂ, f p ∈ knotExterior τ ↔ 1 ≤ ‖p.2‖ := fun p => by
    simp only [tubeExterior, iUnion_const, mem_compl_iff, mem_image, not_exists, not_and]
    constructor
    · intro hp
      by_contra hlt
      push Not at hlt
      exact hp (p.1, ⟨p.2, mem_closedBall_zero_iff.2 hlt.le⟩) hlt (hτ _)
    · intro hp x hx e
      have e' := congrArg Prod.snd (hf.injective ((hτ x).symm.trans e))
      have e'' : ‖(x.2 : ℂ)‖ = ‖p.2‖ := congrArg norm e'
      exact (show ‖(x.2 : ℂ)‖ < 1 from hx).not_ge (hp.trans_eq e''.symm)
  let g : SeamAnnulus × ℝ → Circle × ℂ := fun p =>
    (e (Circle.exp (π / 2 * foldAngle p.1.1.1 |p.2|)),
      ((1 + foldDepth p.1.1.1 |p.2| : ℝ) : ℂ) * (p.1.2 : ℂ))
  have habs : ∀ a : SeamAnnulus, |a.1.1| ≤ 1 := fun a => abs_le.2 a.1.2
  have hnorm : ∀ p, ‖(g p).2‖ = 1 + foldDepth p.1.1.1 |p.2| := fun p => by
    simp only [g, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
    exact Real.norm_of_nonneg (add_nonneg zero_le_one (foldDepth_nonneg (habs p.1) (abs_nonneg _)))
  let q : SeamAnnulus × ℝ → knotExterior τ := fun p => ⟨f (g p), (hout _).2 (by
    rw [hnorm]; linarith [foldDepth_nonneg (habs p.1) (abs_nonneg p.2)])⟩
  have hbdry : ∀ a t, 0 ≤ t → |(a : SeamAnnulus).1.1| = 1 ∨ t = 0 →
      q (a, t) = h.isTubeFamily.boundaryTorus ()
        (e (Circle.exp (π / 2 * (a.1.1 * (1 + t)))), a.2) := fun a t ht hor => by
    have hd : foldDepth a.1.1 t = 0 := by
      rcases hor with hx | rfl
      · simp [foldDepth, hx, ht]
      · simp [foldDepth, habs a]
    refine Subtype.ext ?_
    show f (g (a, t)) = τ _
    rw [hτ]
    simp [g, abs_of_nonneg ht, hd, foldAngle, SolidTorus.boundaryMap]
  refine ⟨q, ?_, ?_, hbdry, ?_, ?_, fun ρ hρ hρ1 => ?_⟩
  · refine (hf.continuous.comp ?_).subtype_mk _
    unfold g foldAngle foldDepth
    fun_prop
  · rintro ⟨a, t⟩ (ht : t ∈ Ico 0 1) ⟨a', t'⟩ (ht' : t' ∈ Ico 0 1) heq
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hf.injective (congrArg Subtype.val heq))
    have hn := congrArg (fun v : ℂ => ‖v‖) e2
    simp only [hnorm, abs_of_nonneg ht.1, abs_of_nonneg ht'.1, add_right_inj] at hn
    simp only [g, abs_of_nonneg ht.1, abs_of_nonneg ht'.1, hn] at e1 e2
    have hX := exp_half_pi_inj (abs_foldAngle_lt_two (habs a) ht.1 ht.2)
      (abs_foldAngle_lt_two (habs a') ht'.1 ht'.2) (e.injective e1)
    obtain rfl : t = t' := by rw [← fold_dist a.1.1 ht.1, ← fold_dist a'.1.1 ht'.1, hX, hn]
    have hpos : (0 : ℝ) < 1 + foldDepth a'.1.1 t := by
      linarith [foldDepth_nonneg (habs a') ht.1]
    exact Prod.ext (Prod.ext (Subtype.ext (mul_right_cancel₀ (by linarith [ht.1]) hX))
      (Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hpos.ne') e2))) rfl
  · intro a t z w ht ht1 heq hz
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1
      (hf.injective ((congrArg Subtype.val heq).trans (hτ (SolidTorus.boundaryMap (e z, w)))))
    simp only [g, abs_of_nonneg ht, SolidTorus.boundaryMap] at e1
    have hn := congrArg (fun v : ℂ => ‖v‖) e2
    simp only [hnorm, abs_of_nonneg ht, SolidTorus.boundaryMap, Circle.norm_coe] at hn
    rw [← e.injective e1, re_exp_half_pi] at hz
    have hX : |foldAngle a.1.1 t| ≤ 1 := by
      by_contra hX
      push Not at hX
      have h2 := abs_foldAngle_lt_two (habs a) ht ht1
      rw [← cos_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < π / 2)] at hz
      exact hz.not_gt (cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [pi_pos])
        (by nlinarith [pi_pos]))
    rw [← fold_dist a.1.1 ht, max_eq_right (by linarith)]
    linarith
  · intro z w hz
    have hz' := Complex.abs_arg_le_pi_div_two_iff.2 hz
    have hx : |2 / π * Complex.arg (z : ℂ)| ≤ 1 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / π), div_mul_eq_mul_div, div_le_one pi_pos]
      linarith
    refine ⟨(⟨_, abs_le.1 hx⟩, w), ?_⟩
    rw [hbdry _ 0 le_rfl (.inr rfl)]
    have : π / 2 * (2 / π * Complex.arg (z : ℂ) * (1 + 0)) = Complex.arg (z : ℂ) := by
      field_simp; ring
    simp only [this, Circle.exp_arg]
  · let O : Set (ℝ × ℂ) := {p | |p.1| < 2 ∧ max (|p.1| - 1) 0 + (‖p.2‖ - 1) < ρ}
    have hO : IsOpen O := IsOpen.inter
      (isOpen_lt (f := fun p : ℝ × ℂ => |p.1|) (by fun_prop) continuous_const)
      (isOpen_lt (f := fun p : ℝ × ℂ => max (|p.1| - 1) 0 + (‖p.2‖ - 1)) (by fun_prop)
        continuous_const)
    let m : ℝ × ℂ → Circle × ℂ := fun p => (e (Circle.exp (π / 2 * p.1)), p.2)
    have hm : IsOpenMap m := (e.isOpenMap.comp isOpenMap_exp_half_pi).prodMap IsOpenMap.id
    suffices q '' {p | p.2 ∈ Ico 0 ρ} = Subtype.val ⁻¹' (f '' (m '' O)) by
      rw [this]
      exact (hf.isOpenMap _ (hm _ hO)).preimage continuous_subtype_val
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨⟨a, t⟩, ht, rfl⟩
      refine ⟨_, ⟨(foldAngle a.1.1 t, ((1 + foldDepth a.1.1 t : ℝ) : ℂ) * (a.2 : ℂ)),
        ⟨abs_foldAngle_lt_two (habs a) ht.1 (ht.2.trans hρ1), ?_⟩, rfl⟩, ?_⟩
      · have := hnorm (a, t)
        simp only [g, abs_of_nonneg ht.1] at this
        rw [this, add_sub_cancel_left, fold_dist a.1.1 ht.1]
        exact ht.2
      · show f (m _) = f (g (a, t))
        simp [m, g, abs_of_nonneg ht.1]
    · obtain ⟨_, ⟨⟨X, v⟩, ⟨hX, hlt⟩, rfl⟩, hy'⟩ := hy
      have hv : 1 ≤ ‖v‖ := (hout (m (X, v))).1 (hy' ▸ y.2)
      obtain ⟨x, hx, e1, e2⟩ := exists_fold (X := X) (sub_nonneg.2 hv)
      set t := max (|X| - 1) 0 + (‖v‖ - 1)
      have hv0 : (0 : ℝ) < ‖v‖ := by linarith
      let w : Circle := ⟨v / (‖v‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hv0.le, div_self hv0.ne'])⟩
      have ht : 0 ≤ t := add_nonneg (le_max_right _ _) (sub_nonneg.2 hv)
      refine ⟨((⟨x, abs_le.1 hx⟩, w), t), ⟨ht, hlt⟩, Subtype.ext ?_⟩
      rw [← hy']
      refine congrArg f (Prod.ext ?_ ?_)
      · simp [m, g, abs_of_nonneg ht, e1]
      · simp only [g, m, abs_of_nonneg ht, e2, add_sub_cancel, w]
        exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hv0.ne')

/-- The reflection `z ↦ -conj z` of the circle. -/
def circleFlip : Circle ≃ₜ Circle :=
  (Homeomorph.inv Circle).trans (Homeomorph.mulLeft (Circle.exp π))

lemma circleFlip_exp (θ : ℝ) : circleFlip (Circle.exp θ) = Circle.exp (π - θ) := by
  simp [circleFlip, sub_eq_add_neg, Circle.exp_add, Circle.exp_neg]

lemma circleFlip_coe (z : Circle) : ((circleFlip z : Circle) : ℂ) = -conj (z : ℂ) := by
  simp [circleFlip, Circle.coe_exp, Complex.inv_eq_conj (Circle.norm_coe z)]

namespace IsExteriorSplitting

variable {τ₁ τ₂ τ : SolidTorus → SphereThree} {h₁ : IsTube τ₁} {h₂ : IsTube τ₂} {h : IsTube τ}
  {i₁ : knotExterior τ₁ → knotExterior τ} {i₂ : knotExterior τ₂ → knotExterior τ}

/-- The seam of a split exterior is an annulus with a bicollar; at its two ends the collar runs
along the boundary torus. -/
theorem exists_seamCollar (s : IsExteriorSplitting h₁ h₂ h i₁ i₂) :
    ∃ (γ : SeamAnnulus → knotExterior τ) (c : SeamAnnulus × Ioo (-1 : ℝ) 1 → knotExterior τ),
      IsClosedEmbedding γ ∧ range γ = range i₁ ∩ range i₂ ∧
      (∀ a, γ a = i₁ (h₁.isTubeFamily.boundaryTorus () (Circle.exp (π / 2 * a.1), a.2))) ∧
      IsOpenEmbedding c ∧
      (∀ a, c (a, ⟨0, by norm_num, by norm_num⟩) = γ a) ∧
      (∀ a (t : Ioo (-1 : ℝ) 1), c (a, t) ∈ range i₁ ↔ 0 ≤ (t : ℝ)) ∧
      (∀ a (t : Ioo (-1 : ℝ) 1), c (a, t) ∈ range i₂ ↔ (t : ℝ) ≤ 0) ∧
      ∀ a (t : Ioo (-1 : ℝ) 1), |(a.1 : ℝ)| = 1 →
        c (a, t) = h.isTubeFamily.boundaryTorus ()
          (Circle.exp (π / 2 * (a.1 * (1 + t))), a.2) := by
  obtain ⟨q₁, hq₁, hj₁, hb₁, hz₁, hsur₁, ho₁⟩ := h₁.exists_halfCollar (Homeomorph.refl Circle)
  obtain ⟨q₂, hq₂, hj₂, hb₂, hz₂, hsur₂, ho₂⟩ := h₂.exists_halfCollar circleFlip
  have hre : ∀ a : SeamAnnulus, 0 ≤ ((Circle.exp (π / 2 * a.1) : Circle) : ℂ).re := fun a => by
    rw [re_exp_half_pi]
    exact cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos, a.1.2.1], by nlinarith [pi_pos, a.1.2.2]⟩
  have h0 : ∀ a, i₁ (q₁ (a, 0)) = i₂ (q₂ (a, 0)) := fun a =>
    (s.eq_iff _ _).2 ⟨_, _, a.2, hre a, circleFlip_coe _,
      (hb₁ a 0 le_rfl (.inr rfl)).trans (by simp), (hb₂ a 0 le_rfl (.inr rfl)).trans (by simp)⟩
  have hmeet : ∀ a t y, 0 ≤ t → t < 1 → i₁ (q₁ (a, t)) = i₂ y → t = 0 ∧ y = q₂ (a, 0) := by
    intro a t y ht ht1 hy
    obtain ⟨z, z', w, hz, -, hx, -⟩ := (s.eq_iff _ _).1 hy
    obtain rfl := hz₁ a t z w ht ht1 hx hz
    exact ⟨rfl, s.isClosedEmbedding_right.injective (hy.symm.trans (h0 a))⟩
  have hmeet' : ∀ a t x, 0 ≤ t → t < 1 → i₁ x = i₂ (q₂ (a, t)) → t = 0 ∧ x = q₁ (a, 0) := by
    intro a t x ht ht1 hx
    obtain ⟨z, z', w, hz, hzz, -, hy⟩ := (s.eq_iff _ _).1 hx
    obtain rfl : z' = circleFlip z := Subtype.ext (hzz.trans (circleFlip_coe z).symm)
    obtain rfl := hz₂ a t z w ht ht1 hy hz
    exact ⟨rfl, s.isClosedEmbedding_left.injective (hx.trans (h0 a).symm)⟩
  let F : SeamAnnulus × ℝ → knotExterior τ := fun p =>
    if 0 ≤ p.2 then i₁ (q₁ (p.1, p.2)) else i₂ (q₂ (p.1, -p.2))
  have hFl : ∀ a t, 0 ≤ t → F (a, t) = i₁ (q₁ (a, t)) := fun a t ht => if_pos ht
  have hFr : ∀ a t, t ≤ 0 → F (a, t) = i₂ (q₂ (a, -t)) := fun a t ht => by
    rcases ht.eq_or_lt with rfl | ht'
    · rw [hFl a 0 le_rfl, neg_zero, h0]
    · exact if_neg ht'.not_ge
  have hF : Continuous F := continuous_if_le continuous_const continuous_snd
    (s.isClosedEmbedding_left.continuous.comp hq₁).continuousOn
    (s.isClosedEmbedding_right.continuous.comp (hq₂.comp (by fun_prop))).continuousOn
    fun p hp => by rw [← hp, neg_zero]; exact h0 p.1
  have hleft : ∀ a t, t ∈ Ioo (-1 : ℝ) 1 → (F (a, t) ∈ range i₁ ↔ 0 ≤ t) := fun a t ht => by
    refine ⟨fun ⟨x, hx⟩ => ?_, fun h => ⟨_, (hFl a t h).symm⟩⟩
    by_contra hn
    rw [hFr a t (not_le.1 hn).le] at hx
    linarith [(hmeet' a (-t) x (by linarith) (by linarith [ht.1]) hx).1, not_le.1 hn]
  have hright : ∀ a t, t ∈ Ioo (-1 : ℝ) 1 → (F (a, t) ∈ range i₂ ↔ t ≤ 0) := fun a t ht => by
    refine ⟨fun ⟨y, hy⟩ => ?_, fun h => ⟨_, (hFr a t h).symm⟩⟩
    by_contra hn
    rw [hFl a t (not_le.1 hn).le] at hy
    linarith [(hmeet a t y (not_le.1 hn).le ht.2 hy.symm).1, not_le.1 hn]
  have hinj : InjOn F {p | p.2 ∈ Ioo (-1 : ℝ) 1} := by
    rintro ⟨a, t⟩ ht ⟨a', t'⟩ ht' heq
    rcases le_total 0 t with h | h <;> rcases le_total 0 t' with h' | h'
    · rw [hFl _ _ h, hFl _ _ h'] at heq
      exact hj₁ ⟨h, ht.2⟩ ⟨h', ht'.2⟩ (s.isClosedEmbedding_left.injective heq)
    · rw [hFl _ _ h, hFr _ _ h'] at heq
      obtain ⟨rfl, e⟩ := hmeet a t _ h ht.2 heq
      have := hj₂ ⟨by linarith, by linarith [ht'.1]⟩ ⟨le_rfl, zero_lt_one⟩ e
      obtain ⟨rfl, e'⟩ := Prod.ext_iff.1 this
      exact Prod.ext rfl (by linarith)
    · rw [hFr _ _ h, hFl _ _ h'] at heq
      obtain ⟨rfl, e⟩ := hmeet a' t' _ h' ht'.2 heq.symm
      have := hj₂ ⟨by linarith, by linarith [ht.1]⟩ ⟨le_rfl, zero_lt_one⟩ e
      obtain ⟨rfl, e'⟩ := Prod.ext_iff.1 this
      exact Prod.ext rfl (by linarith)
    · rw [hFr _ _ h, hFr _ _ h'] at heq
      have := hj₂ ⟨by linarith, by linarith [ht.1]⟩ ⟨by linarith, by linarith [ht'.1]⟩
        (s.isClosedEmbedding_right.injective heq)
      obtain ⟨rfl, e'⟩ := Prod.ext_iff.1 this
      exact Prod.ext rfl (by linarith)
  have hopen : ∀ ρ, 0 < ρ → ρ < 1 → IsOpen (F '' {p | p.2 ∈ Ioo (-ρ) ρ}) := fun ρ hρ hρ1 => by
    set V₁ := q₁ '' {p | p.2 ∈ Ico 0 ρ}
    set V₂ := q₂ '' {p | p.2 ∈ Ico 0 ρ}
    have e : (F '' {p | p.2 ∈ Ioo (-ρ) ρ})ᶜ = i₁ '' V₁ᶜ ∪ i₂ '' V₂ᶜ := by
      ext y
      constructor
      · intro hy
        rcases (s.range_union_range.symm.subset (mem_univ y)) with ⟨x, rfl⟩ | ⟨x, rfl⟩
        · refine .inl ⟨x, ?_, rfl⟩
          rintro ⟨⟨a, t⟩, ht, rfl⟩
          exact hy ⟨(a, t), ⟨by linarith [ht.1], ht.2⟩, hFl a t ht.1⟩
        · refine .inr ⟨x, ?_, rfl⟩
          rintro ⟨⟨a, t⟩, ht, rfl⟩
          exact hy ⟨(a, -t), ⟨by linarith [ht.2], by linarith [ht.1]⟩,
            by rw [hFr a (-t) (by linarith [ht.1]), neg_neg]⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) ⟨⟨a, t⟩, ht, e⟩
        · rcases le_total 0 t with h' | h'
          · rw [hFl a t h'] at e
            exact hx ⟨(a, t), ⟨h', ht.2⟩, s.isClosedEmbedding_left.injective e⟩
          · rw [hFr a t h'] at e
            obtain ⟨-, rfl⟩ := hmeet' a _ x (by linarith) (by linarith [ht.1]) e.symm
            exact hx ⟨(a, 0), ⟨le_rfl, hρ⟩, rfl⟩
        · rcases le_total 0 t with h' | h'
          · rw [hFl a t h'] at e
            obtain ⟨-, rfl⟩ := hmeet a t x h' (by linarith [ht.2]) e
            exact hx ⟨(a, 0), ⟨le_rfl, hρ⟩, rfl⟩
          · rw [hFr a t h'] at e
            exact hx ⟨(a, -t), ⟨by linarith, by linarith [ht.1]⟩,
              s.isClosedEmbedding_right.injective e⟩
    rw [← isClosed_compl_iff, e]
    exact (s.isClosedEmbedding_left.isClosedMap _ (ho₁ ρ hρ hρ1).isClosed_compl).union
      (s.isClosedEmbedding_right.isClosedMap _ (ho₂ ρ hρ hρ1).isClosed_compl)
  refine ⟨fun a => F (a, 0), fun p => F (p.1, p.2), ?_, ?_, fun a => ?_,
    isOpenEmbedding_of_isOpen_image hF hinj hopen, fun a => rfl,
    fun a t => hleft a t t.2, fun a t => hright a t t.2, fun a t ha => ?_⟩
  · exact (hF.comp (by fun_prop)).isClosedEmbedding fun a b e =>
      congrArg Prod.fst (hinj (x₁ := (a, 0)) (x₂ := (b, 0)) (by simp) (by simp) e)
  · refine Subset.antisymm (range_subset_iff.2 fun a =>
      ⟨(hleft a 0 (by simp)).2 le_rfl, (hright a 0 (by simp)).2 le_rfl⟩) ?_
    rintro y ⟨⟨x, rfl⟩, ⟨x', hx'⟩⟩
    obtain ⟨z, -, w, hz, -, rfl, -⟩ := (s.eq_iff _ _).1 hx'.symm
    obtain ⟨a, ha⟩ := hsur₁ z w hz
    exact ⟨a, (hFl a 0 le_rfl).trans (congrArg i₁ ha.symm)⟩
  · show F (a, 0) = _
    rw [hFl a 0 le_rfl, hb₁ a 0 le_rfl (.inr rfl)]
    simp
  · have hsign : ∀ u : ℝ, 0 ≤ u → u < 1 →
        cos (π / 2 * (a.1 * (1 + u))) ≤ 0 := fun u hu hu1 => by
      rw [← cos_abs, abs_mul, abs_mul, ha, abs_of_pos (by positivity : (0 : ℝ) < π / 2),
        abs_of_pos (by linarith : (0 : ℝ) < 1 + u), one_mul]
      exact cos_nonpos_of_pi_div_two_le_of_le (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
    rcases le_total 0 (t : ℝ) with h' | h'
    · show F (a, t) = _
      rw [hFl a t h', hb₁ a t h' (.inl ha)]
      exact s.left_boundaryTorus _ _ ((re_exp_half_pi _).trans_le (hsign t h' t.2.2))
    · show F (a, t) = _
      rw [hFr a t h', hb₂ a (-t) (by linarith) (.inl ha), circleFlip_exp]
      have hx : Circle.exp (π - π / 2 * (a.1 * (1 + -(t : ℝ)))) =
          Circle.exp (π / 2 * (a.1 * (1 + t))) := by
        rcases (abs_eq zero_le_one).1 ha with e | e <;> rw [e]
        · congr 1; ring
        · refine Circle.exp_eq_exp.2 ⟨1, ?_⟩; push_cast; ring
      rw [hx]
      refine s.right_boundaryTorus _ _ ?_
      rw [← hx, ← circleFlip_exp, circleFlip_coe]
      rw [Complex.neg_re, Complex.conj_re, re_exp_half_pi]
      linarith [hsign (-t) (by linarith) (by linarith [t.2.1])]

end IsExteriorSplitting

end Canon
