import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.BandCut
import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.TorusClassBasis
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop

/-!
# The boundary of the region cut open along a band

The boundary of the region cut open is the circle times the sides of a square: the two tori give
the bottom and the top, the faces of the cut the two sides. A twist of the top makes the square's
boundary null-homotopic, as loops of the region cut open do not cross the band.

## Main results

* `Canon.CompanionTorus.IsTorusBand.exists_boundaryParam`
-/

noncomputable section

open Set Function Filter Metric Topology
open scoped unitInterval Real

namespace Canon

/-- A closed curve with trivial class is null-homotopic. -/
theorem nullhomotopic_of_curveClass_eq_one {X : Type*} [TopologicalSpace X] (γ : C(Circle, X))
    (h : curveClass γ = 1) : γ.Nullhomotopic := by
  refine ⟨γ 1, ?_⟩
  have h1 : (circlePath.map γ.continuous).Homotopic (Path.refl (γ 1)) :=
    Path.Homotopic.Quotient.eq.1 h
  convert homotopic_circleCurve h1 using 1 <;> refine ContinuousMap.ext fun z => ?_ <;>
    obtain ⟨t, rfl⟩ := surjective_exp_two_pi z <;> simp [Path.circleCurve_exp, circlePath]

namespace CompanionTorus

variable {X : Set (Circle × ℂ)} {b : C((Circle × I) × ℝ, X)} {o i : C(Torus, X)}

section Twist

/-- The profile of the twist along the upper half of the circle. -/
def twistStep (x : ℝ) : ℝ := max 0 (min 1 (1 / 2 - x))

/-- A map of degree `k` of the circle to itself, constant off the upper quarter. -/
def twist (k : ℤ) (z : Circle) : Circle :=
  if 0 ≤ (z : ℂ).im then Circle.exp (2 * π * k * twistStep (z : ℂ).re) else 1

theorem twistStep_of_half_le {x : ℝ} (h : 1 / 2 ≤ |x|) : twistStep x = 0 ∨ twistStep x = 1 := by
  rcases le_abs.1 h with h | h
  · exact Or.inl (max_eq_left ((min_le_right _ _).trans (by linarith)))
  · exact Or.inr (by rw [twistStep, min_eq_left (by linarith), max_eq_right zero_le_one])

theorem twist_eq_one (k : ℤ) {z : Circle} (h : (z : ℂ).im ≤ 0 ∨ |(z : ℂ).im| ≤ |(z : ℂ).re|) :
    twist k z = 1 := by
  rw [twist]
  split_ifs with h0
  · have hsq : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
      have h2 := Complex.sq_norm (z : ℂ)
      rw [Circle.norm_coe, Complex.normSq_apply] at h2
      linarith
    have hre : 1 / 2 ≤ |(z : ℂ).re| := by
      rcases h with h | h
      · have him : (z : ℂ).im = 0 := le_antisymm h h0
        nlinarith [sq_abs (z : ℂ).re, abs_nonneg (z : ℂ).re]
      · nlinarith [sq_abs (z : ℂ).re, sq_abs (z : ℂ).im, abs_nonneg (z : ℂ).re,
          mul_self_le_mul_self (abs_nonneg (z : ℂ).im) h]
    rcases twistStep_of_half_le hre with h1 | h1 <;> rw [h1]
    · simp
    · rw [mul_one, mul_comm, Circle.exp_int_mul_two_pi]
  · rfl

theorem continuous_twist (k : ℤ) : Continuous (twist k) := by
  have hc : Continuous fun z : Circle =>
      Circle.exp (2 * π * k * twistStep (z : ℂ).re) := by unfold twistStep; fun_prop
  refine Continuous.if_le hc continuous_const continuous_const (by fun_prop) fun z hz => ?_
  have h := twist_eq_one k (z := z) (Or.inl hz.ge)
  rwa [twist, if_pos hz.le] at h

/-- The twist makes `k` turns along any loop once round the circle starting below. -/
theorem circleDegree_twist (k : ℤ) {z₀ : Circle} (hz₀ : (z₀ : ℂ).im < 0) :
    ∃ L : C(I, ℝ), (∀ u : I, Circle.exp (L u) = twist k (z₀ * Circle.exp (2 * π * u))) ∧
      L 1 - L 0 = 2 * π * k := by
  set θ₀ := Complex.arg (z₀ : ℂ)
  have hθ0 : θ₀ < 0 := Complex.arg_neg_iff.2 hz₀
  have hθ1 : -π < θ₀ := Complex.neg_pi_lt_arg _
  let T : ℝ → ℝ := fun θ => 2 * π * k * twistStep (Real.cos (max 0 (min θ π)))
  have hπ := Real.pi_pos
  refine ⟨⟨fun u => T (θ₀ + 2 * π * u), by unfold T twistStep; fun_prop⟩, fun u => ?_, ?_⟩
  · show Circle.exp (T (θ₀ + 2 * π * u)) = twist k (z₀ * Circle.exp (2 * π * u))
    rw [← Circle.exp_arg z₀, ← Circle.exp_add]
    have hu := mul_le_mul_of_nonneg_left u.2.2 (by positivity : (0 : ℝ) ≤ 2 * π)
    have hu0 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * π) u.2.1
    set θ := θ₀ + 2 * π * u
    have him : (Circle.exp θ : ℂ).im = Real.sin θ := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
    have hre : (Circle.exp θ : ℂ).re = Real.cos θ := by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    rcases le_total θ 0 with h | h
    · rw [twist_eq_one k (Or.inl (him ▸ Real.sin_nonpos_of_nonpos_of_neg_pi_le h (by linarith)))]
      simp [T, max_eq_left ((min_le_left θ π).trans h),
        show twistStep 1 = 0 by norm_num [twistStep]]
    rcases le_total θ π with h' | h'
    · rw [twist, if_pos (him ▸ Real.sin_nonneg_of_nonneg_of_le_pi h h'), hre]
      simp only [T, min_eq_left h', max_eq_right h]
    · have hs : Real.sin θ ≤ 0 := by
        have := Real.sin_nonneg_of_nonneg_of_le_pi (x := θ - π) (by linarith) (by linarith)
        rw [Real.sin_sub_pi] at this
        linarith
      rw [twist_eq_one k (Or.inl (him ▸ hs))]
      simp only [T, min_eq_right h', max_eq_right hπ.le, Real.cos_pi]
      rw [show twistStep (-1) = 1 by norm_num [twistStep], mul_one, mul_comm,
        Circle.exp_int_mul_two_pi]
  · show T (θ₀ + 2 * π * (1 : I)) - T (θ₀ + 2 * π * (0 : I)) = _
    simp only [T, Icc.coe_one, Icc.coe_zero, mul_one, mul_zero, add_zero,
      min_eq_left (hθ0.le.trans hπ.le), max_eq_left hθ0.le,
      min_eq_right (show π ≤ θ₀ + 2 * π by linarith), max_eq_right hπ.le, Real.cos_pi,
      Real.cos_zero]
    norm_num [twistStep]

end Twist

section Ends

variable {e : C(Torus, X)} {r₀ : I}

/-- The part of a torus off the band is in the region cut open. -/
theorem end_mem_cutRegion (he : Injective e)
    (hiff : ∀ z r t, b ((z, r), t) ∈ range e ↔ r = r₀)
    (heq : ∀ (z : Circle) (s : ℝ), |s| ≤ π / 2 →
      b ((z, r₀), 1 / (2 * π) * s) = e (Circle.exp s, z))
    {s : ℝ} (hs : s ∈ Icc (π / 2) (3 * π / 2)) (z : Circle) :
    e (Circle.exp s, z) ∈ cutRegion b := by
  rintro ⟨⟨⟨z', r⟩, t⟩, ht, htz⟩
  obtain rfl : r = r₀ := (hiff z' r t).1 ⟨_, htz.symm⟩
  have hπ := Real.pi_pos
  have ht' : |2 * π * t| ≤ π / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    nlinarith [show |t| < 1 / 4 from ht]
  have h := heq z' (2 * π * t) ht'
  rw [show 1 / (2 * π) * (2 * π * t) = t by field_simp, htz] at h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst (he h))
  have ht2 : |2 * π * t| < π / 2 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    nlinarith [show |t| < 1 / 4 from ht]
  obtain ⟨h1, h2⟩ := abs_lt.1 ht2
  have h3 : (0 : ℝ) < m := by nlinarith [hs.1]
  have h4 : (m : ℝ) < 1 := by nlinarith [hs.2]
  have : (0 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
  omega

/-- The points of a torus in the region cut open are off the band. -/
theorem exists_end_angle
    (heq : ∀ (z : Circle) (s : ℝ), |s| ≤ π / 2 →
      b ((z, r₀), 1 / (2 * π) * s) = e (Circle.exp s, z))
    {x : Torus} (hx : e x ∈ cutRegion b) :
    ∃ s ∈ Icc (π / 2) (3 * π / 2), Circle.exp s = x.1 := by
  have hπ := Real.pi_pos
  set a := Complex.arg (x.1 : ℂ)
  have ha : Circle.exp a = x.1 := Circle.exp_arg _
  by_cases h : |a| < π / 2
  · refine absurd ?_ hx
    refine ⟨((x.2, r₀), 1 / (2 * π) * a), ?_, by rw [heq _ _ h.le, ha]⟩
    show |1 / (2 * π) * a| < 1 / 4
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * π))]
    calc 1 / (2 * π) * |a| < 1 / (2 * π) * (π / 2) :=
          mul_lt_mul_of_pos_left h (by positivity)
      _ = 1 / 4 := by field_simp; ring
  · rcases le_abs.1 (not_lt.1 h) with h' | h'
    · exact ⟨a, ⟨h', by linarith [Complex.arg_le_pi (x.1 : ℂ)]⟩, ha⟩
    · refine ⟨a + 2 * π, ⟨by linarith [Complex.neg_pi_lt_arg (x.1 : ℂ)], by linarith⟩, ?_⟩
      rw [Circle.exp_add, Circle.exp_two_pi, mul_one, ha]

/-- A torus meets the faces of the cut in the two edges of its band. -/
theorem end_face (heq : ∀ (z : Circle) (s : ℝ), |s| ≤ π / 2 →
      b ((z, r₀), 1 / (2 * π) * s) = e (Circle.exp s, z)) (z : Circle) :
    b ((z, r₀), 1 / 4) = e (Circle.exp (π / 2), z) ∧
      b ((z, r₀), -(1 / 4)) = e (Circle.exp (3 * π / 2), z) := by
  have hπ := Real.pi_pos
  have hp : |π / 2| ≤ π / 2 := (abs_of_pos (by positivity)).le
  constructor
  · rw [← heq z (π / 2) hp]
    congr 2
    field_simp
    ring
  · rw [show 3 * π / 2 = -(π / 2) + 2 * π by ring, Circle.exp_add, Circle.exp_two_pi, mul_one,
      ← heq z (-(π / 2)) (by rwa [abs_neg])]
    congr 2
    field_simp
    ring

end Ends

namespace IsTorusBand

/-- Counting the crossings of the band: a map to the circle with degree one across the band and
constant on the region cut open. -/
theorem exists_crossingMap (h : IsTorusBand b o i) :
    ∃ χ : C(X, Circle), (∀ y : cutRegion b, χ y = Circle.exp π) ∧
      ∀ q : (Circle × I) × ℝ, |q.2| ≤ 1 / 4 → χ (b q) = Circle.exp (4 * π * q.2) := by
  classical
  let E : (Circle × I) × ℝ ≃ₜ range b := h.isOpenEmbedding.isEmbedding.toHomeomorph
  let g : ℝ → Circle := fun t => Circle.exp (π * max (-1) (min 1 (4 * t)))
  have hg : Continuous g := by fun_prop
  have hg' : ∀ t, 1 / 4 ≤ |t| → g t = Circle.exp π := fun t ht => by
    rcases le_abs.1 ht with h' | h'
    · simp only [g]
      rw [min_eq_left (by linarith), max_eq_right (by norm_num), mul_one]
    · simp only [g]
      rw [max_eq_left ((min_le_right _ _).trans (by linarith)), mul_neg_one]
      exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
  let χ : X → Circle := fun x => if hx : x ∈ range b then g (E.symm ⟨x, hx⟩).2 else Circle.exp π
  have hχb : ∀ q, χ (b q) = g q.2 := fun q => by
    simp only [χ, dif_pos (mem_range_self q)]
    rw [show E.symm ⟨b q, mem_range_self q⟩ = q from E.symm_apply_apply q]
  have hχY : ∀ x ∈ cutRegion b, χ x = Circle.exp π := fun x hx => by
    by_cases hxb : x ∈ range b
    · obtain ⟨q, rfl⟩ := hxb
      rw [hχb, hg' _ ((h.band_mem_cutRegion_iff q).1 hx)]
    · exact dif_neg hxb
  refine ⟨⟨χ, continuous_iff_continuousAt.2 fun x => ?_⟩, fun y => hχY y y.2, fun q hq => ?_⟩
  · by_cases hx : x ∈ range b
    · refine ContinuousOn.continuousAt ?_ (h.isOpenEmbedding.isOpen_range.mem_nhds hx)
      rw [continuousOn_iff_continuous_domRestrict]
      convert hg.comp (E.symm.continuous.snd) using 1
      funext w
      simp only [Set.domRestrict_apply, χ, comp_apply]
      rw [dif_pos w.2]
    · refine ContinuousAt.congr (f := fun _ => Circle.exp π) continuousAt_const ?_
      filter_upwards [(h.isCompact_slab (1 / 4)).isClosed.isOpen_compl.mem_nhds
        fun hx' => hx (image_subset_range _ _ hx')] with w hw
      exact (hχY w fun ⟨q, hq, hqw⟩ => hw ⟨q, le_of_lt (show |q.2| < _ from hq), hqw⟩).symm
  · obtain ⟨h1, h2⟩ := abs_le.1 hq
    show χ (b q) = _
    rw [hχb]
    simp only [g]
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    ring_nf

/-- **The boundary of the region cut open**, parametrised by the circle times the sides of a
square, with the square null-homotopic. -/
theorem exists_boundaryParam (h : IsTorusBand b o i) :
    ∃ (D : ClosedDisc ≃ₜ I × I) (B : C(Torus, cutRegion b)),
      (∀ w : ClosedDisc, ‖(w : ℂ)‖ = 1 ↔
        ((D w).1 = 0 ∨ (D w).1 = 1) ∨ ((D w).2 = 0 ∨ (D w).2 = 1)) ∧
      Injective B ∧ range B = cutBoundary b o i ∧
      (∀ ζ z, (D (SolidTorus.boundaryMap (ζ, z)).2).2 = 0 →
        (B (ζ, z) : X) =
          o (Circle.exp (π / 2 + π * (D (SolidTorus.boundaryMap (ζ, z)).2).1), ζ)) ∧
      (∀ ζ z, (D (SolidTorus.boundaryMap (ζ, z)).2).2 = 1 → (B (ζ, z) : X) ∈ range i) ∧
      (∀ ζ z, (D (SolidTorus.boundaryMap (ζ, z)).2).1 = 0 →
        (B (ζ, z) : X) = b ((ζ, (D (SolidTorus.boundaryMap (ζ, z)).2).2), 1 / 4)) ∧
      (∀ ζ z, (D (SolidTorus.boundaryMap (ζ, z)).2).1 = 1 →
        (B (ζ, z) : X) = b ((ζ, (D (SolidTorus.boundaryMap (ζ, z)).2).2), -(1 / 4))) ∧
      (⟨fun z => B (1, z), by fun_prop⟩ : C(Circle, cutRegion b)).Nullhomotopic := by
  classical
  obtain ⟨D, hD, hDtop, hDbot, hDside⟩ := exists_homeomorph_square
  have hπ := Real.pi_pos
  let P : Circle → I × I := fun z => D ⟨(z : ℂ), by simp [Circle.norm_coe]⟩
  have hPc : Continuous P := by fun_prop
  have hP : ∀ z, ((P z).1 = 0 ∨ (P z).1 = 1) ∨ ((P z).2 = 0 ∨ (P z).2 = 1) := fun z =>
    (hD _).1 (Circle.norm_coe z)
  have hPsurj : ∀ p : I × I, (p.1 = 0 ∨ p.1 = 1) ∨ (p.2 = 0 ∨ p.2 = 1) → ∃ z, P z = p :=
    fun p hp => by
      have h1 : ‖(D.symm p : ℂ)‖ = 1 := by rw [hD, D.apply_symm_apply]; exact hp
      exact ⟨⟨(D.symm p : ℂ), mem_sphere_zero_iff_norm.2 h1⟩, D.apply_symm_apply p⟩
  have hPinj : Injective P := fun z z' hz =>
    Circle.ext (congrArg (fun w : ClosedDisc => (w : ℂ)) (D.injective hz))
  have htw : ∀ k z, (P z).1 = 0 ∨ (P z).1 = 1 ∨ (P z).2 = 0 → twist k z = 1 := fun k z hz => by
    refine twist_eq_one k ?_
    rcases hz with hz | hz | hz
    · exact Or.inr (hDside _ (.inl hz))
    · exact Or.inr (hDside _ (.inr hz))
    · exact Or.inl (hDbot _ hz).le
  -- the two angles
  let ang : I → ℝ := fun a => π / 2 + π * a
  have hang : ∀ a, ang a ∈ Icc (π / 2) (3 * π / 2) := fun a =>
    ⟨by have := mul_nonneg hπ.le a.2.1; simp only [ang]; linarith,
      by have := mul_le_mul_of_nonneg_left a.2.2 hπ.le; simp only [ang]; linarith⟩
  have hang0 : ang 0 = π / 2 := by simp [ang]
  have hang1 : ang 1 = 3 * π / 2 := by simp only [ang, Icc.coe_one]; ring
  have hangi : ∀ a a', Circle.exp (ang a) = Circle.exp (ang a') → a = a' := fun a a' ha => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ha
    have h1 := mul_nonneg hπ.le a.2.1
    have h2 := mul_le_mul_of_nonneg_left a.2.2 hπ.le
    have h3 := mul_nonneg hπ.le a'.2.1
    have h4 := mul_le_mul_of_nonneg_left a'.2.2 hπ.le
    simp only [ang] at hm
    have h5 : (-1 : ℝ) < m := by nlinarith
    have h6 : (m : ℝ) < 1 := by nlinarith
    have : (-1 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast h5, by exact_mod_cast h6⟩
    obtain rfl : m = 0 := by omega
    exact Subtype.ext (mul_left_cancel₀ hπ.ne' (by push_cast at hm; linarith))
  let oY : I → Circle → cutRegion b := fun a ζ => ⟨o (Circle.exp (ang a), ζ),
    end_mem_cutRegion h.injective_outer h.outer_iff h.outer_eq (hang a) ζ⟩
  let iY : I → Circle → cutRegion b := fun a ζ => ⟨i (Circle.exp (ang a), ζ),
    end_mem_cutRegion h.injective_inner h.inner_iff h.inner_eq (hang a) ζ⟩
  let fY : (t : ℝ) → 1 / 4 ≤ |t| → I → Circle → cutRegion b := fun t ht r ζ =>
    ⟨b ((ζ, r), t), (h.band_mem_cutRegion_iff _).2 ht⟩
  have hq : (1 / 4 : ℝ) ≤ |1 / 4| := le_abs_self _
  have hq' : (1 / 4 : ℝ) ≤ |-(1 / 4)| := by rw [abs_neg]; exact hq
  let B : ℤ → Torus → cutRegion b := fun k x =>
    if (P x.2).2 = 0 then oY (P x.2).1 x.1
    else if (P x.2).2 = 1 then iY (P x.2).1 (x.1 * twist k x.2)
    else if (P x.2).1 = 0 then fY (1 / 4) hq (P x.2).2 x.1
    else fY (-(1 / 4)) hq' (P x.2).2 x.1
  have hB0 : ∀ k x, (P x.2).2 = 0 → B k x = oY (P x.2).1 x.1 := fun k x hx => if_pos hx
  have hB1 : ∀ k x, (P x.2).2 = 1 → B k x = iY (P x.2).1 (x.1 * twist k x.2) := fun k x hx => by
    simp only [B]
    rw [if_neg (by rw [hx]; exact one_ne_zero), if_pos hx]
  have hBl : ∀ k x, (P x.2).1 = 0 → B k x = fY (1 / 4) hq (P x.2).2 x.1 := fun k x hx => by
    simp only [B]
    split_ifs with h0 h1
    · refine Subtype.ext ?_
      show o _ = b _
      rw [h0, hx, hang0]
      exact (end_face h.outer_eq x.1).1.symm
    · refine Subtype.ext ?_
      show i _ = b _
      rw [h1, hx, hang0, htw k x.2 (.inl hx), mul_one]
      exact (end_face h.inner_eq x.1).1.symm
    · rfl
  have hBr : ∀ k x, (P x.2).1 = 1 → B k x = fY (-(1 / 4)) hq' (P x.2).2 x.1 := fun k x hx => by
    simp only [B]
    split_ifs with h0 h1 h2
    · refine Subtype.ext ?_
      show o _ = b _
      rw [h0, hx, hang1]
      exact (end_face h.outer_eq x.1).2.symm
    · refine Subtype.ext ?_
      show i _ = b _
      rw [h1, hx, hang1, htw k x.2 (.inr (.inl hx)), mul_one]
      exact (end_face h.inner_eq x.1).2.symm
    · rw [hx] at h2; exact absurd h2 one_ne_zero
    · rfl
  have hBc : ∀ k, Continuous (B k) := fun k => by
    have hc : ∀ (c : I) (j : I × I → I), Continuous j →
        IsClosed {x : Torus | j (P x.2) = c} := fun c j hj =>
      isClosed_eq (hj.comp (hPc.comp continuous_snd)) continuous_const
    have hcov : (univ : Set Torus) = (({x | (P x.2).2 = 0} ∪ {x | (P x.2).2 = 1}) ∪
        {x | (P x.2).1 = 0}) ∪ {x | (P x.2).1 = 1} := by
      refine Eq.symm (eq_univ_of_forall fun x => ?_)
      rcases hP x.2 with (h' | h') | (h' | h')
      · exact .inl (.inr h')
      · exact .inr h'
      · exact .inl (.inl (.inl h'))
      · exact .inl (.inl (.inr h'))
    have hlin : Continuous (twist k) := continuous_twist k
    rw [← continuousOn_univ, hcov]
    refine ((ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_ (hc 0 _
      continuous_snd) (hc 1 _ continuous_snd)) ?_ ((hc 0 _ continuous_snd).union
      (hc 1 _ continuous_snd)) (hc 0 _ continuous_fst))).union_of_isClosed ?_
      (((hc 0 _ continuous_snd).union (hc 1 _ continuous_snd)).union (hc 0 _ continuous_fst))
      (hc 1 _ continuous_fst)
    · refine Continuous.continuousOn (f := fun x : Torus => oY (P x.2).1 x.1) ?_ |>.congr
        fun x hx => hB0 k x hx
      exact Continuous.subtype_mk (by fun_prop) _
    · refine Continuous.continuousOn (f := fun x : Torus => iY (P x.2).1 (x.1 * twist k x.2)) ?_
        |>.congr fun x hx => hB1 k x hx
      exact Continuous.subtype_mk (by fun_prop) _
    · refine Continuous.continuousOn (f := fun x : Torus => fY (1 / 4) hq (P x.2).2 x.1) ?_
        |>.congr fun x hx => hBl k x hx
      exact Continuous.subtype_mk (by fun_prop) _
    · refine Continuous.continuousOn (f := fun x : Torus => fY (-(1 / 4)) hq' (P x.2).2 x.1) ?_
        |>.congr fun x hx => hBr k x hx
      exact Continuous.subtype_mk (by fun_prop) _
  have hBi : ∀ k, Injective (B k) := fun k => by
    have key : ∀ x : Torus, ((B k x : X) ∈ range o ↔ (P x.2).2 = 0) ∧
        ((B k x : X) ∈ range i ↔ (P x.2).2 = 1) := fun x => by
      rcases hP x.2 with (h' | h') | (h' | h')
      · rw [hBl k x h']
        exact ⟨h.outer_iff _ _ _, h.inner_iff _ _ _⟩
      · rw [hBr k x h']
        exact ⟨h.outer_iff _ _ _, h.inner_iff _ _ _⟩
      · rw [hB0 k x h']
        exact ⟨iff_of_true (mem_range_self _) h', iff_of_false
          (fun hi => disjoint_left.1 h.disjoint (mem_range_self _) hi)
          (by rw [h']; exact zero_ne_one)⟩
      · rw [hB1 k x h']
        exact ⟨iff_of_false (fun ho => disjoint_left.1 h.disjoint ho (mem_range_self _))
          (by rw [h']; exact one_ne_zero), iff_of_true (mem_range_self _) h'⟩
    intro x y hxy
    have hP2 : ((P x.2).2 = 0 ↔ (P y.2).2 = 0) ∧ ((P x.2).2 = 1 ↔ (P y.2).2 = 1) := by
      rw [← (key x).1, ← (key x).2, hxy]
      exact key y
    suffices hfin : P x.2 = P y.2 ∧ x.1 = y.1 from Prod.ext hfin.2 (hPinj hfin.1)
    rcases em ((P x.2).2 = 0) with h0 | h0
    · rw [hB0 k x h0, hB0 k y (hP2.1.1 h0)] at hxy
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (h.injective_outer (congrArg Subtype.val hxy))
      exact ⟨Prod.ext (hangi _ _ h1) (h0.trans (hP2.1.1 h0).symm), h2⟩
    rcases em ((P x.2).2 = 1) with h1 | h1
    · rw [hB1 k x h1, hB1 k y (hP2.2.1 h1)] at hxy
      obtain ⟨ha, hζ⟩ := Prod.ext_iff.1 (h.injective_inner (congrArg Subtype.val hxy))
      have hPxy : P x.2 = P y.2 := Prod.ext (hangi _ _ ha) (h1.trans (hP2.2.1 h1).symm)
      rw [hPinj hPxy] at hζ
      exact ⟨hPxy, mul_right_cancel hζ⟩
    have hside : ∀ z, (P z).2 ≠ 0 → (P z).2 ≠ 1 → (P z).1 = 0 ∨ (P z).1 = 1 := fun z a c =>
      (hP z).resolve_right (not_or.2 ⟨a, c⟩)
    rcases hside _ h0 h1 with hx | hx <;>
      rcases hside _ (fun hy => h0 (hP2.1.2 hy)) (fun hy => h1 (hP2.2.2 hy)) with hy | hy
    all_goals
      first | rw [hBl k x hx] at hxy | rw [hBr k x hx] at hxy
      first | rw [hBl k y hy] at hxy | rw [hBr k y hy] at hxy
      obtain ⟨h2, h3⟩ := Prod.ext_iff.1 (h.isOpenEmbedding.injective (congrArg Subtype.val hxy))
      obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h2
      first
        | exact ⟨Prod.ext (hx.trans hy.symm) h5, h4⟩
        | exact absurd h3 (by norm_num)
  have hBr' : ∀ k, range (B k) = cutBoundary b o i := fun k => by
    refine Subset.antisymm (range_subset_iff.2 fun x => ?_) fun y hy => ?_
    · rcases hP x.2 with (h' | h') | (h' | h')
      · exact hBl k x h' ▸ Or.inr ⟨_, by norm_num, rfl⟩
      · exact hBr k x h' ▸ Or.inr ⟨_, by norm_num, rfl⟩
      · exact hB0 k x h' ▸ Or.inl (Or.inl (mem_range_self _))
      · exact hB1 k x h' ▸ Or.inl (Or.inr (mem_range_self _))
    · have hsolve : ∀ s ∈ Icc (π / 2) (3 * π / 2), ∃ a : I, ang a = s := fun s hs =>
        ⟨⟨(s - π / 2) / π, div_nonneg (by linarith [hs.1]) hπ.le,
          (div_le_one hπ).2 (by linarith [hs.2])⟩, by
            simp only [ang]; field_simp; ring⟩
      rcases hy with (⟨x, hx⟩ | ⟨x, hx⟩) | ⟨⟨⟨ζ, r⟩, t⟩, ht, hty⟩
      · obtain ⟨s, hs, hsx⟩ := exists_end_angle h.outer_eq (hx.symm ▸ y.2)
        obtain ⟨a, rfl⟩ := hsolve s hs
        obtain ⟨z, hz⟩ := hPsurj (a, 0) (.inr (.inl rfl))
        refine ⟨(x.2, z), ?_⟩
        rw [hB0 k (x.2, z) (by rw [hz])]
        exact Subtype.ext (by simp only [oY, hz, hsx]; exact hx)
      · obtain ⟨s, hs, hsx⟩ := exists_end_angle h.inner_eq (hx.symm ▸ y.2)
        obtain ⟨a, rfl⟩ := hsolve s hs
        obtain ⟨z, hz⟩ := hPsurj (a, 1) (.inr (.inr rfl))
        refine ⟨(x.2 * (twist k z)⁻¹, z), ?_⟩
        rw [hB1 k (x.2 * (twist k z)⁻¹, z) (by rw [hz])]
        exact Subtype.ext (by simp only [iY, hz, hsx, inv_mul_cancel_right]; exact hx)
      · rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 4)).1 ht with rfl | rfl
        · obtain ⟨z, hz⟩ := hPsurj (0, r) (.inl (.inl rfl))
          refine ⟨(ζ, z), ?_⟩
          rw [hBl k (ζ, z) (by rw [hz])]
          exact Subtype.ext (by simp only [fY, hz]; exact hty)
        · obtain ⟨z, hz⟩ := hPsurj (1, r) (.inl (.inr rfl))
          refine ⟨(ζ, z), ?_⟩
          rw [hBr k (ζ, z) (by rw [hz])]
          exact Subtype.ext (by simp only [fY, hz]; exact hty)
  -- the twist factors through the untwisted map
  have htwist : ∀ k z, B k (1, z) = B 0 (twist k z, z) := fun k z => by
    rcases hP z with (h' | h') | (h' | h')
    · rw [hBl k (1, z) h', hBl 0 (_, z) h', htw k z (.inl h')]
    · rw [hBr k (1, z) h', hBr 0 (_, z) h', htw k z (.inr (.inl h'))]
    · rw [hB0 k (1, z) h', hB0 0 (_, z) h', htw k z (.inr (.inr h'))]
    · rw [hB1 k (1, z) h', hB1 0 (_, z) h', one_mul,
        show twist 0 z = 1 by simp [twist], mul_one]
  -- loops of the region cut open on the outer torus
  obtain ⟨z₀, hz₀⟩ := hPsurj (0, 0) (.inl (.inl rfl))
  have hz₀im : (z₀ : ℂ).im < 0 := hDbot _ (congrArg Prod.snd hz₀)
  let p₀ : Torus := (Circle.exp (π / 2), 1)
  let O : C(Torus, X) := o.comp (Homeomorph.mulLeft p₀ : C(Torus, Torus))
  have hO : Bijective (FundamentalGroup.map O 1) := by
    have hb' := (h.bijective_outer (p₀ * 1)).comp
      (fundamentalGroup_map_bijective_of_homeomorph (Homeomorph.mulLeft p₀) 1)
    exact (funext fun q => fundamentalGroup_map_comp_apply o
      (Homeomorph.mulLeft p₀ : C(Torus, Torus)) 1 q) ▸ hb'
  let K : C(Torus, X) :=
    ⟨fun x => (B 0 (x.1, z₀ * x.2) : X), continuous_subtype_val.comp ((hBc 0).comp (by fun_prop))⟩
  have hcorner : ∀ ζ, (B 0 (ζ, z₀) : X) = o (Circle.exp (π / 2), ζ) := fun ζ => by
    rw [hB0 0 (ζ, z₀) (by rw [hz₀])]
    simp only [oY, hz₀, hang0]
  have hKO : K 1 = O 1 := by
    show (B 0 (1, z₀ * 1) : X) = o (p₀ * 1)
    rw [mul_one, mul_one, hcorner]
  obtain ⟨χ, hχY, hχb⟩ := h.exists_crossingMap
  let φK : FundamentalGroup Torus 1 →* FundamentalGroup X (O 1) := FundamentalGroup.mapOfEq K hKO
  have hOc : ∀ (p q : ℤ), FundamentalGroup.map O 1 (torusBaseClass p q) =
      FundamentalGroup.mapOfEq O rfl (torusBaseClass p q) := fun p q =>
    ((FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)).symm
  let Θ := circleDegreeHom χ (O 1)
  -- the degree of a loop of the outer torus
  have hχo : ∀ s ∈ Icc (π / 2) (3 * π / 2), ∀ z, χ (o (Circle.exp s, z)) = Circle.exp π :=
    fun s hs z => hχY ⟨_, end_mem_cutRegion h.injective_outer h.outer_iff h.outer_eq hs z⟩
  have hΘ10 : Θ (FundamentalGroup.map O 1 (torusBaseClass 1 0)) = 1 := by
    rw [hOc, torusBaseClass, mapOfEq_comp O (torusCurve 1 0) _ _
      (show (O.comp (torusCurve 1 0)) 1 = O 1 by simp [torusCurve, ← Prod.one_eq_mk])]
    refine (congrArg Θ (mapOfEq_fromPath _ _ circlePath)).trans ?_
    refine circleDegreeHom_of_lift χ
      (k := 0) ⟨fun _ => π, continuous_const⟩ (fun u => ?_) (by simp)
    show Circle.exp π = χ (o (p₀ * ((Circle.exp (2 * π * (u : ℝ))) ^ (0 : ℤ), _)))
    simp only [p₀, Prod.mk_mul_mk, zpow_zero, mul_one]
    exact (hχo _ ⟨le_rfl, by linarith⟩ _).symm
  have hΘ01 : Θ (FundamentalGroup.map O 1 (torusBaseClass 0 1)) = Multiplicative.ofAdd 1 := by
    rw [hOc, torusBaseClass, mapOfEq_comp O (torusCurve 0 1) _ _
      (show (O.comp (torusCurve 0 1)) 1 = O 1 by simp [torusCurve, ← Prod.one_eq_mk])]
    refine (congrArg Θ (mapOfEq_fromPath _ _ circlePath)).trans ?_
    refine circleDegreeHom_of_lift χ
      (k := 1) ⟨fun u => π + max 0 (4 * π * (u : ℝ) - 2 * π), by fun_prop⟩ (fun u => ?_) ?_
    · show Circle.exp (π + max 0 (4 * π * (u : ℝ) - 2 * π)) =
        χ (o (p₀ * (Circle.exp (2 * π * (u : ℝ)) ^ (1 : ℤ), _)))
      simp only [p₀, Prod.mk_mul_mk, zpow_zero, zpow_one, mul_one, ← Circle.exp_add]
      rcases le_total (u : ℝ) (1 / 2) with hu | hu
      · rw [max_eq_left (by nlinarith), add_zero]
        exact (hχo _ ⟨by nlinarith [mul_nonneg hπ.le u.2.1],
          by nlinarith [mul_le_mul_of_nonneg_left hu hπ.le]⟩ _).symm
      · rw [max_eq_right (by nlinarith)]
        set t := -(3 : ℝ) / 4 + u with ht0
        have ht : |t| ≤ 1 / 4 := abs_le.2 ⟨by rw [ht0]; linarith, by rw [ht0]; linarith [u.2.2]⟩
        have hs : |2 * π * t| ≤ π / 2 := by
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
          nlinarith
        have h1 := h.outer_eq 1 (2 * π * t) hs
        rw [show 1 / (2 * π) * (2 * π * t) = t by field_simp] at h1
        rw [show π / 2 + 2 * π * (u : ℝ) = 2 * π * t + 2 * π by simp only [t]; ring,
          Circle.exp_add (2 * π * t) (2 * π), Circle.exp_two_pi, mul_one, ← h1, hχb _ ht]
        exact Circle.exp_eq_exp.2 ⟨1, by simp only [t]; push_cast; ring⟩
    · simp only [ContinuousMap.coe_mk, Icc.coe_one, Icc.coe_zero, mul_one, mul_zero, zero_sub]
      rw [max_eq_right (by linarith), max_eq_left (by linarith)]
      push_cast
      ring
  have hΘK : ∀ g, Θ (φK g) = 1 := fun g => by
    induction g using Path.Homotopic.Quotient.ind with | mk p => ?_
    show Θ (FundamentalGroup.mapOfEq K hKO (FundamentalGroup.fromPath (.mk p))) = 1
    rw [mapOfEq_fromPath]
    refine circleDegreeHom_of_lift χ (k := 0) ⟨fun _ => π, continuous_const⟩ (fun u => ?_) (by simp)
    exact (hχY (B 0 ((p u).1, z₀ * (p u).2))).symm
  obtain ⟨g₁, hg₁⟩ := hO.2 (φK (torusBaseClass 1 0))
  obtain ⟨n, q, rfl⟩ := exists_eq_torusBaseClass g₁
  have hq0 : q = 0 := by
    have h1 : Θ (FundamentalGroup.map O 1 (torusBaseClass n q)) = Multiplicative.ofAdd q := by
      rw [show torusBaseClass n q = torusBaseClass 1 0 ^ n * torusBaseClass 0 1 ^ q by
        rw [torusBaseClass_zpow, torusBaseClass_zpow, torusBaseClass_mul]; simp,
        map_mul, map_zpow, map_zpow, map_mul, map_zpow, map_zpow]
      show Θ _ ^ n * Θ _ ^ q = _
      rw [hΘ10, hΘ01, one_zpow, one_mul, ← ofAdd_zsmul, zsmul_one, Int.cast_id]
    have h2 := h1.symm.trans ((congrArg Θ hg₁).trans (hΘK _))
    exact Multiplicative.ofAdd.injective h2
  subst hq0
  -- the meridian
  have h01 : φK (torusBaseClass 0 1) = FundamentalGroup.map O 1 (torusBaseClass 1 0) := by
    let γ : C(Circle, X) := O.comp (torusCurve 1 0)
    have hγ : γ 1 = O 1 := by simp [γ, torusCurve, ← Prod.one_eq_mk]
    rw [hOc]
    show FundamentalGroup.mapOfEq K hKO _ = _
    rw [torusBaseClass, torusBaseClass, mapOfEq_comp _ _ _ _ (hKO ▸ by simp [torusCurve,
      ← Prod.one_eq_mk]), mapOfEq_comp _ _ _ _ hγ]
    refine mapOfEq_congr (ContinuousMap.ext fun z => ?_) _ _ _
    show (B 0 ((z : Circle) ^ (1 : ℤ), z₀ * z ^ (0 : ℤ)) : X) = o (p₀ * (z ^ (0 : ℤ), z ^ (1 : ℤ)))
    simp only [zpow_zero, zpow_one, mul_one, p₀, Prod.mk_mul_mk, one_mul]
    exact hcorner z
  -- the twisted square
  set k := -n
  let c : C(Circle, Torus) :=
    ⟨fun z => (twist k (z₀ * z), z), ((continuous_twist k).comp (by fun_prop)).prodMk continuous_id⟩
  have hc1 : c 1 = 1 := Prod.ext (by simpa [c] using twist_eq_one k (Or.inl hz₀im.le)) rfl
  have hcc : FundamentalGroup.mapOfEq c hc1 (FundamentalGroup.fromPath ⟦circlePath⟧) =
      torusBaseClass 1 k := by
    obtain ⟨p, q', he⟩ := exists_eq_torusBaseClass
      (FundamentalGroup.mapOfEq c hc1 (FundamentalGroup.fromPath ⟦circlePath⟧))
    obtain ⟨L, hL, hL1⟩ := circleDegree_twist k hz₀im
    obtain ⟨h1, h2⟩ := degreeEquiv_map_torusBaseClass p q'
    have key : ∀ (F : C(Torus, Circle)) (hF : F 1 = 1) (m : ℤ) (L : C(I, ℝ))
        (_ : ∀ u : I, Circle.exp (L u) = F (c (Circle.exp (2 * π * u))))
        (_ : L 1 - L 0 = 2 * π * m), Circle.degreeEquiv (FundamentalGroup.mapOfEq F hF
          (FundamentalGroup.mapOfEq c hc1 (FundamentalGroup.fromPath ⟦circlePath⟧))) =
          Multiplicative.ofAdd m := fun F hF m L hL hd => by
      rw [mapOfEq_comp F c _ hF (show F (c 1) = 1 by rw [hc1, hF]), FundamentalGroup.mapOfEq_apply]
      refine Circle.degreeEquiv_of_lift ⟨fun u => L u - L 0, by fun_prop⟩ (fun u => ?_) (by simpa)
      show Circle.exp (L u - L 0) = F (c (Circle.exp (2 * π * (u : ℝ))))
      rw [Circle.exp_sub, hL, hL, Icc.coe_zero, mul_zero, Circle.exp_zero, hc1, hF, div_one]
    have e1 := key ⟨Prod.fst, continuous_fst⟩ rfl k L (fun u => hL u) hL1
    have e2 := key ⟨Prod.snd, continuous_snd⟩ rfl 1 ⟨fun u => 2 * π * (u : ℝ), by fun_prop⟩
      (fun u => rfl) (by simp)
    rw [he, FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl] at e1 e2
    rw [he, Multiplicative.ofAdd.injective (e1.symm.trans h1),
      Multiplicative.ofAdd.injective (e2.symm.trans h2)]
  let γ : C(Circle, cutRegion b) := ⟨fun z => B k (1, z₀ * z), (hBc k).comp (by fun_prop)⟩
  let incl : C(cutRegion b, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hKc : ∀ z, K (c z) = incl (γ z) := fun z => congrArg Subtype.val (htwist k (z₀ * z)).symm
  have hnull : γ.Nullhomotopic := by
    refine nullhomotopic_of_curveClass_eq_one γ (h.injective_cutRegion (γ 1) ?_)
    refine Eq.trans ?_ (map_one _).symm
    have hy : incl (γ 1) = O 1 := (hKc 1).symm.trans (by rw [hc1, hKO])
    have h3 : FundamentalGroup.mapOfEq (incl.comp γ) hy
        (FundamentalGroup.fromPath ⟦circlePath⟧) = 1 := by
      rw [← mapOfEq_congr (f := K.comp c) (g := incl.comp γ) (ContinuousMap.ext hKc)
        (by simp [hc1, hKO]) hy,
        ← mapOfEq_comp K c hc1 hKO, hcc,
        show torusBaseClass 1 k = torusBaseClass 1 0 * torusBaseClass 0 1 ^ k by
          rw [torusBaseClass_zpow, torusBaseClass_mul]; simp]
      show φK _ = 1
      rw [map_mul, map_zpow, h01, ← hg₁, ← map_zpow, ← map_mul, torusBaseClass_zpow,
        torusBaseClass_mul, ← map_one (FundamentalGroup.map O 1), ← torusBaseClass_zero]
      simp [k]
    have h4 : FundamentalGroup.mapOfEq (incl.comp γ) (show (incl.comp γ) 1 = incl (γ 1) from rfl)
        (FundamentalGroup.fromPath ⟦circlePath⟧) = 1 := by
      revert h3
      generalize O 1 = x at hy ⊢
      subst hy
      exact id
    rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl] at h4
    exact (fundamentalGroup_map_comp_apply incl γ 1 _).symm.trans h4
  refine ⟨D, ⟨B k, hBc k⟩, hD, hBi k, hBr' k,
    fun ζ z hz => congrArg Subtype.val (hB0 k (ζ, z) hz),
    fun ζ z hz => (congrArg Subtype.val (hB1 k (ζ, z) hz)).symm ▸ mem_range_self _,
    fun ζ z hz => congrArg Subtype.val (hBl k (ζ, z) hz),
    fun ζ z hz => congrArg Subtype.val (hBr k (ζ, z) hz), ?_⟩
  convert hnull.comp_left ⟨fun z : Circle => z₀⁻¹ * z, by fun_prop⟩ using 1
  exact ContinuousMap.ext fun z => by simp [γ]

end IsTorusBand

end CompanionTorus

end Canon

end
