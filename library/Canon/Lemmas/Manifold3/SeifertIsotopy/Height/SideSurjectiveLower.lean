/-
The middle level reaches every loop of the closed side below it.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Model.Windings
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.ClosedSide
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.SideGroups
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.SideMaps
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.SideSurjectiveUpper
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.SideTransport
import Mathlib.Analysis.Convex.Contractible

/-!
# Loops of the middle level in the side below

A family of points of the middle level, taken over a part of the torus that contains a meridian and
a longitude, is pushed down into the piece about the lower core. There the two loops turn `α 0` and
`-β 0` times, which are coprime, so they give every loop of the piece. The two corners of the part
lie over one point of the level and are pushed to the two banks of the cut, so a path between them
gives the loop that crosses the cut.

## Main results

* `Manifold3.SeifertBlocks.IsSweep.surjective_map_middle_lower`: the group of the middle level is
  onto that of the closed side below.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology Complex FundamentalGroup VanKampen
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3

namespace SeifertIsotopy

/-- A part of the torus with a meridian and a longitude over which the push below is continuous. -/
def pushFamily : Set (Circle × Circle) :=
  {p | 0 ≤ (p.1 : ℂ).re ∨ ((p.2 : ℂ) ^ 2).re ≤ 0}

theorem isPathConnected_pushFamily : IsPathConnected pushFamily := by
  have hJ : IsPathConnected {c : Circle | 0 ≤ (c : ℂ).re} := by
    have he : {c : Circle | 0 ≤ (c : ℂ).re} = Circle.exp '' Icc (-(π / 2)) (π / 2) := by
      ext c
      constructor
      · intro hc
        exact ⟨arg (c : ℂ), abs_le.1 (abs_arg_le_pi_div_two_iff.2 hc), Circle.exp_arg c⟩
      · rintro ⟨φ, hφ, rfl⟩
        show 0 ≤ (Circle.exp φ : ℂ).re
        rw [Circle.coe_exp, exp_ofReal_mul_I_re]
        exact Real.cos_nonneg_of_mem_Icc hφ
    rw [he]
    exact ((convex_Icc _ _).isPathConnected (nonempty_Icc.2 (by linarith [Real.pi_pos]))).image
      Circle.exp.continuous
  have hC : IsPathConnected (univ : Set Circle) :=
    (eq_univ_of_forall fun c : Circle => ⟨arg (c : ℂ), Circle.exp_arg c⟩ :
      range Circle.exp = univ) ▸ isPathConnected_range Circle.exp.continuous
  refine ⟨(1, 1), Or.inl (by simp), fun {p} hp => ?_⟩
  rcases hp with hc | hη
  · obtain ⟨γ, hγ⟩ := hJ.joinedIn 1 (by simp) p.1 hc
    obtain ⟨δ, -⟩ := hC.joinedIn 1 trivial p.2 trivial
    exact ⟨γ.prod δ, fun s => Or.inl (hγ s)⟩
  · obtain ⟨δ, -⟩ := hC.joinedIn 1 trivial p.2 trivial
    obtain ⟨γ, -⟩ := hC.joinedIn 1 trivial p.1 trivial
    exact JoinedIn.trans (y := ((1 : Circle), p.2))
      ⟨(Path.refl 1).prod δ, fun s => Or.inl (by simp)⟩
      ⟨γ.prod (Path.refl p.2), fun s => Or.inr hη⟩

/-- The real part of the inverse of the square of a point of the circle. -/
theorem re_inv_sq (η : Circle) : (((η : ℂ) ^ 2)⁻¹).re = ((η : ℂ) ^ 2).re := by
  rw [inv_re, map_pow, Circle.normSq_coe, one_pow, div_one]

namespace IsSaddleProfile

variable {g : ℂ → ℝ} (hg : IsSaddleProfile g)
include hg

/-- The root of `1 - k * torusValue` over the double cover of the second factor. -/
def pushRoot (k : ℝ) (p : Circle × Circle) : ℂ :=
  I * ((√(k * hg.torusRadius (p.1, p.2 ^ 2)) : ℝ) : ℂ) * p.2 *
    halfPower (1 - ((p.2 : ℂ) ^ 2)⁻¹ / ((k * hg.torusRadius (p.1, p.2 ^ 2) : ℝ) : ℂ))

theorem one_sub_pushRoot_sq {k : ℝ} (hk : 0 < k) (p : Circle × Circle) :
    1 - hg.pushRoot k p ^ 2 = (k : ℂ) * hg.torusValue (p.1, p.2 ^ 2) := by
  set R := hg.torusRadius (p.1, p.2 ^ 2) with hR
  have hkR : 0 < k * R := mul_pos hk (hg.torusRadius_pos _)
  have hs : (((√(k * R) : ℝ) : ℂ)) ^ 2 = ((k * R : ℝ) : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt hkR.le]
  rw [hg.torusValue_eq, ← hR, pushRoot, ← hR, mul_pow, mul_pow, mul_pow, I_sq, halfPower_sq, hs]
  have h2 : ((p.2 ^ 2 : Circle) : ℂ) = (p.2 : ℂ) ^ 2 := by simp [sq]
  have := Circle.coe_ne_zero p.2
  have : ((k * R : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hkR.ne'
  rw [h2]
  field_simp
  push_cast
  ring

/-- On the part of the torus the square root is taken of a number with real part not negative. -/
theorem re_pushRadicand_nonneg {k : ℝ} (hk : 1 ≤ k) {p : Circle × Circle} (hp : p ∈ pushFamily) :
    0 ≤ (1 - ((p.2 : ℂ) ^ 2)⁻¹ / ((k * hg.torusRadius (p.1, p.2 ^ 2) : ℝ) : ℂ)).re := by
  have hR := hg.torusRadius_pos (p.1, p.2 ^ 2)
  have hkR : 0 < k * hg.torusRadius (p.1, p.2 ^ 2) := mul_pos (by linarith) hR
  rw [sub_re, one_re, div_ofReal_re, re_inv_sq, sub_nonneg, div_le_one hkR]
  rcases hp with hc | hη
  · have h1 := hg.one_le_torusRadius (q := (p.1, p.2 ^ 2)) hc
    have h2 : ((p.2 : ℂ) ^ 2).re ≤ 1 := (re_le_norm _).trans (by simp [Circle.norm_coe])
    nlinarith
  · exact hη.trans hkR.le

theorem continuousOn_pushRoot :
    ContinuousOn (fun y : ℝ × (Circle × Circle) => hg.pushRoot y.1 y.2)
      (Ici 1 ×ˢ pushFamily) := by
  rintro ⟨k, p⟩ ⟨hk, hp⟩
  have hR : Continuous fun y : ℝ × (Circle × Circle) =>
      y.1 * hg.torusRadius (y.2.1, y.2.2 ^ 2) :=
    continuous_fst.mul (hg.continuous_torusRadius.comp (by fun_prop))
  have hη : Continuous fun y : ℝ × (Circle × Circle) => (y.2.2 : ℂ) := by fun_prop
  have hne : ((k * hg.torusRadius (p.1, p.2 ^ 2) : ℝ) : ℂ) ≠ 0 :=
    ofReal_ne_zero.2 (mul_pos (lt_of_lt_of_le one_pos hk) (hg.torusRadius_pos _)).ne'
  refine ContinuousAt.continuousWithinAt ?_
  refine ((continuousAt_const.mul (continuous_ofReal.comp hR.sqrt).continuousAt).mul
    hη.continuousAt).mul ?_
  exact (continuousAt_halfPower_of_re_nonneg (hg.re_pushRadicand_nonneg hk hp)).comp
    (f := fun y : ℝ × (Circle × Circle) =>
      1 - ((y.2.2 : ℂ) ^ 2)⁻¹ / ((y.1 * hg.torusRadius (y.2.1, y.2.2 ^ 2) : ℝ) : ℂ))
    (continuousAt_const.sub (((hη.pow 2).continuousAt.inv₀
      (pow_ne_zero 2 (Circle.coe_ne_zero _))).div (continuous_ofReal.comp hR).continuousAt hne))

theorem norm_pushRoot_le {k : ℝ} (hk : 0 < k) (hk' : k ≤ 4) (p : Circle × Circle) :
    ‖hg.pushRoot k p‖ ≤ 3 := by
  have h := hg.one_sub_pushRoot_sq hk p
  have h1 := norm_sub_le (1 : ℂ) (1 - hg.pushRoot k p ^ 2)
  rw [sub_sub_cancel, norm_one] at h1
  rw [h, norm_pow, norm_mul, norm_real, Real.norm_of_nonneg hk.le, hg.norm_torusValue] at h1
  nlinarith [hg.torusRadius_le_two (p.1, p.2 ^ 2), hg.torusRadius_pos (p.1, p.2 ^ 2),
    norm_nonneg (hg.pushRoot k p)]

/-- Below the surface the pushed root is off the real segment. -/
theorem pushRoot_off_segment {k : ℝ} (hk : 1 < k) {p : Circle × Circle} (hp : p ∈ pushFamily) :
    (hg.pushRoot k p).im ≠ 0 ∨ 1 < |(hg.pushRoot k p).re| := by
  by_contra hcon
  simp only [not_or, not_not, not_lt] at hcon
  obtain ⟨him, hre⟩ := hcon
  set s := hg.pushRoot k p
  set R := hg.torusRadius (p.1, p.2 ^ 2)
  have hR : 0 < R := hg.torusRadius_pos _
  have hs : s = (s.re : ℂ) := Complex.ext rfl (by simp [him])
  have h := hg.one_sub_pushRoot_sq (by linarith : 0 < k) p
  rw [hg.torusValue_eq, show hg.pushRoot k p = s from rfl, hs] at h
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  have h2 : ((p.2 ^ 2 : Circle) : ℂ) = (p.2 : ℂ) ^ 2 := by simp [sq]
  simp only [h2] at hr hi
  rw [← ofReal_pow, ← ofReal_one, ← ofReal_sub, ← mul_assoc, ← ofReal_mul] at hr hi
  simp only [ofReal_re, ofReal_im, re_ofReal_mul, im_ofReal_mul] at hr hi
  have hi' : ((p.2 : ℂ) ^ 2).im = 0 :=
    (mul_eq_zero.1 hi.symm).resolve_left (mul_pos (by linarith) hR).ne'
  have hn : ((p.2 : ℂ) ^ 2).re ^ 2 = 1 := by
    have := Circle.normSq_coe (p.2 ^ 2)
    rw [h2, normSq_apply, hi'] at this
    nlinarith
  have h0 : 0 ≤ 1 - s.re ^ 2 := by nlinarith [sq_abs s.re, abs_nonneg s.re]
  have hpos : 0 ≤ ((p.2 : ℂ) ^ 2).re := by
    by_contra hneg
    nlinarith [mul_pos (mul_pos (show 0 < k by linarith) hR) (neg_pos.2 (not_le.1 hneg))]
  have hone : ((p.2 : ℂ) ^ 2).re = 1 := by nlinarith
  rw [hone, mul_one] at hr
  have hc : 0 ≤ (p.1 : ℂ).re := hp.resolve_right (by rw [hone]; norm_num)
  nlinarith [hg.one_le_torusRadius (q := (p.1, p.2 ^ 2)) hc, sq_nonneg s.re]

/-- Over the longitude the pushed root is to the left of `-1`. -/
theorem pushRoot_longitude (c : Circle) :
    (hg.pushRoot 4 (c, Circle.exp (π / 2))).im = 0 ∧
      (hg.pushRoot 4 (c, Circle.exp (π / 2))).re < -1 := by
  have hη : (Circle.exp (π / 2) : ℂ) = I := by
    rw [Circle.coe_exp]; push_cast; exact Complex.exp_pi_div_two_mul_I
  set R := hg.torusRadius (c, Circle.exp (π / 2) ^ 2)
  have hR : 0 < R := hg.torusRadius_pos _
  have hv : halfPower (1 + ((4 * R : ℝ) : ℂ)⁻¹) = ((√(1 + (4 * R)⁻¹) : ℝ) : ℂ) := by
    rw [← halfPower_ofReal (by positivity), ofReal_add, ofReal_one, ofReal_inv]
  have he : hg.pushRoot 4 (c, Circle.exp (π / 2)) =
      ((-(√(4 * R) * √(1 + (4 * R)⁻¹)) : ℝ) : ℂ) := by
    rw [pushRoot, hη, I_sq]
    simp only [inv_neg, inv_one, neg_div, sub_neg_eq_add, one_div]
    rw [hv]
    push_cast
    linear_combination (((√(4 * R) : ℝ) : ℂ) * ((√(1 + (4 * R)⁻¹) : ℝ) : ℂ)) * I_mul_I
  rw [he, ofReal_im, ofReal_re, ← Real.sqrt_mul (by positivity)]
  refine ⟨rfl, neg_lt_neg ?_⟩
  rw [Real.lt_sqrt one_pos.le, mul_add, mul_inv_cancel₀ (by positivity)]
  linarith

/-- Over the meridian the base point of the pushed root turns once. -/
theorem pushRoot_meridian (τ : ℝ) :
    0 < (SeifertBlocks.Sweep.saddlePoint (hg.pushRoot 4 (1, Circle.exp τ)) *
      Complex.exp ((-(τ + π / 2) : ℝ) * I)).re := by
  set η := Circle.exp τ with hη
  set R := hg.torusRadius ((1 : Circle), η ^ 2)
  have hR : 1 ≤ R := hg.one_le_torusRadius (by simp)
  set w := 1 - ((η : ℂ) ^ 2)⁻¹ / ((4 * R : ℝ) : ℂ) with hw
  have hwre : 3 / 4 ≤ w.re := by
    rw [hw, sub_re, one_re, div_ofReal_re, re_inv_sq]
    have h2 : ((η : ℂ) ^ 2).re ≤ 1 := (re_le_norm _).trans (by simp [Circle.norm_coe])
    have : ((η : ℂ) ^ 2).re / (4 * R) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  set r := halfPower w with hr
  have hr0 : 0 < r.re :=
    halfPower_re_pos (mem_slitPlane_iff.2 (Or.inl (by linarith)))
  have hr2 : 1 / 2 < r.re := by
    have h := congrArg Complex.re (halfPower_sq w)
    rw [← hr, sq, mul_re] at h
    nlinarith [mul_self_nonneg r.im]
  have hsq : 2 ≤ √(4 * R) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  set e := Complex.exp ((-(τ + π / 2) : ℝ) * I) with he
  have hηe : I * (η : ℂ) * e = 1 := by
    rw [hη, Circle.coe_exp, he]
    nth_rw 1 [← Complex.exp_pi_div_two_mul_I]
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    push_cast
    ring
  have hse : hg.pushRoot 4 (1, η) * e = ((√(4 * R) : ℝ) : ℂ) * r := by
    rw [pushRoot]
    linear_combination (((√(4 * R) : ℝ) : ℂ) * r) * hηe
  have hen : -1 ≤ e.re := by
    have := (abs_le.1 ((abs_re_le_norm e).trans (le_of_eq (by rw [he, norm_exp_ofReal_mul_I])))).1
    linarith
  rw [SeifertBlocks.Sweep.saddlePoint, SeifertBlocks.Sweep.saddle, add_mul, mul_assoc, hse,
    add_re, re_ofReal_mul, re_ofReal_mul, re_ofReal_mul]
  nlinarith [mul_le_mul hsq hr2.le (by norm_num) (Real.sqrt_nonneg _)]

/-- At the two corners the pushed roots are the two imaginary roots. -/
theorem pushRoot_corner {k σ : ℝ} (hk : 1 ≤ k) (hσ : σ ^ 2 = 1) {η : Circle}
    (hη : (η : ℂ) = (σ : ℂ)) :
    hg.pushRoot k (Circle.exp (π / 2), η) = ⟨0, σ * √(k - 1)⟩ := by
  have hc : ((Circle.exp (π / 2) : Circle) : ℂ).re = 0 := by
    rw [Circle.coe_exp, exp_ofReal_mul_I_re, Real.cos_pi_div_two]
  have hR : hg.torusRadius (Circle.exp (π / 2), η ^ 2) = 1 :=
    le_antisymm (hg.torusRadius_le_one (le_of_eq hc)) (hg.one_le_torusRadius hc.ge)
  have hk0 : 0 < k := by linarith
  have hv : halfPower (1 - ((k : ℂ))⁻¹) = ((√(1 - k⁻¹) : ℝ) : ℂ) := by
    rw [← halfPower_ofReal (sub_nonneg.2 (inv_le_one_of_one_le₀ hk)), ofReal_sub, ofReal_one,
      ofReal_inv]
  rw [pushRoot, hR, mul_one, hη, show ((σ : ℂ)) ^ 2 = 1 by exact_mod_cast hσ, inv_one, one_div,
    hv, show √(k - 1) = √k * √(1 - k⁻¹) by
      rw [← Real.sqrt_mul hk0.le, mul_sub, mul_one, mul_inv_cancel₀ hk0.ne']]
  apply Complex.ext <;> simp [mul_comm, mul_assoc, mul_left_comm]

end IsSaddleProfile

end SeifertIsotopy

/-- A loop through two banks of a cut is the conjugate of the loop that joins their preimages. -/
theorem homotopic_of_banks {X : Type*} [TopologicalSpace X] {x e f g g' : X} {p : Path e g}
    {r : Path g g'} {m : Path f g'} {q : Path e f} {a : Path x e} {c : Path x f} {μ : Path x x}
    (h₁ : (p.trans (r.trans m.symm)).Homotopic (a.symm.trans c))
    (h₂ : (μ.trans c).Homotopic (a.trans q)) :
    (p.trans (r.trans (q.trans m).symm)).Homotopic (a.symm.trans (μ.symm.trans a)) := by
  have e₁ := Path.Homotopic.Quotient.eq.2 h₁
  have e₂ := Path.Homotopic.Quotient.eq.2 h₂
  refine Path.Homotopic.Quotient.eq.1 ?_
  rw [Path.trans_symm q m]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at e₁ e₂ ⊢
  set P := Path.Homotopic.Quotient.mk p
  set R := Path.Homotopic.Quotient.mk r
  set N := Path.Homotopic.Quotient.mk m
  set Q := Path.Homotopic.Quotient.mk q
  set A := Path.Homotopic.Quotient.mk a
  set C := Path.Homotopic.Quotient.mk c
  set U := Path.Homotopic.Quotient.mk μ
  have e₃ : C = (U.symm.trans A).trans Q := by
    rw [Path.Homotopic.Quotient.trans_assoc, ← e₂, ← Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  rw [← Path.Homotopic.Quotient.trans_assoc R, ← Path.Homotopic.Quotient.trans_assoc P, e₁, e₃]
  simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl]

/-- Two ways through a simply connected box. -/
theorem homotopic_of_box {Y K : Type*} [TopologicalSpace Y] [TopologicalSpace K]
    [SimplyConnectedSpace K] (Z : C(K, Y)) {x e f g g' : Y} {p : Path e g} {r : Path g g'}
    {m : Path f g'} {a : Path x e} {c : Path x f} {x' e' f' h h' : K} (p' : Path e' h)
    (r' : Path h h') (m' : Path f' h') (a' : Path x' e') (c' : Path x' f')
    (hp : ∀ s, p s = Z (p' s)) (hr : ∀ s, r s = Z (r' s)) (hm : ∀ s, m s = Z (m' s))
    (ha : ∀ s, a s = Z (a' s))
    (hc : ∀ s, c s = Z (c' s)) :
    (p.trans (r.trans m.symm)).Homotopic (a.symm.trans c) := by
  refine homotopic_of_forall_eq_map Z (p'.trans (r'.trans m'.symm)) (a'.symm.trans c')
    (fun s => ?_) fun s => ?_
  · simp only [Path.trans_apply, Path.symm_apply]
    split_ifs
    · exact hp _
    · exact hr _
    · exact hm _
  · simp only [Path.trans_apply, Path.symm_apply]
    split_ifs
    · exact ha _
    · exact hc _

/-- **A level onto a side through a cut.** A family of points of a level is pushed into the piece
that a cut leaves of a side and is onto on the group of the piece. Two of its points lie over one
point of the level, and their tracks and the way across the cut are homotopic. Then the group of
the level is onto that of the side. -/
theorem surjective_map_of_banks {X A L T D : Type*} [TopologicalSpace X] [TopologicalSpace A]
    [TopologicalSpace L] [TopologicalSpace T] [TopologicalSpace D] [PathConnectedSpace D]
    {Φ : D × ℝ → X} (hΦ : IsOpenEmbedding Φ) {U : Set X} (hU : IsOpen U) (hUc : IsPathConnected U)
    (hcut : Uᶜ = Φ '' {z : D × ℝ | z.2 = 0}) (ι : C(L, A)) (k : C(X, A)) (u : C(T, L))
    (v : C(T, U)) (F : (ι.comp u).Homotopy ((k.restrict U).comp v))
    {tp tm : T} (γ : Path tp tm) (hd : u tm = u tp)
    (hk : Bijective (FundamentalGroup.map k (v tp : X)))
    (hv : Surjective (FundamentalGroup.map v tp)) (ip im : C(D, U))
    (hip : ∀ b, (ip b : X) = Φ (b, 1)) (him : ∀ b, (im b : X) = Φ (b, -1)) {b₀ : D}
    (p : Path (v tp) (ip b₀)) (m : Path (v tm) (im b₀))
    (hbox : ((p.map (k.restrict U).continuous).trans
      (((((vertPath b₀ 1 (-1)).map hΦ.continuous).cast (hip b₀) (him b₀)).map k.continuous).trans
        (m.map (k.restrict U).continuous).symm)).Homotopic
      (((F.evalAt tp).cast rfl rfl).symm.trans
        ((F.evalAt tm).cast (congrArg ι hd.symm) rfl))) :
    Surjective (FundamentalGroup.map ι (u tp)) := by
  set τp : Path (ι (u tp)) (k (v tp : X)) := (F.evalAt tp).cast rfl rfl
  let H' : Subgroup (FundamentalGroup A (k (v tp : X))) :=
    (FundamentalGroup.map ι (u tp)).range.map (fundamentalGroupMulEquivOfPath τp).toMonoidHom
  let δm : Path (v tp) (im b₀) := (γ.map v.continuous).trans m
  have hU' : ∀ q : FundamentalGroup U (v tp),
      FundamentalGroup.map ⟨Subtype.val, continuous_subtype_val⟩ (v tp) q ∈
        H'.comap (FundamentalGroup.map k (v tp : X)) := by
    intro q
    have hmem := mulEquivOfPath_symm_map_mem_range F (d := u tp) rfl hv q
    refine ⟨_, hmem, ?_⟩
    refine Eq.trans ?_ (map_comp_apply k (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) _ q)
    have h := fundamentalGroupMulEquivOfPath_symm_apply τp.symm
      (FundamentalGroup.map (k.restrict U) (v tp) q)
    rwa [Path.symm_symm] at h
  have hcross : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (crossLoop hΦ.continuous ip im hip him p δm)) ∈
        H'.comap (FundamentalGroup.map k (v tp : X)) := by
    let ℓ : Path (u tp) (u tp) := ((γ.map u.continuous).cast rfl hd.symm).symm
    refine ⟨FundamentalGroup.map ι (u tp) (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ℓ)), ⟨_, rfl⟩, ?_⟩
    refine congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2
      (show (τp.symm.trans ((ℓ.map ι.continuous).trans τp)).Homotopic
        ((crossLoop hΦ.continuous ip im hip him p δm).map k.continuous) from ?_))
    have h₂ : (((γ.map (ι.comp u).continuous).cast rfl (congrArg ι hd.symm)).trans
        ((F.evalAt tm).cast (congrArg ι hd.symm) rfl)).Homotopic
        (τp.trans ((γ.map v.continuous).map (k.restrict U).continuous)) :=
      Path.Homotopic.map_trans_evalAt F γ
    refine ((homotopic_of_banks hbox h₂).symm).trans ?_
    rw [show (crossLoop hΦ.continuous ip im hip him p δm).map k.continuous =
      (p.map (k.restrict U).continuous).trans
        (((((vertPath b₀ 1 (-1)).map hΦ.continuous).cast (hip b₀) (him b₀)).map
          k.continuous).trans (δm.map (k.restrict U).continuous).symm) from by
      simp only [crossLoop, Path.map_trans]
      rfl, Path.map_trans]
    exact Path.Homotopic.refl _
  have htop : H'.comap (FundamentalGroup.map k (v tp : X)) = ⊤ :=
    eq_top_of_forall_monoidHom _ fun G _ f f' hff =>
      monoidHom_ext_of_collar hΦ hU hUc hcut ip im hip him p δm
        (MonoidHom.ext fun q => hff _ (hU' q)) (hff _ hcross)
  intro g
  obtain ⟨g', hg'⟩ := hk.2 (fundamentalGroupMulEquivOfPath τp g)
  obtain ⟨_, ⟨r, rfl⟩, hqe⟩ := Subgroup.mem_comap.1 (htop ▸ Subgroup.mem_top g')
  exact ⟨r, (fundamentalGroupMulEquivOfPath τp).injective (hqe.trans hg')⟩

namespace SeifertBlocks

open SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α β a b : Fin 3 → ℤ} (B : SeifertBlocks o α β a b) {ε : ℝ}

/-- The point of the box over an angle and a height on the imaginary axis. -/
def boxPoint (q : ℝ × ℝ) : M :=
  B.sidePoint (Circle.exp q.1, ⟨0, q.2⟩)

variable (hε0 : 0 < ε) (hε : ε ≤ 1 / 1000) (hg : IsSaddleProfile (Sweep.profile ε))

/-- The point over a point of the part of the torus, pushed by the factor `k`. -/
def pushPoint (k : ℝ) (p : Circle × Circle) : M :=
  B.sidePoint (p.1, hg.pushRoot k p)

theorem pushPoint_corner {k σ : ℝ} (hk : 1 ≤ k) (hσ : σ ^ 2 = 1) {η : Circle}
    (hη : (η : ℂ) = (σ : ℂ)) :
    B.pushPoint hg k (Circle.exp (π / 2), η) = B.boxPoint (π / 2, σ * √(k - 1)) := by
  rw [pushPoint, hg.pushRoot_corner hk hσ hη, boxPoint]

omit [IsManifold (𝓡 3) ∞ M] in
theorem pushRoot_mem_coordDomain {k : ℝ} (hk : k ∈ Icc (1 : ℝ) 4) (p : Circle × Circle) :
    hg.pushRoot k p ∈ coordDomain := by
  refine mem_coordDomain_iff.2 ⟨?_, ?_⟩
  · rw [hg.one_sub_pushRoot_sq (by linarith [hk.1])]
    exact mul_ne_zero (ofReal_ne_zero.2 (by linarith [hk.1])) (hg.torusValue_ne_zero _)
  · nlinarith [norm_saddlePoint_le (hg.pushRoot k p),
      hg.norm_pushRoot_le (by linarith [hk.1]) hk.2 p]

include hε0 hε in
theorem height_pushPoint (p : Circle × Circle) :
    B.height ε (B.pushPoint hg 1 p) = Sweep.potential Sweep.saddle := by
  refine B.height_sidePoint_eq hε0 hε (p := (p.1, hg.pushRoot 1 p))
    (pushRoot_mem_coordDomain hg ⟨le_rfl, by norm_num⟩ p) ?_
  exact hg.mem_saddleSurface_of_eq (q := (p.1, p.2 ^ 2))
    (by rw [hg.one_sub_pushRoot_sq one_pos, ofReal_one, one_mul])

theorem pushPoint_mem_piece {k : ℝ} (hk : 1 < k) (hk' : k ≤ 4) {p : Circle × Circle}
    (hp : p ∈ pushFamily) : B.pushPoint hg k p ∈ B.pieceSet 0 (lowerOff ε) :=
  Or.inr ⟨_, ⟨hg.mem_lowerRegion_of_one_lt (q := (p.1, p.2 ^ 2)) hk
    (hg.one_sub_pushRoot_sq (by linarith) p), pushRoot_mem_coordDomain hg ⟨hk.le, hk'⟩ p,
    hg.pushRoot_off_segment hk hp⟩, rfl⟩

include hε0 hε in
/-- The box over the quarter turns lies below the middle level, off zero in the piece. -/
theorem boxPoint_mem {q : ℝ × ℝ} (hq : q ∈ Icc (π / 2) π ×ˢ Icc (-√3) √3) :
    (⟨0, q.2⟩ : ℂ) ∈ coordDomain ∧
      B.height ε (B.boxPoint q) ≤ Sweep.potential Sweep.saddle ∧
      (q.2 ≠ 0 → B.boxPoint q ∈ B.pieceSet 0 (lowerOff ε)) := by
  obtain ⟨φ, y⟩ := q
  obtain ⟨hφ, hy⟩ := hq
  have hs3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hv : (1 : ℂ) - (⟨0, y⟩ : ℂ) ^ 2 = ((1 + y ^ 2 : ℝ) : ℂ) :=
    Complex.ext (by simp [sq]) (by simp [sq])
  have hn : ‖(⟨0, y⟩ : ℂ)‖ ^ 2 = y ^ 2 := by rw [Complex.sq_norm, normSq_mk]; ring
  have hd : (⟨0, y⟩ : ℂ) ∈ coordDomain := mem_coordDomain_iff.2
    ⟨by rw [hv]; exact ofReal_ne_zero.2 (by positivity), by
      have hy2 : y ^ 2 ≤ 3 := by
        rw [← hs3]
        exact sq_le_sq' hy.1 hy.2
      have h2 : ‖(⟨0, y⟩ : ℂ)‖ ≤ 2 := by nlinarith only [hn, hy2, norm_nonneg (⟨0, y⟩ : ℂ)]
      linarith [norm_saddlePoint_le (⟨0, y⟩ : ℂ)]⟩
  have hexp : Real.exp (Sweep.profile ε ((⟨0, y⟩ : ℂ) ^ 2) * (Circle.exp φ : ℂ).re) ≤ 1 := by
    refine Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos (profile_le hε0.le _).1 ?_)
    rw [Circle.coe_exp, exp_ofReal_mul_I_re]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le hφ.1 (by linarith [hφ.2, Real.pi_pos])
  have hnorm : ‖(1 : ℂ) - (⟨0, y⟩ : ℂ) ^ 2‖ = 1 + y ^ 2 := by
    rw [hv, norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨hd, not_lt.1 fun hlt => ?_, fun hy0 =>
    Or.inr ⟨((Circle.exp φ, ⟨0, y⟩) : Circle × ℂ), ⟨?_, hd, Or.inl hy0⟩, rfl⟩⟩
  · have h : ‖(1 : ℂ) - (⟨0, y⟩ : ℂ) ^ 2‖ < _ :=
      (B.height_sidePoint_iff hε0 hε (p := (Circle.exp φ, ⟨0, y⟩)) hd).1.1 hlt
    rw [hnorm] at h
    nlinarith [sq_nonneg y]
  · show _ < ‖(1 : ℂ) - (⟨0, y⟩ : ℂ) ^ 2‖
    rw [hnorm]
    exact hexp.trans_lt (by nlinarith [mul_self_pos.2 hy0])

include hε0 hε in
/-- **The push below.** The family of the level is homotopic below the middle level to a family in
the piece that is onto on its group. -/
theorem exists_lowerPush
    (hPO : B.pieceSet 0 (lowerOff ε) ⊆ {y | B.height ε y < Sweep.potential Sweep.saddle}) :
    ∃ (u : C(pushFamily, {y | B.height ε y = Sweep.potential Sweep.saddle}))
      (v : C(pushFamily, (Subtype.val ⁻¹' B.pieceSet 0 (lowerOff ε) :
        Set {y | B.height ε y < Sweep.potential Sweep.saddle})))
      (F : ((ContinuousMap.inclusion (fun _ hy => le_of_eq hy) :
          C({y : M | B.height ε y = Sweep.potential Sweep.saddle},
            {y : M | B.height ε y ≤ Sweep.potential Sweep.saddle})).comp u).Homotopy
        (((ContinuousMap.inclusion (fun y (hy : B.height ε y < Sweep.potential Sweep.saddle) =>
            hy.le) : C({y : M | B.height ε y < Sweep.potential Sweep.saddle},
            {y : M | B.height ε y ≤ Sweep.potential Sweep.saddle})).restrict _).comp v)),
      IsPathConnected (Subtype.val ⁻¹' B.pieceSet 0 (lowerOff ε) :
        Set {y | B.height ε y < Sweep.potential Sweep.saddle}) ∧
      (∀ t, Surjective (FundamentalGroup.map v t)) ∧
      (∀ t, (u t : M) = B.pushPoint hg 1 t) ∧ (∀ t, ((v t).1 : M) = B.pushPoint hg 4 t) ∧
      ∀ (s : unitInterval) t, (F (s, t) : M) = B.pushPoint hg (1 + 3 * (s : ℝ)) t := by
  have hk : ∀ s : unitInterval, 1 + 3 * (s : ℝ) ∈ Icc (1 : ℝ) 4 := fun s =>
    ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
  have hside : ∀ (s : unitInterval) (p : pushFamily),
      B.height ε (B.pushPoint hg (1 + 3 * (s : ℝ)) p) ≤ Sweep.potential Sweep.saddle :=
    fun s p => by
    rcases (hk s).1.eq_or_lt with he | hlt
    · rw [← he]
      exact le_of_eq (B.height_pushPoint hε0 hε hg p)
    · exact le_of_lt (show B.height ε _ < Sweep.potential Sweep.saddle from
        hPO (B.pushPoint_mem_piece hg hlt (hk s).2 p.2))
  have hΞ : Continuous fun y : unitInterval × pushFamily =>
      B.pushPoint hg (1 + 3 * (y.1 : ℝ)) y.2 :=
    B.continuousOn_sidePoint.comp_continuous
      (Continuous.prodMk (by fun_prop) (hg.continuousOn_pushRoot.comp_continuous
        (f := fun y : unitInterval × pushFamily => ((1 + 3 * (y.1 : ℝ)), (y.2 : Circle × Circle)))
        (by fun_prop) fun y => ⟨(hk y.1).1, y.2.2⟩))
      fun y => ⟨trivial, pushRoot_mem_coordDomain hg (hk y.1) _⟩
  let u : C(pushFamily, {y | B.height ε y = Sweep.potential Sweep.saddle}) :=
    ⟨fun p => ⟨B.pushPoint hg 1 p, B.height_pushPoint hε0 hε hg p⟩, by
      refine Continuous.subtype_mk ?_ _
      simpa [Function.comp_def] using hΞ.comp (f := fun p : pushFamily => ((0 : unitInterval), p))
        (by fun_prop)⟩
  have hv4 : ∀ p : pushFamily, B.pushPoint hg 4 p ∈ B.pieceSet 0 (lowerOff ε) :=
    fun p => B.pushPoint_mem_piece hg (by norm_num) le_rfl p.2
  let v : C(pushFamily, (Subtype.val ⁻¹' B.pieceSet 0 (lowerOff ε) :
      Set {y | B.height ε y < Sweep.potential Sweep.saddle})) :=
    ⟨fun p => ⟨⟨B.pushPoint hg 4 p, hPO (hv4 p)⟩, hv4 p⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      have h := hΞ.comp (f := fun p : pushFamily => ((1 : unitInterval), p)) (by fun_prop)
      norm_num [Function.comp_def] at h
      exact h⟩
  refine ⟨u, v,
    { toFun := fun y => ⟨B.pushPoint hg (1 + 3 * (y.1 : ℝ)) y.2, hside _ _⟩
      continuous_toFun := hΞ.subtype_mk _
      map_zero_left := fun p => Subtype.ext (by simp [u, ContinuousMap.inclusion])
      map_one_left := fun p => Subtype.ext (by norm_num [v, ContinuousMap.inclusion]) },
    ?_, ?_, fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  all_goals
    obtain ⟨hP, E₀, hE₀⟩ := B.exists_homotopyEquiv_lowerPiece hε0 hε hg
    set E := E₀.trans (homeomorphPreimageVal hPO).toHomotopyEquiv
    obtain ⟨hEb, hPc⟩ := bijective_map_of_homotopyEquiv_circle E
  · exact isPathConnected_iff_pathConnectedSpace.2 hPc
  have := isPathConnected_iff_pathConnectedSpace.1 isPathConnected_pushFamily
  let Wd : C((Subtype.val ⁻¹' B.pieceSet 0 (lowerOff ε) :
      Set {y | B.height ε y < Sweep.potential Sweep.saddle}), Circle) :=
    ⟨fun y => B.bottomWinding (y.1 : M), B.continuousOn_bottomWinding.comp_continuous
      (by fun_prop) fun y => le_of_lt (show B.height ε y.1 < _ from y.1.2)⟩
  have hWE : Wd.comp E.toFun = ContinuousMap.id Circle := ContinuousMap.ext fun c => by
    show B.bottomWinding (E₀ c : M) = c
    rw [hE₀, B.openTorus_zero, B.bottomWinding_torus, Circle.exp_arg]
  have hWb : Bijective (FundamentalGroup.map Wd (E.toFun 1)) := by
    have h : Bijective (FundamentalGroup.map (Wd.comp E.toFun) 1) := by
      rw [hWE]
      exact map_homeomorph_bijective (Homeomorph.refl Circle) 1
    rw [show (FundamentalGroup.map (Wd.comp E.toFun) 1 : _ → _) =
      FundamentalGroup.map Wd (E.toFun 1) ∘ FundamentalGroup.map E.toFun 1 from funext fun g =>
        map_comp_apply Wd E.toFun 1 g] at h
    exact (Function.Bijective.of_comp_iff _ hEb).1 h
  let γ₁ : C(Circle, pushFamily) := ⟨fun c => ⟨(c, Circle.exp (π / 2)), Or.inr (by
    rw [Circle.coe_exp]; push_cast; rw [Complex.exp_pi_div_two_mul_I]; simp)⟩, by fun_prop⟩
  let γ₂ : C(Circle, pushFamily) := ⟨fun η => ⟨(1, η), Or.inl (by simp)⟩, by fun_prop⟩
  have h4 : (4 : ℝ) ∈ Icc (1 : ℝ) 4 := ⟨by norm_num, le_rfl⟩
  have hW : ∀ (φ : ℝ) (s : ℂ), s ∈ coordDomain → B.bottomWinding (B.sidePoint (Circle.exp φ, s)) =
      Circle.exp (α 0 * arg (Sweep.saddlePoint s) - β 0 * φ) := fun φ s hs => by
    rw [B.sidePoint_exp φ hs, bottomWinding, B.onPants_pants (bottomAngle_periodic α β) _ hs,
      bottomAngle]
  have ha : Circle.HasTurns (fun τ => Wd (v (γ₂ (Circle.exp (2 * π * τ))))) (α 0) := by
    set z := fun τ : ℝ => Sweep.saddlePoint (hg.pushRoot 4 (1, Circle.exp (2 * π * τ))) *
      Complex.exp ((-(2 * π * τ + π / 2) : ℝ) * Complex.I) with hz
    have hzc : Continuous z := by
      refine Continuous.mul ?_ (by fun_prop)
      unfold Sweep.saddlePoint
      exact continuous_const.add (continuous_const.mul (hg.continuousOn_pushRoot.comp_continuous
        (f := fun τ : ℝ => ((4 : ℝ), ((1 : Circle), Circle.exp (2 * π * τ)))) (by fun_prop)
        fun τ => ⟨by norm_num, Or.inl (by simp)⟩))
    refine ⟨⟨fun τ => α 0 * (2 * π * τ + π / 2 + arg (z τ)), ?_⟩, fun τ => ?_, fun τ => ?_⟩
    · exact continuous_const.mul ((by fun_prop : Continuous fun τ : ℝ => 2 * π * τ + π / 2).add
        (continuous_iff_continuousAt.2 fun τ => ContinuousAt.comp (g := Complex.arg)
          (Complex.continuousAt_arg (mem_slitPlane_iff.2 (Or.inl (hg.pushRoot_meridian _))))
          hzc.continuousAt))
    · show Circle.exp (α 0 * (2 * π * τ + π / 2 + arg (z τ))) =
        B.bottomWinding (B.sidePoint (1, hg.pushRoot 4 (1, Circle.exp (2 * π * τ))))
      set s := hg.pushRoot 4 (1, Circle.exp (2 * π * τ)) with hs
      rw [← Circle.exp_zero, hW 0 s (pushRoot_mem_coordDomain hg h4 _), mul_zero, sub_zero,
        exp_int_mul, exp_int_mul]
      congr 1
      have hne : Sweep.saddlePoint s ≠ 0 := fun h => by
        have := hg.pushRoot_meridian (2 * π * τ)
        rw [← hs, h] at this
        simp at this
      simp only [hz, ← hs]
      rw [Circle.exp_add, exp_arg_mul hne (Complex.exp_ne_zero _),
        show Complex.exp ((-(2 * π * τ + π / 2) : ℝ) * Complex.I) =
          ((1 : ℝ) : ℂ) * Complex.exp ((-(2 * π * τ + π / 2) : ℝ) * Complex.I) by simp,
        exp_arg_of_pos one_pos, mul_left_comm, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero,
        mul_one]
    · have h2 : z (τ + 1) = z τ := by
        simp only [hz]
        rw [show 2 * π * (τ + 1) = 2 * π * τ + 2 * π by ring, Circle.exp_add,
          Circle.exp_two_pi, mul_one]
        congr 1
        refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-1, ?_⟩
        push_cast
        ring
      simp only [ContinuousMap.coe_mk, h2]
      ring
  have hb : Circle.HasTurns (fun τ => Wd (v (γ₁ (Circle.exp (2 * π * τ))))) (-β 0) := by
    refine ⟨⟨fun τ => α 0 * π - β 0 * (2 * π * τ), by fun_prop⟩, fun τ => ?_, fun τ => ?_⟩
    · show Circle.exp (α 0 * π - β 0 * (2 * π * τ)) = B.bottomWinding (B.sidePoint
        (Circle.exp (2 * π * τ), hg.pushRoot 4 (Circle.exp (2 * π * τ), Circle.exp (π / 2))))
      rw [hW _ _ (pushRoot_mem_coordDomain hg h4 _)]
      obtain ⟨him, hre⟩ := hg.pushRoot_longitude (Circle.exp (2 * π * τ))
      congr 3
      refine (arg_eq_pi_iff.2 ⟨?_, ?_⟩).symm
      · simp [Sweep.saddlePoint, Sweep.saddle]
        linarith
      · simp [Sweep.saddlePoint, Sweep.saddle, him]
    · simp only [ContinuousMap.coe_mk]
      push_cast
      ring
  exact surjective_map_of_turns hWb v
    (show IsCoprime (α 0) (-β 0) from ⟨b 0, a 0, by linear_combination B.det 0⟩) ha hb

namespace IsSweep

variable [T2Space M] [CompactSpace M] {B}

/-- **Loops of the middle level below.** The group of the middle level is onto the group of the
closed side below it. -/
theorem surjective_map_middle_lower (hB : B.IsSweep ε) (hε : ε ≤ 1 / 1000)
    (hg : IsSaddleProfile (Sweep.profile ε)) :
    ∀ x, Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (fun _ hy => le_of_eq hy) :
        C({y : M | B.height ε y = Sweep.potential Sweep.saddle},
          {y : M | B.height ε y ≤ Sweep.potential Sweep.saddle})) x) := by
  have hε0 := hB.pos
  have hIoo : Sweep.potential Sweep.saddle ∈
      Ioo (Sweep.lowSaddle ε) (Sweep.highSaddle ε) := by
    constructor <;> simp only [Sweep.lowSaddle, Sweep.highSaddle] <;> linarith
  obtain ⟨hP, -⟩ := B.exists_homotopyEquiv_lowerPiece hε0 hε hg
  obtain ⟨hPO, Φ, hΦ, hΦe, hcut⟩ := B.exists_lowerCollar hε0 hε
  set Uo : Set {y : M | B.height ε y < Sweep.potential Sweep.saddle} :=
    Subtype.val ⁻¹' B.pieceSet 0 (lowerOff ε)
  obtain ⟨u, v, F, hUc, hsurj, hu, hv, hF⟩ := B.exists_lowerPush hε0 hε hg hPO
  obtain ⟨δ, Θ, hΘ, -⟩ := hB.exists_isBandFlow (t := Sweep.potential Sweep.saddle)
    (by constructor <;> linarith [Sweep.potential_saddle_mem.1, Sweep.potential_saddle_mem.2])
    hIoo.1.ne' hIoo.2.ne
  have := simplyConnectedSpace_lowerDisc hε0
  have := isPathConnected_iff_pathConnectedSpace.1 isPathConnected_pushFamily
  have hc₀ : ((Circle.exp (π / 2) : Circle) : ℂ).re = 0 := by
    rw [Circle.coe_exp, exp_ofReal_mul_I_re, Real.cos_pi_div_two]
  let tp : pushFamily := ⟨(Circle.exp (π / 2), 1), Or.inl hc₀.ge⟩
  let tm : pushFamily := ⟨(Circle.exp (π / 2), Circle.exp π), Or.inl hc₀.ge⟩
  have hpi : ((Circle.exp π : Circle) : ℂ) = ((-1 : ℝ) : ℂ) := by
    rw [Circle.coe_exp, Complex.exp_pi_mul_I]; simp
  have hσp : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have hσm : (-1 : ℝ) ^ 2 = 1 := by norm_num
  have hcp : ∀ k, 1 ≤ k → B.pushPoint hg k tp = B.boxPoint (π / 2, 1 * √(k - 1)) :=
    fun k hk => B.pushPoint_corner hg hk hσp (η := 1) (by simp)
  have hcm : ∀ k, 1 ≤ k → B.pushPoint hg k tm = B.boxPoint (π / 2, -1 * √(k - 1)) :=
    fun k hk => B.pushPoint_corner hg hk hσm hpi
  have hd : u tm = u tp := Subtype.ext (by
    rw [hu, hu, hcp 1 le_rfl, hcm 1 le_rfl]
    simp)
  -- the box
  set K : Set (ℝ × ℝ) := Icc (π / 2) π ×ˢ Icc (-√3) √3 with hK
  have hs3 : 1 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have : ContractibleSpace K := ((convex_Icc _ _).prod (convex_Icc _ _)).contractibleSpace
    ⟨(π, 0), ⟨by linarith [Real.pi_pos], le_rfl⟩, by linarith, by linarith⟩
  let Z : C(K, {y : M | B.height ε y ≤ Sweep.potential Sweep.saddle}) :=
    ⟨fun q => ⟨B.boxPoint q, (B.boxPoint_mem hε0 hε q.2).2.1⟩,
      (B.continuousOn_sidePoint.comp_continuous
      (f := fun q : K => ((Circle.exp (q : ℝ × ℝ).1, (⟨0, (q : ℝ × ℝ).2⟩ : ℂ)) : Circle × ℂ))
      ((Circle.exp.continuous.comp (by fun_prop)).prodMk
        (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk (by fun_prop))))
      fun q => ⟨trivial, (B.boxPoint_mem hε0 hε q.2).1⟩).subtype_mk _⟩
  set h₁ : ℝ := 1 / 50 * (2 / π) * Real.arctan 1 with hh₁
  have hh₁v : h₁ = 1 / 100 := by
    rw [hh₁, Real.arctan_one]; field_simp; norm_num
  have hKp : ∀ (σ : ℝ), σ ^ 2 = 1 → ∀ s : unitInterval,
      ((1 - (s : ℝ)) * (π / 2) + s * π, (1 - (s : ℝ)) * (σ * √3) + s * (σ * h₁)) ∈ K ∧
        (1 - (s : ℝ)) * (σ * √3) + s * (σ * h₁) ≠ 0 := by
    intro σ hσ s
    have h1 := s.2.1
    have h2 := s.2.2
    have hpos : 0 < (1 - (s : ℝ)) * √3 + s * h₁ := by
      rw [hh₁v]
      rcases h1.eq_or_lt with e | e
      · rw [← e]; linarith
      · nlinarith [mul_nonneg (sub_nonneg.2 h2) (Real.sqrt_nonneg 3)]
    refine ⟨⟨⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩, ?_⟩, ?_⟩
    · rcases sq_eq_one_iff.1 hσ with rfl | rfl <;>
        exact ⟨by rw [hh₁v]; nlinarith, by rw [hh₁v]; nlinarith⟩
    · intro h
      rcases sq_eq_one_iff.1 hσ with rfl | rfl <;> linarith
  let line : ∀ (σ : ℝ) (hσ : σ ^ 2 = 1), Path (X := K)
      ⟨(π / 2, σ * √3), by simpa using (hKp σ hσ 0).1⟩
      ⟨(π, σ * h₁), by simpa using (hKp σ hσ 1).1⟩ := fun σ hσ =>
    { toFun := fun s => ⟨_, (hKp σ hσ s).1⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) }
  have hKv : ∀ s : unitInterval,
      ((π : ℝ), 1 / 50 * (2 / π) * Real.arctan (linePath 1 (-1) s)) ∈ K := by
    intro s
    have h1 : |Real.arctan (linePath 1 (-1) s)| ≤ π / 2 :=
      abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
    have h2 : |1 / 50 * (2 / π) * Real.arctan (linePath 1 (-1) s)| ≤ 1 / 50 := by
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 50 * (2 / π) by positivity)]
      calc 1 / 50 * (2 / π) * |Real.arctan (linePath 1 (-1) s)| ≤ 1 / 50 * (2 / π) * (π / 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 1 / 50 := by field_simp
    exact ⟨⟨by linarith [Real.pi_pos], le_rfl⟩, abs_le.1 (h2.trans (by linarith))⟩
  have hKt : ∀ (σ : ℝ), σ ^ 2 = 1 → ∀ s : unitInterval, (π / 2, σ * √(3 * (s : ℝ))) ∈ K := by
    intro σ hσ s
    have h1 : √(3 * (s : ℝ)) ≤ √3 := Real.sqrt_le_sqrt (by linarith [s.2.2])
    have h2 := Real.sqrt_nonneg (3 * (s : ℝ))
    refine ⟨⟨le_rfl, by linarith [Real.pi_pos]⟩, ?_⟩
    rcases sq_eq_one_iff.1 hσ with rfl | rfl <;> constructor <;> linarith
  let k0 : K := ⟨(π / 2, 0), ⟨le_rfl, by linarith [Real.pi_pos]⟩, by linarith, by linarith⟩
  let up : ∀ (σ : ℝ) (hσ : σ ^ 2 = 1),
      Path k0 ⟨(π / 2, σ * √3), by simpa using (hKp σ hσ 0).1⟩ := fun σ hσ =>
    { toFun := fun s => ⟨_, hKt σ hσ s⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp [k0])
      target' := Subtype.ext (by simp) }
  let lv : Path (X := K) ⟨(π, 1 * h₁), by simpa using (hKp 1 hσp 1).1⟩
      ⟨(π, -1 * h₁), by simpa using (hKp (-1) hσm 1).1⟩ :=
    { toFun := fun s => ⟨_, hKv s⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp [hh₁])
      target' := Subtype.ext (by simp [hh₁, Real.arctan_neg]) }
  let b₀ : ↥(lowerDisc ε) :=
    ⟨(0, 0), ⟨by linarith [Real.pi_pos], Real.pi_pos⟩, by simpa using hε0⟩
  have hΦb : ∀ r : ℝ, (Φ (b₀, r) : M) =
      B.boxPoint (π, 1 / 50 * (2 / π) * Real.arctan r) := fun r => by
    rw [hΦe]
    simp [lowerCollar, b₀, boxPoint]
  let ip : C(↥(lowerDisc ε), Uo) :=
    ⟨fun q => ⟨Φ (q, 1), (apply_mem_iff_of_cut hΦ hcut _).2 (one_ne_zero (α := ℝ))⟩,
      (hΦ.continuous.comp (by fun_prop)).subtype_mk _⟩
  let im : C(↥(lowerDisc ε), Uo) :=
    ⟨fun q => ⟨Φ (q, -1), (apply_mem_iff_of_cut hΦ hcut _).2
      (show (-1 : ℝ) ≠ 0 by norm_num)⟩, (hΦ.continuous.comp (by fun_prop)).subtype_mk _⟩
  have hmemU : ∀ (σ : ℝ) (hσ : σ ^ 2 = 1) (s : unitInterval),
      B.boxPoint (line σ hσ s : ℝ × ℝ) ∈ B.pieceSet 0 (lowerOff ε) := fun σ hσ s =>
    (B.boxPoint_mem hε0 hε (hKp σ hσ s).1).2.2 (hKp σ hσ s).2
  let bank : ∀ (σ : ℝ), σ ^ 2 = 1 → C(unitInterval, Uo) := fun σ hσ =>
    ⟨fun s => ⟨⟨_, hPO (hmemU σ hσ s)⟩, hmemU σ hσ s⟩,
      Continuous.subtype_mk (Continuous.subtype_mk (continuous_subtype_val.comp
        (Z.continuous.comp (line σ hσ).continuous)) _) _⟩
  let p : Path (v tp) (ip b₀) :=
    { toContinuousMap := bank 1 hσp
      source' := Subtype.ext (Subtype.ext (by
        rw [hv, hcp 4 (by norm_num)]
        show B.boxPoint (line 1 hσp 0 : ℝ × ℝ) = _
        rw [Path.source]
        norm_num))
      target' := Subtype.ext (Subtype.ext (by
        show B.boxPoint (line 1 hσp 1 : ℝ × ℝ) = (Φ (b₀, 1) : M)
        rw [Path.target, hΦb]
        exact congrArg B.boxPoint (Prod.ext rfl (one_mul _)))) }
  let m : Path (v tm) (im b₀) :=
    { toContinuousMap := bank (-1) hσm
      source' := Subtype.ext (Subtype.ext (by
        rw [hv, hcm 4 (by norm_num)]
        show B.boxPoint (line (-1) hσm 0 : ℝ × ℝ) = _
        rw [Path.source]
        norm_num))
      target' := Subtype.ext (Subtype.ext (by
        show B.boxPoint (line (-1) hσm 1 : ℝ × ℝ) = (Φ (b₀, -1) : M)
        rw [Path.target, hΦb]
        exact congrArg B.boxPoint (Prod.ext rfl (by
          show -1 * h₁ = _
          rw [Real.arctan_neg, hh₁]; ring)))) }
  have hFp : ∀ s, ((F.evalAt tp) s : M) = B.boxPoint (up 1 hσp s : ℝ × ℝ) := fun s => by
    show (F (s, tp) : M) = _
    rw [hF, hcp _ (by linarith [s.2.1]), add_sub_cancel_left]
    rfl
  have hFm : ∀ s, ((F.evalAt tm) s : M) = B.boxPoint (up (-1) hσm s : ℝ × ℝ) := fun s => by
    show (F (s, tm) : M) = _
    rw [hF, hcm _ (by linarith [s.2.1]), add_sub_cancel_left]
    rfl
  have hd' : Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (fun _ hy => le_of_eq hy) :
        C({y : M | B.height ε y = Sweep.potential Sweep.saddle},
          {y : M | B.height ε y ≤ Sweep.potential Sweep.saddle})) (u tp)) := by
    refine surjective_map_of_banks hΦ (hP.preimage continuous_subtype_val) hUc hcut _ _ u v F
      (PathConnectedSpace.somePath tp tm) hd
      (bijective_map_lt_le hΘ (B.contMDiff_height ε).continuous _) (hsurj tp) ip im
      (fun _ => rfl) (fun _ => rfl) p m ?_
    exact homotopic_of_box Z (line 1 hσp) lv (line (-1) hσm) (up 1 hσp) (up (-1) hσm)
      (fun _ => Subtype.ext rfl) (fun s => Subtype.ext (hΦb _)) (fun _ => Subtype.ext rfl)
      (fun s => Subtype.ext (hFp s)) fun s => Subtype.ext (hFm s)
  intro x g
  have := isPathConnected_iff_pathConnectedSpace.1
    (hB.isPathConnected_level_between hε hg hIoo)
  let r : Path (u tp) x := PathConnectedSpace.somePath _ _
  obtain ⟨g, rfl⟩ := (fundamentalGroupMulEquivOfPath (r.map (ContinuousMap.inclusion
      (fun _ hy => le_of_eq hy) :
        C({y : M | B.height ε y = Sweep.potential Sweep.saddle},
          {y : M | B.height ε y ≤ Sweep.potential Sweep.saddle})).continuous)).surjective g
  obtain ⟨q, rfl⟩ := hd' g
  exact ⟨fundamentalGroupMulEquivOfPath r q, map_fundamentalGroupMulEquivOfPath _ r q⟩

end IsSweep

end SeifertBlocks

end Manifold3
