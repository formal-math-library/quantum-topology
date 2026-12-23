/-
The middle level carries the group of the side above it.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Model.Windings
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.ClosedSide
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.Levels
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.SideMaps
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.SideTransport
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.SurfaceConnected
import Canon.Lemmas.Manifold3.SeifertIsotopy.Height.UpperSide

/-!
# The middle level and the side above it

Over the cross of the torus where `re c ≤ 0` or `re ζ ≤ 0` each sheet of the middle level is pushed
into its piece above, and there two of its loops turn `α` and `β` times about the core. The two
sheets meet at the point `(I, 0)`, which is joined to both pieces in a rectangle above the level
that passes through the band between them. So the group of the level maps onto that of the side.

## Main results

* `Manifold3.SeifertBlocks.IsSweep.surjective_map_middle_upper`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology Complex FundamentalGroup
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- Where the cross of the torus above lies. -/
def upperCross : Set (Circle × Circle) :=
  {q | (q.1 : ℂ).re ≤ 0 ∨ (q.2 : ℂ).re ≤ 0}

/-- The left half of the circle is path connected. -/
theorem isPathConnected_leftHalfCircle : IsPathConnected {c : Circle | (c : ℂ).re ≤ 0} := by
  have h : {c : Circle | (c : ℂ).re ≤ 0} = Circle.exp '' Icc (π / 2) (π + π / 2) := by
    ext c
    constructor
    · intro hc
      have harg := Complex.abs_arg_le_pi_div_two_iff.2 (show 0 ≤ (-(c : ℂ)).re by simpa using hc)
      obtain ⟨h1, h2⟩ := abs_le.1 harg
      refine ⟨arg (-(c : ℂ)) + π, ⟨by linarith, by linarith⟩, Circle.ext ?_⟩
      rw [Circle.coe_exp, ofReal_add, add_mul, exp_add, exp_pi_mul_I, mul_neg_one]
      conv_rhs => rw [← neg_neg (c : ℂ), ← norm_mul_exp_arg_mul_I (-(c : ℂ)), norm_neg,
        Circle.norm_coe, ofReal_one, one_mul]
    · rintro ⟨θ, hθ, rfl⟩
      show (Circle.exp θ : ℂ).re ≤ 0
      rw [Circle.coe_exp, exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le hθ.1 hθ.2
  rw [h]
  exact ((convex_Icc _ _).isPathConnected ⟨π / 2, le_rfl, by linarith [Real.pi_pos]⟩).image
    Circle.exp.continuous

theorem isPathConnected_upperCross : IsPathConnected upperCross := by
  have h : upperCross = {c : Circle | (c : ℂ).re ≤ 0} ×ˢ (univ : Set Circle) ∪
      (univ : Set Circle) ×ˢ {c : Circle | (c : ℂ).re ≤ 0} := by
    ext q
    simp [upperCross]
  rw [h]
  refine (isPathConnected_leftHalfCircle.prod isPathConnected_univ).union
    (isPathConnected_univ.prod isPathConnected_leftHalfCircle) ⟨(Circle.exp π, Circle.exp π), ?_⟩
  simp [Circle.coe_exp, Complex.exp_pi_mul_I]

/-- The rectangle at `(I, 0)`, in the angle and the real coordinate. -/
def upperRect : Set (ℝ × ℝ) :=
  Icc 0 (π / 2) ×ˢ Icc (-(1 / 10)) (1 / 10)

theorem convex_upperRect : Convex ℝ upperRect :=
  (convex_Icc _ _).prod (convex_Icc _ _)

/-- The point of the rectangle over the point `(I, 0)` of the level. -/
def rectBase : upperRect :=
  ⟨(π / 2, 0), ⟨by positivity, le_rfl⟩, by norm_num⟩

/-- The points of the rectangle in the band. -/
def rectEnd (σ : Icc (-1 : ℝ) 1) : upperRect :=
  ⟨(0, (σ : ℝ) / 100), ⟨le_rfl, by positivity⟩, by linarith [σ.2.1], by linarith [σ.2.2]⟩

/-- The segment between two points of the rectangle. -/
def rectSeg (p q : upperRect) : Path p q where
  toFun s := ⟨(1 - (s : ℝ)) • (p : ℝ × ℝ) + (s : ℝ) • (q : ℝ × ℝ),
    convex_upperRect p.2 q.2 (sub_nonneg.2 s.2.2) s.2.1 (by ring)⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

theorem halfPower_ofReal {r : ℝ} (hr : 0 ≤ r) : halfPower (r : ℂ) = (√r : ℝ) := by
  rw [Real.sqrt_eq_rpow, ofReal_cpow hr]
  simp [halfPower]

namespace IsSaddleProfile

variable {g : ℂ → ℝ} (hg : IsSaddleProfile g)
include hg

/-- The sheet of sign `σ`, pushed to the multiple `k`. -/
def upperPush (σ k : ℝ) (q : Circle × Circle) : Circle × ℂ :=
  (q.1, (σ : ℂ) * halfPower (1 - (k : ℂ) * hg.torusValue q))

theorem one_sub_upperPush_sq {σ : ℝ} (hσ : σ * σ = 1) (k : ℝ) (q : Circle × Circle) :
    1 - (hg.upperPush σ k q).2 ^ 2 = (k : ℂ) * hg.torusValue q := by
  rw [upperPush, mul_pow, halfPower_sq, sq, ← ofReal_mul, hσ, ofReal_one, one_mul, sub_sub_cancel]

theorem re_one_sub_torusValue {k : ℝ} (hk : k ∈ Icc (0 : ℝ) 1) {q : Circle × Circle}
    (hq : q ∈ upperCross) :
    0 ≤ (1 - (k : ℂ) * hg.torusValue q).re ∧
      (k < 1 → 0 < (1 - (k : ℂ) * hg.torusValue q).re) := by
  rw [hg.torusValue_eq]
  simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, mul_im, add_zero]
  have hR := hg.torusRadius_pos q
  have hre := abs_le.1 ((abs_re_le_norm (q.2 : ℂ)).trans (le_of_eq (Circle.norm_coe q.2)))
  rcases hq with h | h
  · have hR1 := hg.torusRadius_le_one h
    have : k * hg.torusRadius q ≤ k := mul_le_of_le_one_right hk.1 hR1
    constructor
    · nlinarith [mul_nonneg hk.1 hR.le, hk.2]
    · intro hk1
      nlinarith [mul_nonneg hk.1 hR.le]
  · constructor
    · nlinarith [mul_nonneg hk.1 hR.le]
    · intro _
      nlinarith [mul_nonneg hk.1 hR.le]

theorem continuousOn_upperPush (σ : ℝ) :
    ContinuousOn (fun y : ℝ × (Circle × Circle) => hg.upperPush σ y.1 y.2)
      (Icc 0 1 ×ˢ upperCross) := by
  rintro ⟨k, q⟩ ⟨hk, hq⟩
  refine (continuous_fst.comp continuous_snd).continuousAt.prodMk
    (continuousAt_const.mul ?_) |>.continuousWithinAt
  exact ContinuousAt.comp (g := halfPower)
    (f := fun y : ℝ × (Circle × Circle) => 1 - (y.1 : ℂ) * hg.torusValue y.2)
    (continuousAt_halfPower_of_re_nonneg (hg.re_one_sub_torusValue hk hq).1)
    (continuousAt_const.sub ((continuous_ofReal.comp continuous_fst).mul
      (hg.continuous_torusValue.comp continuous_snd)).continuousAt)

end IsSaddleProfile

end Manifold3.SeifertIsotopy

namespace Manifold3.SeifertBlocks

open SeifertIsotopy

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 1000)
  (hg : IsSaddleProfile (Sweep.profile ε))

theorem sidePoint_eq_middlePoint (c : Circle) (s : ℂ) :
    B.sidePoint (c, s) = B.middlePoint (arg (c : ℂ) / (2 * π)) s := by
  rw [sidePoint, middlePoint, mul_div_cancel₀ _ (by positivity)]

include hg in
theorem upperPush_mem_coordDomain {σ k : ℝ} (hσ : σ * σ = 1) (hk : k ∈ Ioc (0 : ℝ) 1)
    (q : Circle × Circle) : (hg.upperPush σ k q).2 ∈ coordDomain := by
  have hsq := hg.one_sub_upperPush_sq hσ k q
  refine mem_coordDomain_iff.2 ⟨?_, ?_⟩
  · rw [hsq]
    exact mul_ne_zero (ofReal_ne_zero.2 hk.1.ne') (hg.torusValue_ne_zero q)
  · have h1 : ‖1 - (hg.upperPush σ k q).2 ^ 2‖ ≤ 2 := by
      rw [hsq, norm_mul, norm_real, Real.norm_of_nonneg hk.1.le, hg.norm_torusValue]
      nlinarith [hg.torusRadius_le_two q, hg.torusRadius_pos q, hk.2]
    have h2 := norm_sub_le (1 : ℂ) (1 - (hg.upperPush σ k q).2 ^ 2)
    rw [sub_sub_cancel, norm_one, norm_pow] at h2
    nlinarith [norm_saddlePoint_le (hg.upperPush σ k q).2, norm_nonneg (hg.upperPush σ k q).2]

include hg in
theorem upperPush_mem_upperHalf {σ k : ℝ} (hσ : σ * σ = 1) (hk : k ∈ Ioo (0 : ℝ) 1)
    {q : Circle × Circle} (hq : q ∈ upperCross) : hg.upperPush σ k q ∈ upperHalf ε σ := by
  refine ⟨hg.mem_upperRegion_of_lt_one hk.1 hk.2 (hg.one_sub_upperPush_sq hσ k q),
    upperPush_mem_coordDomain hg hσ ⟨hk.1, hk.2.le⟩ q, ?_⟩
  have hre := halfPower_re_pos (mem_slitPlane_iff.2
    (Or.inl ((hg.re_one_sub_torusValue ⟨hk.1.le, hk.2.le⟩ hq).2 hk.2)))
  show 0 < σ * ((σ : ℂ) * _).re
  rw [re_ofReal_mul, ← mul_assoc, hσ, one_mul]
  exact hre

include hε hε' in
/-- A point of the coordinates that is not below lies above or on the middle level. -/
theorem le_height_sidePoint {p : Circle × ℂ} (hp : p.2 ∈ coordDomain)
    (h : p ∉ lowerRegion (Sweep.profile ε)) :
    Sweep.potential Sweep.saddle ≤ B.height ε (B.sidePoint p) :=
  not_lt.1 fun hlt => h ((B.height_sidePoint_iff hε hε' hp).2.1 hlt)

include hε hε' in
/-- A point of the saddle surface lies on the middle level. -/
theorem height_sidePoint_eq {p : Circle × ℂ} (hp : p.2 ∈ coordDomain)
    (h : p ∈ saddleSurface (Sweep.profile ε)) :
    B.height ε (B.sidePoint p) = Sweep.potential Sweep.saddle := by
  refine le_antisymm (not_lt.1 fun hlt => ?_) (B.le_height_sidePoint hε hε' hp fun hl => ?_)
  · exact ((B.height_sidePoint_iff hε hε' hp).1.1 hlt).ne h
  · exact hl.ne (Eq.symm h)

include hε hε' hg in
/-- In the middle of the pants the winding of a part is read from both angles. -/
theorem partWinding_upperPush (i : Fin 3) {σ k : ℝ} (hσ : σ * σ = 1) (hk : k ∈ Icc (9 / 10 : ℝ) 1)
    (q : Circle × Circle) :
    B.partWinding i (B.sidePoint (hg.upperPush σ k q)) =
      q.2 ^ α i * Circle.exp (β i * (2 * π * fibreStep (arg (q.1 : ℂ) / (2 * π)))) := by
  set s := (hg.upperPush σ k q).2 with hs
  set z := Sweep.saddlePoint s with hz
  have hsq : 1 - s ^ 2 = ((k * hg.torusRadius q : ℝ) : ℂ) *
      Complex.exp ((arg (q.2 : ℂ) : ℝ) * I) := by
    rw [hs, hg.one_sub_upperPush_sq hσ, hg.torusValue_eq, ofReal_mul, mul_assoc, ← Circle.coe_exp,
      Circle.exp_arg]
  have hd : s ∈ coordDomain := upperPush_mem_coordDomain hg hσ ⟨by linarith [hk.1], hk.2⟩ q
  have hR : 8 / 10 ≤ k * hg.torusRadius q := by
    have h1 : 999 / 1000 ≤ hg.torusRadius q := by
      have h2 := (hg.radius_spec q.1 (arg (q.2 : ℂ))).2
      have h3 := abs_le.1 ((abs_re_le_norm (q.1 : ℂ)).trans (le_of_eq (Circle.norm_coe q.1)))
      have h4 := profile_le (ε := ε) hε.le
        (1 - Complex.exp ((hg.radius q.1 (arg (q.2 : ℂ)) : ℂ) + (arg (q.2 : ℂ) : ℝ) * I))
      have h5 : -ε ≤ hg.radius q.1 (arg (q.2 : ℂ)) := by
        rw [h2]
        nlinarith [h4.1, h4.2]
      exact le_trans (by linarith) (Real.add_one_le_exp (hg.radius q.1 (arg (q.2 : ℂ))))
    nlinarith [hk.1]
  have hprod : nearCoord i z * farCoord i z = ((9 / 64 : ℝ) : ℂ) * (1 - s ^ 2) := by
    rw [← saddlePoint_mul, ← hz]
    unfold nearCoord farCoord
    split_ifs <;> ring
  have hnorm : ‖nearCoord i z‖ * ‖farCoord i z‖ = 9 / 64 * (k * hg.torusRadius q) := by
    rw [← norm_mul, hprod, hsq, norm_mul, norm_real, norm_mul, norm_real,
      norm_exp_ofReal_mul_I, mul_one, Real.norm_of_nonneg (by norm_num),
      Real.norm_of_nonneg (by linarith)]
  have hfar : ‖farCoord i z‖ ≤ ‖nearCoord i z‖ + 3 / 4 := by
    have h1 : farCoord i z = Sweep.hole - nearCoord i z := by
      unfold nearCoord farCoord
      split_ifs <;> ring
    have h2 := norm_sub_le Sweep.hole (nearCoord i z)
    rw [Sweep.norm_hole] at h2
    rw [h1]
    linarith
  have h8 : 1 / 8 ≤ ‖nearCoord i z‖ := by
    by_contra hlt
    rw [not_le] at hlt
    nlinarith [norm_nonneg (nearCoord i z), norm_nonneg (farCoord i z)]
  have hfar0 : farCoord i z ≠ 0 := fun h => by
    rw [h, norm_zero, mul_zero] at hnorm
    linarith
  show B.partWinding i (B.pants (arg (q.1 : ℂ), z)) = _
  rw [partWinding, B.onPants_pants (partAngle_periodic α β i) _ hd, partAngle_middle h8 hfar0,
    hz, saddlePoint_mul, hsq, ← mul_assoc, ← ofReal_mul,
    exp_arg_of_pos (by nlinarith), Circle.exp_arg]

/-- The piece about the core `i` lies in the part of the top side at it. -/
theorem upperPiece_subset_topPart (hε : 0 < ε) (hε' : ε ≤ 1 / 1000) {i : Fin 3} {σ : ℝ}
    (hiσ : i = 1 ∧ σ = -1 ∨ i = 2 ∧ σ = 1) :
    B.pieceSet i (upperHalf ε σ) ⊆ B.topPart ε i := by
  rintro _ (⟨c, rfl⟩ | ⟨⟨c, s⟩, ⟨hu, hd, hs⟩, rfl⟩)
  · have h := B.height_core_side ε i c
    have hc := B.core_mem_end_iff i (arg (c : ℂ))
    rw [← B.openTorus_zero] at hc
    rcases hiσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨(show Sweep.potential Sweep.saddle < _ by simpa using h).le,
        fun e => absurd (hc.2.1 e) (by decide)⟩
    · exact ⟨(show Sweep.potential Sweep.saddle < _ by simpa using h).le,
        fun e => absurd (hc.1.1 e) (by decide)⟩
  · have h := ((B.height_sidePoint_iff hε hε' hd).1.2 hu).le
    rw [B.sidePoint_eq_middlePoint] at h ⊢
    rcases hiσ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h, fun e => by
        have := (B.mem_end_iff hd).2.1 e
        simp only at hs
        linarith⟩
    · exact ⟨h, fun e => by
        have := (B.mem_end_iff hd).1.1 e
        simp only at hs
        linarith⟩

include hε hε' hg in
/-- **A pushed sheet fills the group of its piece.** -/
theorem surjective_map_upperPush {i : Fin 3} {σ : ℝ} (hiσ : i = 1 ∧ σ = -1 ∨ i = 2 ∧ σ = 1)
    {k : ℝ} (hk : k ∈ Icc (9 / 10 : ℝ) 1) (v : C(upperCross, B.pieceSet i (upperHalf ε σ)))
    (hv : ∀ q, (v q : M) = B.sidePoint (hg.upperPush σ k q)) (t : upperCross) :
    Surjective (FundamentalGroup.map v t) := by
  have hσ : σ * σ = 1 := by rcases hiσ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have hi0 : i ≠ 0 := by rcases hiσ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  obtain ⟨-, E, hE⟩ := B.exists_homotopyEquiv_upperPiece hε hε' hg hiσ
  obtain ⟨hEb, hPc⟩ := bijective_map_of_homotopyEquiv_circle E
  have := isPathConnected_iff_pathConnectedSpace.1 isPathConnected_upperCross
  let W : C(B.pieceSet i (upperHalf ε σ), Circle) := ⟨fun x => B.partWinding i x,
    ((B.continuousOn_partWinding hi0).mono
      (B.upperPiece_subset_topPart hε hε' hiσ)).comp_continuous continuous_subtype_val fun x => x.2⟩
  let φ : Circle ≃ₜ Circle :=
    (Homeomorph.inv Circle).trans (Homeomorph.mulLeft (Circle.exp (if i = 1 then 0 else α i * π)))
  have hWE : W.comp E.toFun = (φ : C(Circle, Circle)) := by
    refine ContinuousMap.ext fun c => ?_
    show B.partWinding i (E c : M) = Circle.exp _ * c⁻¹
    rw [hE, B.openTorus_zero, B.partWinding_torus hi0 _ (by norm_num), sub_eq_add_neg,
      Circle.exp_add, Circle.exp_neg, Circle.exp_arg]
  have hW : Bijective (FundamentalGroup.map W (E.toFun 1)) := by
    have h : Bijective (FundamentalGroup.map (W.comp E.toFun) 1) := by
      rw [hWE]
      exact map_homeomorph_bijective φ 1
    rw [show (FundamentalGroup.map (W.comp E.toFun) 1 : _ → _) =
      FundamentalGroup.map W (E.toFun 1) ∘ FundamentalGroup.map E.toFun 1 from
        funext fun p => map_comp_apply _ _ _ p] at h
    exact (Bijective.of_comp_iff _ hEb).1 h
  have hmem : ∀ c : Circle, (c, Circle.exp π) ∈ upperCross ∧ (Circle.exp π, c) ∈ upperCross :=
    fun c => ⟨Or.inr (by simp [Circle.coe_exp, Complex.exp_pi_mul_I]),
      Or.inl (by simp [Circle.coe_exp, Complex.exp_pi_mul_I])⟩
  let γ : C(Circle, upperCross) := ⟨fun c => ⟨(c, Circle.exp π), (hmem c).1⟩, by fun_prop⟩
  let γ' : C(Circle, upperCross) := ⟨fun c => ⟨(Circle.exp π, c), (hmem c).2⟩, by fun_prop⟩
  have hstep : Continuous fibreStep :=
    (Blowup.continuous_collapse.comp (continuous_const.prodMk
      (continuous_id.add continuous_const))).sub continuous_const
  have hfib : ∀ τ : ℝ, ∃ n : ℤ,
      fibreStep (arg (Circle.exp (2 * π * τ) : ℂ) / (2 * π)) = fibreStep τ + n := fun τ => by
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * π * τ)))
    refine ⟨n, ?_⟩
    rw [hn, ← fibreStep_add_int]
    congr 1
    field_simp
  refine surjective_map_of_turns hW v (γ := γ) (γ' := γ') (a := β i) (b := α i)
    ⟨-a i, b i, by linear_combination B.det i⟩ ⟨⟨fun τ => α i * π + β i * (2 * π * fibreStep τ),
      continuous_const.add (continuous_const.mul (continuous_const.mul hstep))⟩, fun τ => ?_,
      fun τ => ?_⟩ ⟨⟨fun τ => α i * (2 * π * τ) +
        β i * (2 * π * fibreStep (arg (Circle.exp π : ℂ) / (2 * π))), by fun_prop⟩, fun τ => ?_,
      fun τ => ?_⟩ t
  · show _ = B.partWinding i (v (γ _) : M)
    obtain ⟨n, hn⟩ := hfib τ
    rw [hv, B.partWinding_upperPush hε hε' hg i hσ hk]
    show _ = Circle.exp π ^ α i * Circle.exp (β i *
      (2 * π * fibreStep (arg (Circle.exp (2 * π * τ) : ℂ) / (2 * π))))
    rw [hn, ← exp_int_mul, ← Circle.exp_add]
    exact Circle.exp_eq_exp.2 ⟨-(β i * n), by simp only [ContinuousMap.coe_mk]; push_cast; ring⟩
  · have h := fibreStep_add_int τ 1
    push_cast at h
    simp only [ContinuousMap.coe_mk, h]
    ring
  · show _ = B.partWinding i (v (γ' _) : M)
    rw [hv, B.partWinding_upperPush hε hε' hg i hσ hk]
    show _ = Circle.exp (2 * π * τ) ^ α i * _
    rw [← exp_int_mul, ← Circle.exp_add]
    rfl
  · simp only [ContinuousMap.coe_mk]
    ring

/-- The point of the blocks over a point of the rectangle. -/
def rectPoint (q : ℝ × ℝ) : M :=
  B.sidePoint (Circle.exp q.1, (q.2 : ℂ))

include hε hε' in
/-- A point of the rectangle is not below the middle level. -/
theorem rectPoint_mem {q : ℝ × ℝ} (hq : q ∈ upperRect) :
    ((q.2 : ℂ) ∈ coordDomain ∧ Sweep.potential Sweep.saddle ≤ B.height ε (B.rectPoint q)) ∧
      (q.2 ≠ 0 → (Circle.exp q.1, (q.2 : ℂ)) ∈ upperRegion (Sweep.profile ε)) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hq
  have hn : ‖1 - (q.2 : ℂ) ^ 2‖ = 1 - q.2 ^ 2 := by
    rw [← ofReal_pow, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg (by nlinarith)]
  have hexp : 1 ≤ Real.exp (Sweep.profile ε ((q.2 : ℂ) ^ 2) * (Circle.exp q.1 : ℂ).re) := by
    rw [Real.one_le_exp_iff, Circle.coe_exp, exp_ofReal_mul_I_re]
    exact mul_nonneg (profile_le hε.le _).1
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h2⟩)
  have hd : (q.2 : ℂ) ∈ coordDomain := by
    refine mem_coordDomain_iff.2 ⟨norm_pos_iff.1 (by rw [hn]; nlinarith), ?_⟩
    have hq1 : ‖(q.2 : ℂ)‖ ≤ 1 := by
      rw [norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    linarith [norm_saddlePoint_le (q.2 : ℂ)]
  refine ⟨⟨hd, B.le_height_sidePoint hε hε' hd fun h => ?_⟩, fun h0 => ?_⟩
  · have h' : Real.exp _ < ‖1 - (q.2 : ℂ) ^ 2‖ := h
    rw [hn] at h'
    nlinarith [sq_nonneg q.2]
  · show ‖1 - (q.2 : ℂ) ^ 2‖ < _
    rw [hn]
    nlinarith [sq_pos_of_ne_zero h0]

include hε hε' in
theorem continuousOn_rectPoint : ContinuousOn B.rectPoint upperRect :=
  B.continuousOn_sidePoint.comp (f := fun q : ℝ × ℝ => (Circle.exp q.1, (q.2 : ℂ))) (by fun_prop)
    fun _ hq => ⟨mem_univ _, (B.rectPoint_mem hε hε' hq).1.1⟩

/-- The rectangle in the closed side above. -/
def rectMap : C(upperRect, {y | Sweep.potential Sweep.saddle ≤ B.height ε y}) :=
  ⟨fun q => ⟨B.rectPoint q, (B.rectPoint_mem hε hε' q.2).1.2⟩,
    ((B.continuousOn_rectPoint hε hε').comp_continuous continuous_subtype_val
      fun q => q.2).subtype_mk _⟩

/-- The point `(I, 0)` of the middle level. -/
def middleSeamPoint : {y | B.height ε y = Sweep.potential Sweep.saddle} :=
  ⟨B.rectPoint (rectBase : ℝ × ℝ), B.height_sidePoint_eq hε hε'
    (B.rectPoint_mem hε hε' rectBase.2).1.1 (by
      simp [saddleSurface, rectBase, Circle.coe_exp])⟩

/-- The inclusion of the middle level in the closed side above. -/
abbrev levelIntoUpper (B : SeifertBlocks o α β a b) (ε : ℝ) :
    C({y | B.height ε y = Sweep.potential Sweep.saddle},
      {y | Sweep.potential Sweep.saddle ≤ B.height ε y}) :=
  ContinuousMap.inclusion fun y (hy : B.height ε y = Sweep.potential Sweep.saddle) => hy.ge

/-- The track from the point of the level to a point in the band. -/
def bandTrack (σ : Icc (-1 : ℝ) 1) : Path (levelIntoUpper B ε (B.middleSeamPoint hε hε'))
    (B.rectMap hε hε' (rectEnd σ)) :=
  (rectSeg rectBase (rectEnd σ)).map (B.rectMap hε hε').continuous

include hg in
/-- **A piece, carried back to the level**, comes from the level. -/
theorem exists_carried_upperPiece {i : Fin 3} {σ : Icc (-1 : ℝ) 1}
    (hiσ : i = 1 ∧ (σ : ℝ) = -1 ∨ i = 2 ∧ (σ : ℝ) = 1) :
    ∃ (hPX : B.pieceSet i (upperHalf ε σ) ⊆ {y | Sweep.potential Sweep.saddle ≤ B.height ε y})
      (hx : B.rectPoint (rectEnd σ : ℝ × ℝ) ∈ B.pieceSet i (upperHalf ε σ)),
      ∀ g, fundamentalGroupMulEquivOfPath (B.bandTrack hε hε' σ).symm (FundamentalGroup.map
        (ContinuousMap.inclusion hPX) ⟨_, hx⟩ g) ∈
          (FundamentalGroup.map (levelIntoUpper B ε) (B.middleSeamPoint hε hε')).range := by
  obtain ⟨σ, hσI⟩ := σ
  have hσ : σ * σ = 1 := by rcases hiσ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> norm_num
  have hin : ∀ q ∈ upperRect, 0 < σ * q.2 → B.rectPoint q ∈ B.pieceSet i (upperHalf ε σ) :=
    fun q hq h0 => Or.inr ⟨_, ⟨(B.rectPoint_mem hε hε' hq).2 fun e => by simp [e] at h0,
      (B.rectPoint_mem hε hε' hq).1.1, by simpa using h0⟩, rfl⟩
  have hPX : B.pieceSet i (upperHalf ε σ) ⊆
      {y | Sweep.potential Sweep.saddle ≤ B.height ε y} := fun y hy => by
    have h := B.upperPiece_subset_topPart hε hε' hiσ hy
    rcases hiσ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact h.1
  have hk : ∀ s : unitInterval, (1 - (s : ℝ) / 100) ∈ Ioc (0 : ℝ) 1 := fun s =>
    ⟨by linarith [s.2.2], by linarith [s.2.1]⟩
  have hsurf : ∀ t : upperCross, hg.upperPush σ 1 t ∈ saddleSurface (Sweep.profile ε) := fun t =>
    hg.mem_saddleSurface_of_eq
      ((hg.one_sub_upperPush_sq hσ 1 t).trans (by rw [ofReal_one, one_mul]))
  have hcM : Continuous fun y : unitInterval × upperCross =>
      B.sidePoint (hg.upperPush σ (1 - (y.1 : ℝ) / 100) y.2) :=
    B.continuousOn_sidePoint.comp_continuous
      ((hg.continuousOn_upperPush σ).comp_continuous (f := fun y : unitInterval × upperCross =>
        ((1 - (y.1 : ℝ) / 100), (y.2 : Circle × Circle))) (by fun_prop)
        fun y => ⟨Ioc_subset_Icc_self (hk y.1), y.2.2⟩)
      fun y => ⟨mem_univ _, upperPush_mem_coordDomain hg hσ (hk y.1) _⟩
  have hX : ∀ (s : unitInterval) (t : upperCross), B.sidePoint
      (hg.upperPush σ (1 - (s : ℝ) / 100) t) ∈
        {y | Sweep.potential Sweep.saddle ≤ B.height ε y} := by
    intro s t
    refine B.le_height_sidePoint hε hε' (upperPush_mem_coordDomain hg hσ (hk s) _) fun hl => ?_
    rcases s.2.1.eq_or_lt with h0 | h0
    · rw [← h0, zero_div, sub_zero] at hl
      exact (show Real.exp _ < ‖_‖ from hl).ne' (hsurf t)
    · exact (show Real.exp _ < ‖_‖ from hl).not_gt
        (upperPush_mem_upperHalf hg hσ ⟨(hk s).1, by linarith⟩ t.2).1
  let u : C(upperCross, {y | B.height ε y = Sweep.potential Sweep.saddle}) :=
    ⟨fun t => ⟨B.sidePoint (hg.upperPush σ 1 t), B.height_sidePoint_eq hε hε'
      (upperPush_mem_coordDomain hg hσ ⟨one_pos, le_rfl⟩ _) (hsurf t)⟩,
      ((hcM.comp (continuous_const (y := (0 : unitInterval)) |>.prodMk continuous_id)).congr
        fun t => by simp).subtype_mk _⟩
  let v : C(upperCross, B.pieceSet i (upperHalf ε σ)) :=
    ⟨fun t => ⟨B.sidePoint (hg.upperPush σ (99 / 100) t),
      Or.inr ⟨_, upperPush_mem_upperHalf hg hσ ⟨by norm_num, by norm_num⟩ t.2, rfl⟩⟩,
      ((hcM.comp (continuous_const (y := (1 : unitInterval)) |>.prodMk continuous_id)).congr
        fun t => by norm_num).subtype_mk _⟩
  let F : ((levelIntoUpper B ε).comp u).Homotopy ((ContinuousMap.inclusion hPX).comp v) :=
    { toFun := fun y => ⟨_, hX y.1 y.2⟩
      continuous_toFun := hcM.subtype_mk _
      map_zero_left := fun t => Subtype.ext (by simp [u, levelIntoUpper]; rfl)
      map_one_left := fun t => Subtype.ext (by norm_num [v]; rfl) }
  have hcI : (Circle.exp (π / 2) : ℂ).re = 0 := by
    rw [Circle.coe_exp, exp_ofReal_mul_I_re, Real.cos_pi_div_two]
  let t₀ : upperCross := ⟨(Circle.exp (π / 2), 1), Or.inl hcI.le⟩
  have hval : hg.torusValue t₀ = 1 := by
    rw [hg.torusValue_eq, le_antisymm (hg.torusRadius_le_one (q := t₀) hcI.le)
      (hg.one_le_torusRadius (q := t₀) hcI.ge)]
    simp [t₀]
  have hpush : ∀ r : ℝ, 0 ≤ r →
      hg.upperPush σ (1 - r) t₀ = (Circle.exp (π / 2), ((σ * √r : ℝ) : ℂ)) := fun r hr => by
    rw [IsSaddleProfile.upperPush, hval, mul_one, show (1 : ℂ) - ((1 - r : ℝ) : ℂ) = (r : ℂ) by
      push_cast; ring, halfPower_ofReal hr, ← ofReal_mul]
  have hd : u t₀ = B.middleSeamPoint hε hε' := Subtype.ext (congrArg B.sidePoint (by
    have h := hpush 0 le_rfl
    rw [sub_zero] at h
    simpa [rectBase] using h))
  have hmem := mulEquivOfPath_symm_map_mem_range F hd
    (B.surjective_map_upperPush hε hε' hg hiσ (k := 99 / 100) ⟨by norm_num, by norm_num⟩ v
      (fun t => rfl) t₀)
  have hx : B.rectPoint (rectEnd ⟨σ, hσI⟩ : ℝ × ℝ) ∈ B.pieceSet i (upperHalf ε σ) :=
    hin _ (rectEnd ⟨σ, hσI⟩).2 (by simp only [rectEnd]; nlinarith)
  -- the track of the point and a line in the piece, both in the rectangle
  have hsqrt : ∀ r : ℝ, r ≤ 1 → σ * √(r / 100) ∈ Icc (-(1 / 10) : ℝ) (1 / 10) := by
    intro r hr
    have h1 : √(r / 100) ≤ 1 / 10 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    have h2 := Real.sqrt_nonneg (r / 100)
    constructor <;> nlinarith [hσI.1, hσI.2]
  let ke : upperRect := ⟨(π / 2, σ * √((1 : ℝ) / 100)), ⟨by positivity, le_rfl⟩, hsqrt 1 le_rfl⟩
  let p₁ : Path rectBase ke :=
    { toFun := fun s => ⟨(π / 2, σ * √((s : ℝ) / 100)), ⟨by positivity, le_rfl⟩, hsqrt s s.2.2⟩
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      source' := Subtype.ext (by simp [rectBase])
      target' := Subtype.ext (by simp [ke]) }
  have hfront : ∀ s, (F.evalAt t₀) s = B.rectMap hε hε' (p₁ s) := fun s =>
    Subtype.ext (congrArg B.sidePoint (hpush _ (by linarith [s.2.1])))
  have hev : (v t₀ : M) = B.rectPoint (ke : ℝ × ℝ) := by
    have h := congrArg Subtype.val (hfront 1)
    rw [(F.evalAt t₀).target, p₁.target] at h
    exact h
  have hpos : ∀ s, B.rectPoint (rectSeg ke (rectEnd ⟨σ, hσI⟩) s : ℝ × ℝ) ∈
      B.pieceSet i (upperHalf ε σ) := fun s => by
    refine hin _ (rectSeg ke (rectEnd ⟨σ, hσI⟩) s).2 ?_
    show 0 < σ * ((1 - (s : ℝ)) • ((π / 2, σ * √((1 : ℝ) / 100)) : ℝ × ℝ) +
      (s : ℝ) • ((0, σ / 100) : ℝ × ℝ)).2
    have h10 : (1 / 100 : ℝ) ≤ √(1 / 100) := Real.le_sqrt_of_sq_le (by norm_num)
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
    nlinarith [s.2.1, s.2.2]
  let q : Path (v t₀) ⟨_, hx⟩ :=
    { toFun := fun s => ⟨_, hpos s⟩
      continuous_toFun := ((B.continuousOn_rectPoint hε hε').comp_continuous
        (continuous_subtype_val.comp (rectSeg ke (rectEnd ⟨σ, hσI⟩)).continuous) fun s =>
          (rectSeg ke (rectEnd ⟨σ, hσI⟩) s).2).subtype_mk _
      source' := Subtype.ext (by rw [hev]; simp)
      target' := Subtype.ext (by simp) }
  refine ⟨hPX, hx, mulEquivOfPath_symm_map_mem_of_homotopic (j := ContinuousMap.inclusion hPX)
    (H := (FundamentalGroup.map (levelIntoUpper B ε) (B.middleSeamPoint hε hε')).range)
    (x := v t₀) (y := ⟨_, hx⟩)
    (τ := (F.evalAt t₀).cast (congrArg (levelIntoUpper B ε) hd.symm) rfl) hmem q
    (τ' := B.bandTrack hε hε' ⟨σ, hσI⟩) ?_⟩
  have := convex_upperRect.contractibleSpace ⟨_, rectBase.2⟩
  refine homotopic_of_forall_eq_map (B.rectMap hε hε') (rectSeg rectBase (rectEnd ⟨σ, hσI⟩))
    (p₁.trans (rectSeg ke (rectEnd ⟨σ, hσI⟩))) (fun s => rfl) fun s => ?_
  simp only [Path.trans_apply]
  split_ifs
  · exact hfront _
  · rfl

namespace IsSweep

variable {B}

/-- **The middle level carries the group of the side above it.** -/
theorem surjective_map_middle_upper [T2Space M] [CompactSpace M] (hB : B.IsSweep ε)
    (hε' : ε ≤ 1 / 1000) (hg : IsSaddleProfile (Sweep.profile ε))
    (x : {y | B.height ε y = Sweep.potential Sweep.saddle}) :
    Surjective (FundamentalGroup.map (ContinuousMap.inclusion
      (fun y (hy : B.height ε y = Sweep.potential Sweep.saddle) => hy.ge) :
        C({y | B.height ε y = Sweep.potential Sweep.saddle},
          {y | Sweep.potential Sweep.saddle ≤ B.height ε y})) x) := by
  have hε := hB.pos
  let σP : Icc (-1 : ℝ) 1 := ⟨-1, by norm_num⟩
  let σQ : Icc (-1 : ℝ) 1 := ⟨1, by norm_num⟩
  obtain ⟨hQX, hxQ, hQm⟩ :=
    B.exists_carried_upperPiece hε hε' hg (i := 2) (σ := σQ) (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨hPX, hxP, hPm⟩ :=
    B.exists_carried_upperPiece hε hε' hg (i := 1) (σ := σP) (Or.inl ⟨rfl, rfl⟩)
  set P := B.pieceSet 1 (upperHalf ε (σP : ℝ))
  set Q := B.pieceSet 2 (upperHalf ε (σQ : ℝ))
  set V := B.sidePoint '' upperBand ε
  have hO : P ∪ V ∪ Q = {y | Sweep.potential Sweep.saddle < B.height ε y} :=
    B.upperSide_eq hε hε'
  have hXO : {y | Sweep.potential Sweep.saddle < B.height ε y} ⊆
      {y | Sweep.potential Sweep.saddle ≤ B.height ε y} :=
    fun y (hy : Sweep.potential Sweep.saddle < B.height ε y) => hy.le
  obtain ⟨hPo, EP, -⟩ := B.exists_homotopyEquiv_upperPiece hε hε' hg (i := 1) (σ := -1)
    (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨hQo, EQ, -⟩ := B.exists_homotopyEquiv_upperPiece hε hε' hg (i := 2) (σ := 1)
    (Or.inr ⟨rfl, rfl⟩)
  have hPc : IsPathConnected P :=
    isPathConnected_iff_pathConnectedSpace.2 (bijective_map_of_homotopyEquiv_circle EP).2
  have hQc : IsPathConnected Q :=
    isPathConnected_iff_pathConnectedSpace.2 (bijective_map_of_homotopyEquiv_circle EQ).2
  obtain ⟨hVs, hVσ⟩ := B.isSimplyConnected_upperBand hε hε'
  have hVo : IsOpen V := B.isOpen_image_sidePoint (isOpen_upperBand ε)
    fun p hp => (upperBand_subset hε hε' hp).2
  have hmeet := B.pieceSet_inter_upperBand hε hε'
  obtain ⟨hiff, hbij⟩ := isPathConnected_union_iff_and_bijective_map_inclusion hPo hVo hVs
    (show IsSimplyConnected (P ∩ V) by rw [hmeet]; exact hVσ _ (Or.inr rfl))
  have hPQ : Disjoint P Q := by
    rw [Set.disjoint_left]
    rintro y hy hy'
    have h1 := B.upperPiece_subset_topPart hε hε' (Or.inl ⟨rfl, rfl⟩) hy
    have h2 := B.upperPiece_subset_topPart hε hε' (Or.inr ⟨rfl, rfl⟩) hy'
    rcases hy with ⟨c, rfl⟩ | ⟨⟨c, s⟩, hp, rfl⟩
    · exact h2.2 (by
        show B.openTorus 1 (0, c) ∈ _
        rw [B.openTorus_zero]
        exact (B.core_mem_end_iff 1 _).1.2 rfl)
    · exact h2.2 (by
        rw [B.sidePoint_eq_middlePoint]
        exact (B.mem_end_iff hp.2.1).1.2 (by simpa [σP] using hp.2.2))
  have hW : IsPathConnected ((P ∪ V) ∩ Q) := by
    rw [union_inter_distrib_right, hPQ.inter_eq, empty_union, inter_comm, hmeet]
    exact (hVσ _ (Or.inl rfl)).isPathConnected
  have hkV : ∀ s, B.rectPoint (rectSeg (rectEnd σP) (rectEnd σQ) s : ℝ × ℝ) ∈ V := fun s => by
    refine ⟨(Circle.exp 0, (((1 - (s : ℝ)) * (-1 / 100) + s * (1 / 100) : ℝ) : ℂ)), ?_, ?_⟩
    · exact ⟨by simp only [ofReal_re]; exact abs_lt.2 ⟨by linarith [s.2.1, s.2.2],
        by linarith [s.2.1, s.2.2]⟩, by simpa using hε⟩
    · show B.sidePoint _ = B.sidePoint (Circle.exp ((1 - (s : ℝ)) * 0 + s * 0),
        (((1 - (s : ℝ)) * (-1 / 100) + s * (1 / 100) : ℝ) : ℂ))
      rw [mul_zero, mul_zero, add_zero]
  have hxV : B.rectPoint (rectEnd σQ : ℝ × ℝ) ∈ V := by
    simpa using hkV 1
  have hPVX : P ∪ V ⊆ {y | Sweep.potential Sweep.saddle ≤ B.height ε y} :=
    fun y hy => hXO (hO.subset (Or.inl hy))
  set ι := levelIntoUpper B ε
  set d := B.middleSeamPoint hε hε'
  let T := fundamentalGroupMulEquivOfPath (B.bandTrack hε hε' σQ).symm
  have hc := (B.contMDiff_height ε).continuous
  obtain ⟨h1, h2, h3⟩ := hB.values_ordered
  obtain ⟨δ, Θ, hΘ, -⟩ := hB.exists_isBandFlow (t := Sweep.potential Sweep.saddle)
    ⟨by linarith [Sweep.potential_saddle_mem.1], by linarith [Sweep.potential_saddle_mem.2]⟩
    (by rw [Sweep.lowSaddle]; linarith) (by rw [Sweep.highSaddle]; linarith)
  have htop : (FundamentalGroup.map ι d).range.comap T.toMonoidHom = ⊤ := by
    refine eq_top_of_isOpen_union_side (hPo.union hVo) hQo hO (hiff.2 hPc) hQc hW
      (Or.inr hxV) hxQ hPVX hQX hXO (bijective_map_gt_ge hΘ hc _).2 _ (fun g => ?_) fun g => hQm g
    -- a loop of the first piece with the band, seen from the point in it
    let r : Path (⟨_, Or.inl hxP⟩ : ↥(P ∪ V)) ⟨_, Or.inr hxV⟩ :=
      { toFun := fun s => ⟨_, Or.inr (hkV s)⟩
        continuous_toFun := ((B.continuousOn_rectPoint hε hε').comp_continuous
          (continuous_subtype_val.comp (rectSeg (rectEnd σP) (rectEnd σQ)).continuous)
          fun s => (rectSeg (rectEnd σP) (rectEnd σQ) s).2).subtype_mk _
        source' := Subtype.ext (by simp)
        target' := Subtype.ext (by simp) }
    obtain ⟨g, rfl⟩ := (fundamentalGroupMulEquivOfPath r).surjective g
    obtain ⟨g, rfl⟩ := (hbij hPc ⟨_, hxP⟩).2 g
    show fundamentalGroupMulEquivOfPath (B.bandTrack hε hε' σQ).symm _ ∈
      (FundamentalGroup.map ι d).range
    have := convex_upperRect.contractibleSpace ⟨_, rectBase.2⟩
    erw [map_fundamentalGroupMulEquivOfPath, ← fundamentalGroupMulEquivOfPath_trans,
      fundamentalGroupMulEquivOfPath_congr (q := (B.bandTrack hε hε' σP).symm)
        (homotopic_of_forall_eq_map (B.rectMap hε hε')
          ((rectSeg (rectEnd σP) (rectEnd σQ)).trans (rectSeg rectBase (rectEnd σQ)).symm)
          (rectSeg rectBase (rectEnd σP)).symm
          (fun s => by erw [Path.trans_apply, Path.trans_apply]; split_ifs <;> rfl) fun s => rfl),
      ← map_comp_apply]
    exact hPm g
  have hsurj : Surjective (FundamentalGroup.map ι d) := fun g => by
    obtain ⟨g', rfl⟩ := T.surjective g
    exact MonoidHom.mem_range.1 (Subgroup.mem_comap.1 (htop.symm ▸ Subgroup.mem_top g'))
  -- any other point of the level
  obtain ⟨e, -⟩ := B.exists_homeomorph_middle hε.le (hε'.trans (by norm_num)) hg
  have := isPathConnected_iff_pathConnectedSpace.1 hg.isPathConnected_saddleSurface
  have hLc : PathConnectedSpace {y | B.height ε y = Sweep.potential Sweep.saddle} :=
    e.surjective.pathConnectedSpace e.continuous
  let r : Path d x := PathConnectedSpace.somePath _ _
  intro g
  obtain ⟨g, rfl⟩ := (fundamentalGroupMulEquivOfPath (r.map ι.continuous)).surjective g
  obtain ⟨g', rfl⟩ := hsurj g
  exact ⟨fundamentalGroupMulEquivOfPath r g', map_fundamentalGroupMulEquivOfPath ι r g'⟩

end IsSweep

end Manifold3.SeifertBlocks

end
