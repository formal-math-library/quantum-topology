/-
The meridians of a block model turn once about their edges.
-/
import Canon.Lemmas.Topology.FundamentalShadowLink.PeripheryOfConeManifold
import Canon.Lemmas.Topology.FundamentalShadowLink.ModelHolonomy
import Canon.Lemmas.Topology.FundamentalShadowLink.ModelSpace

/-!
# Meridians turn once about their edges

In the completion of the universal cover of the smooth part of a block model with irrational
parameters, the meridian of an edge generates the deck transformations that fix a point of that
edge.  It is some power of the turn there; its holonomy is conjugate to the rotation through the
cone angle, and only the powers `±1` of that rotation are conjugate to it.

## Main results

* `Hyperbolic.UpperHalfSpace.cos_eq_of_conj_axisRotation`.
* `Hyperbolic.Branched.isTurn_of_holonomy`.
* `FundamentalShadowLink.BlockModel.not_isOfFinOrder_meridian`, `isTurn_meridian`,
  `exists_isTurn_meridian`, `exists_meridian_fixes`.
-/

noncomputable section

open Set Topology Filter Metric

namespace Hyperbolic.UpperHalfSpace

open ConeModel Real
open Turnover (reflect)
open _root_.UpperHalfSpace (minkowskiPairing minkowskiPairing_comm minkowskiPairing_add_right
  minkowskiPairing_smul_right)

/-- **The angle of a product of two reflections.**  If it is conjugate to a rotation, the angle
of the rotation is twice the angle of the two planes. -/
theorem cos_eq_of_conj_axisRotation {n m : Fin 4 → ℝ} (hn : minkowskiPairing n n = -1)
    (hm : minkowskiPairing m m = -1) {R R' ψ : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hR : ∀ X, sheetVector (R X) = reflect n (sheetVector X))
    (hR' : ∀ X, sheetVector (R' X) = reflect m (sheetVector X)) {θ : ℝ} (hθ : cos θ ≠ 1)
    (h : R * R' = ψ * moebius (axisRotation θ) * ψ⁻¹) :
    cos θ = 2 * minkowskiPairing n m ^ 2 - 1 := by
  set P := fermiPolar 1 0 0
  have h1 : R (R' (ψ P)) = ψ (fermiPolar 1 θ 0) := by
    rw [← IsometryEquiv.mul_apply, h]
    simp [IsometryEquiv.mul_apply, P, moebius_axisRotation_fermiPolar]
  have h2 : R (R' (ψ (fermiPolar 1 θ 0))) = ψ (fermiPolar 1 (θ + θ) 0) := by
    rw [← IsometryEquiv.mul_apply, h]
    simp [IsometryEquiv.mul_apply, moebius_axisRotation_fermiPolar]
  have d1 := congrArg (fun Z => cosh (dist (ψ P) Z)) h1
  have d2 := congrArg (fun Z => cosh (dist (ψ P) Z)) h2
  rw [← h1] at d2
  simp only [ψ.dist_eq, P, cosh_dist_fermiPolar, cylCosh, cosh_zero, sub_self, zero_sub,
    one_mul, cos_neg] at d1 d2
  simp only [cosh_dist_eq_pairing, hR, hR', Turnover.reflect, minkowskiPairing_add_right,
    minkowskiPairing_smul_right, minkowskiPairing_comm m n, hn, hm, sheetVector_self] at d1 d2
  set V := sheetVector (ψ P)
  rw [minkowskiPairing_comm V n, minkowskiPairing_comm V m] at d1 d2
  rw [← two_mul θ, cos_two_mul] at d2
  refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero
    (pow_ne_zero 2 (sinh_pos_iff.2 one_pos).ne')) (sub_ne_zero.2 hθ)) ?_
  linear_combination d2 - (4 * minkowskiPairing n m ^ 2) * d1 +
    (1 - 4 * minkowskiPairing n m ^ 2) * cosh_sq 1

end Hyperbolic.UpperHalfSpace

namespace Hyperbolic.Branched

open InfiniteCone LiftedSpace ConeModel
open _root_.UpperHalfSpace (minkowskiPairing)
open UniformSpace (Completion)

variable {E Y : Type*} [TopologicalSpace E] [SimplyConnectedSpace E]
  [LocallyPathConnectedSpace E] [MetricSpace Y] [CompleteSpace Y] {Sing : Set Y} {π : E → Y}
  {h : IsLiftCover π}

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] [CompleteSpace Y] in
/-- The inverse of a turn is a turn. -/
theorem IsTurn.inv {x : Completion (LiftedSpace h)} {τ : deckTransformations π}
    (hτ : IsTurn h x τ) : IsTurn h x τ⁻¹ :=
  ⟨fun φ => by rw [hτ.mem_zpowers_iff, Subgroup.zpowers_inv],
    fun n hn => hτ.zpow_eq_one n (inv_eq_one.1 (by rwa [← inv_zpow]))⟩

/-- **A deck transformation with the holonomy of the turn is a turn.**  If it fixes a point over
an axis of irrational angle and its holonomy is conjugate to a product of reflections in two
planes at half that angle, then it is the turn or its inverse. -/
theorem isTurn_of_holonomy {y : Y} {C : AxisChart Y Sing y} {x : Completion (LiftedSpace h)}
    {Φ : InfiniteCone → Completion (LiftedSpace h)} {s : InfiniteCone → E}
    (hrange : range π = Singᶜ) (hfree : MeridianFree C π) (hb : IsAxisBall C x Φ s)
    (hirr : Irrational (C.angle / Real.pi)) {dev : E → UpperHalfSpace}
    (hdev : ∀ p, ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ q' ∈ U, dist (dev q) (dev q') = dist (π q) (π q'))
    {φ : deckTransformations π} (hfix : deckAction h φ x = x) (hne : φ ≠ 1)
    {G c R R' : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hG : ∀ z, dev (φ.1 z) = G (dev z))
    (hconj : G = c * (R * R') * c⁻¹) {n m : Fin 4 → ℝ} (hn : minkowskiPairing n n = -1)
    (hm : minkowskiPairing m m = -1)
    (hR : ∀ X, UpperHalfSpace.sheetVector (R X) = Turnover.reflect n (UpperHalfSpace.sheetVector X))
    (hR' : ∀ X, UpperHalfSpace.sheetVector (R' X) = Turnover.reflect m (UpperHalfSpace.sheetVector X))
    (hangle : Real.cos C.angle = 2 * minkowskiPairing n m ^ 2 - 1) : IsTurn h x φ := by
  obtain ⟨τ, hτ, hτs⟩ := exists_isTurn_shift hrange hfree hb
  obtain ⟨k, hk, hkΦ⟩ := exists_shift_of_fixed hrange hb hfix
  obtain ⟨g, hg⟩ := hb.isAxisSheet.exists_dev_eq hdev
  have hk0 : k ≠ 0 := fun e => hne <| deck_ext_of_eq h
    (e := s (ofPolar (C.radius / 2) 0 0 (half_pos C.radius_pos).le)) (by
      rw [hk _ (circle_mem_punctured C 0), e, Int.cast_zero, zero_mul, shift_apply, add_zero,
        ofPolar_rad_ang_height]
      rfl)
  have hGg : G = g * moebius (axisRotation (k * C.angle)) * g⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq]
    have hv₀ := circle_mem_punctured C 0
    obtain ⟨η, hη, hsub⟩ := Metric.mem_nhds_iff.1 ((isOpen_punctured C.radius).mem_nhds hv₀)
    set v₀ := ofPolar (C.radius / 2) 0 0 (half_pos C.radius_pos).le
    refine UpperHalfSpace.isometryEquiv_eq_of_eqOn isOpen_ball
      ⟨_, mem_ball_self hη (x := toHalfSpace v₀)⟩ fun u hu => ?_
    obtain ⟨v, hv, rfl⟩ := (image_toHalfSpace_ball v₀ η).symm.subset hu
    rw [IsometryEquiv.mul_apply, IsometryEquiv.mul_apply, ← toHalfSpace_shift,
      ← hg v (hsub hv), ← hG, hk v (hsub hv), hg _ (C.shift_mem_punctured _ (hsub hv))]
  have hcos : Real.cos (k * C.angle) ≠ 1 := fun e => by
    obtain ⟨j, hj⟩ := (Real.cos_eq_one_iff _).1 e
    refine (hirr.intCast_mul hk0) ⟨2 * j, ?_⟩
    rw [mul_div_assoc', ← hj]
    push_cast
    field_simp [Real.pi_ne_zero]
  have hcs : Real.cos (k * C.angle) = Real.cos C.angle := by
    rw [hangle]
    refine UpperHalfSpace.cos_eq_of_conj_axisRotation (ψ := c⁻¹ * g) hn hm hR hR' hcos ?_
    calc R * R' = c⁻¹ * G * c := by rw [hconj]; group
      _ = _ := by rw [hGg]; group
  obtain ⟨j, hj⟩ := Real.cos_eq_cos_iff.1 hcs
  have hk1 : k = 1 ∨ k = -1 := by
    by_contra hk1
    push Not at hk1
    rcases hj with hj | hj
    · refine (hirr.intCast_mul (sub_ne_zero.2 (Ne.symm hk1.1) : (1 : ℤ) - k ≠ 0)) ⟨2 * j, ?_⟩
      rw [mul_div_assoc', eq_div_iff Real.pi_ne_zero]
      push_cast
      linarith
    · refine (hirr.intCast_mul (show (1 : ℤ) + k ≠ 0 by have := hk1.2; omega)) ⟨2 * j, ?_⟩
      rw [mul_div_assoc', eq_div_iff Real.pi_ne_zero]
      push_cast
      linarith
  set v₀ := ofPolar (C.radius / 16) 0 0 (by linarith [C.radius_pos])
  have hv₀ : v₀ ∈ punctured (C.radius / 8) := by
    have hR := C.radius_pos
    refine ⟨(mem_ball_axisPt_iff (by positivity)).2 ?_, show 0 < C.radius / 16 by positivity⟩
    simp only [v₀, ofPolar, Real.cosh_zero, one_mul]
    rw [Real.cosh_lt_cosh, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    linarith
  have key : ∀ χ ψ : deckTransformations π,
      deckAction h χ (Φ v₀) = deckAction h ψ (Φ v₀) → χ = ψ := fun χ ψ e => by
    rw [hb.eq_coe v₀ hv₀, deckAction_coe, deckAction_coe] at e
    exact deck_ext_of_eq h ((Completion.coe_isometry (α := LiftedSpace h)).injective e)
  rcases hk1 with rfl | rfl
  · rwa [key φ τ (by rw [hkΦ _ hv₀.1, hτs _ hv₀.1, Int.cast_one, one_mul])]
  · have hball : shift (-C.angle) v₀ ∈ ball (axisPt 0) (C.radius / 8) := by
      rw [mem_ball, dist_shift_axisPt]
      exact hv₀.1
    have e : τ * φ = 1 := key _ _ <| by
      rw [map_mul, map_one, IsometryEquiv.mul_apply, hkΦ _ hv₀.1, Int.cast_neg, Int.cast_one,
        neg_one_mul, hτs _ hball]
      exact congrArg Φ ((shift C.angle).apply_symm_apply v₀)
    rw [eq_inv_of_mul_eq_one_right e]
    exact hτ.inv

end Hyperbolic.Branched

namespace FundamentalShadowLink.BlockModel

open Hyperbolic Hyperbolic.Branched Real
open _root_.UpperHalfSpace.TruncatedTetrahedron
open UniformSpace (Completion)

variable {g : ℕ} {D : FundamentalShadowLink g} {a : ConnectedComponents D.link → ℝ}
  (B : D.BlockModel a) {E : Type*} [TopologicalSpace E] [SimplyConnectedSpace E]
  {p : E → D.Complement} (hp : IsCoveringMap p) (hirr : ∀ c, Irrational (a c))
  (h : IsLiftCover (smoothInclusion B.toSpace ∘ p))
  (hrange : range (smoothInclusion B.toSpace ∘ p) = (singularSet B.toSpace)ᶜ)
  (hle : deckTransformations p ≤ deckTransformations (smoothInclusion B.toSpace ∘ p))

variable [LocallyPathConnectedSpace E]

include hirr h in
/-- For irrational parameters the meridians have infinite order. -/
theorem not_isOfFinOrder_meridian (L : D.PieceLift p) (k l : Fin 4) (hkl : k ≠ l) :
    ¬IsOfFinOrder (PieceLift.meridian hp L k l) := fun hfin => by
  obtain ⟨dev, hdev⟩ := exists_dev h
  obtain ⟨φ, hφ⟩ := exists_develop (Y := B) hp hdev L
  obtain ⟨G, hG⟩ := exists_isometry_dev_eq h hdev
    (dev' := fun x => dev ((PieceLift.meridian hp L k l).1 x)) fun x => by
      obtain ⟨U, hU, hd⟩ := hdev ((PieceLift.meridian hp L k l).1 x)
      refine ⟨_ ⁻¹' U, (PieceLift.meridian hp L k l).1.continuous.continuousAt.preimage_mem_nhds hU,
        fun q hq q' hq' => ?_⟩
      rw [hd _ hq _ hq']
      simp only [Function.comp_apply]
      rw [show p ((PieceLift.meridian hp L k l).1 q) = p q from
          congrFun (PieceLift.meridian hp L k l).2 q,
        show p ((PieceLift.meridian hp L k l).1 q') = p q' from
          congrFun (PieceLift.meridian hp L k l).2 q']
  obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_zpow_eq_one.1 hfin
  exact meridian_zpow_ne_one hp hdev hφ hirr hkl hG hn e

omit [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- The component below a point of an edge of a block. -/
theorem component_blockPoint {v : Fin g} {b : Bool} (q : D.OpenBlock a v)
    (σ : Equiv.Perm (Fin 4)) (h0 : q.1.1 (σ 0) = 0) (h1 : q.1.1 (σ 1) = 0)
    (hmem : ((B.toSpace.symm (blockPoint B.toSpace v b q) :
      ↥(deformedLinkVolume.cusps D.link a)ᶜ) : D.Space) ∈ D.link) :
    ConnectedComponents.mk (⟨_, hmem⟩ : D.link) = D.strand v (strandBetween (σ 2) (σ 3)) := by
  have e : ((B.toSpace.symm (blockPoint B.toSpace v b q) :
      ↥(deformedLinkVolume.cusps D.link a)ᶜ) : D.Space) = Quot.mk D.Glued (v, q.1, b) :=
    congrArg Subtype.val (B.toSpace.symm_apply_apply _)
  refine Eq.trans (congrArg _ (Subtype.ext e)) (D.component_of_eq_zero v q.1 b
    (σ.injective.ne (by decide)) (fun i h2 h3 => ?_) (e ▸ hmem))
  obtain ⟨i, rfl⟩ := σ.surjective i
  fin_cases i
  exacts [h0, h1, absurd rfl h2, absurd rfl h3]

include hp hirr hrange in
/-- **The meridian of an edge turns once about it.** -/
theorem isTurn_meridian (L : D.PieceLift p) (σ : Equiv.Perm (Fin 4))
    (q : D.OpenBlock a L.vertex) (h0 : q.1.1 (σ 0) = 0) (h1 : q.1.1 (σ 1) = 0) :
    IsTurn h (extendPiece B.toSpace h L q)
      (Subgroup.inclusion hle (PieceLift.meridian hp L (σ 0) (σ 1))) := by
  have hfree := B.not_isOfFinOrder_meridian hp hirr h
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  set c := D.strand L.vertex (strandBetween (σ 2) (σ 3))
  have hy : blockPoint B.toSpace L.vertex L.layer q ∈ singularSet B.toSpace :=
    (blockPoint_mem_singularSet_iff _).2 ⟨_, _, h01, h0, h1⟩
  obtain ⟨C, hC⟩ := exists_axisChart_singular B.toSpace B.isConeManifold_space hy
  have hCa : C.angle = 2 * π * |a c| := by
    have hmem := B.singularSet_toSpace.subset hy
    rw [hC, Function.comp_apply, deformedLinkVolume.angle]
    refine (dif_pos hmem).trans ?_
    rw [B.component_blockPoint q σ h0 h1 hmem]
  obtain ⟨Φ, s, hb⟩ := exists_isAxisBall (h := h) (x := extendPiece B.toSpace h L q) hrange
    (meridianFree B.toSpace hp h hrange hfree hy C)
    (proj_extendPiece B.toSpace B.isConeManifold_space hp h hrange hfree L q)
  obtain ⟨dev, hdev⟩ := exists_dev h
  obtain ⟨φ, hφ⟩ := exists_develop (Y := B) hp hdev L
  set m := PieceLift.meridian hp L (σ 0) (σ 1)
  obtain ⟨G, hG⟩ := exists_isometry_dev_eq h hdev (dev' := fun x => dev (m.1 x)) fun x => by
      obtain ⟨U, hU, hd⟩ := hdev (m.1 x)
      exact ⟨_ ⁻¹' U, m.1.continuous.continuousAt.preimage_mem_nhds hU, fun u hu u' hu' => by
        rw [hd _ hu _ hu', show (smoothInclusion B.toSpace ∘ p) (m.1 u) = (smoothInclusion B.toSpace ∘ p) u from
          congrFun (hle m.2) u, show (smoothInclusion B.toSpace ∘ p) (m.1 u') =
          (smoothInclusion B.toSpace ∘ p) u' from congrFun (hle m.2) u']⟩
  refine isTurn_of_holonomy hrange (meridianFree B.toSpace hp h hrange hfree hy C) hb ?_ hdev
    (deckIsometry_meridian_extendPiece B.toSpace B.isConeManifold_space hp h hrange hfree L q
      h0 h1 _) (fun e => ?_) hG (holonomy_meridian hp hdev hφ _ _ hG)
    ((B.tet L.vertex).minkowskiPairing_unitNormal_self _)
    ((B.tet L.vertex).minkowskiPairing_unitNormal_self _)
    ((B.tet L.vertex).sheetVector_faceReflection _) ((B.tet L.vertex).sheetVector_faceReflection _)
    ?_
  · rw [hCa, show 2 * π * |a c| / π = ((2 : ℤ) : ℝ) * |a c| by push_cast; field_simp]
    refine Irrational.intCast_mul ?_ two_ne_zero
    rcases abs_choice (a c) with e | e <;> rw [e]
    exacts [hirr c, (hirr c).neg]
  · have e' : PieceLift.meridian hp L (σ 0) (σ 1) = 1 :=
      Subgroup.inclusion_injective hle (e.trans (map_one _).symm)
    exact hfree L _ _ h01 (by rw [e']; exact IsOfFinOrder.one)
  · rw [hCa, minkowskiPairing_unitNormal_edge, ← cos_two_mul, mul_assoc]

variable [CompactSpace B.Space]

include hirr in
/-- **Every edge of a lifted piece has a point about which its meridian turns once.** -/
theorem exists_isTurn_meridian (L : D.PieceLift p) (σ : Equiv.Perm (Fin 4)) :
    ∃ x, ∃ hx : x ∈ Hyperbolic.Branched.singularSet h,
      ConnectedComponents.mk (⟨_, exists_component B.toSpace h hrange hx⟩ : D.link) =
          D.strand L.vertex (strandBetween (σ 2) (σ 3)) ∧
        IsTurn h x (Subgroup.inclusion hle (PieceLift.meridian hp L (σ 0) (σ 1))) := by
  have hfree := B.not_isOfFinOrder_meridian hp hirr h
  have h23 : σ 2 ≠ σ 3 := σ.injective.ne (by decide)
  set r := segmentPoint h23 ⟨1 / 2, by norm_num, by norm_num⟩
  have hne : ∀ i, i ≠ σ 2 → i ≠ σ 3 → r.1 i = 0 := fun i h2 h3 => by simp [r, segmentPoint, h2, h3]
  let q : D.OpenBlock a L.vertex := ⟨r, fun ⟨_, h0⟩ => (hirr _).ne_zero h0⟩
  have h0 : q.1.1 (σ 0) = 0 := hne _ (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  have h1 : q.1.1 (σ 1) = 0 := hne _ (σ.injective.ne (by decide)) (σ.injective.ne (by decide))
  have hproj := proj_extendPiece B.toSpace B.isConeManifold_space hp h hrange hfree L q
  have hx : extendPiece B.toSpace h L q ∈ Hyperbolic.Branched.singularSet h := by
    rw [mem_singularSet_iff hrange, hproj, blockPoint_mem_singularSet_iff]
    exact ⟨σ 0, σ 1, σ.injective.ne (by decide), h0, h1⟩
  refine ⟨_, hx, ?_, B.isTurn_meridian hp hirr h hrange hle L σ q h0 h1⟩
  simp only [hproj]
  exact B.component_blockPoint q σ h0 h1 _

include hirr in
/-- **Every point over the link is fixed by the meridian of its edge.** -/
theorem exists_meridian_fixes (x : Completion (LiftedSpace h))
    (hx : x ∈ Hyperbolic.Branched.singularSet h) :
    ∃ (L : D.PieceLift p) (σ : Equiv.Perm (Fin 4)),
      ConnectedComponents.mk (⟨_, exists_component B.toSpace h hrange hx⟩ : D.link) =
          D.strand L.vertex (strandBetween (σ 2) (σ 3)) ∧
        deckAction h (Subgroup.inclusion hle (PieceLift.meridian hp L (σ 0) (σ 1))) x = x := by
  have hfree := B.not_isOfFinOrder_meridian hp hirr h
  obtain ⟨L, q, k, l, hkl, hk, hl, rfl⟩ :=
    exists_extendPiece_eq B.toSpace B.isConeManifold_space hp h hrange hfree x hx
  obtain ⟨σ, rfl, rfl⟩ : ∃ σ : Equiv.Perm (Fin 4), σ 0 = k ∧ σ 1 = l := by
    revert hkl; clear hk hl; revert k l; decide
  refine ⟨L, σ, ?_, ((B.isTurn_meridian hp hirr h hrange hle L σ q hk hl).mem_zpowers_iff _).2
    (Subgroup.mem_zpowers _)⟩
  simp only [proj_extendPiece B.toSpace B.isConeManifold_space hp h hrange hfree L q]
  exact B.component_blockPoint q σ hk hl _

end FundamentalShadowLink.BlockModel
