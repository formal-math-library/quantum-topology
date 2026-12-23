import Canon.Other.Proofs.Lemmas.Analysis.SmallDisplacement
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ExchangeCircles
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The slam-dunk

Inside a tube let a framed knot run along the core with the framing of the tube, and a second one
be a meridian circle of it, framed by the meridian disc. Surgery on the pair gives the manifold
back, by a gluing map which is the identity outside the tube.

The gluing is explicit: the exchange of circles carries the punctured tube to the solid torus
that replaces it, there the meridian circle runs parallel to the core, and a compactly supported
shift of the disc moves it onto the core, where surgery undoes the exchange.

## Main results

* `Canon.SlamDunk.exists_isFramedSurgeryGluing`
-/

noncomputable section

open Topology Set Filter Function
open scoped Manifold ContDiff ComplexConjugate

attribute [local instance] finrank_real_complex_fact'

namespace Canon.SlamDunk

open BorromeanTubes (squeeze)
open UnknotTube (V)

/-- A diffeomorphism of the plane which keeps the horizontal lines and moves no point farther than
one along them, is the translation by `-1` on a disc of radius two and the identity far out. -/
theorem exists_discShift :
    ∃ (g : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ) (R : ℝ), 2 ≤ R ∧ (∀ x, ‖x‖ ≤ 2 → g x = x - 1) ∧
      (∀ x, (g x).im = x.im) ∧ (∀ x, R ≤ ‖x‖ → g x = x) ∧ ∀ x, |(g x).re - x.re| ≤ 1 := by
  let b : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  let B : ℂ → ℂ := fun x => -((b x : ℝ) • (1 : ℂ))
  have hB : ContDiff ℝ ∞ B := (b.contDiff.smul contDiff_const).neg
  have hsupp : HasCompactSupport B :=
    (b.hasCompactSupport.smul_right (f' := fun _ => (1 : ℂ))).comp_left neg_zero
  obtain ⟨C, hC⟩ := ((hB.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hsupp.fderiv ℝ))
  let S : ℝ := max 2 (2 * C)
  have hS : 0 < S := two_pos.trans_le (le_max_left _ _)
  let L : ℂ →L[ℝ] ℂ := S⁻¹ • ContinuousLinearMap.id ℝ ℂ
  have hX : ContDiff ℝ ∞ fun x => B (L x) := hB.comp L.contDiff
  obtain ⟨T, U, hT, hU, hUT, hTU, -, hT1, -⟩ := exists_isotopy_of_small hX fun x => by
    have h : HasFDerivAt (fun x => B (L x)) ((fderiv ℝ B (L x)).comp L) x :=
      (hB.differentiable (by simp) (L x)).hasFDerivAt.comp x L.hasFDerivAt
    rw [h.fderiv, ← NNReal.coe_le_coe, coe_nnnorm]
    calc ‖(fderiv ℝ B (L x)).comp L‖ ≤ ‖fderiv ℝ B (L x)‖ * ‖L‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ C * S⁻¹ := by
          refine mul_le_mul (hC _) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hC 0))
          rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hS).le]
          exact mul_le_of_le_one_right (inv_pos.2 hS).le ContinuousLinearMap.norm_id_le
      _ ≤ _ := by
          rw [← div_eq_mul_inv, div_le_iff₀ hS]
          push_cast
          linarith [le_max_right (2 : ℝ) (2 * C)]
  have hnorm : ∀ x, ‖L x‖ = ‖x‖ / S := fun x => by
    simp [L, abs_of_pos hS, div_eq_inv_mul]
  refine ⟨{
      toFun := T 1
      invFun := U 1
      left_inv := hUT 1
      right_inv := hTU 1
      contMDiff_toFun := (hT.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (hU.comp (contDiff_const.prodMk contDiff_id)).contMDiff },
    2 * S, by linarith [le_max_left (2 : ℝ) (2 * C)], fun x hx => ?_, fun x => ?_, fun x hx => ?_,
    fun x => ?_⟩
  · show T 1 x = _
    have : b (L x) = 1 := b.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, hnorm, div_le_iff₀ hS]
      show ‖x‖ ≤ (1 : ℝ) * S
      linarith [le_max_left (2 : ℝ) (2 * C)])
    simp [hT1, B, this, sub_eq_add_neg]
  · show (T 1 x).im = _
    simp [hT1, B]
  · show T 1 x = _
    have : b (L x) = 0 := b.zero_of_le_dist (by
      rw [dist_zero_right, hnorm, le_div_iff₀ hS]
      exact hx)
    simp [hT1, B, this]
  · show |(T 1 x).re - x.re| ≤ 1
    simp [hT1, B, abs_of_nonneg b.nonneg, b.le_one]

/-- The knot along the core, squeezed into the disc of radius `1/4`. -/
def coreTube (p : Circle × ℂ) : Circle × ℂ := (p.1, squeeze (1 / 4) p.2)

/-- The meridian circle of radius one, framed by its disc. -/
def meridianTube (p : Circle × ℂ) : Circle × ℂ :=
  exchangeCircles (p.1, 1 + squeeze (1 / 4) (conj p.2))

/-- The two tubes: the core and its meridian circle. -/
def pairTube : Bool → Circle × ℂ → Circle × ℂ
  | false => coreTube
  | true => meridianTube

/-- The solid tori glued in by the surgery on the pair. -/
def newTube : Bool → Circle × ℂ → Circle × ℂ
  | false => fun q => exchangeCircles (q.1, squeeze (1 / 4) q.2 - 1)
  | true => fun q => (q.1⁻¹, squeeze (1 / 4) q.2)

/-- The gluing map of the pair for a shift `g` of the disc. -/
def shiftMap (g : ℂ → ℂ) (p : Circle × ℂ) : Circle × ℂ :=
  exchangeCircles ((exchangeCircles p).1, g (exchangeCircles p).2)

theorem norm_squeeze (w : ℂ) : ‖squeeze (1 / 4) w‖ < 1 / 4 :=
  BorromeanTubes.norm_squeeze_lt (by norm_num) w

theorem one_add_squeeze_ne_zero (w : ℂ) : 1 + squeeze (1 / 4) w ≠ 0 := fun h => by
  have := norm_squeeze w
  rw [eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at this
  norm_num at this

theorem squeeze_sub_one_ne_zero (w : ℂ) : squeeze (1 / 4) w - 1 ≠ 0 := fun h => by
  have := norm_squeeze w
  rw [sub_eq_zero.1 h, norm_one] at this
  norm_num at this

/-- The quarter squeeze is injective. -/
theorem injective_squeeze : Injective (squeeze (1 / 4)) :=
  BorromeanTubes.injective_squeeze (by norm_num)

/-- The local diffeomorphism `(z, w) ↦ (f z, h w)`. -/
theorem isLocalDiffeomorphAt_prod {f : Circle → Circle} {h : ℂ → ℂ} {p : Circle × ℂ}
    (hf : IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ f p.1)
    (hh : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ h p.2) :
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞
      (fun q : Circle × ℂ => (f q.1, h q.2)) p :=
  hf.prodMap hh

/-- The identity of the circle, as a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_circle_id (z : Circle) :
    IsLocalDiffeomorphAt (𝓡 1) (𝓡 1) ∞ (fun x : Circle => x) z :=
  (Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph z

/-- Translations of the plane. -/
def translation (c : ℂ) : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ where
  toEquiv := Equiv.addLeft c
  contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
  contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff

theorem translation_apply (c w : ℂ) : translation c w = c + w := rfl

theorem isLocalDiffeomorph_pairTube (b : Bool) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (pairTube b) := fun p => by
  have hs : ∀ w : ℂ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (squeeze (1 / 4)) w :=
    BorromeanTubes.isLocalDiffeomorph_squeeze (by norm_num)
  cases b
  · exact isLocalDiffeomorphAt_prod (isLocalDiffeomorphAt_circle_id _) (hs _)
  · have hc : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
        (fun w => 1 + squeeze (1 / 4) (conj w)) p.2 :=
      ((Complex.conjCLE.toDiffeomorph.isLocalDiffeomorph p.2).comp _ _ (hs _)).comp _ _
        ((translation 1).isLocalDiffeomorph _)
    exact (isLocalDiffeomorphAt_prod (isLocalDiffeomorphAt_circle_id p.1) hc).comp _ _
      (isLocalDiffeomorphAt_exchangeCircles (one_add_squeeze_ne_zero _))

theorem isLocalDiffeomorph_newTube (b : Bool) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (newTube b) := fun p => by
  have hs : ∀ w : ℂ, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (squeeze (1 / 4)) w :=
    BorromeanTubes.isLocalDiffeomorph_squeeze (by norm_num)
  cases b
  · have hc : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
        (fun w => squeeze (1 / 4) w - 1) p.2 :=
      ((hs _).comp _ _ ((translation (-1)).isLocalDiffeomorph _)).congr_of_eventuallyEq
        (.of_forall fun w => by simp [translation_apply, sub_eq_add_neg, add_comm])
    exact (isLocalDiffeomorphAt_prod (isLocalDiffeomorphAt_circle_id p.1) hc).comp _ _
      (isLocalDiffeomorphAt_exchangeCircles (squeeze_sub_one_ne_zero _))
  · exact isLocalDiffeomorphAt_prod
      (({ toEquiv := Equiv.inv Circle
          contMDiff_toFun := contMDiff_inv (𝓡 1) ∞
          contMDiff_invFun := contMDiff_inv (𝓡 1) ∞ } :
        Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle).isLocalDiffeomorph _) (hs _)

theorem injective_pairTube (b : Bool) : Injective (pairTube b) := by
  intro p q h
  cases b
  · exact Prod.ext (congrArg Prod.fst h :) (injective_squeeze (congrArg Prod.snd h :))
  · have := congrArg exchangeCircles h
    simp only [pairTube, meridianTube, exchangeCircles_exchangeCircles, ne_eq,
      one_add_squeeze_ne_zero, not_false_eq_true, Prod.mk.injEq, add_right_inj] at this
    exact Prod.ext this.1 ((starRingEnd ℂ).injective (injective_squeeze this.2))

theorem injective_newTube (b : Bool) : Injective (newTube b) := by
  intro p q h
  cases b
  · have := congrArg exchangeCircles h
    simp only [newTube, exchangeCircles_exchangeCircles, ne_eq, squeeze_sub_one_ne_zero,
      not_false_eq_true, Prod.mk.injEq, sub_left_inj] at this
    exact Prod.ext this.1 (injective_squeeze this.2)
  · exact Prod.ext (inv_injective (congrArg Prod.fst h :))
      (injective_squeeze (congrArg Prod.snd h :))

/-- A point is on one of the two knots when its disc coordinate vanishes or becomes `1` after
the exchange. -/
theorem mem_coreCircle_pairTube {p : Circle × ℂ} :
    (∃ b, p ∈ coreCircle (pairTube b)) ↔ p.2 = 0 ∨ (exchangeCircles p).2 = 1 := by
  constructor
  · rintro ⟨_ | _, z, rfl⟩
    · exact .inl (BorromeanTubes.squeeze_zero _)
    · right
      simp [pairTube, meridianTube, BorromeanTubes.squeeze_zero, exchangeCircles_exchangeCircles]
  · rintro (h | h)
    · exact ⟨false, p.1,
        Prod.ext rfl (by simp [pairTube, coreTube, BorromeanTubes.squeeze_zero, h])⟩
    · have hp : p.2 ≠ 0 := fun h0 => by
        have := norm_exchangeCircles_snd p
        simp [h, h0] at this
      refine ⟨true, (exchangeCircles p).1, ?_⟩
      show meridianTube ((exchangeCircles p).1, 0) = p
      rw [meridianTube, map_zero, BorromeanTubes.squeeze_zero, add_zero, ← h]
      exact exchangeCircles_exchangeCircles hp

/-- A point is on one of the two new cores when its disc coordinate vanishes or becomes `-1`
after the exchange. -/
theorem mem_coreCircle_newTube {p : Circle × ℂ} :
    (∃ b, p ∈ coreCircle (newTube b)) ↔ p.2 = 0 ∨ (exchangeCircles p).2 = -1 := by
  constructor
  · rintro ⟨_ | _, z, rfl⟩
    · right
      simp [newTube, BorromeanTubes.squeeze_zero, exchangeCircles_exchangeCircles]
    · exact .inl (BorromeanTubes.squeeze_zero _)
  · rintro (h | h)
    · exact ⟨true, p.1⁻¹, Prod.ext (by simp [newTube])
        (by simp [newTube, BorromeanTubes.squeeze_zero, h])⟩
    · have hp : p.2 ≠ 0 := fun h0 => by
        have := norm_exchangeCircles_snd p
        simp [h, h0] at this
      refine ⟨false, (exchangeCircles p).1, ?_⟩
      show exchangeCircles ((exchangeCircles p).1, squeeze (1 / 4) 0 - 1) = p
      rw [BorromeanTubes.squeeze_zero, zero_sub]
      conv_lhs => rw [← h, Prod.mk.eta]
      exact exchangeCircles_exchangeCircles hp

section Shift

variable {g : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ} (hg : ∀ x, ‖x‖ ≤ 2 → g x = x - 1)

include hg

theorem shift_eq_zero_iff {x : ℂ} : g x = 0 ↔ x = 1 := by
  rw [← show g 1 = 0 by simp [hg]]
  exact g.injective.eq_iff

/-- On the two punctured tubes the gluing map is the exchange into the new solid tori. -/
theorem shiftMap_pairTube (b : Bool) (z : Circle) {x : ℂ} (hx : x ≠ 0) :
    shiftMap g (pairTube b (z, x)) = newTube b (exchangeCircles (z, x)) := by
  cases b
  · rw [shiftMap, pairTube, coreTube, exchangeCircles_squeeze (by norm_num)]
    show exchangeCircles (_, g (squeeze (1 / 4) (exchangeCircles (z, x)).2)) = _
    rw [hg _ ((norm_squeeze _).le.trans (by norm_num))]
    rfl
  · rw [shiftMap, pairTube, meridianTube,
      exchangeCircles_exchangeCircles (one_add_squeeze_ne_zero _),
      hg _ ((norm_add_le _ _).trans (by
        linarith [norm_squeeze (conj x), norm_one (α := ℂ)]))]
    simp only [add_sub_cancel_left]
    rw [exchangeCircles_squeeze (by norm_num)]
    show _ = ((exchangeCircles (z, x)).1⁻¹, squeeze (1 / 4) (exchangeCircles (z, x)).2)
    refine Prod.ext ?_ (by simp [exchangeCircles])
    apply Circle.ext
    simp only [exchangeCircles, Circle.coe_inv_eq_conj]
    refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hx)) ?_
    rw [Circle.coe_exp, Circle.coe_exp]
    conv_rhs => rw [← Complex.conj_ofReal ‖x‖, ← map_mul, Complex.norm_mul_exp_arg_mul_I]
    conv_lhs => rw [← Complex.norm_conj x, Complex.norm_mul_exp_arg_mul_I]

/-- Off the two knots the gluing map is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_shiftMap {p : Circle × ℂ} (h₀ : p.2 ≠ 0)
    (h₁ : (exchangeCircles p).2 ≠ 1) :
    IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (shiftMap g) p :=
  ((isLocalDiffeomorphAt_exchangeCircles h₀).comp _ _
    (isLocalDiffeomorphAt_prod (isLocalDiffeomorphAt_circle_id _)
      (g.isLocalDiffeomorph (exchangeCircles p).2))).comp _ _
    (isLocalDiffeomorphAt_exchangeCircles (mt (shift_eq_zero_iff hg).1 h₁))

theorem injOn_shiftMap :
    InjOn (shiftMap g) {p | p.2 ≠ 0 ∧ (exchangeCircles p).2 ≠ 1} := by
  intro p hp q hq h
  have h₁ := congrArg exchangeCircles h
  simp only [shiftMap, exchangeCircles_exchangeCircles, ne_eq, shift_eq_zero_iff hg, hp.2, hq.2,
    not_false_eq_true, Prod.mk.injEq] at h₁
  rw [← exchangeCircles_exchangeCircles hp.1, ← exchangeCircles_exchangeCircles hq.1,
    Prod.ext h₁.1 (g.injective h₁.2)]

theorem image_shiftMap :
    shiftMap g '' {p | p.2 ≠ 0 ∧ (exchangeCircles p).2 ≠ 1} =
      {p | p.2 ≠ 0 ∧ (exchangeCircles p).2 ≠ -1} := by
  have h0 : g 0 = -1 := by simp [hg]
  ext q
  constructor
  · rintro ⟨p, ⟨h₀, h₁⟩, rfl⟩
    have hne := mt (shift_eq_zero_iff hg).1 h₁
    refine ⟨exchangeCircles_snd_ne_zero hne, ?_⟩
    rw [shiftMap, exchangeCircles_exchangeCircles hne]
    exact fun h => exchangeCircles_snd_ne_zero h₀ (g.injective (h.trans h0.symm))
  · rintro ⟨h₀, h₁⟩
    set y := g.symm (exchangeCircles q).2
    have hy : g y = (exchangeCircles q).2 := g.apply_symm_apply _
    have hy0 : y ≠ 0 := fun h => h₁ (by rw [← hy, h, h0])
    have hy1 : y ≠ 1 := fun h => exchangeCircles_snd_ne_zero h₀ (by
      rw [← hy, h, (shift_eq_zero_iff hg).2 rfl])
    refine ⟨exchangeCircles ((exchangeCircles q).1, y),
      ⟨exchangeCircles_snd_ne_zero hy0, ?_⟩, ?_⟩
    · rwa [exchangeCircles_exchangeCircles hy0]
    · rw [shiftMap, exchangeCircles_exchangeCircles hy0]
      show exchangeCircles ((exchangeCircles q).1, g y) = q
      rw [hy, Prod.mk.eta, exchangeCircles_exchangeCircles h₀]

omit hg

/-- Far out the gluing map is the identity. -/
theorem shiftMap_eq_self {R : ℝ} (hR : 0 < R) (hfar : ∀ x, R ≤ ‖x‖ → g x = x) {p : Circle × ℂ}
    (hp : R ≤ ‖p.2‖) : shiftMap g p = p := by
  rw [shiftMap, hfar _ (by rwa [norm_exchangeCircles_snd]), Prod.mk.eta,
    exchangeCircles_exchangeCircles (norm_pos_iff.1 (hR.trans_le hp))]

end Shift

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {K : Set M} {Φ : Circle × ℂ → M}

/-- A tube composed with an injective local diffeomorphism of the solid torus which in coordinates
has positive Jacobian at one point is an oriented tube about its core. -/
theorem isOrientedTube_comp (hΦ : IsOrientedTube o K Φ) {G : Circle × ℂ → Circle × ℂ}
    (hG : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ G)
    (hinj : Injective G) {L : V → V} {L' : V →L[ℝ] V}
    (hL : ∀ v, G (solidTorusCoord v) = solidTorusCoord (L v)) (hd : HasFDerivAt L L' 0)
    (hdet : 0 < LinearMap.det L'.toLinearMap) :
    IsOrientedTube o (coreCircle (Φ ∘ G)) (Φ ∘ G) := by
  have hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (Φ ∘ G) := fun p =>
    (hG p).comp _ _ (hΦ.isLocalDiffeomorph _)
  refine ⟨IsLocalHomeomorph.isOpenEmbedding_of_injective hl.isLocalHomeomorph
    (hΦ.isOpenEmbedding.injective.comp hinj), hl, rfl,
    fun v => ⟨finrank_euclideanSpace_fin, ?_⟩⟩
  have hsplit : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ UnknotTube.splitEquiv :=
    (UnknotTube.splitEquiv : V →L[ℝ] ℝ × ℂ).contDiff.contMDiff
  have e : ∀ f : Circle × ℂ → M,
      f ∘ solidTorusCoord = (f ∘ SolidTorus.cover) ∘ UnknotTube.splitEquiv := fun _ => rfl
  have hsmooth : ∀ f : Circle × ℂ → M, ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ f →
      ContMDiff (𝓡 3) (𝓡 3) ∞ (f ∘ solidTorusCoord) := fun f hf =>
    e f ▸ (hf.comp SolidTorus.contMDiff_cover).comp hsplit
  have hbij : ∀ w, Bijective (differential (𝓡 3) (𝓡 3) ((Φ ∘ G) ∘ solidTorusCoord) w) := by
    intro w
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover
        (UnknotTube.splitEquiv w) := SolidTorus.contMDiff_cover.mdifferentiableAt (by simp)
    have h2 := (hl (SolidTorus.cover (UnknotTube.splitEquiv w))).mdifferentiableAt (by simp)
    rw [e, differential_comp (h2.comp _ h1) (hsplit.mdifferentiableAt (by simp)),
      differential_comp h2 h1, ContinuousLinearMap.coe_comp, ContinuousLinearMap.coe_comp]
    refine ((bijective_differential (hl _) (by simp)).comp
      (SolidTorus.bijective_differential_cover _)).comp ?_
    have : differential (𝓡 3) 𝓘(ℝ, ℝ × ℂ) UnknotTube.splitEquiv w =
        (UnknotTube.splitEquiv : V →L[ℝ] ℝ × ℂ) :=
      (UnknotTube.splitEquiv : V →L[ℝ] ℝ × ℂ).hasFDerivAt.hasMFDerivAt.mfderiv
    rw [this]
    exact UnknotTube.splitEquiv.bijective
  have h0 : PreservesOrientationAt (standardOrientation 3) o ((Φ ∘ G) ∘ solidTorusCoord) 0 := by
    rw [show (Φ ∘ G) ∘ solidTorusCoord = (Φ ∘ solidTorusCoord) ∘ L from
      funext fun w => congrArg Φ (hL w)]
    refine (hΦ.preservesOrientationAt_coord (L 0)).comp ?_
      (((hsmooth Φ hΦ.isLocalDiffeomorph.contMDiff) (L 0)).mdifferentiableAt (by simp))
      hd.differentiableAt.mdifferentiableAt
    unfold PreservesOrientationAt
    rw [show differential (𝓡 3) (𝓡 3) L 0 = L' from hd.hasMFDerivAt.mfderiv]
    exact (preservesOrientation_self_iff_det_pos _ _).2 hdet
  obtain ⟨_, h⟩ := PreservesOrientationAt.of_isPreconnected (s := univ) isPreconnected_univ
    (fun y _ => (hsmooth _ hl.contMDiff y).of_le (by simp)) (fun y _ => hbij y) (mem_univ (0 : V))
    h0 (mem_univ v)
  exact (h _).1 (UnknotTube.isPositiveFrame_standard_single v)

/-- The exchange in coordinates near the disc point `1`, after a reflection of the disc. -/
def exchangeLift (u : V) : V :=
  !₂[(Complex.log (1 + conj (⟨u 1, u 2⟩ : ℂ))).im,
    Real.exp (Complex.log (1 + conj (⟨u 1, u 2⟩ : ℂ))).re * Real.cos (u 0),
    Real.exp (Complex.log (1 + conj (⟨u 1, u 2⟩ : ℂ))).re * Real.sin (u 0)]

/-- The derivative of `exchangeLift` at the origin. -/
def exchangeDeriv : V →L[ℝ] V :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[-v 2, v 1, v 0]
      map_add' := fun v w => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }

theorem det_exchangeDeriv : LinearMap.det exchangeDeriv.toLinearMap = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [exchangeDeriv, LinearMap.toMatrix_apply]

theorem hasFDerivAt_exchangeLift : HasFDerivAt exchangeLift exchangeDeriv 0 := by
  let A : V →L[ℝ] ℂ := Complex.conjCLE.toContinuousLinearMap.comp
    ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (UnknotTube.splitEquiv : V →L[ℝ] ℝ × ℂ))
  have hA : HasFDerivAt (fun u : V => 1 + conj (⟨u 1, u 2⟩ : ℂ)) A 0 :=
    (A.hasFDerivAt (x := (0 : V))).const_add 1
  have h00 : (⟨(0 : V) 1, (0 : V) 2⟩ : ℂ) = 0 := by apply Complex.ext <;> simp
  have hlog := ((Complex.hasStrictFDerivAt_log_real (x := 1 + conj (⟨(0 : V) 1, (0 : V) 2⟩ : ℂ))
    (by rw [h00]; simp)).hasFDerivAt).comp (0 : V) hA
  have hre := Complex.reCLM.hasFDerivAt.comp (0 : V) hlog
  have him := Complex.imCLM.hasFDerivAt.comp (0 : V) hlog
  have hc0 : HasFDerivAt (fun u : V => u 0) (UnknotTube.coord 0) 0 :=
    (UnknotTube.coord 0).hasFDerivAt
  rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_piLp]
  intro i
  rw [hasFDerivWithinAt_univ]
  fin_cases i
  · refine (him.congr_fderiv ?_).congr_of_eventuallyEq (.of_forall fun u => by simp [exchangeLift])
    ext v
    simp [A, exchangeDeriv, UnknotTube.splitEquiv, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
  · refine ((hre.exp.mul hc0.cos).congr_fderiv ?_).congr_of_eventuallyEq
      (.of_forall fun u => by simp [exchangeLift])
    ext v
    simp [A, exchangeDeriv, UnknotTube.splitEquiv, show (⟨0, 0⟩ : ℂ) = 0 from rfl]
  · refine ((hre.exp.mul hc0.sin).congr_fderiv ?_).congr_of_eventuallyEq
      (.of_forall fun u => by simp [exchangeLift])
    ext v
    simp [A, exchangeDeriv, UnknotTube.splitEquiv, show (⟨0, 0⟩ : ℂ) = 0 from rfl]

theorem squeezeCoord_eq (v : V) :
    squeeze (1 / 4) (⟨v 1, v 2⟩ : ℂ) =
      ⟨BorromeanTubes.squeezeCoord (1 / 4) v 1, BorromeanTubes.squeezeCoord (1 / 4) v 2⟩ := by
  apply Complex.ext <;>
    simp [squeeze, BorromeanTubes.squeezeCoord, OpenPartialHomeomorph.univUnitBall_apply,
      Complex.sq_norm, Complex.normSq_apply, ← pow_two] <;> field_simp

theorem squeeze_conj (w : ℂ) : squeeze (1 / 4) (conj w) = conj (squeeze (1 / 4) w) := by
  simp [squeeze, OpenPartialHomeomorph.univUnitBall_apply, Complex.real_smul, Complex.conj_ofNat]

theorem pairTube_solidTorusCoord (b : Bool) (v : V) :
    pairTube b (solidTorusCoord v) = solidTorusCoord
      (bif b then exchangeLift (BorromeanTubes.squeezeCoord (1 / 4) v)
        else BorromeanTubes.squeezeCoord (1 / 4) v) := by
  have h0 : BorromeanTubes.squeezeCoord (1 / 4) v 0 = v 0 := by
    simp [BorromeanTubes.squeezeCoord]
  cases b
  · simp only [cond_false, pairTube, coreTube, solidTorusCoord, h0, squeezeCoord_eq]
  · simp only [cond_true, pairTube, meridianTube, solidTorusCoord, squeeze_conj, squeezeCoord_eq]
    set u := BorromeanTubes.squeezeCoord (1 / 4) v
    set x := 1 + conj (⟨u 1, u 2⟩ : ℂ) with hx
    have hne : x ≠ 0 := by
      rw [hx, ← squeezeCoord_eq, ← squeeze_conj]
      exact one_add_squeeze_ne_zero _
    have hexp : Real.exp (Complex.log x).re = ‖x‖ := by
      rw [Complex.log_re, Real.exp_log (norm_pos_iff.2 hne)]
    refine Prod.ext ?_ ?_
    · simp [exchangeLift, exchangeCircles, ← hx, Complex.log_im]
    · rw [← h0]
      apply Complex.ext <;>
        simp [exchangeLift, exchangeCircles, ← hx, hexp, Circle.coe_exp,
          Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- The two tubes are oriented tubes about their cores. -/
theorem isOrientedTube_pairTube (hΦ : IsOrientedTube o K Φ) (b : Bool) :
    IsOrientedTube o (coreCircle (Φ ∘ pairTube b)) (Φ ∘ pairTube b) := by
  have hz : BorromeanTubes.squeezeCoord (1 / 4) 0 = 0 := by
    ext i; fin_cases i <;> simp [BorromeanTubes.squeezeCoord]
  cases b
  · exact isOrientedTube_comp hΦ (isLocalDiffeomorph_pairTube _) (injective_pairTube _)
      (fun v => by simpa using pairTube_solidTorusCoord false v)
      (BorromeanTubes.hasFDerivAt_squeezeCoord _) (by rw [BorromeanTubes.det_diagonal]; norm_num)
  · refine isOrientedTube_comp hΦ (isLocalDiffeomorph_pairTube _) (injective_pairTube _)
      (L := exchangeLift ∘ BorromeanTubes.squeezeCoord (1 / 4))
      (fun v => by simpa using pairTube_solidTorusCoord true v)
      ((hz.symm ▸ hasFDerivAt_exchangeLift).comp (0 : V)
        (BorromeanTubes.hasFDerivAt_squeezeCoord _)) ?_
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, det_exchangeDeriv,
      BorromeanTubes.det_diagonal]
    norm_num

/-- The pair in an oriented tube is a framed link. -/
theorem isFramedLinkTubes_pairTube (hΦ : IsOrientedTube o K Φ) :
    IsFramedLinkTubes o fun b => Φ ∘ pairTube b where
  tube := isOrientedTube_pairTube hΦ
  disjoint := by
    have key : ∀ p q, Φ (coreTube p) ≠ Φ (meridianTube q) := fun p q h => by
      have h' := congrArg (fun r : Circle × ℂ => ‖r.2‖) (hΦ.isOpenEmbedding.injective h)
      simp only [coreTube, meridianTube, norm_exchangeCircles_snd] at h'
      have := norm_sub_norm_le (1 : ℂ) (-squeeze (1 / 4) (conj q.2))
      rw [norm_one, norm_neg, sub_neg_eq_add] at this
      linarith [norm_squeeze p.2, norm_squeeze (conj q.2)]
    rintro (_ | _) (_ | _) hij <;> first
      | exact absurd rfl hij
      | (refine disjoint_left.2 ?_; rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
         first | exact key p q hq.symm | exact key q p hq)
  finite := inferInstance

variable [T2Space M]

/-- The slam-dunk: surgery in a tube on its core, framed by the tube, and on a meridian circle of
the core, framed by the meridian disc, gives the manifold back by a gluing map which is the
identity outside a compact part of the tube. -/
theorem exists_isFramedSurgeryGluing_shiftMap (hΦ : IsOrientedTube o K Φ)
    {g : ℂ ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ ℂ} {R : ℝ} (hR : 2 ≤ R) (hg : ∀ x, ‖x‖ ≤ 2 → g x = x - 1)
    (hfar : ∀ x, R ≤ ‖x‖ → g x = x) :
    ∃ ψ : M → M, IsFramedSurgeryGluing o o (fun b => Φ ∘ pairTube b)
      (fun b => Φ ∘ newTube b) ψ ∧ (∀ q, ψ (Φ q) = Φ (shiftMap g q)) ∧
      ∀ p, p ∉ Φ '' {q | ‖q.2‖ ≤ R} → ψ p = p := by
  classical
  have hR0 : 0 < R := two_pos.trans_le hR
  let P := shiftMap g
  let ψ : M → M := Function.extend Φ (Φ ∘ P) id
  have hinjΦ := hΦ.isOpenEmbedding.injective
  have hψΦ : ∀ q, ψ (Φ q) = Φ (P q) := fun q => hinjΦ.extend_apply _ _ q
  have hψout : ∀ p, p ∉ range Φ → ψ p = p := fun p hp =>
    extend_apply' _ _ _ (by rwa [mem_range] at hp)
  have hfix : ∀ p, p ∉ Φ '' {q | ‖q.2‖ ≤ R} → ψ p = p := fun p hp => by
    by_cases h : p ∈ range Φ
    · obtain ⟨q, rfl⟩ := h
      rw [hψΦ, show P q = q from shiftMap_eq_self hR0 hfar
        (le_of_not_ge fun hq => hp (mem_image_of_mem Φ hq))]
    · exact hψout p h
  have hcompact : IsClosed (Φ '' {q | ‖q.2‖ ≤ R}) := by
    have : {q : Circle × ℂ | ‖q.2‖ ≤ R} = univ ×ˢ Metric.closedBall (0 : ℂ) R := by
      ext q; simp
    rw [this]
    exact ((isCompact_univ.prod (isCompact_closedBall _ _)).image
      hΦ.isOpenEmbedding.continuous).isClosed
  let U : Set (Circle × ℂ) := {p | p.2 ≠ 0 ∧ (exchangeCircles p).2 ≠ 1}
  have hU : ∀ q, Φ q ∈ (⋃ b, coreCircle (Φ ∘ pairTube b))ᶜ ↔ q ∈ U := fun q => by
    simp only [coreCircle, comp_apply, mem_compl_iff, mem_iUnion, mem_range, hinjΦ.eq_iff]
    rw [show (∃ b z, pairTube b (z, 0) = q) ↔ ∃ b, q ∈ coreCircle (pairTube b) from Iff.rfl,
      mem_coreCircle_pairTube, not_or]
    exact Iff.rfl
  have hU' : ∀ q, Φ q ∈ (⋃ b, coreCircle (Φ ∘ newTube b))ᶜ ↔
      q ∈ {p : Circle × ℂ | p.2 ≠ 0 ∧ (exchangeCircles p).2 ≠ -1} := fun q => by
    simp only [coreCircle, comp_apply, mem_compl_iff, mem_iUnion, mem_range, hinjΦ.eq_iff]
    rw [show (∃ b z, newTube b (z, 0) = q) ↔ ∃ b, q ∈ coreCircle (newTube b) from Iff.rfl,
      mem_coreCircle_newTube, not_or]
    exact Iff.rfl
  have hcores : ∀ (t : Bool → Circle × ℂ → Circle × ℂ) p, p ∉ range Φ →
      p ∈ (⋃ b, coreCircle (Φ ∘ t b))ᶜ := fun t p hp hm => by
    obtain ⟨b, z, rfl⟩ := mem_iUnion.1 hm
    exact hp ⟨_, rfl⟩
  have hlocal : ∀ p ∈ (⋃ b, coreCircle (Φ ∘ pairTube b))ᶜ,
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ψ p := by
    intro p hp
    by_cases h : p ∈ range Φ
    · obtain ⟨q, rfl⟩ := h
      obtain ⟨h₀, h₁⟩ := (hU q).1 hp
      refine (hΦ.isLocalDiffeomorph q).of_comp_right ?_
      rw [show ψ ∘ Φ = Φ ∘ P from funext hψΦ]
      exact (isLocalDiffeomorphAt_shiftMap hg h₀ h₁).comp _ _ (hΦ.isLocalDiffeomorph _)
    · refine ((Diffeomorph.refl (𝓡 3) M ∞).isLocalDiffeomorph p).congr_of_eventuallyEq ?_
      filter_upwards [hcompact.isOpen_compl.mem_nhds
        (fun hm => h (image_subset_range _ _ hm))] with x hx using hfix x hx
  refine ⟨ψ,
    { link := isFramedLinkTubes_pairTube hΦ
      newTube_isOpenEmbedding := fun b => hΦ.isOpenEmbedding.comp
        (IsLocalHomeomorph.isOpenEmbedding_of_injective
          (isLocalDiffeomorph_newTube b).isLocalHomeomorph (injective_newTube b))
      newTube_isLocalDiffeomorph := fun b p =>
        (isLocalDiffeomorph_newTube b p).comp _ _ (hΦ.isLocalDiffeomorph _)
      newTube_disjoint := ?_
      contMDiffOn := fun p hp => (hlocal p hp).contMDiffAt.contMDiffWithinAt
      injOn := ?_
      image_compl := ?_
      orientation := ?_
      gluing := fun b z x hx => by
        rw [comp_apply, hψΦ]
        exact congrArg Φ (shiftMap_pairTube hg b z hx) }, hψΦ, hfix⟩
  · have key : ∀ z w : Circle, Φ (newTube false (z, 0)) ≠ Φ (newTube true (w, 0)) := fun z w h => by
      have := congrArg Prod.snd (hinjΦ h)
      simp only [newTube, BorromeanTubes.squeeze_zero, zero_sub] at this
      exact exchangeCircles_snd_ne_zero (p := (z, (-1 : ℂ))) (by simp) this
    rintro (_ | _) (_ | _) hij <;> first
      | exact absurd rfl hij
      | (refine disjoint_left.2 ?_; rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
         first | exact key z w hw.symm | exact key w z hw)
  · intro p hp p' hp' e
    by_cases h : p ∈ range Φ <;> by_cases h' : p' ∈ range Φ
    · obtain ⟨q, rfl⟩ := h
      obtain ⟨q', rfl⟩ := h'
      rw [hψΦ, hψΦ] at e
      exact congrArg Φ (injOn_shiftMap hg ((hU q).1 hp) ((hU q').1 hp') (hinjΦ e))
    · obtain ⟨q, rfl⟩ := h
      rw [hψΦ, hψout p' h'] at e
      exact (h' (e ▸ mem_range_self _)).elim
    · obtain ⟨q', rfl⟩ := h'
      rw [hψΦ, hψout p h] at e
      exact (h (e ▸ mem_range_self _)).elim
    · rwa [hψout p h, hψout p' h'] at e
  · ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      by_cases h : p ∈ range Φ
      · obtain ⟨q, rfl⟩ := h
        rw [hψΦ, hU', ← image_shiftMap hg]
        exact mem_image_of_mem _ ((hU q).1 hp)
      · rw [hψout p h]
        exact hcores _ p h
    · intro hy
      by_cases h : y ∈ range Φ
      · obtain ⟨q, rfl⟩ := h
        obtain ⟨q', hq', e⟩ := (image_shiftMap hg).ge ((hU' q).1 hy)
        exact ⟨Φ q', (hU q').2 hq', by rw [hψΦ, ← e]⟩
      · exact ⟨y, hcores _ y h, hψout y h⟩
  · intro p hp
    have hp' : p ∈ (⋃ b, coreCircle (Φ ∘ pairTube b))ᶜ := fun hm => by
      obtain ⟨b, hb⟩ := mem_iUnion.1 hm; exact hp b hb
    show PreservesOrientationAt o o ψ p
    have hid : ∀ x, x ∉ Φ '' {q | ‖q.2‖ ≤ R} → PreservesOrientationAt o o ψ x := fun x hx =>
      (preservesOrientationAt_id x).congr (by
        filter_upwards [hcompact.isOpen_compl.mem_nhds hx] with y hy using hfix y hy)
    by_cases h : p ∈ range Φ
    · obtain ⟨q, rfl⟩ := h
      have hUc : IsPreconnected U := by
        have : U = exchangeCircles '' (univ ×ˢ ({0, 1}ᶜ : Set ℂ)) := by
          ext r
          constructor
          · rintro ⟨h₀, h₁⟩
            exact ⟨exchangeCircles r, ⟨mem_univ _, by
              simpa using ⟨exchangeCircles_snd_ne_zero h₀, h₁⟩⟩, exchangeCircles_exchangeCircles h₀⟩
          · rintro ⟨s, ⟨-, hs⟩, rfl⟩
            simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hs
            exact ⟨exchangeCircles_snd_ne_zero hs.1,
              by rw [exchangeCircles_exchangeCircles hs.1]; exact hs.2⟩
        rw [this]
        refine (isPreconnected_univ.prod (Set.Countable.isConnected_compl_of_one_lt_rank
          (by simp [Complex.rank_real_complex]) (toFinite _).countable).isPreconnected).image _
          (continuousOn_exchangeCircles.mono ?_)
        rintro s ⟨-, hs⟩
        exact fun h0 => hs (.inl h0)
      have hfarpt : ((1 : Circle), ((R + 1 : ℝ) : ℂ)) ∈ U := by
        refine ⟨Complex.ofReal_ne_zero.2 (by linarith), fun e => ?_⟩
        have e' := congrArg norm e
        rw [norm_exchangeCircles_snd, norm_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)] at e'
        linarith
      have hxnot : Φ ((1 : Circle), ((R + 1 : ℝ) : ℂ)) ∉ Φ '' {q | ‖q.2‖ ≤ R} := by
        rintro ⟨q', hq', e⟩
        rw [hinjΦ e, mem_ofPred_eq, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (by linarith)] at hq'
        linarith
      exact PreservesOrientationAt.of_isPreconnected
        (hUc.image Φ hΦ.isOpenEmbedding.continuous.continuousOn)
        (fun y hy => by
          obtain ⟨r, hr, rfl⟩ := hy
          exact (hlocal _ ((hU r).2 hr)).contMDiffAt.of_le (by simp))
        (fun y hy => by
          obtain ⟨r, hr, rfl⟩ := hy
          exact bijective_differential (hlocal _ ((hU r).2 hr)) (by simp))
        (mem_image_of_mem Φ hfarpt) (hid _ hxnot) (mem_image_of_mem Φ ((hU q).1 hp'))
    · exact hid p fun hm => h (image_subset_range _ _ hm)

/-- The slam-dunk, with no account of its gluing map inside the tube. -/
theorem exists_isFramedSurgeryGluing (hΦ : IsOrientedTube o K Φ) :
    ∃ (R : ℝ) (ψ : M → M), IsFramedSurgeryGluing o o (fun b => Φ ∘ pairTube b)
      (fun b => Φ ∘ newTube b) ψ ∧ ∀ p, p ∉ Φ '' {q | ‖q.2‖ ≤ R} → ψ p = p := by
  obtain ⟨g, R, hR, hg, -, hfar, -⟩ := exists_discShift
  obtain ⟨ψ, h, -, hfix⟩ := exists_isFramedSurgeryGluing_shiftMap hΦ hR hg hfar
  exact ⟨R, ψ, h, hfix⟩

end Canon.SlamDunk
