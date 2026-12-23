/-
A cable space with two holes as a pair of pants times a circle.
-/
import Canon.Lemmas.Analysis.LineGluing
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.CableGluing
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.EndMatching
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Pants.CoordinateLift

/-!
# A pattern of two holes

One hole is small and centred at the core, the other is the hole of the pair of pants scaled by a
third.  A radial diffeomorphism of the plane, followed if need be by the inversion of the circle,
identifies the cable space of this pattern with the pair of pants times a circle, matching the
outer halves of the ends.

## Main definitions

* `SeibergWitten.TorsionSide.PlanePattern.pants`: the pattern.

## Main results

* `SeibergWitten.TorsionSide.TorusTubes.exists_endMatching_pants`: the identification.
-/

open scoped Manifold ContDiff Topology
open Set Real

noncomputable section

namespace SeibergWitten.TorsionSide

attribute [local instance] finrank_real_complex_fact'

/-- The smaller hole, centred at the core, and the larger one. -/
def pantsPlug : Fin 2 → ℂ → ℂ :=
  ![fun w => (1 / 4 : ℝ) • Clasper.discShrink w,
    fun w => (1 / 3 : ℝ) • ((1 : ℂ) + (1 / 4 : ℝ) • Clasper.discShrink w)]

/-- The second hole is a third of that of the pair of pants. -/
theorem smul_pantsPlug_one (a : Circle) (w : ℂ) :
    ((3 : ℝ) • pantsPlug 1 w) = (Pants.tubeModel (a, w)).2 := by
  show (3 : ℝ) • ((1 / 3 : ℝ) • ((1 : ℂ) + (1 / 4 : ℝ) • Clasper.discShrink w)) =
    OpenPartialHomeomorph.univBall (1 : ℂ) (1 / 4) w
  rw [smul_smul, show (3 : ℝ) * (1 / 3) = 1 by norm_num, one_smul, Clasper.discShrink,
    OpenPartialHomeomorph.univBall, dif_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  simp [add_comm]

/-- The smaller hole lies within radius a quarter. -/
theorem norm_pantsPlug_zero_lt (w : ℂ) : ‖pantsPlug 0 w‖ < 1 / 4 := by
  show ‖(1 / 4 : ℝ) • Clasper.discShrink w‖ < 1 / 4
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  linarith [Clasper.norm_discShrink_lt_one w]

/-- The larger hole lies in the annulus between the radii a quarter and five twelfths. -/
theorem norm_pantsPlug_one_bounds (w : ℂ) :
    1 / 4 < ‖pantsPlug 1 w‖ ∧ ‖pantsPlug 1 w‖ < 5 / 12 := by
  have hd := Clasper.norm_discShrink_lt_one w
  have h₁ := norm_sub_norm_le (1 : ℂ) (-((1 / 4 : ℝ) • Clasper.discShrink w))
  have h₂ := norm_add_le (1 : ℂ) ((1 / 4 : ℝ) • Clasper.discShrink w)
  rw [norm_neg, sub_neg_eq_add, norm_one, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h₁
  rw [norm_one, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at h₂
  show 1 / 4 < ‖(1 / 3 : ℝ) • ((1 : ℂ) + (1 / 4 : ℝ) • Clasper.discShrink w)‖ ∧
    ‖(1 / 3 : ℝ) • ((1 : ℂ) + (1 / 4 : ℝ) • Clasper.discShrink w)‖ < 5 / 12
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
  constructor <;> linarith

/-- **The pattern of the pair of pants.** -/
def PlanePattern.pants : PlanePattern 2 where
  plug := pantsPlug
  contDiff := Fin.forall_fin_two.2 ⟨Clasper.contDiff_discShrink.const_smul _,
    (contDiff_const.add (Clasper.contDiff_discShrink.const_smul _)).const_smul _⟩
  injective_fderiv := by
    have hd : ∀ w, HasFDerivAt Clasper.discShrink (fderiv ℝ Clasper.discShrink w) w := fun w =>
      (Clasper.contDiff_discShrink.differentiable (by simp) w).hasFDerivAt
    refine Fin.forall_fin_two.2 ⟨fun w => ?_, fun w => ?_⟩
    · rw [show fderiv ℝ (pantsPlug 0) w = (1 / 4 : ℝ) • fderiv ℝ Clasper.discShrink w from
        ((hd w).const_smul (1 / 4 : ℝ)).fderiv]
      exact (smul_right_injective ℂ (by norm_num : (1 / 4 : ℝ) ≠ 0)).comp
        (Clasper.injective_fderiv_discShrink w)
    · rw [show fderiv ℝ (pantsPlug 1) w =
          (1 / 3 : ℝ) • ((1 / 4 : ℝ) • fderiv ℝ Clasper.discShrink w) from
        ((((hd w).const_smul (1 / 4 : ℝ)).const_add (1 : ℂ)).const_smul (1 / 3 : ℝ)).fderiv]
      exact (smul_right_injective ℂ (by norm_num : (1 / 3 : ℝ) ≠ 0)).comp
        ((smul_right_injective ℂ (by norm_num : (1 / 4 : ℝ) ≠ 0)).comp
          (Clasper.injective_fderiv_discShrink w))
  eq_and_eq := Fin.forall_fin_two.2
    ⟨Fin.forall_fin_two.2 ⟨fun v w h => ⟨rfl, Clasper.discShrink_injective
        (smul_right_injective ℂ (by norm_num : (1 / 4 : ℝ) ≠ 0) h)⟩,
      fun v w h => absurd (congrArg norm h)
        ((norm_pantsPlug_zero_lt v).trans (norm_pantsPlug_one_bounds w).1).ne⟩,
      Fin.forall_fin_two.2 ⟨fun v w h => absurd (congrArg norm h).symm
        ((norm_pantsPlug_zero_lt w).trans (norm_pantsPlug_one_bounds v).1).ne,
      fun v w h => ⟨rfl, Clasper.discShrink_injective
        (smul_right_injective ℂ (by norm_num : (1 / 4 : ℝ) ≠ 0)
          (add_left_cancel (smul_right_injective ℂ (by norm_num : (1 / 3 : ℝ) ≠ 0) h)))⟩⟩⟩
  norm_lt := Fin.forall_fin_two.2 ⟨fun w => (norm_pantsPlug_zero_lt w).trans (by norm_num),
    fun w => (norm_pantsPlug_one_bounds w).2.trans (by norm_num)⟩

/-- A change of radial height carrying the ends of the two-holed cable space to those of the
pair of pants. -/
private theorem exists_radialProfile :
    ∃ Φ : ℝ → ℝ, ContDiff ℝ ∞ Φ ∧ (∀ t, 0 < deriv Φ t) ∧ Function.Surjective Φ ∧
      (∀ s, 0 ≤ s → Φ (-s) = Pants.farHeight s) ∧
      (∀ t ∈ Icc (log (12 / 5)) (log 4), Φ t = t - log 3) ∧
      ∀ s, 0 ≤ s →
        Φ (log 4 + log (1 + exp (2 * s)) / 2) = Pants.zeroHeight s := by
  set h₀ := Pants.zeroHeight
  set h₁ := Pants.farHeight
  have h₀low : ∀ s, log 2 < h₀ s := Pants.log_two_lt_zeroHeight
  have h₁up : ∀ s, h₁ s < -log 2 := Pants.farHeight_lt_neg_log_two
  have hd₀ : ContDiff ℝ ∞ h₀ := (Unknot.cylinderCoordinates.contDiff_height 1).neg
  have hd₁ : ContDiff ℝ ∞ h₁ := (Unknot.cylinderCoordinates.contDiff_height 0).neg
  have hd₀' : ∀ t, 0 < deriv h₀ t := fun t => by
    show 0 < deriv (fun y => -Unknot.cylinderCoordinates.height 1 y) t
    rw [deriv.fun_neg, neg_pos]
    exact Unknot.cylinderCoordinates.deriv_height_neg t
  have hd₁' : ∀ t, deriv h₁ t < 0 := fun t => by
    show deriv (fun y => -Unknot.cylinderCoordinates.height 0 y) t < 0
    rw [deriv.fun_neg, neg_lt_zero]
    exact Unknot.cylinderCoordinates.deriv_height_pos t
  have hL : ContDiff ℝ ∞ fun t => h₁ (-t) := hd₁.comp contDiff_id.neg
  have hL' : ∀ t, 0 < deriv (fun t => h₁ (-t)) t := fun t => by
    rw [deriv_comp_neg]
    linarith [hd₁' (-t)]
  have hM' : ∀ t, 0 < deriv (fun t : ℝ => t - log 3) t := fun t => by simp
  have h32 : log (3 / 2) = log 3 - log 2 := log_div (by norm_num) (by norm_num)
  obtain ⟨A, hA, hA', hA0, hA1⟩ := exists_contDiff_mix hL hL'
    (show ContDiff ℝ ∞ fun t : ℝ => t - log 3 from contDiff_id.sub contDiff_const) hM'
    (log_lt_log (by norm_num) (by norm_num) : log (3 / 2) < log (12 / 5))
    fun t ht => by linarith [h₁up (-t), ht.1]
  set u : ℝ → ℝ := fun s => log 4 + log (1 + exp (2 * s)) / 2
  have hpos : ∀ s : ℝ, 0 < 1 + exp (2 * s) := fun s => by positivity
  have hu : ContDiff ℝ ∞ u := contDiff_const.add
    (((contDiff_const.add (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).log
      fun s => (hpos s).ne').div_const 2)
  have hu' : ∀ s, 0 < deriv u s := fun s => by
    have h : HasDerivAt u (exp (2 * s) * (2 * 1) / (1 + exp (2 * s)) / 2) s :=
      (((((hasDerivAt_id s).const_mul 2).exp).const_add 1).log (hpos s).ne').div_const 2
        |>.const_add (log 4)
    rw [h.deriv]
    positivity
  have hur : range u = Ioi (log 4) := by
    ext y
    constructor
    · rintro ⟨s, rfl⟩
      have : 0 < log (1 + exp (2 * s)) := log_pos (by linarith [exp_pos (2 * s)])
      show log 4 < u s
      simp only [u]
      linarith
    · intro hy
      have h : 0 < exp (2 * (y - log 4)) - 1 :=
        sub_pos.2 (one_lt_exp_iff.2 (by linarith [mem_Ioi.1 hy]))
      refine ⟨log (exp (2 * (y - log 4)) - 1) / 2, ?_⟩
      simp only [u]
      rw [mul_div_cancel₀ _ two_ne_zero, exp_log h, add_sub_cancel, log_exp]
      ring
  have h125 : log (12 / 5) ≤ log 4 := log_le_log (by norm_num) (by norm_num)
  obtain ⟨Φ, hΦ, hΦ', hΦA, hΦu⟩ := exists_contDiff_continue hA hA' hu hu' hur
    hd₀ hd₀'
    fun s hs => by
      have hus : log 4 < u s := hur.le (mem_range_self s)
      have hu0 : u s ≤ u 0 := (strictMono_of_deriv_pos hu').monotone hs.2
      have hnum : 2 * log 4 + log 2 ≤ 2 * log 3 + 2 * log 2 := by
        have h : log ((4 * 4) * 2) ≤ log ((3 * 3) * (2 * 2)) :=
          log_le_log (by norm_num) (by norm_num)
        rw [log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),
          log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),
          log_mul (by norm_num) (by norm_num)] at h
        linarith
      have h0 : u 0 = log 4 + log 2 / 2 := by norm_num [u]
      rw [hA1 _ (by linarith)]
      linarith [h₀low s]
  have h32' : (0 : ℝ) ≤ log (3 / 2) := (log_pos (by norm_num)).le
  have h32'' : log (3 / 2) ≤ log 4 := log_le_log (by norm_num) (by norm_num)
  have hfar : ∀ s, 0 ≤ s → Φ (-s) = h₁ s := fun s hs => by
    rw [hΦA _ (by linarith), hA0 _ (by linarith), neg_neg]
  refine ⟨Φ, hΦ, hΦ', fun y => ?_, hfar, fun t ht => ?_, hΦu⟩
  · have hm₀ := strictMono_of_deriv_pos hd₀'
    obtain ⟨s, hs⟩ := Unknot.cylinderCoordinates.range_height_lower.ge
      (show -(max y (h₀ 0) + 1 + log 2) ∈ Iio (-log 2) by
        show -(max y (h₀ 0) + 1 + log 2) < -log 2
        linarith [le_max_right y (h₀ 0), h₀low 0, Real.log_pos one_lt_two])
    replace hs : h₀ s = max y (h₀ 0) + 1 + log 2 := (congrArg Neg.neg hs).trans (neg_neg _)
    have hs0 : 0 ≤ s := by
      by_contra h
      have := hm₀ (not_le.1 h)
      linarith [hs, le_max_right y (h₀ 0), Real.log_pos one_lt_two]
    obtain ⟨r, hr⟩ := Unknot.cylinderCoordinates.range_height_upper.ge
      (show -(min y (h₁ 0) - 1) ∈ Ioi (log 2) by
        show log 2 < -(min y (h₁ 0) - 1)
        linarith [min_le_right y (h₁ 0), h₁up 0])
    replace hr : h₁ r = min y (h₁ 0) - 1 := (congrArg Neg.neg hr).trans (neg_neg _)
    have hr0 : 0 ≤ r := by
      by_contra h
      have := strictAnti_of_deriv_neg hd₁' (not_le.1 h)
      linarith [hr, min_le_right y (h₁ 0)]
    refine mem_range_of_exists_le_of_exists_ge hΦ.continuous ⟨-r, ?_⟩ ⟨u s, ?_⟩
    · rw [hfar r hr0]
      linarith [hr, min_le_left y (h₁ 0)]
    · rw [hΦu s hs0]
      linarith [hs, le_max_left y (h₀ 0), Real.log_pos one_lt_two]
  · rw [hΦA _ ht.2, hA1 _ ht.1]

/-- The possible inversion of the first circle of the torus. -/
def torusFlip (ε : Bool) : TorusDiffeomorph :=
  (circleFlip ε).prodCongr (Diffeomorph.refl (𝓡 1) Circle ∞)

/-- The change of coordinates of the outer end: the flip after the exchange of the circles. -/
def torusFlipSwap (ε : Bool) : TorusDiffeomorph :=
  (Diffeomorph.prodComm (𝓡 1) (𝓡 1) Circle Circle ∞).trans (torusFlip ε)

/-- Polar coordinates are changed by the flip. -/
theorem fibreFlip_coreCoordinates (ε : Bool) (p : Torus × ℝ) :
    fibreFlip ε (coreCoordinates p) = coreCoordinates (torusFlip ε p.1, p.2) :=
  rfl

namespace TorusTubes

variable {A : TorusManifold} {n : ℕ} (T : TorusTubes A n) (i : Fin n) (ρ : EndProfile)

/-- The coordinates of a cable space in the circle times the plane. -/
def cableCoords {k : ℕ} (P : PlanePattern k) : C((T.cableSpace i ρ P).carrier, Circle × ℂ) :=
  liftThrough (T.isOpenEmbedding_tube i).isEmbedding (T.cableIncl i ρ P) fun u =>
    image_subset_range _ _ ((T.range_cableIncl i ρ P).le (mem_range_self u))

/-- The solid torus at the coordinates of a point is the point. -/
theorem tube_cableCoords {k : ℕ} (P : PlanePattern k) (u : (T.cableSpace i ρ P).carrier) :
    T.tube i (T.cableCoords i ρ P u) = T.cableIncl i ρ P u :=
  congrArg (fun f : C((T.cableSpace i ρ P).carrier, A.carrier) => f u) (comp_liftThrough _ _ _)

/-- The coordinates are smooth, as are their inverses. -/
theorem isLocalDiffeomorph_cableCoords {k : ℕ} (P : PlanePattern k) :
    IsLocalDiffeomorph (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (T.cableCoords i ρ P) :=
  isLocalDiffeomorph_of_comp_left (T.cableCoords i ρ P).continuous (T.isLocalDiffeomorph_tube i)
    (by rw [show T.tube i ∘ T.cableCoords i ρ P = T.cableIncl i ρ P from
          funext (T.tube_cableCoords i ρ P)]
        exact T.isLocalDiffeomorph_cableIncl i ρ P)

/-- The coordinates are an open embedding. -/
theorem isOpenEmbedding_cableCoords {k : ℕ} (P : PlanePattern k) :
    Topology.IsOpenEmbedding (T.cableCoords i ρ P) :=
  (T.isLocalDiffeomorph_cableCoords i ρ P).isOpenEmbedding' fun u v h =>
    (T.isOpenEmbedding_cableIncl i ρ P).injective
      (((T.tube_cableCoords i ρ P u).symm.trans (congrArg (T.tube i) h)).trans
        (T.tube_cableCoords i ρ P v))

/-- The coordinates fill the solid torus less the new cores. -/
theorem range_cableCoords {k : ℕ} (P : PlanePattern k) :
    range (T.cableCoords i ρ P) = {q | ∀ j, q.2 ≠ P.plug j 0} := by
  have h : T.tube i '' range (T.cableCoords i ρ P) =
      T.tube i '' {q | ∀ j, q.2 ≠ P.plug j 0} := by
    rw [← range_comp, show T.tube i ∘ T.cableCoords i ρ P = T.cableIncl i ρ P from
      funext (T.tube_cableCoords i ρ P), T.range_cableIncl i ρ P]
    congr 1
    ext q
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    refine forall_congr' fun j => ⟨fun h e => h ⟨(q.1, 0), rfl, Prod.ext rfl e.symm⟩, ?_⟩
    rintro h ⟨z, hz, rfl⟩
    exact h (congrArg (P.plug j) (hz : z.2 = 0))
  exact (T.isOpenEmbedding_tube i).injective.image_injective h

/-- An inner end, in the coordinates. -/
theorem cableCoords_innerEnd {k : ℕ} (P : PlanePattern k) (j : Fin k) (p : Torus × ℝ) :
    T.cableCoords i ρ P ((T.cableSpace i ρ P).torusEnd (finSumFinEquiv (Sum.inl j)) p) =
      P.plugMap j (coreCoordinates p) :=
  (T.isOpenEmbedding_tube i).injective
    ((T.tube_cableCoords i ρ P _).trans (T.cableIncl_innerEnd i ρ P j p))

/-- The outer end, in the coordinates. -/
theorem cableCoords_outerEnd {k : ℕ} (P : PlanePattern k) (p : Torus × ℝ) :
    T.cableCoords i ρ P ((T.cableSpace i ρ P).torusEnd (T.outerEnd i ρ P) p) =
      outerCoordinates ρ p :=
  (T.isOpenEmbedding_tube i).injective
    ((T.tube_cableCoords i ρ P _).trans (T.cableIncl_outerEnd i ρ P p))

/-- The ends of the pair of pants over those of the two-holed cable space. -/
def pantsEnds : Fin Pants.piece.numEnds ≃ Fin (T.cableSpace i ρ PlanePattern.pants).numEnds :=
  Pants.endIndex.symm.trans <| Equiv.trans
    { toFun := Sum.elim (fun _ => Sum.inl (1 : Fin 2))
        ![Sum.inl (0 : Fin 2), Sum.inr (0 : Fin 1)]
      invFun := Sum.elim ![Sum.inr (0 : Fin 2), Sum.inl (0 : Fin 1)] fun _ => Sum.inr (1 : Fin 2)
      left_inv := by decide
      right_inv := by decide }
    finSumFinEquiv

/-- The coordinates of the tori, over those of the pair of pants. -/
def pantsTorusMap (ε : Bool) (e : Fin Pants.piece.numEnds) : TorusDiffeomorph :=
  Sum.elim (fun _ => torusFlip ε) ![torusFlip ε, torusFlipSwap ε] (Pants.endIndex.symm e)

/-- **A two-holed cable space is a pair of pants times a circle**: an orientation preserving
diffeomorphism matches the outer halves of the ends, the coordinates of the tori flipped. -/
theorem exists_endMatching_pants :
    ∃ (ε : Bool) (F : EndMatching (T.cableSpace i ρ PlanePattern.pants) Pants.piece),
      F.ends = T.pantsEnds i ρ ∧ F.torusMap = pantsTorusMap ε := by
  classical
  obtain ⟨Φ, hΦ, hΦ', hΦs, hfar, hmid, hnear⟩ := exists_radialProfile
  set P := PlanePattern.pants
  have hΦd : IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ Φ := fun t => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (Filter.Eventually.of_forall hΦ.contMDiff) ?_
    rw [mfderiv_eq_fderiv, ((hΦ.differentiable (by simp) t).hasDerivAt.hasFDerivAt).fderiv]
    exact show Function.Bijective fun u : ℝ => u * deriv Φ t from
      ⟨fun u v h => mul_right_cancel₀ (hΦ' t).ne' h,
        fun v => ⟨v / deriv Φ t, div_mul_cancel₀ v (hΦ' t).ne'⟩⟩
  -- the radial map of the circle times the plane less zero
  let H : Circle × ℂ → Circle × ℂ :=
    Function.extend coreCoordinates (fun p => coreCoordinates (p.1, Φ p.2)) id
  have hH : ∀ p : Torus × ℝ, H (coreCoordinates p) = coreCoordinates (p.1, Φ p.2) := fun p =>
    injective_coreCoordinates.extend_apply _ _ p
  have hHd : ∀ q : Circle × ℂ, q.2 ≠ 0 →
      IsLocalDiffeomorphAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ H q := by
    intro q hq
    obtain ⟨p, rfl⟩ := range_coreCoordinates.ge hq
    refine Manifold.isLocalDiffeomorphAt_of_comp_right (isLocalDiffeomorph_coreCoordinates p) ?_
    rw [show H ∘ coreCoordinates = coreCoordinates ∘ Prod.map id Φ from funext hH]
    exact IsLocalDiffeomorphAt.comp ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)
      (((Diffeomorph.refl ((𝓡 1).prod (𝓡 1)) Torus ∞).isLocalDiffeomorph.prodMap hΦd) p)
      (isLocalDiffeomorph_coreCoordinates _)
  have hH1 : ∀ (a : Circle) (x : ℂ), 3 / 4 ≤ ‖x‖ → ‖x‖ ≤ 5 / 4 →
      H (a, (1 / 3 : ℝ) • x) = (a, x) := by
    intro a x h₁ h₂
    obtain ⟨⟨⟨a', b⟩, t⟩, hp⟩ := range_coreCoordinates.ge
      (show (((a, (1 / 3 : ℝ) • x) : Circle × ℂ)).2 ≠ 0 from
        smul_ne_zero (by norm_num) (norm_pos_iff.1 (by linarith)))
    have hn := congrArg (fun q : Circle × ℂ => ‖q.2‖) hp
    simp only [norm_snd_coreCoordinates, norm_smul, Real.norm_eq_abs] at hn
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at hn
    have ht : t ∈ Icc (log (12 / 5)) (log 4) := by
      have e : t = -log (1 / 3 * ‖x‖) := by rw [← hn, log_exp, neg_neg]
      constructor
      · rw [e, ← log_inv]
        refine log_le_log (by norm_num) ?_
        rw [le_inv_comm₀ (by norm_num) (by positivity)]
        norm_num
        linarith
      · rw [e, ← log_inv]
        refine log_le_log (by positivity) ?_
        rw [inv_le_comm₀ (by positivity) (by norm_num)]
        linarith
    rw [← hp, hH, hmid t ht]
    refine Prod.ext (congrArg Prod.fst hp :) ?_
    have h2 : exp (-t) • (b : ℂ) = (1 / 3 : ℝ) • x := congrArg Prod.snd hp
    show exp (-(t - log 3)) • (b : ℂ) = x
    rw [neg_sub, sub_eq_add_neg, exp_add, exp_log (by norm_num : (0 : ℝ) < 3), mul_smul, h2,
      smul_smul]
    norm_num
  -- the images of the holes and the range
  have hp0 : pantsPlug 0 0 = 0 := by simp [pantsPlug, Clasper.discShrink_zero]
  have hp1 : pantsPlug 1 0 = (1 / 3 : ℝ) • (1 : ℂ) := by
    simp [pantsPlug, Clasper.discShrink_zero]
  have hrange : range (T.cableCoords i ρ P) =
      {q : Circle × ℂ | q.2 ≠ 0 ∧ q.2 ≠ (1 / 3 : ℝ) • (1 : ℂ)} := by
    rw [T.range_cableCoords]
    ext q
    show (∀ j : Fin 2, q.2 ≠ pantsPlug j 0) ↔ _
    rw [Fin.forall_fin_two, hp0, hp1]
    rfl
  have hHone : ∀ a : Circle, H (a, (1 / 3 : ℝ) • (1 : ℂ)) = (a, 1) := fun a =>
    hH1 a 1 (by norm_num) (by norm_num)
  have hHinj : ∀ q q' : Circle × ℂ, q.2 ≠ 0 → q'.2 ≠ 0 → H q = H q' → q = q' := by
    intro q q' hq hq' h
    obtain ⟨p, rfl⟩ := range_coreCoordinates.ge hq
    obtain ⟨p', rfl⟩ := range_coreCoordinates.ge hq'
    rw [hH, hH] at h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (injective_coreCoordinates h)
    rw [show p = p' from Prod.ext h₁ ((strictMono_of_deriv_pos hΦ').injective h₂)]
  have hHne : ∀ q : Circle × ℂ, q.2 ≠ 0 → (H q).2 ≠ 0 := fun q hq => by
    obtain ⟨p, rfl⟩ := range_coreCoordinates.ge hq
    rw [hH]
    exact snd_coreCoordinates_ne_zero _
  have hHne1 : ∀ q : Circle × ℂ, q.2 ≠ 0 → q.2 ≠ (1 / 3 : ℝ) • (1 : ℂ) → (H q).2 ≠ 1 := by
    intro q hq hq1 h
    refine hq1 (congrArg Prod.snd (hHinj q ((H q).1, _) hq ?_ ?_))
    · exact smul_ne_zero (by norm_num) one_ne_zero
    · rw [hHone]
      exact Prod.ext rfl h
  let W := T.cableCoords i ρ P
  have hW : ∀ u, (W u).2 ≠ 0 ∧ (W u).2 ≠ (1 / 3 : ℝ) • (1 : ℂ) := fun u =>
    hrange.le (mem_range_self u)
  have hgd : IsLocalDiffeomorph (𝓡 3) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ (H ∘ W) := fun u =>
    IsLocalDiffeomorphAt.comp ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Circle × ℂ)
      (T.isLocalDiffeomorph_cableCoords i ρ P u) (hHd _ (hW u).1)
  have hfl : ∀ ε q, fibreFlip ε (fibreFlip ε q) = q := fun ε q => by
    cases ε <;> simp [fibreFlip]
  have hrange' : range (H ∘ W) = {q : Circle × ℂ | q.2 ≠ 0 ∧ q.2 ≠ 1} := by
    refine Subset.antisymm (range_subset_iff.2 fun u =>
      ⟨hHne _ (hW u).1, hHne1 _ (hW u).1 (hW u).2⟩) ?_
    rintro q ⟨h0, h1⟩
    obtain ⟨p, rfl⟩ := range_coreCoordinates.ge h0
    obtain ⟨t, ht⟩ := hΦs p.2
    have hHq : H (coreCoordinates (p.1, t)) = coreCoordinates p := by
      rw [hH]
      exact congrArg coreCoordinates (Prod.ext rfl ht)
    obtain ⟨u, hu⟩ := hrange.ge (show coreCoordinates (p.1, t) ∈
        {q : Circle × ℂ | q.2 ≠ 0 ∧ q.2 ≠ (1 / 3 : ℝ) • (1 : ℂ)} from
      ⟨snd_coreCoordinates_ne_zero _, fun h => h1 <| by
        rw [show coreCoordinates (p.1, t) =
          ((coreCoordinates (p.1, t)).1, (1 / 3 : ℝ) • (1 : ℂ)) from Prod.ext rfl h, hHone]
          at hHq
        exact congrArg Prod.snd hHq.symm⟩)
    exact ⟨u, (congrArg H hu).trans hHq⟩
  obtain ⟨ε, D, hDo, hD⟩ := Pants.exists_diffeomorph_of_range (H ∘ W) hgd
    (fun u v h => (T.isOpenEmbedding_cableCoords i ρ P).injective
      (hHinj _ _ (hW u).1 (hW v).1 h)) hrange'
  refine ⟨ε,
    { diffeo := D
      preserves := hDo
      ends := T.pantsEnds i ρ
      torusMap := pantsTorusMap ε
      diffeo_torusEnd := ?_ }, rfl, rfl⟩
  · intro e q s hs
    apply Pants.injective_plane
    rw [hD]
    show fibreFlip ε (H (W _)) = _
    have htf : ∀ r : Torus, torusFlip ε (torusFlip ε r) = r := fun r => by
      cases ε
      · rfl
      · exact Prod.ext (inv_inv r.1) rfl
    obtain ⟨x, rfl⟩ := Pants.endIndex.surjective e
    have hidx : Pants.endIndex.symm (Pants.endIndex x) = x := Pants.endIndex.symm_apply_apply x
    rcases x with x | x
    · obtain rfl : x = 0 := Subsingleton.elim _ _
      rw [show T.pantsEnds i ρ (Pants.endIndex (Sum.inl 0)) = finSumFinEquiv (Sum.inl (1 : Fin 2))
          by rw [pantsEnds, Equiv.trans_apply, Pants.endIndex.symm_apply_apply]; rfl,
        show pantsTorusMap ε (Pants.endIndex (Sum.inl 0)) = torusFlip ε by simp [pantsTorusMap],
        Pants.plane_tubeEnd, T.cableCoords_innerEnd]
      have hb := norm_pantsPlug_one_bounds (coreCoordinates (torusFlip ε q, s)).2
      set w := (coreCoordinates (torusFlip ε q, s)).2
      show fibreFlip ε (H ((torusFlip ε q).1, pantsPlug 1 w)) = _
      have e3 : pantsPlug 1 w = (1 / 3 : ℝ) • ((3 : ℝ) • pantsPlug 1 w) := by
        rw [smul_smul]
        norm_num
      rw [e3, hH1 _ _ (by rw [norm_smul]; norm_num; linarith [hb.1])
        (by rw [norm_smul]; norm_num; linarith [hb.2]), smul_pantsPlug_one (torusFlip ε q).1]
      show (_, (Pants.tubeModel ((torusFlip ε q).1, w)).2) = _
      exact Prod.ext (congrArg Prod.fst (htf q) :) (by cases ε <;> rfl)
    obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
    · rw [show T.pantsEnds i ρ (Pants.endIndex (Sum.inr 0)) = finSumFinEquiv (Sum.inl (0 : Fin 2))
          by rw [pantsEnds, Equiv.trans_apply, Pants.endIndex.symm_apply_apply]; rfl,
        show pantsTorusMap ε (Pants.endIndex (Sum.inr 0)) = torusFlip ε by simp [pantsTorusMap],
        Pants.plane_zeroEnd, T.cableCoords_innerEnd]
      have hplug : P.plugMap 0 (coreCoordinates (torusFlip ε q, s)) =
          coreCoordinates (torusFlip ε q, log 4 + log (1 + exp (2 * s)) / 2) := by
        refine Prod.ext rfl ?_
        show (1 / 4 : ℝ) • Clasper.discShrink (exp (-s) • ((torusFlip ε q).2 : ℂ)) =
          exp (-(log 4 + log (1 + exp (2 * s)) / 2)) • ((torusFlip ε q).2 : ℂ)
        rw [Clasper.discShrink, OpenPartialHomeomorph.univUnitBall_apply, norm_smul,
          Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_exp, smul_smul, smul_smul]
        congr 1
        rw [neg_add, exp_add, exp_neg (log 4), exp_log (by norm_num : (0 : ℝ) < 4),
          exp_neg (log _ / 2), exp_half, exp_log (by positivity : (0 : ℝ) < 1 + exp (2 * s))]
        rw [show (1 : ℝ) + exp (2 * s) = exp s ^ 2 * (1 + exp (-s) ^ 2) by
          rw [exp_neg, two_mul, exp_add]; field_simp; ring,
          sqrt_mul (sq_nonneg _), sqrt_sq (exp_pos s).le, exp_neg]
        field_simp
      rw [hplug, hH, fibreFlip_coreCoordinates, htf, hnear s hs]
    · rw [show T.pantsEnds i ρ (Pants.endIndex (Sum.inr 1)) = T.outerEnd i ρ PlanePattern.pants
          by rw [pantsEnds, Equiv.trans_apply, Pants.endIndex.symm_apply_apply]; rfl,
        show pantsTorusMap ε (Pants.endIndex (Sum.inr 1)) = torusFlipSwap ε by
          simp [pantsTorusMap]]
      obtain ⟨a, b⟩ := q
      rw [Pants.plane_farEnd, T.cableCoords_outerEnd, outerCoordinates_apply, hH,
        fibreFlip_coreCoordinates]
      dsimp only
      rw [ρ.apply_of_nonpos _ (neg_nonpos.2 hs), hfar s hs,
        show torusFlip ε (torusFlipSwap ε (a, b)) = (b, a) from htf (b, a)]

end TorusTubes

end SeibergWitten.TorsionSide

end
