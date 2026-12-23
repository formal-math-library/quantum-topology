import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.DiscLift
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.UprightPair

/-!
# From two halves of a round disc to the upright pair

The shadow of the halves of the first of round discs about a family is joined to the upright pair
by turning their chord straight in the logarithm, from the argument of the framing to that of the
upright chord. Up to homotopy this does not depend on the sheets used or on the branch of the
logarithm, and it carries motions of the round discs to paths with the same coordinates at their
ends.

## Main definitions

* `Canon.GluingPattern.IsUprightIn`: families with short upright pairs in sheets about a family.
* `Canon.GluingPattern.uprightRoute`: the path from the shadow of the halves to the upright pair.

## Main results

* `Canon.GluingPattern.uprightRoute_natural`: the routes carry the motions of the discs.
* `Canon.GluingPattern.uprightRoute_centre`: they do not depend on the sheets.
-/

open Set Topology Filter Complex Metric
open scoped unitInterval

noncomputable section

namespace Canon.GluingPattern

variable {n : ℕ} (P : GluingPattern n) {r : ℕ}

/-- The points of a family are in sheets about another one and so is the point just above the
first, which is a valid upright pair. -/
structure IsUprightIn (c y : P.PointFamily (r + 1)) (ε : ℝ) : Prop where
  /-- The length is one of an upright pair. -/
  length : P.IsUprightLength y ε
  /-- The points are in the sheets. -/
  mem_source : ∀ i, y.point i ∈ (P.developChart (c.point i)).source
  /-- They are near the middles of the sheets. -/
  dist_lt : ∀ i, dist (P.develop (y.point i)) (P.develop (c.point i)) < P.room c / 2
  /-- The point above the first is in the first sheet. -/
  lift_mem_source : P.liftPoint (y.point 0) ε ∈ (P.developChart (c.point 0)).source
  /-- It is near the first point. -/
  dist_lift_lt : dist (P.develop (P.liftPoint (y.point 0) ε)) (P.develop (y.point 0)) < P.room c / 4

variable {P}

theorem IsUprightIn.developChart_symm {c y : P.PointFamily (r + 1)} {ε : ℝ}
    (h : P.IsUprightIn c y ε) (i : Fin (r + 1)) :
    (P.developChart (c.point i)).symm (P.develop (y.point i)) = y.point i := by
  rw [P.coe_developChart (c.point i)]
  exact (P.developChart _).left_inv (h.mem_source i)

variable (P)

/-- The chord of the upright pair in the developed coordinate. -/
def uprightChord (y : P.PointFamily (r + 1)) (ε : ℝ) : ℂ :=
  P.develop (P.liftPoint (y.point 0) ε) - P.develop (y.point 0)

theorem uprightChord_im_pos {y : P.PointFamily (r + 1)} {ε : ℝ} (h : P.IsUprightLength y ε) :
    0 < (P.uprightChord y ε).im :=
  P.im_develop_liftPoint_pos _ h.1.1 h.1.2

theorem uprightChord_mem_slitPlane {y : P.PointFamily (r + 1)} {ε : ℝ}
    (h : P.IsUprightLength y ε) : P.uprightChord y ε ∈ slitPlane :=
  Or.inr (P.uprightChord_im_pos h).ne'

/-- Logarithms of the framings. -/
def IsFramingLog (y : P.PointFamily (r + 1)) (Λ : Fin (r + 1) → ℂ) : Prop :=
  ∀ i, exp (Λ i) = y.framing i

theorem isFramingLog_log (y : P.PointFamily (r + 1)) :
    P.IsFramingLog y fun i => log (y.framing i) :=
  fun i => exp_log (y.2.2 i)

theorem exp_sub_log_eq_one {y : P.PointFamily (r + 1)} {Λ : Fin (r + 1) → ℂ}
    (hΛ : P.IsFramingLog y Λ) : exp (Λ 0 - log (y.framing 0)) = 1 := by
  rw [exp_sub, hΛ 0, exp_log (y.2.2 0), div_self (y.2.2 0)]

theorem re_sub_log_eq_zero {y : P.PointFamily (r + 1)} {Λ : Fin (r + 1) → ℂ}
    (hΛ : P.IsFramingLog y Λ) : (Λ 0 - log (y.framing 0)).re = 0 :=
  (Real.exp_eq_one_iff (Λ 0 - log (y.framing 0)).re).1
    (by rw [← norm_exp, P.exp_sub_log_eq_one hΛ, norm_one])

/-- The coordinates of the upright pair with given logarithms of the framings. The chord is turned
by as many full turns as the first logarithm is away from the principal one. -/
def uprightCoords {c y : P.PointFamily (r + 1)} {ε : ℝ} (h : P.IsUprightIn c y ε)
    {Λ : Fin (r + 1) → ℂ} (hΛ : P.IsFramingLog y Λ) : P.PairCoords c :=
  ⟨(fun i => P.develop (y.point i), log (P.uprightChord y ε) + (Λ 0 - log (y.framing 0)),
      Fin.cons (Λ 0) Λ), fun i =>
    mem_ball.2 ((h.dist_lt i).trans_le (by linarith [(P.isRoom_room c).pos])), by
      rw [add_re, P.re_sub_log_eq_zero hΛ, add_zero, log_re]
      refine Real.log_lt_log (norm_pos_iff.2 (slitPlane_ne_zero
        (P.uprightChord_mem_slitPlane h.length))) ?_
      rw [uprightChord, ← dist_eq_norm]
      exact h.dist_lift_lt⟩

theorem pairFamily_uprightCoords {c y : P.PointFamily (r + 1)} {ε : ℝ} (h : P.IsUprightIn c y ε)
    {Λ : Fin (r + 1) → ℂ} (hΛ : P.IsFramingLog y Λ) :
    P.pairFamily c (P.uprightCoords h hΛ) = P.upright y ε h.length := by
  have h₁ : exp (log (P.uprightChord y ε) + (Λ 0 - log (y.framing 0))) = P.uprightChord y ε := by
    rw [exp_add, P.exp_sub_log_eq_one hΛ, mul_one,
      exp_log (slitPlane_ne_zero (P.uprightChord_mem_slitPlane h.length))]
  have h₂ : (P.developChart (c.point 0)).symm (P.develop (y.point 0) +
      exp (log (P.uprightChord y ε) + (Λ 0 - log (y.framing 0)))) =
        P.liftPoint (y.point 0) ε := by
    rw [h₁, uprightChord, add_sub_cancel, P.coe_developChart (c.point 0)]
    exact (P.developChart _).left_inv h.lift_mem_source
  refine Subtype.ext (funext fun j => ?_)
  refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) j
  · exact Prod.ext (h.developChart_symm 0) (hΛ 0)
  · exact Prod.ext h₂ (hΛ 0)
  · exact Prod.ext (h.developChart_symm i.succ) (hΛ i.succ)

/-- The coordinates of round discs at the points with given factor length and arguments. -/
def uprightDiscCoords {c y : P.PointFamily (r + 1)} {ε : ℝ} (h : P.IsUprightIn c y ε) {κ : ℝ}
    (hκ : κ < Real.log (P.room c / 8)) (Λ : Fin (r + 1) → ℂ) : P.DiscCoords c :=
  ⟨(fun i => P.develop (y.point i), fun i => (κ : ℂ) + ((Λ i).im : ℂ) * Complex.I),
    fun i => ⟨mem_ball.2 (h.dist_lt i), by simpa using hκ⟩⟩

/-- The straight path between two pair coordinates. -/
def coordSegment {c : P.PointFamily (r + 1)} (x y : P.PairCoords c) : Path x y where
  toFun s := ⟨(1 - (s : ℝ)) • x.1 + (s : ℝ) • y.1,
    P.convex_pairCoordSet c x.2 y.2 (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _)⟩
  continuous_toFun := by fun_prop
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

theorem coe_coordSegment {c : P.PointFamily (r + 1)} (x y : P.PairCoords c) (s : I) :
    (P.coordSegment x y s).1 = (1 - (s : ℝ)) • x.1 + (s : ℝ) • y.1 :=
  rfl

/-- The path from the shadow of the halves of the first round disc to the upright pair. -/
def uprightRoute {c y : P.PointFamily (r + 1)} {ε : ℝ} (h : P.IsUprightIn c y ε) {κ : ℝ}
    (hκ : κ < Real.log (P.room c / 8)) {Λ : Fin (r + 1) → ℂ} (hΛ : P.IsFramingLog y Λ) :
    Path (P.shadowPair c (P.uprightDiscCoords h hκ Λ)) (P.upright y ε h.length) :=
  (((P.shadowPairHomotopy c).evalAt _).trans
    ((P.coordSegment (P.halvesCoords c (P.uprightDiscCoords h hκ Λ))
      (P.uprightCoords h hΛ)).map (P.pairFamily c).continuous)).cast rfl
        (P.pairFamily_uprightCoords h hΛ).symm

/-- The routes carry a motion of the round discs to any path of pairs with the same ends. -/
theorem uprightRoute_natural {c y y' : P.PointFamily (r + 1)} {ε ε' : ℝ}
    (h₀ : P.IsUprightIn c y ε) (h₁ : P.IsUprightIn c y' ε') {κ₀ κ₁ : ℝ}
    (hκ₀ : κ₀ < Real.log (P.room c / 8)) (hκ₁ : κ₁ < Real.log (P.room c / 8))
    {Λ₀ Λ₁ : Fin (r + 1) → ℂ} (hΛ₀ : P.IsFramingLog y Λ₀) (hΛ₁ : P.IsFramingLog y' Λ₁)
    (p : Path (P.uprightDiscCoords h₀ hκ₀ Λ₀) (P.uprightDiscCoords h₁ hκ₁ Λ₁))
    (w : Path (P.uprightCoords h₀ hΛ₀) (P.uprightCoords h₁ hΛ₁)) :
    ((p.map (P.shadowPair c).continuous).trans (P.uprightRoute h₁ hκ₁ hΛ₁)).Homotopic
      ((P.uprightRoute h₀ hκ₀ hΛ₀).trans ((w.map (P.pairFamily c).continuous).cast
        (P.pairFamily_uprightCoords h₀ hΛ₀).symm (P.pairFamily_uprightCoords h₁ hΛ₁).symm)) := by
  have H : ((p.map (P.shadowPair c).continuous).trans
      (((P.shadowPairHomotopy c).evalAt _).trans
        ((P.coordSegment (P.halvesCoords c (P.uprightDiscCoords h₁ hκ₁ Λ₁))
          (P.uprightCoords h₁ hΛ₁)).map (P.pairFamily c).continuous))).Homotopic
      ((((P.shadowPairHomotopy c).evalAt _).trans
        ((P.coordSegment (P.halvesCoords c (P.uprightDiscCoords h₀ hκ₀ Λ₀))
          (P.uprightCoords h₀ hΛ₀)).map (P.pairFamily c).continuous)).trans
        (w.map (P.pairFamily c).continuous)) := by
    refine (Path.Homotopic.symm ⟨Path.Homotopy.transAssoc _ _ _⟩).trans ?_
    refine Path.Homotopic.trans (Path.Homotopic.hcomp (P.homotopic_shadow_pair p)
      (Path.Homotopic.refl _)) ?_
    refine Path.Homotopic.trans ⟨Path.Homotopy.transAssoc _ _ _⟩ ?_
    refine Path.Homotopic.trans ?_ (Path.Homotopic.symm ⟨Path.Homotopy.transAssoc _ _ _⟩)
    refine Path.Homotopic.hcomp (Path.Homotopic.refl _) ?_
    have := P.homotopic_pairFamily
      (c := c) ((p.map (P.halvesCoords c).continuous).trans (P.coordSegment _ _))
      ((P.coordSegment (P.halvesCoords c (P.uprightDiscCoords h₀ hκ₀ Λ₀))
        (P.uprightCoords h₀ hΛ₀)).trans w)
    rwa [Path.map_trans, Path.map_trans] at this
  refine Eq.mp (congrArg₂ Path.Homotopic ?_ ?_)
    (H.pathCast rfl (P.pairFamily_uprightCoords h₁ hΛ₁).symm) <;>
      ext t <;> simp [uprightRoute, Path.trans_apply]

/-- The factors do not depend on the branches of the logarithms. -/
theorem exp_mul_im_eq {y : P.PointFamily (r + 1)} {Λ Λ' : Fin (r + 1) → ℂ} {κ : ℝ}
    (hΛ : P.IsFramingLog y Λ) (hΛ' : P.IsFramingLog y Λ') (i : Fin (r + 1)) :
    exp ((κ : ℂ) + ((Λ i).im : ℂ) * Complex.I) = exp ((κ : ℂ) + ((Λ' i).im : ℂ) * Complex.I) := by
  have hi := (hΛ i).trans (hΛ' i).symm
  have hre : (Λ i).re = (Λ' i).re := by
    have := congrArg (fun z : ℂ => ‖z‖) hi
    simpa [norm_exp] using this
  rw [← re_add_im (Λ i), ← re_add_im (Λ' i), exp_add, exp_add, hre] at hi
  rw [exp_add, exp_add, mul_left_cancel₀ (exp_ne_zero _) hi]

/-- The discs with given factor length do not depend on the sheets or on the branches of the
logarithms. -/
theorem coordDiscs_uprightDiscCoords {c c' y : P.PointFamily (r + 1)} {ε ε' : ℝ}
    (h : P.IsUprightIn c y ε) (h' : P.IsUprightIn c' y ε') {κ : ℝ}
    (hκ : κ < Real.log (P.room c / 8)) (hκ' : κ < Real.log (P.room c' / 8))
    {Λ Λ' : Fin (r + 1) → ℂ} (hΛ : P.IsFramingLog y Λ) (hΛ' : P.IsFramingLog y Λ') :
    P.coordDiscs c' (P.uprightDiscCoords h' hκ' Λ') =
        P.coordDiscs c (P.uprightDiscCoords h hκ Λ) := by
  refine (P.isRound_coordDiscs _).ext (a := fun i => exp ((κ : ℂ) + ((Λ' i).im : ℂ) * Complex.I))
    ?_ fun i => ?_
  · have := P.isRound_coordDiscs (P.uprightDiscCoords h hκ Λ)
    simpa only [uprightDiscCoords, P.exp_mul_im_eq hΛ hΛ'] using this
  · rw [centres_coordDiscs, centres_coordDiscs]
    exact (h'.developChart_symm i).trans (h.developChart_symm i).symm

/-- The route does not depend on the sheets when they agree about the points. -/
theorem uprightRoute_centre {c c' y : P.PointFamily (r + 1)} {ε δ : ℝ}
    (h : P.IsUprightIn c y ε) (h' : P.IsUprightIn c' y ε) (hδ : 0 < δ)
    (hs : ∀ i, ∀ z ∈ ball (P.develop (y.point i)) δ,
      (P.developChart (c.point i)).symm z = (P.developChart (c'.point i)).symm z)
    (hε : dist (P.develop (P.liftPoint (y.point 0) ε)) (P.develop (y.point 0)) < δ / 2)
    {κ : ℝ} (hκδ : κ < Real.log (δ / 2)) (hκ : κ < Real.log (P.room c / 8))
    (hκ' : κ < Real.log (P.room c' / 8)) {Λ Λ' : Fin (r + 1) → ℂ} (hΛ : P.IsFramingLog y Λ)
    (hΛ' : P.IsFramingLog y Λ') :
    ∃ e : P.shadowPair c' (P.uprightDiscCoords h' hκ' Λ') =
        P.shadowPair c (P.uprightDiscCoords h hκ Λ),
      ∀ t, (P.uprightRoute h hκ hΛ).cast e rfl t = P.uprightRoute h' hκ' hΛ' t := by
  have hexp := P.exp_mul_im_eq (κ := κ) hΛ hΛ'
  have hd := P.coordDiscs_uprightDiscCoords h h' hκ hκ' hΛ hΛ'
  refine ⟨congrArg (fun e => P.shadow (r + 2) ((DiscConfiguration.pair r).precomp e)) hd,
      fun t => ?_⟩
  set z := P.uprightDiscCoords h hκ Λ
  set z' := P.uprightDiscCoords h' hκ' Λ'
  have key : ∀ s : I,
      P.pairFamily c (P.coordSegment (P.halvesCoords c z) (P.uprightCoords h hΛ) s) =
        P.pairFamily c' (P.coordSegment (P.halvesCoords c' z') (P.uprightCoords h' hΛ') s) := by
    intro s
    obtain ⟨k₀, hk₀⟩ := exp_eq_exp_iff_exists_int.1 ((hΛ 0).trans (hΛ' 0).symm)
    set w := P.coordSegment (P.halvesCoords c z) (P.uprightCoords h hΛ) s
    set w' := P.coordSegment (P.halvesCoords c' z') (P.uprightCoords h' hΛ') s
    have h0 : exp ((κ : ℂ) + ((Λ 0).im : ℂ) * Complex.I) =
        exp ((κ : ℂ) + ((Λ' 0).im : ℂ) * Complex.I) := hexp 0
    have hm : w.1.1 = w'.1.1 ∧ exp w.1.2.1 = exp w'.1.2.1 := by
      constructor
      · ext i
        refine Fin.cases ?_ (fun j => ?_) i <;>
          simp only [w, w', coe_coordSegment] <;>
          simp [halvesCoords, uprightCoords, z, z', uprightDiscCoords, h0]
      · refine exp_eq_exp_iff_exists_int.2 ⟨k₀, ?_⟩
        simp only [w, w', coe_coordSegment]
        simp [halvesCoords, uprightCoords, z, z', uprightDiscCoords, hk₀]
        ring
    have hk : κ.exp < δ / 2 := (Real.lt_log_iff_exp_lt (by linarith)).1 hκδ
    have hchord : ‖exp w.1.2.1‖ < δ / 2 := by
      rw [norm_exp]
      refine (Real.lt_log_iff_exp_lt (by linarith)).1 ?_
      have hu : (log (P.uprightChord y ε) + (Λ 0 - log (y.framing 0))).re <
          Real.log (δ / 2) := by
        rw [add_re, P.re_sub_log_eq_zero hΛ, add_zero, log_re]
        refine Real.log_lt_log (norm_pos_iff.2 (slitPlane_ne_zero
          (P.uprightChord_mem_slitPlane h.length))) ?_
        rwa [uprightChord, ← dist_eq_norm]
      have := convex_Iio (Real.log (δ / 2)) hκδ hu (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel _ _)
      simp only [w, coe_coordSegment]
      simpa [halvesCoords, uprightCoords, z, uprightDiscCoords, mul_add] using this
    have hm0 : dist (w.1.1 0) (P.develop (y.point 0)) < δ / 2 := by
      have : w.1.1 0 = P.develop (y.point 0) -
          ((1 - (s : ℝ) : ℝ) : ℂ) * (exp ((κ : ℂ) + ((Λ 0).im : ℂ) * Complex.I) / 2) := by
        simp only [w, coe_coordSegment]
        simp [halvesCoords, uprightCoords, z, uprightDiscCoords]
        ring
      rw [this, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, norm_div, norm_exp,
        norm_real, Real.norm_of_nonneg (sub_nonneg.2 s.2.2)]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, zero_mul, sub_self,
        add_zero, RCLike.norm_ofNat]
      nlinarith [s.2.1, Real.exp_pos κ]
    have hframe : ∀ j, exp (w.1.2.2 j) = exp (w'.1.2.2 j) := by
      have hi : ∀ i, exp ((1 - (s : ℝ) : ℝ) • ((κ : ℂ) + ((Λ i).im : ℂ) * Complex.I) +
          (s : ℝ) • Λ i) = exp ((1 - (s : ℝ) : ℝ) • ((κ : ℂ) + ((Λ' i).im : ℂ) * Complex.I) +
          (s : ℝ) • Λ' i) := fun i => by
        obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 ((hΛ i).trans (hΛ' i).symm)
        refine exp_eq_exp_iff_exists_int.2 ⟨k, ?_⟩
        rw [hk]
        simp only [real_smul, add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_re,
          intCast_re, intCast_im]
        push_cast
        simp
        ring
      intro j
      refine Fin.cases ?_ (fun i => ?_) j <;>
        simp only [w, w', coe_coordSegment] <;>
        simpa [halvesCoords, uprightCoords, z, z', uprightDiscCoords]
          using hi _
    refine Subtype.ext (funext fun j => Prod.ext ?_ (hframe j))
    show (P.developChart _).symm (P.pairPoints w j) = (P.developChart _).symm (P.pairPoints w' j)
    rw [show P.pairPoints w' j = P.pairPoints w j by simp [pairPoints, hm.1, hm.2]]
    refine hs _ _ ?_
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) j
    · exact mem_ball.2 (hm0.trans (by linarith))
    · refine mem_ball.2 ((dist_triangle _ (w.1.1 0) _).trans_lt ?_)
      simp only [pairPoints, Fin.cons_succ, Fin.cons_zero, dist_self_add_left]
      simp only [DiscConfiguration.pair, Fin.cons_succ, id_eq]
      linarith
    · simp only [pairPoints, DiscConfiguration.pair, Fin.cons_succ, id_eq, w, coe_coordSegment]
      simp [halvesCoords, uprightCoords, z, uprightDiscCoords]
      ring_nf
      simp [hδ]
  have hev : ∀ s : I, (P.shadowPairHomotopy c).evalAt z s =
      (P.shadowPairHomotopy c').evalAt z' s := fun s => by
    have h₀ := key 0
    rw [(P.coordSegment _ _).source, (P.coordSegment _ _).source] at h₀
    have h₁ : P.shadowPair c z = P.shadowPair c' z' :=
      congrArg (fun e => P.shadow (r + 2) ((DiscConfiguration.pair r).precomp e)) hd.symm
    refine Subtype.ext (funext fun i => ?_)
    show ((P.shadowPair c z).point i, _ * (P.shadowPair c z).framing i +
        _ * (P.pairFamily c (P.halvesCoords c z)).framing i) = ((P.shadowPair c' z').point i, _)
    rw [h₀, h₁]
    rfl
  show (((P.shadowPairHomotopy c).evalAt z).trans
      ((P.coordSegment (P.halvesCoords c z) (P.uprightCoords h hΛ)).map
        (P.pairFamily c).continuous)) t =
    (((P.shadowPairHomotopy c').evalAt z').trans
      ((P.coordSegment (P.halvesCoords c' z') (P.uprightCoords h' hΛ')).map
        (P.pairFamily c').continuous)) t
  simp only [Path.trans_apply]
  split_ifs
  · exact hev _
  · exact key _

end Canon.GluingPattern

end
