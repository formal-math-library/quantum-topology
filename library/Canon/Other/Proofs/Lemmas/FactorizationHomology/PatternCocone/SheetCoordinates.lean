import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.RoundDiscs
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Logarithmic coordinates in the sheets about a family

Near a family, round discs are given by their centres and the logarithms of their factors, and
families with two points in the first sheet by a point in each sheet, the logarithm of the chord to
the second point of the first sheet and logarithms of the framings. Both spaces of coordinates are
convex, so paths in them with the same ends give homotopic paths of families.

## Main definitions

* `Canon.GluingPattern.PointFamily.scaleHomotopy`: framings scaled by positive factors.
* `Canon.GluingPattern.PairCoords`, `Canon.GluingPattern.pairFamily`: families with a pair.
* `Canon.GluingPattern.DiscCoords`, `Canon.GluingPattern.coordDiscs`: round discs.

## Main results

* `Canon.GluingPattern.homotopic_pairFamily`: paths with the same ends in pair coordinates give
  homotopic paths of families.
* `Canon.GluingPattern.homotopic_shadow_pair`: the shadow of two discs in the first round disc moves
  as the family of its coordinates.
-/

open Set Topology Filter Complex Metric
open scoped unitInterval

noncomputable section

namespace Canon.GluingPattern

variable {n : ℕ} (P : GluingPattern n) {r : ℕ}

theorem log_lt_log_div {R : ℝ} {k : ℝ} (hR : 0 < R) (hk : 0 < k) {l : ℂ}
    (h : l.re < Real.log (R / k)) : ‖exp l‖ < R / k := by
  rw [norm_exp]
  exact (Real.lt_log_iff_exp_lt (div_pos hR hk)).1 h

/-- Families with the same points and positively proportional framings are joined by moving the
framings straight. -/
def PointFamily.scaleHomotopy {Z : Type*} [TopologicalSpace Z] (f g : C(Z, P.PointFamily r))
    (hp : ∀ z i, (g z).point i = (f z).point i)
    (hf : ∀ z i, ∃ t : ℝ, 0 < t ∧ (g z).framing i = t * (f z).framing i) :
    f.Homotopy g where
  toFun x := ⟨fun i => ((f x.2).point i,
      ((1 - (x.1 : ℝ) : ℝ) : ℂ) * (f x.2).framing i + ((x.1 : ℝ) : ℂ) * (g x.2).framing i),
    (f x.2).2.1, fun i => by
      obtain ⟨t, ht, h⟩ := hf x.2 i
      obtain ⟨h₀, h₁⟩ := x.1.2
      simp only [h, ← mul_assoc, ← ofReal_mul, ← add_mul, ← ofReal_add]
      refine mul_ne_zero (ofReal_ne_zero.2 (ne_of_gt ?_)) ((f x.2).2.2 i)
      rcases h₀.eq_or_lt with e | e
      · simp [← e]
      · exact add_pos_of_nonneg_of_pos (by linarith) (mul_pos e ht)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => Continuous.prodMk ?_ ?_) _
    · exact (PointFamily.continuous_point i).comp (f.continuous.comp continuous_snd)
    · exact ((continuous_ofReal.comp (continuous_const.sub
        (continuous_subtype_val.comp continuous_fst))).mul
          ((PointFamily.continuous_framing i).comp (f.continuous.comp continuous_snd))).add
        ((continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
          ((PointFamily.continuous_framing i).comp (g.continuous.comp continuous_snd)))
  map_zero_left z := Subtype.ext (funext fun i => Prod.ext rfl (by simp))
  map_one_left z := Subtype.ext (funext fun i => Prod.ext (hp z i).symm (by simp))

/-- Paths with the same ends in a convex set of coordinates are homotopic. -/
theorem homotopic_of_convex {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] {s : Set V} (hs : Convex ℝ s) {x y : s}
    (p q : Path x y) : p.Homotopic q := by
  have : ContractibleSpace s := hs.contractibleSpace ⟨x, x.2⟩
  exact SimplyConnectedSpace.paths_homotopic p q

/-- The coordinates of families with a pair in the first sheet about a family: a point in each
sheet, the logarithm of the chord, and logarithms of the framings. -/
def pairCoordSet (c : P.PointFamily (r + 1)) :
    Set ((Fin (r + 1) → ℂ) × ℂ × (Fin (r + 2) → ℂ)) :=
  {w | (∀ i, w.1 i ∈ ball (P.develop (c.point i)) (3 * P.room c / 4)) ∧
    w.2.1.re < Real.log (P.room c / 4)}

theorem convex_pairCoordSet (c : P.PointFamily (r + 1)) : Convex ℝ (P.pairCoordSet c) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i => convex_ball _ _ (hx.1 i) (hy.1 i) ha hb hab, ?_⟩
  simpa using convex_Iio (Real.log (P.room c / 4)) hx.2 hy.2 ha hb hab

/-- Coordinates of families with a pair. -/
abbrev PairCoords (c : P.PointFamily (r + 1)) : Type := P.pairCoordSet c

/-- The developed coordinates of the points of a family with a pair. -/
def pairPoints {c : P.PointFamily (r + 1)} (w : P.PairCoords c) : Fin (r + 2) → ℂ :=
  Fin.cons (w.1.1 0) (Fin.cons (w.1.1 0 + exp w.1.2.1) fun i => w.1.1 i.succ)

theorem pairPoints_mem_ball {c : P.PointFamily (r + 1)} (w : P.PairCoords c) (j : Fin (r + 2)) :
    P.pairPoints w j ∈
      ball (P.develop (c.point ((DiscConfiguration.pair r).target j))) (P.room c) := by
  have hR := (P.isRoom_room c).pos
  have hb : ball (P.develop (c.point ((DiscConfiguration.pair r).target j))) (3 * P.room c / 4) ⊆
      ball _ (P.room c) := ball_subset_ball (by linarith)
  refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) j
  · exact ball_subset_ball (by linarith) (w.2.1 0)
  · refine mem_ball.2 ((dist_triangle _ (w.1.1 0) _).trans_lt ?_)
    simp only [pairPoints, Fin.cons_succ, Fin.cons_zero, dist_self_add_left]
    have h := log_lt_log_div hR four_pos w.2.2
    have := mem_ball.1 (w.2.1 0)
    simp only [DiscConfiguration.pair, Fin.cons_succ, id_eq]
    linarith
  · exact ball_subset_ball (by linarith) (w.2.1 i.succ)

/-- The coordinates as points in the sheets. -/
def pairSheetPoints (c : P.PointFamily (r + 1)) :
    C(P.PairCoords c, P.SheetPoints c (DiscConfiguration.pair r).target) where
  toFun w := ⟨fun j => (P.pairPoints w j, exp (w.1.2.2 j)), P.pairPoints_mem_ball w,
    fun j j' h e => by
      revert h e
      refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) j <;>
        refine Fin.cases ?_ (Fin.cases ?_ fun i' => ?_) j' <;>
        simp +contextual [DiscConfiguration.pair, pairPoints, exp_ne_zero,
          (Fin.succ_ne_zero _).symm],
    fun j => exp_ne_zero _⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun j => Continuous.prodMk ?_ (by fun_prop)) _
    unfold pairPoints
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) j <;> simp only
        [Fin.cons_zero, Fin.cons_succ] <;>
      fun_prop

/-- The families with a pair given by coordinates. -/
def pairFamily (c : P.PointFamily (r + 1)) : C(P.PairCoords c, P.PointFamily (r + 2)) :=
  (P.developFamily c (DiscConfiguration.pair r).target).comp (P.pairSheetPoints c)

/-- Paths with the same ends in pair coordinates give homotopic paths of families. -/
theorem homotopic_pairFamily {c : P.PointFamily (r + 1)} {x y : P.PairCoords c}
    (p q : Path x y) :
    (p.map (P.pairFamily c).continuous).Homotopic (q.map (P.pairFamily c).continuous) :=
  (homotopic_of_convex (P.convex_pairCoordSet c) p q).map _

/-- The coordinates of round discs about a family: the centres and logarithms of the factors. -/
def discCoordSet (c : P.PointFamily (r + 1)) : Set ((Fin (r + 1) → ℂ) × (Fin (r + 1) → ℂ)) :=
  {z | ∀ i, z.1 i ∈ ball (P.develop (c.point i)) (P.room c / 2) ∧
    (z.2 i).re < Real.log (P.room c / 8)}

/-- Coordinates of round discs. -/
abbrev DiscCoords (c : P.PointFamily (r + 1)) : Type := P.discCoordSet c

/-- The discs given by coordinates. -/
def coordDiscs (c : P.PointFamily (r + 1)) :
    C(P.DiscCoords c, DiscEmbeddings P.orientation (r + 1)) :=
  (P.roundFamily c).comp
    ⟨fun z => ⟨fun i => (z.1.1 i, exp (z.1.2 i)), fun i => ⟨exp_ne_zero _, by
        have h := log_lt_log_div (P.isRoom_room c).pos (by norm_num : (0 : ℝ) < 8) (z.2 i).2
        have := mem_ball.1 (z.2 i).1
        have := (P.isRoom_room c).pos
        show dist _ _ + ‖exp (z.1.2 i)‖ ≤ _
        linarith⟩⟩,
      Continuous.subtype_mk (by fun_prop) _⟩

theorem isRound_coordDiscs {c : P.PointFamily (r + 1)} (z : P.DiscCoords c) :
    P.IsRound (P.coordDiscs c z) fun i => exp (z.1.2 i) :=
  P.isRound_roundFamily c _

theorem centres_coordDiscs {c : P.PointFamily (r + 1)} (z : P.DiscCoords c) (i : Fin (r + 1)) :
    (P.coordDiscs c z).centres i = (P.developChart (c.point i)).symm (z.1.1 i) :=
  P.centres_roundFamily c _ i

/-- The pair coordinates of the two halves of the first of round discs and the others. -/
def halvesCoords (c : P.PointFamily (r + 1)) : C(P.DiscCoords c, P.PairCoords c) where
  toFun z := ⟨(Fin.cons (z.1.1 0 - exp (z.1.2 0) / 2) fun i => z.1.1 i.succ, z.1.2 0,
      Fin.cons (z.1.2 0) z.1.2), fun i => by
        have hR := (P.isRoom_room c).pos
        refine Fin.cases ?_ (fun j => ?_) i
        · have h := log_lt_log_div hR (by norm_num : (0 : ℝ) < 8) (z.2 0).2
          refine mem_ball.2 ((dist_triangle _ (z.1.1 0) _).trans_lt ?_)
          have := mem_ball.1 (z.2 0).1
          simp only [Fin.cons_zero, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_div,
            RCLike.norm_ofNat] at this ⊢
          linarith [norm_nonneg (exp (z.1.2 0))]
        · simp only [Fin.cons_succ]
          exact ball_subset_ball (by linarith) (z.2 j.succ).1,
      (z.2 0).2.trans (Real.log_lt_log (by linarith [(P.isRoom_room c).pos])
        (by linarith [(P.isRoom_room c).pos]))⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (continuous_pi fun i => ?_)
      (Continuous.prodMk (by fun_prop) (continuous_pi fun i => ?_))) _
    · refine Fin.cases ?_ (fun j => ?_) i <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> fun_prop
    · refine Fin.cases ?_ (fun j => ?_) i <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> fun_prop

theorem pairPoints_halvesCoords {c : P.PointFamily (r + 1)} (z : P.DiscCoords c) (j : Fin (r + 2)) :
    P.pairPoints (P.halvesCoords c z) j = z.1.1 ((DiscConfiguration.pair r).target j) +
      exp (z.1.2 ((DiscConfiguration.pair r).target j)) * (DiscConfiguration.pair r).centre j := by
  refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) j <;>
    simp [pairPoints, halvesCoords, DiscConfiguration.pair] <;> ring

/-- The shadow of the two halves of the first of round discs, as a map of the coordinates. -/
def shadowPair (c : P.PointFamily (r + 1)) : C(P.DiscCoords c, P.PointFamily (r + 2)) :=
  (P.shadow (r + 2)).comp ((DiscConfiguration.pair r).precomp.comp (P.coordDiscs c))

/-- The shadow of the halves of the first round disc moves as the family of its coordinates. -/
def shadowPairHomotopy (c : P.PointFamily (r + 1)) :
    (P.shadowPair c).Homotopy ((P.pairFamily c).comp (P.halvesCoords c)) :=
  PointFamily.scaleHomotopy P _ _
    (fun z j => by
      show (P.developChart _).symm (P.pairPoints (P.halvesCoords c z) j) =
        (P.developChart (c.point ((DiscConfiguration.pair r).target j))).symm
          (z.1.1 ((DiscConfiguration.pair r).target j) +
            exp (z.1.2 ((DiscConfiguration.pair r).target j)) *
              ((DiscConfiguration.pair r).centre j +
                (DiscConfiguration.pair r).scale j * planeDiscCentre.1))
      rw [P.pairPoints_halvesCoords, show (planeDiscCentre : ℂ) = 0 from rfl, mul_zero, add_zero])
    fun z j => by
      obtain ⟨t, ht, h⟩ :=
        ((P.isRound_coordDiscs z).precomp (DiscConfiguration.pair r)).exists_shadow_framing j
      obtain ⟨k, hk, hs⟩ : ∃ k : ℝ, 0 < k ∧ (DiscConfiguration.pair r).scale j = (k : ℂ) := by
        refine Fin.cases ⟨1 / 2, by norm_num, ?_⟩
          (Fin.cases ⟨1 / 2, by norm_num, ?_⟩ fun i => ⟨1, one_pos, ?_⟩) j <;>
          simp [DiscConfiguration.pair]
      refine ⟨(t * k)⁻¹, inv_pos.2 (mul_pos ht hk), ?_⟩
      have e : (P.halvesCoords c z).1.2.2 j = z.1.2 ((DiscConfiguration.pair r).target j) := by
        refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_) j <;>
          simp [halvesCoords, DiscConfiguration.pair]
      show exp ((P.halvesCoords c z).1.2.2 j) =
        _ * (P.shadow (r + 2) ((DiscConfiguration.pair r).precomp (P.coordDiscs c z))).framing j
      rw [h, hs, e]
      push_cast
      field_simp [ofReal_ne_zero.2 ht.ne', ofReal_ne_zero.2 hk.ne']

/-- The shadow of the two halves of the first of round discs moves as the family of its
coordinates. -/
theorem homotopic_shadow_pair {c : P.PointFamily (r + 1)} {x y : P.DiscCoords c} (p : Path x y) :
    ((p.map (P.shadowPair c).continuous).trans ((P.shadowPairHomotopy c).evalAt y)).Homotopic
      (((P.shadowPairHomotopy c).evalAt x).trans
        (p.map ((P.pairFamily c).comp (P.halvesCoords c)).continuous)) :=
  Path.Homotopic.map_trans_evalAt (P.shadowPairHomotopy c) p

end Canon.GluingPattern

end
