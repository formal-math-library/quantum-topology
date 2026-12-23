import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.ReplaceComponent
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DiscTube
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.FrameField
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.TwistedBand
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.GluedTwist
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Untwisting below a disc

Let the core of `e` run along a fibre of the band `a` where it crosses the core of `a`, and let
the core of `a` bound a disc below. Two twists of the sign of `e` along a thin band about the core
of `a` are undone below the disc at the cost of two turns of the framing, so that the framed link
of the twisted band becomes that of `e.inverse`.

## Main results

* `LayerCollar.exists_isIsotopic_untwist`.
-/

noncomputable section

open Set Function Filter Metric Module Real
open scoped Manifold ContDiff Topology

namespace Canon

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

namespace LayerCollar

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] (c : LayerCollar F)

/-- The core of a band at level zero. -/
def coreCurve (b : SignedBand F) (t : ℝ) : E3 := c.thickBand b 0 ((t, 0), 0)

/-- The direction across a band along its core at level zero. -/
def sideField (b : SignedBand F) (t : ℝ) : E3 :=
  fderiv ℝ (c.thickBand b 0) ((t, 0), 0) ((0, 1), 0)

/-- The direction of the levels along the core of a band at level zero. -/
def upField (b : SignedBand F) (t : ℝ) : E3 :=
  fderiv ℝ (c.thickBand b 0) ((t, 0), 0) ((0, 0), 1)

section

omit [IsManifold (𝓡 2) ∞ F] [T2Space F]

variable (b : SignedBand F)

theorem contDiff_coreCurve : ContDiff ℝ ∞ (c.coreCurve b) :=
  (c.contDiff_thickBand b 0).comp ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)

theorem contDiff_fderiv_core (v : (ℝ × ℝ) × ℝ) :
    ContDiff ℝ ∞ fun t => fderiv ℝ (c.thickBand b 0) ((t, 0), 0) v :=
  (((c.contDiff_thickBand b 0).fderiv_right le_rfl).comp
    ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)).clm_apply contDiff_const

theorem periodic_coreCurve : Periodic (c.coreCurve b) 1 := fun t => by
  simpa [coreCurve] using c.thickBand_add_int b 0 ((t, 0), 0) 1

theorem periodic_fderiv_core (v : (ℝ × ℝ) × ℝ) :
    Periodic (fun t => fderiv ℝ (c.thickBand b 0) ((t, 0), 0) v) 1 := fun t => by
  have h := c.fderiv_thickBand_add_int b 0 ((t, 0), 0) 1
  simp only [Prod.mk_add_mk, add_zero, Int.cast_one] at h
  simp only [h]

theorem hasDerivAt_coreCurve (t : ℝ) :
    HasDerivAt (c.coreCurve b) (fderiv ℝ (c.thickBand b 0) ((t, 0), 0) ((1, 0), 0)) t :=
  ((c.contDiff_thickBand b 0).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
    (((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))).prodMk (hasDerivAt_const t (0 : ℝ)))

theorem coreCurve_eq_iff (s t : ℝ) :
    c.coreCurve b s = c.coreCurve b t → ∃ k : ℤ, t = s + k := fun h =>
  (b.isAnnularBand.injective_mod (s, 0) (t, 0) (Prod.ext_iff.1 (c.injective h)).1).2

theorem isFrameAlong_core : IsFrameAlong (c.coreCurve b) (c.sideField b) (c.upField b) := by
  intro t x y r e
  rw [(c.hasDerivAt_coreCurve b t).deriv, sideField, upField, ← map_smul, ← map_smul,
    ← map_smul, ← map_add] at e
  have h := c.injective_fderiv_thickBand b 0 _ e
  simpa [Prod.ext_iff] using And.intro (congrArg (fun q : (ℝ × ℝ) × ℝ => q.1.2) h)
    (congrArg Prod.snd h)

theorem layeredLink_cons_curve (v : List (SignedBand F)) :
    (c.layeredLink (b :: v)).curve ⟨0, by simp [layeredLink]⟩ = c.coreCurve b := by
  funext t
  simp [layeredLink, coreCurve]

theorem layeredLink_cons_framing (v : List (SignedBand F)) :
    (c.layeredLink (b :: v)).framing ⟨0, by simp [layeredLink]⟩ =
      twoFieldFrame (c.sideField b) (c.upField b) fun t => -((b.sign : ℤ) : ℝ) * (2 * π * t) := by
  funext t
  have hcos : cos (-((b.sign : ℤ) : ℝ) * (2 * π * t)) = cos (2 * π * t) := by
    rcases Int.units_eq_one_or b.sign with h | h <;> simp [h]
  have hsin : sin (-((b.sign : ℤ) : ℝ) * (2 * π * t)) =
      -((b.sign : ℤ) : ℝ) * sin (2 * π * t) := by
    rcases Int.units_eq_one_or b.sign with h | h <;> simp [h]
  simp only [twoFieldFrame, sideField, upField, hcos, hsin, ← map_smul, ← map_add]
  simp [layeredLink, turn]

end

variable {a e : SignedBand F}

/-- A member of a smooth family of curves is smooth. -/
private theorem contDiff_member {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → ℝ → E) (hf : ContDiff ℝ ∞ fun q : ℝ × ℝ => f q.1 q.2) (l : ℝ) :
    ContDiff ℝ ∞ (f l) :=
  hf.comp (contDiff_prodMk_right l)

omit [IsManifold (𝓡 2) ∞ F] [T2Space F] in
/-- At a point of the crossing the horizontal and the outward directions of the tube of the disc
change triangularly, with positive diagonal, into those of the twisted band. -/
private theorem exists_frame_change {Φ : ℂ × ℝ → E3} {φ : ℝ → ℝ} {σ : ℤˣ}
    (hΦs : ContDiff ℝ ∞ Φ) (hφ : ContDiff ℝ ∞ φ) (hφσ : ∀ θ, 0 < ((σ : ℤ) : ℝ) * deriv φ θ)
    (hΦe : ∀ θ s, Φ (edgePoint θ, s) = c.toFun (a.band (φ θ, s), 0))
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {x : ℝ} (hgx : 0 < deriv g x)
    (hfib : ∀ᶠ u in 𝓝 x, e.band (u, 0) = a.band (0, g u))
    (hsense : ∀ w, fderiv ℝ (c.thickBand e 0) ((x, 0), 0) ((0, 1), 0) =
      fderiv ℝ (c.thickBand a 0) ((0, g x), 0) w → w.1.1 < 0)
    {h : ℝ} (hh : h ≠ 0) (n : ℤ) {Y : SignedBand F}
    (hY : ∀ q, Y.band q = Band.twist (a.thin hh).band n (e.band q)) {θ : ℝ}
    (hθ : φ θ = n * Band.step (g x / h))
    (hrad : ∃ u : (ℝ × ℝ) × ℝ, 0 < u.2 ∧ fderiv ℝ Φ (edgePoint θ, g x) (edgePoint θ, 0) =
      fderiv ℝ (c.thickBand a 0) ((φ θ, g x), 0) u) :
    ∃ k r m p r' : ℝ, 0 < k ∧ 0 < m ∧
      fderiv ℝ Φ (edgePoint θ, g x) (-((σ : ℤ) : ℝ) • (Complex.I * edgePoint θ), 0) =
        k • c.sideField Y x + r • deriv (c.coreCurve Y) x ∧
      fderiv ℝ Φ (edgePoint θ, g x) (edgePoint θ, 0) =
        m • c.upField Y x + p • c.sideField Y x + r' • deriv (c.coreCurve Y) x := by
  set Ta := c.thickBand a 0
  have hTa : ContDiff ℝ ∞ Ta := c.contDiff_thickBand a 0
  set D := fderiv ℝ Ta ((φ θ, g x), 0)
  set d : ℝ := n * (deriv Band.step (g x / h) / h)
  have hfx : e.band (x, 0) = a.band (0, g x) := hfib.self_of_nhds
  have hshear : ∀ v w, fderiv ℝ (c.thickBand e 0) ((x, 0), 0) v = fderiv ℝ Ta ((0, g x), 0) w →
      fderiv ℝ (c.thickBand Y 0) ((x, 0), 0) v = D ((w.1.1 + d * w.1.2, w.1.2), w.2) :=
    fun v w hvw => by
      rw [c.fderiv_thickBand_twisted a e Y hh n hY hfx hvw, ← hθ]
  -- along the core
  have h1 : fderiv ℝ (c.thickBand e 0) ((x, 0), 0) ((1, 0), 0) =
      fderiv ℝ Ta ((0, g x), 0) ((0, deriv g x), 0) := by
    have hc : HasDerivAt (fun u => Ta ((0, g u), 0))
        (fderiv ℝ Ta ((0, g x), 0) ((0, deriv g x), 0)) x :=
      (hTa.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x
        (((hasDerivAt_const x (0 : ℝ)).prodMk
          (hg.differentiable (by simp) x).hasDerivAt).prodMk (hasDerivAt_const x (0 : ℝ)))
    refine (c.hasDerivAt_coreCurve e x).unique (hc.congr_of_eventuallyEq ?_)
    filter_upwards [hfib] with u hu
    simp [coreCurve, Ta, thickBand, hu]
  -- along the levels
  have h3 : fderiv ℝ (c.thickBand e 0) ((x, 0), 0) ((0, 0), 1) =
      fderiv ℝ Ta ((0, g x), 0) ((0, 0), 1) := by
    have hline : ∀ (b : SignedBand F) (y : ℝ × ℝ), HasDerivAt (fun z => c.thickBand b 0 (y, z))
        (fderiv ℝ (c.thickBand b 0) (y, 0) (0, 1)) 0 := fun b y =>
      ((c.contDiff_thickBand b 0).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) y).prodMk (hasDerivAt_id (0 : ℝ)))
    refine (hline e (x, 0)).unique ((hline a (0, g x)).congr_of_eventuallyEq ?_)
    exact Eventually.of_forall fun z => by simp [thickBand, hfx]
  -- across
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)
    (f := (fderiv ℝ Ta ((0, g x), 0)).toLinearMap)).1 (c.injective_fderiv_thickBand a 0 _)
    (fderiv ℝ (c.thickBand e 0) ((x, 0), 0) ((0, 1), 0))
  have hw2 : w.2 = 0 :=
    c.snd_eq_of_fderiv_eq a e (by simp [thickBand, hfx]) hw.symm
  have hw1 : w.1.1 < 0 := hsense w hw.symm
  have hγ : deriv (c.coreCurve Y) x = D ((d * deriv g x, deriv g x), 0) := by
    rw [(c.hasDerivAt_coreCurve Y x).deriv, hshear _ _ h1]
    simp
  have hP : c.sideField Y x = D ((w.1.1 + d * w.1.2, w.1.2), 0) := by
    rw [sideField, hshear _ _ hw.symm, hw2]
  have hQ : c.upField Y x = D ((0, 0), 1) := by
    rw [upField, hshear _ _ h3]
    simp
  -- round the disc
  have hring : fderiv ℝ Φ (edgePoint θ, g x) (edgePoint θ * ((2 * π : ℝ) * Complex.I), 0) =
      D ((deriv φ θ, 0), 0) := by
    have hep : HasDerivAt edgePoint (edgePoint θ * ((2 * π : ℝ) * Complex.I)) θ := by
      have h := ((hasDerivAt_id θ).const_mul (2 * π)).ofReal_comp.mul_const Complex.I
      unfold edgePoint
      simpa [mul_comm, mul_left_comm] using h.cexp
    have h1 := (hΦs.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ
      (hep.prodMk (hasDerivAt_const θ (g x)))
    have h2 := (hTa.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ
      (((hφ.differentiable (by simp) θ).hasDerivAt.prodMk (hasDerivAt_const θ (g x))).prodMk
        (hasDerivAt_const θ (0 : ℝ)))
    exact h1.unique (h2.congr_of_eventuallyEq (Eventually.of_forall fun t => by
      simp [Ta, thickBand, hΦe]))
  obtain ⟨u, hu, hrad⟩ := hrad
  set k' : ℝ := ((σ : ℤ) : ℝ) * deriv φ θ / (2 * π)
  have hk' : 0 < k' := div_pos (hφσ θ) two_pi_pos
  set k : ℝ := k' / -w.1.1
  have hk : 0 < k := div_pos hk' (neg_pos.2 hw1)
  set p : ℝ := (u.1.1 - d * u.1.2) / w.1.1
  refine ⟨k, -(k * w.1.2 / deriv g x), u.2, p, (u.1.2 - p * w.1.2) / deriv g x, hk, hu, ?_, ?_⟩
  · have hvec : (-((σ : ℤ) : ℝ) • (Complex.I * edgePoint θ), (0 : ℝ)) =
        (-((σ : ℤ) : ℝ) / (2 * π)) •
          ((edgePoint θ * ((2 * π : ℝ) * Complex.I), 0) : ℂ × ℝ) := by
      have h2π : ((2 * π : ℝ) : ℂ) ≠ 0 := by exact_mod_cast two_pi_pos.ne'
      simp only [Prod.smul_mk, smul_zero, Complex.real_smul, Prod.mk.injEq, and_true]
      push_cast
      field_simp
    rw [hvec, map_smul, hring, hP, hγ, ← map_smul, ← map_smul, ← map_smul, ← map_add]
    congr 1
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero, add_zero]
    simp only [k, k', Prod.mk.injEq, and_true]
    constructor <;> field_simp [hw1.ne] <;> ring
  · rw [hrad, hP, hQ, hγ, ← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    obtain ⟨⟨u1, u2⟩, u3⟩ := u
    simp only [Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, mul_zero, add_zero, zero_add, mul_one,
      Prod.mk.injEq, and_true, p]
    constructor
    · field_simp [hw1.ne]; ring
    · field_simp; ring

variable (a e) in
/-- What is chosen to untwist `a` round its disc where the core of `e` crosses it: the function
`g` reading the core of `e` along a fibre of `a` about `1/8`, the thickened disc, and the width
`h` of the thin band of the twists. -/
private structure Crossing where
  /-- The height of the core of `e` in `a`. -/
  g : ℝ → ℝ
  /-- The radius in which the core of `e` runs along the fibre. -/
  η : ℝ
  /-- The radius of the moving arc. -/
  r : ℝ
  /-- The width of the thin band. -/
  h : ℝ
  /-- The half height of the tube. -/
  δ : ℝ
  /-- A compact set containing the link. -/
  K : Set E3
  /-- The thickened disc. -/
  Φ : ℂ × ℝ → E3
  /-- The parameter of the core along the edge. -/
  φ : ℝ → ℝ
  /-- The sense of the edge. -/
  σ : ℤˣ
  pos_r : 0 < r
  r_lt : r < η
  η_le : η ≤ 1 / 16
  pos_h : 0 < h
  smooth_g : ContDiff ℝ ∞ g
  strictMono_g : StrictMonoOn g (Ioo (1 / 8 - η) (1 / 8 + η))
  deriv_g : ∀ u, |u - 1 / 8| < η → 0 < deriv g u
  fibre : ∀ u, |u - 1 / 8| < η → e.band (u, 0) = a.band (0, g u)
  sense : ∀ u, |u - 1 / 8| < η → ∀ w, fderiv ℝ (c.thickBand e 0) ((u, 0), 0) ((0, 1), 0) =
    fderiv ℝ (c.thickBand a 0) ((0, g u), 0) w → w.1.1 < 0
  abs_g_le : ∀ t, |t - 1 / 8| ≤ r → |g t| ≤ δ
  le_neg : ∀ t, |t - 1 / 8| < η → t ≤ 1 / 8 - r / 2 → g t ≤ -h
  le_pos : ∀ t, |t - 1 / 8| < η → 1 / 8 + r / 2 ≤ t → h ≤ g t
  off : ∀ u ∈ Icc (0 : ℝ) 1, η / 2 ≤ |u - 1 / 8| → ∀ t, ∀ s ∈ Icc (-h) h,
    e.band (u, 0) ≠ a.band (t, s)
  smooth_Φ : ContDiff ℝ ∞ Φ
  smooth_φ : ContDiff ℝ ∞ φ
  φ_zero : φ 0 = 0
  deriv_φ : ∀ θ, 0 < ((σ : ℤ) : ℝ) * deriv φ θ
  φ_add_one : ∀ θ, φ (θ + 1) = φ θ + (σ : ℤ)
  edge : ∀ θ s, Φ (edgePoint θ, s) = c.toFun (a.band (φ θ, s), 0)
  injOn : InjOn Φ (closedBall 0 1 ×ˢ Icc (-δ) δ)
  immersed : ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-δ) δ, Injective (fderiv ℝ Φ p)
  misses : ∀ p ∈ ball (0 : ℂ) 1 ×ˢ Icc (-δ) δ, Φ p ∉ K
  core_mem : ∀ t, c.coreCurve e t ∈ K
  radial : ∀ θ, ∀ s ∈ Icc (-δ) δ, ∃ u : (ℝ × ℝ) × ℝ, 0 < u.2 ∧
    fderiv ℝ Φ (edgePoint θ, s) (edgePoint θ, 0) = fderiv ℝ (c.thickBand a 0) ((φ θ, s), 0) u

namespace Crossing

variable {c} (T : Crossing c a e)

/-- The number of turns of the twist. -/
private def turnCount (_ : Crossing c a e) : ℤ := 2 * (a.sign : ℤ)

/-- The band of `e` twisted twice along the thin band. -/
private def twisted : SignedBand F :=
  (e.map (a.thin T.pos_h.ne').twist).map (a.thin T.pos_h.ne').twist

/-- The parameter of the edge, made increasing. -/
private def edgeParam : CircleReparam where
  toFun x := T.φ (((T.σ : ℤ) : ℝ) * x)
  smooth := T.smooth_φ.comp (contDiff_const.mul contDiff_id)
  deriv_pos x := by
    have := ((T.smooth_φ.differentiable (by simp) _).hasDerivAt.comp x
      ((hasDerivAt_id x).const_mul ((T.σ : ℤ) : ℝ))).deriv
    simp only [comp_def, id, mul_one] at this
    rw [this, mul_comm]
    exact T.deriv_φ _
  map_add_one x := by
    have h1 := T.φ_add_one
    rcases Int.units_eq_one_or T.σ with hσ | hσ <;> rw [hσ] at h1 ⊢ <;> simp at h1 ⊢
    · exact h1 x
    · have := h1 (-1 + -x)
      rw [show -1 + -x + 1 = -x by ring] at this
      linarith

/-- The turns made round the edge at height `s` by the twisted curve. -/
private def winding (s : ℝ) : ℝ :=
  T.edgeParam.symm.toFun ((T.turnCount : ℝ) * Band.step (s / T.h))

/-- The point of the edge met at height `s` by the twisted curve. -/
private def angle (s : ℝ) : ℝ := ((T.σ : ℤ) : ℝ) * T.winding s

/-- The path in the disc from the twisted point to the untwisted one. -/
private def chord (l s : ℝ) : ℂ :=
  (1 - smoothTransition l) • edgePoint (T.angle s) + smoothTransition l • (1 : ℂ)

/-- The moving arc. -/
private def arc (l t : ℝ) : E3 := T.Φ (T.chord l (T.g t), T.g t)

/-- The moving curve. -/
private def curve (l : ℝ) : ℝ → E3 := insertArc T.r (T.arc l) (c.coreCurve e)

/-- The weight of the disc in the moving frame. -/
private def weight (t : ℝ) : ℝ :=
  smoothTransition (((3 * T.r / 4) ^ 2 - (t - 1 / 8) ^ 2) / ((3 * T.r / 4) ^ 2 - (T.r / 2) ^ 2))

/-- A horizontal direction of the disc along the arc. -/
private def discVec (l t : ℝ) (z : ℂ) : E3 :=
  fderiv ℝ T.Φ (T.chord l (T.g t), T.g t) (z, 0)

/-- The field `P` turned into the field `A` along the arc. -/
private def blend (P A : ℝ → E3) : ℝ → E3 :=
  insertArc T.r (fun x => (1 - T.weight x) • P x + T.weight x • A x) P

/-- The first vector of the moving frame. -/
private def frameA (l : ℝ) : ℝ → E3 := T.blend (c.sideField e) fun x =>
  T.discVec l x (-((T.σ : ℤ) : ℝ) • (Complex.I * edgePoint (T.angle (T.g x))))

/-- The second vector of the moving frame. -/
private def frameB (l : ℝ) : ℝ → E3 :=
  T.blend (c.upField e) fun x => T.discVec l x (edgePoint (T.angle (T.g x)))

/-- The first vector of the last frame, not turned. -/
private def endA : ℝ → E3 :=
  T.blend (c.sideField e) fun x => T.discVec 1 x (-((T.σ : ℤ) : ℝ) • Complex.I)

/-- The second vector of the last frame, not turned. -/
private def endB : ℝ → E3 := T.blend (c.upField e) fun x => T.discVec 1 x 1

/-- The turn of the framing of the first letter. -/
private def baseAngle (_ : Crossing c a e) (t : ℝ) : ℝ :=
  -((e.sign : ℤ) : ℝ) * (2 * π * t)

/-- The turns made on the way, as a function on the first period. -/
private def windingFun (t : ℝ) : ℝ := T.weight t * T.winding (T.g t) +
  (1 - T.weight t) * ((T.turnCount : ℝ) * smoothTransition ((t - (1 / 8 - T.r / 4)) / (T.r / 2)))

omit [IsManifold (𝓡 2) ∞ F]
private lemma twisted_band (q : ℝ × ℝ) :
    T.twisted.band q = Band.twist (a.thin T.pos_h.ne').band T.turnCount (e.band q) :=
  a.map_twist_thin_band T.pos_h.ne' e q

section

omit [T2Space F]

private lemma mem_Ioo {t : ℝ} (h : |t - 1 / 8| < T.η) : t ∈ Ioo (1 / 8 - T.η) (1 / 8 + T.η) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  exact ⟨by linarith, by linarith⟩

private lemma le_abs_g {t : ℝ} (h : |t - 1 / 8| < T.η) (h' : T.r / 2 ≤ |t - 1 / 8|) :
    T.h ≤ |T.g t| := by
  rcases le_abs'.1 h' with h1 | h1
  · exact le_trans (by linarith [T.le_neg t h (by linarith)]) (neg_le_abs _)
  · exact (T.le_pos t h (by linarith)).trans (le_abs_self _)

private lemma abs_g_fract_le {t : ℝ} (h : |Int.fract t - 1 / 8| ≤ T.r) :
    |T.g (Int.fract t)| ≤ T.δ := T.abs_g_le _ h

private lemma edgeParam_symm_intCast (m : ℤ) : T.edgeParam.symm.toFun m = m := by
  have hper : Periodic (fun x => T.edgeParam.toFun x - x) 1 := fun x => by
    show T.edgeParam.toFun (x + 1) - (x + 1) = T.edgeParam.toFun x - x
    rw [T.edgeParam.map_add_one]; ring
  have h0 := hper.int_mul m 0
  have hψ0 : T.edgeParam.toFun 0 = 0 := by simp [edgeParam, T.φ_zero]
  simp only [mul_one, zero_add, hψ0, sub_zero] at h0
  refine T.edgeParam.strictMono.injective ?_
  show T.edgeParam.toFun (T.edgeParam.toOrderIso.symm m) = T.edgeParam.toFun m
  rw [CircleReparam.toFun_symm]
  linarith

private lemma φ_angle (s : ℝ) : T.φ (T.angle s) = T.turnCount * Band.step (s / T.h) :=
  CircleReparam.toFun_symm T.edgeParam _

private lemma contDiff_winding : ContDiff ℝ ∞ T.winding :=
  T.edgeParam.symm.smooth.comp
    (contDiff_const.mul (Band.contDiff_step.comp (contDiff_id.div_const _)))

private lemma contDiff_angle : ContDiff ℝ ∞ T.angle := contDiff_const.mul T.contDiff_winding

private lemma exists_winding_eq {s : ℝ} (hs : T.h ≤ |s|) : ∃ m : ℤ, T.winding s = m := by
  obtain ⟨m, hm⟩ := Band.exists_step_eq (s := s / T.h) fun hm => by
    have : |s / T.h| ≤ 1 / 2 := abs_le.2 ⟨by linarith [hm.1], hm.2⟩
    rw [abs_div, abs_of_pos T.pos_h, div_le_iff₀ T.pos_h] at this
    linarith [T.pos_h]
  exact ⟨T.turnCount * m, by
    simp only [winding, hm]; rw [← Int.cast_mul, T.edgeParam_symm_intCast]⟩

private lemma edgePoint_zero : edgePoint 0 = 1 := by simp [edgePoint]

private lemma edgePoint_angle {s : ℝ} (hs : T.h ≤ |s|) : edgePoint (T.angle s) = 1 := by
  obtain ⟨m, hm⟩ := T.exists_winding_eq hs
  rw [show edgePoint (T.angle s) = edgePoint 0 from
    edgePoint_eq_iff.2 ⟨(T.σ : ℤ) * m, by simp [angle, hm]⟩, edgePoint_zero]

private lemma chord_of_edge {s : ℝ} (h : edgePoint (T.angle s) = 1) (l : ℝ) :
    T.chord l s = 1 := by
  simp only [chord, h, ← add_smul, sub_add_cancel, one_smul]

private lemma chord_zero (s : ℝ) : T.chord 0 s = edgePoint (T.angle s) := by simp [chord]

private lemma chord_one (s : ℝ) : T.chord 1 s = 1 := by simp [chord]

private lemma chord_mem (l s : ℝ) : T.chord l s ∈ closedBall (0 : ℂ) 1 :=
  convex_closedBall 0 1 (by simp [norm_edgePoint]) (by simp)
    (sub_nonneg.2 (smoothTransition.le_one _)) (smoothTransition.nonneg _) (sub_add_cancel _ _)

private lemma chord_cases (l s : ℝ) :
    T.chord l s ∈ ball (0 : ℂ) 1 ∨ T.chord l s = edgePoint (T.angle s) ∨ T.chord l s = 1 := by
  rcases (smoothTransition.nonneg l).eq_or_lt with h0 | h0
  · exact .inr (.inl (by simp [chord, ← h0]))
  rcases (smoothTransition.le_one l).eq_or_lt with h1 | h1
  · exact .inr (.inr (by simp [chord, h1]))
  by_cases heq : edgePoint (T.angle s) = 1
  · exact .inr (.inr (T.chord_of_edge heq l))
  · left
    rw [mem_ball_zero_iff]
    exact norm_combo_lt_of_ne (norm_edgePoint _).le norm_one.le heq (sub_pos.2 h1) h0
      (sub_add_cancel _ _)

private lemma tube_mem (l : ℝ) {t : ℝ} (h : |Int.fract t - 1 / 8| ≤ T.r) :
    ((T.chord l (T.g (Int.fract t)), T.g (Int.fract t)) : ℂ × ℝ) ∈
      closedBall (0 : ℂ) 1 ×ˢ Icc (-T.δ) T.δ :=
  ⟨T.chord_mem _ _, abs_le.1 (T.abs_g_fract_le h)⟩

private lemma contDiff_chord : ContDiff ℝ ∞ fun q : ℝ × ℝ => T.chord q.1 (T.g q.2) :=
  ((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).smul
    (contDiff_edgePoint.comp (T.contDiff_angle.comp (T.smooth_g.comp contDiff_snd)))).add
      ((smoothTransition.contDiff.comp contDiff_fst).smul contDiff_const)

private lemma contDiff_arc : ContDiff ℝ ∞ fun q : ℝ × ℝ => T.arc q.1 q.2 :=
  T.smooth_Φ.comp (T.contDiff_chord.prodMk (T.smooth_g.comp contDiff_snd))

private lemma arc_eq_core (l : ℝ) {t : ℝ} (h1 : T.r / 2 ≤ |t - 1 / 8|)
    (h2 : |t - 1 / 8| < T.η) : T.arc l t = c.coreCurve e t := by
  rw [arc, T.chord_of_edge (T.edgePoint_angle (T.le_abs_g h2 h1)), ← edgePoint_zero, T.edge,
    T.φ_zero]
  simp [coreCurve, thickBand, T.fibre t h2]

private lemma contDiff_curve : ContDiff ℝ ∞ fun q : ℝ × ℝ => T.curve q.1 q.2 :=
  contDiff_insertArc (g := fun _ => c.coreCurve e) T.r_lt (by linarith [T.η_le]) T.contDiff_arc
    ((c.contDiff_coreCurve e).comp contDiff_snd) (fun _ => c.periodic_coreCurve e)
    fun l t h1 h2 => T.arc_eq_core l (by linarith [T.pos_r]) h2

private lemma curve_eventuallyEq_arc (l : ℝ) {t : ℝ} (h : |Int.fract t - 1 / 8| < T.η) :
    T.curve l =ᶠ[𝓝 t] fun x => T.arc l (x - (⌊t⌋ : ℝ)) :=
  (continuous_const.prodMk continuous_id).continuousAt.eventually
    (insertArc_eventuallyEq_of_mem (f := T.arc) (g := fun _ => c.coreCurve e)
      (by linarith [T.η_le]) (fun _ => c.periodic_coreCurve e)
      (fun l t h1 h2 => T.arc_eq_core l (by linarith [T.pos_r]) h2) l h)

private lemma curve_eventuallyEq_core (l : ℝ) {t : ℝ} (ht : T.r / 2 < |Int.fract t - 1 / 8|) :
    T.curve l =ᶠ[𝓝 t] c.coreCurve e := by
  by_cases hI : |Int.fract t - 1 / 8| < T.η
  · obtain ⟨h1, h2⟩ := abs_lt.1 hI
    rw [Int.fract] at h1 h2 ht
    have hnear : ∀ᶠ x : ℝ in 𝓝 t,
        T.r / 2 < |x - ⌊t⌋ - 1 / 8| ∧ |x - ⌊t⌋ - 1 / 8| < T.η := by
      have hc : Continuous fun x : ℝ => |x - ⌊t⌋ - 1 / 8| := by fun_prop
      exact hc.continuousAt.eventually (Ioo_mem_nhds ht (abs_lt.2 ⟨h1, h2⟩))
    filter_upwards [T.curve_eventuallyEq_arc l hI, hnear] with x hx hx'
    rw [hx, T.arc_eq_core l hx'.1.le hx'.2]
    simpa using (c.periodic_coreCurve e).sub_int_mul_eq (x := x) ⌊t⌋
  · exact (continuous_const.prodMk continuous_id).continuousAt.eventually
      (insertArc_eventuallyEq_of_lt (f := T.arc) (g := fun _ => c.coreCurve e)
        (by linarith [T.r_lt, T.η_le]) l (lt_of_lt_of_le T.r_lt (not_lt.1 hI)))

private lemma deriv_curve (l : ℝ) {t : ℝ} (ht : |Int.fract t - 1 / 8| < T.η) :
    deriv (T.curve l) t = fderiv ℝ T.Φ (T.chord l (T.g (Int.fract t)), T.g (Int.fract t))
      (deriv (fun x => T.chord l (T.g x)) (Int.fract t), deriv T.g (Int.fract t)) := by
  rw [(T.curve_eventuallyEq_arc l ht).deriv_eq, deriv_comp_sub_const]
  exact ((T.smooth_Φ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt _
    ((((T.contDiff_chord.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) _).hasDerivAt).prodMk (T.smooth_g.differentiable (by simp) _).hasDerivAt)).deriv

private lemma deriv_curve_ne_zero (l t : ℝ) : deriv (T.curve l) t ≠ 0 := fun e0 => by
  by_cases ht : T.r / 2 < |Int.fract t - 1 / 8|
  · rw [(T.curve_eventuallyEq_core l ht).deriv_eq, (c.hasDerivAt_coreCurve e t).deriv] at e0
    have := (injective_iff_map_eq_zero _).1 (c.injective_fderiv_thickBand e 0 _) _ e0
    simp at this
  · have htr : |Int.fract t - 1 / 8| ≤ T.r := by linarith [not_lt.1 ht, T.pos_r]
    rw [T.deriv_curve l (htr.trans_lt T.r_lt)] at e0
    have := congrArg Prod.snd
      ((injective_iff_map_eq_zero _).1 (T.immersed _ (T.tube_mem l htr)) _ e0)
    exact (T.deriv_g _ (htr.trans_lt T.r_lt)).ne' this

private lemma coreCurve_fract (b : SignedBand F) (t : ℝ) :
    c.coreCurve b (Int.fract t) = c.coreCurve b t := by
  have := (c.periodic_coreCurve b).sub_int_mul_eq (x := t) ⌊t⌋
  rwa [mul_one] at this

private lemma coreCurve_fibre {t : ℝ} (ht : |Int.fract t - 1 / 8| ≤ T.r) :
    c.coreCurve e t = c.toFun (a.band (0, T.g (Int.fract t)), 0) := by
  rw [← coreCurve_fract, ← T.fibre _ (ht.trans_lt T.r_lt)]
  simp [coreCurve, thickBand]

end

private lemma coreCurve_twisted {t : ℝ} (ht : |Int.fract t - 1 / 8| ≤ T.r) :
    c.coreCurve T.twisted t =
      T.Φ (edgePoint (T.angle (T.g (Int.fract t))), T.g (Int.fract t)) := by
  have hb : T.twisted.band (Int.fract t, 0) =
      a.band ((T.turnCount : ℝ) * Band.step (T.g (Int.fract t) / T.h), T.g (Int.fract t)) := by
    rw [T.twisted_band, T.fibre _ (ht.trans_lt T.r_lt), a.twist_thin_apply, zero_add]
  rw [T.edge, T.φ_angle, ← hb, ← coreCurve_fract]
  simp [coreCurve, thickBand]

private lemma thickBand_twisted_eventuallyEq {t : ℝ} (ht : T.r / 2 ≤ |Int.fract t - 1 / 8|) :
    c.thickBand T.twisted 0 =ᶠ[𝓝 ((t, 0), 0)] c.thickBand e 0 := by
  set S : Set F := (a.thin T.pos_h.ne').band '' (univ ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))
  have hoff : e.band (t, 0) ∉ S := by
    rw [show e.band (t, 0) = e.band (Int.fract t, 0) by
      rw [← e.isAnnularBand.apply_add_int (Int.fract t) 0 ⌊t⌋, Int.fract_add_floor]]
    rintro ⟨⟨u, s⟩, ⟨-, hs⟩, heq⟩
    replace heq : a.band (u, T.h * s) = e.band (Int.fract t, 0) := heq
    have hhs : |T.h * s| ≤ T.h / 2 := by
      rw [abs_mul, abs_of_pos T.pos_h]
      nlinarith [abs_le.2 ⟨hs.1, hs.2⟩, T.pos_h]
    by_cases hI : |Int.fract t - 1 / 8| < T.η
    · rw [T.fibre _ hI] at heq
      have h2 : T.h * s = T.g (Int.fract t) := (a.isAnnularBand.injective_mod _ _ heq).1
      rw [h2] at hhs
      linarith [T.le_abs_g hI ht, T.pos_h]
    · exact T.off _ ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
        (le_trans (by linarith [T.pos_r, T.r_lt]) (not_lt.1 hI)) u (T.h * s)
        (mem_Icc.2 (abs_le.1 (hhs.trans (by linarith [T.pos_h])))) heq.symm
  have hcl : IsClosed S := ((a.thin T.pos_h.ne').isAnnularBand.isCompact_image _ _).isClosed
  filter_upwards [continuous_fst.continuousAt.eventually
    (e.isAnnularBand.contMDiff.continuous.continuousAt.preimage_mem_nhds
      (hcl.isOpen_compl.mem_nhds hoff))] with q hq
  simp only [thickBand, T.twisted_band]
  by_cases hr : e.band q.1 ∈ range (a.thin T.pos_h.ne').band
  · obtain ⟨p, hp⟩ := hr
    rw [← hp, Band.twist_apply_of_notMem_Icc (a.thin T.pos_h.ne').isAnnularBand]
    exact fun hm => hq ⟨p, ⟨mem_univ _, hm⟩, hp⟩
  · rw [Band.twist_of_notMem hr]

private lemma curve_zero : T.curve 0 = c.coreCurve T.twisted := funext fun t => by
  rw [curve, insertArc]
  split_ifs with ht
  · rw [T.coreCurve_twisted ht, arc, T.chord_zero]
  · exact ((T.thickBand_twisted_eventuallyEq
      (by linarith [not_le.1 ht, T.pos_r])).self_of_nhds).symm

omit [T2Space F] in
private lemma curve_one : T.curve 1 = c.coreCurve e := funext fun t => by
  rw [curve, insertArc]
  split_ifs with ht
  · rw [arc, T.chord_one, ← edgePoint_zero, T.edge, T.φ_zero, T.coreCurve_fibre ht]
  · rfl

private lemma arc_ne_core (l : ℝ) {t₁ t₂ : ℝ} (h1 : |Int.fract t₁ - 1 / 8| ≤ T.r)
    (h2 : ¬|Int.fract t₂ - 1 / 8| ≤ T.r) : T.arc l (Int.fract t₁) ≠ c.coreCurve e t₂ := by
  intro heq
  rw [arc] at heq
  rcases T.chord_cases l (T.g (Int.fract t₁)) with hw | hw | hw
  · exact T.misses _ ⟨hw, (T.tube_mem l h1).2⟩ (heq ▸ T.core_mem t₂)
  · have h5 : c.coreCurve e t₂ = c.coreCurve T.twisted t₂ :=
      ((T.thickBand_twisted_eventuallyEq
        (by linarith [not_le.1 h2, T.pos_r])).self_of_nhds).symm
    rw [hw, ← T.coreCurve_twisted h1, h5] at heq
    obtain ⟨k, hk⟩ := c.coreCurve_eq_iff T.twisted t₁ t₂ heq
    exact h2 (by rw [hk, Int.fract_add_intCast]; exact h1)
  · rw [hw, ← edgePoint_zero, T.edge, T.φ_zero, ← T.coreCurve_fibre h1] at heq
    obtain ⟨k, hk⟩ := c.coreCurve_eq_iff e t₁ t₂ heq
    exact h2 (by rw [hk, Int.fract_add_intCast]; exact h1)

private lemma curve_inj (l t₁ t₂ : ℝ) (heq : T.curve l t₁ = T.curve l t₂) :
    ∃ k : ℤ, t₂ = t₁ + k := by
  rw [curve, insertArc, insertArc] at heq
  by_cases h1 : |Int.fract t₁ - 1 / 8| ≤ T.r <;> by_cases h2 : |Int.fract t₂ - 1 / 8| ≤ T.r
  · rw [if_pos h1, if_pos h2] at heq
    have hfr := T.strictMono_g.injOn (T.mem_Ioo (h1.trans_lt T.r_lt))
      (T.mem_Ioo (h2.trans_lt T.r_lt))
      (congrArg Prod.snd (T.injOn (T.tube_mem l h1) (T.tube_mem l h2) heq))
    refine ⟨⌊t₂⌋ - ⌊t₁⌋, ?_⟩
    have := Int.fract_add_floor t₁
    have := Int.fract_add_floor t₂
    push_cast
    linarith
  · rw [if_pos h1, if_neg h2] at heq
    exact absurd heq (T.arc_ne_core l h1 h2)
  · rw [if_neg h1, if_pos h2] at heq
    exact absurd heq.symm (T.arc_ne_core l h2 h1)
  · rw [if_neg h1, if_neg h2] at heq
    exact c.coreCurve_eq_iff e _ _ heq

section

omit [T2Space F]

private lemma curve_ne (l : ℝ) (b : SignedBand F) {z : ℝ} (hz : 0 < z)
    (hb : ∀ t, c.thickBand b z ((t, 0), 0) ∈ T.K) (s t : ℝ) :
    T.curve l s ≠ c.thickBand b z ((t, 0), 0) := by
  intro heq
  have hlev : ∀ y : F, c.toFun (y, 0) ≠ c.thickBand b z ((t, 0), 0) := fun y e0 => by
    have := (Prod.ext_iff.1 (c.injective e0)).2
    simp only [add_zero] at this
    linarith
  rw [curve, insertArc] at heq
  split_ifs at heq with h1
  · rw [arc] at heq
    rcases T.chord_cases l (T.g (Int.fract s)) with hw | hw | hw
    · exact T.misses _ ⟨hw, (T.tube_mem l h1).2⟩ (heq ▸ hb t)
    · rw [hw, T.edge] at heq; exact hlev _ heq
    · rw [hw, ← edgePoint_zero, T.edge] at heq; exact hlev _ heq
  · exact hlev (e.band (s, 0)) (by simpa [coreCurve, thickBand] using heq)

/-! ### The moving frame -/

private lemma weight_of_le {t : ℝ} (ht : |t - 1 / 8| ≤ T.r / 2) : T.weight t = 1 :=
  smoothTransition.one_of_one_le (by
    rw [one_le_div (by nlinarith [T.pos_r])]
    linarith [sq_le_sq' (abs_le.1 ht).1 (abs_le.1 ht).2])

private lemma weight_of_ge {t : ℝ} (ht : 3 * T.r / 4 ≤ |t - 1 / 8|) : T.weight t = 0 :=
  smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by
    have := pow_le_pow_left₀ (by linarith [T.pos_r]) ht 2
    rw [sq_abs] at this
    linarith) (by nlinarith [T.pos_r]))

private lemma contDiff_weight : ContDiff ℝ ∞ T.weight :=
  smoothTransition.contDiff.comp
    ((contDiff_const.sub ((contDiff_id.sub contDiff_const).pow 2)).div_const _)

private lemma blend_of_le (P A : ℝ → E3) {t : ℝ} (ht : |Int.fract t - 1 / 8| ≤ T.r / 2) :
    T.blend P A t = A (Int.fract t) := by
  rw [blend, insertArc, if_pos (by linarith [T.pos_r]), T.weight_of_le ht, sub_self, zero_smul,
    one_smul, zero_add]

private lemma blend_apply {P : ℝ → E3} (hP : Periodic P 1) (A : ℝ → E3) (t : ℝ) :
    T.blend P A t = if |Int.fract t - 1 / 8| ≤ T.r then
      (1 - T.weight (Int.fract t)) • P t + T.weight (Int.fract t) • A (Int.fract t) else P t := by
  rw [blend, insertArc]
  split_ifs with ht
  · have := hP.sub_int_mul_eq (x := t) ⌊t⌋
    rw [mul_one] at this
    rw [show Int.fract t = t - ⌊t⌋ from rfl, this]
  · rfl

private lemma contDiff_blend {P : ℝ → E3} (hP : ContDiff ℝ ∞ P) (hPp : Periodic P 1)
    {A : ℝ → ℝ → E3} (hA : ContDiff ℝ ∞ fun q : ℝ × ℝ => A q.1 q.2) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => T.blend P (A q.1) q.2 :=
  contDiff_insertArc (f := fun l x => (1 - T.weight x) • P x + T.weight x • A l x)
    (g := fun _ => P) T.r_lt (by linarith [T.η_le])
    (((contDiff_const.sub (T.contDiff_weight.comp contDiff_snd)).smul (hP.comp contDiff_snd)).add
      ((T.contDiff_weight.comp contDiff_snd).smul hA))
    (hP.comp contDiff_snd) (fun _ => hPp)
    fun l t h1 _ => by simp [T.weight_of_ge (t := t) (by linarith [T.pos_r])]

private lemma contDiff_discVec {z : ℝ → ℂ} (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ => T.discVec q.1 q.2 (z q.2) :=
  ((T.smooth_Φ.fderiv_right le_rfl).comp
    (T.contDiff_chord.prodMk (T.smooth_g.comp contDiff_snd))).clm_apply
      ((hz.comp contDiff_snd).prodMk contDiff_const)

private lemma contDiff_frameA : ContDiff ℝ ∞ fun q : ℝ × ℝ => T.frameA q.1 q.2 :=
  T.contDiff_blend (c.contDiff_fderiv_core e _) (c.periodic_fderiv_core e _)
    (A := fun l x =>
      T.discVec l x (-((T.σ : ℤ) : ℝ) • (Complex.I * edgePoint (T.angle (T.g x)))))
    (T.contDiff_discVec ((contDiff_const.mul
      (contDiff_edgePoint.comp (T.contDiff_angle.comp T.smooth_g))).const_smul _))

private lemma contDiff_frameB : ContDiff ℝ ∞ fun q : ℝ × ℝ => T.frameB q.1 q.2 :=
  T.contDiff_blend (c.contDiff_fderiv_core e _) (c.periodic_fderiv_core e _)
    (A := fun l x => T.discVec l x (edgePoint (T.angle (T.g x))))
    (T.contDiff_discVec (contDiff_edgePoint.comp (T.contDiff_angle.comp T.smooth_g)))

private lemma contDiff_endA : ContDiff ℝ ∞ T.endA :=
  contDiff_member
    (fun l => T.blend (c.sideField e) fun x => T.discVec l x (-((T.σ : ℤ) : ℝ) • Complex.I))
    (T.contDiff_blend (P := c.sideField e) (c.contDiff_fderiv_core e _) (c.periodic_fderiv_core e _)
      (A := fun l x => T.discVec l x (-((T.σ : ℤ) : ℝ) • Complex.I))
      (T.contDiff_discVec (z := fun _ => -((T.σ : ℤ) : ℝ) • Complex.I) contDiff_const)) 1

private lemma contDiff_endB : ContDiff ℝ ∞ T.endB :=
  contDiff_member (fun l => T.blend (c.upField e) fun x => T.discVec l x (1))
    (T.contDiff_blend (P := c.upField e) (c.contDiff_fderiv_core e _) (c.periodic_fderiv_core e _)
      (A := fun l x => T.discVec l x (1))
      (T.contDiff_discVec (z := fun _ => 1) contDiff_const)) 1

private lemma periodic_blend {P : ℝ → E3} (hP : Periodic P 1) (A : ℝ → E3) :
    Periodic (T.blend P A) 1 :=
  periodic_insertArc hP

/-- The change of frame from the band of a twisted curve at the crossing to the disc. -/
private lemma exists_change (Y : SignedBand F) (m : ℤ)
    (hY : ∀ q, Y.band q = Band.twist (a.thin T.pos_h.ne').band m (e.band q)) {t : ℝ}
    (ht : |Int.fract t - 1 / 8| ≤ T.r) {ϑ : ℝ}
    (hϑ : T.φ ϑ = m * Band.step (T.g (Int.fract t) / T.h)) :
    ∃ k p' m' p q : ℝ, 0 < k ∧ 0 < m' ∧
      fderiv ℝ T.Φ (edgePoint ϑ, T.g (Int.fract t))
          (-((T.σ : ℤ) : ℝ) • (Complex.I * edgePoint ϑ), 0) =
        k • c.sideField Y t + p' • deriv (c.coreCurve Y) t ∧
      fderiv ℝ T.Φ (edgePoint ϑ, T.g (Int.fract t)) (edgePoint ϑ, 0) =
        m' • c.upField Y t + p • c.sideField Y t + q • deriv (c.coreCurve Y) t := by
  have hI := ht.trans_lt T.r_lt
  have hev : ∀ᶠ u in 𝓝 (Int.fract t), e.band (u, 0) = a.band (0, T.g u) := by
    filter_upwards [((continuous_id.sub continuous_const).abs.continuousAt (x := Int.fract t))
      |>.eventually (gt_mem_nhds (show |id (Int.fract t) - 1 / 8| < T.η from hI))] with u hu
    exact T.fibre u hu
  obtain ⟨k, p', m', p, q, hk, hm, h1, h2⟩ := c.exists_frame_change T.smooth_Φ T.smooth_φ
    T.deriv_φ T.edge T.smooth_g (T.deriv_g _ hI) hev (T.sense _ hI) T.pos_h.ne' m hY hϑ
    (T.radial ϑ _ (abs_le.1 (T.abs_g_fract_le ht)))
  have hs1 := (c.periodic_fderiv_core Y ((0, 1), 0)).sub_int_mul_eq (x := t) ⌊t⌋
  have hs2 := (c.periodic_fderiv_core Y ((0, 0), 1)).sub_int_mul_eq (x := t) ⌊t⌋
  have hs3 := (c.periodic_fderiv_core Y ((1, 0), 0)).sub_int_mul_eq (x := t) ⌊t⌋
  rw [mul_one] at hs1 hs2 hs3
  simp only [sideField, upField, (c.hasDerivAt_coreCurve Y _).deriv] at h1 h2 ⊢
  rw [show Int.fract t = t - ⌊t⌋ from rfl] at h1 h2 ⊢
  simp only [hs1, hs2, hs3] at h1 h2
  exact ⟨k, p', m', p, q, hk, hm, h1, h2⟩

/-- Untwisted disc directions blended in change triangularly from the frame of `e`. -/
private lemma exists_change_blend (l t : ℝ)
    (hl : |Int.fract t - 1 / 8| ≤ T.r → T.chord l (T.g (Int.fract t)) = 1) :
    ∃ k p' m p q : ℝ, 0 < k ∧ 0 < m ∧
      T.blend (c.sideField e) (fun x => T.discVec l x (-((T.σ : ℤ) : ℝ) • Complex.I)) t =
        k • c.sideField e t + p' • deriv (c.coreCurve e) t ∧
      T.blend (c.upField e) (fun x => T.discVec l x 1) t =
        m • c.upField e t + p • c.sideField e t + q • deriv (c.coreCurve e) t := by
  simp only [T.blend_apply (P := c.sideField e) (c.periodic_fderiv_core e _),
    T.blend_apply (P := c.upField e) (c.periodic_fderiv_core e _)]
  split_ifs with htr
  · obtain ⟨k, p', m, p, q, hk, hm, h1, h2⟩ := T.exists_change e 0
      (fun q => (Band.twist_zero (a.thin T.pos_h.ne').isAnnularBand _).symm) htr (ϑ := 0)
      (by simp [T.φ_zero])
    rw [edgePoint_zero, mul_one] at h1
    rw [edgePoint_zero] at h2
    simp only [discVec, hl htr, h1, h2]
    set x := T.weight (Int.fract t)
    have hx0 : 0 ≤ x := smoothTransition.nonneg _
    have hx1 : x ≤ 1 := smoothTransition.le_one _
    have pos : ∀ y : ℝ, 0 < y → 0 < 1 - x + x * y := fun y hy => by
      rcases hx0.eq_or_lt with h | h
      · rw [← h]; simp
      · linarith [mul_pos h hy]
    exact ⟨1 - x + x * k, x * p', 1 - x + x * m, x * p, x * q, pos k hk, pos m hm,
      by module, by module⟩
  · exact ⟨1, 0, 1, 0, 0, one_pos, one_pos, by simp, by simp⟩

private lemma frame_eq_end (l : ℝ) {t : ℝ} (ht : T.r / 2 ≤ |Int.fract t - 1 / 8|) :
    T.frameA l t = T.blend (c.sideField e)
        (fun x => T.discVec l x (-((T.σ : ℤ) : ℝ) • Complex.I)) t ∧
      T.frameB l t = T.blend (c.upField e) (fun x => T.discVec l x 1) t := by
  simp only [frameA, frameB, blend, insertArc]
  split_ifs with htr
  · simp only [T.edgePoint_angle (T.le_abs_g (htr.trans_lt T.r_lt) ht), mul_one, and_self]
  · exact ⟨rfl, rfl⟩

private lemma exists_change_frame (l : ℝ) {t : ℝ} (ht : T.r / 2 ≤ |Int.fract t - 1 / 8|) :
    ∃ k p' m p q : ℝ, 0 < k ∧ 0 < m ∧
      T.frameA l t = k • c.sideField e t + p' • deriv (c.coreCurve e) t ∧
      T.frameB l t = m • c.upField e t + p • c.sideField e t + q • deriv (c.coreCurve e) t := by
  rw [(T.frame_eq_end l ht).1, (T.frame_eq_end l ht).2]
  exact T.exists_change_blend l t fun htr =>
    T.chord_of_edge (T.edgePoint_angle (T.le_abs_g (htr.trans_lt T.r_lt) ht)) l

private lemma isFrameAlong_frame (l : ℝ) : IsFrameAlong (T.curve l) (T.frameA l) (T.frameB l) := by
  intro t x y p hxy
  by_cases ht : T.r / 2 < |Int.fract t - 1 / 8|
  · obtain ⟨k, p', m, q₁, q₂, hk, hm, hA, hB⟩ := T.exists_change_frame l ht.le
    rw [hA, hB, (T.curve_eventuallyEq_core l ht).deriv_eq] at hxy
    obtain ⟨hx, hy⟩ := c.isFrameAlong_core e t (x * k + y * q₁) (y * m)
      (p - x * p' - y * q₂) (by rw [← sub_eq_zero] at hxy ⊢; rw [← hxy]; module)
    obtain rfl : y = 0 := (mul_eq_zero.1 hy).resolve_right hm.ne'
    exact ⟨(mul_eq_zero.1 (by simpa using hx)).resolve_right hk.ne', rfl⟩
  · rw [not_lt] at ht
    have htr : |Int.fract t - 1 / 8| ≤ T.r := by linarith [T.pos_r]
    simp only [frameA, frameB, T.blend_of_le _ _ ht, discVec] at hxy
    rw [T.deriv_curve l (htr.trans_lt T.r_lt), ← map_smul, ← map_smul, ← map_smul,
      ← map_add] at hxy
    have h2 := T.immersed _ (T.tube_mem l htr) hxy
    simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, smul_eq_mul, mul_zero, add_zero]
      at h2
    have hp : p = 0 :=
      (mul_eq_zero.1 h2.2.symm).resolve_right (T.deriv_g _ (htr.trans_lt T.r_lt)).ne'
    rw [hp, zero_smul] at h2
    have h3 : ((-(x * ((T.σ : ℤ) : ℝ)) : ℝ) : ℂ) * Complex.I + (y : ℂ) = 0 := by
      refine (mul_eq_zero.1
        (?_ : _ * edgePoint (T.angle (T.g (Int.fract t))) = 0)).resolve_right
          (Complex.exp_ne_zero _)
      rw [← h2.1]
      simp only [Complex.real_smul]
      push_cast
      ring
    have h4 := congrArg Complex.re h3
    have h5 := congrArg Complex.im h3
    simp at h4 h5
    exact ⟨h5, h4⟩

private lemma baseAngle_add_one (t : ℝ) :
    T.baseAngle (t + 1) = T.baseAngle t + ((-(e.sign : ℤ) : ℤ) : ℝ) * (2 * π) := by
  simp only [baseAngle]; push_cast; ring

private lemma contDiff_baseAngle : ContDiff ℝ ∞ T.baseAngle :=
  contDiff_const.mul (contDiff_const.mul contDiff_id)

end

private lemma homotopic_start :
    AreFramingsHomotopic (c.coreCurve T.twisted)
      (twoFieldFrame (c.sideField T.twisted) (c.upField T.twisted) T.baseAngle)
      (twoFieldFrame (T.frameA 0) (T.frameB 0) T.baseAngle) := by
  refine areFramingsHomotopic_twoFieldFrame_of_triangular (c.contDiff_fderiv_core _ _)
    (c.contDiff_fderiv_core _ _) (contDiff_member T.frameA T.contDiff_frameA 0)
    (contDiff_member T.frameB T.contDiff_frameB 0) T.contDiff_baseAngle
    (c.periodic_fderiv_core _ _) (c.periodic_fderiv_core _ _)
    (T.periodic_blend (c.periodic_fderiv_core e _) _)
    (T.periodic_blend (c.periodic_fderiv_core e _) _) T.baseAngle_add_one
    (c.isFrameAlong_core _) fun t => ?_
  by_cases ht : T.r / 2 < |Int.fract t - 1 / 8|
  · obtain ⟨k, p', m, p, q, hk, hm, hA, hB⟩ := T.exists_change_frame 0 ht.le
    have hev := T.thickBand_twisted_eventuallyEq ht.le
    have hd : deriv (c.coreCurve T.twisted) t = deriv (c.coreCurve e) t := by
      rw [(c.hasDerivAt_coreCurve T.twisted t).deriv, (c.hasDerivAt_coreCurve e t).deriv,
        hev.fderiv_eq]
    refine ⟨k, p', m, p, q, hk, hm, ?_, ?_⟩ <;>
      simp only [sideField, upField, hev.fderiv_eq, hd] <;> assumption
  · rw [not_lt] at ht
    obtain ⟨k, p', m, p, q, hk, hm, h1, h2⟩ := T.exists_change T.twisted T.turnCount
      T.twisted_band (t := t) (by linarith [T.pos_r]) (T.φ_angle _)
    refine ⟨k, p', m, p, q, hk, hm, ?_, ?_⟩ <;>
      simp only [frameA, frameB, T.blend_of_le _ _ ht, discVec, T.chord_zero] <;> assumption

section

omit [T2Space F]

private lemma contDiff_windingFun : ContDiff ℝ ∞ T.windingFun :=
  (T.contDiff_weight.mul (T.contDiff_winding.comp T.smooth_g)).add
    ((contDiff_const.sub T.contDiff_weight).mul (contDiff_const.mul
      (smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))))

private lemma windingFun_of_le {t : ℝ} (ht : t ≤ 1 / 8 - T.r) : T.windingFun t = 0 := by
  rw [windingFun, T.weight_of_ge (by rw [le_abs]; right; linarith [T.pos_r]),
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [T.pos_r])
      (by linarith [T.pos_r]))]
  simp

private lemma windingFun_of_ge {t : ℝ} (ht : 1 / 8 + T.r ≤ t) :
    T.windingFun t = T.turnCount := by
  rw [windingFun, T.weight_of_ge (by rw [le_abs]; left; linarith [T.pos_r]),
    smoothTransition.one_of_one_le (by
      rw [one_le_div (by linarith [T.pos_r])]; linarith [T.pos_r])]
  simp

private lemma exists_windingFun_eq {t : ℝ} (ht : T.r / 2 ≤ |t - 1 / 8|) :
    ∃ m : ℤ, T.windingFun t = m := by
  rcases le_abs'.1 ht with h1 | h1
  · refine ⟨0, ?_⟩
    rw [Int.cast_zero]
    by_cases hI : |t - 1 / 8| < T.η
    · have hs : Band.step (T.g t / T.h) = 0 := smoothTransition.zero_of_nonpos (by
        have : T.g t / T.h ≤ -1 := by
          rw [div_le_iff₀ T.pos_h]; linarith [T.le_neg t hI (by linarith)]
        linarith)
      simp only [windingFun, winding, hs, mul_zero]
      rw [show (0 : ℝ) = ((0 : ℤ) : ℝ) by simp, T.edgeParam_symm_intCast,
        smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith [T.pos_r])
          (by linarith [T.pos_r]))]
      simp
    · refine T.windingFun_of_le ?_
      rcases le_abs'.1 (not_lt.1 hI) with h2 | h2 <;> linarith [T.pos_r, T.r_lt]
  · refine ⟨T.turnCount, ?_⟩
    by_cases hI : |t - 1 / 8| < T.η
    · have hs : Band.step (T.g t / T.h) = 1 := smoothTransition.one_of_one_le (by
        have : 1 ≤ T.g t / T.h := by rw [one_le_div T.pos_h]; exact T.le_pos t hI (by linarith)
        linarith)
      simp only [windingFun, winding, hs, mul_one, T.edgeParam_symm_intCast]
      rw [smoothTransition.one_of_one_le (by
        rw [one_le_div (by linarith [T.pos_r])]; linarith [T.pos_r])]
      ring
    · refine T.windingFun_of_ge ?_
      rcases le_abs'.1 (not_lt.1 hI) with h2 | h2 <;> linarith [T.pos_r, T.r_lt]

/-- The turn of the last framing in the frame that is not turned. -/
private def endAngle (t : ℝ) : ℝ :=
  T.baseAngle t + 2 * π * turnStaircase T.turnCount T.windingFun t

private lemma twoFieldFrame_one :
    twoFieldFrame (T.frameA 1) (T.frameB 1) T.baseAngle = twoFieldFrame T.endA T.endB T.endAngle :=
  funext fun t => by
  by_cases ht : T.r / 2 ≤ |Int.fract t - 1 / 8|
  · obtain ⟨m, hm⟩ := T.exists_windingFun_eq ht
    have hα : T.endAngle t =
        T.baseAngle t + ((T.turnCount * ⌊t⌋ + m : ℤ) : ℝ) * (2 * π) := by
      simp only [endAngle, turnStaircase, hm]; push_cast; ring
    simp only [twoFieldFrame, (T.frame_eq_end 1 ht).1, (T.frame_eq_end 1 ht).2, endA, endB, hα,
      cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  · have ht' : |Int.fract t - 1 / 8| ≤ T.r / 2 := (not_le.1 ht).le
    have hα : T.endAngle t = T.baseAngle t + 2 * π * T.winding (T.g (Int.fract t)) +
        ((T.turnCount * ⌊t⌋ : ℤ) : ℝ) * (2 * π) := by
      simp only [endAngle, turnStaircase, windingFun, T.weight_of_le ht']
      push_cast; ring
    have hedge : edgePoint (T.angle (T.g (Int.fract t))) =
        Complex.cos ((2 * π * T.winding (T.g (Int.fract t)) : ℝ)) + ((T.σ : ℤ) : ℂ) *
          Complex.sin ((2 * π * T.winding (T.g (Int.fract t)) : ℝ)) * Complex.I := by
      rw [edgePoint, Complex.exp_mul_I]
      simp only [angle]
      rcases Int.units_eq_one_or T.σ with hσ | hσ <;> rw [hσ] <;> push_cast <;>
        simp [mul_assoc, mul_comm]
    simp only [twoFieldFrame, frameA, frameB, endA, endB, T.blend_of_le _ _ ht', hα,
      cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
    simp only [discVec, ← map_smul, ← map_add]
    congr 1
    simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero, hedge, Prod.mk.injEq, and_true,
      Complex.real_smul, cos_add, sin_add]
    rcases Int.units_eq_one_or T.σ with hσ | hσ <;> rw [hσ] <;> apply Complex.ext <;>
      simp <;> ring

private lemma homotopic_end (hsign : a.sign = e.sign) :
    AreFramingsHomotopic (c.coreCurve e) (twoFieldFrame T.endA T.endB T.endAngle)
      (twoFieldFrame (c.sideField e) (c.upField e) fun t => ((e.sign : ℤ) : ℝ) * (2 * π * t)) := by
  have hαs : ContDiff ℝ ∞ T.endAngle := T.contDiff_baseAngle.add (contDiff_const.mul
    (contDiff_turnStaircase (κ := 1 / 8 - T.r) (by linarith [T.r_lt, T.η_le])
      (by linarith [T.pos_r]) T.contDiff_windingFun (fun t ht => T.windingFun_of_le ht)
      fun t ht => T.windingFun_of_ge (by linarith)))
  have hαp : ∀ t, T.endAngle (t + 1) = T.endAngle t + (((e.sign : ℤ)) : ℝ) * (2 * π) :=
    fun t => by
      simp only [endAngle, T.baseAngle_add_one, turnStaircase_add_one, turnCount, hsign]
      push_cast
      ring
  refine (areFramingsHomotopic_twoFieldFrame_of_triangular (c.contDiff_fderiv_core e _)
    (c.contDiff_fderiv_core e _) T.contDiff_endA T.contDiff_endB hαs
    (c.periodic_fderiv_core e _) (c.periodic_fderiv_core e _)
    (T.periodic_blend (c.periodic_fderiv_core e _) _)
    (T.periodic_blend (c.periodic_fderiv_core e _) _) hαp (c.isFrameAlong_core e) fun t => ?_).symm
    |>.trans (areFramingsHomotopic_twoFieldFrame_of_lift (c.contDiff_fderiv_core e _)
      (c.contDiff_fderiv_core e _) hαs (contDiff_const.mul (contDiff_const.mul contDiff_id))
      (c.periodic_fderiv_core e _) (c.periodic_fderiv_core e _) hαp (fun t => by ring)
      (c.isFrameAlong_core e))
  exact T.exists_change_blend 1 t fun _ => T.chord_one _

end

end Crossing

omit [IsManifold (𝓡 2) ∞ F] in
/-- Where the core of `e` runs along a fibre of `a` near its one crossing with the core of `a`,
which bounds a disc below, two twists along a thin band about the core of `a` in the sense of `e`
give a framed link isotopic to that of `e.inverse`, for any letters above. -/
theorem exists_isIsotopic_untwist (v : List (SignedBand F)) (hb : c.BoundsDiscBelow a.core)
    {g : ℝ → ℝ} {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 16) (hg : ContDiff ℝ ∞ g)
    (hg0 : g (1 / 8) = 0) (hgd : ∀ u, |u - 1 / 8| < η → 0 < deriv g u)
    (hfib : ∀ u, |u - 1 / 8| < η → e.band (u, 0) = a.band (0, g u)) {ρ : ℝ} (hρ : 0 < ρ)
    (hrest : ∀ u ∈ Icc (0 : ℝ) 1, η / 2 ≤ |u - 1 / 8| → ∀ t, ∀ s ∈ Icc (-ρ) ρ,
      e.band (u, 0) ≠ a.band (t, s))
    (hsense : ∀ u, |u - 1 / 8| < η → ∀ w, fderiv ℝ (c.thickBand e 0) ((u, 0), 0) ((0, 1), 0) =
      fderiv ℝ (c.thickBand a 0) ((0, g u), 0) w → w.1.1 < 0)
    (hsign : a.sign = e.sign) :
    ∃ (h : ℝ) (hh : 0 < h),
      (c.layeredLink (((e.map (a.thin hh.ne').twist).map (a.thin hh.ne').twist) :: v)).IsIsotopic
        (c.layeredLink (e.inverse :: v)) := by
  -- the tube, missing the other components
  set K : Set E3 := c.coreCurve e '' Icc 0 1 ∪ ⋃ j : Fin v.length,
    (fun t => c.thickBand v[j] ((j : ℕ) + 1) ((t, 0), 0)) '' Icc 0 1
  have hK : IsCompact K := (isCompact_Icc.image (c.contDiff_coreCurve e).continuous).union
    (isCompact_iUnion fun j => isCompact_Icc.image ((c.contDiff_thickBand _ _).continuous.comp
      ((continuous_id.prodMk continuous_const).prodMk continuous_const)))
  have hKs : K ⊆ c.toFun '' (univ ×ˢ Ici 0) := by
    rintro _ (⟨t, -, rfl⟩ | hx)
    · exact ⟨(e.band (t, 0), 0), ⟨mem_univ _, le_refl (0 : ℝ)⟩, by simp [coreCurve, thickBand]⟩
    · obtain ⟨j, t, -, rfl⟩ := mem_iUnion.1 hx
      exact ⟨(v[j].band (t, 0), ((j : ℕ) : ℝ) + 1 + 0),
        ⟨mem_univ _, show (0 : ℝ) ≤ ((j : ℕ) : ℝ) + 1 + 0 by positivity⟩, rfl⟩
  have hKe : ∀ t, c.coreCurve e t ∈ K := fun t => .inl <| by
    rw [← show c.coreCurve e '' Icc (0 : ℝ) (0 + 1) = c.coreCurve e '' Icc 0 1 by rw [zero_add],
      (c.periodic_coreCurve e).image_Icc one_pos]
    exact mem_range_self t
  have hKv : ∀ (j : Fin v.length) t, c.thickBand v[j] ((j : ℕ) + 1) ((t, 0), 0) ∈ K :=
    fun j t => .inr <| mem_iUnion.2 ⟨j, by
      have hp : Periodic (fun t : ℝ => c.thickBand v[j] ((j : ℕ) + 1) ((t, 0), 0)) 1 := fun t => by
        simpa using c.thickBand_add_int v[j] ((j : ℕ) + 1) ((t, 0), 0) 1
      have := hp.image_Icc one_pos 0
      rw [zero_add] at this
      rw [this]
      exact mem_range_self t⟩
  obtain ⟨Φ, σ, φ, δ, hδ, hΦs, hφ, hφ0, hφσ, hφ1, hΦe, hinj, himm, hmiss, hrad⟩ :=
    c.exists_discTube a hb 0 hK hKs
  -- the radius of the crossing and the width of the thin band
  obtain ⟨r, hr, hrη, hrδ⟩ : ∃ r : ℝ, 0 < r ∧ r < η ∧
      ∀ t, |t - 1 / 8| ≤ r → |g t| ≤ min δ ρ := by
    obtain ⟨r₀, hr₀, hball⟩ := Metric.continuousAt_iff.1
      (hg.continuous.continuousAt (x := (1 / 8 : ℝ))) (min δ ρ) (lt_min hδ hρ)
    refine ⟨min r₀ η / 2, half_pos (lt_min hr₀ hη), by linarith [min_le_right r₀ η],
      fun t ht => ?_⟩
    have := hball (show dist t (1 / 8) < r₀ by
      rw [Real.dist_eq]; linarith [min_le_left r₀ η, lt_min hr₀ hη])
    rw [hg0, Real.dist_eq, sub_zero] at this
    exact this.le
  have hmono : StrictMonoOn g (Ioo (1 / 8 - η) (1 / 8 + η)) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) hg.continuous.continuousOn fun u hu => by
      rw [interior_Ioo] at hu
      exact hgd u (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hIoo : ∀ {t : ℝ}, |t - 1 / 8| < η → t ∈ Ioo (1 / 8 - η) (1 / 8 + η) := fun ht => by
    obtain ⟨h1, h2⟩ := abs_lt.1 ht
    exact ⟨by linarith, by linarith⟩
  set h : ℝ := min (min (-g (1 / 8 - r / 2)) (g (1 / 8 + r / 2))) ρ
  have hh0 : 0 < h := by
    refine lt_min (lt_min ?_ ?_) hρ
    · rw [neg_pos, ← hg0]
      exact hmono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    · rw [← hg0]
      exact hmono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hhρ : h ≤ ρ := min_le_right _ _
  let T : Crossing c a e :=
    { g := g, η := η, r := r, h := h, δ := δ, K := K, Φ := Φ, φ := φ, σ := σ
      pos_r := hr, r_lt := hrη, η_le := hη', pos_h := hh0, smooth_g := hg
      strictMono_g := hmono, deriv_g := hgd, fibre := hfib, sense := hsense
      abs_g_le := fun t ht => (hrδ t ht).trans (min_le_left _ _)
      le_neg := fun t ht hge => by
        have h2 := hmono.monotoneOn (hIoo ht) (⟨by linarith, by linarith⟩ :
          1 / 8 - r / 2 ∈ Ioo (1 / 8 - η) (1 / 8 + η)) hge
        linarith [(min_le_left _ ρ).trans
          (min_le_left (-g (1 / 8 - r / 2)) (g (1 / 8 + r / 2)))]
      le_pos := fun t ht hge => by
        have h2 := hmono.monotoneOn (⟨by linarith, by linarith⟩ :
          1 / 8 + r / 2 ∈ Ioo (1 / 8 - η) (1 / 8 + η)) (hIoo ht) hge
        linarith [(min_le_left _ ρ).trans
          (min_le_right (-g (1 / 8 - r / 2)) (g (1 / 8 + r / 2)))]
      off := fun u hu hη2 t s hs => hrest u hu hη2 t s
        ⟨le_trans (neg_le_neg hhρ) hs.1, hs.2.trans hhρ⟩
      smooth_Φ := hΦs, smooth_φ := hφ, φ_zero := hφ0, deriv_φ := hφσ, φ_add_one := hφ1
      edge := hΦe, injOn := hinj, immersed := himm, misses := hmiss, core_mem := hKe
      radial := hrad }
  refine ⟨h, hh0, ?_⟩
  set X := (e.map (a.thin hh0.ne').twist).map (a.thin hh0.ne').twist
  set F₀ := c.layeredLink (X :: v) with hF₀
  set i₀ : Fin F₀.numComponents := ⟨0, by simp [F₀, layeredLink]⟩
  have hne : ∀ l, ∀ j, j ≠ i₀ → ∀ s t, T.curve l s ≠ F₀.curve j t := by
    rintro l ⟨j, hj⟩ hj0 s t
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
      (show j ≠ 0 from fun h0 => hj0 (Fin.ext h0))
    have hjv : j < v.length := by simpa [F₀, layeredLink] using hj
    have hcurve : F₀.curve ⟨j + 1, hj⟩ t =
        c.thickBand v[(⟨j, hjv⟩ : Fin v.length)] ((j : ℝ) + 1) ((t, 0), 0) := by
      simp [F₀, layeredLink]
    rw [hcurve]
    exact T.curve_ne l _ (by positivity) (hKv ⟨j, hjv⟩) s t
  have hfit : ∀ l, SpatialFramedLink.FitsAt F₀ i₀ (T.curve l)
      (twoFieldFrame (T.frameA l) (T.frameB l) T.baseAngle) := fun l =>
    ⟨contDiff_member T.curve T.contDiff_curve l,
      periodic_insertArc (c.periodic_coreCurve e), T.deriv_curve_ne_zero l, T.curve_inj l, hne l,
      isFraming_twoFieldFrame (contDiff_member T.frameA T.contDiff_frameA l)
        (contDiff_member T.frameB T.contDiff_frameB l) T.contDiff_baseAngle
        (T.periodic_blend (c.periodic_fderiv_core e _) _)
        (T.periodic_blend (c.periodic_fderiv_core e _) _) T.baseAngle_add_one
        (T.isFrameAlong_frame l)⟩
  have hself := SpatialFramedLink.fitsAt_self F₀ i₀
  have hc0 : F₀.curve i₀ = c.coreCurve X := c.layeredLink_cons_curve X v
  have hw0 : F₀.framing i₀ = twoFieldFrame (c.sideField X) (c.upField X) T.baseAngle :=
    c.layeredLink_cons_framing X v
  have hH0 : T.curve 0 = c.coreCurve X := T.curve_zero
  have hfit0 : SpatialFramedLink.FitsAt F₀ i₀ (F₀.curve i₀)
      (twoFieldFrame (T.frameA 0) (T.frameB 0) T.baseAngle) := by
    have := hfit 0
    rwa [hH0, ← hc0] at this
  set wG := twoFieldFrame (c.sideField e) (c.upField e) fun t => ((e.sign : ℤ) : ℝ) * (2 * π * t)
  have hwG : IsFraming (c.coreCurve e) wG := isFraming_twoFieldFrame (k := (e.sign : ℤ))
    (c.contDiff_fderiv_core e _) (c.contDiff_fderiv_core e _)
    (contDiff_const.mul (contDiff_const.mul contDiff_id))
    (c.periodic_fderiv_core e _) (c.periodic_fderiv_core e _) (fun t => by ring)
    (c.isFrameAlong_core e)
  have hfitG : SpatialFramedLink.FitsAt F₀ i₀ (T.curve 1) wG :=
    { hfit 1 with isFraming := T.curve_one ▸ hwG }
  have s1 := SpatialFramedLink.isIsotopic_replace_self F₀ i₀
  have s2 : (SpatialFramedLink.replace hself).IsIsotopic (SpatialFramedLink.replace hfit0) :=
    SpatialFramedLink.isIsotopic_replace_framing hself hfit0 (by
      rw [hc0, hw0]; exact T.homotopic_start)
  have s3 : (SpatialFramedLink.replace hfit0).IsIsotopic (SpatialFramedLink.replace (hfit 1)) :=
    SpatialFramedLink.isIsotopic_replace (C := T.curve)
      (W := fun l => twoFieldFrame (T.frameA l) (T.frameB l) T.baseAngle) T.contDiff_curve
      (contDiff_cos_smul_add_sin_smul T.contDiff_frameA T.contDiff_frameB
        (T.contDiff_baseAngle.comp contDiff_snd)) hfit hfit0 (hfit 1)
      (hH0.trans hc0.symm) rfl rfl rfl
  have s4 : (SpatialFramedLink.replace (hfit 1)).IsIsotopic (SpatialFramedLink.replace hfitG) :=
    SpatialFramedLink.isIsotopic_replace_framing (hfit 1) hfitG (by
      rw [T.curve_one, T.twoFieldFrame_one]; exact T.homotopic_end hsign)
  refine s1.trans (s2.trans (s3.trans (s4.trans ?_)))
  set G := c.layeredLink (e.inverse :: v)
  set R := SpatialFramedLink.replace hfitG
  have hcG : ∀ j : Fin R.numComponents, G.curve j = R.curve j ∧ G.framing j = R.framing j := by
    intro j
    change Fin F₀.numComponents at j
    rcases eq_or_ne j i₀ with rfl | hj
    · simp only [R, SpatialFramedLink.replace_curve_self, SpatialFramedLink.replace_framing_self]
      refine ⟨?_, ?_⟩
      · rw [T.curve_one]
        exact c.layeredLink_cons_curve e.inverse v
      · refine (c.layeredLink_cons_framing e.inverse v).trans (funext fun t => ?_)
        simp [wG, SignedBand.inverse]
        rfl
    · simp only [R, SpatialFramedLink.replace_curve_of_ne _ hj,
        SpatialFramedLink.replace_framing_of_ne _ hj]
      obtain ⟨j, hj'⟩ := j
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero
        (show j ≠ 0 from fun h0 => hj (Fin.ext h0))
      exact ⟨rfl, rfl⟩
  exact ⟨Equiv.refl _, SpatialFramedLink.isIsotopicVia_of_family (F := R) (G := G) (Equiv.refl _)
    (H := fun j _ => R.curve j) (W := fun j _ => R.framing j)
    (fun j => (R.smooth j).comp contDiff_snd) (fun j => (R.isFraming j).smooth.comp contDiff_snd)
    (fun j _ => R.periodic j) (fun j _ => R.deriv_ne_zero j) (fun _ => R.eq_imp)
    (fun j _ => R.isFraming j) (fun _ => rfl) (fun _ => rfl)
    (fun j => (hcG j).1.symm) fun j => (hcG j).2.symm⟩

end LayerCollar

end Canon
