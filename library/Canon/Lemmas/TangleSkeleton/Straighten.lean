/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.TangleSkeleton.Figure
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Straightening a tangle near its end points

The arcs of a tangle may meet the top and the bottom face of the box perpendicularly without
being vertical segments near their end points. This file shows that the difference is
immaterial: such a tangle is joined to a tangle whose arcs are vertical segments near their end
points by a smooth family of tangles in the same box, with the same end points and with arcs
perpendicular to the faces at their end points.

The family pulls a first and a last piece of every arc horizontally onto the vertical line
through the end point of the piece, and leaves all heights and the rest of the tangle as they
are. The pieces are so short that the height is strictly monotone along them and that the
pulled pieces stay in small balls around the end points, which the rest of the tangle does
not meet.

## Main definitions

* `Tangle.pullArc`: a curve pulled towards the verticals through its two end points.
* `Tangle.StraightenScale`, `Tangle.straighten`: the lengths that make the pull an isotopy, and
  the pulled tangle.

## Main statements

* `Tangle.continuous_toFun`: a tangle is a continuous map on its skeleton.
* `Tangle.exists_straightenScale`: every tangle with arcs perpendicular to the faces at their
  end points has such lengths.
* `Tangle.exists_straightening`: the family that straightens the tangle near its end points.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Tangle

variable {X : TangleSkeleton}

/-- Two tangles with the same box, the same curves and the same end points are equal. -/
theorem eq_of_fields_eq {T T' : Tangle X} (hw : T.width = T'.width) (hh : T.height = T'.height)
    (hc : T.circ = T'.circ) (ha : T.arc = T'.arc) (ht : T.topX = T'.topX)
    (hb : T.bottomX = T'.bottomX) : T = T' := by
  cases T
  cases T'
  simp only at hw hh hc ha ht hb
  subst hw hh hc ha ht hb
  rfl

/-! ### Continuity -/

/-- The circles of a tangle are continuous maps. -/
theorem continuous_circ (T : Tangle X) (i : Fin X.circles) : Continuous (T.circ i) :=
  (isLocalHomeomorph_circleExp.isOpenMap.isQuotientMap Circle.exp.continuous
    Circle.exp_surjective).continuous_iff.2 (T.circ_contDiff i).continuous

/-- A tangle is a continuous map on the points of its skeleton. -/
theorem continuous_toFun (T : Tangle X) : Continuous T.toFun :=
  Continuous.sumElim (continuous_prod_of_discrete_left.2 fun i => T.continuous_circ i)
    (continuous_prod_of_discrete_left.2 fun j =>
      (T.arc_contDiff j).continuous.comp continuous_subtype_val)

/-! ### The two ends of an arc -/

/-- The parameter of an arc seen from its end `b`: the distance of the parameter `s` from the
parameter of the end, which is `1` for the final end and `0` for the initial end. -/
def endParam (b : Bool) (s : ℝ) : ℝ := if b then 1 - s else s

theorem endParam_end (b : Bool) : endParam b (if b then 1 else 0) = 0 := by
  cases b <;> simp [endParam]

theorem endParam_other_end (b : Bool) : endParam b (if b then 0 else 1) = 1 := by
  cases b <;> simp [endParam]

theorem continuous_endParam (b : Bool) : Continuous (endParam b) := by
  cases b
  · exact continuous_id
  · exact continuous_const.sub continuous_id

theorem endParam_injective (b : Bool) : Function.Injective (endParam b) := by
  cases b
  · exact fun _ _ h => h
  · exact fun _ _ h => sub_right_injective h

/-- The points of an arc near its end `b` form an interval. -/
theorem convex_endParam_le (b : Bool) (d : ℝ) :
    Convex ℝ {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ endParam b s ≤ d} := by
  cases b
  · exact (convex_Icc 0 1).inter (convex_Iic d)
  · have : {s : ℝ | s ∈ Icc (0 : ℝ) 1 ∧ endParam true s ≤ d} = Icc 0 1 ∩ Ici (1 - d) := by
      ext s
      simp only [endParam, mem_ofPred_eq, mem_inter_iff, mem_Ici, if_true]
      exact and_congr_right fun _ => sub_le_comm
    rw [this]
    exact (convex_Icc 0 1).inter (convex_Ici _)

theorem abs_sub_end_eq (b : Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    |s - (if b then 1 else 0)| = endParam b s := by
  cases b
  · simp [endParam, abs_of_nonneg hs.1]
  · simp only [endParam, if_true]
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hs.2)]

/-! ### The rest of a tangle stays away from its end points -/

/-- The points of a tangle that are close to the end `b` of the arc `j` lie on this arc, close
to this end. -/
theorem exists_forall_dist_end_lt (T : Tangle X) (j : Fin X.arcs) (b : Bool) {d : ℝ}
    (hd : 0 < d) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ p : X.Point, dist (T.toFun p) (T.arc j (if b then 1 else 0)) < ρ →
      ∃ s : unitInterval, p = .inr (j, s) ∧ endParam b s < d := by
  let U : Set X.Point := {p | ∃ s : unitInterval, p = .inr (j, s) ∧ endParam b s < d}
  have hU : IsOpen U := by
    rw [isOpen_sum_iff]
    constructor
    · convert isOpen_empty
      ext p
      simp [U]
    · have : Sum.inr ⁻¹' U =
          (Prod.fst ⁻¹' {j}) ∩ {q : Fin X.arcs × unitInterval | endParam b q.2 < d} := by
        ext ⟨j', s⟩
        simp only [U, mem_preimage, mem_ofPred_eq, mem_inter_iff, mem_singleton_iff]
        constructor
        · rintro ⟨s', h, hs'⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj h)
          exact ⟨rfl, hs'⟩
        · rintro ⟨rfl, hs'⟩
          exact ⟨s, rfl, hs'⟩
      rw [this]
      exact ((isOpen_discrete _).preimage continuous_fst).inter
        (isOpen_lt ((continuous_endParam b).comp
          (continuous_subtype_val.comp continuous_snd)) continuous_const)
  have hK : IsClosed (T.toFun '' Uᶜ) :=
    (hU.isClosed_compl.isCompact.image T.continuous_toFun).isClosed
  let τ : unitInterval := if b then 1 else 0
  have hτ : ((τ : unitInterval) : ℝ) = if b then 1 else 0 := by
    cases b <;> simp [τ]
  have he : T.arc j (if b then 1 else 0) ∉ T.toFun '' Uᶜ := by
    rintro ⟨p, hp, hpe⟩
    have : p = .inr (j, τ) := T.injective (by rw [← hτ] at hpe; exact hpe)
    refine hp ⟨τ, this, ?_⟩
    rw [hτ, endParam_end]
    exact hd
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hK.isOpen_compl _ he
  refine ⟨ρ, hρ, fun p hp => ?_⟩
  by_contra hpU
  exact hball (Metric.mem_ball.2 hp) ⟨p, hpU, rfl⟩

/-! ### The lengths of the straightening -/

/-- Lengths that make the pull of a tangle towards the verticals through its end points an
isotopy: along the pieces of length `zone` at the ends of the arcs the height is strictly
monotone, the balls of radius `radius` around the end points meet the tangle in these pieces
only, and the pieces of length `2 δ` at the ends of the arcs lie in the balls of half this
radius. -/
structure StraightenScale (T : Tangle X) where
  /-- The length of the pieces at the ends of the arcs along which the height is monotone. -/
  zone : ℝ
  /-- The radius of the balls around the end points that meet the tangle in these pieces. -/
  radius : ℝ
  /-- Half the length of the pieces that are pulled. -/
  δ : ℝ
  δ_pos : 0 < δ
  two_mul_δ_le : 2 * δ ≤ zone
  zone_le : zone ≤ 1 / 2
  deriv_ne_zero : ∀ j b, ∀ s ∈ Icc (0 : ℝ) 1, endParam b s ≤ zone → deriv (T.arc j) s 2 ≠ 0
  injOn : ∀ j b, InjOn (fun s => T.arc j s 2) {s | s ∈ Icc (0 : ℝ) 1 ∧ endParam b s ≤ zone}
  dist_lt : ∀ j b, ∀ s ∈ Icc (0 : ℝ) 1, endParam b s ≤ 2 * δ →
    dist (T.arc j s) (T.arc j (if b then 1 else 0)) < radius / 2
  of_dist_lt : ∀ j b, ∀ p : X.Point,
    dist (T.toFun p) (T.arc j (if b then 1 else 0)) < radius →
      ∃ s : unitInterval, p = .inr (j, s) ∧ endParam b s < zone

/-- An arc that is perpendicular to the face of the box at its end `b` has a height with
nonzero derivative, and hence strictly monotone, along a piece at this end. -/
theorem eventually_height_injOn (T : Tangle X) (j : Fin X.arcs) (b : Bool)
    (hT : deriv (T.arc j) (if b then 1 else 0) 0 = 0 ∧
      deriv (T.arc j) (if b then 1 else 0) 1 = 0) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), (∀ s ∈ Icc (0 : ℝ) 1, endParam b s ≤ d → deriv (T.arc j) s 2 ≠ 0) ∧
      InjOn (fun s => T.arc j s 2) {s | s ∈ Icc (0 : ℝ) 1 ∧ endParam b s ≤ d} := by
  set τ : ℝ := if b then 1 else 0 with hτ
  have hτ01 : τ ∈ Icc (0 : ℝ) 1 := by
    cases b
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have h2 : deriv (T.arc j) τ 2 ≠ 0 := fun h => by
    refine T.arc_deriv_ne_zero j τ hτ01 ?_
    ext i
    fin_cases i
    · exact hT.1
    · exact hT.2
    · exact h
  have hcont : Continuous fun s => deriv (T.arc j) τ 2 * deriv (T.arc j) s 2 :=
    continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
      ((T.arc_contDiff j).continuous_deriv (by simp)))
  obtain ⟨η, hη, hpos⟩ := Metric.eventually_nhds_iff.1
    (hcont.continuousAt.eventually (lt_mem_nhds (mul_self_pos.2 h2)))
  refine eventually_of_mem (Ioo_mem_nhdsGT hη) fun d hd => ?_
  have hF : ∀ s ∈ Icc (0 : ℝ) 1, endParam b s ≤ d →
      0 < deriv (T.arc j) τ 2 * deriv (T.arc j) s 2 := fun s hs hsd =>
    hpos (by rw [Real.dist_eq, hτ, abs_sub_end_eq b hs]; exact hsd.trans_lt hd.2)
  refine ⟨fun s hs hsd h => ?_, fun s hs s' hs' hss' => ?_⟩
  · have := hF s hs hsd
    rw [h, mul_zero] at this
    exact lt_irrefl _ this
  · have hmono : StrictMonoOn (fun s => deriv (T.arc j) τ 2 * T.arc j s 2)
        {s | s ∈ Icc (0 : ℝ) 1 ∧ endParam b s ≤ d} := by
      refine strictMonoOn_of_deriv_pos (convex_endParam_le b d)
        (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp
          (T.arc_contDiff j).continuous)).continuousOn fun x hx => ?_
      rw [((T.hasDerivAt_arc_apply j 2 x).const_mul _).deriv]
      exact hF x (interior_subset hx).1 (interior_subset hx).2
    exact hmono.injOn hs hs' (congrArg (fun v => deriv (T.arc j) τ 2 * v) hss')

/-- A tangle whose arcs are perpendicular to the top and bottom faces at their end points has
lengths for the straightening. -/
theorem exists_straightenScale (T : Tangle X)
    (hT : ∀ j, ∀ s ∈ ({0, 1} : Set ℝ), deriv (T.arc j) s 0 = 0 ∧ deriv (T.arc j) s 1 = 0) :
    Nonempty T.StraightenScale := by
  have hmem : ∀ b : Bool, (if b then (1 : ℝ) else 0) ∈ ({0, 1} : Set ℝ) := by
    intro b
    cases b <;> simp
  -- the length of the pieces along which the height is monotone
  obtain ⟨zone, ⟨hzone, hzone'⟩, hz⟩ :
      ∃ zone : ℝ, (0 < zone ∧ zone ≤ 1 / 2) ∧ ∀ jb : Fin X.arcs × Bool,
        (∀ s ∈ Icc (0 : ℝ) 1, endParam jb.2 s ≤ zone → deriv (T.arc jb.1) s 2 ≠ 0) ∧
        InjOn (fun s => T.arc jb.1 s 2) {s | s ∈ Icc (0 : ℝ) 1 ∧ endParam jb.2 s ≤ zone} :=
    ((eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
      fun d hd => (⟨hd.1, hd.2.le⟩ : 0 < d ∧ d ≤ 1 / 2)).and
        (eventually_all.2 fun jb : Fin X.arcs × Bool =>
          T.eventually_height_injOn jb.1 jb.2 (hT jb.1 _ (hmem jb.2)))).exists
  -- the radius of the balls around the end points
  obtain ⟨radius, hradius, hr⟩ : ∃ radius : ℝ, 0 < radius ∧ ∀ jb : Fin X.arcs × Bool,
      ∀ p : X.Point, dist (T.toFun p) (T.arc jb.1 (if jb.2 then 1 else 0)) < radius →
        ∃ s : unitInterval, p = .inr (jb.1, s) ∧ endParam jb.2 s < zone := by
    have : ∀ jb : Fin X.arcs × Bool, ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ p : X.Point,
        dist (T.toFun p) (T.arc jb.1 (if jb.2 then 1 else 0)) < ρ →
          ∃ s : unitInterval, p = .inr (jb.1, s) ∧ endParam jb.2 s < zone := fun jb => by
      obtain ⟨ρ, hρ, h⟩ := T.exists_forall_dist_end_lt jb.1 jb.2 hzone
      exact eventually_of_mem (Ioo_mem_nhdsGT hρ) fun ρ' hρ' p hp => h p (hp.trans hρ'.2)
    obtain ⟨ρ, hρ, h⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 this)).exists
    exact ⟨ρ, hρ, h⟩
  -- the length of the pieces that are pulled
  obtain ⟨δ, ⟨hδ, hδ'⟩, hd⟩ : ∃ δ : ℝ, (0 < δ ∧ 2 * δ ≤ zone) ∧ ∀ jb : Fin X.arcs × Bool,
      ∀ s ∈ Icc (0 : ℝ) 1, endParam jb.2 s ≤ 2 * δ →
        dist (T.arc jb.1 s) (T.arc jb.1 (if jb.2 then 1 else 0)) < radius / 2 := by
    have : ∀ jb : Fin X.arcs × Bool, ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1,
        endParam jb.2 s ≤ 2 * δ →
          dist (T.arc jb.1 s) (T.arc jb.1 (if jb.2 then 1 else 0)) < radius / 2 := fun jb => by
      obtain ⟨η, hη, h⟩ := Metric.continuousAt_iff.1
        ((T.arc_contDiff jb.1).continuous.continuousAt (x := if jb.2 then 1 else 0))
        (radius / 2) (half_pos hradius)
      refine eventually_of_mem (Ioo_mem_nhdsGT (half_pos hη)) fun δ hδ s hs hsd => h ?_
      rw [Real.dist_eq, abs_sub_end_eq jb.2 hs]
      linarith [hδ.2]
    exact ((eventually_of_mem (Ioo_mem_nhdsGT (half_pos hzone))
      fun d hd => (⟨hd.1, by linarith [hd.2]⟩ : 0 < d ∧ 2 * d ≤ zone)).and
        (eventually_all.2 this)).exists
  exact ⟨⟨zone, radius, δ, hδ, hδ', hzone', fun j b => (hz (j, b)).1, fun j b => (hz (j, b)).2,
    fun j b => hd (j, b), fun j b => hr (j, b)⟩⟩

/-! ### Pulling a curve towards the verticals through its end points -/

/-- The weight of the pull: `1` up to `δ` and `0` from `2 δ` on. -/
def pullCutoff (δ s : ℝ) : ℝ := Real.smoothTransition (2 - s / δ)

theorem pullCutoff_of_le {δ s : ℝ} (hδ : 0 < δ) (h : s ≤ δ) : pullCutoff δ s = 1 :=
  Real.smoothTransition.one_of_one_le (by
    have : s / δ ≤ 1 := (div_le_one hδ).2 h
    linarith)

theorem pullCutoff_of_two_mul_le {δ s : ℝ} (hδ : 0 < δ) (h : 2 * δ ≤ s) : pullCutoff δ s = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    have : 2 ≤ s / δ := (le_div_iff₀ hδ).2 h
    linarith)

theorem pullCutoff_nonneg (δ s : ℝ) : 0 ≤ pullCutoff δ s :=
  Real.smoothTransition.nonneg _

theorem pullCutoff_le_one (δ s : ℝ) : pullCutoff δ s ≤ 1 :=
  Real.smoothTransition.le_one _

theorem contDiff_pullCutoff (δ : ℝ) : ContDiff ℝ ∞ (pullCutoff δ) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const δ))

/-- Points of space with equal coordinates are equal. -/
theorem vec_congr {a b c a' b' c' : ℝ} (ha : a = a') (hb : b = b') (hc : c = c') :
    (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) = !₂[a', b', c'] := by
  rw [ha, hb, hc]

/-- The coordinates of the velocity of a curve in space are the derivatives of its
coordinates. -/
theorem deriv_apply_eq {f : ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ} (hf : DifferentiableAt ℝ f s)
    (i : Fin 3) : deriv f s i = deriv (fun s => f s i) s :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s hf.hasDerivAt).deriv.symm

/-- The curve `γ` pulled with strength `θ` towards the vertical lines through its points at the
parameters `0` and `1`: the pull moves the points horizontally, it has full weight on the
pieces of length `δ` at the two ends and no weight outside the pieces of length `2 δ`. For
`θ = 1` the pieces of length `δ` become vertical segments, for `θ = 0` nothing moves. -/
def pullArc (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (δ θ s : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[γ s 0 + θ * (pullCutoff δ s * (γ 0 0 - γ s 0) + pullCutoff δ (1 - s) * (γ 1 0 - γ s 0)),
    γ s 1 - θ * (pullCutoff δ s + pullCutoff δ (1 - s)) * γ s 1, γ s 2]

variable {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {δ θ s : ℝ}

theorem pullArc_apply_two (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (δ θ s : ℝ) :
    pullArc γ δ θ s 2 = γ s 2 :=
  rfl

/-- With strength `0` the pull moves nothing. -/
theorem pullArc_zero (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (δ s : ℝ) : pullArc γ δ 0 s = γ s :=
  (vec_congr (by ring) (by ring) rfl).trans (vec_apply_eq _)

/-- The pull does not move the points outside the pieces of length `2 δ` at the two ends. -/
theorem pullArc_of_middle (hδ : 0 < δ) (h0 : 2 * δ ≤ s) (h1 : s ≤ 1 - 2 * δ) :
    pullArc γ δ θ s = γ s := by
  have e0 : pullCutoff δ s = 0 := pullCutoff_of_two_mul_le hδ h0
  have e1 : pullCutoff δ (1 - s) = 0 := pullCutoff_of_two_mul_le hδ (by linarith)
  exact (vec_congr (by rw [e0, e1]; ring) (by rw [e0, e1]; ring) rfl).trans (vec_apply_eq _)

/-- On the half of the curve at the end `b` only the pull towards the vertical through this end
acts. -/
theorem pullArc_of_endParam_le (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (b : Bool)
    (h : endParam b s ≤ 1 / 2) :
    pullArc γ δ θ s =
      !₂[γ s 0 + θ * pullCutoff δ (endParam b s) * (γ (if b then 1 else 0) 0 - γ s 0),
        (1 - θ * pullCutoff δ (endParam b s)) * γ s 1, γ s 2] := by
  cases b
  · have e1 : pullCutoff δ (1 - s) = 0 :=
      pullCutoff_of_two_mul_le hδ (by simp only [endParam] at h; norm_num at h; linarith)
    refine vec_congr ?_ ?_ rfl
    · simp only [endParam, e1]
      norm_num
      ring
    · simp only [endParam, e1]
      norm_num
      ring
  · have e0 : pullCutoff δ s = 0 :=
      pullCutoff_of_two_mul_le hδ (by simp only [endParam] at h; norm_num at h; linarith)
    refine vec_congr ?_ ?_ rfl
    · simp only [endParam, e0]
      norm_num
      ring
    · simp only [endParam, e0]
      norm_num
      ring

/-- The pulled curve depends smoothly on the strength of the pull and on the parameter. -/
theorem contDiff_pullArc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hγ : ContDiff ℝ ∞ γ) (δ : ℝ) {θ σ : E → ℝ} (hθ : ContDiff ℝ ∞ θ) (hσ : ContDiff ℝ ∞ σ) :
    ContDiff ℝ ∞ fun p => pullArc γ δ (θ p) (σ p) := by
  have hγ' : ∀ i, ContDiff ℝ ∞ fun p => γ (σ p) i := fun i =>
    (contDiff_euclidean.1 hγ i).comp hσ
  have h0 : ContDiff ℝ ∞ fun p => pullCutoff δ (σ p) := (contDiff_pullCutoff δ).comp hσ
  have h1 : ContDiff ℝ ∞ fun p => pullCutoff δ (1 - σ p) :=
    (contDiff_pullCutoff δ).comp (contDiff_const.sub hσ)
  exact contDiff_vec3
    ((hγ' 0).add (hθ.mul ((h0.mul (contDiff_const.sub (hγ' 0))).add
      (h1.mul (contDiff_const.sub (hγ' 0))))))
    ((hγ' 1).sub ((hθ.mul (h0.add h1)).mul (hγ' 1))) (hγ' 2)

theorem contDiff_pullArc_right (hγ : ContDiff ℝ ∞ γ) (δ θ : ℝ) :
    ContDiff ℝ ∞ (pullArc γ δ θ) :=
  contDiff_pullArc hγ δ contDiff_const contDiff_id

/-- The pull does not change the vertical component of the velocity. -/
theorem deriv_pullArc_apply_two (hγ : ContDiff ℝ ∞ γ) (δ θ s : ℝ) :
    deriv (pullArc γ δ θ) s 2 = deriv γ s 2 := by
  rw [deriv_apply_eq ((contDiff_pullArc_right hγ δ θ).differentiable (by simp)).differentiableAt,
    deriv_apply_eq (hγ.differentiable (by simp)).differentiableAt]
  rfl

/-- On the pieces of length `δ` at the two ends the pull multiplies the horizontal components
of the velocity by `1 - θ`. -/
theorem deriv_pullArc_apply_of_endParam_lt (hγ : ContDiff ℝ ∞ γ) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)
    (θ : ℝ) (b : Bool) (h : endParam b s < δ) (i : Fin 3) (hi : i ≠ 2) :
    deriv (pullArc γ δ θ) s i = (1 - θ) * deriv γ s i := by
  have hev : pullArc γ δ θ =ᶠ[𝓝 s] fun s' =>
      !₂[(1 - θ) * γ s' 0 + θ * γ (if b then 1 else 0) 0, (1 - θ) * γ s' 1, γ s' 2] := by
    filter_upwards [(isOpen_lt (continuous_endParam b) continuous_const).mem_nhds h] with s' hs'
    have hs'' : endParam b s' < δ := hs'
    rw [pullArc_of_endParam_le hδ hδ' b (by linarith), pullCutoff_of_le hδ hs''.le]
    exact vec_congr (by ring) (by ring) rfl
  have hd : ∀ i, HasDerivAt (fun s => γ s i) (deriv γ s i) s := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s
      (hγ.differentiable (by simp)).differentiableAt.hasDerivAt
  rw [hev.deriv_eq, (EuclideanSurface.hasDerivAt_vec3 (((hd 0).const_mul (1 - θ)).add_const _)
    ((hd 1).const_mul (1 - θ)) (hd 2)).deriv]
  fin_cases i
  · rfl
  · rfl
  · exact absurd rfl hi

/-- The pull moves the points of the half of the curve at the end `b` no further from this
end, when the end lies in the plane `y = 0`. -/
theorem dist_pullArc_le (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (hθ : θ ∈ Icc (0 : ℝ) 1) (b : Bool)
    (h : endParam b s ≤ 1 / 2) (hy : γ (if b then 1 else 0) 1 = 0) :
    dist (pullArc γ δ θ s) (γ (if b then 1 else 0)) ≤ dist (γ s) (γ (if b then 1 else 0)) := by
  set k : ℝ := pullCutoff δ (endParam b s) with hk
  have hk0 : 0 ≤ k := pullCutoff_nonneg _ _
  have hk1 : k ≤ 1 := pullCutoff_le_one _ _
  have hc0 : 0 ≤ 1 - θ * k := by nlinarith [hθ.1, hθ.2, mul_le_one₀ hθ.2 hk0 hk1]
  have hc1 : 1 - θ * k ≤ 1 := by nlinarith [mul_nonneg hθ.1 hk0]
  have hc : (1 - θ * k) ^ 2 ≤ 1 := pow_le_one₀ hc0 hc1
  rw [pullArc_of_endParam_le hδ hδ' b h, EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  refine Real.sqrt_le_sqrt ?_
  simp only [Fin.sum_univ_three, Real.dist_eq, sq_abs]
  have e0 : (!₂[γ s 0 + θ * k * (γ (if b then 1 else 0) 0 - γ s 0), (1 - θ * k) * γ s 1,
      γ s 2] : EuclideanSpace ℝ (Fin 3)) 0 - γ (if b then 1 else 0) 0 =
        (1 - θ * k) * (γ s 0 - γ (if b then 1 else 0) 0) := by
    change γ s 0 + θ * k * (γ (if b then 1 else 0) 0 - γ s 0) - γ (if b then 1 else 0) 0 = _
    ring
  have e1 : (!₂[γ s 0 + θ * k * (γ (if b then 1 else 0) 0 - γ s 0), (1 - θ * k) * γ s 1,
      γ s 2] : EuclideanSpace ℝ (Fin 3)) 1 - γ (if b then 1 else 0) 1 =
        (1 - θ * k) * (γ s 1 - γ (if b then 1 else 0) 1) := by
    change (1 - θ * k) * γ s 1 - γ (if b then 1 else 0) 1 = _
    rw [hy]
    ring
  rw [e0, e1, mul_pow, mul_pow]
  simp only [Matrix.cons_val]
  nlinarith [mul_le_of_le_one_left (sq_nonneg (γ s 0 - γ (if b then 1 else 0) 0)) hc,
    mul_le_of_le_one_left (sq_nonneg (γ s 1 - γ (if b then 1 else 0) 1)) hc]

/-- The pull keeps the points of the curve in the open box, when the two ends of the curve lie
over the box and in the plane `y = 0`. -/
theorem pullArc_mem_tangleBoxInterior (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (hθ : θ ∈ Icc (0 : ℝ) 1)
    {w h : ℝ} (hγ : γ s ∈ tangleBoxInterior w h) (h0 : γ 0 0 ∈ Ioo 0 w)
    (h1 : γ 1 0 ∈ Ioo 0 w) : pullArc γ δ θ s ∈ tangleBoxInterior w h := by
  obtain ⟨b, hb⟩ : ∃ b : Bool, endParam b s ≤ 1 / 2 := by
    rcases le_total s (1 / 2) with hs | hs
    · exact ⟨false, hs⟩
    · exact ⟨true, by simp only [endParam, if_true]; linarith⟩
  have hk0 : 0 ≤ pullCutoff δ (endParam b s) := pullCutoff_nonneg _ _
  have hk1 : pullCutoff δ (endParam b s) ≤ 1 := pullCutoff_le_one _ _
  have hc : θ * pullCutoff δ (endParam b s) ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hθ.1 hk0, mul_le_one₀ hθ.2 hk0 hk1⟩
  have hend : γ (if b then 1 else 0) 0 ∈ Ioo 0 w := by
    cases b
    · exact h0
    · exact h1
  rw [pullArc_of_endParam_le hδ hδ' b hb]
  refine ⟨?_, ?_, hγ.2.2⟩
  · exact (convex_Ioo 0 w).add_smul_sub_mem hγ.1 hend hc
  · have := (convex_Ioo (-1 : ℝ) 1).add_smul_sub_mem hγ.2.1 (by norm_num : (0 : ℝ) ∈ Ioo (-1) 1) hc
    have e : (1 - θ * pullCutoff δ (endParam b s)) * γ s 1 =
        γ s 1 + (θ * pullCutoff δ (endParam b s)) • (0 - γ s 1) := by
      rw [smul_eq_mul]
      ring
    change (1 - θ * pullCutoff δ (endParam b s)) * γ s 1 ∈ Ioo (-1 : ℝ) 1
    rw [e]
    exact this

/-- The pull fixes the two ends of the curve, when they lie in the plane `y = 0`. -/
theorem pullArc_end (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4) (θ : ℝ) (b : Bool)
    (hy : γ (if b then 1 else 0) 1 = 0) :
    pullArc γ δ θ (if b then 1 else 0) = γ (if b then 1 else 0) := by
  rw [pullArc_of_endParam_le hδ hδ' b (by rw [endParam_end]; norm_num)]
  exact (vec_congr (by ring) (by rw [hy, mul_zero]) rfl).trans (vec_apply_eq _)

/-! ### The straightened tangle -/

/-- The ends of the arcs lie over the box. -/
theorem arc_end_apply_zero_mem (T : Tangle X) (j : Fin X.arcs) (b : Bool) :
    T.arc j (if b then 1 else 0) 0 ∈ Ioo 0 T.width := by
  rw [T.arc_end j b]
  rcases X.ends (j, b) with k | k
  · exact T.topX_mem k
  · exact T.bottomX_mem k

/-- The parameter of the end `b` of an arc, as a point of the unit interval. -/
def endPoint (b : Bool) : unitInterval := if b then 1 else 0

theorem coe_endPoint (b : Bool) : ((endPoint b : unitInterval) : ℝ) = if b then 1 else 0 := by
  cases b <;> simp [endPoint]

namespace StraightenScale

variable {T : Tangle X} (c : T.StraightenScale)

theorem δ_le : c.δ ≤ 1 / 4 := by
  linarith [c.two_mul_δ_le, c.zone_le]

/-- The pulled curves are regular: along the pulled pieces the height has nonzero derivative,
and the rest does not move. -/
theorem deriv_pullArc_ne_zero (θ : ℝ) (j : Fin X.arcs) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    deriv (pullArc (T.arc j) c.δ θ) s ≠ 0 := by
  have key : ∀ b : Bool, endParam b s ≤ 2 * c.δ → deriv (pullArc (T.arc j) c.δ θ) s ≠ 0 := by
    intro b hb h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simp only at h2
    rw [deriv_pullArc_apply_two (T.arc_contDiff j)] at h2
    exact c.deriv_ne_zero j b s hs (hb.trans c.two_mul_δ_le) h2
  by_cases h0 : 2 * c.δ < s
  · by_cases h1 : s < 1 - 2 * c.δ
    · have hev : pullArc (T.arc j) c.δ θ =ᶠ[𝓝 s] T.arc j := by
        filter_upwards [Ioo_mem_nhds h0 h1] with s' hs'
        exact pullArc_of_middle c.δ_pos hs'.1.le hs'.2.le
      rw [hev.deriv_eq]
      exact T.arc_deriv_ne_zero j s hs
    · exact key true (by simp only [endParam, if_true]; linarith)
  · exact key false (by simp only [endParam]; norm_num; linarith)

/-- The curves of the pulled tangle, as a map on the skeleton. -/
def pulledFun (θ : ℝ) : X.Point → EuclideanSpace ℝ (Fin 3) :=
  Sum.elim (fun p => T.circ p.1 p.2) fun p => pullArc (T.arc p.1) c.δ θ p.2

theorem pulledFun_apply_two (θ : ℝ) (p : X.Point) : c.pulledFun θ p 2 = T.toFun p 2 := by
  rcases p with p | p <;> rfl

/-- A point of the pulled tangle has not moved, or it lies on a pulled piece of an arc and
close to the end point of this piece. -/
theorem pulledFun_eq_or {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (p : X.Point) :
    c.pulledFun θ p = T.toFun p ∨ ∃ (j : Fin X.arcs) (b : Bool) (s : unitInterval),
      p = .inr (j, s) ∧ endParam b s ≤ 2 * c.δ ∧
        dist (c.pulledFun θ p) (T.arc j (if b then 1 else 0)) < c.radius / 2 := by
  rcases p with p | ⟨j, s⟩
  · exact Or.inl rfl
  · have key : ∀ b : Bool, endParam b s ≤ 2 * c.δ →
        dist (c.pulledFun θ (.inr (j, s))) (T.arc j (if b then 1 else 0)) < c.radius / 2 :=
      fun b hb => (dist_pullArc_le c.δ_pos c.δ_le hθ b
        (by linarith [c.two_mul_δ_le, c.zone_le]) (T.arc_end_apply_one j b)).trans_lt
          (c.dist_lt j b s s.2 hb)
    by_cases h0 : 2 * c.δ ≤ (s : ℝ)
    · by_cases h1 : (s : ℝ) ≤ 1 - 2 * c.δ
      · exact Or.inl (pullArc_of_middle c.δ_pos h0 h1)
      · have hb : endParam true s ≤ 2 * c.δ := by
          simp only [endParam, if_true]
          linarith
        exact Or.inr ⟨j, true, s, rfl, hb, key true hb⟩
    · have hb : endParam false s ≤ 2 * c.δ := by
        simp only [endParam]
        norm_num
        linarith
      exact Or.inr ⟨j, false, s, rfl, hb, key false hb⟩

/-- A point on a pulled piece does not meet the points that have not moved. -/
theorem eq_of_pulledFun_eq {θ : ℝ} {j : Fin X.arcs} {b : Bool} {s : unitInterval}
    (hs : endParam b s ≤ 2 * c.δ)
    (hd : dist (c.pulledFun θ (.inr (j, s))) (T.arc j (if b then 1 else 0)) < c.radius / 2)
    {q : X.Point} (hq : c.pulledFun θ q = T.toFun q)
    (hpq : c.pulledFun θ (.inr (j, s)) = c.pulledFun θ q) : (.inr (j, s) : X.Point) = q := by
  have hz : T.arc j s 2 = T.toFun q 2 := by
    rw [← c.pulledFun_apply_two θ q, ← hpq]
    rfl
  have hr : dist (T.toFun q) (T.arc j (if b then 1 else 0)) < c.radius := by
    rw [← hq, ← hpq]
    linarith [dist_nonneg.trans_lt hd]
  obtain ⟨s', rfl, hs'⟩ := c.of_dist_lt j b q hr
  have := c.injOn j b ⟨s.2, hs.trans c.two_mul_δ_le⟩ ⟨s'.2, hs'.le⟩ hz
  rw [Subtype.ext this]

/-- The pulled curves are embedded and disjoint. -/
theorem pulledFun_injective {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    Function.Injective (c.pulledFun θ) := by
  intro p q hpq
  rcases c.pulledFun_eq_or hθ p with hp | ⟨j, b, s, rfl, hs, hd⟩
  · rcases c.pulledFun_eq_or hθ q with hq | ⟨j', b', s', rfl, hs', hd'⟩
    · exact T.injective (hp.symm.trans (hpq.trans hq))
    · exact (c.eq_of_pulledFun_eq hs' hd' hp hpq.symm).symm
  · rcases c.pulledFun_eq_or hθ q with hq | ⟨j', b', s', rfl, hs', hd'⟩
    · exact c.eq_of_pulledFun_eq hs hd hq hpq
    · have hee : dist (T.toFun (.inr (j', endPoint b'))) (T.arc j (if b then 1 else 0)) <
          c.radius := by
        have e : T.toFun (.inr (j', endPoint b')) = T.arc j' (if b' then 1 else 0) := by
          rw [← coe_endPoint]
          rfl
        rw [e]
        calc dist (T.arc j' (if b' then 1 else 0)) (T.arc j (if b then 1 else 0))
            ≤ dist (T.arc j' (if b' then 1 else 0)) (c.pulledFun θ (.inr (j', s'))) +
              dist (c.pulledFun θ (.inr (j', s'))) (T.arc j (if b then 1 else 0)) :=
              dist_triangle _ _ _
          _ < c.radius / 2 + c.radius / 2 :=
              add_lt_add (by rw [dist_comm]; exact hd') (by rw [← hpq]; exact hd)
          _ = c.radius := add_halves _
      obtain ⟨s₀, h₀, hs₀⟩ := c.of_dist_lt j b _ hee
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj h₀)
      have hb : b' = b := by
        by_contra hne
        have h1 : endParam b ((endPoint b' : unitInterval) : ℝ) = 1 := by
          rw [coe_endPoint]
          cases b <;> cases b' <;> simp_all [endParam]
        linarith [c.zone_le]
      subst hb
      have hz : T.arc j' s 2 = T.arc j' s' 2 := by
        have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hpq
        exact this
      have := c.injOn j' b' ⟨s.2, hs.trans c.two_mul_δ_le⟩ ⟨s'.2, hs'.trans c.two_mul_δ_le⟩ hz
      rw [Subtype.ext this]

end StraightenScale

/-- The tangle `T` with a first and a last piece of each arc pulled with strength `θ` towards
the vertical lines through the end points of the arc. -/
def straighten (T : Tangle X) (c : T.StraightenScale) (θ : ℝ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    Tangle X where
  width := T.width
  height := T.height
  width_pos := T.width_pos
  height_pos := T.height_pos
  circ := T.circ
  arc j := pullArc (T.arc j) c.δ θ
  circ_contDiff := T.circ_contDiff
  arc_contDiff j := contDiff_pullArc_right (T.arc_contDiff j) _ _
  circ_deriv_ne_zero := T.circ_deriv_ne_zero
  arc_deriv_ne_zero j _ hs := c.deriv_pullArc_ne_zero θ j hs
  injective := c.pulledFun_injective hθ
  topX := T.topX
  bottomX := T.bottomX
  topX_strictMono := T.topX_strictMono
  bottomX_strictMono := T.bottomX_strictMono
  topX_mem := T.topX_mem
  bottomX_mem := T.bottomX_mem
  arc_end j b :=
    (pullArc_end c.δ_pos c.δ_le θ b (T.arc_end_apply_one j b)).trans (T.arc_end j b)
  circ_mem := T.circ_mem
  arc_mem j _ hs := pullArc_mem_tangleBoxInterior c.δ_pos c.δ_le hθ (T.arc_mem j _ hs)
    (T.arc_end_apply_zero_mem j false) (T.arc_end_apply_zero_mem j true)

/-- **Straightening a tangle near its end points.** A tangle whose arcs are perpendicular to
the top and bottom faces of the box at their end points is joined to a tangle whose arcs are
vertical segments near their end points by a smooth family of tangles with the same box, the
same end points and the same circles, whose arcs are perpendicular to the faces at their end
points. -/
theorem exists_straightening (T : Tangle X)
    (hT : ∀ j, ∀ s ∈ ({0, 1} : Set ℝ), deriv (T.arc j) s 0 = 0 ∧ deriv (T.arc j) s 1 = 0) :
    ∃ H : ℝ → Tangle X, H 0 = T ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ j, ∀ s ∈ Icc 0 ε ∪ Icc (1 - ε) 1,
        deriv ((H 1).arc j) s 0 = 0 ∧ deriv ((H 1).arc j) s 1 = 0) ∧
      (∀ u, (H u).width = T.width ∧ (H u).height = T.height ∧ (H u).topX = T.topX ∧
        (H u).bottomX = T.bottomX ∧ (H u).circ = T.circ ∧ ∀ j, ∀ s ∈ ({0, 1} : Set ℝ),
          deriv ((H u).arc j) s 0 = 0 ∧ deriv ((H u).arc j) s 1 = 0) ∧
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).circ i (Circle.exp p.2)) ∧
      ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (H p.1).arc j p.2 := by
  obtain ⟨c⟩ := T.exists_straightenScale hT
  refine ⟨fun u => T.straighten c (Real.smoothTransition u)
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩, ?_,
    ⟨c.δ / 2, half_pos c.δ_pos, ?_⟩, fun u => ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩,
    fun i => (T.circ_contDiff i).comp contDiff_snd,
    fun j => contDiff_pullArc (T.arc_contDiff j) c.δ
      (Real.smoothTransition.contDiff.comp contDiff_fst) contDiff_snd⟩
  · refine eq_of_fields_eq rfl rfl rfl ?_ rfl rfl
    funext j s
    change pullArc (T.arc j) c.δ (Real.smoothTransition 0) s = T.arc j s
    rw [Real.smoothTransition.zero_of_nonpos le_rfl, pullArc_zero]
  · intro j s hs
    change deriv (pullArc (T.arc j) c.δ (Real.smoothTransition 1)) s 0 = 0 ∧
      deriv (pullArc (T.arc j) c.δ (Real.smoothTransition 1)) s 1 = 0
    rw [Real.smoothTransition.one_of_one_le le_rfl]
    obtain ⟨b, hb⟩ : ∃ b : Bool, endParam b s < c.δ := by
      rcases hs with hs | hs
      · exact ⟨false, by simp only [endParam]; norm_num; linarith [hs.2, c.δ_pos]⟩
      · exact ⟨true, by simp only [endParam, if_true]; linarith [hs.1, c.δ_pos]⟩
    rw [deriv_pullArc_apply_of_endParam_lt (T.arc_contDiff j) c.δ_pos c.δ_le 1 b hb 0
      (by decide), deriv_pullArc_apply_of_endParam_lt (T.arc_contDiff j) c.δ_pos c.δ_le 1 b hb 1
      (by decide)]
    simp
  · intro j s hs
    obtain ⟨b, rfl⟩ : ∃ b : Bool, s = if b then 1 else 0 := by
      rcases hs with rfl | rfl
      · exact ⟨false, by simp⟩
      · exact ⟨true, by simp⟩
    change deriv (pullArc (T.arc j) c.δ (Real.smoothTransition u)) _ 0 = 0 ∧
      deriv (pullArc (T.arc j) c.δ (Real.smoothTransition u)) _ 1 = 0
    have hb : endParam b (if b then 1 else 0) < c.δ := by
      rw [endParam_end]
      exact c.δ_pos
    rw [deriv_pullArc_apply_of_endParam_lt (T.arc_contDiff j) c.δ_pos c.δ_le _ b hb 0
      (by decide), deriv_pullArc_apply_of_endParam_lt (T.arc_contDiff j) c.δ_pos c.δ_le _ b hb 1
      (by decide), (hT j _ hs).1, (hT j _ hs).2, mul_zero]
    exact ⟨rfl, rfl⟩

end Tangle
