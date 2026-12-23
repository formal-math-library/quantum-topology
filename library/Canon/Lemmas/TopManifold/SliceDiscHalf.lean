/-
A slice disc of a capped circle, folded onto a half-ball.
-/
import Canon.Lemmas.TopManifold.FaceGluing
import Canon.Lemmas.TopManifold.HalfBallFold
import Canon.Lemmas.Topology.SphereCone
import Canon.TopManifold.SliceKnot

/-!
# Halves of slice discs

Let a disc of the closed ball be bounded by a circle `K` of the sphere that near the hemisphere
`σ y₀ ≥ 0` is the great circle `y₂ = y₃ = 0`.  The fold of the ball onto the half-ball
`σ y₀ ≤ 0` carries it to a disc bounded by the part of `K` in `σ y₀ ≤ 0` and a segment of the
flat face, and this disc is parametrised by a half-disc.

## Main results

* `TopManifold.ballInclusion`: the sphere in the ball.
* `TopManifold.hemisphereChart`: the orthogonal projection of an open hemisphere.
* `TopManifold.IsCappedSliceDisc`: a slice disc with such a cap, together with its parameters.
* `TopManifold.IsCappedSliceDisc.exists_param`: the parametrisation of the folded disc.

This file contains lemmas and auxiliary definitions for them only.
-/

open Set Metric Topology

noncomputable section

namespace TopManifold

/-- The unit sphere in the closed unit ball. -/
abbrev ballInclusion {n : ℕ} :
    sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  inclusion sphere_subset_closedBall

/-- The great circle `y₂ = y₃ = 0`, read as a predicate. -/
def OnGreatCircle (s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : Prop :=
  (s : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (s : EuclideanSpace ℝ (Fin 4)) 3 = 0

variable {σ : ℝ}

/-- A point of the sphere from three coordinates, the fourth one solved for. -/
theorem norm_insertNth_sqrt (i : Fin 4) (hσ : σ * σ = 1) {u : Fin 3 → ℝ}
    (hu : ∑ j, u j ^ 2 ≤ 1) :
    ‖(WithLp.toLp 2 (i.insertNth (σ * √(1 - ∑ j, u j ^ 2)) u) : EuclideanSpace ℝ (Fin 4))‖ = 1 := by
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_succAbove _ i]
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  rw [mul_pow, Real.sq_sqrt (by linarith), sq σ, hσ]
  ring

/-- The coordinates of a point of the sphere other than the `i`-th. -/
theorem sum_succAbove_sq (i : Fin 4) (s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ∑ j, (s : EuclideanSpace ℝ (Fin 4)) (i.succAbove j) ^ 2 =
      1 - (s : EuclideanSpace ℝ (Fin 4)) i ^ 2 := by
  have h := EuclideanSpace.real_norm_sq_eq (s : EuclideanSpace ℝ (Fin 4))
  rw [mem_sphere_zero_iff_norm.1 s.2, Fin.sum_univ_succAbove _ i] at h
  linarith

/-- **The orthogonal projection of the open hemisphere `σ yᵢ > 0`.** -/
def hemisphereChart (i : Fin 4) (hσ : σ * σ = 1) :
    OpenPartialHomeomorph (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (Fin 3 → ℝ) where
  toFun s j := (s : EuclideanSpace ℝ (Fin 4)) (i.succAbove j)
  invFun u :=
    if h : ∑ j, u j ^ 2 ≤ 1 then
      ⟨_, mem_sphere_zero_iff_norm.2 (norm_insertNth_sqrt i hσ h)⟩
    else ⟨EuclideanSpace.single i 1, by simp⟩
  source := {s | 0 < σ * (s : EuclideanSpace ℝ (Fin 4)) i}
  target := {u | ∑ j, u j ^ 2 < 1}
  map_source' s hs := by
    show ∑ j, (s : EuclideanSpace ℝ (Fin 4)) (i.succAbove j) ^ 2 < 1
    rw [sum_succAbove_sq]
    have hne : (s : EuclideanSpace ℝ (Fin 4)) i ≠ 0 := fun h => by
      rw [mem_ofPred_eq, h, mul_zero] at hs
      exact lt_irrefl _ hs
    nlinarith [sq_pos_of_ne_zero hne]
  map_target' u hu := by
    have hu' : ∑ j, u j ^ 2 < 1 := hu
    show 0 < σ * _
    rw [dif_pos hu'.le]
    simp only [Fin.insertNth_apply_same]
    rw [← mul_assoc, hσ, one_mul]
    exact Real.sqrt_pos.2 (by linarith)
  left_inv' s hs := by
    have hs' : 0 < σ * (s : EuclideanSpace ℝ (Fin 4)) i := hs
    have h := sum_succAbove_sq i s
    rw [dif_pos (by rw [h]; nlinarith [sq_nonneg ((s : EuclideanSpace ℝ (Fin 4)) i)])]
    refine Subtype.ext (PiLp.ext fun l => ?_)
    refine Fin.succAboveCases i ?_ (fun j => ?_) l
    · simp only [Fin.insertNth_apply_same]
      rw [h, sub_sub_cancel, Real.sqrt_sq_eq_abs]
      rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
      · rw [abs_of_nonneg (by linarith), one_mul]
      · rw [abs_of_nonpos (by linarith)]
        ring
    · simp only [Fin.insertNth_apply_succAbove]
  right_inv' u hu := by
    have hu' : ∑ j, u j ^ 2 < 1 := hu
    funext j
    rw [dif_pos hu'.le]
    simp only [Fin.insertNth_apply_succAbove]
  open_source := isOpen_lt continuous_const (by fun_prop)
  open_target := isOpen_lt (by fun_prop) continuous_const
  continuousOn_toFun := Continuous.continuousOn (by fun_prop)
  continuousOn_invFun := by
    rw [IsEmbedding.subtypeVal.isInducing.continuousOn_iff]
    have hc : Continuous fun u : Fin 3 → ℝ =>
        (WithLp.toLp 2 (i.insertNth (σ * √(1 - ∑ j, u j ^ 2)) u) : EuclideanSpace ℝ (Fin 4)) :=
      (PiLp.continuous_toLp 2 _).comp (Continuous.finInsertNth i (by fun_prop) continuous_id)
    refine hc.continuousOn.congr fun u hu => ?_
    have hu' : ∑ j, u j ^ 2 < 1 := hu
    simp [dif_pos hu'.le]

/-- The values of the projection. -/
theorem hemisphereChart_apply (i : Fin 4) (hσ : σ * σ = 1)
    (s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (j : Fin 3) :
    hemisphereChart i hσ s j = (s : EuclideanSpace ℝ (Fin 4)) (i.succAbove j) :=
  rfl

/-- The projections along the first two coordinates flatten the great circle. -/
theorem onAxis_hemisphereChart_iff {i : Fin 4} (hi : (i : ℕ) < 2) (hσ : σ * σ = 1)
    (s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    OnAxis (hemisphereChart i hσ s) ↔ OnGreatCircle s := by
  fin_cases i <;> first | exact Iff.rfl | simp at hi

/-- A slice disc `D` of the image `K` of the unit circle under `f`, which is the great circle
`y₂ = y₃ = 0` on an open set `W` around the hemisphere `σ y₀ ≥ 0`, the semicircle `σ p₀ ≥ 0` being
carried onto its half by the inclusion of the plane. -/
structure IsCappedSliceDisc (σ : ℝ) (D : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1))
    (f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (W : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) : Prop where
  sign : σ * σ = 1
  continuous : Continuous f
  injective : Function.Injective f
  disc : IsSliceDisc D (ballInclusion '' range f)
  isOpen : IsOpen W
  hemisphere : ∀ s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
    0 ≤ σ * (s : EuclideanSpace ℝ (Fin 4)) 0 → s ∈ W
  flat : ∀ s ∈ W, s ∈ range f ↔ OnGreatCircle s
  cap : ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, 0 ≤ σ * (p : EuclideanSpace ℝ (Fin 2)) 0 →
    (f p : EuclideanSpace ℝ (Fin 4)) =
      !₂[(p : EuclideanSpace ℝ (Fin 2)) 0, (p : EuclideanSpace ℝ (Fin 2)) 1, 0, 0]

namespace IsCappedSliceDisc

variable {D : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {f : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {W : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (h : IsCappedSliceDisc σ D f W)

include h

/-- The disc meets the sphere in the circle. -/
theorem mem_iff_of_sphere (s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    ballInclusion s ∈ D ↔ s ∈ range f := by
  have hb := h.disc.boundary_eq_inter_sphere
  constructor
  · intro hs
    have hm : ballInclusion s ∈
        ballInclusion '' range f :=
      hb ▸ ⟨hs, mem_sphere_zero_iff_norm.1 s.2⟩
    obtain ⟨t, ht, e⟩ := hm
    exact inclusion_injective _ e ▸ ht
  · exact fun hs => h.disc.subset ⟨s, hs, rfl⟩

/-- The folded disc. -/
def piece : Set (closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  Subtype.val '' (halfBallFold h.sign '' D)

/-- Membership in the folded disc, in the half-ball. -/
theorem mem_piece_iff (z : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hz : σ * (z : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0) :
    z ∈ h.piece ↔ (halfBallFold h.sign).symm ⟨z, hz⟩ ∈ D := by
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rwa [Subtype.coe_eta, Homeomorph.symm_apply_apply]
  · exact fun hy => ⟨_, ⟨_, hy, rfl⟩, by rw [Homeomorph.apply_symm_apply]⟩

/-- The folded disc lies in the half-ball. -/
theorem piece_subset {z : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1} (hz : z ∈ h.piece) :
    σ * (z : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0 := by
  obtain ⟨y, -, rfl⟩ := hz
  exact y.2

/-- The folded disc is closed. -/
theorem isCompact_piece : IsCompact h.piece :=
  (h.disc.isCompact.image (halfBallFold h.sign).continuous).image continuous_subtype_val

/-- **The folded disc meets the flat face in the segment `y₂ = y₃ = 0`.** -/
theorem mem_piece_iff_of_face {z : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hz : (z : EuclideanSpace ℝ (Fin 4)) 0 = 0) :
    z ∈ h.piece ↔
      (z : EuclideanSpace ℝ (Fin 4)) 2 = 0 ∧ (z : EuclideanSpace ℝ (Fin 4)) 3 = 0 := by
  have hz' : σ * (z : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0 := by rw [hz, mul_zero]
  set y := (halfBallFold h.sign).symm ⟨z, hz'⟩ with hy
  have hyz : (halfBallFold h.sign y).1 = z := by rw [hy, Homeomorph.apply_symm_apply]
  obtain ⟨h1, h0⟩ := (halfBallFold_apply_zero_eq_zero_iff h.sign y).1 (by rw [hyz, hz])
  have hc : ∀ i : Fin 4, i ≠ 0 → (z : EuclideanSpace ℝ (Fin 4)) i = y.1 i := fun i hi => by
    rw [← hyz, halfBallFold_apply_of_ne _ _ hi]
  rw [h.mem_piece_iff z hz', ← hy, hc 2 (by decide), hc 3 (by decide)]
  exact (h.mem_iff_of_sphere ⟨y.1, mem_sphere_zero_iff_norm.2 h1⟩).trans
    (h.flat ⟨y.1, mem_sphere_zero_iff_norm.2 h1⟩ (h.hemisphere _ h0))

/-- The semicircle `σ p₀ ≤ 0` is carried into the hemisphere `σ y₀ ≤ 0`. -/
theorem mul_apply_nonpos {p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1}
    (hp : σ * (p : EuclideanSpace ℝ (Fin 2)) 0 ≤ 0) :
    σ * (f p : EuclideanSpace ℝ (Fin 4)) 0 ≤ 0 := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨h2, h3⟩ := (h.flat _ (h.hemisphere _ hcon.le)).1 ⟨p, rfl⟩
  let q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    ⟨!₂[(f p : EuclideanSpace ℝ (Fin 4)) 0, (f p : EuclideanSpace ℝ (Fin 4)) 1], by
      rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have := EuclideanSpace.real_norm_sq_eq (f p : EuclideanSpace ℝ (Fin 4))
      rw [mem_sphere_zero_iff_norm.1 (f p).2, Fin.sum_univ_four, h2, h3] at this
      simp
      linarith⟩
  have hq : f q = f p := Subtype.ext (by
    rw [h.cap q (by simpa [q] using hcon.le)]
    ext i
    fin_cases i <;> simp [q, h2, h3])
  rw [← h.injective hq] at hp
  simp [q] at hp
  linarith

/-- A parametrisation of the disc that is `f` on the unit circle. -/
theorem exists_disc_param :
    ∃ e : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ D,
      ∀ p : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (e (ballInclusion p) :
          closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) =
          ballInclusion (f p) := by
  obtain ⟨-, e, he⟩ := h.disc
  have hmem : ∀ p, ∃ q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (e (ballInclusion q) : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) =
        ballInclusion (f p) := fun p => by
    obtain ⟨q, hq, hqp⟩ := (Set.ext_iff.1 he _).2 ⟨f p, ⟨p, rfl⟩, rfl⟩
    exact ⟨⟨q.1, mem_sphere_zero_iff_norm.2 hq⟩, hqp⟩
  choose φ hφ using hmem
  have hinc : IsEmbedding fun q : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 =>
      (e (ballInclusion q) : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    IsEmbedding.subtypeVal.comp
      (e.isEmbedding.comp (IsEmbedding.inclusion sphere_subset_closedBall))
  have hφc : Continuous φ := hinc.continuous_iff.2
    (((continuous_inclusion sphere_subset_closedBall).comp h.continuous).congr fun p => (hφ p).symm)
  have hφi : Function.Injective φ := fun p p' hp =>
    h.injective (inclusion_injective _ ((hφ p).symm.trans (hp ▸ hφ p')))
  have hφs : Function.Surjective φ := fun q => by
    have hq : (e (ballInclusion q) :
        closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
          ballInclusion '' range f :=
      he ▸ ⟨ballInclusion q, mem_sphere_zero_iff_norm.1 q.2, rfl⟩
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ := hq
    exact ⟨p, hinc.injective ((hφ p).trans hp)⟩
  have : CompactSpace (sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  let k : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ ⟨hφi, hφs⟩) hφc
  refine ⟨(Homeomorph.SphereCone.coneHomeomorph k).trans e, fun p => ?_⟩
  have hk : Homeomorph.SphereCone.coneHomeomorph k (ballInclusion p) =
      ballInclusion (φ p) := Subtype.ext
    (Homeomorph.SphereCone.cone_of_norm_eq_one k (mem_sphere_zero_iff_norm.1 p.2))
  show (e (Homeomorph.SphereCone.coneHomeomorph k _) :
    closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) = _
  rw [hk, hφ]

/-- **The parametrisation of the folded disc by a half-disc**: it carries the diameter to the
segment, the half-circle as `f` does, and only the diameter to the flat face. -/
theorem exists_param :
    ∃ P : {p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 |
        σ * (p : EuclideanSpace ℝ (Fin 2)) 0 ≤ 0} → closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Continuous P ∧ Function.Injective P ∧ range P = h.piece ∧
      (∀ p, (p.1 : EuclideanSpace ℝ (Fin 2)) 0 = 0 →
        (P p : EuclideanSpace ℝ (Fin 4)) = !₂[0, (p.1 : EuclideanSpace ℝ (Fin 2)) 1, 0, 0]) ∧
      (∀ p, (P p : EuclideanSpace ℝ (Fin 4)) 0 = 0 → (p.1 : EuclideanSpace ℝ (Fin 2)) 0 = 0) ∧
      ∀ (p) (t : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1),
        p.1 = ballInclusion t → P p = ballInclusion (f t) := by
  obtain ⟨e, he⟩ := h.exists_disc_param
  refine ⟨fun p => (halfBallFold (n := 4) h.sign
      ((e ((halfBallFold (n := 2) h.sign).symm p)) :
        closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1)).1,
    continuous_subtype_val.comp ((halfBallFold (n := 4) h.sign).continuous.comp
      (continuous_subtype_val.comp (e.continuous.comp
        (halfBallFold (n := 2) h.sign).symm.continuous))),
    fun p p' hp => (halfBallFold (n := 2) h.sign).symm.injective (e.injective (Subtype.ext
      ((halfBallFold (n := 4) h.sign).injective (Subtype.ext hp)))), ?_, fun p hp => ?_,
    fun p hp => ?_, fun p t hpt => ?_⟩
  · ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, ⟨_, (e _).2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨halfBallFold h.sign (e.symm ⟨y, hy⟩), by simp⟩
  · set q := (halfBallFold h.sign).symm p with hq
    have hqp : (halfBallFold h.sign q).1 = p.1 := by rw [hq, Homeomorph.apply_symm_apply]
    obtain ⟨h1, h0⟩ := (halfBallFold_apply_zero_eq_zero_iff h.sign q).1 (by rw [hqp, hp])
    have hi : ballInclusion (⟨q.1, mem_sphere_zero_iff_norm.2 h1⟩ :
        sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) = q := Subtype.ext rfl
    have h1' : (p.1 : EuclideanSpace ℝ (Fin 2)) 1 = q.1 1 := by
      rw [← hqp, halfBallFold_apply_of_ne _ _ (by decide)]
    show ((halfBallFold h.sign (e q).1).1 : EuclideanSpace ℝ (Fin 4)) = _
    rw [← hi, he]
    set y := ballInclusion (f ⟨q.1, mem_sphere_zero_iff_norm.2 h1⟩)
    have hy : (y : EuclideanSpace ℝ (Fin 4)) = !₂[q.1 0, q.1 1, 0, 0] := h.cap _ h0
    have hy0 := (halfBallFold_apply_zero_eq_zero_iff h.sign y).2
      ⟨mem_sphere_zero_iff_norm.1 (f _).2, by rw [hy]; simpa using h0⟩
    ext i
    fin_cases i
    · exact hy0
    all_goals
      show ((halfBallFold h.sign y).1 : EuclideanSpace ℝ (Fin 4)) _ = _
      rw [halfBallFold_apply_of_ne _ _ (by decide), hy, h1']
      simp
  · set q := (halfBallFold h.sign).symm p with hq
    have hqp : (halfBallFold h.sign q).1 = p.1 := by rw [hq, Homeomorph.apply_symm_apply]
    obtain ⟨h1, h0⟩ := (halfBallFold_apply_zero_eq_zero_iff h.sign _).1 hp
    set s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
      ⟨(e q).1.1, mem_sphere_zero_iff_norm.2 h1⟩ with hs
    have hsD : ballInclusion s ∈ D := by
      rw [show ballInclusion s = (e q).1 from Subtype.ext rfl]
      exact (e q).2
    obtain ⟨t, ht⟩ := (h.mem_iff_of_sphere s).1 hsD
    have hqt : q = ballInclusion t :=
      e.injective (Subtype.ext ((Subtype.ext rfl : (e q).1 = ballInclusion s)
        |>.trans (ht ▸ (he t).symm)))
    have ht0 : 0 ≤ σ * (t : EuclideanSpace ℝ (Fin 2)) 0 := by
      by_contra hn
      rw [not_le] at hn
      have h3 := h.mul_apply_nonpos hn.le
      rw [ht] at h3
      -- the point lies on both hemispheres, hence is an end of the cap
      have h4 : σ * (s : EuclideanSpace ℝ (Fin 4)) 0 = 0 := le_antisymm h3 h0
      obtain ⟨c2, c3⟩ := (h.flat s (h.hemisphere s h4.ge)).1 ⟨t, ht⟩
      have hσ0 : σ ≠ 0 := fun e0 => by simpa [e0] using h.sign
      have c0 : (s : EuclideanSpace ℝ (Fin 4)) 0 = 0 := (mul_eq_zero.1 h4).resolve_left hσ0
      let u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
        ⟨!₂[0, (s : EuclideanSpace ℝ (Fin 4)) 1], by
          rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
            EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
          have := EuclideanSpace.real_norm_sq_eq (s : EuclideanSpace ℝ (Fin 4))
          rw [mem_sphere_zero_iff_norm.1 s.2, Fin.sum_univ_four, c0, c2, c3] at this
          show (0 : ℝ) ^ 2 + (s : EuclideanSpace ℝ (Fin 4)) 1 ^ 2 = 1
          linarith⟩
      have hu : f u = f t := by
        rw [ht]
        refine Subtype.ext ?_
        rw [h.cap u (by simp [u])]
        ext i
        fin_cases i <;> simp [u, c0, c2, c3]
      rw [← h.injective hu] at hn
      simp [u] at hn
    rw [← hqp, halfBallFold_apply_zero_eq_zero_iff, hqt]
    exact ⟨mem_sphere_zero_iff_norm.1 t.2, ht0⟩
  · have ht : ‖(p.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      rw [hpt]
      exact mem_sphere_zero_iff_norm.1 t.2
    have hfix : (halfBallFold h.sign).symm p = p.1 := (halfBallFold h.sign).injective <| by
      rw [Homeomorph.apply_symm_apply]
      exact Subtype.ext (halfBallFold_of_norm_eq_one h.sign ht p.2).symm
    show (halfBallFold h.sign (e ((halfBallFold h.sign).symm p)).1).1 = _
    rw [hfix, hpt, he]
    exact halfBallFold_of_norm_eq_one h.sign (mem_sphere_zero_iff_norm.1 (f t).2)
      (h.mul_apply_nonpos (p := t) (le_of_eq_of_le (by rw [hpt]) p.2))

end IsCappedSliceDisc

end TopManifold
