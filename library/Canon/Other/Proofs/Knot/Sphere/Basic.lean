import Canon.Other.Proofs.Knot.Link.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The three-sphere as the one-point completion of Euclidean space

`SphereThree` is the unit sphere of `ℝ⁴`. Inverse stereographic projection from the north pole
`(0, 0, 0, 1)` identifies `ℝ³` with the complement of that pole; it carries links in `ℝ³` to
subsets of the sphere.
-/

noncomputable section

open scoped ContDiff

namespace Canon

/-- The 3-sphere: the vectors of unit length in Euclidean four-space.
-/
abbrev SphereThree : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace SphereThree

/-- A point of the sphere has squared coordinates adding up to one. -/
lemma sq_sum_eq_one (q : SphereThree) :
    q.1 0 ^ 2 + q.1 1 ^ 2 + q.1 2 ^ 2 + q.1 3 ^ 2 = 1 := by
  have h : ‖q.1‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 q.2]; norm_num
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four] at h
  simpa using h

/-- A vector whose squared coordinates add up to one, as a point of the sphere. -/
def mk' (x : EuclideanSpace ℝ (Fin 4)) (h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1) :
    SphereThree :=
  ⟨x, mem_sphere_zero_iff_norm.2 <| by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_four]
    simp [h]⟩

/-- The pole `(0, 0, 0, 1)`, the point at infinity of `ℝ³`. -/
def northPole : SphereThree := mk' !₂[0, 0, 0, 1] (by simp)

lemma eq_northPole_iff (q : SphereThree) : q = northPole ↔ q.1 3 = 1 := by
  refine ⟨fun h => by simp [h, northPole, mk'], fun h => ?_⟩
  have hs := sq_sum_eq_one q
  rw [h] at hs
  have h0 : q.1 0 = 0 := by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1), sq_nonneg (q.1 2)]
  have h1 : q.1 1 = 0 := by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1), sq_nonneg (q.1 2)]
  have h2 : q.1 2 = 0 := by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1), sq_nonneg (q.1 2)]
  ext i
  fin_cases i <;> simp [northPole, mk', h0, h1, h2, h]

end SphereThree

open SphereThree

/-- The squared length of a vector of `ℝ³`, written in coordinates. -/
def sqLength (p : EuclideanSpace ℝ (Fin 3)) : ℝ := p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2

lemma sqLength_add_one_pos (p : EuclideanSpace ℝ (Fin 3)) : 0 < sqLength p + 1 := by
  unfold sqLength; positivity

/-- Inverse stereographic projection from the north pole,
`p ↦ (2p, ‖p‖² − 1) / (‖p‖² + 1)`.

-/
def toSphereThree (p : EuclideanSpace ℝ (Fin 3)) : SphereThree :=
  mk' !₂[2 * p 0 / (sqLength p + 1), 2 * p 1 / (sqLength p + 1), 2 * p 2 / (sqLength p + 1),
      (sqLength p - 1) / (sqLength p + 1)] (by
    have := (sqLength_add_one_pos p).ne'
    simp only [Matrix.cons_val]
    field_simp
    simp only [sqLength]
    ring)

/-- Stereographic projection from the north pole. -/
def ofSphereThree (q : SphereThree) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q.1 0 / (1 - q.1 3), q.1 1 / (1 - q.1 3), q.1 2 / (1 - q.1 3)]

lemma toSphereThree_ne_northPole (p : EuclideanSpace ℝ (Fin 3)) :
    toSphereThree p ≠ northPole := by
  rw [Ne, eq_northPole_iff]
  simp [toSphereThree, mk', div_eq_one_iff_eq (sqLength_add_one_pos p).ne']
  linarith

lemma ofSphereThree_toSphereThree (p : EuclideanSpace ℝ (Fin 3)) :
    ofSphereThree (toSphereThree p) = p := by
  have := (sqLength_add_one_pos p).ne'
  ext i
  fin_cases i <;> simp [ofSphereThree, toSphereThree, mk'] <;> field_simp <;> ring_nf

lemma toSphereThree_ofSphereThree {q : SphereThree} (hq : q ≠ northPole) :
    toSphereThree (ofSphereThree q) = q := by
  rw [Ne, eq_northPole_iff] at hq
  have h3 : (1 : ℝ) - q.1 3 ≠ 0 := sub_ne_zero.2 (Ne.symm hq)
  have hs := sq_sum_eq_one q
  have hsum : sqLength (ofSphereThree q) = (1 + q.1 3) / (1 - q.1 3) := by
    simp only [sqLength, ofSphereThree, PiLp.toLp_apply, Matrix.cons_val]
    field_simp
    linear_combination hs
  ext i
  fin_cases i <;> simp [toSphereThree, mk', ofSphereThree, sqLength] at hsum ⊢ <;> rw [hsum] <;>
    field_simp <;> ring_nf

lemma toSphereThree_injective : Function.Injective toSphereThree :=
  Function.LeftInverse.injective ofSphereThree_toSphereThree

lemma range_toSphereThree : Set.range toSphereThree = {northPole}ᶜ :=
  Set.ext fun _ => ⟨fun ⟨p, hp⟩ => hp ▸ toSphereThree_ne_northPole p,
    fun hq => ⟨_, toSphereThree_ofSphereThree hq⟩⟩

lemma continuous_toSphereThree : Continuous toSphereThree := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  have hs : Continuous sqLength := by unfold sqLength; fun_prop
  fin_cases i <;> simp <;>
    refine Continuous.div ?_ ?_ (fun p => (sqLength_add_one_pos p).ne') <;> fun_prop

lemma continuousOn_ofSphereThree : ContinuousOn ofSphereThree {northPole}ᶜ := by
  refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
  fin_cases i <;> simp <;>
    refine ContinuousOn.div (Continuous.continuousOn (by fun_prop))
      (Continuous.continuousOn (by fun_prop)) (fun q hq => ?_) <;>
    exact sub_ne_zero.2 (Ne.symm fun h => hq ((eq_northPole_iff q).2 h))

/-- `ℝ³` is the sphere without its north pole. -/
def sphereThreeHomeomorph : EuclideanSpace ℝ (Fin 3) ≃ₜ ({northPole}ᶜ : Set SphereThree) where
  toFun p := ⟨toSphereThree p, toSphereThree_ne_northPole p⟩
  invFun q := ofSphereThree q.1
  left_inv := ofSphereThree_toSphereThree
  right_inv q := Subtype.ext (toSphereThree_ofSphereThree q.2)
  continuous_toFun := continuous_toSphereThree.subtype_mk _
  continuous_invFun := continuousOn_ofSphereThree.domRestrict

lemma isOpenEmbedding_toSphereThree : Topology.IsOpenEmbedding toSphereThree :=
  isOpen_compl_singleton.isOpenEmbedding_subtypeVal.comp sphereThreeHomeomorph.isOpenEmbedding

namespace Link

/-- The link in the 3-sphere given by a link in `ℝ³`, as a subset of the sphere.

-/
def sphereImage (L : Link) : Set SphereThree := toSphereThree '' L.image

lemma northPole_notMem_sphereImage (L : Link) : northPole ∉ L.sphereImage :=
  fun ⟨p, _, hp⟩ => toSphereThree_ne_northPole p hp

lemma isCompact_image (L : Link) : IsCompact L.image := by
  refine isCompact_iUnion fun i => ?_
  rw [← (L.periodic i).image_Icc zero_lt_one 0]
  exact isCompact_Icc.image (L.smooth i).continuous

lemma isClosed_sphereImage (L : Link) : IsClosed L.sphereImage :=
  (L.isCompact_image.image continuous_toSphereThree).isClosed

end Link

/-- A smooth knot in the 3-sphere, as a subset: the image of a closed curve of period one that
is smooth in `ℝ⁴`, has nowhere vanishing velocity and is injective modulo the period.

-/
def IsSmoothKnot (K : Set SphereThree) : Prop :=
  ∃ γ : ℝ → EuclideanSpace ℝ (Fin 4), ContDiff ℝ ∞ γ ∧ Function.Periodic γ 1 ∧
    (∀ t, deriv γ t ≠ 0) ∧ (∀ s t, γ s = γ t → ∃ k : ℤ, t = s + k) ∧
    Subtype.val '' K = Set.range γ

end Canon
