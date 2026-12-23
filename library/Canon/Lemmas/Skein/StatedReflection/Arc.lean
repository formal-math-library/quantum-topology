/-
The value of the mirror image of a trivial arc.
-/
import Canon.Lemmas.Skein.HalfDiscInsertion
import Canon.Lemmas.Skein.ReflectedArc
import Canon.Lemmas.Skein.StatedReflection.Tangle

/-!
# The mirror image of a trivial arc

Seen through a chart at the boundary of a surface, the reflection in the height exchanges the two
ends of a standard picture.  With the change of heights `Skein.mirrorHeight f`, which is
`t ↦ -f (1 - t)` on the heights of the standard pictures, the mirror image of a picture in a
chart `ψ × f` is the flipped picture in the chart `ψ × mirrorHeight f`.  So the mirror image of a
trivial arc is a reflected trivial arc, whose value is known.

## Main definitions and results

* `Skein.flipHeight`: the flip `(x, t) ↦ (x, 1 - t)` of a set of the thickened half-plane.
* `Skein.mirrorHeight`: the change of heights of a mirrored chart.
* `Skein.StatedSkein.mk_reflect_trivialArc`: the class of the mirror image of a trivial arc.
-/

open scoped Manifold ContDiff
open Set Function

noncomputable section

namespace Skein

/-- The image of a set of the thickened half-plane under `(x, t) ↦ (x, 1 - t)`. -/
def flipHeight (Q : Set (EuclideanHalfSpace 2 × ℝ)) : Set (EuclideanHalfSpace 2 × ℝ) :=
  {p | (p.1, 1 - p.2) ∈ Q}

/-- A flip of a flip is the set itself. -/
theorem flipHeight_flipHeight (Q : Set (EuclideanHalfSpace 2 × ℝ)) :
    flipHeight (flipHeight Q) = Q := by
  ext p
  simp [flipHeight]

/-- The change of heights of the mirror image of a chart at the boundary with the change of
heights `f`: it is `t ↦ -f (1 - t)` on `[-1/4, 5/4]`. -/
def mirrorHeight (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  -f (1 - scaledCompress (1 / 2) (1 / 4) 2 t)

/-- On `[-1/4, 5/4]` the change of heights is `t ↦ -f (1 - t)`. -/
theorem mirrorHeight_of_abs_le (f : ℝ → ℝ) {t : ℝ} (ht : |t - 1 / 2| ≤ 3 / 4) :
    mirrorHeight f t = -f (1 - t) := by
  rw [mirrorHeight, scaledCompress_of_abs_le (by norm_num) (by norm_num) (by linarith)]

/-- Everywhere the heights used by `mirrorHeight f` are values of `f` on `[-3, 3]`. -/
theorem one_sub_scaledCompress_mem (t : ℝ) :
    1 - scaledCompress (1 / 2) (1 / 4) 2 t ∈ Icc (-3 : ℝ) 3 := by
  have h := abs_lt.1 (abs_scaledCompress_sub_lt (m := 1 / 2) (show (0 : ℝ) < 1 / 4 by norm_num)
    (show (0 : ℝ) < 2 by norm_num) t)
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- The change of heights of a mirrored chart is a change of heights. -/
theorem isHeightChange_mirrorHeight {f : ℝ → ℝ} (hf : IsHeightChange f) :
    IsHeightChange (mirrorHeight f) := by
  refine ⟨(hf.1.comp (contDiff_const.sub (contDiff_scaledCompress _ _ _))).neg, fun t => ?_⟩
  have h1 : HasDerivAt f (deriv f (1 - scaledCompress (1 / 2) (1 / 4) 2 t))
      (1 - scaledCompress (1 / 2) (1 / 4) 2 t) :=
    (hf.1.differentiable (by simp) _).hasDerivAt
  have h2 : HasDerivAt (scaledCompress (1 / 2) (1 / 4) 2)
      (deriv (scaledCompress (1 / 2) (1 / 4) 2) t) t :=
    ((contDiff_scaledCompress _ _ _).differentiable (by simp) _).hasDerivAt
  have h3 : HasDerivAt (mirrorHeight f) _ t := (h1.comp t (h2.const_sub 1)).neg
  rw [h3.deriv]
  have := mul_pos (hf.2 (1 - scaledCompress (1 / 2) (1 / 4) 2 t))
    (deriv_scaledCompress_pos (m := 1 / 2) (show (0 : ℝ) < 1 / 4 by norm_num)
      (show (0 : ℝ) < 2 by norm_num) t)
  linarith

variable {S : Type*} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}

/-- The half-ball of the mirrored chart lies in the mirror image of the half-ball. -/
theorem image_mirrorHeight_standardHalfBall_subset :
    Prod.map ψ (mirrorHeight f) '' standardHalfBall ⊆
      heightMirror '' (Prod.map ψ f '' standardHalfBall) := by
  rintro _ ⟨⟨x, t⟩, hx, rfl⟩
  exact ⟨_, ⟨(x, 1 - scaledCompress (1 / 2) (1 / 4) 2 t), ⟨hx.1, one_sub_scaledCompress_mem t⟩,
    rfl⟩, rfl⟩

/-- The mirror image of a picture with heights in `[-1/4, 5/4]` in a chart at the boundary is the
flipped picture in the mirrored chart. -/
theorem image_mirrorHeight_flipHeight {Q : Set (EuclideanHalfSpace 2 × ℝ)}
    (hQ : ∀ p ∈ Q, |p.2 - 1 / 2| ≤ 3 / 4) :
    Prod.map ψ (mirrorHeight f) '' flipHeight Q = heightMirror '' (Prod.map ψ f '' Q) := by
  ext y
  constructor
  · rintro ⟨⟨x, t⟩, hp, rfl⟩
    have ht : |t - 1 / 2| ≤ 3 / 4 := by
      rw [← abs_neg, show -(t - 1 / 2) = 1 - t - 1 / 2 by ring]
      exact hQ _ hp
    exact ⟨_, ⟨(x, 1 - t), hp, rfl⟩, Prod.ext rfl (mirrorHeight_of_abs_le f ht).symm⟩
  · rintro ⟨_, ⟨⟨x, t⟩, hp, rfl⟩, rfl⟩
    have ht : |1 - t - 1 / 2| ≤ 3 / 4 := by
      rw [← abs_neg, show -(1 - t - 1 / 2) = t - 1 / 2 by ring]
      exact hQ _ hp
    refine ⟨(x, 1 - t), show (x, 1 - (1 - t)) ∈ Q by rwa [sub_sub_cancel],
      Prod.ext rfl ((mirrorHeight_of_abs_le f ht).trans ?_)⟩
    simp [heightMirror]

/-- A picture with heights in `[-1/4, 5/4]` and its flip lie in the half-ball together. -/
theorem flipHeight_inter_standardHalfBall {Q : Set (EuclideanHalfSpace 2 × ℝ)}
    (hQ : ∀ p ∈ Q, |p.2 - 1 / 2| ≤ 3 / 4) :
    flipHeight (Q ∩ standardHalfBall) = flipHeight Q ∩ standardHalfBall := by
  ext ⟨x, t⟩
  constructor
  · rintro ⟨hp, hx, -⟩
    have h := abs_le.1 (hQ _ hp)
    exact ⟨hp, hx, by linarith [h.2], by linarith [h.1]⟩
  · rintro ⟨hp, hx, -⟩
    have h := abs_le.1 (hQ _ hp)
    exact ⟨hp, hx, by linarith [h.1], by linarith [h.2]⟩

section Box

variable {A : Set (S × ℝ)} {Q : Set (EuclideanHalfSpace 2 × ℝ)}

/-- If a set shows a picture with heights in `[-1/4, 5/4]` in the half-ball of a chart at the
boundary, then its mirror image shows the flipped picture in the half-ball of the mirrored
chart. -/
theorem heightMirror_image_inter_halfBall (hQ : ∀ p ∈ Q, |p.2 - 1 / 2| ≤ 3 / 4)
    (hA : A ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f '' (Q ∩ standardHalfBall)) :
    heightMirror '' A ∩ Prod.map ψ (mirrorHeight f) '' standardHalfBall =
      Prod.map ψ (mirrorHeight f) '' (flipHeight Q ∩ standardHalfBall) := by
  rw [← flipHeight_inter_standardHalfBall hQ,
    image_mirrorHeight_flipHeight fun p hp => hQ p hp.1, ← hA,
    image_inter injective_heightMirror, inter_comm, inter_comm (heightMirror '' A)]
  refine Subset.antisymm
    (subset_inter ((inter_subset_left).trans image_mirrorHeight_standardHalfBall_subset)
      inter_subset_right) (subset_inter ?_ inter_subset_right)
  rw [← image_inter injective_heightMirror, inter_comm, hA,
    ← image_mirrorHeight_flipHeight fun p hp => hQ p hp.1, flipHeight_inter_standardHalfBall hQ]
  exact image_mono inter_subset_right

/-- Outside the half-ball of the mirrored chart the mirror image is the mirror image of the
outside. -/
theorem heightMirror_image_diff_halfBall (hQ : ∀ p ∈ Q, |p.2 - 1 / 2| ≤ 3 / 4)
    (hA : A ∩ Prod.map ψ f '' standardHalfBall = Prod.map ψ f '' (Q ∩ standardHalfBall)) :
    heightMirror '' A \ Prod.map ψ (mirrorHeight f) '' standardHalfBall =
      heightMirror '' (A \ Prod.map ψ f '' standardHalfBall) := by
  rw [image_sdiff injective_heightMirror]
  refine Subset.antisymm ?_
    (sdiff_le_sdiff_left image_mirrorHeight_standardHalfBall_subset)
  rintro y ⟨hy, hy'⟩
  refine ⟨hy, fun hb => hy' ?_⟩
  have h : y ∈ heightMirror '' (A ∩ Prod.map ψ f '' standardHalfBall) := by
    rw [image_inter injective_heightMirror]
    exact ⟨hy, hb⟩
  rw [hA, ← image_mirrorHeight_flipHeight fun p hp => hQ p hp.1,
    flipHeight_inter_standardHalfBall hQ] at h
  exact image_mono inter_subset_right h

end Box

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o : Manifold.Orientation I S} {R : Type*} [CommRing R] {r : Rˣ}

namespace StatedSkein

/-- **The class of the mirror image of a trivial arc.**  If `T'` is `T` with a trivial arc whose
higher end has the state `μ` and whose lower end has the state `ν`, then the class of the mirror
image of `T'` is the value of the reflected trivial arc with the states `ν`, `μ` times that of
the mirror image of `T`. -/
theorem mk_reflect_trivialArc {μ ν : ℤˣ} {T T' : StatedSurfaceTangle I S}
    (h : StatedTangle.IsTrivialArcUnion o μ ν T T') :
    mk o R r T'.reflect = IsQuantumTrace.returnValue r⁻¹ ν μ • mk o R r T.reflect := by
  obtain ⟨ψ, f, hψ, hf, hdisj, hno, hB, he⟩ := h
  have harc : ∀ p ∈ returnArc, |p.2 - 1 / 2| ≤ 3 / 4 := by
    rintro p ⟨h1, h2⟩
    have hb := abs_le.1 (abs_le_one_iff_mul_self_le_one.2
      (by nlinarith [p.1.2] : p.1.1 1 * p.1.1 1 ≤ 1))
    rw [abs_le] at h2 ⊢
    constructor <;> linarith [hb.1, hb.2, h2.1, h2.2]
  have hbands : flipHeight returnArc = (mirrorTangle ν μ).1.1 := by
    rw [mirrorTangle_bands]
    ext ⟨x, t⟩
    simp only [flipHeight, mem_ofPred_eq]
    rw [← abs_neg (1 - t - (1 - x.1 1) / 2)]
    ring_nf
  have hup : ∀ p ∈ upperEnd, |p.2 - 1 / 2| ≤ 3 / 4 := by
    rintro p ⟨-, -, h2⟩
    rw [abs_le] at h2 ⊢
    constructor <;> linarith
  have hlow : ∀ p ∈ lowerEnd, |p.2 - 1 / 2| ≤ 3 / 4 := by
    rintro p ⟨-, -, h2⟩
    rw [abs_le] at h2 ⊢
    constructor <;> linarith
  refine mk_union_image_eq_smul R r hψ (isHeightChange_mirrorHeight hf)
    (A := mirrorTangle ν μ) ?_ (fun q hq hqb hqc => ?_) (fun p hp => ?_) ?_ (fun l => ?_)
    (mk_mirrorTangle R r ν μ)
  · rw [StatedTangle.reflect_fst]
    exact ((disjoint_image_iff injective_heightMirror).2 hdisj).mono_left
      image_mirrorHeight_standardHalfBall_subset
  · rw [StatedTangle.reflect_fst] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    have hh := hno p hp hqb hqc (Prod.map ψ f (HalfPlaneBand.pt 0 1, -1 / 4))
      (mem_image_of_mem _ ⟨by simp [HalfPlaneBand.pt_val_zero], HalfPlaneBand.pt_val_one _ _,
        by norm_num [abs_le]⟩)
      (Prod.map ψ f (HalfPlaneBand.pt 0 (-1), 5 / 4))
      (mem_image_of_mem _ ⟨by simp [HalfPlaneBand.pt_val_zero], HalfPlaneBand.pt_val_one _ _,
        by norm_num [abs_le]⟩)
    rw [mirrorHeight_of_abs_le f (by norm_num [abs_le]),
      mirrorHeight_of_abs_le f (by norm_num [abs_le])]
    rintro ⟨h1, h2⟩
    simp only [heightMirror, Prod.map_snd] at h1 h2
    refine hh ⟨?_, ?_⟩
    · change f (-1 / 4) ≤ p.2
      norm_num at h2 ⊢
      linarith
    · change p.2 ≤ f (5 / 4)
      norm_num at h1 ⊢
      linarith
  · rw [← hbands] at hp
    have hp' : (p.1, 1 - p.2) ∈ returnArc := hp
    have hb := abs_le_one_iff_mul_self_le_one.2
      (by nlinarith [hp'.1, p.1.2] : p.1.1 1 * p.1.1 1 ≤ 1)
    refine ⟨fun k => ?_, ?_⟩
    · fin_cases k
      · change |p.1.1 0| ≤ 2
        rw [abs_le]
        constructor <;> nlinarith [hp'.1, p.1.2, sq_nonneg (p.1.1 1)]
      · exact hb.trans (by norm_num)
    · have := harc _ hp'
      rwa [show 1 - p.2 - 1 / 2 = -(p.2 - 1 / 2) by ring, abs_neg] at this
  · rw [StatedTangle.reflect_fst, hB, image_union, StatedTangle.reflect_fst, ← hbands,
      image_mirrorHeight_flipHeight harc]
  · have hends : (mirrorTangle ν μ).1.2 l =
        flipHeight {p | p ∈ upperEnd ∧ μ = l} ∪ flipHeight {p | p ∈ lowerEnd ∧ ν = l} := by
      ext ⟨x, t⟩
      rw [mem_mirrorTangle_ends]
      simp only [flipHeight, upperEnd, lowerEnd, mem_union, mem_ofPred_eq]
      rw [show |1 - t - 1| = |t| by rw [show 1 - t - 1 = -t by ring, abs_neg],
        abs_sub_comm 1 t]
      tauto
    rw [StatedTangle.reflect_snd, he, addEnds, image_union, image_union, union_assoc,
      StatedTangle.reflect_snd, hends, image_union,
      image_mirrorHeight_flipHeight fun p hp => hup p hp.1,
      image_mirrorHeight_flipHeight fun p hp => hlow p hp.1]
    congr 1
    refine congrArg₂ _ (congrArg _ ?_) (congrArg _ ?_) <;>
    · ext y
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hl⟩
        exact ⟨p, ⟨hp, hl⟩, rfl⟩
      · rintro ⟨p, ⟨hp, hl⟩, rfl⟩
        exact ⟨⟨p, hp, rfl⟩, hl⟩

end StatedSkein

end Skein
