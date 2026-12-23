import Canon.Lemmas.Tangle.Flip
import Canon.Lemmas.Tangle.Mirror

/-!
# Reflections of framed tangles

The reflections of a tangle in the middle of its box (`TangleB.flip`) and its mirror image in
the plane of the drawing (`TangleB.mirror`) are extended to framed tangles. The framing vectors
are carried along by the differential of the reflection; for the mirror image they are reversed
afterwards, so that the vector `(0, -1, 0)` at the end points, and with it the blackboard
framing, is kept. All these operations keep isotopy of framed tangles with free ends, so a
relation between framed tangles gives the relations between their reflections.

## Main definitions

* `FramedTangleB.flip fx fz T`: the framed tangle with left and right exchanged (`fx = true`),
  top and bottom exchanged (`fz = true`), or both.
* `FramedTangleB.mirror T`: the mirror image of a framed tangle in the plane `y = 0`.

## Main results

* `FramedTangleB.FreeEndIsotopic.flip`, `FramedTangleB.FreeEndIsotopic.mirror`: reflections keep
  isotopy with free ends.
* `FramedTangleB.IsBlackboard.flip`, `FramedTangleB.IsBlackboard.mirror`: reflections keep the
  blackboard framing.
-/

open Set
open scoped ContDiff

namespace FramedTangleB

variable {a c : ℕ}

/-! ### Reflections in the middle of the box -/

/-- The framed tangle reflected in the middle of its box, as `TangleB.flip`: left and right are
exchanged for `fx = true`, top and bottom for `fz = true`. The framing vectors are reflected
with the tangle. -/
def flip (fx fz : Bool) (T : FramedTangleB a c) : FramedTangleB a c where
  toTangleB := T.toTangleB.flip fx fz
  arcFrame i t := TangleB.flipVec fx fz (T.arcFrame i t)
  circleFrame j t := TangleB.flipVec fx fz (T.circleFrame j t)
  arcFrame_not_tangent i t ht k h := by
    rw [TangleB.deriv_flip_arc, ← TangleB.flipVec_smul] at h
    exact T.arcFrame_not_tangent i t ht k (TangleB.flipVec_injective fx fz h)
  arcFrame_zero i := by
    rw [T.arcFrame_zero]
    exact TangleB.flipVec_blackboard fx fz
  arcFrame_one i := by
    rw [T.arcFrame_one]
    exact TangleB.flipVec_blackboard fx fz
  arcFrame_contDiff i := TangleB.contDiff_flipVec_comp fx fz (T.arcFrame_contDiff i)
  circleFrame_not_tangent j t k h := by
    rw [TangleB.deriv_flip_circle, ← TangleB.flipVec_smul] at h
    exact T.circleFrame_not_tangent j t k (TangleB.flipVec_injective fx fz h)
  circleFrame_periodic j t := by
    show TangleB.flipVec fx fz (T.circleFrame j (t + 1)) = TangleB.flipVec fx fz (T.circleFrame j t)
    rw [T.circleFrame_periodic j t]
  circleFrame_contDiff j := TangleB.contDiff_flipVec_comp fx fz (T.circleFrame_contDiff j)

/-- The tangle of the reflected framed tangle is the reflected tangle. -/
theorem flip_toTangle (fx fz : Bool) (T : FramedTangleB a c) :
    (T.flip fx fz).toTangleB = T.toTangleB.flip fx fz :=
  rfl

/-- Reflecting twice gives the framed tangle back. -/
theorem flip_flip (fx fz : Bool) (T : FramedTangleB a c) : (T.flip fx fz).flip fx fz = T :=
  ext_of (TangleB.flip_flip fx fz _) (fun _ _ => TangleB.flipVec_flipVec fx fz _)
    (fun _ _ => TangleB.flipVec_flipVec fx fz _)

/-- The reflection of a framed tangle with the blackboard framing carries the blackboard
framing. -/
theorem IsBlackboard.flip {T : FramedTangleB a c} (h : T.IsBlackboard) (fx fz : Bool) :
    (T.flip fx fz).IsBlackboard :=
  ⟨fun i t ht => by
      show TangleB.flipVec fx fz (T.arcFrame i t) = (0, -1, 0)
      rw [h.1 i t ht]
      exact TangleB.flipVec_blackboard fx fz,
    fun j t => by
      show TangleB.flipVec fx fz (T.circleFrame j t) = (0, -1, 0)
      rw [h.2 j t]
      exact TangleB.flipVec_blackboard fx fz⟩

/-- The pairs of a point of the reflected framed tangle and the framing vector there are the
reflected pairs of the framed tangle. -/
theorem pairs_flip (fx fz : Bool) (T : FramedTangleB a c) :
    ({q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = ((T.flip fx fz).arc i t, (T.flip fx fz).arcFrame i t)} ∪
        {q | ∃ j, ∃ t : ℝ, q = ((T.flip fx fz).circle j t, (T.flip fx fz).circleFrame j t)} :
      Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) =
      (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
        (TangleB.flipPoint fx fz T.width T.height q.1, TangleB.flipVec fx fz q.2)) ''
        ({q | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, q = (T.arc i t, T.arcFrame i t)} ∪
          {q | ∃ j, ∃ t : ℝ, q = (T.circle j t, T.circleFrame j t)}) := by
  ext q
  constructor
  · rintro (⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩)
    · exact ⟨_, Or.inl ⟨i, t, ht, rfl⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨j, t, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨i, t, ht, rfl⟩ | ⟨j, t, rfl⟩, rfl⟩
    · exact Or.inl ⟨i, t, ht, rfl⟩
    · exact Or.inr ⟨j, t, rfl⟩

section Isotopy

variable {T T' : FramedTangleB a c}

/-- The reflections of two framed tangles that differ by a change of parametrisation differ by
a change of parametrisation. -/
theorem IsReparam.flip (h : T.IsReparam T') (fx fz : Bool) :
    (T.flip fx fz).IsReparam (T'.flip fx fz) := by
  obtain ⟨σ, τ, φ, ψ, hv, hA, hC⟩ := h
  exact ⟨σ, τ, φ, ψ, hv.flip fx fz, fun i t ht => congrArg (TangleB.flipVec fx fz) (hA i t ht),
    fun j t => congrArg (TangleB.flipVec fx fz) (hC j t)⟩

/-- The reflection of a rescaled framed tangle is a rescaling of the reflection. -/
theorem IsRescaling.flip (h : T.IsRescaling T') (fx fz : Bool) :
    (T.flip fx fz).IsRescaling (T'.flip fx fz) := by
  obtain ⟨f, g, hv, hA, hC⟩ := h
  have key : ∀ (p ν : ℝ × ℝ × ℝ),
      TangleB.flipVec fx fz (deriv f p.1 * ν.1, ν.2.1, deriv g p.2.2 * ν.2.2) =
      (deriv (fun x => TangleB.flipCoord fx T'.width (f (TangleB.flipCoord fx T.width x)))
          (TangleB.flipPoint fx fz T.width T.height p).1 * (TangleB.flipVec fx fz ν).1,
        (TangleB.flipVec fx fz ν).2.1,
        deriv (fun z => TangleB.flipCoord fz T'.height (g (TangleB.flipCoord fz T.height z)))
          (TangleB.flipPoint fx fz T.width T.height p).2.2 * (TangleB.flipVec fx fz ν).2.2) := by
    intro p ν
    rw [(hv.diffeo_fst.flipCoord_conj fx _ _).2, (hv.diffeo_snd.flipCoord_conj fz _ _).2]
    show _ = (deriv f (TangleB.flipCoord fx T.width (TangleB.flipCoord fx T.width p.1)) * _, _,
      deriv g (TangleB.flipCoord fz T.height (TangleB.flipCoord fz T.height p.2.2)) * _)
    rw [TangleB.flipCoord_flipCoord, TangleB.flipCoord_flipCoord]
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · cases fx <;> simp [TangleB.flipVec, TangleB.negParam]
    · cases fz <;> simp [TangleB.flipVec, TangleB.negParam]
  refine ⟨_, _, hv.flip fx fz, fun i t => ?_, fun j t => ?_⟩
  · show TangleB.flipVec fx fz (T'.arcFrame i t) = _
    rw [hA i t]
    exact key _ _
  · show TangleB.flipVec fx fz (T'.circleFrame j t) = _
    rw [hC j t]
    exact key _ _

/-- The reflections of the framed tangles of a smooth family form a smooth family. -/
theorem IsSmoothFamily.flip {F : ℝ → FramedTangleB a c} (hF : IsSmoothFamily F) (fx fz : Bool) :
    IsSmoothFamily fun s => (F s).flip fx fz :=
  ⟨hF.1.flip fx fz, fun i => TangleB.contDiff_flipVec_comp fx fz (hF.2.1 i),
    fun j => TangleB.contDiff_flipVec_comp fx fz (hF.2.2 j)⟩

/-- The reflections of two framed tangles that are isotopic with free ends are isotopic with
free ends. -/
theorem FreeEndIsotopic.flip (h : T.FreeEndIsotopic T') (fx fz : Bool) :
    (T.flip fx fz).FreeEndIsotopic (T'.flip fx fz) := by
  obtain ⟨T₁, hr, F, hF, h0, h1⟩ := h
  exact ⟨T₁.flip fx fz, hr.flip fx fz, fun s => (F s).flip fx fz, hF.flip fx fz, h0.flip fx fz,
    h1.flip fx fz⟩

end Isotopy

/-! ### The mirror image in the plane of the drawing -/

/-- The vector `v` reflected in the plane `y = 0` and then reversed: the image of a framing
vector under the mirror image of framed tangles. It fixes the vector `(0, -1, 0)` of the
blackboard framing. -/
def mirrorVec (v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (-v.1, v.2.1, -v.2.2)

/-- The map of framing vectors of the mirror image is an involution. -/
theorem mirrorVec_mirrorVec (v : ℝ × ℝ × ℝ) : mirrorVec (mirrorVec v) = v := by
  simp [mirrorVec]

/-- A vector whose image is a multiple of the reflection of a second vector is a multiple of
the second vector. -/
theorem eq_smul_of_mirrorVec_eq {ν w : ℝ × ℝ × ℝ} {k : ℝ}
    (h : mirrorVec ν = k • TangleB.mirrorPoint w) : ν = (-k) • w := by
  have h1 : -ν.1 = k * w.1 := congrArg Prod.fst h
  have h2 : ν.2.1 = k * -w.2.1 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  have h3 : -ν.2.2 = k * w.2.2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show ν.1 = -k * w.1
    linarith
  · show ν.2.1 = -k * w.2.1
    linarith
  · show ν.2.2 = -k * w.2.2
    linarith

/-- The image of a smooth family of framing vectors is smooth. -/
theorem contDiff_mirrorVec_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : E → ℝ × ℝ × ℝ} (h : ContDiff ℝ ∞ γ) : ContDiff ℝ ∞ fun t => mirrorVec (γ t) :=
  h.fst.neg.prodMk (h.snd.fst.prodMk h.snd.snd.neg)

/-- The mirror image of a framed tangle in the plane `y = 0` of the drawing: the tangle is
reflected, as `TangleB.mirror`, and its framing vectors are reflected and then reversed, so that
the blackboard framing is kept. Right-handed turns of the framing become left-handed. -/
def mirror (T : FramedTangleB a c) : FramedTangleB a c where
  toTangleB := T.toTangleB.mirror
  arcFrame i t := mirrorVec (T.arcFrame i t)
  circleFrame j t := mirrorVec (T.circleFrame j t)
  arcFrame_not_tangent i t ht k h := by
    have hd : deriv (T.toTangleB.mirror.arc i) t = TangleB.mirrorPoint (deriv (T.arc i) t) :=
      TangleB.deriv_mirrorPoint_comp
        ((T.arc_contDiff i).differentiable (by simp)).differentiableAt
    rw [hd] at h
    exact T.arcFrame_not_tangent i t ht (-k) (eq_smul_of_mirrorVec_eq h)
  arcFrame_zero i := by
    rw [T.arcFrame_zero]
    simp [mirrorVec]
  arcFrame_one i := by
    rw [T.arcFrame_one]
    simp [mirrorVec]
  arcFrame_contDiff i := contDiff_mirrorVec_comp (T.arcFrame_contDiff i)
  circleFrame_not_tangent j t k h := by
    have hd : deriv (T.toTangleB.mirror.circle j) t =
        TangleB.mirrorPoint (deriv (T.circle j) t) :=
      TangleB.deriv_mirrorPoint_comp
        ((T.circle_contDiff j).differentiable (by simp)).differentiableAt
    rw [hd] at h
    exact T.circleFrame_not_tangent j t (-k) (eq_smul_of_mirrorVec_eq h)
  circleFrame_periodic j t := by
    show mirrorVec (T.circleFrame j (t + 1)) = mirrorVec (T.circleFrame j t)
    rw [T.circleFrame_periodic j t]
  circleFrame_contDiff j := contDiff_mirrorVec_comp (T.circleFrame_contDiff j)

/-- The tangle of the mirror image of a framed tangle is the mirror image of its tangle. -/
theorem mirror_toTangle (T : FramedTangleB a c) : T.mirror.toTangleB = T.toTangleB.mirror :=
  rfl

/-- The mirror image of the mirror image is the framed tangle. -/
theorem mirror_mirror (T : FramedTangleB a c) : T.mirror.mirror = T :=
  ext_of (TangleB.mirror_mirror _) (fun _ _ => mirrorVec_mirrorVec _)
    (fun _ _ => mirrorVec_mirrorVec _)

/-- The mirror image of a framed tangle with the blackboard framing carries the blackboard
framing. -/
theorem IsBlackboard.mirror {T : FramedTangleB a c} (h : T.IsBlackboard) : T.mirror.IsBlackboard :=
  ⟨fun i t ht => by
      show mirrorVec (T.arcFrame i t) = (0, -1, 0)
      rw [h.1 i t ht]
      simp [mirrorVec],
    fun j t => by
      show mirrorVec (T.circleFrame j t) = (0, -1, 0)
      rw [h.2 j t]
      simp [mirrorVec]⟩

section MirrorIsotopy

variable {T T' : FramedTangleB a c}

/-- The mirror images of two framed tangles that differ by a change of parametrisation differ
by a change of parametrisation. -/
theorem IsReparam.mirror (h : T.IsReparam T') : T.mirror.IsReparam T'.mirror := by
  obtain ⟨σ, τ, φ, ψ, hv, hA, hC⟩ := h
  refine ⟨σ, τ, φ, ψ, TangleB.IsReparamVia.of_forall hv.width_eq hv.height_eq
    (fun i => ⟨hv.arc_diffeo i, hv.arc_zero i, hv.arc_one i, fun t ht => ?_⟩)
    (fun j => ⟨(hv.2.2.2 j).1, (hv.2.2.2 j).2.1, fun t => ?_⟩),
    fun i t ht => congrArg mirrorVec (hA i t ht), fun j t => congrArg mirrorVec (hC j t)⟩
  · show TangleB.mirrorPoint (T'.arc (σ i) t) = TangleB.mirrorPoint (T.arc i (φ i t))
    rw [hv.arc_eq i ht]
  · show TangleB.mirrorPoint (T'.circle (τ j) t) = TangleB.mirrorPoint (T.circle j (ψ j t))
    rw [hv.circle_eq j t]

/-- The mirror image of a rescaled framed tangle is the mirror image rescaled in the same
way. -/
theorem IsRescaling.mirror (h : T.IsRescaling T') : T.mirror.IsRescaling T'.mirror := by
  obtain ⟨f, g, hv, hA, hC⟩ := h
  refine ⟨f, g, TangleB.IsRescalingVia.of_forall hv.diffeo_fst hv.diffeo_snd hv.fst_zero
    hv.fst_width hv.snd_zero hv.snd_height (fun i t => ?_) (fun j t => ?_), fun i t => ?_,
    fun j t => ?_⟩
  · show TangleB.mirrorPoint (T'.arc i t) = _
    rw [hv.arc_eq i t]
    rfl
  · show TangleB.mirrorPoint (T'.circle j t) = _
    rw [hv.circle_eq j t]
    rfl
  · show mirrorVec (T'.arcFrame i t) = _
    rw [hA i t]
    show _ = (deriv f (T.arc i t).1 * -(T.arcFrame i t).1, (T.arcFrame i t).2.1,
      deriv g (T.arc i t).2.2 * -(T.arcFrame i t).2.2)
    simp [mirrorVec]
  · show mirrorVec (T'.circleFrame j t) = _
    rw [hC j t]
    show _ = (deriv f (T.circle j t).1 * -(T.circleFrame j t).1, (T.circleFrame j t).2.1,
      deriv g (T.circle j t).2.2 * -(T.circleFrame j t).2.2)
    simp [mirrorVec]

/-- The mirror images of the framed tangles of a smooth family form a smooth family. -/
theorem IsSmoothFamily.mirror {F : ℝ → FramedTangleB a c} (hF : IsSmoothFamily F) :
    IsSmoothFamily fun s => (F s).mirror :=
  ⟨hF.1.mirror, fun i => contDiff_mirrorVec_comp (hF.2.1 i),
    fun j => contDiff_mirrorVec_comp (hF.2.2 j)⟩

/-- The mirror images of two framed tangles that are isotopic with free ends are isotopic with
free ends. -/
theorem FreeEndIsotopic.mirror (h : T.FreeEndIsotopic T') :
    T.mirror.FreeEndIsotopic T'.mirror := by
  obtain ⟨T₁, hr, F, hF, h0, h1⟩ := h
  exact ⟨T₁.mirror, hr.mirror, fun s => (F s).mirror, hF.mirror, h0.mirror, h1.mirror⟩

end MirrorIsotopy

end FramedTangleB
