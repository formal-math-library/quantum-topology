import Canon.Other.Proofs.Lemmas.Knot.ProjectionBasic

/-!
# Coordinates at a point of a shadow

Two smooth plane curves that meet transversally, one of them possibly a straight normal line,
give coordinates near the common point in which both are axes.
-/

noncomputable section

open scoped ContDiff

namespace Canon

/-- The point of the plane below a point of space. -/
def groundPoint (p : EuclideanSpace ℝ (Fin 3)) : ℝ × ℝ := (p 0, p 1)

lemma Link.groundPoint_curve (L : Link) (i : Fin L.numComponents) (t : ℝ) :
    groundPoint (L.curve i t) = L.shadow i t :=
  rfl

@[fun_prop]
lemma continuous_groundPoint : Continuous groundPoint := by unfold groundPoint; fun_prop

/-- Two smooth plane curves with a transversal common point. -/
structure PlaneFrame where
  /-- The first curve. -/
  fst : ℝ → ℝ × ℝ
  /-- The second curve. -/
  snd : ℝ → ℝ × ℝ
  /-- The parameter of the common point on the first curve. -/
  fstTime : ℝ
  /-- The parameter of the common point on the second curve. -/
  sndTime : ℝ
  fst_smooth : ContDiff ℝ ∞ fst
  snd_smooth : ContDiff ℝ ∞ snd
  meets : fst fstTime = snd sndTime
  transverse : Link.planeCross (deriv fst fstTime) (deriv snd sndTime) ≠ 0

namespace PlaneFrame

variable (F : PlaneFrame)

/-- The coordinates: both curves are axes. -/
def map (p : ℝ × ℝ) : ℝ × ℝ := F.fst p.1 + F.snd p.2 - F.fst F.fstTime

lemma map_fst_axis (a : ℝ) : F.map (a, F.sndTime) = F.fst a := by
  simp [map, F.meets]

lemma map_snd_axis (b : ℝ) : F.map (F.fstTime, b) = F.snd b := by
  simp [map]

/-- The open square of radius `ρ` in the coordinates. -/
def square (ρ : ℝ) : Set (ℝ × ℝ) :=
  Set.Ioo (F.fstTime - ρ) (F.fstTime + ρ) ×ˢ Set.Ioo (F.sndTime - ρ) (F.sndTime + ρ)

/-- The two curves in the other order. -/
def swap : PlaneFrame where
  fst := F.snd
  snd := F.fst
  fstTime := F.sndTime
  sndTime := F.fstTime
  fst_smooth := F.snd_smooth
  snd_smooth := F.fst_smooth
  meets := F.meets.symm
  transverse h := F.transverse (by simp only [Link.planeCross] at h ⊢; linarith)

lemma swap_map (p : ℝ × ℝ) : F.swap.map p.swap = F.map p := by
  simp [map, swap, F.meets, add_comm]

end PlaneFrame

end Canon
