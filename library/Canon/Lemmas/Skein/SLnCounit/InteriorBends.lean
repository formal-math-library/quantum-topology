/-
The edges of the pictures of a sink next to a source in the bent cube.
-/
import Canon.Lemmas.Skein.SLnCounit.Horseshoe
import Canon.Lemmas.Skein.SLnCounit.InteriorPictures

/-!
# The pictures in the bent cube

The squashed and twisted pictures of the positive braids are read in the bent cube, where all
their ends are on the bottom, in the same `2 n` places as those of the sink next to the source.

## Main definitions

* `Skein.SLnCounit.horseCoord`: the coordinates in the cube of a point of the picture.
* `Skein.SLnCounit.horseBoundary`: the places on the bottom.
* `Skein.SLnCounit.braidEdge`: a strand of a braid in the cube.
-/

open Set Real RibbonGraphB
open scoped ContDiff

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

/-- The coordinates in the cube of the point of the picture with the height `a` and the plane
coordinates `q`, for a profile and an amount of forgetting. -/
def horseCoord (P : BendProfile) (s a : ℝ) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((a + 3) / 6, 4 / 9 * (bend P s q).1 + 1 / 2, ((bend P s q).2 + 5 / 2) / 3)

/-- The point of the plane with given coordinates in the cube. -/
theorem horseMap_horseCoord {a : ℝ} {q : ℝ × ℝ}
    (h : (bend flatProfile 0 q).2 ∈ Icc (-13 / 5 : ℝ) (3 / 5)) :
    horseMap (horseCoord flatProfile 0 a q).2 = q := by
  rw [horseMap, horseCoord]
  convert bendInv_bend flatProfile h using 2
  exact Prod.ext (by ring) (by ring)

variable (n : ℕ)

/-- The second coordinate in the plane of the `i`-th strand away from the vertices. -/
def farPos (i : Fin n) : ℝ :=
  farScale * WebPicture.strandPos n i

/-- The places are close to the axis. -/
theorem abs_farPos_le (i : Fin n) : |farPos n i| ≤ 1 / 100 := by
  rw [farPos, abs_mul, abs_of_pos farScale_mem.1]
  exact (mul_le_of_le_one_right farScale_mem.1.le (abs_strandPos_le_one i)).trans farScale_mem.2

/-- The places increase. -/
theorem strictMono_farPos : StrictMono (farPos n) := fun _ _ h =>
  mul_lt_mul_of_pos_left (strictMono_strandPos h) farScale_mem.1

/-- The place on the bottom of the cube of the `i`-th end on one side, `true` for the right. -/
def horsePlace (right : Bool) (i : Fin n) : ℝ :=
  1 / 2 + (if right then 1 else -1) * (4 / 9 * (1 + farPos n i / 4))

variable {R : Type u} [CommRing R] (v : Rˣ)

/-- **The ends on the bottom of the cube**: on the left directed upwards, on the right
downwards. -/
def horseBoundary : Boundary (VectorCat R n v) where
  pts := (range fun i : Fin n =>
      (((1 : ℝ) / 2, horsePlace n false i), ((1 : ℝ), (0 : ℝ)), colour v, true)) ∪
    range fun i : Fin n =>
      (((1 : ℝ) / 2, horsePlace n true i), ((1 : ℝ), (0 : ℝ)), colour v, false)
  finite := (finite_range _).union (finite_range _)
  mem_openSquare := by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;>
    · obtain ⟨h1, h2⟩ := abs_le.1 (abs_farPos_le n i)
      refine ⟨⟨by norm_num, by norm_num⟩, ?_, ?_⟩ <;> simp only [horsePlace] <;>
        norm_num <;> linarith
  framing_ne_zero := by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> simp
  position_injective := by
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) _ (⟨j, rfl⟩ | ⟨j, rfl⟩) h <;>
      have e := congrArg Prod.snd h <;> simp only [horsePlace] at e <;> norm_num at e <;>
      obtain ⟨h1, h2⟩ := abs_le.1 (abs_farPos_le n i) <;>
      obtain ⟨h3, h4⟩ := abs_le.1 (abs_farPos_le n j)
    · rw [(strictMono_farPos n).injective (show farPos n i = farPos n j by linarith)]
    · linarith
    · linarith
    · rw [(strictMono_farPos n).injective (show farPos n i = farPos n j by linarith)]

/-- The ends are centred. -/
theorem isCentred_horseBoundary : (horseBoundary n (R := R) v).IsCentred := by
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> exact ⟨rfl, rfl⟩

/-- The point of the squashed picture of a positive braid at the first coordinate `b`. -/
def braidPoint (σ : Equiv.Perm (Fin n)) (i : Fin n) (b : ℝ) : ℝ × ℝ :=
  (b, stretch n b * (WebPicture.strandPos n i + (WebPicture.strandPos n (σ i) -
    WebPicture.strandPos n i) * smoothTransition ((b + 1) / 2)))

/-- The height of a strand of a braid at the first coordinate `b`. -/
def braidLift (i : Fin n) (b : ℝ) : ℝ :=
  ((i : ℝ) + 1) / n * hill b

/-- The first coordinate of a strand at the parameter `u` of its part in the cube. -/
def braidTime (σ : Equiv.Perm (Fin n)) (i : Fin n) (u : ℝ) : ℝ :=
  (1 - u) * -(5 / 2 + farPos n i) + u * (5 / 2 + farPos n (σ i))

/-- **A strand of the twisted picture of a positive braid, in the cube.** -/
def braidEdge (σ : Equiv.Perm (Fin n)) (i : Fin n) (u : ℝ) : ℝ × ℝ × ℝ :=
  horseCoord flatProfile 0 (braidLift n i (braidTime n σ i u))
    (twistPlane 1 (braidPoint n σ i (braidTime n σ i u)))

end Skein.SLnCounit

end
