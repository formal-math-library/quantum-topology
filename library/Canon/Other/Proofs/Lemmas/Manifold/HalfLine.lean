import Canon.Other.Proofs.Lemmas.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The half-line as a manifold with boundary

The coordinate of `EuclideanHalfSpace 1` and its section `t ↦ max t 0`, with their smoothness.
-/

open scoped Manifold Topology ContDiff
open Function Set

noncomputable section

namespace Canon.Manifold

/-- The coordinate of a point of the half-line `[0, ∞)`. -/
def halfLineCoord (x : EuclideanHalfSpace 1) : ℝ :=
  x.1 0

/-- The point of the half-line with the given coordinate, negative numbers going to the origin. -/
def halfLineMk (t : ℝ) : EuclideanHalfSpace 1 :=
  ⟨WithLp.toLp 2 fun _ ↦ max t 0, le_max_right t 0⟩

theorem halfLineCoord_nonneg (x : EuclideanHalfSpace 1) : 0 ≤ halfLineCoord x :=
  x.2

@[simp]
theorem halfLineCoord_mk (t : ℝ) : halfLineCoord (halfLineMk t) = max t 0 :=
  rfl

theorem halfLineCoord_injective : Injective halfLineCoord := fun x y h ↦
  EuclideanHalfSpace.ext x y <| PiLp.ext fun i ↦ by rwa [Subsingleton.elim i 0]

@[simp]
theorem halfLineMk_coord (x : EuclideanHalfSpace 1) : halfLineMk (halfLineCoord x) = x :=
  halfLineCoord_injective <| max_eq_left x.2

@[simp]
theorem halfLineCoord_zero : halfLineCoord 0 = 0 :=
  rfl

theorem halfLineMk_of_nonpos {t : ℝ} (h : t ≤ 0) : halfLineMk t = 0 :=
  halfLineCoord_injective <| by simp [h]

theorem halfLineCoord_eq_zero {x : EuclideanHalfSpace 1} : halfLineCoord x = 0 ↔ x = 0 :=
  halfLineCoord_injective.eq_iff' rfl

theorem continuous_halfLineMk : Continuous halfLineMk :=
  ((PiLp.continuous_toLp 2 _).comp <| continuous_pi fun _ ↦
    continuous_id.max continuous_const).subtype_mk _

theorem contMDiff_halfLineCoord {n : ℕ∞ω} : ContMDiff (𝓡∂ 1) 𝓘(ℝ) n halfLineCoord :=
  ((EuclideanSpace.proj (0 : Fin 1)).contDiff (n := n)).contMDiff.comp (𝓡∂ 1).contMDiff

theorem continuous_halfLineCoord : Continuous halfLineCoord :=
  (contMDiff_halfLineCoord (n := 0)).continuous

theorem contMDiffOn_halfLineMk {n : ℕ∞ω} : ContMDiffOn 𝓘(ℝ) (𝓡∂ 1) n halfLineMk (Ici 0) := by
  have h : ContMDiff 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) n
      fun t ↦ WithLp.toLp 2 fun _ ↦ t :=
    (PiLp.contDiff_toLp.comp (contDiff_pi.2 fun _ ↦ contDiff_id)).contMDiff
  refine ((𝓡∂ 1).contMDiffOn_symm.comp h.contMDiffOn fun t ht ↦ ?_).congr fun t ht ↦ ?_
  · rw [mem_preimage, range_modelWithCornersEuclideanHalfSpace]
    exact ht
  · refine halfLineCoord_injective ?_
    simp [halfLineCoord, halfLineMk, modelWithCornersEuclideanHalfSpace_symm_apply]

/-- The positive reals are identified with the open half-line. -/
theorem isLocalDiffeomorphAt_halfLineMk {n : ℕ∞ω} {t : ℝ} (ht : 0 < t) :
    IsLocalDiffeomorphAt 𝓘(ℝ) (𝓡∂ 1) n halfLineMk t :=
  ⟨{ toFun := halfLineMk
     invFun := halfLineCoord
     source := Ioi 0
     target := {x | 0 < halfLineCoord x}
     map_source' := fun s (hs : 0 < s) ↦ by simpa [hs.le] using hs
     map_target' := fun _ hx ↦ hx
     left_inv' := fun s (hs : 0 < s) ↦ max_eq_left hs.le
     right_inv' := fun x _ ↦ halfLineMk_coord x
     open_source := isOpen_Ioi
     open_target := isOpen_Ioi.preimage continuous_halfLineCoord
     contMDiffOn_toFun := contMDiffOn_halfLineMk.mono Ioi_subset_Ici_self
     contMDiffOn_invFun := contMDiff_halfLineCoord.contMDiffOn }, ht, fun _ _ ↦ rfl⟩

/-- The coordinate is a local diffeomorphism away from the origin. -/
theorem isLocalDiffeomorphAt_halfLineCoord {n : ℕ∞ω} {x : EuclideanHalfSpace 1}
    (hx : 0 < halfLineCoord x) : IsLocalDiffeomorphAt (𝓡∂ 1) 𝓘(ℝ) n halfLineCoord x := by
  refine (isLocalDiffeomorphAt_halfLineMk hx).of_comp ?_ ?_
  · exact continuous_halfLineCoord.continuousAt
  · exact ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) n).isLocalDiffeomorph x
      ).congr_of_eventuallyEq (.of_forall halfLineMk_coord)

end Canon.Manifold
