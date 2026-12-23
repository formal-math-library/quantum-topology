/-
The circle action of Seifert blocks.
-/
import Canon.Lemmas.Manifold3.SeifertBlocks.Basic
import Canon.Lemmas.Manifold3.OrientedSurgeryUnique
import Canon.Lemmas.Manifold.InteriorInverse
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The circle action of Seifert blocks

Seifert blocks carry a motion by angles: on the pants it translates the fibre coordinate, on
the `i`-th solid torus it moves `(t, w)` to `(t - β i s, e^(b i s I) w)`, which is the same motion
where the two overlap.

## Main results

* `Manifold3.SeifertBlocks.circleAction`: the action.
* `Manifold3.SeifertBlocks.circleAction_pants`, `circleAction_torus`: its values in the blocks.
* `Manifold3.SeifertBlocks.isLocalDiffeomorph_torus`: the solid tori are local diffeomorphisms.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertBlocks

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}

/-- The motion of the `i`-th solid torus by the angle `s`. -/
def torusShift (β b : Fin 3 → ℤ) (i : Fin 3) (s : ℝ) (p : ℝ × ℂ) : ℝ × ℂ :=
  (p.1 - (β i : ℝ) * s, Complex.exp (((b i : ℝ) * s : ℝ) * Complex.I) * p.2)

/-- The circle action of the blocks. -/
def circleAction (B : SeifertBlocks o α β a b) (s : ℝ) (x : M) : M :=
  open Classical in
  if h : ∃ φ, ∃ z ∈ domain, B.pants (φ, z) = x then B.pants (h.choose + s, h.choose_spec.choose)
  else B.torus ((B.cover x).resolve_left h).choose
    (((B.cover x).resolve_left h).choose_spec.choose -
      (β ((B.cover x).resolve_left h).choose : ℝ) * s, 0)

variable (B : SeifertBlocks o α β a b)

/-- In the pants the action translates the fibre coordinate. -/
theorem circleAction_pants (s φ : ℝ) {z : ℂ} (hz : z ∈ domain) :
    B.circleAction s (B.pants (φ, z)) = B.pants (φ + s, z) := by
  have h : ∃ φ', ∃ z' ∈ domain, B.pants (φ', z') = B.pants (φ, z) := ⟨φ, z, hz, rfl⟩
  rw [circleAction, dif_pos h]
  obtain ⟨hz', he⟩ := h.choose_spec.choose_spec
  obtain ⟨hzz, k, hk⟩ := (B.pants_eq_iff _ _ _ _ hz' hz).1 he
  exact (B.pants_eq_iff _ _ _ _ hz' hz).2 ⟨hzz, k, by linarith⟩

/-- In the solid tori the action is the linear motion. -/
theorem circleAction_torus (s : ℝ) (i : Fin 3) (p : ℝ × ℂ) :
    B.circleAction s (B.torus i p) = B.torus i (torusShift β b i s p) := by
  obtain ⟨t, w⟩ := p
  rcases eq_or_ne w 0 with rfl | hw
  · have h : ¬∃ φ, ∃ z ∈ domain, B.pants (φ, z) = B.torus i (t, 0) :=
      fun ⟨φ, z, hz, he⟩ => B.torus_zero_ne i t φ z hz he.symm
    rw [circleAction, dif_neg h]
    have hj := ((B.cover (B.torus i (t, 0))).resolve_left h)
    obtain ⟨hij, -, k, hk⟩ := (B.torus_eq_iff _ _ _ _ _ _).1 hj.choose_spec.choose_spec
    refine (B.torus_eq_iff _ _ _ _ _ _).2 ⟨hij, by simp, k, ?_⟩
    have hβ := congrArg (fun j => ((β j : ℝ)) * s) hij
    simp only at hβ ⊢
    linarith
  · obtain ⟨u, θ, rfl⟩ : ∃ u θ : ℝ, w = Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I) :=
      ⟨(Complex.log w).re, (Complex.log w).im, by rw [Complex.re_add_im, Complex.exp_log hw]⟩
    have he : torusShift β b i s (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
        (t - β i * s, Complex.exp ((u : ℂ) + ((θ + b i * s : ℝ) : ℂ) * Complex.I)) := by
      simp only [torusShift, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    rw [he, B.torus_exp, B.torus_exp, circleAction_pants B s _ (ring_mem_domain _ _ _)]
    have hd : (α i : ℝ) * b i - β i * a i = 1 := by exact_mod_cast B.det i
    congr 2
    · linear_combination s * hd.symm
    · congr 1
      ring

/-- The solid tori are local diffeomorphisms. -/
theorem isLocalDiffeomorph_torus (i : Fin 3) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (B.torus i) := fun p =>
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (.of_forall fun q => (B.contMDiff_torus i).contMDiffAt)
    (SurgeryData.bijective_mfderiv_of_preservesAt (B.preserves_torus i p))

end Manifold3.SeifertBlocks
