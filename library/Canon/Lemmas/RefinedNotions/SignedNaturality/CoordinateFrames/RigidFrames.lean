/-
Coordinate frames of tori with chosen values near the common points.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CoordinateFrames.CrossingFrames

/-!
# Rigid frames

At every common point of the tori of two families of circles there are angles and paths of matrices
from the identity whose ends make the velocities of the circles standard frames.  A frame of a torus
is rigid for finitely many families below and above it if a path of fields of matrices leads to it
from the velocities that is this path near each common point.  So rigid frames of one torus agree
near the common points, and they are joined through frames that do.

## Main definitions

* `RefinedNotions.SignedNaturality.RigidFrame`: rigid frames of a torus.

## Main results

* `RefinedNotions.SignedNaturality.nonempty_rigidFrame`: rigid frames exist.
-/

open Set Filter HeegaardFloer HeegaardFloer.CurveFamily FarFloer.Signs FloerAnalysis
open FloerAnalysis.Orientation FloerAnalysis.IndexBridge
open scoped Manifold ContDiff Topology

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {L U : Set (Fin d → Circle → S)}

/-- A *rigid frame* of the torus of `c` for the families `L` below and `U` above: a path of fields
of invertible matrices, smooth in the angles, that starts at the identity and near each common point
with a torus of one of the families is the path chosen there. -/
structure RigidFrame (c : Fin d → Circle → S) (L U : Set (Fin d → Circle → S)) where
  /-- The path of fields of matrices. -/
  path : ℝ → (Fin d → Circle) → Matrix (Fin d) (Fin d) ℝ
  contDiff : ∀ i j, ContDiff ℝ ∞ fun p : ℝ × (Fin d → ℝ) =>
    path p.1 (fun k => Circle.exp (p.2 k)) i j
  det_ne_zero : ∀ t σ, (path t σ).det ≠ 0
  start : ∀ σ, path 0 σ = 1
  lower : ∀ a ∈ L, ∀ x ∈ torus (range ∘ a) ∩ torus (range ∘ c), ∀ᶠ σ in 𝓝 (torusParam c x),
    ∀ t, path t σ = (crossingFrame a c x).2 1 t
  upper : ∀ b ∈ U, ∀ x ∈ torus (range ∘ c) ∩ torus (range ∘ b), ∀ᶠ σ in 𝓝 (torusParam c x),
    ∀ t, path t σ = (crossingFrame c b x).2 0 t

/-- **Rigid frames exist** for finitely many families without triple points. -/
theorem nonempty_rigidFrame (hc : IsCurveFamily c) (hL : L.Finite) (hU : U.Finite)
    (hLU : Disjoint L U) (hLc : ∀ a ∈ L, IsCurveFamily a ∧ Crosses a c)
    (hUc : ∀ b ∈ U, IsCurveFamily b ∧ Crosses c b)
    (hno : ∀ a ∈ L ∪ U, ∀ b ∈ L ∪ U, a ≠ b →
      torus (range ∘ a) ∩ torus (range ∘ b) ∩ torus (range ∘ c) = ∅) :
    Nonempty (RigidFrame c L U) := by
  classical
  -- the common points and the chosen paths there
  set P : (Fin d → Circle → S) → Set (Fin d → Circle) := fun e =>
    torusParam c '' (torus (range ∘ e) ∩ torus (range ∘ c))
  set Q : (Fin d → Circle → S) → (Fin d → Circle) → ℝ → Matrix (Fin d) (Fin d) ℝ := fun e σ =>
    if e ∈ L then (crossingFrame e c (SymmetricProductSpace.mk fun k => c k (σ k))).2 1
    else (crossingFrame c e (SymmetricProductSpace.mk fun k => c k (σ k))).2 0
  have hQ : ∀ e ∈ L ∪ U, ∀ σ ∈ P e, (∀ i j, ContDiff ℝ ∞ fun t => Q e σ t i j) ∧
      (∀ t, (Q e σ t).det ≠ 0) ∧ Q e σ 0 = 1 := by
    rintro e he _ ⟨x, hx, rfl⟩
    obtain ⟨σ, hσ⟩ := exists_param_of_mem_torus hx.2
    rw [← hσ, torusParam_apply hc]
    simp only [Q]
    split_ifs with h
    · obtain ⟨he, hec⟩ := hLc e h
      have := isCrossingFrame he hc hec (hσ ▸ hx)
      exact ⟨this.contDiff 1, this.det_ne_zero 1, this.start 1⟩
    · obtain ⟨he, hec⟩ := hUc e (he.resolve_left h)
      have := isCrossingFrame hc he hec (hσ ▸ hx.symm)
      exact ⟨this.contDiff 0, this.det_ne_zero 0, this.start 0⟩
  have hP : (⋃ e ∈ L ∪ U, P e).Finite := (hL.union hU).biUnion fun e he => by
    refine Finite.image _ ?_
    rcases he with he | he
    · exact finite_generators (hLc e he).1 hc (hLc e he).2
    · rw [inter_comm]
      exact finite_generators hc (hUc e he).1 (hUc e he).2
  have hmem : ∀ σ ∈ ⋃ e ∈ L ∪ U, P e, ∃ e ∈ L ∪ U, σ ∈ P e := fun σ hσ => by simpa using hσ
  set A : (Fin d → Circle) → ℝ → Matrix (Fin d) (Fin d) ℝ := fun σ =>
    if h : ∃ e ∈ L ∪ U, σ ∈ P e then Q h.choose σ else fun _ => 1
  have hA : ∀ e ∈ L ∪ U, ∀ σ ∈ P e, A σ = Q e σ := fun e he σ hσ => by
    have h : ∃ e ∈ L ∪ U, σ ∈ P e := ⟨e, he, hσ⟩
    simp only [A, dif_pos h]
    rcases eq_or_ne h.choose e with h' | h'
    · rw [h']
    · obtain ⟨h1, y, hy, e1⟩ := h.choose_spec
      obtain ⟨x, hx, rfl⟩ := hσ
      obtain ⟨σ, rfl⟩ := exists_param_of_mem_torus hx.2
      obtain ⟨τ, rfl⟩ := exists_param_of_mem_torus hy.2
      rw [torusParam_apply hc, torusParam_apply hc] at e1
      subst e1
      exact absurd ⟨⟨hy.1, hx.1⟩, hx.2⟩ (hno _ h1 _ he h' ▸ notMem_empty _)
  have hAQ : ∀ σ ∈ ⋃ e ∈ L ∪ U, P e, (∀ i j, ContDiff ℝ ∞ fun t => A σ t i j) ∧
      (∀ t, (A σ t).det ≠ 0) ∧ A σ 0 = 1 := fun σ hσ => by
    obtain ⟨e, he, h⟩ := hmem σ hσ
    rw [hA e he σ h]
    exact hQ e he σ h
  obtain ⟨M, hM, hMd, hM0, hMP⟩ := exists_matrixField_of_paths hP A (fun σ hσ => (hAQ σ hσ).1)
    (fun σ hσ => (hAQ σ hσ).2.1) fun σ hσ => (hAQ σ hσ).2.2
  have key : ∀ e ∈ L ∪ U, ∀ x ∈ torus (range ∘ e) ∩ torus (range ∘ c),
      ∀ᶠ σ in 𝓝 (torusParam c x), ∀ t, M t σ = Q e (torusParam c x) t := fun e he x hx => by
    have h : torusParam c x ∈ P e := mem_image_of_mem _ hx
    rw [← hA e he _ h]
    exact hMP _ (mem_biUnion he h)
  have hpt : ∀ x ∈ torus (range ∘ c),
      SymmetricProductSpace.mk (fun k => c k (torusParam c x k)) = x := fun x hx => by
    obtain ⟨σ, rfl⟩ := exists_param_of_mem_torus hx
    rw [torusParam_apply hc]
  refine ⟨⟨M, hM, hMd, hM0, fun e he x hx => ?_, fun e he x hx => ?_⟩⟩
  · have h := key e (Or.inl he) x hx
    simp only [Q, if_pos he, hpt x hx.2] at h
    exact h
  · have h := key e (Or.inr he) x hx.symm
    simp only [Q, if_neg fun h' => hLU.le_bot ⟨h', he⟩, hpt x hx.1] at h
    exact h

namespace RigidFrame

variable (R : RigidFrame c L U)

/-- The frame itself. -/
def frame (x : SymmetricProductSpace S d) : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
  torusFrame c (torusParam c x) (R.path 1 (torusParam c x))

/-- Rigid frames are coordinate frames. -/
theorem isCoordinateFrame (hc : IsCurveFamily c)
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ)) :
    IsCoordinateFrame (torus (range ∘ c)) R.frame :=
  isCoordinateFrame_torusFrame hc hcs R.contDiff R.det_ne_zero fun σ σ' => by
    rw [R.start, R.start]

end RigidFrame

end RefinedNotions.SignedNaturality

end
