/-
The cyclic order of the six corners of the once-punctured torus, for tests of Mondello's bracket.
-/
import Canon.Lemmas.Teichmuller.LambdaTwoFormExamples
import Canon.Surface.IdealTriangulation.Vertex
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The corners of the once-punctured torus around its puncture

Counterclockwise around the puncture the corner `k` of a face is followed by the corner `k + 2`
of the other face, so the six corners form one cycle.

## Main definitions

* `Teichmuller.MondelloTorus.next`, `prev`, `dist`: the neighbours of a corner and the number of
  steps.
-/

noncomputable section

namespace Teichmuller.MondelloTorus

open LambdaTwoFormExample

/-- The corner that follows counterclockwise. -/
def next (p : Fin 2 × Fin 3) : Fin 2 × Fin 3 :=
  (1 - p.1, p.2 + 2)

/-- The place of a corner in the cycle that starts at `(0, 0)`. -/
def place (p : Fin 2 × Fin 3) : ℕ :=
  ![![0, 2, 4], ![3, 5, 1]] p.1 p.2

/-- The number of steps from one corner to another. -/
def dist (p q : Fin 2 × Fin 3) : ℕ :=
  (place q + 6 - place p) % 6

theorem iterate_dist : ∀ p q, next^[dist p q] p = q := by
  unfold next dist place; decide

theorem iterate_ne_of_lt : ∀ p q, ∀ i : Fin 6, i.val < dist p q → next^[i.val] p ≠ q := by
  unfold next dist place; decide

theorem dist_lt (p q : Fin 2 × Fin 3) : dist p q < 6 :=
  Nat.mod_lt _ (by norm_num)

/-- The corner that follows clockwise. -/
def prev (p : Fin 2 × Fin 3) : Fin 2 × Fin 3 :=
  (1 - p.1, p.2 + 1)

theorem next_prev : ∀ p, next (prev p) = p := by
  unfold next prev; decide

theorem next_injective : Function.Injective next := by
  unfold Function.Injective next; decide

theorem iterate_prev : ∀ p q, prev^[dist q p] p = q := by
  unfold prev dist place; decide

theorem iterate_prev_ne : ∀ p q, ∀ i : Fin 6, i.val < dist q p → prev^[i.val] p ≠ q := by
  unfold prev dist place; decide

/-- The glued successor of a corner is unique and is `next`. -/
theorem cornerGlued_iff : ∀ p q, Surface.CornerGlued torus.side q p ↔ q = next p := by
  show ∀ p q, (_ ∧ torusSide q.1 q.2 = torusSide p.1 (p.2 + 2)) ↔ q = next p
  unfold torusSide next; decide

/-- A single point has no ideal triangulation: two points inside one triangle stay different in
the glued space, and without triangles it is empty. -/
theorem isEmpty_idealTriangulation_punit {F E : Type} :
    IsEmpty (Surface.IdealTriangulation PUnit F E) := by
  refine ⟨fun T => ?_⟩
  obtain ⟨⟨f, x⟩, -⟩ := Quot.exists_rep (T.toHomeomorph.symm PUnit.unit)
  let g : (_ : F) × Surface.idealTriangle → ℝ := fun p =>
    if ∀ i, 0 < (p.2 : Fin 3 → ℝ) i then (p.2 : Fin 3 → ℝ) 0 else 0
  have hg : ∀ p q, Surface.SideGlued T.side p q → g p = g q := by
    rintro p q ⟨k, l, -, -, hk, hl, -⟩
    rw [show g p = 0 from if_neg fun h => (h (k + 2)).ne' hk,
      show g q = 0 from if_neg fun h => (h (l + 2)).ne' hl]
  have hm : ∀ v : Fin 3 → ℝ, (∀ i, 0 < v i ∧ v i < 1) → v 0 + v 1 + v 2 = 1 →
      v ∈ Surface.idealTriangle := fun v hv hs =>
    ⟨⟨fun i => (hv i).1.le, by rw [Fin.sum_univ_three, hs]⟩, fun i => (hv i).2.ne⟩
  have hu : ![1 / 3, 1 / 3, 1 / 3] ∈ Surface.idealTriangle :=
    hm _ (fun i => by fin_cases i <;> norm_num) (by norm_num [Matrix.cons_val_two])
  have hw : ![1 / 2, 1 / 4, 1 / 4] ∈ Surface.idealTriangle :=
    hm _ (fun i => by fin_cases i <;> norm_num) (by norm_num [Matrix.cons_val_two])
  have e := congrArg (Quot.lift g hg) (T.toHomeomorph.injective
    (Subsingleton.elim (T.faceMap f ⟨_, hu⟩) (T.faceMap f ⟨_, hw⟩)))
  simp [Surface.IdealRealization.mk, g, Fin.forall_fin_succ] at e

/-- The partial derivative of a coordinate, read as a complex number. -/
theorem fderiv_coordinate {E : Type*} [Fintype E] [DecidableEq E] (a b : E) (y : E → ℝ) :
    fderiv ℝ (fun z : E → ℝ => (z a : ℂ)) y (Pi.single b 1) = if a = b then 1 else 0 := by
  have h : HasFDerivAt (fun z : E → ℝ => (z a : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.proj a)) y :=
    (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : E => ℝ) a)).hasFDerivAt
  rw [h.fderiv]
  simp [Pi.single_apply, apply_ite (fun r : ℝ => (r : ℂ))]

end Teichmuller.MondelloTorus
