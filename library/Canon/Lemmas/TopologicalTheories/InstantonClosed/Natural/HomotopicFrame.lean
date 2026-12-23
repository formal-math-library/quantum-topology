/-
Every metric has a frame in each homotopy class of frames, joined to a given one by interpolating
data.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.FrameOfMatrix
import Canon.InstantonFloer.Closed.Continuation
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.RotatedFrame
import Canon.Lemmas.SeibergWitten.Reduction.Main
import Canon.Lemmas.Manifold.FrameIdentification.LocalPullback
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.FrameTransition

/-!
# Frames of one metric in a given homotopy class

Let `e` and `e₁` be positively oriented frames.  The symmetric positive polar factor of the matrix
of `e₁` in `e` gives a frame `e₂` which is a rotation of `e₁`, so has the same metric, and whose
matrix in `e` is positive definite, so that the segment from the unit matrix gives a smooth path
of frames from `e` to `e₂`.

* `FarTopology.InstantonClosed.exists_rotated_frame_nonempty_homotopy`: for frames `e`, `e₁` a
  rotation `e₂` of `e₁` with interpolating data between any choices on `e` and on `e₂`.
-/

open scoped Manifold ContDiff Matrix ComplexOrder
open Set

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- An oriented frame is determined by its fields. -/
theorem orientedFrame_ext {e f : OrientedFrame o} (h : e.toFun = f.toFun) : e = f := by
  cases e; cases f; cases h; rfl

/-- Two frames with one transition from `e` are equal. -/
theorem eq_of_transition_eq {e f g : OrientedFrame o} (h : e.transition f = e.transition g) :
    f = g := by
  refine orientedFrame_ext (funext fun a => funext fun x => ?_)
  have hx : Manifold.frameMatrix e.isFrame f.toFun x = Manifold.frameMatrix e.isFrame g.toFun x :=
    congrFun h x
  rw [← Manifold.sum_frameMatrix_smul e.isFrame f.toFun a x, hx,
    Manifold.sum_frameMatrix_smul e.isFrame g.toFun a x]

/-- The unit matrix is the transition from a frame to itself. -/
theorem transition_self_eq_one (e : OrientedFrame o) : e.transition e = fun _ => 1 :=
  funext fun _ => SeibergWitten.frameMatrix_eq_of_forall_eq_sum_smul e.isFrame fun a => by
    simp [Matrix.one_apply]

/-- The segment from the unit matrix to a positive definite one has positive determinants. -/
theorem det_segment_pos {n : Type*} [Fintype n] [DecidableEq n] {P : Matrix n n ℝ}
    (hP : P.PosDef) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    0 < ((1 - s) • (1 : Matrix n n ℝ) + s • P).det := by
  refine Matrix.PosDef.det_pos ?_
  rcases h1.eq_or_lt with rfl | h1
  · simpa using hP
  exact (Matrix.PosDef.one.smul (sub_pos.2 h1)).add_posSemidef (hP.posSemidef.smul h0)

variable [MeasurableSpace M] [BorelSpace M]

/-- **A rotated frame in the homotopy class of `e`.**  Every oriented frame `e₁` has a rotation
`e₂`, hence a frame of the same metric, such that interpolating data exist between all choices on
`e` and all choices on `e₂`. -/
theorem exists_rotated_frame_nonempty_homotopy (e e₁ : OrientedFrame o) :
    ∃ e₂ : OrientedFrame o, IsRotation e₁ e₂ ∧
      ∀ (P : PerturbationFamily e) (π : P.Element) (P₂ : PerturbationFamily e₂)
        (π₂ : P₂.Element), Nonempty (Homotopy P π P₂ π₂) := by
  have hdet : ∀ x, 0 < (Manifold.frameMatrix e.isFrame e₁.toFun x).det := fun x =>
    SeibergWitten.det_frameMatrix_pos_of_orientation_eq e.isFrame e₁.isFrame _ x
      ((e.positive x).trans (e₁.positive x).symm)
  obtain ⟨f, hf, hpd, horth, hone⟩ :=
    SeibergWitten.exists_posDef_rotated_frame e.isFrame e₁.isFrame hdet
  let e₂ : OrientedFrame o := ⟨f, hf, fun x =>
    (Manifold.orientation_eq_of_det_frameMatrix_pos _ e.isFrame hf (hpd x).det_pos).trans
      (e.positive x)⟩
  have hrot : IsRotation e₁ e₂ := fun x => Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨(Matrix.mem_orthogonalGroup_iff (n := Fin 3) (R := ℝ)).2 (horth x), hone x⟩
  refine ⟨e₂, hrot, fun P π P₂ π₂ => ?_⟩
  let S : ℝ → M → Matrix (Fin 3) (Fin 3) ℝ := fun t x =>
    (1 - Real.smoothTransition t) • 1 + Real.smoothTransition t • e.transition e₂ x
  have hS : ∀ a b, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × M => S p.1 p.2 a b := by
    intro a b
    have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × M => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
    have hP : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × M => e.transition e₂ p.2 a b :=
      (Manifold.contMDiff_frameMatrix e.isFrame hf a b).comp contMDiff_snd
    exact ((contMDiff_const.sub hs).mul contMDiff_const).add (hs.mul hP)
  have hex : ∀ t, ∃ g : OrientedFrame o, e.transition g = S t := fun t =>
    exists_orientedFrame_transition e
      (fun a b => (hS a b).comp (contMDiff_const.prodMk contMDiff_id))
      fun x => det_segment_pos (hpd x) (Real.smoothTransition.nonneg t)
        (Real.smoothTransition.le_one t)
  choose g hg using hex
  exact ⟨{
    frame := g
    coeff := fun _ _ => 0
    frame_left := fun t ht => eq_of_transition_eq (by
      rw [hg, transition_self_eq_one]
      funext x
      simp [S, Real.smoothTransition.zero_of_nonpos ht])
    frame_right := fun t ht => eq_of_transition_eq (by
      rw [hg]
      funext x
      simp [S, Real.smoothTransition.one_of_one_le ht])
    smooth_frame := fun a b => by
      simp only [hg]
      exact hS a b
    smooth_coeff := fun _ => contDiff_const
    coeff_support := fun _ _ => rfl
    coeff_bound := fun k => ⟨0, fun t => by simp [summable_zero]⟩ }⟩

end FarTopology.InstantonClosed
