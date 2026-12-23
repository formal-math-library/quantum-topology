/-
Diagrams in standard position: no component, the dotted unknot, the framed unknot.
-/
import Canon.Lemmas.HandleCalculus.KirbyDiagram.Basic
import Canon.Lemmas.HandleCalculus.KirbyDiagram.GreatDisc
import Canon.Lemmas.Kirby.DottedCircle
import Canon.Models.Published5.OpenHandlebody.Gluing

/-!
# Diagrams in standard position

* `Published5.StandardDiagram.noComponent`: the diagram without components.
* `Published5.StandardDiagram.dottedUnknot`: the great circle `{w = 0}` with a dot.
* `Published5.StandardDiagram.framedUnknot`: the great circle `{w = 0}` with a framing.
* `Published5.StandardDiagram.isOpenHandlebodyEmbedding_of_numHandles_eq_zero`: without 2-handles a
  map of the ball with a continuous inverse exhibits the interior of the handlebody.
-/

open Metric Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published5.StandardDiagram

/-- The diagram without components. -/
def noComponent : StandardDiagram where
  numComponents := 0
  link := ⟨(Knot.unlink 0).toSphere, fun _ => 0⟩
  dotted := ∅
  framing_dotted _ h := h.elim
  exists_discs := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  tube := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0⟩
  centre _ := 0
  radius := 1
  isDotConfiguration := by
    rw [range_eq_empty]
    exact ⟨finite_empty, one_pos, fun _ h => h.elim, fun _ h => h.elim⟩
  tube_dotted i := i.1.elim0
  linkingNumber_tube i := i.elim0
  numHandles := 0
  component := ⟨Fin.elim0, fun i => i.elim0⟩
  range_component := ext fun i => i.elim0

/-- The great circle `{w = 0}` with a dot. -/
def dottedUnknot : StandardDiagram where
  numComponents := 1
  link := ⟨Knot.SphereTube.greatCircle, fun _ => 0⟩
  dotted := univ
  framing_dotted _ _ := rfl
  exists_discs := by
    obtain ⟨d, h1, h2, h3, h4⟩ := HandleCalculus.exists_disc_greatCircle
    exact ⟨fun _ => d, fun i _ => by rw [Subsingleton.elim i 0]; exact ⟨h1, h2, h3, h4⟩,
      fun i _ j _ h => absurd (Subsingleton.elim i j) h⟩
  tube := Knot.SphereTube.tube 0
  centre _ := 0
  radius := √(1 / 2)
  isDotConfiguration := by
    rw [range_const]
    refine ⟨finite_singleton 0, by positivity, ?_, ?_⟩
    · rintro a rfl
      rw [norm_zero, zero_add, Real.sqrt_lt' one_pos]
      norm_num
    · rintro a rfl b rfl hab
      exact (hab rfl).elim
  tube_dotted i := Kirby.tube_zero_image_closedBall i
  linkingNumber_tube i hi := (hi trivial).elim
  numHandles := 0
  component := ⟨Fin.elim0, fun i => i.elim0⟩
  range_component := by
    rw [compl_univ]
    exact range_eq_empty _

/-- The great circle `{w = 0}` with framing `k` and no dot. -/
def framedUnknot (k : ℤ) : StandardDiagram where
  numComponents := 1
  link := ⟨Knot.SphereTube.greatCircle, fun _ => k⟩
  dotted := ∅
  framing_dotted _ h := h.elim
  exists_discs := ⟨fun _ _ => ⟨EuclideanSpace.single 0 1, by simp⟩,
    fun _ h => h.elim, fun _ h => h.elim⟩
  tube := Knot.SphereTube.tube k
  centre _ := 0
  radius := 1
  isDotConfiguration := by
    rw [range_eq_empty]
    exact ⟨finite_empty, one_pos, fun _ h => h.elim, fun _ h => h.elim⟩
  tube_dotted i := i.2.elim
  linkingNumber_tube i _ := by
    rw [Fin.fin_one_eq_zero i]
    exact Knot.SphereTube.sphereLinkingNumber_corePair_tube k
  numHandles := 1
  component := Function.Embedding.refl _
  range_component := by
    rw [Function.Embedding.coe_refl, range_id, compl_empty]

/-! ### Diagrams without 2-handles -/

/-- The interior of the hollow ball. -/
def openBall (X : StandardDiagram) : Set (EuclideanSpace ℝ (Fin 4)) :=
  {p | ‖p‖ < 1 ∧ ∀ a ∈ range X.centre, X.radius < ‖Kirby.secondCoord p - a‖}

/-- Without 2-handles the interior of the handlebody is the interior of the hollow ball. -/
theorem ball_mem_openHandlebody_iff_of_numHandles_eq_zero {X : StandardDiagram}
    (h0 : X.numHandles = 0) (p : closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Kirby.Trace.ball X.attachingMap p ∈ X.openHandlebody ↔ (p : EuclideanSpace ℝ (Fin 4)) ∈ X.openBall := by
  have : IsEmpty (Fin X.numHandles) := h0 ▸ Fin.isEmpty'
  rw [ball_mem_openHandlebody_iff, openBall, mem_ofPred_eq, and_comm]
  simp

/-- Without 2-handles a map of the ball with a continuous inverse exhibits the interior of the
handlebody. -/
theorem isOpenHandlebodyEmbedding_of_numHandles_eq_zero {X : StandardDiagram}
    (h0 : X.numHandles = 0) {W : Type*} [TopologicalSpace W] {V : Set W} (hV : IsOpen V)
    {g : EuclideanSpace ℝ (Fin 4) → W} {G : W → EuclideanSpace ℝ (Fin 4)}
    (hg : ∀ p ∈ X.openBall, ContinuousAt g p) (hG : ContinuousOn G V)
    (h1 : ∀ p ∈ X.openBall, g p ∈ V ∧ G (g p) = p)
    (h2 : ∀ y ∈ V, G y ∈ X.openBall ∧ g (G y) = y) (η : Fin X.numHandles → ℂ × ℂ → W) :
    X.IsOpenHandlebodyEmbedding g η ∧ X.handlebodyImage g η = V := by
  have he : IsEmpty (Fin X.numHandles) := h0 ▸ Fin.isEmpty'
  refine X.isOpenHandlebodyEmbedding_of_inverse (ψ := fun y => Kirby.Trace.ball _ (toUnitBall (G y))) hV
    (fun p hp => ?_) (fun j => he.elim j) (fun j => he.elim j)
    (((Kirby.Trace.continuous_ball _).comp continuous_toUnitBall).comp_continuousOn hG) (fun p hp => ?_)
    (fun j => he.elim j) fun y hy => ?_
  · exact (hg p ((ball_mem_openHandlebody_iff_of_numHandles_eq_zero h0 p).1 hp)).continuousWithinAt
  · obtain ⟨h3, h4⟩ := h1 p ((ball_mem_openHandlebody_iff_of_numHandles_eq_zero h0 p).1 hp)
    exact ⟨h3, by rw [h4, toUnitBall_coe]⟩
  · obtain ⟨h3, h4⟩ := h2 y hy
    exact Or.inl ⟨⟨G y, mem_closedBall_zero_iff.2 h3.1.le⟩,
      (ball_mem_openHandlebody_iff_of_numHandles_eq_zero h0 _).2 h3, h4⟩

/-- Without 2-handles a smooth map of the ball with a continuous inverse that preserves orientation
exhibits the interior of the handlebody. -/
theorem isHandlebodyEmbedding_of_numHandles_eq_zero {X : StandardDiagram}
    (h0 : X.numHandles = 0) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W]
    [ChartedSpace H W] [IsManifold I ∞ W] {o : Manifold.Orientation I W} {V : Set W}
    (hV : IsOpen V) {g : EuclideanSpace ℝ (Fin 4) → W} {G : W → EuclideanSpace ℝ (Fin 4)}
    (hg : ∀ p ∈ X.openBall, ContMDiffAt (𝓡 4) I ∞ g p) (hG : ContinuousOn G V)
    (h1 : ∀ p ∈ X.openBall, g p ∈ V ∧ G (g p) = p)
    (h2 : ∀ y ∈ V, G y ∈ X.openBall ∧ g (G y) = y)
    (ho : ∀ p ∈ X.openBall, (Manifold.Orientation.euclidean 4).PreservesAt o g p)
    (η : Fin X.numHandles → ℂ × ℂ → W) :
    X.IsHandlebodyEmbedding o g η ∧ X.handlebodyImage g η = V := by
  have he : IsEmpty (Fin X.numHandles) := h0 ▸ Fin.isEmpty'
  obtain ⟨h3, h4⟩ := isOpenHandlebodyEmbedding_of_numHandles_eq_zero h0 hV
    (fun p hp => (hg p hp).continuousAt) hG h1 h2 η
  refine ⟨⟨h3, fun p hp => ?_, fun j => he.elim j, fun p _ hp => ho p
    ((ball_mem_openHandlebody_iff_of_numHandles_eq_zero h0 p).1 hp)⟩, h4⟩
  have hp' := (ball_mem_openHandlebody_iff_of_numHandles_eq_zero h0 p).1 hp
  obtain ⟨A, hA, -⟩ := ho p hp'
  exact ⟨(hg p hp').contMDiffWithinAt, _,
    ((hg p hp').mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt,
    (funext hA : ⇑A = _) ▸ A.bijective⟩

/-- The interior of the hollow ball is open. -/
theorem isOpen_openBall (X : StandardDiagram) : IsOpen X.openBall := by
  have : X.openBall = ball 0 1 ∩ ⋂ a ∈ range X.centre,
      {p | X.radius < ‖Kirby.secondCoord p - a‖} := by
    ext p
    simp [openBall]
  rw [this]
  exact isOpen_ball.inter (X.isDotConfiguration.1.isOpen_biInter fun a _ =>
    isOpen_lt continuous_const (Kirby.continuous_secondCoord.sub continuous_const).norm)

/-- Without 2-handles the inclusion into `ℝ⁴` exhibits the interior of the handlebody. -/
theorem isHandlebodyEmbedding_id {X : StandardDiagram} (h0 : X.numHandles = 0)
    (η : Fin X.numHandles → ℂ × ℂ → EuclideanSpace ℝ (Fin 4)) :
    X.IsHandlebodyEmbedding (Manifold.Orientation.euclidean 4) id η ∧
      X.handlebodyImage id η = X.openBall :=
  isHandlebodyEmbedding_of_numHandles_eq_zero h0 X.isOpen_openBall (G := id)
    (fun _ _ => contMDiffAt_id) continuousOn_id (fun _ hp => ⟨hp, rfl⟩) (fun _ hp => ⟨hp, rfl⟩)
    (fun p _ => Manifold.Orientation.preservesAt_id _ p) η

end Published5.StandardDiagram

end
