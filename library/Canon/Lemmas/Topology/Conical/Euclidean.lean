/-
The charts of the Euclidean spaces as conically smooth stratified spaces.
-/
import Canon.Lemmas.Topology.Conical.EmptyLink
import Canon.Lemmas.Topology.Conical.Examples

/-!
# The charts of a Euclidean space

All charts of the conically smooth `ℝⁿ` have empty links and are smooth in the standard
coordinates, so a smooth map is smooth in every pair of charts.

## Main results

* `Topology.Conical.isEmpty_link_euclidean`, `Topology.Conical.contDiffOn_chart_lift`
-/

open Set Filter OpenPartialHomeomorph
open scoped NNReal

noncomputable section

namespace Topology.Conical

open ConicalLevel

/-- The charts of a Euclidean space have empty links. -/
theorem isEmpty_link_euclidean {n : ℕ}
    {φ : BasicChart ConicallySmoothStructure (euclidean n).toStratifiedSpace}
    (hφ : φ ∈ (euclidean n).charts) : IsEmpty φ.link.carrier :=
  φ.str.isEmpty_of_lt_one ((euclidean n).str.rank_lt_of_mem hφ)

/-- A smooth map between Euclidean spaces is smooth in the coordinates of any two charts. -/
theorem contDiffOn_chart_lift {m n : ℕ} {f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    {φ : BasicChart ConicallySmoothStructure (euclidean m).toStratifiedSpace}
    (hφ : φ ∈ (euclidean m).charts)
    {ψ : BasicChart ConicallySmoothStructure (euclidean n).toStratifiedSpace}
    (hψ : ψ ∈ (euclidean n).charts)
    {g : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier →
      EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier}
    (hg : EqOn (ψ.map ∘ g) (f ∘ φ.map) ((f ∘ φ.map) ⁻¹' range ψ.map)) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p => (g (p, OpenCone.apex)).1)
      {p | (p, OpenCone.apex) ∈ (f ∘ φ.map) ⁻¹' range ψ.map} := by
  have hφe := (euclidean m).str.isOpenEmbedding_map hφ
  have hψe := (euclidean n).str.isOpenEmbedding_map hψ
  have := isEmpty_link_euclidean hφ
  have := isEmpty_link_euclidean hψ
  refine contDiffOn_of_locally_contDiffOn fun p hp => ?_
  let x : EuclideanSpace ℝ (Fin m) := φ.map (p, OpenCone.apex)
  let β : BasicChart ConicallySmoothStructure (euclidean m).toStratifiedSpace :=
    BasicChart.mapStr (fun _ => toStructure 1) (ballChart m x 1)
  let γ : BasicChart ConicallySmoothStructure (euclidean n).toStratifiedSpace :=
    BasicChart.mapStr (fun _ => toStructure 1) (ballChart n (f x) 1)
  have hβ : β ∈ (euclidean m).charts :=
    mem_image_of_mem _ ((exists_euclidean m).choose_spec ⟨x, 1, one_pos, rfl⟩)
  have hγ : γ ∈ (euclidean n).charts :=
    mem_image_of_mem _ ((exists_euclidean n).choose_spec ⟨f x, 1, one_pos, rfl⟩)
  have : IsEmpty β.link.carrier := inferInstanceAs (IsEmpty PEmpty)
  have : IsEmpty γ.link.carrier := inferInstanceAs (IsEmpty PEmpty)
  have : Nonempty (EuclideanSpace ℝ (Fin ψ.dim) × OpenCone ψ.link.carrier) := ⟨(0, OpenCone.apex)⟩
  let k₁ : EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier →
      EuclideanSpace ℝ (Fin m) × OpenCone β.link.carrier :=
    fun z => ((univBall x 1).symm (φ.map z), OpenCone.apex)
  let k₂ := Function.invFun ψ.map ∘ γ.map
  let U₁ := φ.map ⁻¹' {q : EuclideanSpace ℝ (Fin m) | q ∈ Metric.ball x 1}
  let U₂ := γ.map ⁻¹' range ψ.map
  have hU₁ : IsOpen U₁ := (Metric.isOpen_ball (x := x) (ε := 1)).preimage hφe.continuous
  have hU₂ : IsOpen U₂ := hψe.isOpen_range.preimage
    ((euclidean n).str.isOpenEmbedding_map hγ).continuous
  have h₁ := contDiffOn_of_smoothOn hU₁ (smoothOn_transition (euclidean m).str hφ hβ k₁ U₁
    fun z hz => (univBall x 1).right_inv (univBall_target x one_pos ▸ hz))
  have h₂ := contDiffOn_of_smoothOn hU₂ (smoothOn_transition (euclidean n).str hγ hψ k₂ U₂
    fun z hz => Function.invFun_eq hz)
  let W : Set (EuclideanSpace ℝ (Fin φ.dim)) :=
    {q | (q, OpenCone.apex) ∈ U₁ ∧ f (φ.map (q, OpenCone.apex)) ∈ Metric.ball (f x) 1}
  have hW : IsOpen W := (hU₁.inter ((Metric.isOpen_ball (x := f x) (ε := 1)).preimage
    (hf.continuous.comp hφe.continuous))).preimage (continuous_id.prodMk continuous_const)
  refine ⟨W, hW, ⟨Metric.mem_ball_self one_pos, Metric.mem_ball_self one_pos⟩, ?_⟩
  have hk₁ : ∀ q, (q, OpenCone.apex) ∈ U₁ →
      univBall x 1 (k₁ (q, OpenCone.apex)).1 = φ.map (q, OpenCone.apex) := fun q hq =>
    (univBall x 1).right_inv (univBall_target x one_pos ▸ hq)
  have h₁' := h₁.mono (s := {p | (p, OpenCone.apex) ∈ U₁})
    (t := {p | (p, OpenCone.apex) ∈ (f ∘ φ.map) ⁻¹' range ψ.map} ∩ W) fun q hq => hq.2.1
  have hmid : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q => (univBall (f x) 1).symm (f (univBall x 1 (k₁ (q, OpenCone.apex)).1)))
      ({p | (p, OpenCone.apex) ∈ (f ∘ φ.map) ⁻¹' range ψ.map} ∩ W) :=
    contDiffOn_univBall_symm.comp ((hf.comp contDiff_univBall).comp_contDiffOn h₁') fun q hq => by
      show f (univBall x 1 (k₁ (q, OpenCone.apex)).1) ∈ Metric.ball (f x) 1
      rw [hk₁ q hq.2.1]
      exact hq.2.2
  have hval : ∀ q, q ∈ W → γ.map ((univBall (f x) 1).symm
      (f (univBall x 1 (k₁ (q, OpenCone.apex)).1)), OpenCone.apex) =
        f (φ.map (q, OpenCone.apex)) := fun q hq => by
    show univBall (f x) 1 ((univBall (f x) 1).symm (f (univBall x 1 (k₁ (q, OpenCone.apex)).1))) = _
    rw [hk₁ q hq.1, (univBall (f x) 1).right_inv (univBall_target (f x) one_pos ▸ hq.2)]
  refine (h₂.comp hmid fun q hq => ?_).congr fun q hq => ?_
  · show γ.map _ ∈ range ψ.map
    rw [hval q hq.2]
    exact hq.1
  · show (g (q, OpenCone.apex)).1 = (Function.invFun ψ.map (γ.map _)).1
    rw [hval q hq.2]
    exact congrArg Prod.fst (hψe.injective ((hg hq.1).trans (Function.invFun_eq hq.1).symm))

end Topology.Conical
