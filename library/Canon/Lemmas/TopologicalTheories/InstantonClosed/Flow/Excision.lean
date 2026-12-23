/-
Excision of the flow of a gauge transformation from a manifold to the three-sphere.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.BaseChange
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.Exchange
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.GaugeSymbol
import Canon.Lemmas.TopologicalTheories.InstantonFloer.TimeFamily
import Canon.Lemmas.InstantonFloer.Closed.SphereFrame
import Canon.Lemmas.Manifold.RoundSphereQuaternionFrame
import Canon.Lemmas.InstantonFloer.ConstantCylinder
import Canon.Lemmas.Manifold.FrameDiffeomorph
import Canon.Manifold.Orientation.ModelChange

/-!
# Excision from a manifold to the three-sphere

Let a frame which is joined to the frame of a three-manifold by a path of matrix fields of
positive determinant be carried by a partial diffeomorphism to the quaternion frame of the
three-sphere.  A gauge transformation which is the identity off a compact part of the piece has
the flow of its transport.

## Main results

* `FarTopology.InstantonClosed.leftFlow_eq_of_piece`: the two flows agree.
-/

open Set Filter MeasureTheory Manifold Module
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **Excision to the three-sphere**: through a piece identified with part of the three-sphere
by a frame joined to the frame of the manifold, gauge transformations which are the identity off
a compact part of the piece and correspond on it have one flow. -/
theorem leftFlow_eq_of_piece (e e' : OrientedFrame o) {As : ℝ → M → Matrix (Fin 3) (Fin 3) ℝ}
    (hs : ∀ a b, IsSmoothFamily fun s x => As s x a b) (hdet : ∀ s x, 0 < (As s x).det)
    (h0 : ∀ x, As 0 x = 1) (he' : ∀ a x, e'.toFun a x = ∑ b, As 1 x a b • e.toFun b x)
    {τ : OpenPartialHomeomorph M RoundThree}
    (hτ : IsFrameIdentification e'.toFun sphereModel.toFun τ)
    {g : M → ℍ[ℝ]} (hg : g ∈ gaugeGroup M) {h : RoundThree → ℍ[ℝ]}
    (hh : h ∈ gaugeGroup RoundThree) {K : Set M} (hK : IsCompact K) (hKs : K ⊆ τ.source)
    (hgK : ∀ x ∉ K, g x = 1) (hhK : ∀ y ∉ τ '' K, h y = 1)
    (hgh : ∀ x ∈ τ.source, h (τ x) = g x) :
    leftFlow e isFrameChange_one hg = leftFlow sphereModel isFrameChange_one hh := by
  have hA : ∀ s, IsFrameChange (I := 𝓡 3) (As s) := fun s =>
    ⟨fun a b => contMDiff_slice (hs a b) s, fun x => (hdet s x).ne'.isUnit⟩
  have hM : frameMatrix e.isFrame e'.toFun = As 1 := funext fun x =>
    SeibergWitten.frameMatrix_eq_of_forall_eq_sum_smul e.isFrame fun a => he' a x
  have hσ := isCliffordSystem_hessianSymbol
  unfold leftFlow
  have h1 := gaugeFlow_eq_of_frame_homotopy hσ e.isFrame hA (fun a b => (hs a b).continuous)
    (fun a b => (contMDiff_deriv_family e (hs a b) b).continuous) (isGaugeField_leftMul hg)
  have h2 := gaugeFlow_frameMatrix hσ e.isFrame e'.isFrame (isGaugeField_leftMul hg)
  have h3 := gaugeFlow_eq_of_piece hσ e'.isFrame sphereModel.isFrame hτ (isGaugeField_leftMul hg)
    (isGaugeField_leftMul hh) hK hKs (fun x hx v => by ext k : 1; simp [hgK x hx])
    (fun y hy v => by ext k : 1; simp [hhK y hy]) fun x hx v => by rw [hgh x hx]
  rw [← h3, ← h2]
  calc gaugeFlow e.isFrame isFrameChange_one (isGaugeField_leftMul hg)
      = gaugeFlow e.isFrame (hA 0) (isGaugeField_leftMul hg) := by
        congr 1
        exact funext fun x => (h0 x).symm
    _ = gaugeFlow e.isFrame (hA 1) (isGaugeField_leftMul hg) := h1
    _ = _ := by congr 1; exact hM.symm

end FarTopology.InstantonClosed
