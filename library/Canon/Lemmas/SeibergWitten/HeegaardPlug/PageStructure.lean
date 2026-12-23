/-
The spinor of a holomorphic curve where the structure of a plug is a product.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HolomorphicBoxes
import Canon.Lemmas.SeibergWitten.VortexSurface.ConstantStructure

/-!
# Curves where the structure is a product

Where the almost complex structure of a plug is a product, the linearised equation of a holomorphic
curve is complex linear. So the spinor `B` of a normal section vanishes there.

## Main result

* `SeibergWitten.HeegaardPlug.ExactField.spinor_eq_zero`
-/

open Manifold SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- **The spinor `B`** vanishes at the zeros of the section in an open set `W` where the structure
is a product. -/
theorem ExactField.spinor_eq_zero {M S : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
    [IsManifold 𝓘(ℂ) ω S] {o : Manifold.Orientation (𝓡 3) M} (E : ExactField o) {h : S → ℝ}
    {f : OpenPartialHomeomorph (S × ℝ) M} (hf : IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) f)
    {W : Set M} (hW : IsOpen W) (hE : ∀ q ∈ f.source, f q ∈ W →
      E.IsProductAt h f q ∧ E.field (f q) ⬝ᵥ E.field (f q) = 1)
    {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (y : M) → TangentSpace (𝓡 3) y} {v : ℝ → M → Fin 3 → ℝ} {Ω : Set (ℝ × M)}
    {σ P B : ℝ → M → ℍ[ℝ]} {d : ℝ} {foot : ℝ × M → ℝ × M} {R : ℝ → M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
    (hS : IsCurveSetting he u v Ω σ P B d foot R) {p : ℝ × M} (hp : p.2 ∈ f.target) (hpW : p.2 ∈ W)
    (hv : ∀ᶠ x in 𝓝 p, v x.1 x.2 = E.field x.2 ∧ ∀ k, e k x.2 = E.frame k x.2)
    (hΩ : p ∈ interior Ω) (h0 : σ p.1 p.2 = 0) : B p.1 p.2 = 0 := by
  let q := f.symm p.2
  have hq : f q = p.2 := f.right_inv hp
  let κ := chartAt ℂ q.1
  have hκ : κ.symm (κ q.1) = q.1 := κ.left_inv (mem_chart_source ℂ q.1)
  let U := f.source ∩ f ⁻¹' W
  let V : Set (ℂ × ℂ) := {x | x.2 ∈ κ.target ∧ (κ.symm x.2, 2 - x.1.re) ∈ U}
  have hV : IsOpen V := by
    have h1 : ContinuousOn (fun x : ℂ × ℂ => (κ.symm x.2, 2 - x.1.re)) (Prod.snd ⁻¹' κ.target) :=
      (κ.continuousOn_symm.comp continuousOn_snd fun _ hx => hx).prodMk (by fun_prop)
    exact h1.isOpen_inter_preimage (κ.open_target.preimage continuous_snd)
      (f.isOpen_inter_preimage hW)
  have hΦ := E.isBox_discMap hf (h := h) (U := U) inter_subset_left
    (fun x hx => (hE x hx.1 hx.2).1) (fun x hx => (hE x hx.1 hx.2).2)
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) q.1)
  -- the point in the coordinates
  let x : ℂ × ℂ := (⟨2 - q.2, p.1 + h q.1⟩, κ q.1)
  have hx' : (κ.symm x.2, 2 - x.1.re) = q := Prod.ext hκ (by simp [x])
  have hx : discMap h f (x.1, κ.symm x.2) = p :=
    Prod.ext (by simp [discMap, x, hκ]) ((congrArg f hx').trans hq)
  have hxV : x ∈ V := ⟨κ.map_source (mem_chart_source ℂ q.1),
    hx' ▸ ⟨f.map_target hp, show f q ∈ W from hq.symm ▸ hpW⟩⟩
  have h1 := hS.spinor_eq_zero hV hΦ hxV (by rwa [hx]) (by rwa [hx]) (by rwa [hx])
  rwa [hx] at h1

end SeibergWitten.HeegaardPlug
