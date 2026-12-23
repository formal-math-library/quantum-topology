/-
Lemmas only: the boundary of a piece of a curve which is the tangency model.
-/
import Canon.Lemmas.SkeinCount.Walls.ModelPiece

/-!
# The boundary of the tangency model

Where a curve is the tangency model, its boundary is the arc of the model
(`SkeinsOnBranes.NodalMap.IsModelPiece.exists_boundaryArc`).
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]

/-- A real parameter is on the boundary of the closed upper half-plane. -/
theorem ofReal_mem_upperPlane (a : ℝ) : (a : ℂ) ∈ upperPlane ∧ (a : ℂ) ∉ interior upperPlane := by
  rw [interior_upperPlane]
  exact ⟨(Complex.ofReal_im a).ge, fun h => (lt_irrefl (0 : ℝ)) (h.trans_eq (Complex.ofReal_im a))⟩

/-- A boundary point of the closed upper half-plane is real. -/
theorem exists_ofReal_eq_of_notMem_interior {z : ℂ} (hz : z ∈ upperPlane)
    (hz' : z ∉ interior upperPlane) : ∃ a : ℝ, (a : ℂ) = z := by
  rw [interior_upperPlane] at hz'
  have h : z.im = 0 := le_antisymm (not_lt.1 hz') hz
  exact ⟨z.re, Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans h.symm)⟩

/-- Where a curve is the tangency model, its boundary is the arc of the model. -/
theorem NodalMap.IsModelPiece.exists_boundaryArc {u : NodalMap E X} {U : Set X}
    {Φ : X → Fin 3 → ℂ} {e g : ℝ}
    (h : u.IsModelPiece U Φ upperPlane fun _ : Unit => tangencyCurve e g) (he : e ≠ 0)
    (hU : IsOpen U) (hΦ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fin 3 → ℂ) ∞ Φ U) :
    ∃ δ : ℝ → u.carrier, ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ δ ∧
      BijOn δ univ ((𝓡∂ 2).boundary u.carrier ∩ u.toFun ⁻¹' U) ∧
      ∀ x, 0 < BorderedRiemannSurface.boundarySpeed δ univ x ∧
        Φ (u.toFun (δ x)) = tangencyCurve e g x := by
  obtain ⟨ψ, hψ⟩ := NodalMap.isModelPiece_iff.1 h
  have hD : ∀ _ : Unit, IsModelDomain upperPlane (tangencyCurve e g) := fun _ =>
    isModelDomain_tangencyCurve he g
  have hb := fun x : ℝ => ofReal_mem_upperPlane x
  refine ⟨fun x => ψ () x, (hψ.contMDiffOn ()).comp_contMDiff Complex.ofRealCLM.contMDiff fun x =>
    (hb x).1, ⟨fun x _ => ⟨(hψ.mem_boundary_iff hD hU hΦ.continuousOn (hb x).1).2 (hb x).2,
      hψ.toFun_mem (hb x).1⟩, fun x _ y _ hxy => ?_, fun q hq => ?_⟩, fun x => ⟨?_,
        hψ.eq_model () x (hb x).1⟩⟩
  · exact Complex.ofReal_injective (hψ.injOn_branch () (hb x).1 (hb y).1 hxy)
  · obtain ⟨⟨⟩, z, hz, rfl⟩ := mem_iUnion.1 (hψ.iUnion_image.symm ▸ hq.2)
    obtain ⟨a, rfl⟩ := exists_ofReal_eq_of_notMem_interior hz
      ((hψ.mem_boundary_iff hD hU hΦ.continuousOn hz).1 hq.1)
    exact ⟨a, trivial, rfl⟩
  · refine hψ.boundarySpeed_pos hD hU hΦ (i := ()) (Complex.ofRealCLM.hasDerivAt (x := x))
      (by simp) (.of_forall fun y => hb y) ?_
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    simp [upperPlane, ha.le]

end SkeinsOnBranes

end
