/-
Moduli spaces of monopole Floer theory are regular if and only if the stable and unstable manifolds
are transverse.
-/
import Canon.Lemmas.RefinedNotions.StableManifolds.StableTangents

/-!
# Regular moduli spaces are transverse intersections

The linearised equation along a trajectory is onto if and only if every tangent vector at time zero
is the sum of the values of two solutions on half-lines, one which decays at each end.  These values
are the tangent vectors of the unstable manifold of the early end and of the stable manifold of the
late end.

## Main result

* `RefinedNotions.isRegular_iff_transverse`: **regular means transverse**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter MonopoleFloer

noncomputable section

namespace RefinedNotions

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  {a b : CriticalClass he u q} (hab : ∀ c, a.IsRepresentedBy he u q c ∨
    b.IsRepresentedBy he u q c → IsNondegenerate he u q c)

include hu hu0 hq hab

/-- **A moduli space is regular if and only if the unstable and the stable manifold intersect
transversally**, in the blow-up or, in the boundary obstructed case, in its boundary: at each common
point their tangent spaces span that of the blow-up or of its boundary.  Here the perturbation is
tame, the two classes are non-degenerate, and tangent vectors are smooth. -/
theorem isRegular_iff_transverse :
    IsRegular he u q a b ↔ ∀ c ∈ unstableManifold he u q a ∩ stableManifold he u q b,
      ∀ h, IsTangent e c h → (a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q → h.2.1 = 0) →
        h ∈ halfTangentSpace he u q (Iic 0) atBot a c ⊔
          halfTangentSpace he u q (Ici 0) atTop b c := by
  refine ⟨fun hr c hc w hw hw0 => ?_, isRegular_of_transverse hu hu0 hq hab⟩
  obtain ⟨⟨γ, hγ, rfl⟩, γ', hγ', h0⟩ := hc
  have hγγ' := IsHalfTrajectory.isTrajectory_ite hu hu0 hq h0.symm hγ hγ'
  set δ : ℝ → BlownUp Y := fun t => if t ≤ 0 then γ t else γ' t
  have hδ0 : δ 0 = γ 0 := if_pos le_rfl
  have key {T : Set (ℝ → Tangent Y)}
      (hT : T = univ ∨ (∀ t, (δ t).radius = 0) ∧ T = boundaryVariations)
      (hr : IsRegularWithin he u q T δ) (hwT : T = boundaryVariations → w.2.1 = 0) :
      w ∈ halfTangentSpace he u q (Iic 0) atBot a (γ 0) ⊔
        halfTangentSpace he u q (Ici 0) atTop b (γ 0) := by
    obtain ⟨v, hv, v', hv', h1, h2, rfl⟩ :=
      exists_halfLine_add hu hu0 hq hγγ' hT hr (hδ0 ▸ hw) hwT
    rw [← hδ0]
    exact Submodule.add_mem_sup
      (mem_halfTangentSpace_atBot hu hu0 hq hab hγγ' hT hr hv h1)
      (mem_halfTangentSpace_atTop hu hu0 hq hab hγγ' hT hr hv' h2)
  by_cases hob : a ∈ stableClasses he u q ∧ b ∈ unstableClasses he u q
  · refine key (.inr ⟨fun t => ?_, rfl⟩) ((hr δ hγγ').1 hob) fun _ => hw0 hob
    refine ((hγγ'.2.1 t).2.1.eq_or_lt.resolve_right fun h1 => ?_).symm
    exact hγγ'.notMem_stableClasses hu hu0 hq h1 hob.1
  · exact key (.inl rfl) ((hr δ hγγ').2 hob) fun h => by
      have : (fun _ => ((0, 1, 0) : Tangent Y)) ∈ boundaryVariations (Y := Y) := h ▸ mem_univ _
      exact absurd (this 0) one_ne_zero

end RefinedNotions
