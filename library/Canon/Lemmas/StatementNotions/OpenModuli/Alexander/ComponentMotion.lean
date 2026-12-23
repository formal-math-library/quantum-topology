/-
Motions of the boundary of a surface with several components.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.StatementNotions.OpenModuli.Alexander.Motion

/-!
# Motions of a surface with several components

A self-map of a surface which keeps every component ends a motion of the boundary as soon as its
restrictions to the components do.

## Main results

* `StatementNotions.OpenModuli.hasMotion_of_components`.
-/

open Set Function Topology Manifold TopologicalSpace
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- **Motions of the components** of a surface fit together. -/
theorem hasMotion_of_components {φ : S → S} {K : Set S}
    (h : ∀ x : S, ∃ (C : Opens S) (k : C → C), (C : Set S) = connectedComponent x ∧
      (∀ y, (k y : S) = φ y) ∧ HasMotion (Subtype.val ⁻¹' K) k) : HasMotion K φ := by
  choose C k hC hk m hm hm0 hm1 hmK hmp using fun i : ConnectedComponents S => h (Quot.out i)
  have hmem : ∀ i x, x ∈ C i ↔ (x : ConnectedComponents S) = i := fun i x => by
    have h1 : ((Quot.out i : S) : ConnectedComponents S) = i := Quot.out_eq i
    rw [← SetLike.mem_coe, hC]
    conv_rhs => rw [← h1, ConnectedComponents.coe_eq_coe']
  have hbd : ∀ i (x : C i), x ∈ (𝓡∂ 2).boundary (C i) ↔ (x : S) ∈ (𝓡∂ 2).boundary S := fun i x =>
    (Manifold.isLocalDiffeomorph_subtype_val (n := ∞) (C i) x).isBoundaryPoint_iff (by simp)
  let ι : ∀ i (x : (𝓡∂ 2).boundary S), (x : S) ∈ C i → (𝓡∂ 2).boundary (C i) := fun i x hx =>
    ⟨⟨x, hx⟩, (hbd i _).2 x.2⟩
  let M : I × (𝓡∂ 2).boundary S → (𝓡∂ 2).boundary S := fun w =>
    ⟨(m (w.2 : S) (w.1, ι _ w.2 ((hmem _ _).2 rfl)) : C (w.2 : S)), (hbd _ _).1 (m _ _).2⟩
  have hM : ∀ i t x hx, (M (t, x) : S) = (m i (t, ι i x hx) : C i) := fun i t x hx => by
    obtain rfl := (hmem i x).1 hx
    rfl
  refine ⟨M, continuous_of_cover_nhds (s := fun i => {w | (w.2 : S) ∈ C i})
    (fun w => ⟨(w.2 : S), ((C _).2.preimage (by fun_prop)).mem_nhds ((hmem _ _).2 rfl)⟩)
    fun i => continuousOn_iff_continuous_domRestrict.2 (continuous_induced_rng.2 ?_), fun x => ?_,
    fun x => ?_, fun t x hx => ?_, fun x y p => ?_⟩
  · exact (continuous_subtype_val.comp (continuous_subtype_val.comp ((hm i).comp
      (f := fun w : {w : I × (𝓡∂ 2).boundary S | (w.2 : S) ∈ C i} => (w.1.1, ι i w.1.2 w.2))
      (by fun_prop)))).congr fun w => (hM i _ _ w.2).symm
  · exact Subtype.ext ((hM _ 0 x ((hmem _ _).2 rfl)).trans (by rw [hm0]))
  · exact (hM _ 1 x ((hmem _ _).2 rfl)).trans ((congrArg Subtype.val (hm1 _ _)).trans (hk _ _))
  · exact Subtype.ext ((hM _ t x ((hmem _ _).2 rfl)).trans (by rw [hmK _ t _ (by exact hx)]))
  · have hp : ∀ u, p u ∈ C (x : S) := fun u => (hmem _ _).2 (ConnectedComponents.coe_eq_coe'.2
      ((isPreconnected_range p.continuous).subset_connectedComponent ⟨0, p.source⟩ ⟨u, rfl⟩))
    have hy : (y : S) ∈ C (x : S) := p.target ▸ hp 1
    obtain ⟨H, hH0, hH1, hHx, hHy⟩ := hmp (x : S) (ι _ x ((hmem _ _).2 rfl)) (ι _ y hy)
      ⟨⟨fun u => ⟨p u, hp u⟩, by fun_prop⟩, Subtype.ext p.source, Subtype.ext p.target⟩
    exact ⟨⟨fun w => H w, by fun_prop⟩, fun u => congrArg Subtype.val (hH0 u),
      fun u => (congrArg Subtype.val (hH1 u)).trans (hk _ _),
      fun t => (congrArg Subtype.val (hHx t)).trans (hM _ _ _ _).symm,
      fun t => (congrArg Subtype.val (hHy t)).trans (hM _ _ _ _).symm⟩

end StatementNotions.OpenModuli
