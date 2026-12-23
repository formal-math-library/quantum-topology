/-
The vertices of a lifted triangulation are the boundary components of the universal cover.
-/
import Canon.Lemmas.Ptolemy.VertexStabilizer
import Canon.Ptolemy.ToManifold

/-!
# Decorations on the boundary components of the universal cover

Let a 3-manifold `M` with collapsed boundary components be triangulated so that the vertices are
exactly the collapsed components. The vertices of the lifted triangulation are the boundary
components of the universal cover, and a decoration of a representation `ρ` is a `ρ`-equivariant
map from these components to the cosets of `N`.

Route: a lifted cell has one ideal point at each of its corners, and every ideal point is the vertex
of each cell there.

## Main results

* `Ptolemy.DecoratedRepresentation.exists_equiv_boundaryComponents`: this description.
-/

noncomputable section

open Set Topology CuspChains TetrahedralGluing
open scoped Manifold

universe u v

namespace Ptolemy

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {τ : Type v} {g : TetrahedralGluing τ}

/-- **A decoration is an equivariant map from the boundary components of the universal cover to the
cosets of `N`.** Let the vertices of a triangulation of `M` with collapsed boundary components be
exactly the collapsed components. The vertices of the lifted triangulation correspond to the
boundary components of the universal cover, those over a vertex to the components over the same
component of the boundary, and the fundamental group acts alike on both. A map `D` from the
components to the cosets is a decoration of `ρ` if and only if `D (p • c) = ρ p • D c`. -/
theorem DecoratedRepresentation.exists_equiv_boundaryComponents (h : g.space ≃ₜ BoundaryCollapse M)
    (hv : h '' g.idealVertices = BoundaryCollapse.conePoints M) (x₀ : M) :
    ∃ e : LiftedVertex g (g.toManifold h hv) x₀ ≃ ConnectedComponents
        ↥((UniversalCover.proj : UniversalCover M x₀ → M) ⁻¹' (𝓡∂ 3).boundary M),
      (∀ t ξ i w, e (.mk t ξ i) = ConnectedComponents.mk w →
        h (g.vertex t i) = Quot.mk _ w.1.proj) ∧
      (∀ (p : FundamentalGroup M x₀) v, e (p • v) = p • e v) ∧
      ∀ (n : ℕ) (ρ : FundamentalGroup M x₀ →* Matrix.SpecialLinearGroup (Fin n) ℂ)
        (D : _ → Matrix.SpecialLinearGroup (Fin n) ℂ ⧸ unipotentSubgroup n),
        (∃! d : DecoratedRepresentation g (g.toManifold h hv) x₀ n,
          d.rep = ρ ∧ d.vertexCoset = D ∘ e) ↔
        ∀ (p : FundamentalGroup M x₀) c, D (p • c) = ρ p • D c := by
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  have := ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3) M
  obtain ⟨k, -⟩ := exists_collar_range_subset (M := M) isOpen_univ (subset_univ _)
  have hS := k.isCollarSystem (x₀ := x₀)
  obtain ⟨V, hVp, -, hV⟩ := LiftedVertex.exists_ballVertex (h := h) (hcone := hv.ge) hS
  have hc : ∀ t ξ i, ∃ c, g.coverCell h hv.ge hS t ξ (stdSimplex.vertex i) = .inr c ∧
      cuspCone c = h (g.vertex t i) := fun t ξ i => by
    have e := g.elim_coverCell h hv.ge hS t ξ (stdSimplex.vertex i)
    have hi : h (g.vertex t i) ∈ BoundaryCollapse.conePoints M :=
      hv.le (mem_image_of_mem h ⟨(t, i), rfl⟩)
    rcases hz : g.coverCell h hv.ge hS t ξ (stdSimplex.vertex i) with z | c
    · rw [hz] at e
      exact absurd (BoundaryCollapse.preimage_conePoints.subset (mem_of_eq_of_mem e hi :)) z.2
    · exact ⟨c, rfl, by rw [hz] at e; exact e⟩
  obtain ⟨f, hf⟩ : ∃ f : LiftedVertex g (g.complementMap h hv.ge) x₀ → CuspCover x₀ ⊕ Cusp x₀,
      ∀ t ξ i, f (.mk t ξ i) = g.coverCell h hv.ge hS t ξ (stdSimplex.vertex i) := by
    refine ⟨Quot.lift (fun x => g.coverCell h hv.ge hS x.1 x.2.1 (stdSimplex.vertex x.2.2)) ?_,
      fun _ _ _ => rfl⟩
    rintro ⟨t, ξ, i⟩ _ ⟨j, hj, rfl⟩
    refine (g.coverCell_acrossPoint h hv.ge hS (t, j) ξ (stdSimplex.vertex i)
      (Pi.single_eq_of_ne (M := fun _ : Fin 4 => ℝ) (Ne.symm hj) 1)).symm.trans
        (congrArg _ (Subtype.ext (funext fun c => ?_)))
    change Pi.single (M := fun _ : Fin 4 => ℝ) i 1 ((g.vertexMap (t, j)).symm c) =
      Pi.single (M := fun _ : Fin 4 => ℝ) (g.vertexMap (t, j) i) 1 c
    simp [Pi.single_apply, Equiv.symm_apply_eq]
  have hfV : ∀ c, f (V c) = .inr c := fun c => by
    obtain ⟨_, ⟨⟨t, i⟩, rfl⟩, hti⟩ := hv.ge (hS.cone_mem c)
    obtain ⟨c₁, h₁, h₂⟩ := hc t (.mk (PathConnectedSpace.somePath _ _)) i
    obtain ⟨p, rfl⟩ := exists_smul_cusp_eq (h₂.trans hti)
    have e := (g.coverCell_smul h hv.ge hS p t _ (stdSimplex.vertex i)).trans (congrArg _ h₁)
    rw [← hV _ _ _ _ e, hf]
    exact e
  have hb : Function.Bijective V := by
    refine ⟨fun c c' e => Sum.inr.inj ((hfV c).symm.trans ((congrArg f e).trans (hfV c'))), ?_⟩
    rintro ⟨t, ξ, i⟩
    obtain ⟨c, h₁, -⟩ := hc t ξ i
    exact ⟨c, (hV t ξ i c h₁).symm⟩
  let e := (Equiv.ofBijective V hb).symm
  have he : ∀ (p : FundamentalGroup M x₀) v, e (p • v) = p • e v := fun p v => by
    rw [Equiv.symm_apply_eq]
    exact (congrArg _ (Equiv.apply_symm_apply (Equiv.ofBijective V hb) v).symm).trans (hVp p _).symm
  refine ⟨e, fun t ξ i w hw => ?_, he, fun n ρ D => ⟨?_, fun hD => ?_⟩⟩
  · obtain ⟨c, h₁, h₂⟩ := hc t ξ i
    rw [← h₂, ← cuspCone_mk, ← hw]
    exact congrArg cuspCone ((Equiv.eq_symm_apply _).2 (hV t ξ i c h₁).symm)
  · rintro ⟨d, ⟨rfl, hd⟩, -⟩ p c
    obtain ⟨v, rfl⟩ := e.surjective c
    rw [← he]
    exact (congrFun hd _).symm.trans ((d.vertexCoset_smul p v).trans
      (congrArg _ (congrFun hd v)))
  · refine ⟨⟨ρ, fun t ξ i => D (e (.mk t ξ i)), fun q ξ i hi => ?_, fun p t ξ i => ?_⟩,
      ⟨rfl, ?_⟩, ?_⟩
    · exact congrArg (D ∘ e) (Quot.sound ⟨q.2, hi, rfl⟩).symm
    · exact (congrArg D (he p (.mk t ξ i))).trans (hD p _)
    · funext v
      obtain ⟨t, ξ, i⟩ := v
      rfl
    · rintro ⟨ρ', c, h₁, h₂⟩ ⟨rfl, hd⟩
      congr 1
      funext t ξ i
      exact congrFun hd (.mk t ξ i)

end Ptolemy
