import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.Basic
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LabellingOps

/-!
# Labels of boundary points pulled back along a peripheral path structure

A correspondence of the classes of paths between boundary points gives an isomorphism of the
fundamental groups, and carries a labelling of a set in the second space to one of the boundary
points over it in the first.

## Main definitions

* `Canon.BoundaryPathIso.groupEquiv`
* `Canon.BoundaryPathIso.pullLabels`
-/

noncomputable section

open Set Topology
open Path.Homotopic (Quotient)

namespace Canon

namespace BoundaryPathIso

variable {A M A' M' V : Type*} [TopologicalSpace A] [TopologicalSpace M] [TopologicalSpace A']
  [TopologicalSpace M'] {i : C(A, M)} {i' : C(A', M')} {b : C(A, A')}

/-- The isomorphism of fundamental groups at a boundary point given by the correspondence. -/
def groupEquiv (Θ : BoundaryPathIso i i' b) (a : A) :
    FundamentalGroup M (i a) ≃* FundamentalGroup M' (i' (b a)) where
  toEquiv := Θ.toEquiv a a
  map_mul' g h := Θ.map_trans a a a h.toPath g.toPath

/-- The labels of a set in the second space, pulled back to the boundary points over it. -/
def pullLabels (Θ : BoundaryPathIso i i' b) (hi : IsEmbedding i) (a₀ : A)
    {act : FundamentalGroup M' (i' (b a₀)) → V → V} {W' : Set M'} (L' : Labelling act W') :
    Labelling (fun g v => act (Θ.groupEquiv a₀ g) v) (i '' {a | i' (b a) ∈ W'}) where
  toFun _ hx p := L'.toFun _ hx.choose_spec.1
    (Θ.toEquiv a₀ hx.choose (p.cast rfl hx.choose_spec.2))
  map_loop x hx g p := by
    obtain ⟨ha, hax⟩ := hx.choose_spec
    generalize hx.choose = a at ha hax
    subst hax
    simp only [Path.Homotopic.Quotient.cast_rfl_rfl]
    rw [Θ.map_trans, map_inv (Θ.groupEquiv a₀)]
    exact L'.map_loop _ _ (Θ.groupEquiv a₀ g) _
  map_path x y hx hy p η hη := by
    obtain ⟨ha, hax⟩ := hx.choose_spec
    obtain ⟨hc, hcy⟩ := hy.choose_spec
    generalize hx.choose = a at ha hax
    generalize hy.choose = c at hc hcy
    subst hax hcy
    choose f hf hfe using hη
    have hfc : Continuous f :=
      hi.continuous_iff.2 (η.continuous.congr fun t => (hfe t).symm)
    let η₀ : Path a c := ⟨⟨f, hfc⟩, hi.injective ((hfe 0).trans η.source),
      hi.injective ((hfe 1).trans η.target)⟩
    have hη₀ : (Path.Homotopic.Quotient.mk η₀).map i = Path.Homotopic.Quotient.mk η := by
      rw [← Path.Homotopic.Quotient.mk_map]
      exact congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hfe))
    simp only [Path.Homotopic.Quotient.cast_rfl_rfl]
    rw [← hη₀, Θ.map_trans, Θ.map_boundary, ← Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.Quotient.mk_map]
    exact L'.map_path _ _ ha hc _ _ hf

/-- A pulled back label is the label of the corresponding class. -/
theorem pullLabels_apply (Θ : BoundaryPathIso i i' b) (hi : IsEmbedding i) (a₀ : A)
    {act : FundamentalGroup M' (i' (b a₀)) → V → V} {W' : Set M'} (L' : Labelling act W') {a : A}
    (ha : i' (b a) ∈ W') (p : Quotient (i a₀) (i a)) :
    (Θ.pullLabels hi a₀ L').toFun (i a) (mem_image_of_mem i ha) p =
      L'.toFun (i' (b a)) ha (Θ.toEquiv a₀ a p) := by
  have key : ∀ c (hc : i' (b c) ∈ W') (hca : i c = i a),
      L'.toFun (i' (b c)) hc (Θ.toEquiv a₀ c (p.cast rfl hca)) =
        L'.toFun (i' (b a)) ha (Θ.toEquiv a₀ a p) := fun c hc hca => by
    obtain rfl := hi.injective hca
    simp
  have hx : i a ∈ i '' {a | i' (b a) ∈ W'} := ⟨a, ha, rfl⟩
  exact key _ hx.choose_spec.1 hx.choose_spec.2

end BoundaryPathIso

end Canon

end
