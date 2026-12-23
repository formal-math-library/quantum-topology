import Canon.Other.Proofs.Lemmas.Knot.SphereThree
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Pullback
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Manifold.Surgery.Gluing

/-!
# Graphs of a surgered manifold seen in space

A closed graph of the result of surgery that misses the new cores and the point at infinity is
carried by the exterior map from a graph of space off the link, unique up to being carried by the
identity.

## Main results

* `Canon.Link.IsSurgeryGluing.exists_isCarriedBy`
* `Canon.Link.IsSurgeryGluing.isCarriedBy_id`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.Link.IsSurgeryGluing

variable {κ : Type*} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {L : Link} {o : ManifoldOrientation (𝓡 3) M}
  {τ : Fin L.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin L.numComponents → ℝ × ℂ → M}

/-- Off the link the exterior map, read in space, is a local diffeomorphism. -/
lemma isLocalDiffeomorphAt_comp_toSphereThree (g : L.IsSurgeryGluing o τ ψ σ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ L.imageᶜ) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (ψ ∘ toSphereThree) x := by
  have hs : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ toSphereThree x :=
    isLocalDiffeomorphAt_of_injOn isOpen_univ contMDiff_toSphereThree.contMDiffOn
      toSphereThree_injective.injOn (fun y _ => (preservesOrientationAt_toSphereThree y).bijective)
      (mem_univ x)
  exact hs.comp (hg := g.exterior_localDiffeomorph _ fun ⟨y, hy, e⟩ =>
    hx (toSphereThree_injective e ▸ hy))

/-- Off the link the exterior map, read in space, is injective. -/
lemma injOn_comp_toSphereThree (g : L.IsSurgeryGluing o τ ψ σ) :
    InjOn (ψ ∘ toSphereThree) L.imageᶜ :=
  g.exterior_injective.comp toSphereThree_injective.injOn fun _ hx ⟨_, hy, e⟩ =>
    hx (toSphereThree_injective e ▸ hy)

/-- A closed graph that misses the new cores and the point at infinity comes from space. -/
theorem exists_isCarriedBy (g : L.IsSurgeryGluing o τ ψ σ)
    (T : EmbeddedRibbonGraph κ Coupon (𝓡 3) M) (hT : T.numEnds = 0)
    (hcore : ∀ i t, σ i (t, 0) ∉ T.image) (hpole : ψ SphereThree.northPole ∉ T.image) :
    ∃ G : ClosedEmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      Disjoint L.image G.1.image ∧
        EmbeddedRibbonGraph.IsCarriedBy (ψ ∘ toSphereThree) G.1 T := by
  obtain ⟨G, hn, hV, hc⟩ := EmbeddedRibbonGraph.exists_isCarriedBy_of_injOn
    L.isCompact_image.isClosed.isOpen_compl g.injOn_comp_toSphereThree
    (fun x hx => g.isLocalDiffeomorphAt_comp_toSphereThree hx) T fun y hy => by
      rcases g.cover y with ⟨q, hq, rfl⟩ | ⟨i, t, rfl⟩
      · have hn : q ≠ SphereThree.northPole := fun e => hpole (e ▸ hy)
        exact ⟨ofSphereThree q, fun h => hq ⟨_, h, toSphereThree_ofSphereThree hn⟩,
          congrArg ψ (toSphereThree_ofSphereThree hn)⟩
      · exact (hcore i t hy).elim
  exact ⟨⟨G, hn.trans hT⟩, disjoint_left.2 fun x hx hx' => hV hx' hx, hc⟩

/-- Graphs of space off the link that the exterior map carries to one graph are carried onto each
other by the identity. -/
theorem isCarriedBy_id (g : L.IsSurgeryGluing o τ ψ σ)
    {T : EmbeddedRibbonGraph κ Coupon (𝓡 3) M}
    {G₁ G₂ : EmbeddedRibbonGraph κ Coupon (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (h₁ : Disjoint L.image G₁.image) (h₂ : Disjoint L.image G₂.image)
    (c₁ : EmbeddedRibbonGraph.IsCarriedBy (ψ ∘ toSphereThree) G₁ T)
    (c₂ : EmbeddedRibbonGraph.IsCarriedBy (ψ ∘ toSphereThree) G₂ T) :
    EmbeddedRibbonGraph.IsCarriedBy id G₁ G₂ :=
  EmbeddedRibbonGraph.isCarriedBy_id_of_injOn L.isCompact_image.isClosed.isOpen_compl
    g.injOn_comp_toSphereThree (fun _ hx => g.isLocalDiffeomorphAt_comp_toSphereThree hx)
    (disjoint_right.1 h₁) (disjoint_right.1 h₂) c₁ c₂

end Canon.Link.IsSurgeryGluing

end
