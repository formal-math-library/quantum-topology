/-
The gluing data of an atoroidal tree of pieces have no closed chain of cylinders.
-/
import Canon.Lemmas.Kleinian.Gluing.Atoroidal
import Canon.Lemmas.Manifold3.Pattern.CuspParabolic
import Canon.Lemmas.Manifold3.Pattern.Step.Model

/-!
# Atoroidal gluing data

A loxodromic element of the group of the kept faces of a child is not cuspidal, so in an atoroidal
tree of pieces no free abelian subgroup of rank two of the reflection group of the parent contains
it, and edge groups have infinite index.  The tree model of the gluing data therefore gives the
hypotheses of gluing.

## Main results

* `Manifold3.Pattern.TreeOfPieces.Representatives.vertexHom_notMem_range`: loxodromic elements
  avoid free abelian subgroups of rank two.
* `Manifold3.Pattern.TreeOfPieces.Representatives.isAtoroidal_gluingData`: the hypotheses of
  gluing.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

open CoxeterExtension Function Hyperbolic Kleinian.Gluing

noncomputable section

namespace Manifold3.Pattern.TreeOfPieces.Representatives

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {σ : F → F → F → SignType} [MulAction G V] [MulAction G K] [MulAction G N]
  {𝒯 : TreeOfPieces G D σ V K N} (hD : IsInvariant G D)
  (R : ∀ x, Realisation (MulAction.stabilizer G x) (𝒯.childGraph x) (𝒯.childSign x))
  {I J : Type} (r : 𝒯.Representatives I J)
  (U : J → Set (OnePoint ℂ)) (f : J → OnePoint ℂ → OnePoint ℂ)

/-- **No torus through a loxodromic element.**  In an atoroidal tree of pieces no free abelian
subgroup of rank two of the reflection group of the parent contains a loxodromic element of the
group of a representative. -/
theorem vertexHom_notMem_range (hat : 𝒯.IsAtoroidal hD)
    (a : Multiplicative (ℤ × ℤ) →* Ext hD) (ha : Injective a) (i : I)
    (g : (r.gluingData R U f).G i)
    (hg : IsLoxodromic (g : UpperHalfSpace ≃ᵢ UpperHalfSpace)) :
    r.vertexHom hD R U f i g ∉ a.range := by
  obtain ⟨_, z, rfl⟩ := g
  rw [vertexHom, 𝒯.toParent_keptHom hD R _ z]
  exact IsAtoroidal.keptToParent_notMem_range 𝒯 hat ha (R (r.vert i)) hg

/-- **The gluing data of an atoroidal tree of pieces satisfy the hypotheses of gluing.** -/
theorem isAtoroidal_gluingData (hv : (r.gluingData R U f).IsValid) (hat : 𝒯.IsAtoroidal hD)
    (hU : ∀ j k (z : Ext (𝒯.isInvariant_keptGraph (r.vert (r.piece j)))),
      r.piece k = r.piece j →
        (𝒯.treeHom hD (𝒯.keptToParent hD _ z) (Development.cell 1 (r.edge k).2) =
            Development.cell 1 (r.edge j).2 ↔
          sphereMap (𝒯.keptHom R _ z) '' U k = U j))
    (hf : ∀ j (z : Ext (𝒯.isInvariant_keptGraph (r.vert (r.piece j))))
      (z' : Ext (𝒯.isInvariant_keptGraph (r.vert (r.piece (r.τ j))))),
      𝒯.treeHom hD (𝒯.keptToParent hD _ z) (Development.cell 1 (r.edge j).2) =
          Development.cell 1 (r.edge j).2 →
        𝒯.keptToParent hD _ z' =
          (incl hD (r.move j))⁻¹ * 𝒯.keptToParent hD _ z * incl hD (r.move j) →
        (r.gluingData R U f).Carries j (𝒯.keptHom R _ z) (𝒯.keptHom R _ z')) :
    (r.gluingData R U f).IsAtoroidal := by
  let := 𝒯.developmentAction hD
  obtain ⟨M, hM⟩ := r.exists_isTreeModel hD R U f hU hf hv
  exact hM.isAtoroidal hv (r.vertexHom_notMem_range hD R U f hat) fun j =>
    r.relIndex_stab_eq_zero hD R U f hU j (hat.relIndex_eq_zero _ (r.adj j))

end Manifold3.Pattern.TreeOfPieces.Representatives
