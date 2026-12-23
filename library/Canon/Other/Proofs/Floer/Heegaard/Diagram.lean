import Canon.Other.Proofs.Floer.Heegaard.Complex
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Finite
import Canon.Other.Proofs.Manifold.HeegaardSplitting
import Canon.Other.Proofs.Manifold.Surface

/-!
# Pointed Heegaard diagrams

A pointed Heegaard diagram is a transverse system of circles and base points on a closed oriented
surface. `PointedHeegaardDiagram.DefinesManifold` says that it defines a given 3-manifold.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Canon.Floer.Heegaard

/-- A pointed Heegaard diagram `(Σ, α, β, w)`: a closed oriented smooth surface `Σ` of genus `g`,
`k ≥ 1` base points off the curves, and two families of `g + k - 1` disjoint smooth circles, each
alpha circle transverse to each beta circle, such that every component of the complement of the
alpha circles contains exactly one base point, and so does every component of the complement of
the beta circles.


-/
structure PointedHeegaardDiagram where
  /-- The Heegaard surface. -/
  surface : Type
  [topologicalSpace : TopologicalSpace surface]
  [compactSpace : CompactSpace surface]
  [t2Space : T2Space surface]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 2)) surface]
  [isManifold : IsManifold (𝓡 2) ∞ surface]
  /-- The orientation of the surface. -/
  orientation : ManifoldOrientation (𝓡 2) surface
  /-- The genus. -/
  genus : ℕ
  /-- The number of base points. -/
  numBasepoints : ℕ
  isSurfaceOfGenus : IsSurfaceOfType genus 0 surface
  numBasepoints_pos : 0 < numBasepoints
  /-- The circles and base points. -/
  curves : CurveSystem surface (genus + numBasepoints - 1) numBasepoints
  alpha_circle : ∀ i, ∃ f : Circle → surface,
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = curves.alpha i
  beta_circle : ∀ i, ∃ f : Circle → surface,
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ f ∧ range f = curves.beta i
  alpha_disjoint : Pairwise (Disjoint on curves.alpha)
  beta_disjoint : Pairwise (Disjoint on curves.beta)
  isTransverse : curves.IsTransverse orientation
  base_mem_complement : ∀ i, curves.base i ∈ curves.complement
  existsUnique_base_alpha : ∀ z ∈ (curves.alphaUnion)ᶜ,
    ∃! i, curves.base i ∈ connectedComponentIn (curves.alphaUnion)ᶜ z
  existsUnique_base_beta : ∀ z ∈ (curves.betaUnion)ᶜ,
    ∃! i, curves.base i ∈ connectedComponentIn (curves.betaUnion)ᶜ z

attribute [local instance] PointedHeegaardDiagram.topologicalSpace
  PointedHeegaardDiagram.compactSpace PointedHeegaardDiagram.t2Space
  PointedHeegaardDiagram.chartedSpace PointedHeegaardDiagram.isManifold

/-- The curves `c i` bound a system of pairwise disjoint properly embedded discs with product
neighbourhoods in `U`, which cuts `U` into closed balls: `e i` restricted to the middle level is
the disc bounded by `c i`, and off the open neighbourhoods each component of `U` is a closed
ball. `F` is the boundary of `U`. -/
def BoundsDiscSystem {M : Type*} [TopologicalSpace M] {m : ℕ} (U F : Set M) (c : Fin m → Set M) :
    Prop :=
  ∃ e : Fin m → Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1 → M,
    (∀ i, Topology.IsEmbedding (e i) ∧ range (e i) ⊆ U ∧
      (∀ z, e i z ∈ F ↔ ‖(z.1 : EuclideanSpace ℝ (Fin 2))‖ = 1) ∧
      e i '' {z | ‖(z.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧ (z.2 : ℝ) = 0} = c i) ∧
    Pairwise (Disjoint on fun i => range (e i)) ∧
    ∀ z ∈ U \ ⋃ i, e i '' {w | |(w.2 : ℝ)| < 1},
      Nonempty (connectedComponentIn (U \ ⋃ i, e i '' {w | |(w.2 : ℝ)| < 1}) z ≃ₜ
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1)

namespace PointedHeegaardDiagram

variable (H : PointedHeegaardDiagram)

/-- `H` defines the unoriented 3-manifold `M`: its surface embeds in `M` as a Heegaard surface,
which cuts `M` into handlebodies `U` and `V` of genus `g` so that the alpha circles bound disjoint
discs in `U` and the beta circles in `V`, each family cutting its handlebody into balls.


-/
def DefinesManifold (M : Type*) [TopologicalSpace M] : Prop :=
  ∃ (ι : H.surface → M) (U V : Set M), Topology.IsEmbedding ι ∧
    IsHeegaardSplitting H.genus U V ∧ range ι = U ∩ V ∧
    BoundsDiscSystem U (U ∩ V) (fun i => ι '' H.curves.alpha i) ∧
    BoundsDiscSystem V (U ∩ V) (fun i => ι '' H.curves.beta i)

/-- The diagram is nice: every region without a base point is a bigon or a square.

-/
def IsNice : Prop := H.curves.IsNice H.orientation

/-- The diagram is admissible: it has no non-zero periodic domain with no negative coefficient.


-/
def IsAdmissible : Prop := H.curves.IsAdmissible H.orientation

theorem isCompact_alpha (i) : IsCompact (H.curves.alpha i) := by
  obtain ⟨f, hf, hr⟩ := H.alpha_circle i
  exact hr ▸ isCompact_range hf.isEmbedding.continuous

theorem isCompact_beta (i) : IsCompact (H.curves.beta i) := by
  obtain ⟨f, hf, hr⟩ := H.beta_circle i
  exact hr ▸ isCompact_range hf.isEmbedding.continuous

theorem finite_crossings : H.curves.crossings.Finite :=
  CurveSystem.finite_crossings H.isCompact_alpha H.isCompact_beta H.isTransverse

instance : Finite H.curves.Generator :=
  have := H.finite_crossings.to_subtype
  Finite.of_injective
    (fun x i => (⟨x.point i, by
      obtain ⟨σ, hσ⟩ := x.exists_perm
      exact ⟨mem_iUnion.2 ⟨i, (hσ i).1⟩, mem_iUnion.2 ⟨σ i, (hσ i).2⟩⟩⟩ : H.curves.crossings))
    fun x y h => CurveSystem.Generator.ext (funext fun i => congrArg Subtype.val (congrFun h i))

instance : Fintype H.curves.Generator := Fintype.ofFinite _

instance : Finite H.curves.Region :=
  CurveSystem.finite_region
    (fun i => by
      obtain ⟨f, hf, hr⟩ := H.alpha_circle i
      exact hr ▸ CurveSystem.isSliceCircle_range hf)
    (fun i => by
      obtain ⟨f, hf, hr⟩ := H.beta_circle i
      exact hr ▸ CurveSystem.isSliceCircle_range hf)
    H.isTransverse H.alpha_disjoint H.beta_disjoint

/-- The combinatorial `ĤF` of a nice admissible diagram: on the vector space over `ZMod 2` spanned
by the generators, the kernel modulo the image within it of the map `∂` that sends `x` to the sum
of the `y` counted with the number modulo two of empty embedded bigons and squares from `x` to
`y`. That `∂ ∘ ∂` is zero is not part of the definition.


-/
def combinatorialHFHat (_hnice : H.IsNice) (_hadm : H.IsAdmissible) : Type :=
  H.curves.polygonHomology H.orientation
deriving AddCommGroup, Module (ZMod 2)

end PointedHeegaardDiagram

end Canon.Floer.Heegaard

end
