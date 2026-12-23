import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.Existence
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.IntervalBundle
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.TwistedBundle.Tight

/-!
# Twisted interval bundles

A connected compact oriented side in which spheres bound balls is an interval bundle over a
surface when its edge is connected, π₁-injective, no sphere, and has group of index two.

## Main results

* `Canon.Chartwise.IsCompactSide.isIntervalBundleOverSurface`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon.Chartwise

variable {P : Type} [TopologicalSpace P] [T2Space P] [SigmaCompactSpace P]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P] {h : P → ℝ}

/-- A connected compact oriented side in which spheres bound balls, with connected π₁-injective
edge of index two on fundamental groups that is no sphere, is an interval bundle over a surface. -/
theorem IsCompactSide.isIntervalBundleOverSurface (o : ManifoldOrientation (𝓡 3) P)
    (hh : IsCompactSide h) (hb : SpheresBoundBalls {x | 0 < h x})
    [ConnectedSpace {x // 0 ≤ h x}] [ConnectedSpace {z // h z = 0}]
    (hns : ∀ x, h x = 0 →
      IsEmpty (connectedComponentIn {y | h y = 0} x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hinj : IsPi1Injective {x : {x // 0 ≤ h x} | h x = 0})
    (hidx : ∀ a, (FundamentalGroup.map (edgeIncl h) a).range.index = 2) :
    IsIntervalBundleOverSurface {x // 0 ≤ h x} := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) P
  obtain ⟨⟨a, ha⟩⟩ := (inferInstance : Nonempty {z // h z = 0})
  obtain ⟨cs, hM, -, hbd, -⟩ := hh.exists_sideManifold
  have : CompactSpace {x // 0 ≤ h x} := isCompact_iff_compactSpace.1 hh.isCompact
  have : SecondCountableTopology {x // 0 ≤ h x} := IsEmbedding.subtypeVal.secondCountableTopology
  have hW : IsTopologicalManifoldWithBoundary 3 {x // 0 ≤ h x} :=
    isTopologicalManifoldWithBoundary_of_chartedSpace
  obtain ⟨K, hK, hKt⟩ := hh.exists_carving o
    (isConnected_iff_connectedSpace.2 ‹ConnectedSpace {x // 0 ≤ h x}›)
    (isConnected_iff_connectedSpace.2 ‹ConnectedSpace {z // h z = 0}›) hb hns hinj ⟨a, ha⟩ (hidx _)
  let r : {z // h z = 0} ≃ₜ manifoldBoundary 3 {x // 0 ≤ h x} :=
    { toFun := fun z => ⟨edgeIncl h z, hbd.ge z.2⟩
      invFun := fun q => ⟨q.1.1, hbd.le q.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have : PreconnectedSpace (manifoldBoundary 3 {x // 0 ≤ h x}) := by
    have := r.surjective.connectedSpace r.continuous
    infer_instance
  have hidx' : ∀ q : manifoldBoundary 3 {x // 0 ≤ h x}, (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ :
        C(manifoldBoundary 3 {x // 0 ≤ h x}, {x // 0 ≤ h x})) q).range.index = 2 := fun q => by
    obtain ⟨z, rfl⟩ := r.surjective q
    refine Eq.trans (congrArg Subgroup.index ?_) (hidx z)
    ext g
    constructor
    · rintro ⟨γ, rfl⟩
      obtain ⟨γ, rfl⟩ := (bijective_fundamentalGroup_map_homeomorph r z).2 γ
      refine ⟨γ, ?_⟩
      induction γ using Path.Homotopic.Quotient.ind with | mk l => rfl
    · rintro ⟨γ, rfl⟩
      refine ⟨FundamentalGroup.map
        (r : C({z // h z = 0}, manifoldBoundary 3 {x // 0 ≤ h x})) z γ, ?_⟩
      induction γ using Path.Homotopic.Quotient.ind with | mk l => rfl
  obtain ⟨K', hK'⟩ := hK.exists_isTight hW (hbd ▸ hinj) hidx' hKt
  exact hK'.isIntervalBundleOverSurface hW
    (hh.isOrientableManifold (isOrientableManifold_of_manifoldOrientation o))
    ⟨⟨a, ha.ge⟩, hbd.ge ha⟩

end Canon.Chartwise

end
