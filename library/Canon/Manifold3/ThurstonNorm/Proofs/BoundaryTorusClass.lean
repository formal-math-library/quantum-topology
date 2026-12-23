/-
A boundary torus carries a class of the manifold.
-/
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Manifold3.BoundaryTori
import Canon.Manifold3.BoundaryTori
import Canon.Other.Proofs.Lemmas.Manifold.SufficientlyLarge.BoundaryCohomology

/-!
# A boundary torus carries a class of the manifold

Half lives, half dies, for a compact oriented 3-manifold whose boundary consists of tori: if
there are any, some integral class of the manifold does not vanish on the loops of one of them.

## Main results

* `Manifold3.BoundaryTori.exists_class_ne_one_on_torus`
-/

open Set Topology Metric
open scoped Manifold ContDiff

namespace Manifold3

/-- A torus is not a sphere: the sphere is simply connected. -/
theorem isEmpty_torus_homeomorph_sphere :
    IsEmpty (Circle × Circle ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  refine ⟨fun e => ?_⟩
  have := EuclideanSpace.simplyConnectedSpace_sphere (n := 2) (by norm_num)
  obtain ⟨γ, hγ⟩ := (Circle.fundamentalGroupEquiv 1).surjective (Multiplicative.ofAdd (1 : ℤ))
  obtain ⟨δ : FundamentalGroup (Circle × Circle) (1, 1), hδ⟩ :=
    FundamentalGroup.map_surjective_of_comp_eq_id
    (ContinuousMap.fst : C(Circle × Circle, Circle)) ⟨fun z => (z, 1), by fun_prop⟩
    (ContinuousMap.ext fun _ => rfl) 1 γ
  have h1 : δ = 1 := (FundamentalGroup.map_homeomorph_bijective e (1, 1)).1 (Subsingleton.elim _ _)
  subst h1
  replace hδ : (1 : FundamentalGroup Circle 1) = γ := (map_one _).symm.trans hδ
  rw [← hδ, map_one] at hγ
  exact one_ne_zero (congrArg Multiplicative.toAdd hγ).symm

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
  [ConnectedSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- **Half lives, half dies**, for tori: if the boundary of a compact oriented 3-manifold is a
nonempty union of tori, some integral class does not vanish on the loops of one of them. -/
theorem BoundaryTori.exists_class_ne_one_on_torus (o : Manifold.Orientation (𝓡∂ 3) M) {k : ℕ}
    (τ : BoundaryTori M k) (hk : k ≠ 0) :
    ∃ (i : Fin k) (ψ : FundamentalGroup M (τ.torus i (1, 1)) →* Multiplicative ℤ)
      (δ : FundamentalGroup (Circle × Circle) (1, 1)),
      ψ (FundamentalGroup.map ⟨τ.torus i, (τ.isEmbedding i).continuous⟩ (1, 1) δ) ≠ 1 := by
  classical
  have hor : Canon.IsOrientableManifold 3 M :=
    Bridge.isOrientableManifold_of_isOrientableB_halfSpace ⟨o⟩
  have hB : Canon.manifoldBoundary 3 M = ⋃ i, range (τ.torus i) := by
    rw [τ.iUnion_range, ← Canon.manifoldBoundary_eq_boundary]
  have hcl : ∀ i, IsClosed (range (τ.torus i)) := fun i =>
    isClosed_range_torus (τ.isEmbedding i).continuous
  have hcomp : ∀ x ∈ Canon.manifoldBoundary 3 M,
      ∃ i, connectedComponentIn (Canon.manifoldBoundary 3 M) x = range (τ.torus i) := fun x hx => by
    obtain ⟨i, hi⟩ := exists_subset_of_subset_iUnion_of_isClosed
      (isPreconnected_connectedComponentIn (F := Canon.manifoldBoundary 3 M))
      ⟨x, mem_connectedComponentIn hx⟩ hcl τ.disjoint
      ((connectedComponentIn_subset _ _).trans hB.subset)
    exact ⟨i, hi.antisymm ((isPreconnected_range_torus
      (τ.isEmbedding i).continuous).subset_connectedComponentIn (hi (mem_connectedComponentIn hx))
      (hB ▸ subset_iUnion (fun i => range (τ.torus i)) i))⟩
  obtain ⟨x, hx, χ, hχ⟩ := Canon.exists_firstCohomology_ne_zero_on_boundary hor
    (hB ▸ ⟨τ.torus ⟨0, Nat.pos_of_ne_zero hk⟩ (1, 1), mem_iUnion.2 ⟨_, mem_range_self _⟩⟩)
    fun x hx => by
      obtain ⟨i, hi⟩ := hcomp x hx
      exact ⟨fun e => isEmpty_torus_homeomorph_sphere.false
        (((τ.isEmbedding i).toHomeomorph.trans (Homeomorph.setCongr hi.symm)).trans e)⟩
  obtain ⟨i, hi⟩ := hcomp x hx
  have : LocallyPathConnectedSpace M := hor.1.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  -- the torus, as a map onto the component
  let T : C(Circle × Circle, ↥(connectedComponentIn (Canon.manifoldBoundary 3 M) x)) :=
    ((Homeomorph.setCongr hi.symm : C(_, _)).comp
      ((τ.isEmbedding i).toHomeomorph : C(Circle × Circle, range (τ.torus i))))
  let j : C(↥(connectedComponentIn (Canon.manifoldBoundary 3 M) x), M) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let τ' : C(Circle × Circle, M) := ⟨τ.torus i, (τ.isEmbedding i).continuous⟩
  let ψ : FundamentalGroup M (τ.torus i (1, 1)) →* Multiplicative ℤ :=
    MonoidHom.mk' (fun γ => Multiplicative.ofAdd (χ ((Canon.Hurewicz.toHomology _).hom
      (Canon.abelianizedClass γ)))) fun γ γ' => by
        rw [Canon.Hurewicz.abelianizedClass_mul, map_add]
        exact congrArg Multiplicative.ofAdd (χ.map_add _ _)
  refine ⟨i, ?_⟩
  by_contra! hall
  refine hχ (AddMonoidHom.ext fun v => ?_)
  -- every class of the component comes from a loop of the torus
  let K := ↥(connectedComponentIn (Canon.manifoldBoundary 3 M) x)
  have hKhom : K ≃ₜ Circle × Circle :=
    (Homeomorph.setCongr hi).trans (τ.isEmbedding i).toHomeomorph.symm
  have : PathConnectedSpace K := hKhom.symm.surjective.pathConnectedSpace hKhom.symm.continuous
  obtain ⟨c, rfl⟩ := (Canon.Hurewicz.hurewiczIso (T (1, 1))).toLinearEquiv.surjective v
  obtain ⟨γ, hγ⟩ := QuotientGroup.mk_surjective (Additive.toMul c)
  obtain rfl : Canon.abelianizedClass γ = c := congrArg Additive.ofMul hγ
  obtain ⟨δ, rfl⟩ := (FundamentalGroup.map_homeomorph_bijective
    ((τ.isEmbedding i).toHomeomorph.trans (Homeomorph.setCongr hi.symm)) (1, 1)).2 γ
  refine (congrArg χ (Canon.Hurewicz.toHomology_naturality (T (1, 1)) j _)).trans ?_
  have h := congrArg Multiplicative.toAdd (hall ψ δ)
  refine Eq.trans ?_ h
  show χ _ = χ _
  congr 2
  exact congrArg Canon.abelianizedClass
    ((FundamentalGroup.map_comp_apply j _ (1, 1) δ).symm.trans rfl)

end Manifold3
