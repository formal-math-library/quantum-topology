/-
Levels of a map to the circle that restricts to a coordinate of the boundary torus are
boundary-incompressible.
-/
import Canon.Manifold3.BoundaryIncompressible
import Canon.Manifold3.Incompressible
import Mathlib.Topology.Homotopy.Product
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Boundary-incompressible levels of maps to the circle

Let `Ψ` be a map of a space `M` to the circle, `B ⊆ M` a subset with a parametrisation by the
torus `S¹ × S¹` in which `Ψ` is the second coordinate, and `S` a subset of the level `Ψ = θ` that
contains that level of `B` and is injective on fundamental groups.  A path of `S` with end points
in `B` that is homotopic in `M` to a path `β` of `B` has constant value under `Ψ`, so the second
coordinate of `β` is null-homotopic with fixed end points, and `β` slides inside `B` to a path on
the level `θ`; by injectivity the two paths are homotopic in `S`.  For the fibre surface of a
fibred knot this is its boundary-incompressibility.

## Main results

* `Manifold3.IsPi1Injective.homotopic_of_map_homotopic`: paths of a π₁-injective subset that are
  homotopic in the ambient space are homotopic in the subset.
* `Manifold3.isBoundaryIncompressibleRel_of_circle_map`: the criterion.
-/

open Set unitInterval

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] {S B : Set M}

/-- Two paths of a π₁-injective subset with the same end points that are homotopic in the ambient
space, with fixed end points, are homotopic in the subset. -/
theorem IsPi1Injective.homotopic_of_map_homotopic (h : IsPi1Injective S) {x y : S}
    {p q : Path x y}
    (hpq : (p.map continuous_subtype_val).Homotopic (q.map continuous_subtype_val)) :
    p.Homotopic q := by
  have h1 : FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) x
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.trans q.symm))) =
      FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(S, M)) x
        (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl x))) := by
    refine Quotient.sound ?_
    change ((p.trans q.symm).map continuous_subtype_val).Homotopic
      ((Path.refl x).map continuous_subtype_val)
    rw [Path.map_trans, ← Path.map_symm]
    exact (hpq.hcomp (Path.Homotopic.refl _)).trans ⟨(Path.Homotopy.reflTransSymm _).symm⟩
  have h2 : (p.trans q.symm).Homotopic (Path.refl x) := Quotient.exact (h x h1)
  refine Path.Homotopic.trans ?_ ⟨Path.Homotopy.reflTrans q⟩
  refine Path.Homotopic.trans ?_ (h2.hcomp (Path.Homotopic.refl q))
  refine Path.Homotopic.trans ?_ (Path.Homotopic.symm ⟨Path.Homotopy.transAssoc p q.symm q⟩)
  refine Path.Homotopic.trans (Path.Homotopic.symm ⟨Path.Homotopy.transRefl p⟩) ?_
  exact (Path.Homotopic.refl p).hcomp ⟨Path.Homotopy.reflSymmTrans q⟩

/-- **Boundary-incompressible levels.**  Let `Ψ` be a map of `M` to the circle and `e` a
parametrisation of `B` by the torus in which `Ψ` is the second coordinate.  A π₁-injective
subset `S` of the level `Ψ = θ` that contains that level of `B` is incompressible relative to
`B`. -/
theorem isBoundaryIncompressibleRel_of_circle_map (Ψ : C(M, Circle)) (θ : Circle)
    (hS : ∀ x ∈ S, Ψ x = θ) (hinj : IsPi1Injective S) (e : Circle × Circle ≃ₜ B)
    (he : ∀ p, Ψ (e p : M) = p.2) (heS : ∀ a, (e (a, θ) : M) ∈ S) :
    IsBoundaryIncompressibleRel B S := by
  rintro x y α hx hy ⟨β, hβ, hαβ⟩
  have hmem : ∀ t, β t ∈ B := fun t => hβ (mem_range_self t)
  set a := (e.symm ⟨x, hx⟩).1 with ha
  set b := (e.symm ⟨y, hy⟩).1 with hb
  have hex : (e (a, θ) : M) = x := by
    have h1 : e.symm ⟨x, hx⟩ = (a, θ) := Prod.ext rfl (by
      rw [← he, e.apply_symm_apply]
      exact hS _ x.2)
    rw [← h1, e.apply_symm_apply]
  have hey : (e (b, θ) : M) = y := by
    have h1 : e.symm ⟨y, hy⟩ = (b, θ) := Prod.ext rfl (by
      rw [← he, e.apply_symm_apply]
      exact hS _ y.2)
    rw [← h1, e.apply_symm_apply]
  -- the two coordinates of the path in `B`
  let γ : C(I, Circle × Circle) := ⟨fun t => e.symm ⟨β t, hmem t⟩, by fun_prop⟩
  have hγ : ∀ t, (e (γ t) : M) = β t := fun t => by
    change (e (e.symm ⟨β t, hmem t⟩) : M) = β t
    rw [e.apply_symm_apply]
  have hγ₂ : ∀ t, (γ t).2 = Ψ (β t) := fun t => by rw [← he, hγ]
  let u : Path a b :=
    { toFun := fun t => (γ t).1
      continuous_toFun := by fun_prop
      source' := congrArg (fun z : B => (e.symm z).1) (Subtype.ext β.source)
      target' := congrArg (fun z : B => (e.symm z).1) (Subtype.ext β.target) }
  let v : Path θ θ :=
    { toFun := fun t => (γ t).2
      continuous_toFun := by fun_prop
      source' := by rw [hγ₂, β.source]; exact hS _ x.2
      target' := by rw [hγ₂, β.target]; exact hS _ y.2 }
  -- the second coordinate is null-homotopic
  have hv : v.Homotopic (Path.refl θ) := by
    have h := hαβ.map Ψ
    have e1 : ((α.map continuous_subtype_val).map Ψ.continuous).cast (hS _ x.2).symm
        (hS _ y.2).symm = Path.refl θ := by
      ext1
      funext t
      exact hS _ (α t).2
    have e2 : (β.map Ψ.continuous).cast (hS _ x.2).symm (hS _ y.2).symm = v := by
      ext1
      funext t
      exact (hγ₂ t).symm
    rw [← e1, ← e2]
    exact (h.pathCast (hS _ x.2).symm (hS _ y.2).symm).symm
  have hcont : Continuous fun p : Circle × Circle => (e p : M) := by fun_prop
  let β' : Path x y :=
    { toFun := fun t => ⟨e (u t, θ), heS _⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by simp only [u.source]; exact hex)
      target' := Subtype.ext (by simp only [u.target]; exact hey) }
  refine ⟨β', fun t => (e (u t, θ)).2, hinj.homotopic_of_map_homotopic ?_⟩
  refine hαβ.trans ?_
  have h2 : ((u.prod v).map hcont).Homotopic ((u.prod (Path.refl θ)).map hcont) :=
    Path.Homotopic.map ((Path.Homotopic.refl u).map2 Path.Homotopic.prodHomotopy hv) ⟨_, hcont⟩
  have e1 : ((u.prod v).map hcont).cast hex.symm hey.symm = β := by
    ext1
    funext t
    exact hγ t
  have e2 : ((u.prod (Path.refl θ)).map hcont).cast hex.symm hey.symm =
      β'.map continuous_subtype_val := by
    ext1
    funext t
    rfl
  rw [← e1, ← e2]
  exact h2.pathCast hex.symm hey.symm

end Manifold3
