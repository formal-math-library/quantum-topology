/-
Tests for dual surfaces and the Thurston norm through Poincaré–Lefschetz duality.
-/
import Canon.Lemmas.ComparisonTheorems.ThurstonNorm.DualSurface
import Canon.Lemmas.ComparisonTheorems.ThurstonNorm.FibreDual
import Canon.Lemmas.ComparisonTheorems.ThurstonNorm.FundamentalClassUnique
import Canon.Lemmas.ComparisonTheorems.ThurstonNorm.KleinBottle
import Canon.Lemmas.ComparisonTheorems.ThurstonNorm.LefschetzDualSmooth
import Canon.Lemmas.ComparisonTheorems.ThurstonNorm.OfHasChiMinus
import Canon.Lemmas.ComparisonTheorems.ThurstonNorm.OrientationSign
import Canon.Lemmas.ComparisonTheorems.ThurstonNorm.ProperFibre
import Canon.Lemmas.ComparisonTheorems.ThurstonNorm.TorusCap
import Canon.Lemmas.Checks.SurfaceCurves.ChiMinus
import Canon.Lemmas.FurtherTheorems.DualSurface.ProjectionClass
import Canon.Lemmas.FurtherTheorems.DualSurface.Uniqueness
import Canon.Lemmas.TopManifold.Double
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Lemmas.TopManifold.Obstructions
import Canon.Manifold3.Models.CircleProduct
import Canon.Manifold3.ThurstonNormOfHom.Sanity
import Canon.Manifold3.ThurstonSeminorm.LefschetzDual
import Canon.Manifold3.ThurstonSeminorm.LefschetzDual.Witnesses.ClosedSurface
import Canon.Manifold3.ThurstonSeminorm.RelativeCapProduct.Sanity
import Canon.FurtherTheorems.DualSurface
import Canon.Surface.Basic.Sanity
import Canon.TopManifold.RelativeFundamentalClass.Sanity

/-!
# Tests for dual surfaces and the Thurston norm

## `ComparisonTheorems.ThurstonNorm.IsPoincareLefschetzDual`

* On a compact manifold every class has exactly one dual.  The dual is additive in the class, and
  that of the unit class is the fundamental class.
* Reversing the orientation changes the sign of the dual: the classes `γ ∩ [M, ∂M]` for either
  fundamental class of a connected manifold are the dual and its negative.
* For classes of degree one of a smooth 3-manifold it is, with real coefficients, the dual
  `Manifold3.IsRealLefschetzDual`, and it determines the class.
* The three-torus: the dual of the winding number of a coordinate is the torus of the two others,
  with one of its orientations and not with the other; it is not dual to `0`.
* On a half-space, which is not compact, nothing is dual to anything.

## `ComparisonTheorems.ThurstonNorm.IsHomologicalDualSurface`

* The slice `{p} × Σ_g` of `S¹ × Σ_g` is dual to the class of the projection to the circle and to
  its negative, and to no other class.  So is the meridian disc of the solid torus.  `n` parallel
  slices are dual to `n` times the class.
* The empty surface is dual to `0` alone.  A point, which is no surface, and the boundary of the
  3-manifold, which is not properly embedded, are dual to nothing.
* The same surfaces are dual to `φ` and to `-φ`, and for every orientation of the 3-manifold.
* On a smooth manifold the dual surfaces are the fibres `Manifold3.IsDualSurface` of circle maps.

## `ComparisonTheorems.ThurstonNorm.homologicalNorm`

* On a smooth manifold it is at most `Manifold3.thurstonNormOfHom`, the norm by fibres of circle
  maps, and equal to it when there is no boundary.
* The class of the projection of `S¹ × Σ_g` to the circle has norm `2 g - 2` and `n` times this
  class has norm `n (2 g - 2)`; that of the solid torus has norm `0`, and so has the class `0`.
* The norm does not depend on the orientation of the 3-manifold.
* When there is a dual surface, the minimum is attained.  On the half-space, which is not compact,
  there is none, and the value is `⊤`.

## `ComparisonTheorems.ThurstonNorm.IsFibreDualSurface`

* Such a surface is properly embedded, and dual to `φ` and `-φ` alike; a connected one is dual to no
  other class.  The empty one is dual to the trivial class alone.
* In a 3-manifold without boundary they are the surfaces `FurtherTheorems.DualSurface.IsProperDual`,
  and the norm `Manifold3.thurstonNormOfHom` is their least complexity.
* Examples are the slices of `S¹ × F`, among them closed surfaces of every genus and a meridian disc
  of the solid torus.
* A Klein bottle, a plane and a point are no such surfaces, although they are fibres of maps to the
  circle.
-/

namespace ComparisonTheorems.ThurstonNorm.LefschetzDualSanity

open AlgebraicTopology Manifold3 RelativeCapProductSanity Set TopManifold
open scoped Manifold ContDiff

/-! ### The dual of a class -/

section General

variable {M : Type} [TopologicalSpace M] {n : ℕ} {μ ν : ROrientation ℤ n ↥(manifoldBoundary n M)ᶜ}

/-- Value.  The dual of the unit class is the fundamental class. -/
theorem isPoincareLefschetzDual_one_iff (h1 : (fun _ => (1 : ℤ)) ∈ singularCocyclesB ℤ M ℤ 0)
    {y : relativeHomology ℤ (univ : Set M) (manifoldBoundary n M) (subset_univ _) n} :
    IsPoincareLefschetzDual (p := n) (q := 0) μ (Submodule.Quotient.mk ⟨fun _ => 1, h1⟩) y ↔
      IsRelativeFundamentalClass μ y :=
  ⟨fun ⟨_, hw, h⟩ => (isRelativeCapProduct_one_iff h1).1 h ▸ hw,
    fun h => ⟨y, h, (isRelativeCapProduct_one_iff h1).2 rfl⟩⟩

/-- A compact manifold of positive dimension has exactly one fundamental class. -/
theorem existsUnique_isRelativeFundamentalClass [CompactSpace M] [NeZero n]
    (hM : IsTopologicalManifold n M) (μ : ROrientation ℤ n ↥(manifoldBoundary n M)ᶜ) :
    ∃! w, IsRelativeFundamentalClass μ w := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  obtain ⟨w, hw⟩ := exists_isRelativeFundamentalClass hM μ
  exact ⟨w, hw, fun _ h => eq_of_isRelativeFundamentalClass hM h hw⟩

/-- The fundamental classes of a compact connected manifold for two orientations are equal or
opposite. -/
theorem isRelativeFundamentalClass_eq_or_eq_neg [CompactSpace M] [ConnectedSpace M] [NeZero n]
    (hM : IsTopologicalManifold n M)
    {w v : relativeHomology ℤ (univ : Set M) (manifoldBoundary n M) (subset_univ _) n}
    (hw : IsRelativeFundamentalClass μ w) (hv : IsRelativeFundamentalClass ν v) :
    v = w ∨ v = -w := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  exact eq_or_eq_neg_of_isRelativeFundamentalClass hM hw hv

end General

section Dual

variable {M : Type} [TopologicalSpace M] {p q : ℕ}
  {μ : ROrientation ℤ (p + q) ↥(manifoldBoundary (p + q) M)ᶜ} {γ γ' : singularCohomologyB ℤ M ℤ q}
  {y y' : relativeHomology ℤ (univ : Set M) (manifoldBoundary (p + q) M) (subset_univ _) p}

/-- Property.  The dual of `-γ` is minus the dual of `γ`. -/
theorem isPoincareLefschetzDual_neg (h : IsPoincareLefschetzDual μ γ y) :
    IsPoincareLefschetzDual μ (-γ) (-y) := by
  obtain ⟨w, hw, α, c, rfl, hc, rfl, rfl⟩ := h
  refine ⟨_, hw, -α, c, rfl, hc, rfl, ?_⟩
  rw [Submodule.coe_neg, capChain_neg_left,
    relChainClass_neg (boundary_capChain_mem (mem_singularCocycles.1 α.2) hc)]

/-- Property.  Reversing the orientation changes the sign of the dual. -/
theorem isPoincareLefschetzDual_neg_orientation
    {μ' : ROrientation ℤ (p + q) ↥(manifoldBoundary (p + q) M)ᶜ}
    (hμ' : ∀ x, (μ'.toFun x).val = -(μ.toFun x).val) (h : IsPoincareLefschetzDual μ γ y) :
    IsPoincareLefschetzDual μ' γ (-y) := by
  obtain ⟨w, hw, α, c, rfl, hc, rfl, rfl⟩ := h
  refine ⟨_, isRelativeFundamentalClass_neg hμ' hw, α, -c, rfl, ?_, relChainClass_neg hc, ?_⟩
  · rw [map_neg]
    exact neg_mem hc
  · rw [map_neg, relChainClass_neg (boundary_capChain_mem (mem_singularCocycles.1 α.2) hc)]

variable [CompactSpace M] [NeZero (p + q)] (hM : IsTopologicalManifold (p + q) M)

include hM

/-- Property.  On a compact manifold every class has exactly one dual. -/
theorem existsUnique_isPoincareLefschetzDual
    (μ : ROrientation ℤ (p + q) ↥(manifoldBoundary (p + q) M)ᶜ) (γ : singularCohomologyB ℤ M ℤ q) :
    ∃! y, IsPoincareLefschetzDual (p := p) μ γ y := by
  obtain ⟨w, hw, hw'⟩ := existsUnique_isRelativeFundamentalClass hM μ
  obtain ⟨y, hy, hy'⟩ := existsUnique_isRelativeCapProduct γ w
  exact ⟨y, ⟨w, hw, hy⟩, fun z ⟨v, hv, hz⟩ => hy' z (hw' v hv ▸ hz)⟩

/-- Property.  The dual of a sum is the sum of the duals. -/
theorem isPoincareLefschetzDual_add (h : IsPoincareLefschetzDual μ γ y)
    (h' : IsPoincareLefschetzDual μ γ' y') : IsPoincareLefschetzDual μ (γ + γ') (y + y') := by
  obtain ⟨w, hw, h⟩ := h
  obtain ⟨w', hw', h'⟩ := h'
  obtain rfl := (existsUnique_isRelativeFundamentalClass hM μ).unique hw hw'
  exact ⟨w, hw, isRelativeCapProduct_add_left h h'⟩

/-- Link with the relation up to sign.  A class is `γ ∩ [M, ∂M]` for one of the two fundamental
classes of a connected manifold exactly when it or its negative is dual to `γ` for a given
orientation. -/
theorem exists_isPoincareLefschetzDual_iff_or [ConnectedSpace M]
    (μ : ROrientation ℤ (p + q) ↥(manifoldBoundary (p + q) M)ᶜ) :
    (∃ μ', IsPoincareLefschetzDual μ' γ y) ↔
      IsPoincareLefschetzDual μ γ y ∨ IsPoincareLefschetzDual μ γ (-y) := by
  obtain ⟨ν, hν⟩ := exists_rOrientation_neg μ
  constructor
  · rintro ⟨μ', w', hw', h⟩
    obtain ⟨w, hw, -⟩ := existsUnique_isRelativeFundamentalClass hM μ
    rcases isRelativeFundamentalClass_eq_or_eq_neg hM hw hw' with rfl | rfl
    · exact Or.inl ⟨_, hw, h⟩
    · exact Or.inr (isPoincareLefschetzDual_neg_orientation (μ := ν)
        (fun x => by rw [hν, neg_neg]) ⟨_, isRelativeFundamentalClass_neg hν hw, h⟩)
  · rintro (h | h)
    · exact ⟨μ, h⟩
    · exact ⟨ν, neg_neg y ▸ isPoincareLefschetzDual_neg_orientation hν h⟩

end Dual

section Smooth

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [CompactSpace N] [ConnectedSpace N] [IsManifold (𝓡∂ 3) ∞ N]

/-- Link.  On a smooth 3-manifold the dual of an integral class of degree one is, with real
coefficients, the dual `Manifold3.IsRealLefschetzDual` of its real class, for an orientation of the
tangent spaces that depends on `μ` alone. -/
theorem exists_orientation_isRealLefschetzDual (μ : ROrientation ℤ 3 ↥(boundary 3 N)ᶜ)
    (h : MapsTo (ContinuousMap.id N) (boundary 3 N) ((𝓡∂ 3).boundary N)) :
    ∃ o : Manifold.Orientation (𝓡∂ 3) N, ∀ (x₀ : N) (φ : IntegralFirstCohomology N x₀)
      (α : singularCocyclesB ℤ N ℤ 1)
      (y : relativeHomology ℤ (univ : Set N) (boundary 3 N) (subset_univ _) 2),
      HasLoopValues α φ →
      IsPoincareLefschetzDual (p := 2) (q := 1) μ (Submodule.Quotient.mk α) y →
      IsRealLefschetzDual o (realClass φ)
        (relativeHomology.changeCoeff (Int.castRingHom ℝ) univ ((𝓡∂ 3).boundary N) (subset_univ _) 2
          ((relativeHomology.map ℤ (ContinuousMap.id N) (subset_univ _) (subset_univ _)
            (mapsTo_univ _ _) h 2).hom y)) := by
  obtain ⟨o, ho⟩ := exists_orientation_isFundamentalCycle_iff μ
  refine ⟨o, fun x₀ φ α y hα hy => ?_⟩
  obtain ⟨c, α, hc, hα, hφ, rfl⟩ := exists_isPoincareLefschetzDual_iff.1 ⟨α, hα, hy⟩
  refine Checks.HomologicalDual.IsIntegralLefschetzDual.isRealLefschetzDual
    ⟨c, α, (ho c).2 hc, hα, hφ, ?_⟩
  rw [map_relChainClass (n := 2) (ContinuousMap.id N) h
    (singularChainBoundary_frontCapChain_mem (n := 1) hα hc.1)]
  exact congrArg _ (Finsupp.mapDomain_id).symm

/-- Property.  On a smooth 3-manifold the dual determines a class of degree one. -/
theorem isPoincareLefschetzDual_injective {μ : ROrientation ℤ 3 ↥(boundary 3 N)ᶜ}
    {γ γ' : singularCohomologyB ℤ N ℤ 1}
    {y : relativeHomology ℤ (univ : Set N) (boundary 3 N) (subset_univ _) 2}
    (h : IsPoincareLefschetzDual (p := 2) (q := 1) μ γ y)
    (h' : IsPoincareLefschetzDual (p := 2) (q := 1) μ γ' y) : γ = γ' := by
  obtain ⟨o, ho⟩ := exists_orientation_isRealLefschetzDual μ boundary_eq_modelBoundary.subset
  obtain ⟨x₀⟩ := (inferInstance : Nonempty N)
  have hM : IsTopologicalManifold 3 N := isTopologicalManifold_of_compactSpace fun x =>
    ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  have := hM.pathConnectedSpace
  have key : ∀ α : singularCocyclesB ℤ N ℤ 1, ∃ φ : IntegralFirstCohomology N x₀,
      HasLoopValues α φ := fun α => ⟨AddMonoidHom.toMultiplicativeRight
    (singularCohomologyOneEquivHom ℤ N ℤ x₀ (Submodule.Quotient.mk α)),
    fun c => (singularCohomologyOneEquivHom_mk x₀ α c).symm⟩
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ γ
  obtain ⟨α', rfl⟩ := Submodule.Quotient.mk_surjective _ γ'
  obtain ⟨φ, hφ⟩ := key α
  obtain ⟨ψ, hψ⟩ := key α'
  obtain rfl := Checks.HomologicalDual.eq_of_isRealLefschetzDual (ho x₀ φ α y hφ h)
    (ho x₀ ψ α' y hψ h')
  exact hφ.mk_eq_mk hψ

end Smooth

/-- Non-example.  On a half-space, which is not compact, nothing is dual to anything. -/
theorem not_isPoincareLefschetzDual_halfSpace {p q : ℕ} [NeZero (p + q)]
    (μ : ROrientation ℤ (p + q) ↥(manifoldBoundary (p + q) (EuclideanHalfSpace (p + q)))ᶜ)
    (γ : singularCohomologyB ℤ (EuclideanHalfSpace (p + q)) ℤ q)
    (y : relativeHomology ℤ (univ : Set (EuclideanHalfSpace (p + q)))
      (manifoldBoundary (p + q) (EuclideanHalfSpace (p + q))) (subset_univ _) p) :
    ¬ IsPoincareLefschetzDual μ γ y :=
  fun ⟨w, hw, _⟩ => not_isRelativeFundamentalClass_halfSpace μ w hw

section Torus

open Manifold.FlatTorus FurtherTheorems.ThreeTorus
open Manifold (FlatTorus)

/-- Value.  On the three-torus with the orientation of the cube, the dual of the winding number of
the coordinate `i` is the torus of the coordinates `i + 1` and `i + 2`, oriented in this order. -/
theorem isPoincareLefschetzDual_windingClass : ∀ (i : Fin 3)
    (μ : ROrientation ℤ 3 ↥(boundary 3 (FlatTorus 3))ᶜ), IsRelativeFundamentalClass (n := 3) μ
        (relChainClass (boundary 3 (FlatTorus 3)) 3 (cubeCycle 3)) →
      IsPoincareLefschetzDual (p := 2) (q := 1) μ (windingClass i)
        (relChainClass (boundary 3 (FlatTorus 3)) 2 (coordTorusChain i)) :=
  fun i _ hμ => ⟨_, hμ, winding i, cubeCycle 3, rfl,
    mem_singularChainsIn_boundary_flatTorus (singularChainBoundary_cubeCycle 2), rfl,
    congrArg (relChainClass _ 2) (capChain_winding i)⟩

/-- Non-examples.  On the three-torus with the orientation of the cube, the coordinate torus with
the other orientation is not dual to the winding number, nor is `0`. -/
theorem not_isPoincareLefschetzDual_windingClass : ∀ (i : Fin 3)
    (μ : ROrientation ℤ 3 ↥(boundary 3 (FlatTorus 3))ᶜ), IsRelativeFundamentalClass (n := 3) μ
        (relChainClass (boundary 3 (FlatTorus 3)) 3 (cubeCycle 3)) →
      ¬ IsPoincareLefschetzDual (p := 2) (q := 1) μ (windingClass i)
          (-relChainClass (boundary 3 (FlatTorus 3)) 2 (coordTorusChain i)) ∧
        ¬ IsPoincareLefschetzDual (p := 2) (q := 1) μ (windingClass i) 0 := by
  intro i μ hμ
  have hM : IsTopologicalManifold 3 (FlatTorus 3) :=
    IsTopologicalManifold.of_chartedSpace_euclideanSpace
  have h : ∀ y : relativeHomology ℤ univ (boundary 3 (FlatTorus 3)) (subset_univ _) 2,
      IsPoincareLefschetzDual (p := 2) (q := 1) μ (windingClass i) y →
        relChainClass (boundary 3 (FlatTorus 3)) 2 (coordTorusChain i) = y := fun y hy =>
    (existsUnique_isPoincareLefschetzDual (p := 2) (q := 1) hM μ _).unique
      (isPoincareLefschetzDual_windingClass i μ hμ) hy
  exact ⟨fun h1 => relChainClass_coordTorusChain_ne_neg i (h _ h1), fun h1 =>
    relChainClass_coordTorusChain_ne_neg i
      ((h 0 h1).trans (neg_zero.symm.trans (congrArg Neg.neg (h 0 h1).symm)))⟩

end Torus

end ComparisonTheorems.ThurstonNorm.LefschetzDualSanity

namespace ComparisonTheorems.ThurstonNorm.DualSurfaceSanity

open AlgebraicTopology LefschetzDualSanity Manifold3 Set TopManifold
open scoped Manifold ContDiff

/-! ### Surfaces dual to a class -/

section General

variable {M : Type} [TopologicalSpace M] {μ : ROrientation ℤ 3 ↥(boundary 3 M)ᶜ} {x₀ : M}
  {φ : IntegralFirstCohomology M x₀} {S : Set M}

/-- Property.  A dual surface is properly embedded: its boundary is its part in the boundary of the
3-manifold. -/
theorem boundary_eq_of_isHomologicalDualSurface (h : IsHomologicalDualSurface μ φ S) :
    boundary 2 ↥S = Subtype.val ⁻¹' boundary 3 M :=
  h.2.1.boundary_subtype

/-- Non-example.  A point carries the zero class but is no surface, so it is dual to no class. -/
theorem not_isHomologicalDualSurface_singleton (x : M) : ¬ IsHomologicalDualSurface μ φ {x} :=
  fun h => not_isProperSubmanifold_singleton two_pos x h.2.1

/-- Non-example.  The boundary of a 3-manifold is a surface with the class `0` modulo the boundary,
but it is not properly embedded, so it is dual to no class. -/
theorem not_isHomologicalDualSurface_boundary (hM : IsTopologicalManifold 3 M)
    (hb : (boundary 3 M).Nonempty) : ¬ IsHomologicalDualSurface μ φ (boundary 3 M) := fun h => by
  have hS := isTopologicalManifold_of_isProperSubmanifold hM h.2.1
  have h1 := dense_compl_boundary_of_forall_exists_chart fun x => hS.exists_halfSpace_chart x
  have := hb.to_subtype
  obtain ⟨x, hx⟩ := h1.nonempty
  rw [boundary_eq_of_isHomologicalDualSurface h] at hx
  exact hx x.2

/-- Property.  A surface dual to `φ` is dual to `-φ`. -/
theorem isHomologicalDualSurface_inv (h : IsHomologicalDualSurface μ φ S) :
    IsHomologicalDualSurface μ φ⁻¹ S := by
  obtain ⟨hSc, hSp, hS, ν, ζ, α, hζ, hα, h⟩ := h
  obtain ⟨ν', hν'⟩ := exists_rOrientation_neg ν
  refine ⟨hSc, hSp, hS, ν', -ζ, -α, isRelativeFundamentalClass_neg hν' hζ,
    fun γ => congrArg Neg.neg (hα γ), ?_⟩
  rw [map_neg]
  exact isPoincareLefschetzDual_neg (p := 2) (q := 1) h

/-- Property.  In a connected 3-manifold the surfaces dual to `φ` do not depend on the orientation
of the 3-manifold. -/
theorem isHomologicalDualSurface_of_orientation [CompactSpace M] [ConnectedSpace M]
    (hM : IsTopologicalManifold 3 M) (μ' : ROrientation ℤ 3 ↥(boundary 3 M)ᶜ)
    (h : IsHomologicalDualSurface μ φ S) : IsHomologicalDualSurface μ' φ S := by
  obtain ⟨hSc, hSp, hS, ν, ζ, α, hζ, hα, h⟩ := h
  rcases (exists_isPoincareLefschetzDual_iff_or (p := 2) (q := 1) hM μ').1 ⟨μ, h⟩ with h | h
  · exact ⟨hSc, hSp, hS, ν, ζ, α, hζ, hα, h⟩
  · obtain ⟨ν', hν'⟩ := exists_rOrientation_neg ν
    exact ⟨hSc, hSp, hS, ν', -ζ, α, isRelativeFundamentalClass_neg hν' hζ, hα, by rwa [map_neg]⟩

end General

section Smooth

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [CompactSpace N] [ConnectedSpace N] [IsManifold (𝓡∂ 3) ∞ N]
  {μ : ROrientation ℤ 3 ↥(boundary 3 N)ᶜ} {x₀ : N} {φ ψ : IntegralFirstCohomology N x₀} {S : Set N}

/-- Link with `Manifold3.IsDualSurface`.  In a compact connected smooth 3-manifold a surface of
finite complexity is dual to `φ` exactly when it is a fibre of a map to the circle that induces `φ`
and is a product near the fibre. -/
theorem isHomologicalDualSurface_iff_isDualSurface {c : ℕ} (hc : Surface.HasChiMinus S c) :
    IsHomologicalDualSurface μ φ S ↔ IsDualSurface φ S := by
  obtain ⟨o, ho⟩ := exists_orientation_isHomologicalDualSurface_iff μ
  exact (ho x₀ φ S).trans (Checks.HomologicalDual.isDualSurface_iff_isHomologicalDual o hc).symm

/-- Value.  The empty surface is dual to the class `0` alone. -/
theorem isHomologicalDualSurface_empty_iff : IsHomologicalDualSurface μ φ ∅ ↔ φ = 1 :=
  (isHomologicalDualSurface_iff_isDualSurface
    (Surface.ChiMinusSanity.hasChiMinus_empty_set N)).trans isDualSurface_empty_iff

/-- Property.  A connected surface is dual to one class only, up to sign. -/
theorem eq_or_eq_inv_of_isHomologicalDualSurface [ConnectedSpace ↥S]
    (h : IsHomologicalDualSurface μ φ S) (h' : IsHomologicalDualSurface μ ψ S) :
    ψ = φ ∨ ψ = φ⁻¹ := by
  have hM : IsTopologicalManifold 3 N := isTopologicalManifold_of_compactSpace fun x =>
    ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  have key {φ ψ : IntegralFirstCohomology N x₀} {α β : singularCocyclesB ℤ N ℤ 1}
      (hα : HasLoopValues α φ) (hβ : HasLoopValues β ψ)
      (h : (Submodule.Quotient.mk β : singularCohomologyB ℤ N ℤ 1) = Submodule.Quotient.mk α) :
      ψ = φ := MonoidHom.ext fun γ => by
    obtain ⟨γ⟩ := γ
    exact Multiplicative.toAdd.injective
      ((hβ γ).symm.trans ((apply_ofPath_eq_of_mk_eq h γ).trans (hα γ)))
  obtain ⟨hSc, hSp, hS, ν, ζ, α, hζ, hα, h⟩ := h
  obtain ⟨-, -, _, ν', ζ', β, hζ', hβ, h'⟩ := h'
  have := isCompact_iff_compactSpace.1 hSc
  have hS' := isTopologicalManifold_of_isProperSubmanifold hM hSp
  have h1 : ζ' = ζ ∨ ζ' = -ζ := eq_or_eq_neg_of_isRelativeFundamentalClass (n := 1) hS' hζ hζ'
  rcases h1 with rfl | rfl
  · exact Or.inl (key hα hβ (isPoincareLefschetzDual_injective h' h))
  · rw [map_neg] at h'
    exact Or.inr (key (α := -α) (fun γ => congrArg Neg.neg (hα γ)) hβ
      (isPoincareLefschetzDual_injective h' (isPoincareLefschetzDual_neg (p := 2) (q := 1) h)))

end Smooth

section Products

/-- The slices of the product of the circle and a compact connected surface are dual to the class of
the projection to the circle and to its negative, and to no other class. -/
theorem isHomologicalDualSurface_slice_iff_of_hasChiMinus {D : Type} [TopologicalSpace D]
    [T2Space D] [PathConnectedSpace D]
    (hD : ∃ _ : ChartedSpace (EuclideanHalfSpace 3) (Circle × D),
      IsManifold (𝓡∂ 3) ∞ (Circle × D)) {c : ℕ} (hc : Surface.HasChiMinus D c)
    (μ : ROrientation ℤ 3 ↥(boundary 3 (Circle × D))ᶜ) (x₀ : Circle × D) (p : Circle)
    (φ : IntegralFirstCohomology (Circle × D) x₀) :
    IsHomologicalDualSurface μ φ {q | q.1 = p} ↔
      φ = projectionClass x₀ ∨ φ = (projectionClass x₀)⁻¹ := by
  obtain ⟨_, _⟩ := hD
  have := hc.compactSpace
  let e := ThurstonNormOfHomSanity.sliceHomeomorph D p
  have : ConnectedSpace ↥{q : Circle × D | q.1 = p} := e.surjective.connectedSpace e.continuous
  have h : IsHomologicalDualSurface μ (projectionClass x₀) {q | q.1 = p} :=
    (isHomologicalDualSurface_iff_isDualSurface
      (Surface.ChiMinusSanity.hasChiMinus_of_homeomorph e hc)).2
      (ThurstonNormOfHomSanity.isDualSurface_slice _ x₀ p)
  refine ⟨eq_or_eq_inv_of_isHomologicalDualSurface h, ?_⟩
  rintro (rfl | rfl)
  · exact h
  · exact isHomologicalDualSurface_inv h

/-- Example.  In the solid torus `S¹ × D²` the meridian disc `{p} × D²` is dual to the class of the
projection to the circle and to its negative, and to no other class. -/
theorem isHomologicalDualSurface_meridianDisc_iff
    (μ : ROrientation ℤ 3 ↥(boundary 3 (Circle × Manifold.ClosedBall 2))ᶜ)
    (x₀ : Circle × Manifold.ClosedBall 2) (p : Circle)
    (φ : IntegralFirstCohomology (Circle × Manifold.ClosedBall 2) x₀) :
    IsHomologicalDualSurface μ φ {q | q.1 = p} ↔
      φ = projectionClass x₀ ∨ φ = (projectionClass x₀)⁻¹ := by
  have h : Surface.IsOfType (Manifold.ClosedBall 2) 0 1 0 :=
    Surface.BasicSanity.isOfType_closedDisc
  exact isHomologicalDualSurface_slice_iff_of_hasChiMinus (exists_smoothStructure_circle_prod _)
    (Surface.ChiMinusSanity.hasChiMinus_of_isOfType h) μ x₀ p φ

/-- The closed surface of genus `g` is path connected. -/
theorem pathConnectedSpace_standard (g : ℕ) : PathConnectedSpace (Surface.standard g) :=
  isPathConnected_iff_pathConnectedSpace.1 (Surface.StandardModel.isPathConnected_carrier g)

/-- Example.  In the product of the circle and the closed surface of genus `g` the slice
`{p} × Σ_g` is dual to the class of the projection to the circle and to its negative.  It is dual to
no other class, and in particular not to `0`, since it does not separate. -/
theorem isHomologicalDualSurface_slice_iff (g : ℕ)
    (μ : ROrientation ℤ 3 ↥(boundary 3 (Circle × Surface.standard g))ᶜ)
    (x₀ : Circle × Surface.standard g) (p : Circle)
    (φ : IntegralFirstCohomology (Circle × Surface.standard g) x₀) :
    IsHomologicalDualSurface μ φ {q | q.1 = p} ↔
      φ = projectionClass x₀ ∨ φ = (projectionClass x₀)⁻¹ := by
  have := pathConnectedSpace_standard g
  exact isHomologicalDualSurface_slice_iff_of_hasChiMinus
    (exists_smoothStructure_circle_prod_standard g)
    (Surface.ChiMinusSanity.hasChiMinus_standard g) μ x₀ p φ

/-- Example.  The `n` parallel slices over the `n`-th roots of unity are dual to `n` times the class
of the projection. -/
theorem isHomologicalDualSurface_parallel (g : ℕ)
    (μ : ROrientation ℤ 3 ↥(boundary 3 (Circle × Surface.standard g))ᶜ)
    (x₀ : Circle × Surface.standard g) {n : ℕ} (hn : 0 < n) :
    IsHomologicalDualSurface μ (projectionClass x₀ ^ n) {q | q.1 ^ n = 1} := by
  have := pathConnectedSpace_standard g
  have hc := Surface.ChiMinusSanity.hasChiMinus_standard g
  have := hc.compactSpace
  obtain ⟨_, _⟩ := exists_smoothStructure_circle_prod_standard g
  obtain ⟨e₀, he₀⟩ := Circle.exists_trivialization_zpow (n := n) (by exact_mod_cast hn.ne') 1
  obtain ⟨e₁, he₁⟩ := e₀.exists_comp_fst (X := Surface.standard g)
  have h1 : (1 : Circle) ∈ e₁.baseSet := he₁ ▸ he₀
  obtain ⟨e, he⟩ := e₁.exists_preimage_singleton h1
  let f : C(Circle × Surface.standard g, Circle) := (Circle.zpowMap n).comp ContinuousMap.fst
  have hf : f ⁻¹' {1} = {q | q.1 ^ n = 1} := Set.ext fun q => by
    show q.1 ^ (n : ℤ) = 1 ↔ q.1 ^ n = 1
    rw [zpow_natCast]
  have := Circle.finite_zpow_preimage hn 1
  have hchi := Surface.ChiMinusSanity.hasChiMinus_of_homeomorph
    (e₁.preimageSingletonHomeomorph h1).symm (Surface.ChiMinusSanity.hasChiMinus_prod_of_finite
      (D := ↥((fun z : Circle => z ^ (n : ℤ)) ⁻¹' {1})) hc)
  rw [← hf]
  refine (isHomologicalDualSurface_iff_isDualSurface hchi).2
    (ThurstonNormOfHomSanity.isDualSurface_of_trivialization f 1 e (he ▸ h1) fun γ => ?_)
  rw [Circle.windingNumber_eq_fundamentalGroupEquiv, FundamentalGroup.map_comp_apply]
  refine (Circle.fundamentalGroupEquiv_map_zpow n _ _).trans ?_
  rw [← Circle.windingNumber_eq_fundamentalGroupEquiv, zpow_natCast]
  rfl

end Products

end ComparisonTheorems.ThurstonNorm.DualSurfaceSanity

namespace ComparisonTheorems.ThurstonNorm.HomologicalNormSanity

open AlgebraicTopology DualSurfaceSanity Manifold3 Set TopManifold
open scoped Manifold ContDiff

/-! ### The norm -/

/-- Property.  When there is a dual surface, the minimum is attained. -/
theorem exists_eq_homologicalNorm {M : Type} [TopologicalSpace M] {x₀ : M}
    {μ : ROrientation ℤ 3 ↥(boundary 3 M)ᶜ} {φ : IntegralFirstCohomology M x₀}
    (h : homologicalNorm μ φ ≠ ⊤) : ∃ S : Set M,
      IsHomologicalDualSurface μ φ S ∧ homologicalNorm μ φ = negEulerCharacteristic ↥S := by
  have hne : {n : ℕ∞ | ∃ S : Set M,
      IsHomologicalDualSurface μ φ S ∧ n = negEulerCharacteristic ↥S}.Nonempty := by
    by_contra hn
    exact h (iInf_eq_top.2 fun S => iInf_eq_top.2 fun hS => (hn ⟨_, S, hS, rfl⟩).elim)
  obtain ⟨S, hS, hn⟩ := csInf_mem hne
  refine ⟨S, hS, le_antisymm (iInf_le_of_le S (iInf_le _ hS)) (hn ▸ ?_)⟩
  exact le_iInf fun S' => le_iInf fun hS' => sInf_le ⟨S', hS', rfl⟩

/-- Property.  The norm does not depend on the orientation of the 3-manifold. -/
theorem homologicalNorm_eq_of_orientation {M : Type} [TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] (hM : IsTopologicalManifold 3 M) {x₀ : M}
    (μ μ' : ROrientation ℤ 3 ↥(boundary 3 M)ᶜ) (φ : IntegralFirstCohomology M x₀) :
    homologicalNorm μ φ = homologicalNorm μ' φ := by
  have key (μ μ' : ROrientation ℤ 3 ↥(boundary 3 M)ᶜ) :
      homologicalNorm μ φ ≤ homologicalNorm μ' φ :=
    le_iInf fun S => le_iInf fun h =>
      iInf_le_of_le S (iInf_le _ (isHomologicalDualSurface_of_orientation hM μ h))
  exact (key μ μ').antisymm (key μ' μ)

section Smooth

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanHalfSpace 3) N]
  [CompactSpace N] [ConnectedSpace N] [IsManifold (𝓡∂ 3) ∞ N]
  (μ : ROrientation ℤ 3 ↥(boundary 3 N)ᶜ) {x₀ : N} (φ : IntegralFirstCohomology N x₀)

/-- Link.  The norm is at most `Manifold3.thurstonNormOfHom`, the one by fibres of circle maps. -/
theorem homologicalNorm_le_thurstonNormOfHom : homologicalNorm μ φ ≤ thurstonNormOfHom φ := by
  refine le_iInf fun S => le_iInf fun c => le_iInf fun hS => le_iInf fun hc => ?_
  have h := (isHomologicalDualSurface_iff_isDualSurface (μ := μ) hc).2 hS
  have h' : c = negEulerCharacteristic ↥S := by
    refine Nat.cast_injective (R := ℤ) ((Checks.HasChiMinus.eq_sum_components hc).trans ?_)
    exact ((finsum_congr fun K => Int.toNat_eq_max _).symm.trans
      ((Nat.castAddMonoidHom ℤ).map_finsum_of_injective Nat.cast_injective _).symm)
  rw [h']
  exact iInf_le_of_le S (iInf_le _ h)

/-- Link.  On a manifold without boundary the two norms are equal. -/
theorem homologicalNorm_eq_thurstonNormOfHom (hb : boundary 3 N = ∅) :
    homologicalNorm μ φ = thurstonNormOfHom φ := by
  refine (homologicalNorm_le_thurstonNormOfHom μ φ).antisymm
    (le_iInf fun S => le_iInf fun h => ?_)
  have hM : IsTopologicalManifold 3 N := isTopologicalManifold_of_compactSpace fun x =>
    ⟨chartAt (EuclideanHalfSpace 3) x, mem_chart_source _ x⟩
  obtain ⟨hSc, -, -, ν, -⟩ := id h
  have := isCompact_iff_compactSpace.1 hSc
  have hS : boundary 2 ↥S = ∅ := by
    rw [boundary_eq_of_isHomologicalDualSurface h, hb, preimage_empty]
  have hc := hasChiMinus_of_boundary_eq_empty
    (isTopologicalManifold_of_isProperSubmanifold hM h.2.1) hS ν
  exact ThurstonNormOfHomSanity.thurstonNormOfHom_le
    ((isHomologicalDualSurface_iff_isDualSurface hc).1 h) hc

/-- Value.  The class `0` has norm `0`. -/
theorem homologicalNorm_one : homologicalNorm μ (1 : IntegralFirstCohomology N x₀) = 0 :=
  nonpos_iff_eq_zero.1 ((homologicalNorm_le_thurstonNormOfHom μ _).trans
    (ThurstonNormOfHomSanity.thurstonNormOfHom_one N x₀).le)

end Smooth

section Products

/-- Value.  On the solid torus `S¹ × D²` the class of the projection to the circle has norm `0`. -/
theorem homologicalNorm_solidTorus (x₀ : Circle × Manifold.ClosedBall 2)
    (μ : ROrientation ℤ 3 ↥(boundary 3 (Circle × Manifold.ClosedBall 2))ᶜ) :
    homologicalNorm μ (projectionClass x₀) = 0 := by
  obtain ⟨_, _⟩ := exists_smoothStructure_circle_prod (Manifold.ClosedBall 2)
  refine nonpos_iff_eq_zero.1 ((homologicalNorm_le_thurstonNormOfHom μ _).trans ?_)
  exact_mod_cast ThurstonNormOfHomSanity.thurstonNormOfHom_fst_le _ x₀
    (Surface.ChiMinusSanity.hasChiMinus_of_isOfType Surface.BasicSanity.isOfType_closedDisc)

/-- On the product of the circle and a closed surface the norm is the one by fibres of circle maps.
-/
theorem homologicalNorm_eq_thurstonNormOfHom_circle_prod_standard (g : ℕ)
    (x₀ : Circle × Surface.standard g)
    (μ : ROrientation ℤ 3 ↥(boundary 3 (Circle × Surface.standard g))ᶜ)
    (φ : IntegralFirstCohomology (Circle × Surface.standard g) x₀) :
    homologicalNorm μ φ = thurstonNormOfHom φ := by
  have := pathConnectedSpace_standard g
  have := (Surface.ChiMinusSanity.hasChiMinus_standard g).compactSpace
  obtain ⟨_, _⟩ := exists_smoothStructure_circle_prod_standard g
  refine homologicalNorm_eq_thurstonNormOfHom μ φ ?_
  have h : boundary 3 (CircleProd (Manifold.OverHalfSpace 2 (Surface.standard g))) = ∅ := by
    rw [boundary_eq_modelBoundary, CircleProd.boundary_eq,
      ModelWithCorners.Boundaryless.boundary_eq_empty]
    rfl
  exact h

/-- Value.  On the product of the circle and the closed surface of genus `g` the class of the
projection to the circle has norm `2 g - 2`. -/
theorem homologicalNorm_circle_prod_standard (g : ℕ) (x₀ : Circle × Surface.standard g)
    (μ : ROrientation ℤ 3 ↥(boundary 3 (Circle × Surface.standard g))ᶜ) :
    homologicalNorm μ (projectionClass x₀) = ((2 * g - 2 : ℕ) : ℕ∞) :=
  (homologicalNorm_eq_thurstonNormOfHom_circle_prod_standard g x₀ μ _).trans
    (ThurstonNormOfHomSanity.thurstonNormOfHom_circle_prod_standard g x₀)

/-- Value.  There the `n`-th multiple of the class has norm `n (2 g - 2)`. -/
theorem homologicalNorm_circle_prod_standard_pow (g n : ℕ) (x₀ : Circle × Surface.standard g)
    (μ : ROrientation ℤ 3 ↥(boundary 3 (Circle × Surface.standard g))ᶜ) :
    homologicalNorm μ (projectionClass x₀ ^ n) = ((n * (2 * g - 2) : ℕ) : ℕ∞) :=
  (homologicalNorm_eq_thurstonNormOfHom_circle_prod_standard g x₀ μ _).trans
    (ThurstonNormOfHomSanity.thurstonNormOfHom_circle_prod_standard_pow g n x₀)

end Products

/-- Degenerate case.  On the half-space, which is not compact, no surface is dual to a class, and
the value is `⊤`. -/
theorem homologicalNorm_halfSpace (μ : ROrientation ℤ 3 ↥(boundary 3 (EuclideanHalfSpace 3))ᶜ)
    {x₀ : EuclideanHalfSpace 3} (φ : IntegralFirstCohomology (EuclideanHalfSpace 3) x₀) :
    homologicalNorm μ φ = ⊤ := by
  refine iInf_eq_top.2 fun S => iInf_eq_top.2 fun h => ?_
  obtain ⟨-, -, _, _, ζ, α, -, -, h⟩ := h
  exact (LefschetzDualSanity.not_isPoincareLefschetzDual_halfSpace (p := 2) (q := 1) μ _ _ h).elim

end ComparisonTheorems.ThurstonNorm.HomologicalNormSanity

namespace ComparisonTheorems.ThurstonNorm.FibreDualSanity

open AlgebraicTopology Manifold3 FurtherTheorems.DualSurface Set TopManifold

/-! ### Fibres of maps to the circle -/

section Fibre

variable {M : Type*} [TopologicalSpace M] {x₀ : M} {φ : IntegralFirstCohomology M x₀} {S : Set M}

/-- **Property.**  A surface that is dual to `φ` as a fibre is properly embedded, as the source asks
of dual surfaces: it is locally flat with its boundary on the boundary of `M`. -/
theorem isProperSubmanifold_of_isFibreDualSurface (h : IsFibreDualSurface φ S) :
    IsProperSubmanifold 3 2 S :=
  isProperSubmanifold_of_isDualSurface h.2.2.2 h.2.1

/-- **Property.**  The boundary of a surface dual to `φ` as a fibre is its part on the boundary of
`M`. -/
theorem mem_boundary_iff_of_isFibreDualSurface (h : IsFibreDualSurface φ S) (x : S) :
    x ∈ boundary 2 S ↔ (x : M) ∈ boundary 3 M :=
  (isProperSubmanifold_of_isFibreDualSurface h).mem_boundary_subtype_iff x

/-- **Property.**  The surfaces dual to `φ` and to `-φ` are the same. -/
theorem isFibreDualSurface_inv_iff : IsFibreDualSurface φ⁻¹ S ↔ IsFibreDualSurface φ S :=
  and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ThurstonNormOfHomSanity.isDualSurface_inv_iff φ S

/-- **Property.**  A connected surface is dual to one class only, up to sign. -/
theorem eq_or_eq_inv_of_isFibreDualSurface {ψ : IntegralFirstCohomology M x₀} [ConnectedSpace S]
    (hφ : IsFibreDualSurface φ S) (hψ : IsFibreDualSurface ψ S) : ψ = φ ∨ ψ = φ⁻¹ := by
  have := hφ.2.1.locallyPathConnectedSpace
  exact eq_or_eq_inv_of_isDualSurface hφ.2.2.2 hψ.2.2.2

/-- **Value.**  The empty surface is dual to the trivial class and to no other. -/
theorem isFibreDualSurface_empty_iff : IsFibreDualSurface φ ∅ ↔ φ = 1 := by
  rw [← isDualSurface_empty_iff]
  refine ⟨fun h => h.2.2.2, fun h => ⟨inferInstance, isTopologicalManifold_iff.2
    ⟨inferInstance, inferInstance, fun x => x.2.elim⟩,
    ⟨⟨fun x => x.1.2.elim, fun x => x.1.2.elim⟩⟩, h⟩⟩

end Fibre

section Link

variable {M : Type} [TopologicalSpace M] [T2Space M] {x₀ : M} {φ : IntegralFirstCohomology M x₀}
  {S : Set M}

/-- **Link with `Surface.HasChiMinus`.**  The sets `S` over which `Manifold3.thurstonNormOfHom` is
minimised, the spaces with a complexity that are dual to `φ`, are surfaces dual to `φ` as fibres,
and their complexity is `χ₋(S)`. -/
theorem isFibreDualSurface_of_hasChiMinus {c : ℕ} (hS : Surface.HasChiMinus S c)
    (h : IsDualSurface φ S) : IsFibreDualSurface φ S ∧ c = negEulerCharacteristic S :=
  have h1 := of_hasChiMinus hS
  ⟨⟨h1.1, h1.2.1, h1.2.2.1, h⟩, h1.2.2.2⟩

/-- **Link with `FurtherTheorems.DualSurface.IsProperDual`.**  In a 3-manifold without boundary the
surfaces dual to `φ` as fibres are the properly embedded dual surfaces of the library. -/
theorem isFibreDualSurface_iff_isProperDual (hM : boundary 3 M = ∅) :
    IsFibreDualSurface φ S ↔ IsProperDual φ S := by
  refine ⟨fun h => ⟨?_, isProperSubmanifold_of_isFibreDualSurface h, h.2.2.2⟩,
    fun ⟨⟨_, hc⟩, _, h⟩ => (isFibreDualSurface_of_hasChiMinus hc h).1⟩
  obtain ⟨_, hS, ⟨ν⟩, -⟩ := id h
  refine ⟨_, hasChiMinus_of_boundary_eq_empty hS (eq_empty_of_forall_notMem fun x hx => ?_) ν⟩
  have hx' := (mem_boundary_iff_of_isFibreDualSurface h x).1 hx
  rw [hM] at hx'
  exact hx'

/-- **Link with `Manifold3.thurstonNormOfHom`.**  In a 3-manifold without boundary the norm of `φ`
is the least complexity of the surfaces dual to `φ` as fibres. -/
theorem thurstonNormOfHom_eq_iInf_isFibreDualSurface (hM : boundary 3 M = ∅) :
    thurstonNormOfHom φ =
      ⨅ (S : Set M) (_ : IsFibreDualSurface φ S), (negEulerCharacteristic ↥S : ℕ∞) := by
  refine le_antisymm (le_iInf fun S => le_iInf fun h => ?_)
    (le_iInf fun S => le_iInf fun c => le_iInf fun h => le_iInf fun hc => ?_)
  · obtain ⟨⟨c, hc⟩, -, hd⟩ := (isFibreDualSurface_iff_isProperDual hM).1 h
    rw [← (isFibreDualSurface_of_hasChiMinus hc hd).2]
    exact ThurstonNormOfHomSanity.thurstonNormOfHom_le hd hc
  · obtain ⟨h1, rfl⟩ := isFibreDualSurface_of_hasChiMinus hc h
    exact iInf_le_of_le S (iInf_le _ h1)

end Link

section Slices

variable {F : Type} [TopologicalSpace F] [T2Space F] {c : ℕ} (x₀ : Circle × F) (p : Circle)

/-- **Example.**  For a compact orientable surface `F` every slice `{p} × F` of `S¹ × F` is dual to
the class of the projection to the circle. -/
theorem isFibreDualSurface_slice (hF : Surface.HasChiMinus F c) : IsFibreDualSurface
    ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀))
    {q : Circle × F | q.1 = p} :=
  (isFibreDualSurface_of_hasChiMinus (Surface.ChiMinusSanity.hasChiMinus_of_homeomorph
    (ThurstonNormOfHomSanity.sliceHomeomorph F p) hF) (isDualSurface_fst x₀ p)).1

/-- **Value.**  If `F` is connected, the slice `{p} × F` is dual to the class of the projection and
to its negative, and to no other class. -/
theorem isFibreDualSurface_slice_iff [ConnectedSpace F] (hF : Surface.HasChiMinus F c)
    (φ : IntegralFirstCohomology (Circle × F) x₀) :
    IsFibreDualSurface φ {q : Circle × F | q.1 = p} ↔
      φ = (Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀) ∨
      φ = ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀))⁻¹ := by
  have := (ThurstonNormOfHomSanity.sliceHomeomorph F p).surjective.connectedSpace
    (ThurstonNormOfHomSanity.sliceHomeomorph F p).continuous
  refine ⟨eq_or_eq_inv_of_isFibreDualSurface (isFibreDualSurface_slice x₀ p hF), ?_⟩
  rintro (rfl | rfl)
  · exact isFibreDualSurface_slice x₀ p hF
  · exact isFibreDualSurface_inv_iff.2 (isFibreDualSurface_slice x₀ p hF)

end Slices

/-- **Example.**  A closed surface of genus `g` is dual to the class of the projection of
`S¹ × Σ_g`. -/
theorem isFibreDualSurface_standard (g : ℕ) (x₀ : Circle × Surface.standard g) (p : Circle) :
    IsFibreDualSurface
      ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀))
      {q : Circle × Surface.standard g | q.1 = p} :=
  isFibreDualSurface_slice x₀ p (Surface.ChiMinusSanity.hasChiMinus_standard g)

/-- **Example.**  A surface with boundary: a meridian disc of the solid torus `S¹ × D²` is dual to
the class that counts the turns around the core. -/
theorem isFibreDualSurface_meridianDisc (x₀ : Circle × ↥{z : ℂ | ‖z‖ ≤ 1}) (p : Circle) :
    IsFibreDualSurface
      ((Circle.windingNumber x₀.1).comp (FundamentalGroup.map ContinuousMap.fst x₀))
      {q : Circle × ↥{z : ℂ | ‖z‖ ≤ 1} | q.1 = p} :=
  isFibreDualSurface_slice x₀ p Surface.ChiMinusSanity.hasChiMinus_closedDisc

/-- **Non-example.**  In `S¹ × K` the Klein bottle `{p} × K` is dual to no class, although it is a
compact surface and a fibre of the projection to the circle: it is not orientable. -/
theorem not_isFibreDualSurface_kleinBottle (x₀ : Circle × Manifold.KleinBottle) (p : Circle)
    (φ : IntegralFirstCohomology (Circle × Manifold.KleinBottle) x₀) :
    ¬ IsFibreDualSurface φ {q : Circle × Manifold.KleinBottle | q.1 = p} := fun ⟨_, _, ⟨ν⟩, _⟩ =>
  (isEmpty_rOrientation_of_homeomorph (ThurstonNormOfHomSanity.sliceHomeomorph _ p)).false ν

/-- **Non-example.**  In `S¹ × ℝ²` the plane `{p} × ℝ²` is dual to no class, although it is an
orientable surface and a fibre of the projection to the circle: it is not compact. -/
theorem not_isFibreDualSurface_plane (x₀ : Circle × EuclideanSpace ℝ (Fin 2)) (p : Circle)
    (φ : IntegralFirstCohomology (Circle × EuclideanSpace ℝ (Fin 2)) x₀) :
    ¬ IsFibreDualSurface φ {q : Circle × EuclideanSpace ℝ (Fin 2) | q.1 = p} := fun ⟨_, _⟩ =>
  not_compactSpace_iff.2 inferInstance
    (ThurstonNormOfHomSanity.sliceHomeomorph (EuclideanSpace ℝ (Fin 2)) p).symm.compactSpace

/-- **Non-example.**  A point of the circle is dual to no class, although it is a fibre of the
identity: it is not a surface. -/
theorem not_isFibreDualSurface_singleton (x₀ p : Circle) (φ : IntegralFirstCohomology Circle x₀) :
    ¬ IsFibreDualSurface φ {p} := fun ⟨_, h, _⟩ =>
  absurd (h.dim_unique (isTopologicalManifold_zero_iff.2 ⟨inferInstance, inferInstance⟩))
    two_ne_zero

end ComparisonTheorems.ThurstonNorm.FibreDualSanity
