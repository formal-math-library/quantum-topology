/-
The twisted Alexander modules of a manifold vanish in and above its dimension.
-/
import Canon.TwistedAlexander.Basic
import Canon.Lemmas.TwistedAlexander.Orbits
import Canon.Lemmas.TwistedAlexander.KernelCosets
import Canon.Lemmas.TwistedAlexander.CoveringShapiro
import Canon.Lemmas.Covering.KernelCover
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.Covering.SemilocallySimplyConnectedCorners
import Canon.Lemmas.Covering.IntegralCover
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.SingularHomology.NoncompactVanishing

/-!
# Twisted Alexander modules in and above the dimension of a manifold

Let `N` be a connected Hausdorff manifold of dimension `n ≥ 1`, with or without boundary and
compact or not: a space with charts in the closed half space of `ℝⁿ`.  Let `φ` be a non-trivial
homomorphism from the fundamental group `π` of `N` to the integers.  The twisted Alexander
modules `H_i(N; R[t^{±1}])` and `H_i(N; R[π/π̃][t^{±1}])`, for a normal subgroup `π̃` on which
`φ` is not trivial, are zero for all `i ≥ n`.

The proof goes through covering spaces.  The covering `E` of `N` that belongs to the kernel of
a homomorphism `α` from `π` to a group is again a connected Hausdorff manifold of dimension
`n`, and the twisted Alexander modules of `N` for `R[π/ker α]` are the untwisted ones of `E`
for the restriction of `φ` (`TwistedAlexanderB.exists_module_ofMulAction_ker_linearEquiv_trivial`).
For `α = φ` the covering is not compact and the restriction of `φ` is trivial, so that the
modules of `E` are its singular homology with coefficients in `R[t^{±1}]`, which vanishes in
degrees `i ≥ n`; and the untwisted complex of `N` is a retract of the complex for
`R[π/ker φ]`.

## Main results

* `TwistedAlexanderB.subsingleton_module_trivial_of_noncompactSpace`: the untwisted modules of
  a connected manifold that is not compact, for the trivial class, vanish in degrees `i ≥ n`.
* `TwistedAlexanderB.nonempty_module_ofMulAction_linearEquiv_trivial_of_isCoveringMap`: for a
  covering map `q : Y → X`, the twisted module of `X` for the cosets of the image of the
  fundamental group of `Y` is the untwisted module of `Y`.
* `TwistedAlexanderB.subsingleton_module_trivial_of_le`: the untwisted modules of a connected
  manifold for a non-trivial class vanish in degrees `i ≥ n`.
* `TwistedAlexanderB.subsingleton_module_ofMulAction_of_isCoveringMap`,
  `TwistedAlexanderB.subsingleton_module_ofMulAction_ker_of_le`: the same for the module of
  the cosets of the subgroup of a connected covering, and of the kernel of a homomorphism, on
  which the class is not trivial.
-/

open scoped LaurentPolynomial TensorProduct Manifold

open CategoryTheory Limits

/-- The total space of a covering map onto a space with charts in `H` has charts in `H`: every
point lies in the domain of a chart of the base composed with a local inverse of the covering
map. -/
theorem IsCoveringMap.exists_openPartialHomeomorph_mem_source {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} (H : Type*) [TopologicalSpace H] [ChartedSpace H X]
    (hp : IsCoveringMap p) (y : E) : ∃ Φ : OpenPartialHomeomorph E H, y ∈ Φ.source := by
  obtain ⟨e, hye, rfl⟩ := hp.isLocalHomeomorph y
  exact ⟨e.trans (chartAt H (e y)), ⟨hye, mem_chart_source H (e y)⟩⟩

namespace TwistedAlexanderB

variable {n : ℕ} [NeZero n] {R : Type} [CommRing R]

section Noncompact

variable {Y : Type} [TopologicalSpace Y]

/-- **A connected manifold that is not compact has no homology in and above its dimension.**
Let `Y` be a connected Hausdorff manifold of dimension `n ≥ 1`, with or without boundary, which
is not compact, and `ψ` the trivial homomorphism from its fundamental group to the integers.
The untwisted Alexander modules `H_i(Y; R[t^{±1}])` of `(Y, ψ)` are zero for all `i ≥ n`: they
are the singular homology groups of `Y` with coefficients in `R[t^{±1}]`. -/
theorem subsingleton_module_trivial_of_noncompactSpace [T2Space Y] [ConnectedSpace Y]
    [NoncompactSpace Y] [ChartedSpace (EuclideanHalfSpace n) Y] {y₀ : Y}
    (ψ : FundamentalGroup Y y₀ →* Multiplicative ℤ) (hψ : ∀ g, ψ g = 1) {i : ℕ} (hi : n ≤ i) :
    Subsingleton (TwistedAlexanderB.module ψ
      (Representation.trivial R (FundamentalGroup Y y₀) R) i) := by
  have : PathConnectedSpace Y := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ n) Y
  have hY : ∀ y : Y, ∃ (U : Set Y) (χ : U → EuclideanHalfSpace n),
      IsOpen U ∧ y ∈ U ∧ Topology.IsOpenEmbedding χ := fun y =>
    ⟨_, _, (chartAt (EuclideanHalfSpace n) y).open_source,
      mem_chart_source (EuclideanHalfSpace n) y,
      (chartAt (EuclideanHalfSpace n) y).isOpenEmbedding_restrict⟩
  have hA : ∀ (g : FundamentalGroup Y y₀) (x : R[T;T⁻¹] ⊗[R] R),
      coefficientRep ψ (Representation.trivial R (FundamentalGroup Y y₀) R) g x = x := by
    intro g x
    induction x using TensorProduct.induction_on with
    | zero => rw [map_zero]
    | add a b ha hb => rw [map_add, ha, hb]
    | tmul p r =>
      rw [coefficientRep_apply_tmul, Representation.trivial_apply, hψ g, toAdd_one,
        LaurentPolynomial.T_zero, one_mul]
  have e : (coefficientRep ψ (Representation.trivial R (FundamentalGroup Y y₀) R)).Equiv
      (Representation.trivial R[T;T⁻¹] (FundamentalGroup Y y₀) (R[T;T⁻¹] ⊗[R] R)) :=
    Representation.Equiv.mk (LinearEquiv.refl R[T;T⁻¹] (R[T;T⁻¹] ⊗[R] R))
      (fun g => LinearMap.ext fun x => hA g x)
  have h : Subsingleton (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} R[T;T⁻¹])
      i).obj (ModuleCat.of R[T;T⁻¹] (R[T;T⁻¹] ⊗[R] R))).obj (TopCat.of Y)) := by
    rcases hi.eq_or_lt with rfl | hlt
    · exact AlgebraicTopology.subsingleton_singularHomology_of_noncompactSpace R[T;T⁻¹] hY _
        (TensorProduct.AlgebraTensorModule.rid R R[T;T⁻¹] R[T;T⁻¹])
    · exact AlgebraicTopology.subsingleton_singularHomology_of_lt R[T;T⁻¹] hY hlt _
        (TensorProduct.AlgebraTensorModule.rid R R[T;T⁻¹] R[T;T⁻¹])
  exact ((e.coinvariantsTensorHomologyEquiv _ i).trans
    (AlgebraicTopology.trivialTwistedHomologyIso y₀ R[T;T⁻¹] (R[T;T⁻¹] ⊗[R] R)
      i).toLinearEquiv).toEquiv.subsingleton

end Noncompact

section Covering

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {q : Y → X}
  (cov : IsCoveringMap q) (y : Y) (φ : FundamentalGroup X (q y) →* Multiplicative ℤ)

/-- **The covering formula for the untwisted modules of the covering space.**  Let `q : Y → X`
be a covering map and `S` the image of the fundamental group of `Y` in that of `X`.  In every
degree, the twisted Alexander module of `X` for the representation on `R[π₁(X)/S]` is
isomorphic to the untwisted Alexander module of `Y` for the restriction of the class `φ`. -/
theorem nonempty_module_ofMulAction_linearEquiv_trivial_of_isCoveringMap
    (S : Subgroup (FundamentalGroup X (q y)))
    (hS : (FundamentalGroup.map ⟨q, cov.continuous⟩ y).range = S) (i : ℕ) :
    Nonempty (TwistedAlexanderB.module φ (Representation.ofMulAction R (FundamentalGroup X (q y))
        (FundamentalGroup X (q y) ⧸ S)) i ≃ₗ[R[T;T⁻¹]]
      TwistedAlexanderB.module (φ.comp (FundamentalGroup.map ⟨q, cov.continuous⟩ y))
        (Representation.trivial R (FundamentalGroup Y y) R) i) := by
  subst hS
  rw [MonoidHom.range_eq_map]
  have hf : ∀ (g : FundamentalGroup Y y)
      (v : MonoidAlgebra R (FundamentalGroup Y y ⧸ (⊤ : Subgroup (FundamentalGroup Y y)))),
      monoidAlgebraQuotientTopEquiv (FundamentalGroup Y y)
          (Representation.ofMulAction R (FundamentalGroup Y y)
            (FundamentalGroup Y y ⧸ (⊤ : Subgroup (FundamentalGroup Y y))) g v) =
        Representation.trivial R (FundamentalGroup Y y) R g
          (monoidAlgebraQuotientTopEquiv (FundamentalGroup Y y) v) := by
    intro g v
    induction v using MonoidAlgebra.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero]
    | add v w hv hw => rw [map_add, map_add, hv, hw, map_add, map_add]
    | single x r =>
      rw [Representation.ofMulAction_single, monoidAlgebraQuotientTopEquiv_single,
        monoidAlgebraQuotientTopEquiv_single, Representation.trivial_apply]
  exact ⟨(coveringCosetModuleEquiv cov y φ ⊤ i).symm.trans
    ((coefficientRepEquiv (φ.comp (FundamentalGroup.map ⟨q, cov.continuous⟩ y))
      (monoidAlgebraQuotientTopEquiv (FundamentalGroup Y y)) hf).coinvariantsTensorHomologyEquiv
        _ i)⟩

end Covering

section Manifold

variable {N : Type} [TopologicalSpace N]

/-- **The covering of the kernel of a homomorphism, for the twisted Alexander modules.**  Let
`N` be a connected Hausdorff manifold of dimension `n`, with or without boundary, `φ` a
homomorphism from its fundamental group `π` to the integers and `α` a homomorphism from `π` to
a group.  There are a connected Hausdorff manifold `E` of dimension `n` and a homomorphism `ψ`
from its fundamental group to the integers such that the image of `ψ` is the image of the
kernel of `α` under `φ`, the space `E` is not compact when the image of `α` is infinite, and in
every degree the twisted Alexander module of `(N, φ)` for the representation on `R[π/ker α]` is
isomorphic to the untwisted Alexander module of `(E, ψ)`.  In the proof `E` is the covering
space of `N` that belongs to the kernel of `α`, and `ψ` is the restriction of `φ`. -/
theorem exists_module_ofMulAction_ker_linearEquiv_trivial (R : Type) [CommRing R] [T2Space N]
    [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace n) N] {x₀ : N} {G : Type} [Group G]
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) (α : FundamentalGroup N x₀ →* G) :
    ∃ (E : Type) (_ : TopologicalSpace E) (_ : T2Space E) (_ : ConnectedSpace E)
      (_ : ChartedSpace (EuclideanHalfSpace n) E) (y : E)
      (ψ : FundamentalGroup E y →* Multiplicative ℤ),
      ψ.range = α.ker.map φ ∧ (Infinite α.range → NoncompactSpace E) ∧
        ∀ i : ℕ, Nonempty (TwistedAlexanderB.module φ
            (Representation.ofMulAction R (FundamentalGroup N x₀)
              (FundamentalGroup N x₀ ⧸ α.ker)) i ≃ₗ[R[T;T⁻¹]]
          TwistedAlexanderB.module ψ (Representation.trivial R (FundamentalGroup E y) R) i) := by
  have : LocallyPathConnectedSpace N :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ n) N
  have : PathConnectedSpace N := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ n) N
  have hN : SemilocallySimplyConnected N :=
    ChartedSpace.semilocallySimplyConnected_of_modelWithCorners (𝓡∂ n) N
  obtain ⟨E, _, p, hp, y, hy, hE, hrange, hinf⟩ :=
    exists_isCoveringMap_range_mapOfEq_eq_ker hN α
  subst hy
  have hmap : FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ rfl =
      FundamentalGroup.map ⟨p, hp.continuous⟩ y := by
    ext γ
    rw [FundamentalGroup.mapOfEq_apply]
    exact Path.Homotopic.Quotient.cast_rfl_rfl _
  rw [hmap] at hrange
  refine ⟨E, inferInstance, hp.t2Space, inferInstance,
    ChartedSpace.ofForallExistsChart (EuclideanHalfSpace n) E
      (hp.exists_openPartialHomeomorph_mem_source (EuclideanHalfSpace n)),
    y, φ.comp (FundamentalGroup.map ⟨p, hp.continuous⟩ y), ?_, fun hinfr => ⟨fun hc => ?_⟩,
    fun i => nonempty_module_ofMulAction_linearEquiv_trivial_of_isCoveringMap hp y φ α.ker
      hrange i⟩
  · rw [MonoidHom.range_comp, hrange]
  · exact hinf hinfr ((hc.of_isClosed_subset (isClosed_singleton.preimage hp.continuous)
      (Set.subset_univ _)).finite
        (isDiscrete_iff_discreteTopology.mpr (hp (p y)).discreteTopology_fiber))

/-- **The untwisted Alexander modules of a manifold vanish in and above its dimension.**  Let
`N` be a connected Hausdorff manifold of dimension `n ≥ 1`, with or without boundary and compact
or not, and `φ` a non-trivial homomorphism from its fundamental group to the integers.  The
untwisted Alexander modules `H_i(N; R[t^{±1}])` of `(N, φ)` are zero for all `i ≥ n`: the
infinite cyclic covering of `φ` is a connected manifold which is not compact. -/
theorem subsingleton_module_trivial_of_le [T2Space N] [ConnectedSpace N]
    [ChartedSpace (EuclideanHalfSpace n) N] {x₀ : N}
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) (hφ : φ ≠ 1) {i : ℕ} (hi : n ≤ i) :
    Subsingleton (TwistedAlexanderB.module φ
      (Representation.trivial R (FundamentalGroup N x₀) R) i) := by
  obtain ⟨E, _, _, _, _, y, ψ, hψ, hnc, he⟩ :=
    exists_module_ofMulAction_ker_linearEquiv_trivial (n := n) R φ φ
  obtain ⟨e⟩ := he i
  obtain ⟨g, hg⟩ : ∃ g, φ g ≠ 1 := by
    by_contra h
    exact hφ (MonoidHom.ext fun g => by_contra fun hg => h ⟨g, hg⟩)
  have hinfr : Infinite φ.range := by
    refine Infinite.of_injective (fun k : ℕ => (⟨φ (g ^ k), ⟨g ^ k, rfl⟩⟩ : φ.range)) ?_
    intro a b hab
    have h1 : φ g ^ a = φ g ^ b := by simpa [Subtype.ext_iff, map_pow] using hab
    exact injective_pow_iff_not_isOfFinOrder.2 (fun h => hg ((isOfFinOrder_iff_eq_one _).1 h)) h1
  have : NoncompactSpace E := hnc hinfr
  have hψ1 : ∀ γ, ψ γ = 1 := by
    intro γ
    have h1 : ψ γ ∈ φ.ker.map φ := hψ ▸ ⟨γ, rfl⟩
    obtain ⟨g', hg', h2⟩ := h1
    exact h2.symm.trans hg'
  have hE0 : Subsingleton (TwistedAlexanderB.module ψ
      (Representation.trivial R (FundamentalGroup E y) R) i) :=
    subsingleton_module_trivial_of_noncompactSpace ψ hψ1 hi
  have hN0 : IsZero (TwistedAlexanderB.module φ
      (Representation.ofMulAction R (FundamentalGroup N x₀)
        (FundamentalGroup N x₀ ⧸ φ.ker)) i) :=
    @ModuleCat.isZero_of_subsingleton _ _ _ e.toEquiv.subsingleton
  exact ModuleCat.subsingleton_of_isZero (isZero_homology_twistedChains_trivial φ
    (AlgebraicTopology.liftedSimplicesAction N x₀) i hN0)

/-- **The twisted Alexander modules of a covering vanish in and above the dimension.**  Let
`q : Y → N` be a covering map from a connected space onto a Hausdorff manifold of dimension
`n ≥ 1`, with or without boundary, let `S` be the image of the fundamental group of `Y` in the
fundamental group `π` of `N`, and `φ` a homomorphism from `π` to the integers which is not
trivial on `S`.  The twisted Alexander modules `H_i(N; R[π/S][t^{±1}])` are zero for all
`i ≥ n`.  The subgroup `S` need not be normal nor of finite index. -/
theorem subsingleton_module_ofMulAction_of_isCoveringMap {Y : Type} [TopologicalSpace Y]
    [ConnectedSpace Y] [T2Space N] [ChartedSpace (EuclideanHalfSpace n) N] {q : Y → N}
    (cov : IsCoveringMap q) (y : Y) (φ : FundamentalGroup N (q y) →* Multiplicative ℤ)
    (S : Subgroup (FundamentalGroup N (q y)))
    (hS : (FundamentalGroup.map ⟨q, cov.continuous⟩ y).range = S) (hφ : ∃ g ∈ S, φ g ≠ 1)
    {i : ℕ} (hi : n ≤ i) :
    Subsingleton (TwistedAlexanderB.module φ (Representation.ofMulAction R
      (FundamentalGroup N (q y)) (FundamentalGroup N (q y) ⧸ S)) i) := by
  obtain ⟨e⟩ := nonempty_module_ofMulAction_linearEquiv_trivial_of_isCoveringMap (R := R) cov y φ
    S hS i
  have : T2Space Y := cov.t2Space
  let _ : ChartedSpace (EuclideanHalfSpace n) Y :=
    ChartedSpace.ofForallExistsChart (EuclideanHalfSpace n) Y
      (cov.exists_openPartialHomeomorph_mem_source (EuclideanHalfSpace n))
  have hψ : φ.comp (FundamentalGroup.map ⟨q, cov.continuous⟩ y) ≠ 1 := by
    obtain ⟨g, hg, hg1⟩ := hφ
    rw [← hS] at hg
    obtain ⟨γ, rfl⟩ := hg
    exact fun h => hg1 (DFunLike.congr_fun h γ)
  have h0 := subsingleton_module_trivial_of_le (R := R)
    (φ.comp (FundamentalGroup.map ⟨q, cov.continuous⟩ y)) hψ hi
  exact e.toEquiv.subsingleton

/-- **The twisted Alexander modules of a regular covering vanish in and above the dimension.**
Let `N` be a connected Hausdorff manifold of dimension `n ≥ 1`, with or without boundary, with
fundamental group `π`, let `α` be a homomorphism from `π` to a group and `φ` a homomorphism
from `π` to the integers which is not trivial on the kernel of `α`.  The twisted Alexander
modules `H_i(N; R[π/ker α][t^{±1}])` are zero for all `i ≥ n`. -/
theorem subsingleton_module_ofMulAction_ker_of_le [T2Space N] [ConnectedSpace N]
    [ChartedSpace (EuclideanHalfSpace n) N] {x₀ : N} {G : Type} [Group G]
    (φ : FundamentalGroup N x₀ →* Multiplicative ℤ) (α : FundamentalGroup N x₀ →* G)
    (hφ : ∃ g ∈ α.ker, φ g ≠ 1) {i : ℕ} (hi : n ≤ i) :
    Subsingleton (TwistedAlexanderB.module φ (Representation.ofMulAction R
      (FundamentalGroup N x₀) (FundamentalGroup N x₀ ⧸ α.ker)) i) := by
  obtain ⟨E, _, _, _, _, y, ψ, hψ, -, he⟩ :=
    exists_module_ofMulAction_ker_linearEquiv_trivial (n := n) R φ α
  obtain ⟨e⟩ := he i
  have hψ1 : ψ ≠ 1 := by
    obtain ⟨g, hg, hg1⟩ := hφ
    have h1 : φ g ∈ ψ.range := hψ ▸ ⟨g, hg, rfl⟩
    obtain ⟨γ, hγ⟩ := h1
    exact fun h => hg1 (hγ.symm.trans (DFunLike.congr_fun h γ))
  have h0 := subsingleton_module_trivial_of_le (R := R) ψ hψ1 hi
  exact e.toEquiv.subsingleton

end Manifold

end TwistedAlexanderB
