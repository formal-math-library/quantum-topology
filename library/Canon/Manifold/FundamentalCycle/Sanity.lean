/-
Tests for fundamental cycles.
-/
import Canon.Manifold.FundamentalCycle
import Canon.Lemmas.SingularHomology.ChainModule
import Canon.Lemmas.SingularCohomology.Basic
import Canon.Lemmas.SingularCohomology.Simplex
import Canon.Lemmas.SingularCohomology.Relative
import Canon.Manifold.Orientation.Interval
import Canon.Manifold.Models.ClosedBallFundamentalCycle
import Canon.Lemmas.Bordism.FundamentalCycleRel
import Canon.Lemmas.Manifold.FundamentalCycleClosed
import Canon.Lemmas.Manifold.FundamentalCycleSum
import Canon.Lemmas.Manifold.SphereFundamentalCycle
import Canon.Lemmas.Manifold.TorusCubeCycle
import Canon.Bordism.Cylinder
import Canon.Lemmas.Bordism.FundamentalCycleGluing
import Canon.Lemmas.Bordism.FundamentalCycleUnique
import Canon.Lemmas.Manifold.FundamentalCycleMaps
import Canon.Lemmas.Manifold.FundamentalClassGenerator
import Canon.Lemmas.SharedLemmasB.TopologicalFundamentalCycles
import Canon.Lemmas.Links2.FundamentalCycle

/-!
# Tests for fundamental cycles

* a fundamental cycle has the dimension of the manifold (so the line has none made of points),
  and on a manifold without boundary it
  is a cycle, also as a chain of Mathlib's singular chain complex: the boundary of finitely
  supported chains used here is the differential of that complex;
* reversing the orientation negates the fundamental cycles;
* on a point with the positive orientation the only fundamental cycle is the point, and with
  the negative orientation it is minus the point;
* the real line, which is not compact, has no fundamental cycle;
* the unit interval with its standard orientation: the path from `0` to `1` is a fundamental
  cycle and minus the path is none;
* disjoint unions: a fundamental cycle of a disjoint union is the sum of fundamental cycles of the
  two parts, and of two points one alone is not a fundamental cycle;
* closed manifolds have fundamental cycles, and two of them differ by a boundary;
* the standard cycle of the circle `ℝ / ℤ`, the two triangles of the torus `ℝ² / ℤ²` with their
  signs, the closed ball and the sphere;
* the boundary of a fundamental cycle of a bordism is a fundamental cycle of the outgoing end
  minus one of the incoming end, and two fundamental cycles of a bordism differ by a boundary
  and a chain carried by the boundary, by a boundary alone when their boundaries agree;
* the image of a fundamental cycle under an orientation-preserving diffeomorphism is one;
* on a closed manifold the fundamental cycles are the cycles of one homology class, no non-zero
  multiple of which bounds; on a connected one the class generates the homology of that degree,
  and only the multiple by one of a fundamental cycle is a fundamental cycle;
* the point has no fundamental cycle of degree one, and twice the cycle of the circle is none;
* a manifold with a fundamental cycle is compact, and the cycle fixes the orientation;
* the boundary of the fundamental cycle of the ball is a fundamental cycle of the sphere;
* the cylinder `[0, 1] × M` has a fundamental cycle with boundary `b` on the end `{1} × M` minus
  `b` on the end `{0} × M`, and fundamental cycles of two bordisms glued along a common end,
  with matching boundaries there, add up to a fundamental cycle of the glued bordism;
* on a closed manifold the fundamental cycles are those of exactly one orientation by generators of
  the local homology groups, and a cycle generates all these groups exactly when it is a fundamental
  cycle for exactly one orientation of the tangent spaces.
-/

namespace Manifold

section General

open scoped Manifold
open Module CategoryTheory Simplicial Opposite AlgebraicTopology

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M} {n : ℕ} {z : singularChain M n}

/-- A fundamental cycle is a chain of the dimension of the manifold. -/
theorem IsFundamentalCycle.finrank_eq (h : IsFundamentalCycle o z) : finrank ℝ E = n :=
  h.1

/-- The real line has no fundamental cycle made of points: in degree `0` not even the empty sum
of points is one, although its boundary is zero and each point bounds together with a point off
it. -/
theorem not_isFundamentalCycle_real_degree_zero (o : Orientation 𝓘(ℝ, ℝ) ℝ)
    (z : singularChain ℝ 0) : ¬ IsFundamentalCycle o z := fun h => by
  simpa using h.finrank_eq

/-- Two fundamental cycles of one manifold are chains of the same degree. -/
theorem IsFundamentalCycle.degree_eq {o' : Orientation I M} {n' : ℕ} {z' : singularChain M n'}
    (h : IsFundamentalCycle o z) (h' : IsFundamentalCycle o' z') : n = n' :=
  h.finrank_eq.symm.trans h'.finrank_eq

/-- The chains carried by the empty set are zero. -/
theorem singularChainsIn_empty (k : ℕ) : singularChainsIn M (∅ : Set M) k = ⊥ := by
  rw [eq_bot_iff]
  rintro c ⟨c', rfl⟩
  have hempty : IsEmpty ((TopCat.toSSet.obj (TopCat.of (∅ : Set M))) _⦋k⦌) := by
    refine ⟨fun s => ?_⟩
    exact (SingularSimplex.toMap s (stdSimplex.vertex 0)).2
  have : c' = 0 := Subsingleton.elim _ _
  rw [this, map_zero]
  exact Submodule.zero_mem _

/-- On a manifold without boundary a fundamental cycle is a cycle: its boundary vanishes. -/
theorem IsFundamentalCycle.singularChainBoundary_eq_zero [BoundarylessManifold I M]
    (h : IsFundamentalCycle o z) : singularChainBoundary M n z = 0 := by
  have h2 := h.2.1
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty, singularChainsIn_empty] at h2
  exact (Submodule.mem_bot ℤ).1 h2

/-- Reversing the orientation replaces the fundamental cycles by their negatives (one
direction). -/
theorem IsFundamentalCycle.neg_of_toFun_eq_neg {o o' : Orientation I M}
    (ho : ∀ x, o'.toFun x = -o.toFun x) (h : IsFundamentalCycle o z) :
    IsFundamentalCycle o' (-z) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, ?_, fun x hx => ?_⟩
  · rw [map_neg]
    exact Submodule.neg_mem _ h2
  · obtain ⟨a, b, t₀, τ, w, u, c, hab, hor, ht₀, hsum, hτ, hu, hw⟩ := h3 x hx
    refine ⟨a, b, t₀, τ, -w, -u, -c, hab, ?_, ht₀, hsum, hτ, Submodule.neg_mem _ hu, ?_⟩
    · rcases hor with ⟨hb, hc⟩ | ⟨hb, hc⟩
      · exact Or.inr ⟨by rw [ho, hb]; exact (neg_neg (o.toFun x)).symm, by rw [hc]⟩
      · exact Or.inl ⟨by rw [ho, hb], by rw [hc, neg_neg]⟩
    · rw [map_neg, hw, Finsupp.single_neg]
      abel

/-- Reversing the orientation replaces the fundamental cycles by their negatives. -/
theorem isFundamentalCycle_neg_iff :
    IsFundamentalCycle (-o) z ↔ IsFundamentalCycle o (-z) := by
  constructor
  · intro h
    exact h.neg_of_toFun_eq_neg (o := -o) (o' := o)
      (fun x => (neg_neg (o.toFun x)).symm)
  · intro h
    have := h.neg_of_toFun_eq_neg (o := o) (o' := -o) (fun x => rfl)
    rwa [neg_neg] at this

end General

section Link

open scoped Manifold
open Module CategoryTheory Simplicial Opposite AlgebraicTopology

universe u

variable {X : Type u} [TopologicalSpace X] {n : ℕ}

/-- The boundary `singularChainBoundary` of finitely supported chains is the differential of
Mathlib's integral singular chain complex, read through the identification
`singularChainLinearEquivFinsupp` of Mathlib's chains with finitely supported functions. -/
theorem singularChainBoundary_singularChainLinearEquivFinsupp
    (c : (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).X (n + 1)) :
    singularChainBoundary X (n + 1) (singularChainLinearEquivFinsupp ℤ X (n + 1) c) =
      singularChainLinearEquivFinsupp ℤ X n
        (((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d (n + 1) n).hom c) := by
  have key : (singularChainLinearEquivFinsupp ℤ X n).toLinearMap.comp
      ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).d (n + 1) n).hom =
      (singularChainBoundary X (n + 1)).comp
        (singularChainLinearEquivFinsupp ℤ X (n + 1)).toLinearMap := by
    refine singularChain_linearMap_ext ℤ fun σ => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, d_singularSimplexChain, map_sum,
      map_zsmul, singularChainLinearEquivFinsupp_singularSimplexChain, singularChainBoundary,
      LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single]
  exact (congrArg (fun k => k c) key).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M}

/-- On a manifold without boundary, a fundamental cycle is a cycle of Mathlib's singular chain
complex with integer coefficients: the chain of that complex corresponding to it is killed by
the differential. -/
theorem IsFundamentalCycle.d_eq_zero [BoundarylessManifold I M] {m : ℕ}
    {z : singularChain M (m + 1)} (h : IsFundamentalCycle o z) :
    ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)).d (m + 1) m).hom
        ((singularChainLinearEquivFinsupp ℤ M (m + 1)).symm z) = 0 := by
  apply (singularChainLinearEquivFinsupp ℤ M m).injective
  rw [← singularChainBoundary_singularChainLinearEquivFinsupp, LinearEquiv.apply_symm_apply,
    map_zero]
  exact h.singularChainBoundary_eq_zero

end Link

section Point

open scoped Manifold
open Module CategoryTheory Simplicial Opposite AlgebraicTopology

universe u

/-- In a space with at most one point any two singular simplices of the same dimension are
equal. -/
theorem subsingleton_singularSimplex {E : Type u} [TopologicalSpace E] [Subsingleton E] (k : ℕ) :
    Subsingleton ((TopCat.toSSet.obj (TopCat.of E)) _⦋k⦌) :=
  ⟨fun _ _ => SingularSimplex.ext_toMap fun _ => Subsingleton.elim _ _⟩

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Subsingleton E]

/-- **The point.**  On a one-point manifold, oriented by its empty basis, a chain is a
fundamental cycle exactly when it is the point, with coefficient `1`. -/
theorem isFundamentalCycle_of_subsingleton_iff (b : Basis (Fin (finrank ℝ E)) ℝ E)
    (p : (TopCat.toSSet.obj (TopCat.of E)) _⦋0⦌) (z : singularChain E 0) :
    IsFundamentalCycle (Orientation.ofModel 𝓘(ℝ, E) b.orientation) z ↔
      z = Finsupp.single p 1 := by
  have hfin : finrank ℝ E = 0 := finrank_zero_of_subsingleton
  have hs0 := subsingleton_singularSimplex (E := E) 0
  constructor
  · rintro ⟨-, -, h3⟩
    obtain ⟨a, b', t₀, τ, w, u, c, -, hor, -, -, -, hu, hw⟩ :=
      h3 (0 : E) BoundarylessManifold.isInteriorPoint
    have hc : c = 1 := by
      rcases hor with ⟨-, hc⟩ | ⟨hb, -⟩
      · exact hc
      · exfalso
        have hbb : b' = b := Basis.eq_of_apply_eq fun i => absurd i.2 (by omega)
        rw [hbb] at hb
        exact Module.Ray.ne_neg_self _ hb
    have hu0 : u = 0 := by
      obtain ⟨u', rfl⟩ := hu
      have hempty : IsEmpty ((TopCat.toSSet.obj (TopCat.of ({(0 : E)}ᶜ : Set E))) _⦋0⦌) := by
        refine ⟨fun s => ?_⟩
        exact (SingularSimplex.toMap s (stdSimplex.vertex 0)).2 (Subsingleton.elim _ _)
      rw [Subsingleton.elim u' 0, map_zero]
    have hw0 : singularChainBoundary E (0 + 1) w = 0 := by
      have hz : singularChainBoundary E (0 + 1) = 0 := by
        refine Finsupp.lhom_ext fun s k => ?_
        have hδ : (TopCat.toSSet.obj (TopCat.of E)).δ (1 : Fin 2) s =
            (TopCat.toSSet.obj (TopCat.of E)).δ (0 : Fin 2) s := Subsingleton.elim _ _
        simp [singularChainBoundary, Fin.sum_univ_two, hδ]
      rw [hz, LinearMap.zero_apply]
    rw [hw0, hu0, hc, sub_zero, eq_comm, sub_eq_zero] at hw
    rw [hw, Subsingleton.elim τ p]
  · rintro rfl
    refine ⟨hfin, ?_, fun x _ => ?_⟩
    · exact Submodule.zero_mem _
    · refine ⟨fun _ => 0, b, ⟨fun _ => 1, by simp [stdSimplex]⟩, p, 0, 0, 1,
        fun i => absurd i.2 (by omega), Or.inl ⟨rfl, rfl⟩, fun _ => zero_lt_one,
        Subsingleton.elim _ _, fun t => ⟨by simp [chartAt_self_eq], Subsingleton.elim _ _⟩,
        Submodule.zero_mem _, by simp⟩

/-- The point `ℝ⁰` with the positive orientation, that of its empty basis: the fundamental
cycles are exactly the point with coefficient `1`. -/
theorem isFundamentalCycle_euclidean_zero_iff
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (EuclideanSpace ℝ (Fin 0)))
    (z : singularChain (EuclideanSpace ℝ (Fin 0)) 0) :
    IsFundamentalCycle (Orientation.ofModel (𝓡 0) b.orientation) z ↔
      z = Finsupp.single
        ((TopCat.toSSetObjEquiv (TopCat.of (EuclideanSpace ℝ (Fin 0))) (op ⦋0⦌)).symm
          (ContinuousMap.const _ 0)) 1 :=
  isFundamentalCycle_of_subsingleton_iff b _ z

/-- The point `ℝ⁰` with the negative orientation: the fundamental cycles are exactly the point
with coefficient `-1`. -/
theorem isFundamentalCycle_euclidean_zero_neg_iff
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (EuclideanSpace ℝ (Fin 0)))
    (z : singularChain (EuclideanSpace ℝ (Fin 0)) 0) :
    IsFundamentalCycle (Orientation.ofModel (𝓡 0) (-b.orientation)) z ↔
      z = Finsupp.single
        ((TopCat.toSSetObjEquiv (TopCat.of (EuclideanSpace ℝ (Fin 0))) (op ⦋0⦌)).symm
          (ContinuousMap.const _ 0)) (-1) := by
  have h1 : IsFundamentalCycle (Orientation.ofModel (𝓡 0) (-b.orientation)) z ↔
      IsFundamentalCycle (Orientation.ofModel (𝓡 0) b.orientation) (-z) := by
    constructor
    · intro h
      exact h.neg_of_toFun_eq_neg (o := Orientation.ofModel (𝓡 0) (-b.orientation))
        (o' := Orientation.ofModel (𝓡 0) b.orientation) fun x => (neg_neg b.orientation).symm
    · intro h
      have := h.neg_of_toFun_eq_neg (o := Orientation.ofModel (𝓡 0) b.orientation)
        (o' := Orientation.ofModel (𝓡 0) (-b.orientation)) fun x => rfl
      rwa [neg_neg] at this
  rw [h1, isFundamentalCycle_euclidean_zero_iff, neg_eq_iff_eq_neg, Finsupp.single_neg]

/-- On the point `ℝ⁰` with the positive orientation, minus the point is not a fundamental
cycle: the sign of a fundamental cycle is fixed by the orientation. -/
theorem not_isFundamentalCycle_euclidean_zero_neg
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (EuclideanSpace ℝ (Fin 0))) :
    ¬ IsFundamentalCycle (Orientation.ofModel (𝓡 0) b.orientation)
      (Finsupp.single
        ((TopCat.toSSetObjEquiv (TopCat.of (EuclideanSpace ℝ (Fin 0))) (op ⦋0⦌)).symm
          (ContinuousMap.const _ 0)) (-1)) := by
  rw [isFundamentalCycle_euclidean_zero_iff]
  intro h
  have := congrArg (fun f => f
    ((TopCat.toSSetObjEquiv (TopCat.of (EuclideanSpace ℝ (Fin 0))) (op ⦋0⦌)).symm
      (ContinuousMap.const _ 0))) h
  simp at this

end Point

section RealLine

open scoped Manifold
open Module CategoryTheory Simplicial Opposite AlgebraicTopology

universe u

/-- The value of a cochain on the boundary of a chain is the value of its coboundary on the
chain. -/
theorem linearCombination_singularChainBoundary {X : Type u} [TopologicalSpace X] (n : ℕ)
    (φ : singularCochain X ℤ n) (w : singularChain X (n + 1)) :
    Finsupp.linearCombination ℤ φ (singularChainBoundary X (n + 1) w) =
      Finsupp.linearCombination ℤ (singularCoboundary ℤ X ℤ n φ) w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single s k =>
    simp only [singularChainBoundary, singularCoboundary_apply_eq_sum, LinearMap.sum_apply,
      LinearMap.smul_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, map_sum,
      map_zsmul, Finsupp.linearCombination_single, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

/-- The two end points of a path in the complement of a point of the real line lie on the same
side of the point. -/
theorem lt_iff_lt_of_path_compl {x₀ : ℝ} {A B : ({x₀}ᶜ : Set ℝ)} (γ : Path A B) :
    x₀ < (A : ℝ) ↔ x₀ < (B : ℝ) := by
  have hpre : _root_.IsPreconnected
      (Set.range fun t : unitInterval => ((γ t : ({x₀}ᶜ : Set ℝ)) : ℝ)) :=
    isPreconnected_range (continuous_subtype_val.comp γ.continuous)
  have hA : (A : ℝ) ∈ Set.range fun t : unitInterval => ((γ t : ({x₀}ᶜ : Set ℝ)) : ℝ) :=
    ⟨0, by simp⟩
  have hB : (B : ℝ) ∈ Set.range fun t : unitInterval => ((γ t : ({x₀}ᶜ : Set ℝ)) : ℝ) :=
    ⟨1, by simp⟩
  have hno : x₀ ∉ Set.range fun t : unitInterval => ((γ t : ({x₀}ᶜ : Set ℝ)) : ℝ) := by
    rintro ⟨t, ht⟩
    exact (γ t).2 ht
  constructor
  · intro h
    by_contra h'
    exact hno (hpre.Icc_subset hB hA ⟨not_lt.1 h', h.le⟩)
  · intro h
    by_contra h'
    exact hno (hpre.Icc_subset hA hB ⟨not_lt.1 h', h.le⟩)

/-- The end point of a singular `1`-simplex, as a `0`-simplex. -/
theorem δ_zero_eq_vertexAt {X : Type u} [TopologicalSpace X]
    (e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) :
    (TopCat.toSSet.obj (TopCat.of X)).δ 0 e =
      SingularSimplex.vertexAt (SingularSimplex.toMap e (stdSimplex.vertex 1)) := by
  conv_lhs => rw [← SingularSimplex.ofPath_edgePath e]
  exact SingularSimplex.δ_zero_ofPath _

/-- The starting point of a singular `1`-simplex, as a `0`-simplex. -/
theorem δ_one_eq_vertexAt {X : Type u} [TopologicalSpace X]
    (e : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌) :
    (TopCat.toSSet.obj (TopCat.of X)).δ 1 e =
      SingularSimplex.vertexAt (SingularSimplex.toMap e (stdSimplex.vertex 0)) := by
  conv_lhs => rw [← SingularSimplex.ofPath_edgePath e]
  exact SingularSimplex.δ_one_ofPath _

/-- **The real line has no fundamental cycle**, for either orientation: it is not compact.  A
chain has finitely many simplices; at a point `x₀` beyond all their end points the local
condition fails, as the function counting how often a chain crosses `x₀` vanishes on the
chain, on boundaries and on chains off `x₀`, but not on a simplex around `x₀`. -/
theorem not_isFundamentalCycle_real (o : Orientation 𝓘(ℝ, ℝ) ℝ) (z : singularChain ℝ 1) :
    ¬ IsFundamentalCycle o z := by
  classical
  rintro ⟨-, -, h3⟩
  -- a point beyond the end points of the simplices of `z`
  set x₀ : ℝ := 1 + ∑ e ∈ z.support, (|SingularSimplex.toMap e (stdSimplex.vertex 0)| +
    |SingularSimplex.toMap e (stdSimplex.vertex 1)|) with hx₀
  obtain ⟨a, b, t₀, τ, w, u, c, hab, hor, ht₀, hsum, hτ, hu, hw⟩ :=
    h3 x₀ BoundarylessManifold.isInteriorPoint
  -- the cochain `1` on the points to the right of `x₀`
  set g : singularCochain ℝ ℤ 0 := fun v =>
    if x₀ < SingularSimplex.toMap v default then 1 else 0 with hg
  have hgv : ∀ y : ℝ, g (SingularSimplex.vertexAt y) = if x₀ < y then 1 else 0 := by
    intro y
    simp [hg, SingularSimplex.vertexAt]
  have hf : ∀ e : (TopCat.toSSet.obj (TopCat.of ℝ)) _⦋1⦌,
      singularCoboundary ℤ ℝ ℤ 0 g e =
        (if x₀ < SingularSimplex.toMap e (stdSimplex.vertex 1) then 1 else 0) -
          (if x₀ < SingularSimplex.toMap e (stdSimplex.vertex 0) then 1 else 0) := by
    intro e
    rw [singularCoboundary_zero_apply, δ_zero_eq_vertexAt, δ_one_eq_vertexAt, hgv, hgv]
  -- the value on the boundary of `w`
  have hFw : Finsupp.linearCombination ℤ (singularCoboundary ℤ ℝ ℤ 0 g)
      (singularChainBoundary ℝ (1 + 1) w) = 0 := by
    rw [linearCombination_singularChainBoundary, singularCoboundary_sq_apply]
    simp
  -- the value on `z`
  have hFz : Finsupp.linearCombination ℤ (singularCoboundary ℤ ℝ ℤ 0 g) z = 0 := by
    rw [Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun e he => ?_
    have hle : |SingularSimplex.toMap e (stdSimplex.vertex 0)| +
        |SingularSimplex.toMap e (stdSimplex.vertex 1)| ≤
        ∑ e ∈ z.support, (|SingularSimplex.toMap e (stdSimplex.vertex 0)| +
          |SingularSimplex.toMap e (stdSimplex.vertex 1)|) :=
      Finset.single_le_sum (f := fun e => |SingularSimplex.toMap e (stdSimplex.vertex 0)| +
        |SingularSimplex.toMap e (stdSimplex.vertex 1)|)
        (fun i _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) he
    have h0 : ¬ x₀ < SingularSimplex.toMap e (stdSimplex.vertex 0) := by
      have := le_abs_self (SingularSimplex.toMap e (stdSimplex.vertex 0))
      have := abs_nonneg (SingularSimplex.toMap e (stdSimplex.vertex 1))
      rw [hx₀]
      linarith
    have h1 : ¬ x₀ < SingularSimplex.toMap e (stdSimplex.vertex 1) := by
      have := le_abs_self (SingularSimplex.toMap e (stdSimplex.vertex 1))
      have := abs_nonneg (SingularSimplex.toMap e (stdSimplex.vertex 0))
      rw [hx₀]
      linarith
    rw [hf, if_neg h0, if_neg h1]
    simp
  -- the value on `u`
  have hFu : Finsupp.linearCombination ℤ (singularCoboundary ℤ ℝ ℤ 0 g) u = 0 := by
    obtain ⟨u', rfl⟩ := hu
    rw [Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain,
      Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun e' _ => ?_
    have key : singularCoboundary ℤ ℝ ℤ 0 g
        ((TopCat.toSSet.map (TopCat.ofHom ((ContinuousMap.id ℝ).restrict ({x₀}ᶜ : Set ℝ)))).app
          (op ⦋1⦌) e') = 0 := by
      rw [hf]
      have hiff := lt_iff_lt_of_path_compl (SingularSimplex.edgePath e')
      have e0 : SingularSimplex.toMap ((TopCat.toSSet.map (TopCat.ofHom
          ((ContinuousMap.id ℝ).restrict ({x₀}ᶜ : Set ℝ)))).app (op ⦋1⦌) e')
            (stdSimplex.vertex 0) = ((SingularSimplex.toMap e' (stdSimplex.vertex 0) :
              ({x₀}ᶜ : Set ℝ)) : ℝ) := rfl
      have e1 : SingularSimplex.toMap ((TopCat.toSSet.map (TopCat.ofHom
          ((ContinuousMap.id ℝ).restrict ({x₀}ᶜ : Set ℝ)))).app (op ⦋1⦌) e')
            (stdSimplex.vertex 1) = ((SingularSimplex.toMap e' (stdSimplex.vertex 1) :
              ({x₀}ᶜ : Set ℝ)) : ℝ) := rfl
      rw [e0, e1]
      by_cases h : x₀ < ((SingularSimplex.toMap e' (stdSimplex.vertex 0) : ({x₀}ᶜ : Set ℝ)) : ℝ)
      · rw [if_pos h, if_pos (hiff.1 h), sub_self]
      · rw [if_neg h, if_neg (fun h' => h (hiff.2 h')), sub_self]
    simp only [Function.comp_apply]
    rw [key, smul_zero]
  -- the value on the simplex around `x₀`
  have hτv : ∀ j : Fin 2, SingularSimplex.toMap τ (stdSimplex.vertex j) = a j := by
    intro j
    have := (hτ (stdSimplex.vertex j)).2
    rw [extChartAt_model_space_eq_id] at this
    change SingularSimplex.toMap τ (stdSimplex.vertex j) = _ at this
    rw [this]
    fin_cases j <;> simp [Fin.sum_univ_two]
  have hne : a 1 ≠ a 0 := by
    have hi : (0 : ℕ) < finrank ℝ ℝ := by simp
    have := hab ⟨0, hi⟩ 1 (by simp)
    intro h
    rw [h, sub_self] at this
    exact b.ne_zero _ this
  have ht₀sum : t₀.1 0 + t₀.1 1 = 1 := by
    have := t₀.2.2
    rwa [Fin.sum_univ_two] at this
  have hx : t₀.1 0 * a 0 + t₀.1 1 * a 1 = x₀ := by
    have := hsum
    rw [extChartAt_model_space_eq_id, Fin.sum_univ_two] at this
    simpa using this
  have hFτ : singularCoboundary ℤ ℝ ℤ 0 g τ = 1 ∨ singularCoboundary ℤ ℝ ℤ 0 g τ = -1 := by
    rw [hf, hτv, hτv]
    have h0 := ht₀ 0
    have h1 := ht₀ 1
    rcases lt_or_gt_of_ne hne with h | h
    · right
      have hlt1 : ¬ x₀ < a 1 := by
        have : x₀ - a 1 = t₀.1 0 * (a 0 - a 1) := by rw [← hx]; linear_combination a 1 * ht₀sum
        nlinarith
      have hlt0 : x₀ < a 0 := by
        have : a 0 - x₀ = t₀.1 1 * (a 0 - a 1) := by rw [← hx]; linear_combination (-a 0) * ht₀sum
        nlinarith
      rw [if_neg hlt1, if_pos hlt0]
      norm_num
    · left
      have hlt1 : x₀ < a 1 := by
        have : a 1 - x₀ = t₀.1 0 * (a 1 - a 0) := by rw [← hx]; linear_combination (-a 1) * ht₀sum
        nlinarith
      have hlt0 : ¬ x₀ < a 0 := by
        have : x₀ - a 0 = t₀.1 1 * (a 1 - a 0) := by rw [← hx]; linear_combination a 0 * ht₀sum
        nlinarith
      rw [if_pos hlt1, if_neg hlt0]
      norm_num
  have hc : c = 1 ∨ c = -1 := hor.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2)
  have := congrArg (Finsupp.linearCombination ℤ (singularCoboundary ℤ ℝ ℤ 0 g)) hw
  rw [hFw, map_sub, map_sub, hFz, hFu, Finsupp.linearCombination_single] at this
  rcases hc with rfl | rfl <;> rcases hFτ with h | h <;> rw [h] at this <;> norm_num at this

end RealLine

section Interval

open scoped Manifold
open Module CategoryTheory Simplicial Opposite AlgebraicTopology Set

/-- The retraction of the real line onto the unit interval, as a continuous map. -/
noncomputable def clampUnit : C(ℝ, unitInterval) :=
  ⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩

theorem clampUnit_coe {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : (clampUnit c : ℝ) = c := by
  simp [clampUnit, Set.projIcc, h0, h1]

/-- The value of an affine segment in the unit interval. -/
theorem toMap_seg_clampUnit {P Q : ℝ} (hP : P ∈ Icc (0 : ℝ) 1) (hQ : Q ∈ Icc (0 : ℝ) 1)
    (t : stdSimplex ℝ (Fin 2)) :
    (SingularSimplex.toMap (SingularSimplex.seg clampUnit P Q) t : ℝ) = t 0 * P + t 1 * Q := by
  rw [SingularSimplex.seg, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
  change (clampUnit (SingularSimplex.affine ![P, Q] t) : ℝ) = _
  have h0 := stdSimplex.zero_le t 0
  have h1 := stdSimplex.zero_le t 1
  have hs : t 0 + t 1 = 1 := stdSimplex.add_eq_one t
  have hv : SingularSimplex.affine ![P, Q] t = t 0 * P + t 1 * Q := by
    simp [SingularSimplex.affine_apply, Fin.sum_univ_two]
  rw [hv]
  apply clampUnit_coe
  · have := mul_nonneg h0 hP.1
    have := mul_nonneg h1 hQ.1
    linarith
  · have := mul_le_mul_of_nonneg_left hP.2 h0
    have := mul_le_mul_of_nonneg_left hQ.2 h1
    linarith

/-- The boundary of an affine triangle of the unit interval. -/
theorem singularChainBoundary_tri (P₀ P₁ P₂ : ℝ) :
    singularChainBoundary unitInterval (1 + 1)
        (Finsupp.single (SingularSimplex.tri clampUnit P₀ P₁ P₂) 1) =
      Finsupp.single (SingularSimplex.seg clampUnit P₁ P₂) 1 -
        Finsupp.single (SingularSimplex.seg clampUnit P₀ P₂) 1 +
          Finsupp.single (SingularSimplex.seg clampUnit P₀ P₁) 1 := by
  have h := SingularSimplex.δ_zero_tri clampUnit P₀ P₁ P₂
  have h' := SingularSimplex.δ_one_tri clampUnit P₀ P₁ P₂
  have h'' := SingularSimplex.δ_two_tri clampUnit P₀ P₁ P₂
  simp only [singularChainBoundary, LinearMap.sum_apply, LinearMap.smul_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [Fin.sum_univ_three, h, h', h'']
  simp [sub_eq_add_neg]

/-- The boundary of an affine segment of the unit interval. -/
theorem singularChainBoundary_seg (P Q : ℝ) :
    singularChainBoundary unitInterval 1
        (Finsupp.single (SingularSimplex.seg clampUnit P Q) 1) =
      Finsupp.single (SingularSimplex.point clampUnit Q) 1 -
        Finsupp.single (SingularSimplex.point clampUnit P) 1 := by
  have h := SingularSimplex.δ_zero_seg clampUnit P Q
  have h' := SingularSimplex.δ_one_seg clampUnit P Q
  simp only [singularChainBoundary, LinearMap.sum_apply, LinearMap.smul_apply,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [Fin.sum_univ_two, h, h']
  simp [sub_eq_add_neg]

/-- The preferred chart of the unit interval at a point other than `1` is the inclusion into the
half line. -/
theorem extChartAt_unitInterval_apply {x : unitInterval} (hx : (x : ℝ) < 1) (i : Fin 1) :
    extChartAt (𝓡∂ 1) x x i = (x : ℝ) := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  simp [extChartAt, Icc_chartedSpaceChartAt_of_le_top hx, IccLeftChart]

/-- The target of the preferred chart of the unit interval at a point other than `1` contains the
vectors with coordinate in `[0, 1)`, and the inverse of the chart sends such a vector to its
coordinate. -/
theorem extChartAt_unitInterval_symm {x : unitInterval} (hx : (x : ℝ) < 1)
    {v : EuclideanSpace ℝ (Fin 1)} (h0 : 0 ≤ v 0) (h1 : v 0 < 1) :
    v ∈ (extChartAt (𝓡∂ 1) x).target ∧
      (((extChartAt (𝓡∂ 1) x).symm v : unitInterval) : ℝ) = v 0 := by
  constructor
  · simp only [extChartAt, Icc_chartedSpaceChartAt_of_le_top hx,
      OpenPartialHomeomorph.extend_target, mem_inter_iff, mem_preimage,
      range_modelWithCornersEuclideanHalfSpace]
    refine ⟨?_, h0⟩
    simp [IccLeftChart, modelWithCornersEuclideanHalfSpace_symm_apply, h0, h1]
  · simp only [extChartAt, Icc_chartedSpaceChartAt_of_le_top hx,
      OpenPartialHomeomorph.extend_coe_symm, Function.comp_apply, IccLeftChart_symm_apply,
      modelWithCornersEuclideanHalfSpace_symm_apply]
    simp [h0, h1.le]


/-- An interior point of the unit interval lies strictly between `0` and `1`. -/
theorem lt_and_lt_of_isInteriorPoint_unitInterval {x : unitInterval}
    (hx : (𝓡∂ 1).IsInteriorPoint x) : 0 < (x : ℝ) ∧ (x : ℝ) < 1 := by
  constructor
  · refine lt_of_le_of_ne x.2.1 fun h => ?_
    have hb : x = ⊥ := Subtype.ext h.symm
    rw [hb] at hx
    exact ((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint _).1 hx Icc_isBoundaryPoint_bot
  · refine lt_of_le_of_ne x.2.2 fun h => ?_
    have hb : x = ⊤ := Subtype.ext h
    rw [hb] at hx
    exact ((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint _).1 hx Icc_isBoundaryPoint_top

/-- **The unit interval.**  For the standard orientation of the unit interval, in which the
direction of increasing parameter is positive, the singular simplex given by Mathlib's
homeomorphism from the standard `1`-simplex to the unit interval, the path from `0` to `1`, is a
fundamental cycle. -/
theorem isFundamentalCycle_unitInterval :
    IsFundamentalCycle (Orientation.icc 0 1)
      (Finsupp.single ((TopCat.toSSetObjEquiv (TopCat.of unitInterval) (op ⦋1⦌)).symm
        ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩) 1) := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- the simplex is the affine segment from `0` to `1`
  have hσ : (TopCat.toSSetObjEquiv (TopCat.of unitInterval) (op ⦋1⦌)).symm
      ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩ =
        SingularSimplex.seg clampUnit 0 1 := by
    refine SingularSimplex.ext_toMap fun t => Subtype.ext ?_
    rw [toMap_seg_clampUnit h01 h11]
    change (t : Fin 2 → ℝ) 1 = _
    simp
  rw [hσ]
  refine ⟨finrank_euclideanSpace_fin, ?_, fun x hx => ?_⟩
  · -- the boundary is carried by the two end points
    rw [singularChainBoundary_seg]
    have hmem : ∀ c : ℝ, c = 0 ∨ c = 1 →
        (Finsupp.single (SingularSimplex.point clampUnit c) (1 : ℤ) :
          singularChain unitInterval 0) ∈
          singularChainsIn unitInterval ((𝓡∂ 1).boundary unitInterval) 0 := by
      intro c hc
      have hin : ∀ s, SingularSimplex.toMap (SingularSimplex.point clampUnit c) s ∈
          (𝓡∂ 1).boundary unitInterval := by
        intro s
        rw [boundary_Icc]
        have hv : SingularSimplex.toMap (SingularSimplex.point clampUnit c) s = clampUnit c := by
          rw [SingularSimplex.point, SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
          change clampUnit (SingularSimplex.affine ![c] s) = _
          congr 1
          simp [SingularSimplex.affine_apply]
        rw [hv]
        rcases hc with rfl | rfl
        · left
          exact Subtype.ext (clampUnit_coe le_rfl zero_le_one)
        · right
          exact Subtype.ext (clampUnit_coe zero_le_one le_rfl)
      obtain ⟨τ, hτ⟩ := exists_map_restrict_eq _ hin
      refine ⟨Finsupp.single τ 1, ?_⟩
      rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, hτ]
    exact Submodule.sub_mem _ (hmem 1 (Or.inr rfl)) (hmem 0 (Or.inl rfl))
  · -- the local condition at an interior point `x`
    obtain ⟨hx0, hx1⟩ := lt_and_lt_of_isInteriorPoint_unitInterval hx
    set ε : ℝ := min (x : ℝ) (1 - x) / 2 with hε
    have hεpos : 0 < ε := by
      rw [hε]
      have : 0 < min (x : ℝ) (1 - x) := lt_min hx0 (by linarith)
      linarith
    have hεx : ε < (x : ℝ) := by
      have := min_le_left (x : ℝ) (1 - x)
      rw [hε]
      linarith
    have hεx' : ε < 1 - (x : ℝ) := by
      have := min_le_right (x : ℝ) (1 - x)
      rw [hε]
      linarith
    set P : ℝ := x - ε with hP
    set Q : ℝ := x + ε with hQ
    have hPm : P ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hQm : Q ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    -- the basis `(Q - P) e₀`
    let e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
      (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)
    have hQP : Q - P ≠ 0 := by
      rw [hQ, hP]
      linarith
    let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
      e.unitsSMul fun _ => Units.mk0 (Q - P) hQP
    have hsum : ∀ t : stdSimplex ℝ (Fin (1 + 1)),
        (∑ k, (t : Fin (1 + 1) → ℝ) k •
          (WithLp.toLp 2 fun _ : Fin 1 => (![P, Q] : Fin (1 + 1) → ℝ) k :
            EuclideanSpace ℝ (Fin 1))) 0 = t 0 * P + t 1 * Q := by
      intro t
      rw [Fin.sum_univ_two]
      simp
    have hsum0 : ∀ t : stdSimplex ℝ (Fin (1 + 1)), 0 < t 0 * P + t 1 * Q ∧
        t 0 * P + t 1 * Q < 1 := by
      intro t
      have h0 := stdSimplex.zero_le t 0
      have h1 := stdSimplex.zero_le t 1
      have hs : t 0 + t 1 = 1 := stdSimplex.add_eq_one t
      constructor <;> nlinarith
    refine ⟨fun k => (WithLp.toLp 2 fun _ : Fin 1 => (![P, Q] : Fin (1 + 1) → ℝ) k),
      b, ⟨fun _ => 1 / 2, by norm_num [stdSimplex, Fin.sum_univ_two]⟩,
      SingularSimplex.seg clampUnit P Q,
      -Finsupp.single (SingularSimplex.tri clampUnit 0 P 1) 1 -
        Finsupp.single (SingularSimplex.tri clampUnit P Q 1) 1,
      Finsupp.single (SingularSimplex.seg clampUnit 0 P) 1 +
        Finsupp.single (SingularSimplex.seg clampUnit Q 1) 1, 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- the edge vector
      intro i k hk
      have hk1 : k = 1 := by
        have hi : (i : ℕ) = 0 := by
          have h1 : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
          have := i.2
          omega
        ext
        rw [hk, hi]
        rfl
      subst hk1
      change (b i : EuclideanSpace ℝ (Fin 1)) = _
      ext j
      simp [b, e, Basis.unitsSMul_apply]
      intro h
      exact absurd (Subsingleton.elim _ _) h
    · -- the orientation
      left
      refine ⟨?_, rfl⟩
      change b.orientation = (Orientation.icc 0 1).toFun x
      have hicc : (Orientation.icc 0 1).toFun x = Orientation.line := if_pos hx1
      rw [hicc, Basis.orientation_unitsSMul]
      have hpos : 0 < (((∏ _i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))),
          Units.mk0 (Q - P) hQP)⁻¹ : ℝˣ) : ℝ) := by
        rw [Units.val_inv_eq_inv_val, inv_pos, Units.coe_prod]
        refine Finset.prod_pos fun _ _ => ?_
        rw [Units.val_mk0, hQ, hP]
        linarith
      rw [Module.Ray.units_smul_of_pos _ hpos]
      rfl
    · intro k
      norm_num
    · -- the barycentre is the image of `x`
      ext i
      have hi : i = 0 := Subsingleton.elim _ _
      subst hi
      rw [extChartAt_unitInterval_apply hx1, Fin.sum_univ_two]
      simp [hP, hQ]
      ring
    · -- the simplex lies in the chart and is the affine segment
      intro t
      have ht := hsum0 t
      have hch := extChartAt_unitInterval_symm hx1 (v := ∑ k, (t : Fin (1 + 1) → ℝ) k •
        (WithLp.toLp 2 fun _ : Fin 1 => (![P, Q] : Fin (1 + 1) → ℝ) k :
          EuclideanSpace ℝ (Fin 1))) (by rw [hsum]; exact ht.1.le) (by rw [hsum]; exact ht.2)
      have key :
          ((SingularSimplex.toMap (SingularSimplex.seg clampUnit P Q) t : unitInterval) : ℝ) =
          (((extChartAt (𝓡∂ 1) x).symm (∑ k, (t : Fin (1 + 1) → ℝ) k •
            (WithLp.toLp 2 fun _ : Fin 1 => (![P, Q] : Fin (1 + 1) → ℝ) k :
              EuclideanSpace ℝ (Fin 1))) : unitInterval) : ℝ) := by
        rw [hch.2, hsum]
        exact toMap_seg_clampUnit hPm hQm t
      exact ⟨hch.1, Subtype.ext key⟩
    · -- the rest avoids `x`
      have hmem : ∀ A B : ℝ, A ∈ Icc (0 : ℝ) 1 → B ∈ Icc (0 : ℝ) 1 →
          ((A < x ∧ B < x) ∨ ((x : ℝ) < A ∧ (x : ℝ) < B)) →
          Finsupp.single (SingularSimplex.seg clampUnit A B) 1 ∈
            singularChainsIn unitInterval ({x}ᶜ : Set unitInterval) 1 := by
        intro A B hA hB hAB
        have hin : ∀ s, SingularSimplex.toMap (SingularSimplex.seg clampUnit A B) s ∈
            ({x}ᶜ : Set unitInterval) := by
          intro s hs
          have hval := toMap_seg_clampUnit hA hB s
          rw [hs] at hval
          have h0 := stdSimplex.zero_le s 0
          have h1 := stdSimplex.zero_le s 1
          have hs1 : s 0 + s 1 = 1 := stdSimplex.add_eq_one s
          rcases hAB with ⟨h, h'⟩ | ⟨h, h'⟩
          · have e1 : s 0 * ((x : ℝ) - A) + s 1 * ((x : ℝ) - B) = 0 := by
              linear_combination (x : ℝ) * hs1 + hval
            rcases lt_or_eq_of_le h0 with h0' | h0'
            · nlinarith [mul_pos h0' (sub_pos.2 h), mul_nonneg h1 (sub_nonneg.2 h'.le)]
            · have h1' : s 1 = 1 := by linarith
              rw [← h0', h1'] at hval
              linarith
          · have e1 : s 0 * (A - (x : ℝ)) + s 1 * (B - (x : ℝ)) = 0 := by
              linear_combination -(x : ℝ) * hs1 - hval
            rcases lt_or_eq_of_le h0 with h0' | h0'
            · nlinarith [mul_pos h0' (sub_pos.2 h), mul_nonneg h1 (sub_nonneg.2 h'.le)]
            · have h1' : s 1 = 1 := by linarith
              rw [← h0', h1'] at hval
              linarith
        obtain ⟨τ, hτ⟩ := exists_map_restrict_eq _ hin
        refine ⟨Finsupp.single τ 1, ?_⟩
        rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, hτ]
      exact Submodule.add_mem _ (hmem 0 P h01 hPm (Or.inl ⟨hx0, by linarith⟩))
        (hmem Q 1 hQm h11 (Or.inr ⟨by linarith, hx1⟩))
    · -- the boundary of the two triangles
      rw [map_sub, map_neg, singularChainBoundary_tri, singularChainBoundary_tri]
      abel

/-- For the reversed orientation of the unit interval, minus the path from `0` to `1` is a
fundamental cycle. -/
theorem isFundamentalCycle_neg_unitInterval :
    IsFundamentalCycle (-Orientation.icc 0 1)
      (-Finsupp.single ((TopCat.toSSetObjEquiv (TopCat.of unitInterval) (op ⦋1⦌)).symm
        ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩) 1) := by
  rw [isFundamentalCycle_neg_iff, neg_neg]
  exact isFundamentalCycle_unitInterval

/-- **The orientation fixes the sign in positive dimension.**  For the standard orientation of
the unit interval, minus the path from `0` to `1` is no fundamental cycle: it crosses the middle
point from right to left, and a positively oriented simplex around that point crosses it from
left to right. -/
theorem not_isFundamentalCycle_neg_path :
    ¬ IsFundamentalCycle (Orientation.icc 0 1)
      (-Finsupp.single ((TopCat.toSSetObjEquiv (TopCat.of unitInterval) (op ⦋1⦌)).symm
        ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩) 1) := by
  classical
  rintro ⟨-, -, h3⟩
  set x : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩ with hxdef
  have hxi : (𝓡∂ 1).IsInteriorPoint x := by
    refine ((𝓡∂ 1).isInteriorPoint_iff_not_isBoundaryPoint _).2 fun hb => ?_
    have hm : x ∈ (𝓡∂ 1).boundary unitInterval := hb
    rw [boundary_Icc] at hm
    rcases hm with h | h <;>
      · have := congrArg (fun y : unitInterval => (y : ℝ)) h
        norm_num [hxdef] at this
  obtain ⟨a, b, t₀, τ, w, u, c, hab, hor, ht₀, hsum, hτ, hu, hw⟩ := h3 x hxi
  -- the cochain `1` on the points to the right of the middle point
  set g : singularCochain unitInterval ℤ 0 := fun v =>
    if x < SingularSimplex.toMap v default then 1 else 0 with hg
  have hgv : ∀ y : unitInterval, g (SingularSimplex.vertexAt y) = if x < y then 1 else 0 := by
    intro y
    simp [hg, SingularSimplex.vertexAt]
  have hf : ∀ e : (TopCat.toSSet.obj (TopCat.of unitInterval)) _⦋1⦌,
      singularCoboundary ℤ unitInterval ℤ 0 g e =
        (if x < SingularSimplex.toMap e (stdSimplex.vertex 1) then 1 else 0) -
          (if x < SingularSimplex.toMap e (stdSimplex.vertex 0) then 1 else 0) := by
    intro e
    rw [singularCoboundary_zero_apply, δ_zero_eq_vertexAt, δ_one_eq_vertexAt, hgv, hgv]
  have hFw : Finsupp.linearCombination ℤ (singularCoboundary ℤ unitInterval ℤ 0 g)
      (singularChainBoundary unitInterval (1 + 1) w) = 0 := by
    rw [linearCombination_singularChainBoundary, singularCoboundary_sq_apply]
    simp
  -- the value on chains off the middle point
  have hFu : Finsupp.linearCombination ℤ (singularCoboundary ℤ unitInterval ℤ 0 g) u = 0 := by
    obtain ⟨u', rfl⟩ := hu
    rw [Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain,
      Finsupp.linearCombination_apply, Finsupp.sum]
    refine Finset.sum_eq_zero fun e' _ => ?_
    simp only [Function.comp_apply]
    rw [hf]
    let γ := SingularSimplex.edgePath e'
    have hne : ∀ s : unitInterval, ((γ s : ({x}ᶜ : Set unitInterval)) : unitInterval) ≠ x :=
      fun s => (γ s).2
    have hiff : (x : ℝ) < ((SingularSimplex.toMap e' (stdSimplex.vertex 0) :
        ({x}ᶜ : Set unitInterval)) : unitInterval) ↔ (x : ℝ) < ((SingularSimplex.toMap e'
        (stdSimplex.vertex 1) : ({x}ᶜ : Set unitInterval)) : unitInterval) := by
      have hval : ∀ y : ({x}ᶜ : Set unitInterval), ((y : unitInterval) : ℝ) ≠ x :=
        fun y h => y.2 (Subtype.ext h)
      let δ : Path (⟨_, hval (SingularSimplex.toMap e' (stdSimplex.vertex 0))⟩ :
          ({(x : ℝ)}ᶜ : Set ℝ)) ⟨_, hval (SingularSimplex.toMap e' (stdSimplex.vertex 1))⟩ :=
        γ.map (f := fun y : ({x}ᶜ : Set unitInterval) =>
          (⟨((y : unitInterval) : ℝ), hval y⟩ : ({(x : ℝ)}ᶜ : Set ℝ))) (by fun_prop)
      exact lt_iff_lt_of_path_compl δ
    have e0 : SingularSimplex.toMap ((TopCat.toSSet.map (TopCat.ofHom
        ((ContinuousMap.id unitInterval).restrict ({x}ᶜ : Set unitInterval)))).app (op ⦋1⦌) e')
          (stdSimplex.vertex 0) = ((SingularSimplex.toMap e' (stdSimplex.vertex 0) :
            ({x}ᶜ : Set unitInterval)) : unitInterval) := rfl
    have e1 : SingularSimplex.toMap ((TopCat.toSSet.map (TopCat.ofHom
        ((ContinuousMap.id unitInterval).restrict ({x}ᶜ : Set unitInterval)))).app (op ⦋1⦌) e')
          (stdSimplex.vertex 1) = ((SingularSimplex.toMap e' (stdSimplex.vertex 1) :
            ({x}ᶜ : Set unitInterval)) : unitInterval) := rfl
    rw [e0, e1]
    simp only [← Subtype.coe_lt_coe, ← hiff, sub_self, smul_zero]
  -- the value on the path
  have hσ : (TopCat.toSSetObjEquiv (TopCat.of unitInterval) (op ⦋1⦌)).symm
      ⟨stdSimplexHomeomorphUnitInterval, stdSimplexHomeomorphUnitInterval.continuous⟩ =
        SingularSimplex.seg clampUnit 0 1 := by
    refine SingularSimplex.ext_toMap fun t => Subtype.ext ?_
    rw [toMap_seg_clampUnit ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩]
    change (t : Fin 2 → ℝ) 1 = _
    simp
  have hFσ : singularCoboundary ℤ unitInterval ℤ 0 g (SingularSimplex.seg clampUnit 0 1) = 1 := by
    rw [hf, if_pos, if_neg]
    · norm_num
    · rw [← Subtype.coe_lt_coe, toMap_seg_clampUnit ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩]
      simp [hxdef]
    · rw [← Subtype.coe_lt_coe, toMap_seg_clampUnit ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩]
      norm_num [hxdef]
  -- the value on the simplex around the middle point
  have hx1 : (x : ℝ) < 1 := by norm_num [hxdef]
  have hval : ∀ j : Fin 2,
      ((SingularSimplex.toMap τ (stdSimplex.vertex j) : unitInterval) : ℝ) = max 0 (min 1 (a j 0))
        ∧ a j ∈ (extChartAt (𝓡∂ 1) x).target := by
    intro j
    have h := hτ (stdSimplex.vertex j)
    have hs : ∑ k, (stdSimplex.vertex j : stdSimplex ℝ (Fin 2)).1 k • a k = a j := by
      fin_cases j <;> simp
    rw [hs] at h
    refine ⟨?_, h.1⟩
    have h2 : SingularSimplex.toMap τ (stdSimplex.vertex j) = (extChartAt (𝓡∂ 1) x).symm (a j) :=
      h.2
    rw [h2]
    have ht := h.1
    simp only [extChartAt, Icc_chartedSpaceChartAt_of_le_top hx1,
      OpenPartialHomeomorph.extend_target, mem_inter_iff, mem_preimage,
      range_modelWithCornersEuclideanHalfSpace] at ht
    have hlt : a j 0 < 1 := by
      simpa [IccLeftChart, modelWithCornersEuclideanHalfSpace_symm_apply, ht.2] using ht.1
    rw [(extChartAt_unitInterval_symm hx1 ht.2 hlt).2, min_eq_right hlt.le, max_eq_right ht.2]
  have hxa : t₀.1 0 * a 0 0 + t₀.1 1 * a 1 0 = (x : ℝ) := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) hsum
    rw [extChartAt_unitInterval_apply hx1, Fin.sum_univ_two] at this
    simpa using this
  have ht₀sum : t₀.1 0 + t₀.1 1 = 1 := by
    have := t₀.2.2
    rwa [Fin.sum_univ_two] at this
  have hFτ : singularCoboundary ℤ unitInterval ℤ 0 g τ = if a 0 0 < a 1 0 then 1 else
      if a 1 0 < a 0 0 then -1 else 0 := by
    rw [hf]
    simp only [← Subtype.coe_lt_coe, (hval 0).1, (hval 1).1]
    have h0 := ht₀ 0
    have h1 := ht₀ 1
    have hxv : (x : ℝ) = 1 / 2 := rfl
    rcases lt_trichotomy (a 0 0) (a 1 0) with h | h | h
    · have hp : (x : ℝ) < a 1 0 := by nlinarith
      have hn : a 0 0 < (x : ℝ) := by nlinarith
      rw [if_pos h, if_pos (lt_max_of_lt_right (lt_min hx1 hp)),
        if_neg (not_lt.2 (max_le x.2.1 ((min_le_right _ _).trans hn.le)))]
      norm_num
    · rw [h]
      simp
    · have hp : (x : ℝ) < a 0 0 := by nlinarith
      have hn : a 1 0 < (x : ℝ) := by nlinarith
      rw [if_neg h.le.not_gt, if_pos h, if_pos (lt_max_of_lt_right (lt_min hx1 hp)),
        if_neg (not_lt.2 (max_le x.2.1 ((min_le_right _ _).trans hn.le)))]
      norm_num
  have hsign : c * singularCoboundary ℤ unitInterval ℤ 0 g τ = 1 := by
    let e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
      (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)
    let b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) := b
    have hb : ∀ i, b' i = a 1 - a 0 := fun i => hab i 1 (by
      have h1 : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
      have := i.2
      simp
      omega)
    have hd : a 1 0 - a 0 0 ≠ 0 := by
      intro h
      refine b'.ne_zero ⟨0, by simp⟩ ?_
      rw [hb]
      ext j
      rw [Subsingleton.elim j 0]
      simpa using h
    have hbe : b' = e.unitsSMul fun _ => Units.mk0 (a 1 0 - a 0 0) hd := by
      refine Basis.eq_of_apply_eq fun i => ?_
      rw [hb]
      ext j
      rw [Subsingleton.elim j 0]
      simp [e, Basis.unitsSMul_apply]
      exact fun hne => absurd (Subsingleton.elim _ _) hne
    have hicc : (Orientation.icc 0 1).toFun x = Orientation.line := if_pos hx1
    have hor' : b'.orientation = Orientation.line ∧ c = 1 ∨
        b'.orientation = -Orientation.line ∧ c = -1 := by
      rw [← hicc]
      exact hor
    have hel : e.orientation = Orientation.line := rfl
    rw [hbe, Basis.orientation_unitsSMul, hel] at hor'
    have hprod : ((((∏ _i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))),
        Units.mk0 (a 1 0 - a 0 0) hd))⁻¹ : ℝˣ) : ℝ) = (a 1 0 - a 0 0)⁻¹ := by
      simp
    rw [hFτ]
    rcases lt_or_gt_of_ne hd with h | h
    · rw [Module.Ray.units_smul_of_neg _ (by rw [hprod]; exact inv_lt_zero.2 h)] at hor'
      rw [if_neg (by linarith), if_pos (by linarith)]
      rcases hor' with ⟨h', -⟩ | ⟨-, rfl⟩
      · exact absurd h'.symm (Module.Ray.ne_neg_self _)
      · norm_num
    · rw [Module.Ray.units_smul_of_pos _ (by rw [hprod]; exact inv_pos.2 h)] at hor'
      rw [if_pos (by linarith)]
      rcases hor' with ⟨-, rfl⟩ | ⟨h', -⟩
      · norm_num
      · exact absurd h' (Module.Ray.ne_neg_self _)
  have := congrArg (Finsupp.linearCombination ℤ (singularCoboundary ℤ unitInterval ℤ 0 g)) hw
  rw [hσ, hFw, map_sub, map_sub, map_neg, Finsupp.linearCombination_single, hFu,
    Finsupp.linearCombination_single, hFσ, smul_eq_mul, smul_eq_mul, hsign] at this
  norm_num at this

end Interval

section Components

open scoped Manifold
open Module CategoryTheory Simplicial Opposite AlgebraicTopology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M M' : Type} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H M']
  [IsManifold I 1 M] [IsManifold I 1 M']

/-- **The sum over the components.**  On a disjoint union of two oriented manifolds, the sum of
a chain of the first and a chain of the second, both read in the union, is a fundamental cycle
exactly when each of the two chains is a fundamental cycle of its own manifold. -/
theorem isFundamentalCycle_sumInl_add_sumInr_iff {o : Orientation I M} {o' : Orientation I M'}
    {n : ℕ} (z₁ : singularChain M n) (z₂ : singularChain M' n) :
    IsFundamentalCycle (o.sum o')
        (singularChainPush n (ContinuousMap.sumInl : C(M, M ⊕ M')) z₁ +
          singularChainPush n (ContinuousMap.sumInr : C(M', M ⊕ M')) z₂) ↔
      IsFundamentalCycle o z₁ ∧ IsFundamentalCycle o' z₂ :=
  ⟨fun h => ⟨h.of_sum_left, h.of_sum_right⟩, fun h => h.1.sum h.2⟩

/-- Every fundamental cycle of a disjoint union of two oriented manifolds is the sum of a
fundamental cycle of the first and a fundamental cycle of the second. -/
theorem IsFundamentalCycle.eq_add_of_sum {o : Orientation I M} {o' : Orientation I M'} {n : ℕ}
    {z : singularChain (M ⊕ M') n} (hz : IsFundamentalCycle (o.sum o') z) :
    ∃ (z₁ : singularChain M n) (z₂ : singularChain M' n),
      IsFundamentalCycle o z₁ ∧ IsFundamentalCycle o' z₂ ∧
      z = singularChainPush n (ContinuousMap.sumInl : C(M, M ⊕ M')) z₁ +
        singularChainPush n (ContinuousMap.sumInr : C(M', M ⊕ M')) z₂ :=
  hz.exists_sum

end Components

section TwoPoints

open scoped Manifold
open Module CategoryTheory Simplicial Opposite AlgebraicTopology

/-- **Two points.**  On the disjoint union of two copies of the point `ℝ⁰`, both with the
positive orientation, the sum of the two points is a fundamental cycle. -/
theorem isFundamentalCycle_twoPoints
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (EuclideanSpace ℝ (Fin 0))) :
    IsFundamentalCycle
      ((Orientation.ofModel (𝓡 0) b.orientation).sum (Orientation.ofModel (𝓡 0) b.orientation))
      (singularChainPush 0
          (ContinuousMap.sumInl :
            C(EuclideanSpace ℝ (Fin 0), EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)))
          (Finsupp.single
            ((TopCat.toSSetObjEquiv (TopCat.of (EuclideanSpace ℝ (Fin 0))) (op ⦋0⦌)).symm
              (ContinuousMap.const _ 0)) 1) +
        singularChainPush 0
          (ContinuousMap.sumInr :
            C(EuclideanSpace ℝ (Fin 0), EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)))
          (Finsupp.single
            ((TopCat.toSSetObjEquiv (TopCat.of (EuclideanSpace ℝ (Fin 0))) (op ⦋0⦌)).symm
              (ContinuousMap.const _ 0)) 1)) :=
  (isFundamentalCycle_sumInl_add_sumInr_iff _ _).2
    ⟨(isFundamentalCycle_euclidean_zero_iff b _).2 rfl,
      (isFundamentalCycle_euclidean_zero_iff b _).2 rfl⟩

/-- **One of two points is not enough.**  On the disjoint union of two copies of the point `ℝ⁰`
with the positive orientation, the first point alone is not a fundamental cycle: a fundamental
cycle represents the sum of the fundamental classes of all the components. -/
theorem not_isFundamentalCycle_twoPoints_inl
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (EuclideanSpace ℝ (Fin 0))) :
    ¬ IsFundamentalCycle
      ((Orientation.ofModel (𝓡 0) b.orientation).sum (Orientation.ofModel (𝓡 0) b.orientation))
      (singularChainPush 0
        (ContinuousMap.sumInl :
          C(EuclideanSpace ℝ (Fin 0), EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)))
        (Finsupp.single
          ((TopCat.toSSetObjEquiv (TopCat.of (EuclideanSpace ℝ (Fin 0))) (op ⦋0⦌)).symm
            (ContinuousMap.const _ 0)) 1)) := by
  intro h
  have h' : IsFundamentalCycle
      ((Orientation.ofModel (𝓡 0) b.orientation).sum (Orientation.ofModel (𝓡 0) b.orientation))
      (singularChainPush 0
          (ContinuousMap.sumInl :
            C(EuclideanSpace ℝ (Fin 0), EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)))
          (Finsupp.single
            ((TopCat.toSSetObjEquiv (TopCat.of (EuclideanSpace ℝ (Fin 0))) (op ⦋0⦌)).symm
              (ContinuousMap.const _ 0)) 1) +
        singularChainPush 0
          (ContinuousMap.sumInr :
            C(EuclideanSpace ℝ (Fin 0), EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0)))
          0) := by
    rwa [map_zero, add_zero]
  have h0 := ((isFundamentalCycle_euclidean_zero_iff b 0).1
    ((isFundamentalCycle_sumInl_add_sumInr_iff _ _).1 h').2).symm
  exact one_ne_zero (Finsupp.single_eq_zero.1 h0)

/-- The same for the simplex at the first of the two points. -/
theorem not_isFundamentalCycle_twoPoints_single
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (EuclideanSpace ℝ (Fin 0))) :
    ¬ IsFundamentalCycle
      ((Orientation.ofModel (𝓡 0) b.orientation).sum (Orientation.ofModel (𝓡 0) b.orientation))
      (Finsupp.single
        ((TopCat.toSSetObjEquiv
          (TopCat.of (EuclideanSpace ℝ (Fin 0) ⊕ EuclideanSpace ℝ (Fin 0))) (op ⦋0⦌)).symm
            (ContinuousMap.const _ (Sum.inl 0))) 1) := by
  have h := not_isFundamentalCycle_twoPoints_inl b
  rw [singularChainPush_single] at h
  exact h

end TwoPoints

section Closed

open scoped Manifold
open Module CategoryTheory Simplicial Opposite AlgebraicTopology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- **Closed manifolds have fundamental cycles.**  A compact Hausdorff oriented manifold without
boundary, of dimension `n`, has a fundamental cycle. -/
theorem exists_isFundamentalCycle_of_closed [T2Space M] [CompactSpace M]
    [FiniteDimensional ℝ E] [BoundarylessManifold I M] (o : Orientation I M) {n : ℕ}
    (hn : finrank ℝ E = n) : ∃ z : singularChain M n, IsFundamentalCycle o z :=
  exists_isFundamentalCycle_of_compactSpace o hn

/-- **Two fundamental cycles differ by a boundary.**  On a compact Hausdorff oriented manifold
without boundary, for fundamental cycles `a` and `b` there is a chain `c` with `∂c = a - b`. -/
theorem IsFundamentalCycle.exists_singularChainBoundary_eq_sub [T2Space M] [CompactSpace M]
    [FiniteDimensional ℝ E] [BoundarylessManifold I M] {o : Orientation I M} {n : ℕ}
    {a b : singularChain M n} (ha : IsFundamentalCycle o a) (hb : IsFundamentalCycle o b) :
    ∃ c : singularChain M (n + 1), singularChainBoundary M (n + 1) c = a - b :=
  hb.exists_boundary_eq_sub ha

end Closed

section Models

open scoped Manifold
open Module CategoryTheory Simplicial Opposite AlgebraicTopology

/-- **The standard cycle of the circle.**  On the circle `ℝ / ℤ` with its standard orientation,
the path `t ↦ t` from `0` to `1` of the real line, read in the quotient, is a fundamental
cycle. -/
theorem isFundamentalCycle_circle :
    IsFundamentalCycle (FlatTorus.orientation 1)
      (affineChain (FlatTorus.projMap 1) ![0, EuclideanSpace.single 0 1]) := by
  have hv : FlatTorus.cubeVertex (default : Equiv.Perm (Fin 1)) =
      ![0, EuclideanSpace.single 0 1] := by
    funext k
    ext j
    fin_cases k <;> fin_cases j <;> simp [FlatTorus.cubeVertex_apply]
  have hc : FlatTorus.cubeCycle 1 =
      affineChain (FlatTorus.projMap 1) ![0, EuclideanSpace.single 0 1] := by
    rw [FlatTorus.cubeCycle, Fintype.sum_unique, hv]
    simp
  rw [← hc]
  exact FlatTorus.isFundamentalCycle_cubeCycle 0

/-- **Dimension two: the torus, and the order of the edge vectors.**  On the torus `ℝ² / ℤ²`
with its standard orientation, the unit square cut along its diagonal, read in the quotient, is
a fundamental cycle: the triangle with the vertices `0, e₀, e₀ + e₁` has the coefficient `1`, its
edge vectors `e₀, e₀ + e₁` in this order being a positive basis, and the triangle with the
vertices `0, e₁, e₀ + e₁` has the coefficient `-1`, its edge vectors `e₁, e₀ + e₁` being a
negative basis.  With the edge vectors taken in the other order both signs would change. -/
theorem isFundamentalCycle_torus :
    IsFundamentalCycle (FlatTorus.orientation 2)
      (affineChain (FlatTorus.projMap 2)
          ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1] -
        affineChain (FlatTorus.projMap 2)
          ![0, EuclideanSpace.single 1 1,
            EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1]) := by
  have hu : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hv1 : FlatTorus.cubeVertex (1 : Equiv.Perm (Fin 2)) =
      ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1] := by
    have h1 : Equiv.symm (1 : Equiv.Perm (Fin 2)) = 1 := rfl
    funext k
    ext j
    fin_cases k <;> fin_cases j <;> simp [FlatTorus.cubeVertex_apply, h1]
  have hv2 : FlatTorus.cubeVertex (Equiv.swap (0 : Fin 2) 1) =
      ![0, EuclideanSpace.single 1 1, EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1] := by
    funext k
    ext j
    fin_cases k <;> fin_cases j <;> simp [FlatTorus.cubeVertex_apply]
  have hc : FlatTorus.cubeCycle 2 =
      affineChain (FlatTorus.projMap 2)
          ![0, EuclideanSpace.single 0 1, EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1] -
        affineChain (FlatTorus.projMap 2)
          ![0, EuclideanSpace.single 1 1,
            EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1] := by
    rw [FlatTorus.cubeCycle, hu, Finset.sum_pair (by decide), hv1, hv2]
    simp [sub_eq_add_neg]
  rw [← hc]
  exact FlatTorus.isFundamentalCycle_cubeCycle 1

/-- **The closed ball.**  The closed unit ball of `ℝⁿ`, `n ≥ 1`, with the orientation of `ℝⁿ`:
the singular simplex obtained from an affine simplex around the ball by the radial retraction
onto the ball is a fundamental cycle; its boundary lies in the unit sphere. -/
theorem isFundamentalCycle_closedBall (n : ℕ) [NeZero n] :
    IsFundamentalCycle (ClosedBall.orientation n) (ClosedBall.ballChain n) :=
  ClosedBall.isFundamentalCycle_ballChain n

/-- **The sphere.**  For the vertices `v` of a simplex of `ℝⁿ⁺¹` that surrounds the origin,
numbered so that the face opposite to the vertex `0` is positively oriented, the boundary of the
simplex projected radially onto the unit sphere is a fundamental cycle of `Sⁿ` with its standard
orientation. -/
theorem isFundamentalCycle_sphere (n : ℕ) {v : Fin (n + 2) → EuclideanSpace ℝ (Fin (n + 1))}
    (hv : Surrounds v)
    (hdet : 0 < (EuclideanSpace.basisFun (Fin (n + 1)) ℝ).toBasis.det (v ∘ Fin.succAbove 0)) :
    IsFundamentalCycle (sphereOrientation n) (sphereBoundaryChain v) :=
  isFundamentalCycle_sphereBoundaryChain n hv hdet

end Models

section BoundaryOfChain

open scoped Manifold
open Module CategoryTheory Simplicial Opposite AlgebraicTopology

/-- **The boundary of a fundamental chain.**  Let `W` be a compact oriented manifold whose
boundary consists of an incoming end `S` and an outgoing end `S'`, a bordism from `S` to `S'`.
The boundary of a fundamental cycle of `W` is a fundamental cycle of `S'` minus a fundamental
cycle of `S`, both read in `W`: it represents the fundamental class of the boundary of `W` with
the boundary orientation. -/
theorem IsFundamentalCycle.exists_boundary_eq_ends {m : ℕ}
    {S S' : BordismB.ClosedOrientedManifold m} (W : BordismB S S')
    {w : singularChain W.carrier (m + 1)} (hw : IsFundamentalCycle W.orientation w) :
    ∃ (y : singularChain S.carrier m) (y' : singularChain S'.carrier m),
      IsFundamentalCycle S.orientation y ∧ IsFundamentalCycle S'.orientation y' ∧
        singularChainBoundary W.carrier (m + 1) w =
          singularChainPush m W.outEnd y' - singularChainPush m W.inEnd y :=
  W.exists_isFundamentalCycle_ends hw

/-- **Fundamental cycles relative to the boundary differ by a boundary and a chain in the
boundary.**  Two fundamental cycles `w`, `w'` of a bordism `W` satisfy `∂b = w' - w - c` for a
chain `b` and a chain `c` carried by the boundary of `W`: they represent one class of `W`
relative to its boundary. -/
theorem IsFundamentalCycle.exists_boundary_eq_sub_sub_of_bordism {m : ℕ}
    {S S' : BordismB.ClosedOrientedManifold m} (W : BordismB S S')
    {w w' : singularChain W.carrier (m + 1)} (hw : IsFundamentalCycle W.orientation w)
    (hw' : IsFundamentalCycle W.orientation w') :
    ∃ (b : singularChain W.carrier (m + 1 + 1)) (c : singularChain W.carrier (m + 1)),
      c ∈ singularChainsIn W.carrier ((𝓡∂ (m + 1)).boundary W.carrier) (m + 1) ∧
        singularChainBoundary W.carrier (m + 1 + 1) b = w' - w - c :=
  W.exists_boundary_eq_sub_sub rfl hw hw'

end BoundaryOfChain

section Maps

open scoped Manifold ContDiff
open Module CategoryTheory Simplicial Opposite AlgebraicTopology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M M' : Type} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace M'] [ChartedSpace H M']
  [IsManifold I ∞ M] [IsManifold I ∞ M']

/-- **Images under orientation-preserving diffeomorphisms.**  The image of a fundamental cycle
under an orientation-preserving diffeomorphism is a fundamental cycle of the target. -/
theorem IsFundamentalCycle.singularChainPush_diffeomorph {o : Orientation I M}
    {o' : Orientation I M'} {n : ℕ} {z : singularChain M n} (hz : IsFundamentalCycle o z)
    (ψ : M ≃ₘ^∞⟮I, I⟯ M') (hψ : o.Preserves o' ψ) :
    IsFundamentalCycle o' (singularChainPush n ⟨ψ, ψ.continuous⟩ z) :=
  hz.push_diffeomorph ψ hψ

end Maps

section Cobordisms

open scoped Manifold
open Module CategoryTheory Simplicial Opposite AlgebraicTopology

/-- **The cylinder.**  For a fundamental cycle `b` of a closed oriented manifold `M` there is a
fundamental cycle `B` of the cylinder `[0, 1] × M` whose boundary is `b` on the end `{1} × M`
minus `b` on the end `{0} × M`. -/
theorem exists_isFundamentalCycle_cylinder {m : ℕ} (M : BordismB.ClosedOrientedManifold m)
    {b : singularChain M.carrier m} (hb : IsFundamentalCycle M.orientation b) :
    ∃ B : singularChain (BordismB.cylinder M).carrier (m + 1),
      IsFundamentalCycle (BordismB.cylinder M).orientation B ∧
        singularChainBoundary (BordismB.cylinder M).carrier (m + 1) B =
          singularChainPush m (BordismB.cylinder M).outEnd b -
            singularChainPush m (BordismB.cylinder M).inEnd b :=
  BordismB.exists_isFundamentalCycle_boundary_eq (BordismB.cylinder M) hb hb

/-- **Fundamental cycles with the same boundary.**  Two fundamental cycles `x`, `x'` of a
bordism with `∂x = ∂x'` differ by a boundary: `x' - x = ∂c` for some chain `c`. -/
theorem IsFundamentalCycle.exists_boundary_eq_sub_of_boundary_eq {m : ℕ}
    {S S' : BordismB.ClosedOrientedManifold m} (W : BordismB S S')
    {x x' : singularChain W.carrier (m + 1)} (hx : IsFundamentalCycle W.orientation x)
    (hx' : IsFundamentalCycle W.orientation x')
    (h : singularChainBoundary W.carrier (m + 1) x = singularChainBoundary W.carrier (m + 1) x') :
    ∃ c : singularChain W.carrier (m + 2), singularChainBoundary W.carrier (m + 2) c = x' - x :=
  W.exists_boundary_eq_sub hx hx' h

/-- **Gluing.**  Let the bordism `X` be glued from `W₁` and `W₂` along their common end.  If
`B₁`, `B₂` are fundamental cycles of `W₁`, `W₂` with `∂B₁ = b' - b` and `∂B₂ = b'' - b'`, then
the sum of their images is a fundamental cycle of `X`. -/
theorem isFundamentalCycle_gluing {m : ℕ} {S S' S'' : BordismB.ClosedOrientedManifold m}
    {W₁ : BordismB S S'} {W₂ : BordismB S' S''} {X : BordismB S S''}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier}
    (h : BordismB.IsGluing W₁ W₂ X j₁ j₂) {B₁ : singularChain W₁.carrier (m + 1)}
    {B₂ : singularChain W₂.carrier (m + 1)} (hB₁ : IsFundamentalCycle W₁.orientation B₁)
    (hB₂ : IsFundamentalCycle W₂.orientation B₂) {b : singularChain S.carrier m}
    {b' : singularChain S'.carrier m} {b'' : singularChain S''.carrier m}
    (h₁ : singularChainBoundary W₁.carrier (m + 1) B₁ =
      singularChainPush m W₁.outEnd b' - singularChainPush m W₁.inEnd b)
    (h₂ : singularChainBoundary W₂.carrier (m + 1) B₂ =
      singularChainPush m W₂.outEnd b'' - singularChainPush m W₂.inEnd b') :
    IsFundamentalCycle X.orientation
      (singularChainPush (m + 1) ⟨j₁, h.continuous_left⟩ B₁ +
        singularChainPush (m + 1) ⟨j₂, h.continuous_right⟩ B₂) :=
  (h.isFundamentalCycle hB₁ hB₂ h₁ h₂).1

/-- **Bordisms have fundamental cycles.**  Every bordism has a fundamental cycle whose boundary is
a fundamental cycle of the outgoing end minus one of the incoming end. -/
theorem exists_isFundamentalCycle_bordism {m : ℕ} {S S' : BordismB.ClosedOrientedManifold m}
    (W : BordismB S S') :
    ∃ (B : singularChain W.carrier (m + 1)) (b : singularChain S.carrier m)
      (b' : singularChain S'.carrier m),
      IsFundamentalCycle W.orientation B ∧ IsFundamentalCycle S.orientation b ∧
        IsFundamentalCycle S'.orientation b' ∧ singularChainBoundary W.carrier (m + 1) B =
          singularChainPush m W.outEnd b' - singularChainPush m W.inEnd b := by
  obtain ⟨b, hb⟩ := exists_isFundamentalCycle_of_compactSpace S.orientation
    finrank_euclideanSpace_fin
  obtain ⟨b', hb'⟩ := exists_isFundamentalCycle_of_compactSpace S'.orientation
    finrank_euclideanSpace_fin
  obtain ⟨B, hB, h⟩ := BordismB.exists_isFundamentalCycle_boundary_eq W hb hb'
  exact ⟨B, b, b', hB, hb, hb', h⟩

end Cobordisms

section Generator

open scoped Manifold
open Module CategoryTheory Simplicial Opposite AlgebraicTopology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  {o : Orientation I M}

/-- **The fundamental class has infinite order.**  No non-zero multiple of a fundamental cycle of
positive degree of a non-empty manifold without boundary is a boundary. -/
theorem IsFundamentalCycle.zsmul_ne_singularChainBoundary [BoundarylessManifold I M] [Nonempty M]
    {d : ℕ} {z : singularChain M (d + 1)} (hz : IsFundamentalCycle o z) {N : ℤ} (hN : N ≠ 0)
    (w : singularChain M (d + 1 + 1)) : singularChainBoundary M (d + 1 + 1) w ≠ N • z :=
  hz.zsmul_ne_boundary hN w

/-- **The fundamental class is a primitive class with a sign.**  Of the multiples `N z` of a
fundamental cycle `z` of positive degree, on a manifold with an interior point, only `z` itself
is a fundamental cycle for the same orientation. -/
theorem IsFundamentalCycle.isFundamentalCycle_zsmul_iff {d : ℕ} {z : singularChain M (d + 1)}
    (hz : IsFundamentalCycle o z) {x : M} (hx : I.IsInteriorPoint x) {N : ℤ} :
    IsFundamentalCycle o (N • z) ↔ N = 1 :=
  hz.zsmul_iff hx

/-- **The fundamental cycles are the representatives of one homology class.**  On a closed
manifold with a fundamental cycle `z`, a chain is a fundamental cycle exactly when it is a cycle
homologous to `z`. -/
theorem IsFundamentalCycle.isFundamentalCycle_iff_exists_boundary [CompactSpace M]
    [BoundarylessManifold I M] {n : ℕ} {z z' : singularChain M n} (hz : IsFundamentalCycle o z) :
    IsFundamentalCycle o z' ↔ singularChainBoundary M n z' = 0 ∧
      ∃ c : singularChain M (n + 1), singularChainBoundary M (n + 1) c = z' - z :=
  isFundamentalCycle_iff_homologous hz

/-- **The fundamental class generates.**  On a connected closed manifold every cycle in the
degree of a fundamental cycle `z`, if that degree is positive, is homologous to a multiple of
`z`. -/
theorem IsFundamentalCycle.exists_zsmul_homologous [CompactSpace M] [ConnectedSpace M]
    [BoundarylessManifold I M] {d : ℕ} {z c : singularChain M (d + 1)}
    (hz : IsFundamentalCycle o z) (hc : singularChainBoundary M (d + 1) c = 0) :
    ∃ (m : ℤ) (w : singularChain M (d + 1 + 1)),
      singularChainBoundary M (d + 1 + 1) w = c - m • z :=
  hz.exists_boundary_eq_sub_zsmul hc

/-- **A fundamental cycle determines the orientation's sign**: on a manifold with an interior
point it is no fundamental cycle for the opposite orientation. -/
theorem IsFundamentalCycle.not_isFundamentalCycle_neg {d : ℕ} {z : singularChain M (d + 1)}
    (hz : IsFundamentalCycle o z) {x : M} (hx : I.IsInteriorPoint x) :
    ¬ IsFundamentalCycle (-o) z :=
  hz.not_neg_orientation hx

/-- **Only compact manifolds have fundamental cycles**, in positive dimension. -/
theorem IsFundamentalCycle.compactSpace_of_exists {d : ℕ}
    (h : ∃ z : singularChain M (d + 1), IsFundamentalCycle o z) : CompactSpace M :=
  h.elim fun _ hz => hz.compactSpace

/-- **The point has no fundamental cycle of degree one**: every `1`-chain of the point is a
boundary, and a fundamental class of positive degree is none. -/
theorem not_isFundamentalCycle_euclidean_zero_one
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (EuclideanSpace ℝ (Fin 0)))
    (z : singularChain (EuclideanSpace ℝ (Fin 0)) 1) :
    ¬ IsFundamentalCycle (Orientation.ofModel (𝓡 0) b.orientation) z := by
  intro hz
  let f : (TopCat.toSSet.obj (TopCat.of (EuclideanSpace ℝ (Fin 0)))) _⦋2⦌ :=
    (TopCat.toSSetObjEquiv (TopCat.of (EuclideanSpace ℝ (Fin 0))) (op ⦋2⦌)).symm
      (ContinuousMap.const _ 0)
  have hs1 := subsingleton_singularSimplex (E := EuclideanSpace ℝ (Fin 0)) 1
  let σ := (TopCat.toSSet.obj (TopCat.of (EuclideanSpace ℝ (Fin 0)))).δ (0 : Fin 3) f
  have hz' : z = Finsupp.single σ (z σ) := by
    ext s
    rw [Subsingleton.elim s σ, Finsupp.single_eq_same]
  refine hz.zsmul_ne_singularChainBoundary one_ne_zero (Finsupp.single f (z σ)) ?_
  rw [one_smul]
  conv_rhs => rw [hz']
  rw [singularChainBoundary_single_succ, Fin.sum_univ_three,
    Subsingleton.elim ((TopCat.toSSet.obj (TopCat.of (EuclideanSpace ℝ (Fin 0)))).δ 1 f) σ,
    Subsingleton.elim ((TopCat.toSSet.obj (TopCat.of (EuclideanSpace ℝ (Fin 0)))).δ 2 f) σ]
  simp [σ]

/-- The constant `1`-simplex of the point, with coefficient `1`, is not a fundamental cycle,
although its boundary vanishes. -/
theorem not_isFundamentalCycle_euclidean_zero_constant_segment
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ (EuclideanSpace ℝ (Fin 0))) :
    ¬ IsFundamentalCycle (Orientation.ofModel (𝓡 0) b.orientation)
      (Finsupp.single
        ((TopCat.toSSetObjEquiv (TopCat.of (EuclideanSpace ℝ (Fin 0))) (op ⦋1⦌)).symm
          (ContinuousMap.const _ 0)) 1) :=
  not_isFundamentalCycle_euclidean_zero_one b _

/-- **The circle.**  Twice the standard cycle of the circle is not a fundamental cycle. -/
theorem not_isFundamentalCycle_two_zsmul_circle :
    ¬ IsFundamentalCycle (FlatTorus.orientation 1)
      ((2 : ℤ) • affineChain (FlatTorus.projMap 1) ![0, EuclideanSpace.single 0 1]) := by
  intro h
  have := (isFundamentalCycle_circle.isFundamentalCycle_zsmul_iff (d := 0) (x := 0)
    BoundarylessManifold.isInteriorPoint).1 h
  norm_num at this

end Generator

section SphereAsBoundary

open scoped Manifold
open Module CategoryTheory Simplicial Opposite AlgebraicTopology

/-- The vertices of the simplex around the ball surround the origin. -/
theorem surrounds_bigVertex (m : ℕ) : Surrounds (ClosedBall.bigVertex (m + 1)) := by
  refine ⟨⟨fun _ => 1, fun _ => one_pos, by simp only [one_smul]; exact ClosedBall.sum_bigVertex⟩,
    ?_⟩
  rw [eq_top_iff, ← (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  have hc : ((m + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have h : EuclideanSpace.single i (1 : ℝ) = (((m + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ))⁻¹ •
      (ClosedBall.bigVertex (m + 1) i.succ - ClosedBall.bigVertex (m + 1) 0) := by
    rw [ClosedBall.bigVertex_succ_sub_zero, inv_smul_smul₀ hc]
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, h]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _
    (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩))

/-- The face of the simplex around the ball opposite its first vertex is positively oriented,
as seen from the origin. -/
theorem det_bigVertex_pos (m : ℕ) : 0 < (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis.det
    (ClosedBall.bigVertex (m + 1) ∘ Fin.succAbove 0) := by
  set B := (EuclideanSpace.basisFun (Fin (m + 1)) ℝ).toBasis
  set c : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) with hc
  set N : ℝ := ((m + 1 : ℕ) : ℝ)
  have hN : N = (m : ℝ) + 1 := by simp [N]
  have hM : B.toMatrix (ClosedBall.bigVertex (m + 1) ∘ Fin.succAbove 0) =
      c • (1 + Matrix.replicateCol (Fin 1) (fun _ => -(N / c)) *
        Matrix.replicateRow (Fin 1) (fun _ => (1 : ℝ))) := by
    ext i j
    have hc0 : c ≠ 0 := by positivity
    simp only [Basis.toMatrix_apply, B, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, Function.comp_apply, Fin.succAbove_zero,
      ClosedBall.bigVertex_apply, Fin.succ_inj, Matrix.smul_apply, Matrix.add_apply,
      Matrix.mul_apply, Matrix.replicateCol_apply, Matrix.replicateRow_apply,
      Matrix.one_apply, smul_eq_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      one_smul, mul_one]
    by_cases h : i = j
    · subst h
      simp only [if_true]
      field_simp
      ring
    · rw [if_neg (Ne.symm h), if_neg h]
      field_simp
      ring
  rw [Basis.det_apply, hM, Matrix.det_smul]
  refine mul_pos (by positivity) ?_
  refine lt_of_lt_of_eq ?_ (Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Fin 1)
    (fun _ : Fin (m + 1) => -(N / c)) (fun _ => (1 : ℝ))).symm
  simp only [dotProduct, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hNpos : 0 < N := by positivity
  rw [hc]
  field_simp
  nlinarith

/-- The inclusion of the unit sphere in the closed unit ball, as a continuous map. -/
noncomputable def sphereToBall (m : ℕ) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1, ClosedBall (m + 1)) where
  toFun p := ClosedBall.mk p.1 (mem_sphere_zero_iff_norm.1 p.2).le
  continuous_toFun := ClosedBall.isEmbedding_val.continuous_iff.2 continuous_subtype_val

/-- **The sphere is oriented as the boundary of the ball.**  The boundary of the fundamental cycle
of the closed ball is, in the ball, a fundamental cycle of the sphere with its standard
orientation. -/
theorem singularChainBoundary_closedBall (m : ℕ) :
    ∃ z : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) m,
      IsFundamentalCycle (sphereOrientation m) z ∧
        singularChainBoundary (ClosedBall (m + 1)) (m + 1) (ClosedBall.ballChain (m + 1)) =
          singularChainPush m (sphereToBall m) z := by
  refine ⟨sphereBoundaryChain (ClosedBall.bigVertex (m + 1)),
    isFundamentalCycle_sphere m (surrounds_bigVertex m) (det_bigVertex_pos m), ?_⟩
  have hne : ∀ (j : Fin (m + 2)) (t : stdSimplex ℝ (Fin (m + 1))),
      SingularSimplex.toMap (affSimplex (ClosedBall.bigVertex (m + 1) ∘ j.succAbove)) t ≠ 0 :=
    fun j t => by
      rw [toMap_affSimplex]
      exact (surrounds_bigVertex m).sum_smul_succAbove_ne_zero finrank_euclideanSpace_fin j t
  rw [sphereBoundaryChain_eq_sum _ hne, map_sum, ClosedBall.ballChain,
    singularChainBoundary_single_succ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [singularChainPush_single, Finsupp.smul_single, smul_eq_mul, mul_one]
  congr 1
  refine SingularSimplex.ext_toMap fun t => ClosedBall.ext ?_
  have h := SingularSimplex.affine_map (ClosedBall.bigVertex (m + 1)) j.succAbove t
  rw [SingularSimplex.affine_apply, SingularSimplex.affine_apply] at h
  have h1 : ∃ k, (stdSimplex.map j.succAbove t : Fin (m + 2) → ℝ) k = 0 :=
    ⟨j, stdSimplex_map_apply_eq_zero _ t j fun k => Fin.succAbove_ne j k⟩
  rw [SingularSimplex.δ_ofMap, SingularSimplex.toMap_ofMap]
  change ClosedBall.radialRetraction
      (∑ k, (stdSimplex.map j.succAbove t : Fin (m + 2) → ℝ) k • ClosedBall.bigVertex (m + 1) k) =
    (SingularSimplex.toMap (radialSimplex (affSimplex
      (ClosedBall.bigVertex (m + 1) ∘ j.succAbove)) (hne j)) t : EuclideanSpace ℝ (Fin (m + 1)))
  rw [ClosedBall.radialRetraction_of_one_le (ClosedBall.one_le_norm_sum_smul_bigVertex _ h1),
    toMap_radialSimplex, toMap_affSimplex, h]

end SphereAsBoundary

section Links

open scoped Manifold
open AlgebraicTopology BordismB TopManifold

/-- **Link to orientations by generators.**  For a closed oriented smooth manifold there is exactly
one family `μ` of generators of the groups `H_m(M, M ∖ {x}; ℤ)` such that the fundamental cycles are
the cycles, in the singular chain complex, that represent `μ_x` at every point `x`. -/
theorem existsUnique_rOrientation_isFundamentalCycle_iff {m : ℕ} (Y : ClosedOrientedManifold m) :
    ∃! μ : ROrientation ℤ m Y.carrier, ∀ z : singularChain Y.carrier m,
      Manifold.IsFundamentalCycle Y.orientation z ↔
        ∃ c : OrientationFundamentalCycle μ,
          c.chain = ((singularChainMap ℤ (toUniv Y.carrier)).f m).hom
            ((singularChainLinearEquivFinsupp ℤ Y.carrier m).symm z) :=
  SharedLemmasB.TopologicalFundamentalCycles.existsUnique_isFundamentalCycle_iff Y

/-- **Link to cycles that generate the local homology.**  On a closed orientable smooth manifold a
cycle generates the groups `H_m(M, M ∖ {x}; ℤ)` at all points `x` exactly when it is a fundamental
cycle for exactly one orientation of the tangent spaces. -/
theorem existsUnique_orientation_isFundamentalCycle_iff {m : ℕ} (Y : ClosedOrientedManifold m)
    (z : singularChain Y.carrier m) :
    (∃! o : Manifold.Orientation (𝓡 m) Y.carrier, Manifold.IsFundamentalCycle o z) ↔
      TopManifold.IsFundamentalCycle z := by
  rw [Published2.FundamentalChain.isFundamentalCycle_iff]
  constructor
  · rintro ⟨o, ho, -⟩
    obtain ⟨μ, hμ, -⟩ :=
      Checks.FundamentalOrientation.existsUnique_rOrientation { Y with orientation := o }
    exact ⟨ho.boundary_eq_zero, μ,
      (Checks.FundamentalOrientation.isFundamentalClass_iff_relChainClass
        { Y with orientation := o } ho μ).1 hμ⟩
  · rintro ⟨hb, μ, hμ⟩
    obtain ⟨o, ho, huniq⟩ := Checks.FundamentalOrientation.existsUnique_orientation Y μ
    refine ⟨o, ?_, fun o' ho' => huniq o' ?_⟩
    · exact (ClosedOrientedManifold.cycleClass_eq_fundamentalClass_iff
        { Y with orientation := o } hb).1
        ((Checks.FundamentalOrientation.isFundamentalClass_iff { Y with orientation := o } ho _).1
          ((Checks.FundamentalOrientation.isFundamentalClass_cycleClass_iff hb μ).2 hμ))
    · exact (Checks.FundamentalOrientation.isFundamentalClass_iff_relChainClass
        { Y with orientation := o' } ho' μ).2 hμ

end Links

end Manifold
