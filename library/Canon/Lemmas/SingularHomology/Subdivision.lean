import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Abel
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Archimedean.Basic
import Canon.Lemmas.SingularHomology.IntegralChains
import Mathlib.AlgebraicTopology.SingularSet

/-!
# Barycentric subdivision of singular chains and the theorem on small simplices

This file builds the chain-level input to the theorem on small simplices, in four steps.

* `TupleComplex`: the complex of ordered tuples of a type, its cone contraction, and the abstract
  subdivision operator `TupleComplex.sd` with its homotopy `TupleComplex.hty`; pure algebra
  over `ℤ`.
* Affine maps between standard simplices (`SingularSubdivision.affine`), barycentres, and the
  mesh estimate: the tuples occurring in the `m`-fold barycentric subdivision of the vertex tuple
  of `Δⁿ` have mesh at most `(n / (n + 1)) ^ m`
  (`SingularSubdivision.chainMeshLE_sd_iterate_vertices`).
* Barycentric subdivision `SingularSubdivision.Sd` of integral singular chains, taken as finitely
  supported integer functions on continuous maps from standard simplices, and the operator
  `SingularSubdivision.Th` with `∂ Th + Th ∂ = 1 - Sd`.
* For a family `𝒰` of subsets whose interiors cover the space, the operator
  `SingularSubdivision.hop 𝒰 n` from `n`-chains to `(n + 1)`-chains, which vanishes on small
  simplices and for which `1 - ∂ hop - hop ∂` takes values in chains of small simplices; and the
  same operator on the integral chains of Mathlib's singular simplicial set `TopCat.toSSet.obj X`
  (`SingularSubdivision.exists_homotopy_operator`).
-/

section

/-!
## The complex of ordered tuples, cones and subdivision

For a type `V` the free abelian groups on the ordered `k`-tuples of elements of `V` form an
augmented chain complex: the boundary of a tuple is the alternating sum of the tuples obtained by
omitting one entry, and the empty tuple spans the augmentation term.  Prepending a fixed point
`b` is a contraction (`TupleComplex.bdry_cone`), from which `∂ ∘ ∂ = 0` follows by induction.

Given any choice of a centre for each non-empty tuple, the subdivision operator `sd` replaces a
tuple by the cone from its centre over the subdivision of its boundary.  It is a chain map, and
the operator `hty` is a chain homotopy from `sd` to the identity.  Both are natural for maps that
respect the centres.  With `V` a convex set and barycentres as centres this is the algebra
behind barycentric subdivision of singular chains; the geometry is done in the next parts.

This part is elementary algebra over `ℤ`; there is no topology.
-/

namespace TupleComplex

open Finsupp

variable {V W : Type*}

/-- Integral chains on ordered `k`-tuples of elements of `V`. -/
abbrev Chain (V : Type*) (k : ℕ) : Type _ := (Fin k → V) →₀ ℤ

/-- Two linear maps out of the chains on tuples agree if they agree on every single tuple. -/
theorem hom_ext {k : ℕ} {M : Type*} [AddCommGroup M] {f g : Chain V k →ₗ[ℤ] M}
    (h : ∀ v : Fin k → V, f (single v 1) = g (single v 1)) : f = g := by
  apply Finsupp.lhom_ext
  intro v n
  have hn : (single v n : Chain V k) = n • single v 1 := by simp
  rw [hn, map_smul, map_smul, h]

/-- The boundary of a tuple: the alternating sum over the entries of the tuple with that entry
left out. -/
noncomputable def bdry (V : Type*) (k : ℕ) : Chain V (k + 1) →ₗ[ℤ] Chain V k :=
  ∑ i : Fin (k + 1),
    ((-1 : ℤ) ^ (i : ℕ)) • lmapDomain ℤ ℤ fun v : Fin (k + 1) → V => v ∘ i.succAbove

/-- The boundary of a single tuple. -/
theorem bdry_single {k : ℕ} (v : Fin (k + 1) → V) :
    bdry V k (single v 1) =
      ∑ i : Fin (k + 1), ((-1 : ℤ) ^ (i : ℕ)) • single (v ∘ i.succAbove) 1 := by
  simp [bdry, LinearMap.sum_apply, lmapDomain_apply, mapDomain_single]

/-- The cone from a point `b`: prepend `b` to every tuple. -/
noncomputable def cone (b : V) (k : ℕ) : Chain V k →ₗ[ℤ] Chain V (k + 1) :=
  lmapDomain ℤ ℤ fun v : Fin k → V => (Fin.cons b v : Fin (k + 1) → V)

/-- The cone of a single tuple. -/
theorem cone_single (b : V) {k : ℕ} (v : Fin k → V) :
    cone b k (single v 1) = single (Fin.cons b v : Fin (k + 1) → V) 1 := by
  simp [cone, lmapDomain_apply, mapDomain_single]

/-- The cone is a contraction in positive degrees, as an identity of linear maps. -/
theorem bdry_comp_cone (b : V) (k : ℕ) :
    bdry V (k + 1) ∘ₗ cone b (k + 1) = LinearMap.id - cone b k ∘ₗ bdry V k := by
  refine hom_ext fun v => ?_
  simp only [LinearMap.comp_apply, cone_single, bdry_single, LinearMap.sub_apply,
    LinearMap.id_apply, map_sum, map_smul]
  rw [Fin.sum_univ_succ]
  have h0 : (Fin.cons b v : Fin (k + 2) → V) ∘ (0 : Fin (k + 2)).succAbove = v := by
    funext j
    simp
  have hs : ∀ i : Fin (k + 1), (Fin.cons b v : Fin (k + 2) → V) ∘ i.succ.succAbove
      = Fin.cons b (v ∘ i.succAbove) := by
    intro i
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp
    · simp
  simp only [h0, hs, Fin.val_zero, pow_zero, one_smul, Fin.val_succ, pow_succ]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

/-- The cone is a contraction in positive degrees: `∂ (b * c) = c - b * ∂ c`. -/
theorem bdry_cone (b : V) (k : ℕ) (c : Chain V (k + 1)) :
    bdry V (k + 1) (cone b (k + 1) c) = c - cone b k (bdry V k c) := by
  simpa using LinearMap.congr_fun (bdry_comp_cone b k) c

/-- In degree zero the cone inverts the augmentation: `∂ (b * c) = c` for multiples `c` of the
empty tuple. -/
theorem bdry_cone_zero (b : V) (c : Chain V 0) : bdry V 0 (cone b 0 c) = c := by
  suffices h : bdry V 0 ∘ₗ cone b 0 = LinearMap.id by
    simpa using LinearMap.congr_fun h c
  refine hom_ext fun v => ?_
  simp only [LinearMap.comp_apply, cone_single, bdry_single, LinearMap.id_apply]
  simp

/-- Every non-empty tuple is the cone from its first entry over its tail. -/
theorem single_eq_cone {k : ℕ} (v : Fin (k + 1) → V) :
    (single v 1 : Chain V (k + 1)) = cone (v 0) k (single (Fin.tail v) 1) := by
  rw [cone_single, Fin.cons_self_tail]

/-- The boundary squares to zero. -/
theorem bdry_comp_bdry (V : Type*) (k : ℕ) : bdry V k ∘ₗ bdry V (k + 1) = 0 := by
  induction k with
  | zero =>
    refine hom_ext fun v => ?_
    rw [single_eq_cone v]
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [bdry_cone, map_sub, bdry_cone_zero, sub_self]
  | succ k ih =>
    refine hom_ext fun v => ?_
    rw [single_eq_cone v]
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [bdry_cone, map_sub, bdry_cone, sub_sub_cancel]
    have := LinearMap.congr_fun ih (single (Fin.tail v) 1)
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at this
    rw [this, map_zero]

/-- The boundary of a boundary vanishes. -/
theorem bdry_bdry {k : ℕ} (c : Chain V (k + 2)) : bdry V k (bdry V (k + 1) c) = 0 :=
  LinearMap.congr_fun (bdry_comp_bdry V k) c

/-- The map on chains induced by a map of the underlying types, applied entrywise. -/
noncomputable def map (φ : V → W) (k : ℕ) : Chain V k →ₗ[ℤ] Chain W k :=
  lmapDomain ℤ ℤ fun v : Fin k → V => φ ∘ v

/-- The induced map on a single tuple. -/
theorem map_single (φ : V → W) {k : ℕ} (v : Fin k → V) :
    map φ k (single v 1) = single (φ ∘ v) 1 := by
  simp [map, lmapDomain_apply, mapDomain_single]

/-- Induced maps commute with the boundary. -/
theorem map_bdry (φ : V → W) (k : ℕ) (c : Chain V (k + 1)) :
    map φ k (bdry V k c) = bdry W k (map φ (k + 1) c) := by
  suffices h : map φ k ∘ₗ bdry V k = bdry W k ∘ₗ map φ (k + 1) from LinearMap.congr_fun h c
  refine hom_ext fun v => ?_
  simp only [LinearMap.comp_apply, bdry_single, map_single, map_sum, map_smul]
  rfl

/-- Induced maps commute with cones. -/
theorem map_cone (φ : V → W) (b : V) (k : ℕ) (c : Chain V k) :
    map φ (k + 1) (cone b k c) = cone (φ b) k (map φ k c) := by
  suffices h : map φ (k + 1) ∘ₗ cone b k = cone (φ b) k ∘ₗ map φ k from LinearMap.congr_fun h c
  refine hom_ext fun v => ?_
  simp only [LinearMap.comp_apply, cone_single, map_single]
  congr 1
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;> simp

section Subdivision

variable (ctr : ∀ k : ℕ, (Fin (k + 1) → V) → V)

/-- The subdivision operator for a choice `ctr` of centres: a non-empty tuple is sent to the
cone from its centre over the subdivision of its boundary; the empty tuple is fixed. -/
noncomputable def sd : ∀ k : ℕ, Chain V k →ₗ[ℤ] Chain V k
  | 0 => LinearMap.id
  | k + 1 => Finsupp.linearCombination ℤ fun v : Fin (k + 1) → V =>
      cone (ctr k v) k (sd k (bdry V k (single v 1)))

/-- Subdivision fixes the multiples of the empty tuple. -/
theorem sd_zero : sd ctr 0 = LinearMap.id := rfl

/-- Subdivision of a single non-empty tuple. -/
theorem sd_single {k : ℕ} (v : Fin (k + 1) → V) :
    sd ctr (k + 1) (single v 1) = cone (ctr k v) k (sd ctr k (bdry V k (single v 1))) := by
  simp [sd, linearCombination_single]

/-- Subdivision commutes with the boundary, as an identity of linear maps. -/
theorem bdry_comp_sd (k : ℕ) : bdry V k ∘ₗ sd ctr (k + 1) = sd ctr k ∘ₗ bdry V k := by
  induction k with
  | zero =>
    refine hom_ext fun v => ?_
    simp only [LinearMap.comp_apply, sd_single, bdry_cone_zero]
  | succ k ih =>
    refine hom_ext fun v => ?_
    simp only [LinearMap.comp_apply, sd_single, bdry_cone]
    have h1 := LinearMap.congr_fun ih (bdry V (k + 1) (single v 1))
    simp only [LinearMap.comp_apply] at h1
    rw [h1, bdry_bdry, map_zero, map_zero, sub_zero]

/-- Subdivision commutes with the boundary. -/
theorem bdry_sd (k : ℕ) (c : Chain V (k + 1)) :
    bdry V k (sd ctr (k + 1) c) = sd ctr k (bdry V k c) :=
  LinearMap.congr_fun (bdry_comp_sd ctr k) c

/-- The homotopy between subdivision and the identity: zero on the empty tuple, and on a
non-empty tuple `v` the cone from its centre over `v - hty (∂ v)`. -/
noncomputable def hty : ∀ k : ℕ, Chain V k →ₗ[ℤ] Chain V (k + 1)
  | 0 => 0
  | k + 1 => Finsupp.linearCombination ℤ fun v : Fin (k + 1) → V =>
      cone (ctr k v) (k + 1) (single v 1 - hty k (bdry V k (single v 1)))

/-- The homotopy vanishes on multiples of the empty tuple. -/
theorem hty_zero : hty ctr 0 = 0 := rfl

/-- The homotopy on a single non-empty tuple. -/
theorem hty_single {k : ℕ} (v : Fin (k + 1) → V) :
    hty ctr (k + 1) (single v 1)
      = cone (ctr k v) (k + 1) (single v 1 - hty ctr k (bdry V k (single v 1))) := by
  simp [hty, linearCombination_single]

/-- The homotopy formula in the lowest degree. -/
theorem bdry_hty_zero (c : Chain V 1) :
    bdry V 1 (hty ctr 1 c) = c - sd ctr 1 c := by
  suffices h : bdry V 1 ∘ₗ hty ctr 1 = LinearMap.id - sd ctr 1 by
    simpa using LinearMap.congr_fun h c
  refine hom_ext fun v => ?_
  simp only [LinearMap.comp_apply, hty_single, sd_single, bdry_cone, hty_zero, sd_zero,
    LinearMap.zero_apply, sub_zero, LinearMap.sub_apply, LinearMap.id_apply]

/-- An auxiliary step: if `∂ T y = y - S y` for the boundary `y` of a tuple `v`, then the homotopy
formula holds on `v`. -/
theorem bdry_hty_single_aux (k : ℕ) (v : Fin (k + 2) → V)
    (h : bdry V (k + 1) (hty ctr (k + 1) (bdry V (k + 1) (single v 1)))
      = bdry V (k + 1) (single v 1) - sd ctr (k + 1) (bdry V (k + 1) (single v 1))) :
    bdry V (k + 2) (hty ctr (k + 2) (single v 1)) + hty ctr (k + 1) (bdry V (k + 1) (single v 1))
      = single v 1 - sd ctr (k + 2) (single v 1) := by
  rw [hty_single, bdry_cone, map_sub, h, sub_sub_cancel, sd_single]
  abel

/-- The homotopy formula `∂ T + T ∂ = 1 - S`, as an identity of linear maps. -/
theorem bdry_comp_hty (k : ℕ) :
    bdry V (k + 2) ∘ₗ hty ctr (k + 2) + hty ctr (k + 1) ∘ₗ bdry V (k + 1)
      = LinearMap.id - sd ctr (k + 2) := by
  induction k with
  | zero =>
    refine hom_ext fun v => ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    exact bdry_hty_single_aux ctr 0 v (bdry_hty_zero ctr _)
  | succ k ih =>
    refine hom_ext fun v => ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
    refine bdry_hty_single_aux ctr (k + 1) v ?_
    have h1 := LinearMap.congr_fun ih (bdry V (k + 2) (single v 1))
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
      LinearMap.id_apply, bdry_bdry, map_zero, add_zero] at h1
    exact h1

/-- The homotopy formula `∂ T + T ∂ = 1 - S`. -/
theorem bdry_hty (k : ℕ) (c : Chain V (k + 2)) :
    bdry V (k + 2) (hty ctr (k + 2) c) + hty ctr (k + 1) (bdry V (k + 1) c)
      = c - sd ctr (k + 2) c := by
  simpa using LinearMap.congr_fun (bdry_comp_hty ctr k) c

end Subdivision

section Naturality

variable (ctrV : ∀ k : ℕ, (Fin (k + 1) → V) → V) (ctrW : ∀ k : ℕ, (Fin (k + 1) → W) → W)

/-- Subdivision is natural for maps that respect the centres, as an identity of linear maps. -/
theorem map_comp_sd (φ : V → W) (hφ : ∀ k (v : Fin (k + 1) → V), φ (ctrV k v) = ctrW k (φ ∘ v))
    (k : ℕ) : map φ k ∘ₗ sd ctrV k = sd ctrW k ∘ₗ map φ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    refine hom_ext fun v => ?_
    simp only [LinearMap.comp_apply, sd_single, map_single, map_cone, hφ]
    have h1 := LinearMap.congr_fun ih (bdry V k (single v 1))
    simp only [LinearMap.comp_apply] at h1
    rw [h1, map_bdry, map_single]

/-- Subdivision is natural for maps that respect the centres. -/
theorem map_sd (φ : V → W) (hφ : ∀ k (v : Fin (k + 1) → V), φ (ctrV k v) = ctrW k (φ ∘ v))
    (k : ℕ) (c : Chain V k) : map φ k (sd ctrV k c) = sd ctrW k (map φ k c) :=
  LinearMap.congr_fun (map_comp_sd ctrV ctrW φ hφ k) c

/-- The homotopy is natural for maps that respect the centres, as an identity of linear maps. -/
theorem map_comp_hty (φ : V → W) (hφ : ∀ k (v : Fin (k + 1) → V), φ (ctrV k v) = ctrW k (φ ∘ v))
    (k : ℕ) : map φ (k + 1) ∘ₗ hty ctrV k = hty ctrW k ∘ₗ map φ k := by
  induction k with
  | zero => simp [hty_zero]
  | succ k ih =>
    refine hom_ext fun v => ?_
    simp only [LinearMap.comp_apply, hty_single, map_single, map_cone, hφ, map_sub]
    have h1 := LinearMap.congr_fun ih (bdry V k (single v 1))
    simp only [LinearMap.comp_apply] at h1
    rw [h1, map_bdry, map_single]

/-- The homotopy is natural for maps that respect the centres. -/
theorem map_hty (φ : V → W) (hφ : ∀ k (v : Fin (k + 1) → V), φ (ctrV k v) = ctrW k (φ ∘ v))
    (k : ℕ) (c : Chain V k) : map φ (k + 1) (hty ctrV k c) = hty ctrW k (map φ k c) :=
  LinearMap.congr_fun (map_comp_hty ctrV ctrW φ hφ k) c

end Naturality

end TupleComplex


end

section

/-!
## Affine maps between standard simplices

A tuple `v` of `k + 1` points of the standard simplex `Δⁿ` determines the affine map
`Δᵏ → Δⁿ` sending a point with barycentric coordinates `t` to `∑ i, t i • v i`.  This part
constructs that map as a continuous map (`SingularSubdivision.affine`), proves the calculus it
obeys (value at vertices, composition, the identity and the simplicial maps as special cases),
defines the barycentre of a tuple, and proves the two metric estimates behind barycentric
subdivision: a convex combination is as close to a point as the farthest vertex, and the
barycentre of `k + 1` points lies within `k / (k + 1)` of their diameter from each of them.
Distances are those of the supremum metric on `Fin (n + 1) → ℝ`.
-/

namespace SingularSubdivision

open Finset

/-- The standard topological `n`-simplex, as a type. -/
abbrev Splx (n : ℕ) : Type := stdSimplex ℝ (Fin (n + 1))

variable {n k j : ℕ}

/-- The underlying point of the affine combination: coordinates `∑ i, t i * v i l`. -/
theorem affine_mem (v : Fin (k + 1) → Splx n) (t : Splx k) :
    (fun l : Fin (n + 1) => ∑ i, t i * v i l) ∈ stdSimplex ℝ (Fin (n + 1)) := by
  refine ⟨fun l => Finset.sum_nonneg fun i _ => mul_nonneg (t.2.1 i) ((v i).2.1 l), ?_⟩
  rw [Finset.sum_comm]
  have h : ∀ i, ∑ l, t i * v i l = t i := by
    intro i
    rw [← Finset.mul_sum, stdSimplex.sum_eq_one (v i), mul_one]
  simp only [h]
  exact stdSimplex.sum_eq_one t

/-- The affine map `Δᵏ → Δⁿ` with vertices `v 0, …, v k`. -/
noncomputable def affine (v : Fin (k + 1) → Splx n) : C(Splx k, Splx n) where
  toFun t := ⟨fun l => ∑ i, t i * v i l, affine_mem v t⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun l => continuous_finsetSum _ fun i _ => ?_
    exact ((continuous_apply i).comp continuous_subtype_val).mul continuous_const

/-- Coordinates of a point of an affine simplex. -/
theorem affine_apply (v : Fin (k + 1) → Splx n) (t : Splx k) (l : Fin (n + 1)) :
    affine v t l = ∑ i, t i * v i l := rfl

/-- An affine map sends the `i`-th vertex to the `i`-th point of the tuple. -/
theorem affine_vertex (v : Fin (k + 1) → Splx n) (i : Fin (k + 1)) :
    affine v (stdSimplex.vertex i) = v i := by
  ext l
  rw [affine_apply]
  simp [Pi.single_apply]

/-- The affine map on the tuple of vertices is the identity. -/
theorem affine_vertices (t : Splx n) :
    affine (fun i : Fin (n + 1) => (stdSimplex.vertex i : Splx n)) t = t := by
  ext l
  rw [affine_apply]
  simp [Pi.single_apply]

/-- A composite of affine maps is affine. -/
theorem affine_affine (v : Fin (k + 1) → Splx n) (w : Fin (j + 1) → Splx k) (t : Splx j) :
    affine v (affine w t) = affine (fun m => affine v (w m)) t := by
  ext l
  simp only [affine_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- A composite of affine maps is affine, as an identity of continuous maps. -/
theorem affine_comp_affine (v : Fin (k + 1) → Splx n) (w : Fin (j + 1) → Splx k) :
    (affine v).comp (affine w) = affine (fun m => affine v (w m)) :=
  ContinuousMap.ext fun t => affine_affine v w t

/-- The map of standard simplices induced by a map of the vertex sets is affine. -/
theorem map_eq_affine (f : Fin (k + 1) → Fin (n + 1)) (t : Splx k) :
    stdSimplex.map f t = affine (fun i => (stdSimplex.vertex (f i) : Splx n)) t := by
  ext l
  rw [affine_apply, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  simp only [stdSimplex.vertex_coe, Pi.single_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x
  simp [eq_comm]

/-- Precomposing an affine map with a simplicial map reindexes the tuple. -/
theorem affine_map (v : Fin (k + 1) → Splx n) (f : Fin (j + 1) → Fin (k + 1)) (t : Splx j) :
    affine v (stdSimplex.map f t) = affine (v ∘ f) t := by
  rw [map_eq_affine, affine_affine]
  simp only [affine_vertex]
  rfl

/-- The barycentre of a tuple of points of a standard simplex. -/
noncomputable def bary (k : ℕ) (v : Fin (k + 1) → Splx n) : Splx n :=
  affine v stdSimplex.barycenter

/-- Coordinates of the barycentre. -/
theorem bary_apply (v : Fin (k + 1) → Splx n) (l : Fin (n + 1)) :
    bary k v l = ∑ i, ((k : ℝ) + 1)⁻¹ * v i l := by
  rw [bary, affine_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  change ((Fintype.card (Fin (k + 1)) : ℝ))⁻¹ = _
  simp

/-- Affine maps preserve barycentres. -/
theorem affine_bary (v : Fin (k + 1) → Splx n) (w : Fin (j + 1) → Splx k) :
    affine v (bary j w) = bary j (fun m => affine v (w m)) :=
  affine_affine v w _

/-- Distance in a standard simplex is the supremum distance of the coordinates. -/
theorem dist_le_iff {p q : Splx n} {r : ℝ} (hr : 0 ≤ r) :
    dist p q ≤ r ↔ ∀ l, |p l - q l| ≤ r := by
  rw [Subtype.dist_eq, dist_pi_le_iff hr]
  simp only [Real.dist_eq]
  rfl

/-- Convexity of the distance: a point of an affine simplex is at most as far from `q`,
coordinatewise, as the weighted mean of the distances of the vertices. -/
theorem abs_affine_sub_le (v : Fin (k + 1) → Splx n) (t : Splx k) (q : Splx n)
    (l : Fin (n + 1)) : |affine v t l - q l| ≤ ∑ i, t i * |v i l - q l| := by
  have h : affine v t l - q l = ∑ i, t i * (v i l - q l) := by
    rw [affine_apply]
    simp only [mul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_mul, stdSimplex.sum_eq_one t, one_mul]
  rw [h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (stdSimplex.zero_le t i)]

/-- A point of an affine simplex is within `r` of `q` if all vertices are. -/
theorem dist_affine_le (v : Fin (k + 1) → Splx n) (t : Splx k) (q : Splx n) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ i, dist (v i) q ≤ r) : dist (affine v t) q ≤ r := by
  rw [dist_le_iff hr]
  intro l
  refine (abs_affine_sub_le v t q l).trans ?_
  calc ∑ i, t i * |v i l - q l| ≤ ∑ i, t i * r :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left ((dist_le_iff hr).1 (h i) l) (t.2.1 i)
    _ = r := by rw [← Finset.sum_mul, stdSimplex.sum_eq_one t, one_mul]

/-- The barycentre of `k + 1` points of mutual distance at most `r` is within
`k / (k + 1) * r` of each of them. -/
theorem dist_bary_le (v : Fin (k + 1) → Splx n) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i m, dist (v i) (v m) ≤ r) (m : Fin (k + 1)) :
    dist (bary k v) (v m) ≤ (k : ℝ) / ((k : ℝ) + 1) * r := by
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hr' : 0 ≤ (k : ℝ) / ((k : ℝ) + 1) * r := by positivity
  rw [dist_le_iff hr']
  intro l
  refine (abs_affine_sub_le v _ (v m) l).trans ?_
  have hb : ∀ i : Fin (k + 1),
      (stdSimplex.barycenter : Splx k) i * |v i l - v m l|
        ≤ if i = m then 0 else ((k : ℝ) + 1)⁻¹ * r := by
    intro i
    have hbi : (stdSimplex.barycenter : Splx k) i = ((k : ℝ) + 1)⁻¹ := by
      change ((Fintype.card (Fin (k + 1)) : ℝ))⁻¹ = _
      simp
    rw [hbi]
    split_ifs with him
    · rw [him, sub_self, abs_zero, mul_zero]
    · exact mul_le_mul_of_nonneg_left ((dist_le_iff hr).1 (h i m) l) (by positivity)
  refine (Finset.sum_le_sum fun i _ => hb i).trans ?_
  rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.univ.filter fun i : Fin (k + 1) => ¬ i = m).card = k := by
    rw [Finset.filter_ne' Finset.univ m, Finset.card_erase_of_mem (Finset.mem_univ m)]
    simp
  rw [hc]
  field_simp
  exact le_refl _

end SingularSubdivision

/-!
## The mesh of the barycentric subdivision

The tuple complex of the standard simplex `Δⁿ`, with barycentres as centres, carries the
barycentric subdivision operator `sd bary`.  This part proves the classical estimate: if the
entries of a tuple `v` of `k + 1` points are within `r` of each other, then the entries of every
tuple that occurs in the subdivision of `v` are within `k / (k + 1) * r` of each other, and they
are convex combinations of the entries of `v`.  Iterating, the tuples in the `m`-fold subdivision
of the vertex tuple of `Δⁿ` have mesh at most `(n / (n + 1)) ^ m`.
-/

namespace SingularSubdivision

open Finsupp TupleComplex

variable {n : ℕ}

/-- The support of the image of a chain under a linear map lies in the union of the supports of
the images of the basis elements that occur in the chain. -/
theorem support_apply_subset {α β : Type*} [DecidableEq β] (f : (α →₀ ℤ) →ₗ[ℤ] (β →₀ ℤ))
    (c : α →₀ ℤ) : (f c).support ⊆ c.support.biUnion fun a => (f (single a 1)).support := by
  have hc : f c = ∑ a ∈ c.support, c a • f (single a 1) := by
    conv_lhs => rw [← Finsupp.sum_single c]
    rw [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← map_smul]
    simp
  rw [hc]
  refine (Finsupp.support_finsetSum).trans ?_
  exact Finset.biUnion_mono fun a _ => Finsupp.support_smul

/-- A tuple in the cone of a chain is a tuple of the chain with the apex prepended. -/
theorem exists_of_mem_support_cone {V : Type*} (b : V) (k : ℕ) (c : Chain V k)
    {w : Fin (k + 1) → V} (hw : w ∈ (cone b k c).support) :
    ∃ w' ∈ c.support, w = Fin.cons b w' := by
  classical
  have h := Finsupp.mapDomain_support (f := fun v : Fin k → V => (Fin.cons b v : Fin (k + 1) → V))
    (s := c) hw
  obtain ⟨w', hw', rfl⟩ := Finset.mem_image.1 h
  exact ⟨w', hw', rfl⟩

/-- The entries of a tuple are within `r` of each other. -/
def MeshLE {k : ℕ} (w : Fin k → Splx n) (r : ℝ) : Prop := ∀ i j, dist (w i) (w j) ≤ r

/-- A bound on the mesh may be weakened. -/
theorem MeshLE.mono {k : ℕ} {w : Fin k → Splx n} {r s : ℝ} (h : MeshLE w r) (hrs : r ≤ s) :
    MeshLE w s := fun i j => (h i j).trans hrs

/-- The mesh of a tuple obtained by reindexing is no larger. -/
theorem MeshLE.comp {k m : ℕ} {w : Fin k → Splx n} {r : ℝ} (h : MeshLE w r) (f : Fin m → Fin k) :
    MeshLE (w ∘ f) r := fun i j => h (f i) (f j)

/-- The factor by which one barycentric subdivision shrinks `k`-dimensional simplices. -/
noncomputable def shrink (k : ℕ) : ℝ := (k : ℝ) / ((k : ℝ) + 1)

theorem shrink_nonneg (k : ℕ) : 0 ≤ shrink k := by
  unfold shrink
  positivity

theorem shrink_lt_one (k : ℕ) : shrink k < 1 := by
  unfold shrink
  rw [div_lt_one (by positivity)]
  linarith

theorem shrink_mono {k m : ℕ} (h : k ≤ m) : shrink k ≤ shrink m := by
  unfold shrink
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (k : ℝ) ≤ m := by exact_mod_cast h
  nlinarith

/-- **Mesh estimate for one subdivision of one tuple.**  Every tuple in the barycentric
subdivision of `v` has mesh at most `k / (k + 1)` times that of `v`, and its entries are convex
combinations of the entries of `v`. -/
theorem mesh_sd_single (k : ℕ) (v : Fin (k + 1) → Splx n) (r : ℝ) (hr : 0 ≤ r)
    (hv : MeshLE v r) :
    ∀ w ∈ (sd bary (k + 1) (single v 1)).support,
      MeshLE w (shrink k * r) ∧ ∀ i, w i ∈ Set.range (affine v) := by
  classical
  induction k generalizing r with
  | zero =>
    intro w hw
    rw [sd_single] at hw
    obtain ⟨w', -, rfl⟩ := exists_of_mem_support_cone _ _ _ hw
    have h0 : ∀ i : Fin (0 + 1), i = 0 := fun i => Fin.ext (by omega)
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · rw [h0 i, h0 j, dist_self]
      exact mul_nonneg (shrink_nonneg 0) hr
    · rw [h0 i, Fin.cons_zero]
      exact ⟨_, rfl⟩
  | succ k ih =>
    intro w hw
    rw [sd_single] at hw
    obtain ⟨w', hw', rfl⟩ := exists_of_mem_support_cone _ _ _ hw
    rw [bdry_single, map_sum] at hw'
    have hw'' := Finsupp.support_finsetSum hw'
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 hw''
    rw [map_smul] at hi
    have hi' := Finsupp.support_smul hi
    obtain ⟨hmesh, hhull⟩ := ih (v ∘ i.succAbove) r hr (hv.comp _) w' hi'
    have hhull' : ∀ m, w' m ∈ Set.range (affine v) := by
      intro m
      obtain ⟨t, ht⟩ := hhull m
      exact ⟨stdSimplex.map i.succAbove t, by rw [affine_map, ht]⟩
    have hsr : 0 ≤ shrink (k + 1) * r := mul_nonneg (shrink_nonneg _) hr
    have hb : ∀ m, dist (bary (k + 1) v) (w' m) ≤ shrink (k + 1) * r := by
      intro m
      obtain ⟨t, ht⟩ := hhull' m
      rw [← ht, dist_comm]
      refine dist_affine_le v t _ hsr fun i' => ?_
      rw [dist_comm]
      have := dist_bary_le v hr hv i'
      simpa [shrink] using this
    refine ⟨fun a b => ?_, fun a => ?_⟩
    · refine Fin.cases ?_ (fun a => ?_) a <;> refine Fin.cases ?_ (fun b => ?_) b
      · simpa using hsr
      · simpa using hb b
      · simpa [dist_comm] using hb a
      · simpa using (hmesh a b).trans
          (mul_le_mul_of_nonneg_right (shrink_mono (Nat.le_succ k)) hr)
    · refine Fin.cases ?_ (fun a => ?_) a
      · rw [Fin.cons_zero]
        exact ⟨_, rfl⟩
      · rw [Fin.cons_succ]
        exact hhull' a

/-- Every tuple of a chain has mesh at most `r`. -/
def ChainMeshLE {k : ℕ} (c : Chain (Splx n) k) (r : ℝ) : Prop := ∀ w ∈ c.support, MeshLE w r

/-- One barycentric subdivision shrinks the mesh of a chain of `k`-simplices by `k / (k + 1)`. -/
theorem ChainMeshLE.subdiv {k : ℕ} {c : Chain (Splx n) (k + 1)} {r : ℝ} (hr : 0 ≤ r)
    (h : ChainMeshLE c r) : ChainMeshLE (sd bary (k + 1) c) (shrink k * r) := by
  classical
  intro w hw
  obtain ⟨v, hv, hwv⟩ := Finset.mem_biUnion.1 (support_apply_subset _ _ hw)
  exact (mesh_sd_single k v r hr (h v hv) w hwv).1

/-- Iterated barycentric subdivision shrinks the mesh geometrically. -/
theorem ChainMeshLE.subdiv_iterate {k : ℕ} {c : Chain (Splx n) (k + 1)} {r : ℝ} (hr : 0 ≤ r)
    (h : ChainMeshLE c r) (m : ℕ) :
    ChainMeshLE ((sd bary (k + 1))^[m] c) (shrink k ^ m * r) := by
  induction m with
  | zero => simpa using h
  | succ m ih =>
    rw [Function.iterate_succ_apply', pow_succ, mul_comm (shrink k ^ m), mul_assoc]
    exact ih.subdiv (mul_nonneg (pow_nonneg (shrink_nonneg k) m) hr)

/-- The tuple of the vertices of the standard simplex. -/
noncomputable def vertices (n : ℕ) : Fin (n + 1) → Splx n := fun i => stdSimplex.vertex i

/-- Two points of a standard simplex are at distance at most one. -/
theorem dist_le_one (p q : Splx n) : dist p q ≤ 1 := by
  rw [dist_le_iff zero_le_one]
  intro l
  have hp := mem_Icc_of_mem_stdSimplex p.2 l
  have hq := mem_Icc_of_mem_stdSimplex q.2 l
  rw [abs_le]
  constructor
  · have := hp.1
    have := hq.2
    change -1 ≤ p.1 l - q.1 l
    linarith
  · have := hp.2
    have := hq.1
    change p.1 l - q.1 l ≤ 1
    linarith

/-- The tuples in the `m`-fold barycentric subdivision of the standard `n`-simplex have mesh at
most `(n / (n + 1)) ^ m`. -/
theorem chainMeshLE_sd_iterate_vertices (n m : ℕ) :
    ChainMeshLE ((sd bary (n + 1))^[m] (single (vertices n) 1)) (shrink n ^ m) := by
  classical
  have h : ChainMeshLE (single (vertices n) 1 : Chain (Splx n) (n + 1)) 1 := by
    intro w hw
    rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hw
    subst hw
    exact fun i j => dist_le_one _ _
  simpa using h.subdiv_iterate zero_le_one m

end SingularSubdivision

/-!
## Subdivision of singular chains

Singular simplices of a space `X` are taken here as continuous maps from the standard simplex,
and integral singular chains as finitely supported integer functions on them.  A singular
simplex `σ : Δⁿ → X` pushes the tuple complex of `Δⁿ` forward to the singular chains of `X`
(`SingularSubdivision.real`), compatibly with boundaries.  Transporting the subdivision operator
and its homotopy from the tuple complex of the standard simplex gives the barycentric subdivision
`Sd` of singular chains and the operator `Th` with `∂ Th + Th ∂ = 1 - Sd`.
-/

namespace SingularSubdivision

open Finsupp TupleComplex

variable {X : Type*} [TopologicalSpace X] {n k : ℕ}

/-- Integral singular `n`-chains of `X`: formal integer combinations of continuous maps from the
standard `n`-simplex. -/
abbrev SChain (X : Type*) [TopologicalSpace X] (n : ℕ) : Type _ := C(Splx n, X) →₀ ℤ

/-- Two linear maps out of the singular chains agree if they agree on every singular simplex. -/
theorem schain_hom_ext {M : Type*} [AddCommGroup M] {f g : SChain X n →ₗ[ℤ] M}
    (h : ∀ σ : C(Splx n, X), f (single σ 1) = g (single σ 1)) : f = g := by
  apply Finsupp.lhom_ext
  intro σ a
  have ha : (single σ a : SChain X n) = a • single σ 1 := by simp
  rw [ha, map_smul, map_smul, h]

/-- The `i`-th face inclusion of the standard `n`-simplex into the standard `(n + 1)`-simplex. -/
noncomputable def face (n : ℕ) (i : Fin (n + 2)) : C(Splx n, Splx (n + 1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩

/-- The face inclusion is the affine map on the vertices other than the `i`-th. -/
theorem face_eq_affine (n : ℕ) (i : Fin (n + 2)) :
    face n i = affine (vertices (n + 1) ∘ i.succAbove) :=
  ContinuousMap.ext fun t => map_eq_affine _ t

/-- An affine map restricted to a face is the affine map of the tuple with one entry omitted. -/
theorem affine_comp_face (v : Fin (k + 2) → Splx n) (i : Fin (k + 2)) :
    (affine v).comp (face k i) = affine (v ∘ i.succAbove) :=
  ContinuousMap.ext fun t => affine_map v _ t

/-- The singular boundary: the alternating sum of the faces. -/
noncomputable def sbdry (X : Type*) [TopologicalSpace X] (n : ℕ) :
    SChain X (n + 1) →ₗ[ℤ] SChain X n :=
  ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) •
    lmapDomain ℤ ℤ fun σ : C(Splx (n + 1), X) => σ.comp (face n i)

/-- The boundary of a singular simplex. -/
theorem sbdry_single (σ : C(Splx (n + 1), X)) :
    sbdry X n (single σ 1)
      = ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • single (σ.comp (face n i)) 1 := by
  simp [sbdry, LinearMap.sum_apply, lmapDomain_apply, mapDomain_single]

/-- The push-forward of chains of tuples of `Δⁿ` along a singular simplex `σ : Δⁿ → X`: a tuple
`w` goes to the singular simplex `σ ∘ affine w`. -/
noncomputable def real (σ : C(Splx n, X)) (k : ℕ) : Chain (Splx n) (k + 1) →ₗ[ℤ] SChain X k :=
  lmapDomain ℤ ℤ fun w : Fin (k + 1) → Splx n => σ.comp (affine w)

/-- The push-forward of a single tuple. -/
theorem real_single (σ : C(Splx n, X)) (w : Fin (k + 1) → Splx n) :
    real σ k (single w 1) = single (σ.comp (affine w)) 1 := by
  simp [real, lmapDomain_apply, mapDomain_single]

/-- The push-forward of the vertex tuple is the simplex itself. -/
theorem real_vertices (σ : C(Splx n, X)) :
    real σ n (single (vertices n) 1) = single σ 1 := by
  rw [real_single]
  congr 1
  exact ContinuousMap.ext fun t => congrArg σ (affine_vertices t)

/-- The push-forward commutes with boundaries. -/
theorem sbdry_real (σ : C(Splx n, X)) (k : ℕ) (c : Chain (Splx n) (k + 2)) :
    sbdry X k (real σ (k + 1) c) = real σ k (bdry (Splx n) (k + 1) c) := by
  suffices h : sbdry X k ∘ₗ real σ (k + 1) = real σ k ∘ₗ bdry (Splx n) (k + 1) from
    LinearMap.congr_fun h c
  refine TupleComplex.hom_ext fun w => ?_
  simp only [LinearMap.comp_apply, real_single, sbdry_single, bdry_single, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousMap.comp_assoc, affine_comp_face]

/-- Pushing forward along `σ ∘ affine w` is pushing forward along `σ` after the map of tuple
complexes induced by `affine w`. -/
theorem real_comp_affine (σ : C(Splx n, X)) (w : Fin (k + 1) → Splx n) (m : ℕ)
    (c : Chain (Splx k) (m + 1)) :
    real (σ.comp (affine w)) m c = real σ m (TupleComplex.map (affine w) (m + 1) c) := by
  suffices h : real (σ.comp (affine w)) m = real σ m ∘ₗ TupleComplex.map (affine w) (m + 1) from
    LinearMap.congr_fun h c
  refine TupleComplex.hom_ext fun u => ?_
  simp only [LinearMap.comp_apply, real_single, map_single]
  rw [ContinuousMap.comp_assoc, affine_comp_affine]
  rfl

/-- Barycentric subdivision of singular chains. -/
noncomputable def Sd (X : Type*) [TopologicalSpace X] (n : ℕ) : SChain X n →ₗ[ℤ] SChain X n :=
  Finsupp.linearCombination ℤ fun σ : C(Splx n, X) =>
    real σ n (sd bary (n + 1) (single (vertices n) 1))

/-- The subdivision of a singular simplex. -/
theorem Sd_single (σ : C(Splx n, X)) :
    Sd X n (single σ 1) = real σ n (sd bary (n + 1) (single (vertices n) 1)) := by
  simp [Sd, linearCombination_single]

/-- The homotopy operator between the barycentric subdivision and the identity. -/
noncomputable def Th (X : Type*) [TopologicalSpace X] (n : ℕ) :
    SChain X n →ₗ[ℤ] SChain X (n + 1) :=
  Finsupp.linearCombination ℤ fun σ : C(Splx n, X) =>
    real σ (n + 1) (hty bary (n + 1) (single (vertices n) 1))

/-- The homotopy operator on a singular simplex. -/
theorem Th_single (σ : C(Splx n, X)) :
    Th X n (single σ 1) = real σ (n + 1) (hty bary (n + 1) (single (vertices n) 1)) := by
  simp [Th, linearCombination_single]

/-- Affine maps respect barycentres, in the form needed for naturality of the tuple operators. -/
theorem affine_respects_bary (w : Fin (k + 1) → Splx n) (m : ℕ) (u : Fin (m + 1) → Splx k) :
    affine w (bary m u) = bary m (affine w ∘ u) :=
  affine_bary w u

/-- Subdividing the push-forward of a chain of tuples is pushing forward its subdivision. -/
theorem Sd_real (σ : C(Splx n, X)) (k : ℕ) (c : Chain (Splx n) (k + 1)) :
    Sd X k (real σ k c) = real σ k (sd bary (k + 1) c) := by
  suffices h : Sd X k ∘ₗ real σ k = real σ k ∘ₗ sd bary (k + 1) from LinearMap.congr_fun h c
  refine TupleComplex.hom_ext fun w => ?_
  simp only [LinearMap.comp_apply, real_single, Sd_single]
  rw [real_comp_affine, map_sd bary bary (affine w) (affine_respects_bary w), map_single]
  congr 3
  funext i
  exact affine_vertex w i

/-- The homotopy operator on the push-forward of a chain of tuples. -/
theorem Th_real (σ : C(Splx n, X)) (k : ℕ) (c : Chain (Splx n) (k + 1)) :
    Th X k (real σ k c) = real σ (k + 1) (hty bary (k + 1) c) := by
  suffices h : Th X k ∘ₗ real σ k = real σ (k + 1) ∘ₗ hty bary (k + 1) from
    LinearMap.congr_fun h c
  refine TupleComplex.hom_ext fun w => ?_
  simp only [LinearMap.comp_apply, real_single, Th_single]
  rw [real_comp_affine, map_hty bary bary (affine w) (affine_respects_bary w), map_single]
  congr 3
  funext i
  exact affine_vertex w i

/-- Iterated subdivision of a singular simplex is the push-forward of the iterated subdivision
of the vertex tuple. -/
theorem Sd_iterate_single (σ : C(Splx n, X)) (m : ℕ) :
    (Sd X n)^[m] (single σ 1) = real σ n ((sd bary (n + 1))^[m] (single (vertices n) 1)) := by
  induction m with
  | zero => simp [real_vertices]
  | succ m ih => rw [Function.iterate_succ_apply', ih, Sd_real, Function.iterate_succ_apply']

/-- Barycentric subdivision is a chain map, as an identity of linear maps. -/
theorem sbdry_comp_Sd (X : Type*) [TopologicalSpace X] (n : ℕ) :
    sbdry X n ∘ₗ Sd X (n + 1) = Sd X n ∘ₗ sbdry X n := by
  refine schain_hom_ext fun σ => ?_
  simp only [LinearMap.comp_apply]
  rw [Sd_single, sbdry_real, bdry_sd, ← Sd_real, ← sbdry_real, real_vertices]

/-- Barycentric subdivision is a chain map. -/
theorem sbdry_Sd (c : SChain X (n + 1)) : sbdry X n (Sd X (n + 1) c) = Sd X n (sbdry X n c) :=
  LinearMap.congr_fun (sbdry_comp_Sd X n) c

/-- The homotopy formula in degree zero. -/
theorem sbdry_Th_zero (c : SChain X 0) : sbdry X 0 (Th X 0 c) = c - Sd X 0 c := by
  suffices h : sbdry X 0 ∘ₗ Th X 0 = LinearMap.id - Sd X 0 by
    simpa using LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
  rw [Th_single, sbdry_real, bdry_hty_zero, map_sub, real_vertices, Sd_single]

/-- The homotopy formula `∂ Th + Th ∂ = 1 - Sd` in positive degrees. -/
theorem sbdry_Th (c : SChain X (n + 1)) :
    sbdry X (n + 1) (Th X (n + 1) c) + Th X n (sbdry X n c) = c - Sd X (n + 1) c := by
  suffices h : sbdry X (n + 1) ∘ₗ Th X (n + 1) + Th X n ∘ₗ sbdry X n
      = LinearMap.id - Sd X (n + 1) by
    simpa using LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
  have h1 : Th X n (sbdry X n (single σ 1))
      = real σ (n + 1)
          (hty bary (n + 1) (bdry (Splx (n + 1)) (n + 1) (single (vertices (n + 1)) 1))) := by
    rw [← Th_real, ← sbdry_real, real_vertices]
  rw [Th_single, sbdry_real, h1, ← map_add, bdry_hty, map_sub, real_vertices, Sd_single]

end SingularSubdivision


end

section

/-!
## Small simplices

Let `𝒰` be a family of subsets of a space `X` whose interiors cover `X`.  A singular simplex is
small when its image lies in a member of `𝒰`.  By the Lebesgue number lemma every singular
simplex becomes a chain of small simplices after finitely many barycentric subdivisions.  This
part turns that into an operator `hop 𝒰 n` from singular `n`-chains to singular `(n + 1)`-chains
which vanishes on small simplices and for which `1 - ∂ hop - hop ∂` takes values in chains of
small simplices.  These are the two properties from which the chain homotopy equivalence between
the small chains and all chains is obtained by pure algebra.

The number of subdivisions used for a simplex `σ` is `depth 𝒰 σ`, the least `m` such that `σ` is
small on every affine simplex of mesh at most `(n / (n + 1)) ^ m`.  Since faces are isometric
inclusions, the depth of a face is at most the depth of the simplex, which is what makes
`1 - ∂ hop - hop ∂` land in small chains.
-/

namespace SingularSubdivision

open Finsupp TupleComplex

variable {X : Type*} [TopologicalSpace X] {n k : ℕ} (𝒰 : Set (Set X))

/-- A singular simplex is small for `𝒰` when its image lies in a member of `𝒰`. -/
def IsSmall (σ : C(Splx n, X)) : Prop := ∃ U ∈ 𝒰, Set.range σ ⊆ U

variable {𝒰}

/-- Restricting a small simplex along any map of simplices gives a small simplex. -/
theorem IsSmall.comp {σ : C(Splx n, X)} (h : IsSmall 𝒰 σ) (f : C(Splx k, Splx n)) :
    IsSmall 𝒰 (σ.comp f) := by
  obtain ⟨U, hU, hσ⟩ := h
  refine ⟨U, hU, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact hσ ⟨f t, rfl⟩

variable (𝒰)

/-- A chain all of whose simplices are small. -/
def SmallSupp (c : SChain X n) : Prop := ∀ τ ∈ c.support, IsSmall 𝒰 τ

variable {𝒰}

theorem smallSupp_zero : SmallSupp 𝒰 (0 : SChain X n) := by
  intro τ hτ
  simp at hτ

theorem SmallSupp.add {c d : SChain X n} (hc : SmallSupp 𝒰 c) (hd : SmallSupp 𝒰 d) :
    SmallSupp 𝒰 (c + d) := by
  classical
  intro τ hτ
  rcases Finset.mem_union.1 (Finsupp.support_add hτ) with h | h
  · exact hc τ h
  · exact hd τ h

theorem SmallSupp.neg {c : SChain X n} (hc : SmallSupp 𝒰 c) : SmallSupp 𝒰 (-c) := by
  intro τ hτ
  rw [Finsupp.support_neg] at hτ
  exact hc τ hτ

theorem SmallSupp.sub {c d : SChain X n} (hc : SmallSupp 𝒰 c) (hd : SmallSupp 𝒰 d) :
    SmallSupp 𝒰 (c - d) := by
  rw [sub_eq_add_neg]
  exact hc.add hd.neg

theorem SmallSupp.zsmul {c : SChain X n} (hc : SmallSupp 𝒰 c) (a : ℤ) : SmallSupp 𝒰 (a • c) :=
  fun τ hτ => hc τ (Finsupp.support_smul hτ)

theorem smallSupp_sum {ι : Type*} (s : Finset ι) (f : ι → SChain X n)
    (h : ∀ i ∈ s, SmallSupp 𝒰 (f i)) : SmallSupp 𝒰 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using smallSupp_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem smallSupp_single {σ : C(Splx n, X)} (h : IsSmall 𝒰 σ) (a : ℤ) :
    SmallSupp 𝒰 (single σ a) := by
  classical
  intro τ hτ
  have := Finsupp.support_single_subset hτ
  rw [Finset.mem_singleton] at this
  rw [this]
  exact h

/-- A linear map that sends small simplices to small chains sends small chains to small
chains. -/
theorem SmallSupp.apply {c : SChain X n} (hc : SmallSupp 𝒰 c) (f : SChain X n →ₗ[ℤ] SChain X k)
    (hf : ∀ σ : C(Splx n, X), IsSmall 𝒰 σ → SmallSupp 𝒰 (f (single σ 1))) :
    SmallSupp 𝒰 (f c) := by
  classical
  intro τ hτ
  obtain ⟨σ, hσ, hτσ⟩ := Finset.mem_biUnion.1 (support_apply_subset f c hτ)
  exact hf σ (hc σ hσ) τ hτσ

/-- The push-forward along `σ` of a chain of tuples is small as soon as `σ` is small on the
affine simplices of its tuples. -/
theorem smallSupp_real (σ : C(Splx n, X)) (c : Chain (Splx n) (k + 1))
    (h : ∀ w ∈ c.support, IsSmall 𝒰 (σ.comp (affine w))) : SmallSupp 𝒰 (real σ k c) := by
  classical
  intro τ hτ
  have hτ' := Finsupp.mapDomain_support (f := fun w : Fin (k + 1) → Splx n => σ.comp (affine w))
    (s := c) hτ
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hτ'
  exact h w hw

/-- The homotopy operator sends small chains to small chains. -/
theorem SmallSupp.map_Th {c : SChain X n} (hc : SmallSupp 𝒰 c) : SmallSupp 𝒰 (Th X n c) := by
  refine hc.apply _ fun σ hσ => ?_
  rw [Th_single]
  exact smallSupp_real σ _ fun w _ => hσ.comp _

variable (𝒰)

/-- A singular simplex `σ` of `Δⁿ` is fine at radius `r` when it is small on every affine simplex
of `Δⁿ` whose vertices are within `r` of each other. -/
def Fine (σ : C(Splx n, X)) (r : ℝ) : Prop :=
  ∀ (k : ℕ) (w : Fin (k + 1) → Splx n), MeshLE w r → IsSmall 𝒰 (σ.comp (affine w))

variable {𝒰}

theorem Fine.mono {σ : C(Splx n, X)} {r s : ℝ} (h : Fine 𝒰 σ r) (hsr : s ≤ r) : Fine 𝒰 σ s :=
  fun k w hw => h k w (hw.mono hsr)

/-- A small simplex is fine at every radius. -/
theorem IsSmall.fine {σ : C(Splx n, X)} (h : IsSmall 𝒰 σ) (r : ℝ) : Fine 𝒰 σ r :=
  fun _ w _ => h.comp (affine w)

/-- Face inclusions do not increase distances. -/
theorem dist_face_le (i : Fin (n + 2)) (p q : Splx n) :
    dist (face n i p) (face n i q) ≤ dist p q := by
  rw [dist_le_iff dist_nonneg]
  intro l
  change |(stdSimplex.map i.succAbove p) l - (stdSimplex.map i.succAbove q) l| ≤ dist p q
  rw [stdSimplex.map_coe, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    FunOnFinite.linearMap_apply_apply, ← Finset.sum_sub_distrib]
  have hcard : (Finset.univ.filter fun a : Fin (n + 1) => i.succAbove a = l).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    exact Fin.succAbove_right_injective (ha.2.trans hb.2.symm)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ a ∈ Finset.univ.filter fun a : Fin (n + 1) => i.succAbove a = l, |p a - q a|
      ≤ ∑ _a ∈ Finset.univ.filter fun a : Fin (n + 1) => i.succAbove a = l, dist p q :=
        Finset.sum_le_sum fun a _ => (dist_le_iff dist_nonneg).1 le_rfl a
    _ = ((Finset.univ.filter fun a : Fin (n + 1) => i.succAbove a = l).card : ℝ) * dist p q := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 * dist p q := by
        refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
        exact_mod_cast hcard
    _ = dist p q := one_mul _

/-- A face of a simplex that is fine at radius `r` is fine at radius `r`. -/
theorem Fine.comp_face {σ : C(Splx (n + 1), X)} {r : ℝ} (h : Fine 𝒰 σ r) (i : Fin (n + 2)) :
    Fine 𝒰 (σ.comp (face n i)) r := by
  intro k w hw
  have hcomp : (σ.comp (face n i)).comp (affine w)
      = σ.comp (affine fun m => face n i (w m)) := by
    rw [ContinuousMap.comp_assoc, face_eq_affine, affine_comp_affine]
  rw [hcomp]
  exact h k _ fun a b => (dist_face_le i (w a) (w b)).trans (hw a b)

/-- **Lebesgue number argument.**  If the interiors of the members of `𝒰` cover `X`, every
singular simplex is fine at the radius `(n / (n + 1)) ^ m` for some `m`. -/
theorem exists_fine (h𝒰 : ⋃ U ∈ 𝒰, interior U = Set.univ) (σ : C(Splx n, X)) :
    ∃ m : ℕ, Fine 𝒰 σ (shrink n ^ m) := by
  have hopen : ∀ U : 𝒰, IsOpen (σ ⁻¹' interior (U : Set X)) := fun U =>
    isOpen_interior.preimage σ.continuous
  have hcover : (Set.univ : Set (Splx n)) ⊆ ⋃ U : 𝒰, σ ⁻¹' interior (U : Set X) := by
    intro t _
    have ht : σ t ∈ ⋃ U ∈ 𝒰, interior U := by
      rw [h𝒰]
      exact Set.mem_univ _
    obtain ⟨U, hU, htU⟩ := Set.mem_iUnion₂.1 ht
    exact Set.mem_iUnion.2 ⟨⟨U, hU⟩, htU⟩
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hopen hcover
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ (shrink_lt_one n)
  refine ⟨m, fun k w hw => ?_⟩
  obtain ⟨U, hU⟩ := hball (w 0) (Set.mem_univ _)
  refine ⟨U, U.2, ?_⟩
  rintro _ ⟨t, rfl⟩
  have hdist : dist (affine w t) (w 0) ≤ shrink n ^ m :=
    dist_affine_le w t (w 0) (pow_nonneg (shrink_nonneg n) m) fun a => hw a 0
  have hmem : affine w t ∈ Metric.ball (w 0) δ := lt_of_le_of_lt hdist hm
  exact interior_subset (hU hmem)

variable (𝒰)

/-- The depth of a singular simplex `σ` of dimension `n`: the least `m` such that `σ` is fine at
radius `(n / (n + 1)) ^ m`. -/
noncomputable def depth (σ : C(Splx n, X)) : ℕ := sInf {m : ℕ | Fine 𝒰 σ (shrink n ^ m)}

variable {𝒰}

theorem depth_spec (h𝒰 : ⋃ U ∈ 𝒰, interior U = Set.univ) (σ : C(Splx n, X)) :
    Fine 𝒰 σ (shrink n ^ depth 𝒰 σ) :=
  Nat.sInf_mem (exists_fine h𝒰 σ)

theorem fine_of_depth_le (h𝒰 : ⋃ U ∈ 𝒰, interior U = Set.univ) (σ : C(Splx n, X)) {i : ℕ}
    (hi : depth 𝒰 σ ≤ i) : Fine 𝒰 σ (shrink n ^ i) :=
  (depth_spec h𝒰 σ).mono (pow_le_pow_of_le_one (shrink_nonneg n) (shrink_lt_one n).le hi)

/-- The depth of a face is at most the depth of the simplex. -/
theorem depth_face_le (h𝒰 : ⋃ U ∈ 𝒰, interior U = Set.univ) (σ : C(Splx (n + 1), X))
    (i : Fin (n + 2)) : depth 𝒰 (σ.comp (face n i)) ≤ depth 𝒰 σ :=
  Nat.sInf_le (((depth_spec h𝒰 σ).comp_face i).mono
    (pow_le_pow_left₀ (shrink_nonneg n) (shrink_mono (Nat.le_succ n)) _))

/-- A small simplex has depth zero. -/
theorem depth_eq_zero {σ : C(Splx n, X)} (h : IsSmall 𝒰 σ) : depth 𝒰 σ = 0 :=
  Nat.le_zero.1 (Nat.sInf_le (h.fine _))

/-- From its depth on, the iterated subdivisions of a simplex consist of small simplices. -/
theorem smallSupp_Sd_iterate (h𝒰 : ⋃ U ∈ 𝒰, interior U = Set.univ) (σ : C(Splx n, X)) {i : ℕ}
    (hi : depth 𝒰 σ ≤ i) : SmallSupp 𝒰 ((Sd X n)^[i] (single σ 1)) := by
  rw [Sd_iterate_single]
  exact smallSupp_real σ _ fun w hw =>
    fine_of_depth_le h𝒰 σ hi n w (chainMeshLE_sd_iterate_vertices n i w hw)

/-- The partial sums `∑_{i < k} Th ∘ Sdⁱ`. -/
noncomputable def Dsum (X : Type*) [TopologicalSpace X] (n k : ℕ) :
    SChain X n →ₗ[ℤ] SChain X (n + 1) :=
  ∑ i ∈ Finset.range k, Th X n ∘ₗ (Sd X n) ^ i

theorem Dsum_apply (k : ℕ) (c : SChain X n) :
    Dsum X n k c = ∑ i ∈ Finset.range k, Th X n ((Sd X n)^[i] c) := by
  simp [Dsum, LinearMap.sum_apply, Module.End.pow_apply]

theorem Dsum_zero (c : SChain X n) : Dsum X n 0 c = 0 := by
  simp [Dsum_apply]

theorem Dsum_succ (k : ℕ) (c : SChain X n) :
    Dsum X n (k + 1) c = Dsum X n k c + Th X n ((Sd X n)^[k] c) := by
  simp [Dsum_apply, Finset.sum_range_succ]

theorem Dsum_sub_Dsum {m m' : ℕ} (h : m' ≤ m) (c : SChain X n) :
    Dsum X n m c - Dsum X n m' c = ∑ j ∈ Finset.Ico m' m, Th X n ((Sd X n)^[j] c) := by
  rw [Dsum_apply, Dsum_apply, Finset.sum_Ico_eq_sub _ h]

/-- Iterated subdivision commutes with the boundary. -/
theorem sbdry_Sd_iterate (k : ℕ) (c : SChain X (n + 1)) :
    sbdry X n ((Sd X (n + 1))^[k] c) = (Sd X n)^[k] (sbdry X n c) :=
  Function.Semiconj.iterate_right (f := sbdry X n) (fun c => sbdry_Sd c) k c

/-- The telescoped homotopy formula in degree zero. -/
theorem sbdry_Dsum_zero (k : ℕ) (c : SChain X 0) :
    sbdry X 0 (Dsum X 0 k c) = c - (Sd X 0)^[k] c := by
  induction k with
  | zero => simp [Dsum_zero]
  | succ k ih =>
    rw [Dsum_succ, map_add, ih, sbdry_Th_zero, Function.iterate_succ_apply']
    abel

/-- The telescoped homotopy formula `∂ D_k + D_k ∂ = 1 - Sd ^ k`. -/
theorem sbdry_Dsum (k : ℕ) (c : SChain X (n + 1)) :
    sbdry X (n + 1) (Dsum X (n + 1) k c) + Dsum X n k (sbdry X n c)
      = c - (Sd X (n + 1))^[k] c := by
  induction k with
  | zero => simp [Dsum_zero]
  | succ k ih =>
    rw [Dsum_succ, Dsum_succ, map_add, ← sbdry_Sd_iterate, Function.iterate_succ_apply']
    have h := sbdry_Th ((Sd X (n + 1))^[k] c)
    calc sbdry X (n + 1) (Dsum X (n + 1) k c)
          + sbdry X (n + 1) (Th X (n + 1) ((Sd X (n + 1))^[k] c))
          + (Dsum X n k (sbdry X n c) + Th X n (sbdry X n ((Sd X (n + 1))^[k] c)))
        = (sbdry X (n + 1) (Dsum X (n + 1) k c) + Dsum X n k (sbdry X n c))
          + (sbdry X (n + 1) (Th X (n + 1) ((Sd X (n + 1))^[k] c))
            + Th X n (sbdry X n ((Sd X (n + 1))^[k] c))) := by abel
      _ = c - Sd X (n + 1) ((Sd X (n + 1))^[k] c) := by
        rw [ih, h]
        abel

variable (𝒰)

/-- The homotopy operator of the small simplices theorem: on a simplex `σ` it is
`∑_{i < depth σ} Th (Sdⁱ σ)`. -/
noncomputable def hop (n : ℕ) : SChain X n →ₗ[ℤ] SChain X (n + 1) :=
  Finsupp.linearCombination ℤ fun σ : C(Splx n, X) => Dsum X n (depth 𝒰 σ) (single σ 1)

variable {𝒰}

theorem hop_single (σ : C(Splx n, X)) :
    hop 𝒰 n (single σ 1) = Dsum X n (depth 𝒰 σ) (single σ 1) := by
  simp [hop, linearCombination_single]

/-- The operator vanishes on small simplices. -/
theorem hop_single_of_isSmall {σ : C(Splx n, X)} (h : IsSmall 𝒰 σ) :
    hop 𝒰 n (single σ 1) = 0 := by
  rw [hop_single, depth_eq_zero h, Dsum_zero]

/-- In degree zero, `1 - ∂ hop` takes values in small chains. -/
theorem smallSupp_step_zero (h𝒰 : ⋃ U ∈ 𝒰, interior U = Set.univ) (σ : C(Splx 0, X)) :
    SmallSupp 𝒰 (single σ 1 - sbdry X 0 (hop 𝒰 0 (single σ 1))) := by
  rw [hop_single, sbdry_Dsum_zero, sub_sub_cancel]
  exact smallSupp_Sd_iterate h𝒰 σ le_rfl

/-- In positive degrees, `1 - ∂ hop - hop ∂` takes values in small chains. -/
theorem smallSupp_step (h𝒰 : ⋃ U ∈ 𝒰, interior U = Set.univ) (σ : C(Splx (n + 1), X)) :
    SmallSupp 𝒰 (single σ 1 - sbdry X (n + 1) (hop 𝒰 (n + 1) (single σ 1))
      - hop 𝒰 n (sbdry X n (single σ 1))) := by
  have h1 := sbdry_Dsum (depth 𝒰 σ) (single σ 1)
  have h2 : single σ 1 - sbdry X (n + 1) (hop 𝒰 (n + 1) (single σ 1))
      - hop 𝒰 n (sbdry X n (single σ 1))
      = (Sd X (n + 1))^[depth 𝒰 σ] (single σ 1)
        + (Dsum X n (depth 𝒰 σ) (sbdry X n (single σ 1)) - hop 𝒰 n (sbdry X n (single σ 1))) := by
    rw [hop_single, eq_sub_of_add_eq h1]
    abel
  rw [h2]
  refine (smallSupp_Sd_iterate h𝒰 σ le_rfl).add ?_
  rw [sbdry_single, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine smallSupp_sum _ _ fun i _ => ?_
  rw [map_smul, map_smul, ← smul_sub, hop_single,
    Dsum_sub_Dsum (depth_face_le h𝒰 σ i)]
  refine (smallSupp_sum _ _ fun j hj => ?_).zsmul _
  exact (smallSupp_Sd_iterate h𝒰 _ (Finset.mem_Ico.1 hj).1).map_Th

end SingularSubdivision

/-!
## The operator on the singular simplicial set

The operator `SingularSubdivision.hop` lives on chains of continuous maps out of standard
simplices.  This part carries it over to the integral chains of Mathlib's singular simplicial set
`TopCat.toSSet.obj X`, whose simplices correspond to such maps by `TopCat.toSSetObjEquiv`, and
states its two properties there (`SingularSubdivision.exists_homotopy_operator`): it vanishes on
small simplices, and `1 - ∂ D - D ∂` sends every simplex to a chain of small simplices.
-/

universe u

open CategoryTheory Simplicial Opposite Finsupp

namespace SingularSubdivision

variable (X : TopCat.{u})

/-- The simplices of the singular simplicial set are the continuous maps from standard
simplices. -/
noncomputable def simplexEquiv (n : ℕ) : (TopCat.toSSet.obj X) _⦋n⦌ ≃ C(Splx n, X) :=
  TopCat.toSSetObjEquiv X (op ⦋n⦌)

/-- Under `simplexEquiv` the simplicial face maps are restriction to faces. -/
theorem simplexEquiv_δ (n : ℕ) (i : Fin (n + 2)) (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌) :
    simplexEquiv X n ((TopCat.toSSet.obj X).δ i σ) = (simplexEquiv X (n + 1) σ).comp (face n i) :=
  rfl

/-- The integral chains of the singular simplicial set are the chains of continuous maps from
standard simplices. -/
noncomputable def chainEquiv (n : ℕ) : ((TopCat.toSSet.obj X) _⦋n⦌ →₀ ℤ) ≃ₗ[ℤ] SChain X n :=
  Finsupp.domLCongr (simplexEquiv X n)

theorem chainEquiv_single (n : ℕ) (σ : (TopCat.toSSet.obj X) _⦋n⦌) :
    chainEquiv X n (single σ 1) = single (simplexEquiv X n σ) 1 := by
  simp [chainEquiv]

theorem chainEquiv_symm_single (n : ℕ) (σ : C(Splx n, X)) :
    (chainEquiv X n).symm (single σ 1) = single ((simplexEquiv X n).symm σ) 1 := by
  simp [chainEquiv]

/-- The two boundary operators correspond. -/
theorem chainEquiv_intBoundary (n : ℕ) (c : (TopCat.toSSet.obj X) _⦋n + 1⦌ →₀ ℤ) :
    chainEquiv X n (SingularHomology.intBoundary (TopCat.toSSet.obj X) n c)
      = sbdry X n (chainEquiv X (n + 1) c) := by
  suffices h : (chainEquiv X n).toLinearMap ∘ₗ SingularHomology.intBoundary (TopCat.toSSet.obj X) n
      = sbdry X n ∘ₗ (chainEquiv X (n + 1)).toLinearMap from LinearMap.congr_fun h c
  apply Finsupp.lhom_ext
  intro σ a
  have ha : (single σ a : (TopCat.toSSet.obj X) _⦋n + 1⦌ →₀ ℤ) = a • single σ 1 := by simp
  rw [ha, map_smul, map_smul]
  congr 1
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, SingularHomology.intBoundary_single,
    chainEquiv_single, sbdry_single, map_sum, map_smul]
  rfl

/-- The support of a chain corresponds under `chainEquiv`. -/
theorem mem_support_chainEquiv (n : ℕ) (c : (TopCat.toSSet.obj X) _⦋n⦌ →₀ ℤ)
    (τ : (TopCat.toSSet.obj X) _⦋n⦌) :
    τ ∈ c.support ↔ simplexEquiv X n τ ∈ (chainEquiv X n c).support := by
  simp [chainEquiv, Finsupp.mem_support_iff]

variable {X} (𝒰 : Set (Set X))

/-- The homotopy operator of the small simplices theorem on the integral chains of the singular
simplicial set. -/
noncomputable def singHop (n : ℕ) :
    ((TopCat.toSSet.obj X) _⦋n⦌ →₀ ℤ) →ₗ[ℤ] ((TopCat.toSSet.obj X) _⦋n + 1⦌ →₀ ℤ) :=
  (chainEquiv X (n + 1)).symm.toLinearMap ∘ₗ hop 𝒰 n ∘ₗ (chainEquiv X n).toLinearMap

theorem chainEquiv_singHop (n : ℕ) (c : (TopCat.toSSet.obj X) _⦋n⦌ →₀ ℤ) :
    chainEquiv X (n + 1) (singHop 𝒰 n c) = hop 𝒰 n (chainEquiv X n c) := by
  simp [singHop]

/-- **The homotopy operator of the small simplices theorem.**  Let `𝒰` be a family of subsets of
a space `X` whose interiors cover `X`, and call a singular simplex small when its image lies in a
member of `𝒰`.  There are operators `D n` from integral singular `n`-chains to `(n + 1)`-chains
which vanish on small simplices and for which `1 - ∂ D - D ∂` (in degree zero `1 - ∂ D`) sends
every simplex to a chain of small simplices. -/
theorem exists_homotopy_operator (h𝒰 : ⋃ V ∈ 𝒰, interior V = Set.univ) :
    ∃ D : ∀ n, ((TopCat.toSSet.obj X) _⦋n⦌ →₀ ℤ) →ₗ[ℤ] ((TopCat.toSSet.obj X) _⦋n + 1⦌ →₀ ℤ),
      (∀ (n : ℕ) (σ : (TopCat.toSSet.obj X) _⦋n⦌),
        (∃ V ∈ 𝒰, Set.range (TopCat.toSSetObjEquiv X (op ⦋n⦌) σ) ⊆ V) →
          D n (single σ 1) = 0) ∧
      (∀ σ : (TopCat.toSSet.obj X) _⦋0⦌,
        ∀ τ ∈ (single σ 1
            - SingularHomology.intBoundary (TopCat.toSSet.obj X) 0 (D 0 (single σ 1))).support,
          ∃ V ∈ 𝒰, Set.range (TopCat.toSSetObjEquiv X (op ⦋0⦌) τ) ⊆ V) ∧
      (∀ (n : ℕ) (σ : (TopCat.toSSet.obj X) _⦋n + 1⦌),
        ∀ τ ∈ (single σ 1
            - SingularHomology.intBoundary (TopCat.toSSet.obj X) (n + 1) (D (n + 1) (single σ 1))
            - D n (SingularHomology.intBoundary (TopCat.toSSet.obj X) n (single σ 1))).support,
          ∃ V ∈ 𝒰, Set.range (TopCat.toSSetObjEquiv X (op ⦋n + 1⦌) τ) ⊆ V) := by
  refine ⟨singHop 𝒰, ?_, ?_, ?_⟩
  · intro n σ hσ
    have h : IsSmall 𝒰 (simplexEquiv X n σ) := hσ
    apply (chainEquiv X (n + 1)).injective
    rw [chainEquiv_singHop, chainEquiv_single, hop_single_of_isSmall h, map_zero]
  · intro σ τ hτ
    rw [mem_support_chainEquiv] at hτ
    rw [map_sub, chainEquiv_intBoundary, chainEquiv_singHop, chainEquiv_single] at hτ
    exact smallSupp_step_zero h𝒰 (simplexEquiv X 0 σ) _ hτ
  · intro n σ τ hτ
    rw [mem_support_chainEquiv] at hτ
    rw [map_sub, map_sub, chainEquiv_intBoundary, chainEquiv_singHop, chainEquiv_singHop,
      chainEquiv_intBoundary, chainEquiv_single] at hτ
    exact smallSupp_step h𝒰 (simplexEquiv X (n + 1) σ) _ hτ

end SingularSubdivision


end
