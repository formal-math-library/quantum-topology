import Canon.Other.Proofs.Lemmas.Manifold.Torsion.DualCycleList
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.AffineChains

/-!
# Surfaces from the values on dual edges

Singular tetrahedra are glued along singular triangles with signs that make a cycle. Numbers on
the halves of dual edges, from the barycentre of each face of a tetrahedron to its barycentre,
give each triangle a coefficient. When the numbers are values of a cocycle, up to potentials at the
barycentres, the chain of triangles so weighted is the cap product with the cycle up to a
boundary; where the numbers are differences of a potential its boundary vanishes.

## Main definitions

* `Canon.centreEdge`: the segment from the barycentre of a face to that of the simplex.
* `Canon.faceCoefficient`: the coefficient of a triangle.

## Main results

* `Canon.sum_faceCoefficient_eq_capOne`
* `Canon.edgeCoefficient_eq_zero`: at an edge round which the numbers have a potential.
* `Canon.edgeCoefficient_eq_neg_evalChain`: the coefficient of an edge is minus the value on the
  loop of the halves round it.
-/

noncomputable section

open Finset

namespace Canon

variable {X : Type} [TopologicalSpace X]

/-- The straight segment between two points of a simplex. -/
def simplexSegment {n : ℕ} (σ : SingularSimplex X n) (p q : ClosedSimplex n) :
    SingularSimplex X 1 :=
  σ.comp (affineSimplex ![p, q])

/-- The barycentre of the face opposite a vertex. -/
def facetBarycentre {n : ℕ} (k : Fin (n + 2)) : ClosedSimplex (n + 1) :=
  tupleBarycenter (simplexVertex ∘ k.succAbove)

/-- The segment from the barycentre of a face of a simplex to that of the simplex. -/
def centreEdge {n : ℕ} (σ : SingularSimplex X (n + 1)) (k : Fin (n + 2)) : SingularSimplex X 1 :=
  simplexSegment σ (facetBarycentre k) stdSimplex.barycenter

/-- A cocycle is additive on the straight segments of a simplex. -/
theorem cocycle_simplexSegment {f : SingularSimplex X 1 → ℤ}
    (hf : ∀ w, evalChain f (singularBoundary X 1 w) = 0) {n : ℕ} (σ : SingularSimplex X n)
    (p q r : ClosedSimplex n) :
    f (simplexSegment σ p r) = f (simplexSegment σ p q) + f (simplexSegment σ q r) := by
  have h := cocycle_edges hf (σ.comp (affineSimplex ![p, q, r]) : SingularSimplex X 2) 0 1 2
  have e : ∀ i j : Fin 3, SingularSimplex.edge
      (σ.comp (affineSimplex ![p, q, r]) : SingularSimplex X 2) i j =
        simplexSegment σ (![p, q, r] i) (![p, q, r] j) := fun i j => by
    refine ContinuousMap.ext fun t => congrArg σ ?_
    show affineSimplex ![p, q, r] (stdSimplex.map ![i, j] t) = affineSimplex _ t
    rw [map_eq_affineSimplex, affineSimplex_affineSimplex]
    congr 2
    funext l
    fin_cases l <;> simp
  simp only [e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  omega

theorem cocycle_simplexSegment_self {f : SingularSimplex X 1 → ℤ}
    (hf : ∀ w, evalChain f (singularBoundary X 1 w) = 0) {n : ℕ} (σ : SingularSimplex X n)
    (p : ClosedSimplex n) : f (simplexSegment σ p p) = 0 := by
  have := cocycle_simplexSegment hf σ p p p
  omega

theorem simplexSegment_face {n : ℕ} (σ : SingularSimplex X (n + 1)) (k : Fin (n + 2))
    (p q : ClosedSimplex n) :
    simplexSegment (σ.face k) p q = simplexSegment σ (affineSimplex (simplexVertex ∘ k.succAbove) p)
      (affineSimplex (simplexVertex ∘ k.succAbove) q) := by
  refine ContinuousMap.ext fun t => congrArg σ ?_
  show stdSimplex.map k.succAbove (affineSimplex ![p, q] t) = affineSimplex _ t
  rw [map_eq_affineSimplex, affineSimplex_affineSimplex]
  congr 2
  funext l
  fin_cases l <;> simp

variable {ι κ : Type*} [Fintype ι] [DecidableEq κ]

/-- The coefficient of a triangle: minus the signed sum of the numbers `a` on the halves of its
dual edge, the tetrahedra weighted by `n`. -/
def faceCoefficient (n : ι → ℤ) (φ : ι → Fin 4 → κ) (a : ι → Fin 4 → ℤ) (F : κ) : ℤ :=
  -∑ t, ∑ k, if φ t k = F then (-1) ^ (k : ℕ) * n t * a t k else 0

theorem sum_faceCoefficient_smul [Fintype κ] {A : Type*} [AddCommGroup A] (n : ι → ℤ)
    (φ : ι → Fin 4 → κ) (a : ι → Fin 4 → ℤ) (v : κ → A) :
    ∑ F, faceCoefficient n φ a F • v F =
      -∑ t, ∑ k : Fin 4, ((-1) ^ (k : ℕ) * n t * a t k) • v (φ t k) := by
  simp only [faceCoefficient, neg_smul, sum_neg_distrib, sum_smul, ite_smul, zero_smul]
  rw [sum_comm]
  refine congrArg Neg.neg (sum_congr rfl fun t _ => ?_)
  rw [sum_comm]
  simp

/-- The coefficients are linear in the numbers on the halves. -/
theorem faceCoefficient_sum {J : Type*} (s : Finset J) (n : ι → ℤ) (φ : ι → Fin 4 → κ)
    (x : J → ℤ) (a : J → ι → Fin 4 → ℤ) (F : κ) :
    faceCoefficient n φ (fun t k => ∑ j ∈ s, x j * a j t k) F =
      ∑ j ∈ s, x j * faceCoefficient n φ (a j) F := by
  simp only [faceCoefficient, mul_neg, sum_neg_distrib, mul_sum]
  rw [sum_comm (s := s)]
  refine congrArg Neg.neg (sum_congr rfl fun t _ => ?_)
  rw [sum_comm (s := s)]
  refine sum_congr rfl fun k _ => ?_
  split_ifs
  · exact sum_congr rfl fun j _ => by ring
  · simp

variable [Fintype κ] {n : ι → ℤ} {φ : ι → Fin 4 → κ} {σ : ι → SingularSimplex X 3}
  {ρ : κ → SingularSimplex X 2}

/-- With the values of a cocycle on the halves of the dual edges, up to potentials at the
barycentres, the weighted triangles are the cap product with the cycle up to a boundary. -/
theorem sum_faceCoefficient_eq_capOne {f : SingularSimplex X 1 → ℤ}
    (hf : ∀ w, evalChain f (singularBoundary X 1 w) = 0)
    (hσ : ∀ t k, (σ t).face k = ρ (φ t k))
    (hcyc : ∀ F, ∑ t, ∑ k : Fin 4, (if φ t k = F then (-1) ^ (k : ℕ) * n t else 0) = 0)
    (β : ι → ℤ) (γ : κ → ℤ) :
    ∃ w, ∑ F, faceCoefficient n φ (fun t k => f (centreEdge (σ t) k) + β t - γ (φ t k)) F •
        (ρ F).toChain =
      capOne f 2 (∑ t, n t • (σ t).toChain) + singularBoundary X 2 w := by
  let ψ : ι → ℤ := fun t => f (simplexSegment (σ t) (simplexVertex 0) stdSimplex.barycenter) + β t
  let α : κ → ℤ := fun F =>
    f (simplexSegment (ρ F) stdSimplex.barycenter (simplexVertex 0)) - γ F
  refine ⟨∑ t, -(n t * ψ t) • (σ t).toChain, ?_⟩
  have hhalf : ∀ t k, f (centreEdge (σ t) k) + β t - γ (φ t k) =
      α (φ t k) + (if k = 0 then -f (SingularSimplex.edge (σ t) 0 1) else 0) + ψ t := by
    intro t k
    have hb : affineSimplex (simplexVertex ∘ k.succAbove) (stdSimplex.barycenter) =
        facetBarycentre k := rfl
    have h1 := cocycle_simplexSegment hf (σ t) (facetBarycentre k) (simplexVertex (k.succAbove 0))
      stdSimplex.barycenter
    have h2 := cocycle_simplexSegment hf (σ t) (simplexVertex (k.succAbove 0)) (simplexVertex 0)
      stdSimplex.barycenter
    have h3 : f (simplexSegment (ρ (φ t k)) stdSimplex.barycenter (simplexVertex 0)) =
        f (simplexSegment (σ t) (facetBarycentre k) (simplexVertex (k.succAbove 0))) := by
      rw [← hσ, simplexSegment_face, hb, affineSimplex_vertex]
      rfl
    have h4 : f (simplexSegment (σ t) (simplexVertex (k.succAbove 0)) (simplexVertex 0)) =
        if k = 0 then -f (SingularSimplex.edge (σ t) 0 1) else 0 := by
      have h5 := cocycle_simplexSegment hf (σ t) (simplexVertex 0) (simplexVertex (k.succAbove 0))
        (simplexVertex 0)
      rw [cocycle_simplexSegment_self hf] at h5
      split_ifs with hk
      · subst hk
        rw [Fin.succAbove_zero, Fin.succ_zero_eq_one] at h5 ⊢
        have h6 : simplexSegment (σ t) (simplexVertex 0) (simplexVertex 1) =
            SingularSimplex.edge (σ t) 0 1 := by
          refine ContinuousMap.ext fun u => congrArg (σ t) ?_
          show affineSimplex _ u = stdSimplex.map ![0, 1] u
          rw [map_eq_affineSimplex]
          congr 2
          funext l
          fin_cases l <;> rfl
        rw [h6] at h5
        omega
      · rw [Fin.succAbove_ne_zero_zero hk, cocycle_simplexSegment_self hf]
    simp only [centreEdge, α, ψ]
    omega
  rw [sum_faceCoefficient_smul]
  simp only [hhalf, map_sum, map_zsmul, capOne_toChain, singularBoundary_toChain, hσ, mul_add,
    add_zsmul, sum_add_distrib, neg_add, ← mul_zsmul]
  have hα : ∑ t, ∑ k : Fin 4, ((-1) ^ (k : ℕ) * n t * α (φ t k)) • (ρ (φ t k)).toChain = 0 := by
    refine neg_eq_zero.1 ((sum_faceCoefficient_smul n φ (fun t k => α (φ t k))
      fun F => (ρ F).toChain).symm.trans (sum_eq_zero fun F _ => ?_))
    have h : faceCoefficient n φ (fun t k => α (φ t k)) F =
        -(α F * ∑ t, ∑ k : Fin 4, if φ t k = F then (-1) ^ (k : ℕ) * n t else 0) := by
      simp only [faceCoefficient, mul_sum]
      refine congrArg Neg.neg (sum_congr rfl fun t _ => sum_congr rfl fun k _ => ?_)
      split_ifs with hk
      · rw [hk]; ring
      · simp
    rw [h, hcyc, mul_zero, neg_zero, zero_zsmul]
  rw [hα, neg_zero, zero_add]
  congr 1
  · rw [← sum_neg_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [Fin.sum_univ_succ]
    simp [Fin.succ_ne_zero]
  · rw [← sum_neg_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [← sum_neg_distrib, ← sum_zsmul]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_zsmul, ← neg_zsmul]
    congr 1
    ring

/-- The coefficient of an edge in the boundary of the weighted triangles, the triangles' faces
being named by `φ'`. -/
def edgeCoefficient {E : Type*} [DecidableEq E] (φ' : κ → Fin 3 → E) (c : κ → ℤ) (e : E) : ℤ :=
  ∑ F, c F * ∑ j : Fin 3, if φ' F j = e then (-1) ^ (j : ℕ) else 0

variable {E : Type*} [DecidableEq E] {φ' : κ → Fin 3 → E} {e : E}

theorem edgeCoefficient_faceCoefficient (a : ι → Fin 4 → ℤ) :
    edgeCoefficient φ' (faceCoefficient n φ a) e =
      -∑ t, ∑ k : Fin 4, (-1) ^ (k : ℕ) * n t * a t k *
        ∑ j : Fin 3, if φ' (φ t k) j = e then (-1) ^ (j : ℕ) else 0 :=
  sum_faceCoefficient_smul n φ a fun F => ∑ j : Fin 3, if φ' F j = e then (-1) ^ (j : ℕ) else 0

/-- Where the numbers round an edge are differences of a potential, the coefficient of the edge
vanishes. -/
theorem edgeCoefficient_eq_zero
    (hcyc : ∀ F, ∑ t, ∑ k : Fin 4, (if φ t k = F then (-1) ^ (k : ℕ) * n t else 0) = 0)
    (hdd : ∀ t, ∑ k : Fin 4, (-1) ^ (k : ℕ) *
      ∑ j : Fin 3, (if φ' (φ t k) j = e then (-1) ^ (j : ℕ) else (0 : ℤ)) = 0)
    {a : ι → Fin 4 → ℤ} (β : ι → ℤ) (γ : κ → ℤ)
    (ha : ∀ t k, (∃ j, φ' (φ t k) j = e) → a t k = β t - γ (φ t k)) :
    edgeCoefficient φ' (faceCoefficient n φ a) e = 0 := by
  have hγ : ∀ F, faceCoefficient n φ (fun t k => γ (φ t k)) F = 0 := fun F => by
    have h : faceCoefficient n φ (fun t k => γ (φ t k)) F =
        -(γ F * ∑ t, ∑ k : Fin 4, if φ t k = F then (-1) ^ (k : ℕ) * n t else 0) := by
      simp only [faceCoefficient, mul_sum]
      refine congrArg Neg.neg (sum_congr rfl fun t _ => sum_congr rfl fun k _ => ?_)
      split_ifs with hk
      · rw [hk]; ring
      · simp
    rw [h, hcyc, mul_zero, neg_zero]
  have h2 : edgeCoefficient φ' (faceCoefficient n φ fun t k => γ (φ t k)) e = 0 := by
    simp [edgeCoefficient, hγ]
  rw [edgeCoefficient_faceCoefficient] at h2 ⊢
  rw [neg_eq_zero] at h2 ⊢
  calc _ = ∑ t, n t * β t * ∑ k : Fin 4, (-1) ^ (k : ℕ) *
        (∑ j : Fin 3, if φ' (φ t k) j = e then (-1) ^ (j : ℕ) else (0 : ℤ)) -
      ∑ t, ∑ k : Fin 4, (-1) ^ (k : ℕ) * n t * γ (φ t k) *
        ∑ j : Fin 3, if φ' (φ t k) j = e then (-1) ^ (j : ℕ) else 0 := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun t _ => ?_
        rw [mul_sum, ← sum_sub_distrib]
        refine sum_congr rfl fun k _ => ?_
        by_cases h : ∃ j, φ' (φ t k) j = e
        · rw [ha t k h]; ring
        · rw [not_exists] at h
          simp [h]
    _ = 0 := by simp [hdd, h2]

/-- With the values of a cochain on halves off some set the coefficient of an edge is minus its
value on the loop of the halves round the edge. -/
theorem edgeCoefficient_eq_neg_evalChain {Y : Type} [TopologicalSpace Y]
    (f : SingularSimplex Y 1 → ℤ) (s : ι → Fin 4 → SingularSimplex Y 1) :
    edgeCoefficient φ' (faceCoefficient n φ fun t k => f (s t k)) e =
      -evalChain f (∑ t, ∑ k : Fin 4, ((-1) ^ (k : ℕ) * n t *
        ∑ j : Fin 3, if φ' (φ t k) j = e then (-1) ^ (j : ℕ) else 0) • (s t k).toChain) := by
  rw [edgeCoefficient_faceCoefficient]
  simp only [map_sum, map_zsmul, evalChain_toChain, smul_eq_mul]
  refine congrArg Neg.neg (sum_congr rfl fun t _ => sum_congr rfl fun k _ => ?_)
  ring

end Canon

end
