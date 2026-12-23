/-
The fundamental cycles of the sphere of dimension two are unique up to a boundary.
-/
import Canon.Lemmas.Manifold.SphereFundamentalCycle
import Canon.Lemmas.Manifold.TorusCubeCycle
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.SingularHomology.SphereHomology

/-!
# Uniqueness of the fundamental cycles of the sphere `S²`

Two singular chains of the sphere `S²` which are fundamental cycles for the same orientation
(`Manifold.IsFundamentalCycle`) differ by a boundary: the conditions of the definition determine
the class of the cycle in `H_2(S²; ℤ)`.

The proof has a local and a global step.  Locally, at a point `x`, each of the two cycles is
homologous, relative to the complement of `x`, to a sign times a triangle which is affine in
Mathlib's chart at `x` and has the image of `x` in its open interior; the sign is `1` when the
edge vectors of the triangle form a positive basis and `-1` otherwise.  Two such triangles with
the same orientation are homologous relative to the complement of `x`: each is moved by a
translation until the point is its barycentre, and two triangles with a common barycentre are
joined through a quarter turn of the first by two straight segments of pairs of edge vectors
along which the determinant stays positive; a straight homotopy of triangles whose boundaries
miss the point gives a chain by the prism.  Two triangles with opposite orientations add up to
zero, because a triangle plus the triangle with two vertices exchanged is the boundary of a
degenerate tetrahedron up to two degenerate triangles in the sides.  Globally, the difference of
the two cycles is then a boundary plus a cycle carried by the punctured sphere, and such a cycle
bounds, since the punctured sphere contracts in the sphere.

## Main definitions

* `AlgebraicTopology.HomologousRel S c c'`: the chains `c` and `c'` differ by a boundary and a
  chain carried by `S`.
* `AlgebraicTopology.planeDet B`: the determinant of two vectors of a plane in the basis `B`, as
  an alternating bilinear form.

## Main results

* `AlgebraicTopology.homologousRel_affineChain`: a straight homotopy of affine simplices whose
  boundaries miss a point.
* `AlgebraicTopology.homologousRel_affineChain_of_mul_pos`,
  `AlgebraicTopology.homologousRel_affineChain_add_of_mul_neg`: triangles of a plane around a
  point with the same orientation are homologous relative to the complement of the point, and
  triangles with opposite orientations add up to zero.
* `AlgebraicTopology.exists_boundary_eq_of_mem_singularChainsIn`: a cycle of degree two carried
  by a subset whose inclusion is homotopic to a constant map is a boundary.
* `Manifold.exists_homotopy_restrict_compl_singleton_sphere`: the punctured sphere contracts in
  the sphere.
* `Manifold.exists_boundary_eq_sub_of_isFundamentalCycle_sphere`: two fundamental cycles of `S²`
  for the same orientation differ by a boundary.
* `AlgebraicTopology.exists_boundary_eq_of_subsingleton_homology`,
  `Manifold.exists_boundary_eq_of_isCycle_three_sphere`: where Mathlib's singular homology
  vanishes the cycles are boundaries; so are the singular `3`-cycles of `S²`.
-/

open CategoryTheory Simplicial Opposite Module

universe u

namespace AlgebraicTopology

section Relative

variable {X : Type u} [TopologicalSpace X]

/-- Two singular `n`-chains are **homologous relative to** a subset `S`: their difference is a
boundary up to a chain carried by `S`. -/
def HomologousRel (S : Set X) {n : ℕ} (c c' : singularChain X n) : Prop :=
  ∃ (w : singularChain X (n + 1)) (u : singularChain X n),
    u ∈ singularChainsIn X S n ∧ singularChainBoundary X (n + 1) w = c' - c - u

namespace HomologousRel

variable {S : Set X} {n : ℕ} {c c' c'' d d' : singularChain X n}

/-- Every chain is homologous to itself. -/
theorem refl (S : Set X) (c : singularChain X n) : HomologousRel S c c :=
  ⟨0, 0, Submodule.zero_mem _, by simp⟩

/-- The relation is symmetric. -/
theorem symm (h : HomologousRel S c c') : HomologousRel S c' c := by
  obtain ⟨w, u, hu, hw⟩ := h
  exact ⟨-w, -u, Submodule.neg_mem _ hu, by rw [map_neg, hw]; abel⟩

/-- The relation is transitive. -/
theorem trans (h : HomologousRel S c c') (h' : HomologousRel S c' c'') :
    HomologousRel S c c'' := by
  obtain ⟨w, u, hu, hw⟩ := h
  obtain ⟨w', u', hu', hw'⟩ := h'
  exact ⟨w + w', u + u', Submodule.add_mem _ hu hu', by rw [map_add, hw, hw']; abel⟩

/-- Sums of homologous chains are homologous. -/
theorem add (h : HomologousRel S c c') (h' : HomologousRel S d d') :
    HomologousRel S (c + d) (c' + d') := by
  obtain ⟨w, u, hu, hw⟩ := h
  obtain ⟨w', u', hu', hw'⟩ := h'
  exact ⟨w + w', u + u', Submodule.add_mem _ hu hu', by rw [map_add, hw, hw']; abel⟩

/-- The opposites of homologous chains are homologous. -/
theorem neg (h : HomologousRel S c c') : HomologousRel S (-c) (-c') := by
  obtain ⟨w, u, hu, hw⟩ := h
  exact ⟨-w, -u, Submodule.neg_mem _ hu, by rw [map_neg, hw]; abel⟩

/-- Integer multiples of homologous chains are homologous. -/
theorem zsmul (h : HomologousRel S c c') (m : ℤ) : HomologousRel S (m • c) (m • c') := by
  obtain ⟨w, u, hu, hw⟩ := h
  exact ⟨m • w, m • u, Submodule.smul_mem _ _ hu, by rw [map_smul, hw]; module⟩

/-- A chain carried by `S` is homologous to zero relative to `S`. -/
theorem of_mem (h : c ∈ singularChainsIn X S n) : HomologousRel S c 0 :=
  ⟨0, -c, Submodule.neg_mem _ h, by simp⟩

/-- Two chains are homologous relative to `S` when their difference is homologous to zero. -/
theorem of_sub (h : HomologousRel S (c' - c) 0) : HomologousRel S c c' := by
  obtain ⟨w, u, hu, hw⟩ := h
  exact ⟨-w, -u, Submodule.neg_mem _ hu, by rw [map_neg, hw]; abel⟩

end HomologousRel

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E]

/-- **A straight homotopy of affine simplices.**  Let `g` be a continuous map from a real
topological vector space to `X` for which `p` is the only point over `x`.  If the segments
between corresponding points of the boundaries of two affine simplices miss `p`, the two
simplices, read through `g`, are homologous relative to the complement of `x`. -/
theorem homologousRel_affineChain (g : C(E, X)) {x : X} {p : E} (hg : ∀ q, g q = x → q = p)
    {n : ℕ} (a a' : Fin (n + 1) → E)
    (h : ∀ t : stdSimplex ℝ (Fin (n + 1)), (∃ i, t i = 0) → ∀ s : unitInterval,
      (1 - (s : ℝ)) • SingularSimplex.affine a t + (s : ℝ) • SingularSimplex.affine a' t ≠ p) :
    HomologousRel {x}ᶜ (affineChain g a) (affineChain g a') := by
  let H : C(stdSimplex ℝ (Fin (n + 1)) × unitInterval, X) :=
    ⟨fun q => g ((1 - (q.2 : ℝ)) • SingularSimplex.affine a q.1 +
      (q.2 : ℝ) • SingularSimplex.affine a' q.1), by fun_prop⟩
  obtain ⟨w, u, hu, hw⟩ := exists_boundary_eq_sub_of_homotopy ({x}ᶜ : Set X) H
    (fun t ht s hx => h t ht s (hg _ hx))
  have h1 : SingularSimplex.ofMap (H.comp ⟨fun t => (t, 1), by fun_prop⟩) =
      SingularSimplex.affineSimplex g a' :=
    congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t => by
      simp [H])
  have h0 : SingularSimplex.ofMap (H.comp ⟨fun t => (t, 0), by fun_prop⟩) =
      SingularSimplex.affineSimplex g a :=
    congrArg SingularSimplex.ofMap (ContinuousMap.ext fun t => by
      simp [H])
  rw [h1, h0] at hw
  exact ⟨w, u, hu, hw⟩

end Relative

/-! ### Triangles of a plane around a point -/

section Plane

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Barycentric coordinates are unique.**  If the edge vectors of a triangle `a` of a real
vector space are independent, as witnessed by an alternating form `ω`, two combinations of the
vertices with the same sum of coefficients agree only if the coefficients agree. -/
theorem eq_of_sum_smul_eq {ω : LinearMap.BilinForm ℝ E} (hω : ω.IsAlt) {a : Fin 3 → E}
    (ha : ω (a 1 - a 0) (a 2 - a 0) ≠ 0) {r t : Fin 3 → ℝ} (hsum : ∑ k, r k = ∑ k, t k)
    (h : ∑ k, r k • a k = ∑ k, t k • a k) : r = t := by
  simp only [Fin.sum_univ_three] at hsum h
  have h0 : r 0 - t 0 = -(r 1 - t 1) - (r 2 - t 2) := by linarith
  have key : (r 1 - t 1) • (a 1 - a 0) + (r 2 - t 2) • (a 2 - a 0) = 0 := by
    have h' : (r 0 - t 0) • a 0 + (r 1 - t 1) • a 1 + (r 2 - t 2) • a 2 = 0 := by
      rw [← sub_eq_zero] at h
      rw [← h]
      module
    rw [h0] at h'
    rw [← h']
    module
  have h1 : (r 1 - t 1) * ω (a 1 - a 0) (a 2 - a 0) = 0 := by
    have := congrArg (fun v => ω v (a 2 - a 0)) key
    simpa only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hω (a 2 - a 0), mul_zero, add_zero, map_zero, LinearMap.zero_apply] using this
  have h2 : (r 2 - t 2) * ω (a 1 - a 0) (a 2 - a 0) = 0 := by
    have := congrArg (fun v => ω (a 1 - a 0) v) key
    simpa only [map_add, map_smul, smul_eq_mul, hω (a 1 - a 0), mul_zero, zero_add,
      map_zero] using this
  have e1 : r 1 = t 1 := sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right ha)
  have e2 : r 2 = t 2 := sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right ha)
  funext k
  fin_cases k
  · change r 0 = t 0
    linarith
  · exact e1
  · exact e2

/-- A positive combination of two positive numbers along a segment. -/
theorem pos_of_segment {s A A' Ω : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hA : 0 < A) (hA' : 0 < A')
    (hΩ : 0 ≤ Ω) : 0 < (1 - s) ^ 2 * A + s * (1 - s) * Ω + s ^ 2 * A' := by
  have h1 : 0 ≤ s * (1 - s) * Ω := mul_nonneg (mul_nonneg hs0 (sub_nonneg.2 hs1)) hΩ
  rcases le_total s (1 / 2) with h | h
  · have h2 : 0 < (1 - s) ^ 2 * A := mul_pos (pow_pos (by linarith) 2) hA
    have h3 : 0 ≤ s ^ 2 * A' := mul_nonneg (sq_nonneg s) hA'.le
    linarith
  · have h2 : 0 < s ^ 2 * A' := mul_pos (pow_pos (by linarith) 2) hA'
    have h3 : 0 ≤ (1 - s) ^ 2 * A := mul_nonneg (sq_nonneg _) hA.le
    linarith

end Plane

section PlaneChains

variable {X : Type u} [TopologicalSpace X] {E : Type*} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] (g : C(E, X)) {x : X} {p : E}
  {ω : LinearMap.BilinForm ℝ E}

/-- The points of an affine triangle. -/
theorem affine_three (a : Fin 3 → E) (t : stdSimplex ℝ (Fin 3)) :
    SingularSimplex.affine a t = t 0 • a 0 + t 1 • a 1 + t 2 • a 2 := by
  rw [SingularSimplex.affine_apply, Fin.sum_univ_three]

/-- The boundary of a triangle with barycentre `p` and independent edge vectors misses `p`. -/
theorem affine_ne_of_barycentre (hω : ω.IsAlt) {a : Fin 3 → E}
    (hp : a 0 + a 1 + a 2 = (3 : ℝ) • p) (ha : ω (a 1 - a 0) (a 2 - a 0) ≠ 0)
    (t : stdSimplex ℝ (Fin 3)) (ht : ∃ i, t i = 0) : SingularSimplex.affine a t ≠ p := by
  intro h
  have h1 : (fun _ : Fin 3 => (1 / 3 : ℝ)) = fun k => t k := by
    refine eq_of_sum_smul_eq hω ha ?_ ?_
    · rw [stdSimplex.sum_eq_one t]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    · rw [← SingularSimplex.affine_apply, h, ← Finset.smul_sum, Fin.sum_univ_three, hp,
        smul_smul]
      norm_num
  obtain ⟨i, hi⟩ := ht
  have h2 := congrFun h1 i
  simp only [hi] at h2
  norm_num at h2

/-- **A segment of triangles with a common barycentre.**  Two triangles with barycentre `p`
whose pairs of edge vectors are positive for an alternating form `ω` and are joined by a
segment of positive pairs are homologous relative to the complement of the point under `p`. -/
theorem homologousRel_affineChain_of_barycentre (hg : ∀ q, g q = x → q = p) (hω : ω.IsAlt)
    {a a' : Fin 3 → E} (hp : a 0 + a 1 + a 2 = (3 : ℝ) • p)
    (hp' : a' 0 + a' 1 + a' 2 = (3 : ℝ) • p) (ha : 0 < ω (a 1 - a 0) (a 2 - a 0))
    (ha' : 0 < ω (a' 1 - a' 0) (a' 2 - a' 0))
    (hc : 0 ≤ ω (a 1 - a 0) (a' 2 - a' 0) + ω (a' 1 - a' 0) (a 2 - a 0)) :
    HomologousRel {x}ᶜ (affineChain g a) (affineChain g a') := by
  refine homologousRel_affineChain g hg a a' fun t ht s => ?_
  have e : (1 - (s : ℝ)) • SingularSimplex.affine a t + (s : ℝ) • SingularSimplex.affine a' t =
      SingularSimplex.affine (fun k => (1 - (s : ℝ)) • a k + (s : ℝ) • a' k) t := by
    simp only [SingularSimplex.affine_apply, Finset.smul_sum, smul_add, Finset.sum_add_distrib,
      smul_smul, mul_comm]
  rw [e]
  refine affine_ne_of_barycentre hω ?_ ?_ t ht
  · have h1 : (1 - (s : ℝ)) • a 0 + (s : ℝ) • a' 0 + ((1 - (s : ℝ)) • a 1 + (s : ℝ) • a' 1) +
        ((1 - (s : ℝ)) • a 2 + (s : ℝ) • a' 2) =
        (1 - (s : ℝ)) • (a 0 + a 1 + a 2) + (s : ℝ) • (a' 0 + a' 1 + a' 2) := by
      module
    rw [h1, hp, hp']
    module
  · have e1 : (1 - (s : ℝ)) • a 1 + (s : ℝ) • a' 1 - ((1 - (s : ℝ)) • a 0 + (s : ℝ) • a' 0) =
        (1 - (s : ℝ)) • (a 1 - a 0) + (s : ℝ) • (a' 1 - a' 0) := by
      module
    have e2 : (1 - (s : ℝ)) • a 2 + (s : ℝ) • a' 2 - ((1 - (s : ℝ)) • a 0 + (s : ℝ) • a' 0) =
        (1 - (s : ℝ)) • (a 2 - a 0) + (s : ℝ) • (a' 2 - a' 0) := by
      module
    have e3 : ω ((1 - (s : ℝ)) • (a 1 - a 0) + (s : ℝ) • (a' 1 - a' 0))
        ((1 - (s : ℝ)) • (a 2 - a 0) + (s : ℝ) • (a' 2 - a' 0)) =
        (1 - (s : ℝ)) ^ 2 * ω (a 1 - a 0) (a 2 - a 0) +
          (s : ℝ) * (1 - (s : ℝ)) * (ω (a 1 - a 0) (a' 2 - a' 0) + ω (a' 1 - a' 0) (a 2 - a 0)) +
            (s : ℝ) ^ 2 * ω (a' 1 - a' 0) (a' 2 - a' 0) := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [e1, e2, e3]
    exact (pos_of_segment s.2.1 s.2.2 ha ha' hc).ne'

/-- The triangle with barycentre `p` and edge vectors `f₁`, `f₂`. -/
noncomputable def barycentreTriangle (p f₁ f₂ : E) : Fin 3 → E :=
  ![p - (1 / 3 : ℝ) • (f₁ + f₂), p - (1 / 3 : ℝ) • (f₁ + f₂) + f₁,
    p - (1 / 3 : ℝ) • (f₁ + f₂) + f₂]

omit [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] in
/-- The barycentre of `barycentreTriangle p f₁ f₂` is `p`. -/
theorem barycentreTriangle_sum (p f₁ f₂ : E) :
    barycentreTriangle p f₁ f₂ 0 + barycentreTriangle p f₁ f₂ 1 + barycentreTriangle p f₁ f₂ 2 =
      (3 : ℝ) • p := by
  simp only [barycentreTriangle, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  module

omit [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] in
/-- The first edge vector of `barycentreTriangle p f₁ f₂` is `f₁`. -/
theorem barycentreTriangle_one_sub (p f₁ f₂ : E) :
    barycentreTriangle p f₁ f₂ 1 - barycentreTriangle p f₁ f₂ 0 = f₁ := by
  simp [barycentreTriangle]

omit [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] in
/-- The second edge vector of `barycentreTriangle p f₁ f₂` is `f₂`. -/
theorem barycentreTriangle_two_sub (p f₁ f₂ : E) :
    barycentreTriangle p f₁ f₂ 2 - barycentreTriangle p f₁ f₂ 0 = f₂ := by
  simp [barycentreTriangle]

/-- **Triangles with a common barycentre.**  Two triangles with barycentre `p` whose pairs of
edge vectors are positive for an alternating form are homologous relative to the complement of
the point under `p`: a quarter turn of the first, in one of the two directions, is joined to
both by segments of positive pairs. -/
theorem homologousRel_affineChain_of_barycentre_of_pos (hg : ∀ q, g q = x → q = p)
    (hω : ω.IsAlt) {a a' : Fin 3 → E} (hp : a 0 + a 1 + a 2 = (3 : ℝ) • p)
    (hp' : a' 0 + a' 1 + a' 2 = (3 : ℝ) • p) (ha : 0 < ω (a 1 - a 0) (a 2 - a 0))
    (ha' : 0 < ω (a' 1 - a' 0) (a' 2 - a' 0)) :
    HomologousRel {x}ᶜ (affineChain g a) (affineChain g a') := by
  have hneg : ∀ u v, ω u v = -ω v u := fun u v => (hω.neg_eq v u).symm
  by_cases hY : 0 ≤ ω (a 2 - a 0) (a' 2 - a' 0) - ω (a' 1 - a' 0) (a 1 - a 0)
  · have hm : 0 < ω (a 2 - a 0) (-(a 1 - a 0)) := by
      rw [map_neg, hneg, neg_neg]
      exact ha
    refine (homologousRel_affineChain_of_barycentre g hg hω hp
      (barycentreTriangle_sum p (a 2 - a 0) (-(a 1 - a 0))) ha ?_ ?_).trans
      (homologousRel_affineChain_of_barycentre g hg hω
        (barycentreTriangle_sum p (a 2 - a 0) (-(a 1 - a 0))) hp' ?_ ha' ?_)
    · rw [barycentreTriangle_one_sub, barycentreTriangle_two_sub]
      exact hm
    · rw [barycentreTriangle_one_sub, barycentreTriangle_two_sub, map_neg, hω, hω, neg_zero,
        add_zero]
    · rw [barycentreTriangle_one_sub, barycentreTriangle_two_sub]
      exact hm
    · rw [barycentreTriangle_one_sub, barycentreTriangle_two_sub, map_neg, ← sub_eq_add_neg]
      exact hY
  · have hm : 0 < ω (-(a 2 - a 0)) (a 1 - a 0) := by
      rw [map_neg, LinearMap.neg_apply, hneg, neg_neg]
      exact ha
    refine (homologousRel_affineChain_of_barycentre g hg hω hp
      (barycentreTriangle_sum p (-(a 2 - a 0)) (a 1 - a 0)) ha ?_ ?_).trans
      (homologousRel_affineChain_of_barycentre g hg hω
        (barycentreTriangle_sum p (-(a 2 - a 0)) (a 1 - a 0)) hp' ?_ ha' ?_)
    · rw [barycentreTriangle_one_sub, barycentreTriangle_two_sub]
      exact hm
    · rw [barycentreTriangle_one_sub, barycentreTriangle_two_sub, map_neg, LinearMap.neg_apply,
        hω, hω, neg_zero, add_zero]
    · rw [barycentreTriangle_one_sub, barycentreTriangle_two_sub]
      exact hm
    · rw [barycentreTriangle_one_sub, barycentreTriangle_two_sub, map_neg, LinearMap.neg_apply]
      linarith

/-- **Moving the barycentre to an inner point.**  A triangle with independent edge vectors
that has `p` in its open interior is homologous, relative to the complement of the point under
`p`, to its translate with barycentre `p`. -/
theorem homologousRel_affineChain_add (hg : ∀ q, g q = x → q = p) (hω : ω.IsAlt)
    {a : Fin 3 → E} (ha : ω (a 1 - a 0) (a 2 - a 0) ≠ 0) {t₀ : Fin 3 → ℝ} (ht₀ : ∀ k, 0 < t₀ k)
    (hsum : ∑ k, t₀ k = 1) (hp : ∑ k, t₀ k • a k = p) :
    HomologousRel {x}ᶜ (affineChain g a)
      (affineChain g fun k => a k + (p - (1 / 3 : ℝ) • (a 0 + a 1 + a 2))) := by
  refine homologousRel_affineChain g hg _ _ fun t ht s hEq => ?_
  have e : SingularSimplex.affine (fun k => a k + (p - (1 / 3 : ℝ) • (a 0 + a 1 + a 2))) t =
      SingularSimplex.affine a t + (p - (1 / 3 : ℝ) • (a 0 + a 1 + a 2)) := by
    simp only [SingularSimplex.affine_apply, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
      stdSimplex.sum_eq_one t, one_smul]
  rw [e] at hEq
  have h1 : SingularSimplex.affine a t =
      (1 - (s : ℝ)) • p + ((s : ℝ) / 3) • (a 0 + a 1 + a 2) := by
    rw [← sub_eq_zero]
    have h2 := sub_eq_zero.2 hEq
    rw [← h2]
    module
  have h2 : (fun k => t k) = fun k => (1 - (s : ℝ)) * t₀ k + (s : ℝ) / 3 := by
    refine eq_of_sum_smul_eq hω ha ?_ ?_
    · rw [stdSimplex.sum_eq_one t, Finset.sum_add_distrib, ← Finset.mul_sum, hsum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    · rw [← SingularSimplex.affine_apply, h1]
      simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum, hp,
        Fin.sum_univ_three]
  obtain ⟨i, hi⟩ := ht
  have h3 := congrFun h2 i
  simp only [hi] at h3
  have h4 : 0 ≤ (1 - (s : ℝ)) * t₀ i := mul_nonneg (sub_nonneg.2 s.2.2) (ht₀ i).le
  rcases le_total (s : ℝ) (1 / 2) with h | h
  · have h5 : 0 < (1 - (s : ℝ)) * t₀ i := mul_pos (by linarith) (ht₀ i)
    linarith [s.2.1]
  · linarith

/-- **Triangles around a point with the same orientation.**  Two triangles of a plane which
have `p` in their open interiors and whose pairs of edge vectors have the same sign for an
alternating form are homologous relative to the complement of the point under `p`. -/
theorem homologousRel_affineChain_of_mul_pos (hg : ∀ q, g q = x → q = p) (hω : ω.IsAlt)
    {a a' : Fin 3 → E} {t₀ t₀' : Fin 3 → ℝ} (ht₀ : ∀ k, 0 < t₀ k) (hsum : ∑ k, t₀ k = 1)
    (hp : ∑ k, t₀ k • a k = p) (ht₀' : ∀ k, 0 < t₀' k) (hsum' : ∑ k, t₀' k = 1)
    (hp' : ∑ k, t₀' k • a' k = p)
    (h : 0 < ω (a 1 - a 0) (a 2 - a 0) * ω (a' 1 - a' 0) (a' 2 - a' 0)) :
    HomologousRel {x}ᶜ (affineChain g a) (affineChain g a') := by
  wlog ha : 0 < ω (a 1 - a 0) (a 2 - a 0) generalizing ω
  · refine this hω.neg ?_ ?_
    · simpa only [LinearMap.neg_apply, neg_mul_neg] using h
    · rw [LinearMap.neg_apply, LinearMap.neg_apply, neg_pos]
      exact lt_of_le_of_ne (not_lt.1 ha) fun h0 => by rw [h0, zero_mul] at h; exact lt_irrefl _ h
  have ha' : 0 < ω (a' 1 - a' 0) (a' 2 - a' 0) := (pos_iff_pos_of_mul_pos h).1 ha
  refine (homologousRel_affineChain_add g hg hω ha.ne' ht₀ hsum hp).trans
    ((homologousRel_affineChain_of_barycentre_of_pos g hg hω ?_ ?_ ?_ ?_).trans
      (homologousRel_affineChain_add g hg hω ha'.ne' ht₀' hsum' hp').symm)
  · module
  · module
  · simpa only [add_sub_add_right_eq_sub] using ha
  · simpa only [add_sub_add_right_eq_sub] using ha'

/-- **Exchanging two vertices.**  A triangle with independent edge vectors which has `p` in its
open interior, plus the triangle with its last two vertices exchanged, is homologous to zero
relative to the complement of the point under `p`. -/
theorem homologousRel_affineChain_add_swap (hg : ∀ q, g q = x → q = p) (hω : ω.IsAlt)
    {a : Fin 3 → E} (ha : ω (a 1 - a 0) (a 2 - a 0) ≠ 0) {t₀ : Fin 3 → ℝ} (ht₀ : ∀ k, 0 < t₀ k)
    (hsum : ∑ k, t₀ k = 1) (hp : ∑ k, t₀ k • a k = p) :
    HomologousRel {x}ᶜ (affineChain g a + affineChain g ![a 0, a 2, a 1]) 0 := by
  have ea : a = ![a 0, a 1, a 2] := by
    funext k
    fin_cases k <;> rfl
  have hb := singularChainBoundary_affineChain_four g (a 0) (a 1) (a 2) (a 1)
  refine ⟨affineChain g ![a 0, a 1, a 2, a 1],
    -(affineChain g ![a 1, a 2, a 1] + affineChain g ![a 0, a 1, a 1]),
    Submodule.neg_mem _ (Submodule.add_mem _ ?_ ?_), ?_⟩
  · refine affineChain_mem_singularChainsIn g _ fun (s : stdSimplex ℝ (Fin 3)) hx => ?_
    have h1 := hg _ hx
    have h2 : ![0, s 0 + s 2, s 1] = t₀ := by
      refine eq_of_sum_smul_eq hω ha ?_ ?_
      · rw [hsum, ← stdSimplex.sum_eq_one s]
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        ring
      · rw [hp, ← h1, affine_three]
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        module
    have h3 := congrFun h2 0
    exact (ht₀ 0).ne' h3.symm
  · refine affineChain_mem_singularChainsIn g _ fun (s : stdSimplex ℝ (Fin 3)) hx => ?_
    have h1 := hg _ hx
    have h2 : ![s 0, s 1 + s 2, 0] = t₀ := by
      refine eq_of_sum_smul_eq hω ha ?_ ?_
      · rw [hsum, ← stdSimplex.sum_eq_one s]
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        ring
      · rw [hp, ← h1, affine_three]
        simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        module
    have h3 := congrFun h2 2
    exact (ht₀ 2).ne' h3.symm
  · rw [hb, congrArg (affineChain g) ea]
    abel

/-- **Triangles around a point with opposite orientations.**  The sum of two triangles of a
plane which have `p` in their open interiors and whose pairs of edge vectors have opposite
signs for an alternating form is homologous to zero relative to the complement of the point
under `p`. -/
theorem homologousRel_affineChain_add_of_mul_neg (hg : ∀ q, g q = x → q = p) (hω : ω.IsAlt)
    {a a' : Fin 3 → E} {t₀ t₀' : Fin 3 → ℝ} (ht₀ : ∀ k, 0 < t₀ k) (hsum : ∑ k, t₀ k = 1)
    (hp : ∑ k, t₀ k • a k = p) (ht₀' : ∀ k, 0 < t₀' k) (hsum' : ∑ k, t₀' k = 1)
    (hp' : ∑ k, t₀' k • a' k = p)
    (h : ω (a 1 - a 0) (a 2 - a 0) * ω (a' 1 - a' 0) (a' 2 - a' 0) < 0) :
    HomologousRel {x}ᶜ (affineChain g a + affineChain g a') 0 := by
  have ha' : ω (a' 1 - a' 0) (a' 2 - a' 0) ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at h
    exact lt_irrefl _ h
  have h1 : HomologousRel {x}ᶜ (affineChain g a) (affineChain g ![a' 0, a' 2, a' 1]) := by
    refine homologousRel_affineChain_of_mul_pos g hg hω ht₀ hsum hp
      (t₀' := ![t₀' 0, t₀' 2, t₀' 1]) ?_ ?_ ?_ ?_
    · intro k
      fin_cases k
      · exact ht₀' 0
      · exact ht₀' 2
      · exact ht₀' 1
    · rw [← hsum']
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      ring
    · rw [← hp']
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      abel
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      rw [← hω.neg_eq (a' 1 - a' 0) (a' 2 - a' 0), mul_neg, neg_pos]
      exact h
  have h2 := homologousRel_affineChain_add_swap g hg hω ha' ht₀' hsum' hp'
  have h3 := (h1.add (HomologousRel.refl {x}ᶜ (affineChain g a'))).trans
    (by rwa [add_comm] at h2)
  exact h3

end PlaneChains

/-! ### Cycles carried by a subset that contracts in the space -/

section Contraction

variable {X : Type u} [TopologicalSpace X]

/-- The image of a chain under a constant map is a multiple of the constant simplex. -/
theorem exists_singularChainPush_const_eq {Y : Type u} [TopologicalSpace Y] (x₀ : X) (n : ℕ)
    (z : singularChain Y n) :
    ∃ m : ℤ, singularChainPush n (ContinuousMap.const Y x₀) z =
      Finsupp.single (SingularSimplex.ofMap (ContinuousMap.const _ x₀)) m := by
  induction z using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp⟩
  | add f g hf hg =>
    obtain ⟨m, hm⟩ := hf
    obtain ⟨m', hm'⟩ := hg
    exact ⟨m + m', by rw [map_add, hm, hm', Finsupp.single_add]⟩
  | single σ a =>
    refine ⟨a, ?_⟩
    rw [singularChainPush_single]
    exact congrArg (fun τ => Finsupp.single τ a) (SingularSimplex.ext_toMap fun t => by
      rw [toMap_singularSimplexMap, SingularSimplex.toMap_ofMap]
      rfl)

/-- **A cycle in a subset that contracts in the space bounds.**  If the inclusion of `S` is
homotopic to a constant map, every cycle of degree two carried by `S` is a boundary. -/
theorem exists_boundary_eq_of_mem_singularChainsIn {S : Set X} {x₀ : X}
    (H : ((ContinuousMap.id X).restrict S).Homotopy (ContinuousMap.const S x₀))
    {u : singularChain X 2} (hu : u ∈ singularChainsIn X S 2)
    (hcyc : singularChainBoundary X 2 u = 0) :
    ∃ w : singularChain X 3, singularChainBoundary X 3 w = u := by
  obtain ⟨v, rfl⟩ := hu
  change singularChainBoundary X 2 (singularChainPush 2 ((ContinuousMap.id X).restrict S) v) = 0
    at hcyc
  have hinj : Function.Injective ((ContinuousMap.id X).restrict S) := fun y y' h =>
    Subtype.ext h
  have hv : singularChainBoundary S 2 v = 0 := by
    rw [singularChainBoundary_singularChainPush] at hcyc
    exact Finsupp.mapDomain_injective (singularSimplexMap_injective 1 hinj)
      (hcyc.trans Finsupp.mapDomain_zero.symm)
  obtain ⟨w, hw⟩ := exists_boundary_eq_mapDomain_sub_of_homotopy H v hv
  obtain ⟨m, hm⟩ := exists_singularChainPush_const_eq x₀ 2 v
  have hm0 : m = 0 := by
    have h1 : singularChainBoundary X 2 (singularChainPush 2 (ContinuousMap.const S x₀) v) = 0 := by
      rw [singularChainBoundary_singularChainPush, hv, map_zero]
    rw [hm, singularChainBoundary_single_succ, Fin.sum_univ_three] at h1
    have hδ : ∀ i : Fin 3, (TopCat.toSSet.obj (TopCat.of X)).δ i
        (SingularSimplex.ofMap (ContinuousMap.const (stdSimplex ℝ (Fin 3)) x₀)) =
        SingularSimplex.ofMap (ContinuousMap.const (stdSimplex ℝ (Fin 2)) x₀) := fun i => rfl
    simp only [hδ] at h1
    have h2 : Finsupp.single (SingularSimplex.ofMap
        (ContinuousMap.const (stdSimplex ℝ (Fin 2)) x₀)) m = (0 : singularChain X 1) := by
      rw [← h1]
      simp
    exact Finsupp.single_eq_zero.1 h2
  refine ⟨-w, ?_⟩
  rw [map_neg, hw]
  change -(singularChainPush 2 (ContinuousMap.const S x₀) v - _) = _
  rw [hm, hm0, Finsupp.single_zero, zero_sub, neg_neg]

/-- Cycles of degree two which are homologous relative to a subset that contracts in the space
differ by a boundary. -/
theorem HomologousRel.exists_boundary_eq_sub {S : Set X} {x₀ : X}
    (H : ((ContinuousMap.id X).restrict S).Homotopy (ContinuousMap.const S x₀))
    {z z' : singularChain X 2} (h : HomologousRel S z z')
    (hz : singularChainBoundary X 2 z = 0) (hz' : singularChainBoundary X 2 z' = 0) :
    ∃ w : singularChain X 3, singularChainBoundary X 3 w = z' - z := by
  obtain ⟨w, u, hu, hw⟩ := h
  have hcyc : singularChainBoundary X 2 u = 0 := by
    have h1 : u = z' - z - singularChainBoundary X 3 w := by
      rw [hw]
      abel
    rw [h1, map_sub, map_sub, hz, hz', singularChainBoundary_singularChainBoundary 1 w]
    simp
  obtain ⟨w', hw'⟩ := exists_boundary_eq_of_mem_singularChainsIn H hu hcyc
  exact ⟨w + w', by rw [map_add, hw, hw']; abel⟩

/-- **Vanishing homology makes cycles bound.**  If the integral singular homology of a space, as
Mathlib defines it, vanishes in a positive degree, every singular cycle of that degree, as a
finite combination of singular simplices, is a boundary. -/
theorem exists_boundary_eq_of_subsingleton_homology (n : ℕ)
    (h : Subsingleton ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X)).homology (n + 1)))
    {c : singularChain X (n + 1)} (hc : singularChainBoundary X (n + 1) c = 0) :
    ∃ b : singularChain X (n + 2), singularChainBoundary X (n + 2) b = c := by
  set K := ((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of X) with hK
  have hex : (K.sc' (n + 2) (n + 1) n).Exact :=
    (K.exactAt_iff' (n + 2) (n + 1) n (by simp) (by simp)).1
      ((K.exactAt_iff_isZero_homology (n + 1)).2 (ModuleCat.isZero_of_subsingleton _))
  let x : K.X (n + 1) := (singularChainLinearEquivFinsupp ℤ X (n + 1)).symm c
  have hx : (K.d (n + 1) n).hom x = 0 := by
    apply (singularChainLinearEquivFinsupp ℤ X n).injective
    have h1 : singularChainBoundary X (n + 1) (singularChainLinearEquivFinsupp ℤ X (n + 1) x) =
        singularChainLinearEquivFinsupp ℤ X n ((K.d (n + 1) n).hom x) :=
      LinearMap.congr_fun (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := X) n) x
    rw [← h1, LinearEquiv.apply_symm_apply, hc, map_zero]
  obtain ⟨y, hy⟩ : ∃ y : K.X (n + 2), (K.d (n + 2) (n + 1)).hom y = x :=
    (ShortComplex.moduleCat_exact_iff _).1 hex x hx
  refine ⟨singularChainLinearEquivFinsupp ℤ X (n + 2) y, ?_⟩
  have h2 : singularChainBoundary X (n + 2) (singularChainLinearEquivFinsupp ℤ X (n + 2) y) =
      singularChainLinearEquivFinsupp ℤ X (n + 1) ((K.d (n + 2) (n + 1)).hom y) :=
    LinearMap.congr_fun
      (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := X) (n + 1)) y
  rw [h2, hy]
  exact LinearEquiv.apply_symm_apply _ _

end Contraction

/-! ### The determinant of a plane in a basis -/

section PlaneDet

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The determinant of two vectors of a plane in the basis `B`, as a bilinear form. -/
noncomputable def planeDet (B : Basis (Fin 2) ℝ E) : LinearMap.BilinForm ℝ E :=
  LinearMap.mk₂ ℝ (fun u v => B.repr u 0 * B.repr v 1 - B.repr u 1 * B.repr v 0)
    (fun u u' v => by simp only [map_add, Finsupp.add_apply]; ring)
    (fun c u v => by simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]; ring)
    (fun u v v' => by simp only [map_add, Finsupp.add_apply]; ring)
    (fun c u v => by simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]; ring)

/-- The determinant of two vectors in coordinates. -/
theorem planeDet_apply (B : Basis (Fin 2) ℝ E) (u v : E) :
    planeDet B u v = B.repr u 0 * B.repr v 1 - B.repr u 1 * B.repr v 0 :=
  rfl

/-- The determinant is alternating. -/
theorem planeDet_isAlt (B : Basis (Fin 2) ℝ E) : (planeDet B).IsAlt := fun u => by
  rw [planeDet_apply]
  ring

/-- The determinant of the vectors of a basis `B'` in the basis `B`. -/
theorem planeDet_basis (B B' : Basis (Fin 2) ℝ E) : planeDet B (B' 0) (B' 1) = B.det B' := by
  rw [planeDet_apply, Basis.det_apply, Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply]
  ring

end PlaneDet

end AlgebraicTopology

/-! ### The sphere -/

namespace Manifold

open AlgebraicTopology
open scoped Manifold

/-- **The punctured sphere contracts in the sphere.**  The inclusion of the complement of a
point `x` of the sphere `Sⁿ` is homotopic to a constant map, along the rays of Mathlib's chart
at the antipode of `x`, whose domain is the complement of `x`. -/
theorem exists_homotopy_restrict_compl_singleton_sphere (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    ∃ x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      Nonempty (((ContinuousMap.id _).restrict
        ({x}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))).Homotopy
          (ContinuousMap.const _ x₀)) := by
  obtain ⟨-, -, -, -, hsrc, htgt, -, -⟩ := exists_linearMap_extChartAt_sphere n (-x)
  rw [neg_neg] at hsrc
  have hsymm : Continuous (extChartAt (𝓡 n) (-x)).symm :=
    continuousOn_univ.1 (htgt ▸ continuousOn_extChartAt_symm (-x))
  have hψ : Continuous
      fun y : ({x}ᶜ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) =>
        extChartAt (𝓡 n) (-x) y :=
    (continuousOn_extChartAt (-x)).comp_continuous continuous_subtype_val fun y => by
      rw [hsrc]
      exact y.2
  refine ⟨(extChartAt (𝓡 n) (-x)).symm 0, ⟨{
    toFun := fun q => (extChartAt (𝓡 n) (-x)).symm
      ((1 - (q.1 : ℝ)) • extChartAt (𝓡 n) (-x) q.2)
    continuous_toFun := hsymm.comp
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (hψ.comp continuous_snd))
    map_zero_left := fun y => ?_
    map_one_left := fun y => ?_ }⟩⟩
  · change (extChartAt (𝓡 n) (-x)).symm ((1 - ((0 : unitInterval) : ℝ)) •
      extChartAt (𝓡 n) (-x) y) = y
    rw [Set.Icc.coe_zero, sub_zero, one_smul]
    exact (extChartAt (𝓡 n) (-x)).left_inv (by rw [hsrc]; exact y.2)
  · change (extChartAt (𝓡 n) (-x)).symm ((1 - ((1 : unitInterval) : ℝ)) •
      extChartAt (𝓡 n) (-x) y) = (extChartAt (𝓡 n) (-x)).symm 0
    rw [Set.Icc.coe_one, sub_self, zero_smul]

/-- **The local classes of two fundamental cycles of `S²` agree.**  Two fundamental cycles of
the sphere `S²` for the same orientation are homologous relative to the complement of any
point `x`: in Mathlib's chart at `x` the two triangles given by the definition have the same
orientation, or opposite orientations and opposite signs. -/
theorem homologousRel_compl_singleton_of_isFundamentalCycle_sphere
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
    {o : Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    {z z' : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2}
    (hz : IsFundamentalCycle o z) (hz' : IsFundamentalCycle o z') :
    HomologousRel {x}ᶜ z z' := by
  obtain ⟨-, -, -, -, -, htgt, -, -⟩ := exists_linearMap_extChartAt_sphere 2 x
  have hx : (𝓡 2).IsInteriorPoint x := BoundarylessManifold.isInteriorPoint
  obtain ⟨a, b, t₀, τ, w, u, c, hb, hor, ht₀, hp, hτ, hu, hw⟩ := hz.2.2 x hx
  obtain ⟨a', b', t₀', τ', w', u', c', hb', hor', ht₀', hp', hτ', hu', hw'⟩ := hz'.2.2 x hx
  let g : C(EuclideanSpace ℝ (Fin 2), Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨(extChartAt (𝓡 2) x).symm, continuousOn_univ.1 (htgt ▸ continuousOn_extChartAt_symm x)⟩
  have hg : ∀ q, g q = x → q = extChartAt (𝓡 2) x x := fun q hq => by
    have h1 := (extChartAt (𝓡 2) x).right_inv (show q ∈ (extChartAt (𝓡 2) x).target by
      rw [htgt]
      trivial)
    rw [← h1]
    exact congrArg _ hq
  have hτa : τ = SingularSimplex.affineSimplex g a := SingularSimplex.ext_toMap fun t => by
    rw [SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
    exact (hτ t).2
  have hτa' : τ' = SingularSimplex.affineSimplex g a' := SingularSimplex.ext_toMap fun t => by
    rw [SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
    exact (hτ' t).2
  have hc : Finsupp.single τ c = c • affineChain g a := by
    rw [hτa, affineChain, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hc' : Finsupp.single τ' c' = c' • affineChain g a' := by
    rw [hτa', affineChain, Finsupp.smul_single, smul_eq_mul, mul_one]
  have h1 : HomologousRel {x}ᶜ (c • affineChain g a) z := ⟨w, u, hu, by rw [hw, hc]⟩
  have h2 : HomologousRel {x}ᶜ (c' • affineChain g a') z' := ⟨w', u', hu', by rw [hw', hc']⟩
  refine h1.symm.trans (HomologousRel.trans ?_ h2)
  -- the bases of edge vectors, indexed by `Fin 2`
  let e : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))) ≃ Fin 2 := finCongr finrank_euclideanSpace_fin
  let B : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := b.reindex e
  let B' : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := b'.reindex e
  have hB0 : B 0 = a 1 - a 0 := by
    change (b.reindex e) 0 = _
    rw [Basis.reindex_apply]
    exact hb _ 1 (by simp [e])
  have hB1 : B 1 = a 2 - a 0 := by
    change (b.reindex e) 1 = _
    rw [Basis.reindex_apply]
    exact hb _ 2 (by simp [e])
  have hB0' : B' 0 = a' 1 - a' 0 := by
    change (b'.reindex e) 0 = _
    rw [Basis.reindex_apply]
    exact hb' _ 1 (by simp [e])
  have hB1' : B' 1 = a' 2 - a' 0 := by
    change (b'.reindex e) 1 = _
    rw [Basis.reindex_apply]
    exact hb' _ 2 (by simp [e])
  have hdet : B.det B' = b.det b' := by
    change (b.reindex e).det (b'.reindex e) = _
    rw [Basis.det_reindex]
    congr 1
    funext i
    simp
  have hω1 : planeDet B (a 1 - a 0) (a 2 - a 0) = 1 := by
    rw [← hB0, ← hB1, planeDet_basis, Basis.det_self]
  have hω2 : planeDet B (a' 1 - a' 0) (a' 2 - a' 0) = b.det b' := by
    rw [← hB0', ← hB1', planeDet_basis, hdet]
  by_cases hcc : c = c'
  · have hpos : 0 < b.det b' := by
      refine (Basis.orientation_eq_iff_det_pos b b').1 ?_
      rcases hor with ⟨h, h1⟩ | ⟨h, h1⟩ <;> rcases hor' with ⟨h', h1'⟩ | ⟨h', h1'⟩
      · rw [h, h']
      · omega
      · omega
      · rw [h, h']
    rw [← hcc]
    exact (homologousRel_affineChain_of_mul_pos g hg (planeDet_isAlt B) ht₀ t₀.2.2 hp ht₀'
      t₀'.2.2 hp' (by rw [hω1, hω2, one_mul]; exact hpos)).zsmul c
  · have hne : b.orientation ≠ b'.orientation := by
      refine (Basis.orientation_ne_iff_eq_neg b' b.orientation).2 ?_
      rcases hor with ⟨h, h1⟩ | ⟨h, h1⟩ <;> rcases hor' with ⟨h', h1'⟩ | ⟨h', h1'⟩
      · omega
      · rw [h, h']
        exact (neg_neg (o.toFun x)).symm
      · rw [h, h']
      · omega
    have hneg : b.det b' < 0 :=
      lt_of_le_of_ne (not_lt.1 fun h => hne ((Basis.orientation_eq_iff_det_pos b b').2 h))
        (b.isUnit_det b').ne_zero
    have hc2 : c = -c' := by
      rcases hor with ⟨-, h1⟩ | ⟨-, h1⟩ <;> rcases hor' with ⟨-, h1'⟩ | ⟨-, h1'⟩ <;> omega
    refine HomologousRel.of_sub ?_
    have h3 := (homologousRel_affineChain_add_of_mul_neg g hg (planeDet_isAlt B) ht₀ t₀.2.2 hp
      ht₀' t₀'.2.2 hp' (by rw [hω1, hω2, one_mul]; exact hneg)).zsmul c'
    rw [smul_zero] at h3
    convert h3 using 1
    rw [hc2]
    module

/-- **The fundamental cycles of the sphere `S²` are unique up to a boundary.**  Two fundamental
cycles of the sphere `S²` for the same orientation differ by the boundary of a singular
`3`-chain: their local classes at a point agree, and a cycle in the punctured sphere bounds. -/
theorem exists_boundary_eq_sub_of_isFundamentalCycle_sphere
    {o : Orientation (𝓡 2) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    {z z' : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 2}
    (hz : IsFundamentalCycle o z) (hz' : IsFundamentalCycle o z') :
    ∃ w : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 3,
      singularChainBoundary (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 3 w = z' - z := by
  let x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨x₀, ⟨H⟩⟩ := exists_homotopy_restrict_compl_singleton_sphere 2 x
  exact (homologousRel_compl_singleton_of_isFundamentalCycle_sphere x hz hz').exists_boundary_eq_sub
    H hz.boundary_eq_zero hz'.boundary_eq_zero

/-- **The singular `3`-cycles of the sphere `S²` are boundaries**: the third homology group of
the sphere vanishes. -/
theorem exists_boundary_eq_of_isCycle_three_sphere
    {c : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 3}
    (hc : singularChainBoundary (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 3 c = 0) :
    ∃ b : singularChain (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 4,
      singularChainBoundary (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) 4 b = c :=
  exists_boundary_eq_of_subsingleton_homology 2
    (subsingleton_singularHomology_sphere (R := ℤ) (M := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := 3)
      (d := 2) (by norm_num) (by norm_num)) hc

end Manifold
