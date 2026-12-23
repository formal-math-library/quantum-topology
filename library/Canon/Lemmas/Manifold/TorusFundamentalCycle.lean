/-
A fundamental cycle of the flat torus of dimension two.
-/
import Canon.Manifold.FundamentalCycle
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.AlgebraicTopology.Prism

/-!
# A fundamental cycle of the flat torus

The unit square of the plane, cut along its diagonal into two triangles and read in the torus
`ℝ² / ℤ²`, is a fundamental cycle of the torus with its standard orientation.

The proof is a computation with affine singular simplices of the plane read through the covering
projection.  The boundary of the prism between two affine triangles is the difference of the
triangles up to the prisms over the edges (`AlgebraicTopology.singularChainBoundary_affinePrism`).
Translating the two triangles of the square by any vector changes their difference by a boundary,
because the prisms over opposite edges of the square agree in the torus; so the point `x` at
which the cycle is tested may be taken to be the barycentre of the first triangle, and shrinking
that triangle towards `x` moves it, outside `x`, to a small triangle in the chart at `x`.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace AlgebraicTopology

section AffinePrism

variable {X : Type u} [TopologicalSpace X] {E : Type*} [AddCommGroup E] [Module ℝ E]
  [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] (g : C(E, X))

/-- The singular chain of an affine simplex with vertices `p`, read through `g`. -/
noncomputable def affineChain {n : ℕ} (p : Fin (n + 1) → E) : singularChain X n :=
  Finsupp.single (SingularSimplex.affineSimplex g p) 1

/-- The boundary of the chain of an affine simplex is the alternating sum of the chains of its
faces. -/
theorem singularChainBoundary_affineChain {n : ℕ} (p : Fin (n + 2) → E) :
    singularChainBoundary X (n + 1) (affineChain g p) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • affineChain g (p ∘ i.succAbove) := by
  rw [affineChain, singularChainBoundary_single_succ]
  exact Finset.sum_congr rfl fun i _ => by rw [SingularSimplex.δ_affineSimplex]; rfl

/-- The boundary of an affine segment. -/
theorem singularChainBoundary_affineChain_two (p0 p1 : E) :
    singularChainBoundary X 1 (affineChain g ![p0, p1]) =
      affineChain g ![p1] - affineChain g ![p0] := by
  have h0 : ![p0, p1] ∘ Fin.succAbove (0 : Fin 2) = ![p1] := by
    funext i; fin_cases i; rfl
  have h1 : ![p0, p1] ∘ Fin.succAbove (1 : Fin 2) = ![p0] := by
    funext i; fin_cases i; rfl
  rw [singularChainBoundary_affineChain, Fin.sum_univ_two, h0, h1]
  simp [sub_eq_add_neg]

/-- The boundary of an affine triangle. -/
theorem singularChainBoundary_affineChain_three (p0 p1 p2 : E) :
    singularChainBoundary X 2 (affineChain g ![p0, p1, p2]) =
      affineChain g ![p1, p2] - affineChain g ![p0, p2] + affineChain g ![p0, p1] := by
  have h0 : ![p0, p1, p2] ∘ Fin.succAbove (0 : Fin 3) = ![p1, p2] := by
    funext i; fin_cases i <;> rfl
  have h1 : ![p0, p1, p2] ∘ Fin.succAbove (1 : Fin 3) = ![p0, p2] := by
    funext i; fin_cases i <;> rfl
  have h2 : ![p0, p1, p2] ∘ Fin.succAbove (2 : Fin 3) = ![p0, p1] := by
    funext i; fin_cases i <;> rfl
  rw [singularChainBoundary_affineChain, Fin.sum_univ_three, h0, h1, h2]
  simp [sub_eq_add_neg]

/-- The boundary of an affine tetrahedron. -/
theorem singularChainBoundary_affineChain_four (p0 p1 p2 p3 : E) :
    singularChainBoundary X 3 (affineChain g ![p0, p1, p2, p3]) =
      affineChain g ![p1, p2, p3] - affineChain g ![p0, p2, p3] + affineChain g ![p0, p1, p3] -
        affineChain g ![p0, p1, p2] := by
  have h0 : ![p0, p1, p2, p3] ∘ Fin.succAbove (0 : Fin 4) = ![p1, p2, p3] := by
    funext i; fin_cases i <;> rfl
  have h1 : ![p0, p1, p2, p3] ∘ Fin.succAbove (1 : Fin 4) = ![p0, p2, p3] := by
    funext i; fin_cases i <;> rfl
  have h2 : ![p0, p1, p2, p3] ∘ Fin.succAbove (2 : Fin 4) = ![p0, p1, p3] := by
    funext i; fin_cases i <;> rfl
  have h3 : ![p0, p1, p2, p3] ∘ Fin.succAbove (3 : Fin 4) = ![p0, p1, p2] := by
    funext i; fin_cases i <;> rfl
  rw [singularChainBoundary_affineChain, Fin.sum_univ_four, h0, h1, h2, h3]
  simp [sub_eq_add_neg]

/-- The prism between the affine triangles `a0 a1 a2` and `b0 b1 b2`, cut into three affine
tetrahedra. -/
noncomputable def affinePrism (a0 a1 a2 b0 b1 b2 : E) : singularChain X 3 :=
  affineChain g ![a0, b0, b1, b2] - affineChain g ![a0, a1, b1, b2] +
    affineChain g ![a0, a1, a2, b2]

/-- The prism between the affine segments `a0 a1` and `b0 b1`, cut into two affine triangles. -/
noncomputable def affineEdgePrism (a0 a1 b0 b1 : E) : singularChain X 2 :=
  affineChain g ![a0, b0, b1] - affineChain g ![a0, a1, b1]

/-- The boundary of the prism between two affine triangles: the second triangle minus the first,
up to the prisms over the three edges. -/
theorem singularChainBoundary_affinePrism (a0 a1 a2 b0 b1 b2 : E) :
    singularChainBoundary X 3 (affinePrism g a0 a1 a2 b0 b1 b2) =
      affineChain g ![b0, b1, b2] - affineChain g ![a0, a1, a2] +
        affineEdgePrism g a0 a2 b0 b2 - affineEdgePrism g a0 a1 b0 b1 -
          affineEdgePrism g a1 a2 b1 b2 := by
  rw [affinePrism, map_add, map_sub, singularChainBoundary_affineChain_four,
    singularChainBoundary_affineChain_four, singularChainBoundary_affineChain_four,
    affineEdgePrism, affineEdgePrism, affineEdgePrism]
  abel

/-- The chain of an affine simplex whose image under `g` lies in `S` is carried by `S`. -/
theorem affineChain_mem_singularChainsIn {S : Set X} {n : ℕ} (p : Fin (n + 1) → E)
    (h : ∀ s, g (SingularSimplex.affine p s) ∈ S) : affineChain g p ∈ singularChainsIn X S n :=
  single_mem_singularChainsIn_of_forall_mem _ (fun t => by
    rw [SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap]
    exact h t) 1

end AffinePrism

end AlgebraicTopology

namespace Manifold

namespace FlatTorus

open scoped Manifold
open AlgebraicTopology Module

/-- The covering projection of the torus of dimension `d`, as a continuous map. -/
def projMap (d : ℕ) : C(EuclideanSpace ℝ (Fin d), FlatTorus d) := ⟨proj, continuous_proj⟩

/-- A coordinate of a point of an affine simplex of Euclidean space. -/
theorem affine_apply_coord {d n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    (s : stdSimplex ℝ (Fin (n + 1))) (i : Fin d) :
    SingularSimplex.affine p s i = ∑ k, s k * p k i := by
  simp [SingularSimplex.affine_apply]

/-- Translating the vertices of an affine simplex translates its points. -/
theorem affine_add {d n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    (v : EuclideanSpace ℝ (Fin d)) (s : stdSimplex ℝ (Fin (n + 1))) :
    SingularSimplex.affine (fun k => p k + v) s = SingularSimplex.affine p s + v := by
  have h1 : ∑ k, (s : Fin (n + 1) → ℝ) k = 1 := s.2.2
  simp only [SingularSimplex.affine_apply, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul,
    h1, one_smul]

/-- Translating the vertices of an affine simplex by a vector of the lattice does not change the
simplex read in the torus. -/
theorem affineSimplex_projMap_add {d n : ℕ} (p : Fin (n + 1) → EuclideanSpace ℝ (Fin d))
    {v : EuclideanSpace ℝ (Fin d)} (hv : proj v = 0) :
    SingularSimplex.affineSimplex (projMap d) (fun k => p k + v) =
      SingularSimplex.affineSimplex (projMap d) p := by
  refine SingularSimplex.ext_toMap fun s => ?_
  rw [SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap, SingularSimplex.affineSimplex,
    SingularSimplex.toMap_ofMap]
  change proj (SingularSimplex.affine (fun k => p k + v) s) = proj (SingularSimplex.affine p s)
  rw [affine_add, proj_add, hv, add_zero]

/-- A positive combination with weights in the standard simplex is positive. -/
theorem sum_mul_pos {n : ℕ} (s : stdSimplex ℝ (Fin (n + 1))) {c : Fin (n + 1) → ℝ}
    (hc : ∀ k, 0 < c k) : 0 < ∑ k, s k * c k := by
  have h1 : ∑ k, (s : Fin (n + 1) → ℝ) k = 1 := s.2.2
  have h0 : ∀ k, 0 ≤ (s : Fin (n + 1) → ℝ) k := s.2.1
  obtain ⟨k₀, hk₀⟩ : ∃ k, 0 < (s : Fin (n + 1) → ℝ) k := by
    by_contra hcon
    push Not at hcon
    have : ∑ k, (s : Fin (n + 1) → ℝ) k = 0 :=
      Finset.sum_eq_zero fun k _ => le_antisymm (hcon k) (h0 k)
    rw [h1] at this
    exact one_ne_zero this
  exact Finset.sum_pos' (fun k _ => mul_nonneg (h0 k) (hc k).le)
    ⟨k₀, Finset.mem_univ _, mul_pos hk₀ (hc k₀)⟩

/-- An affine simplex of the plane whose vertices differ from `y` by less than one in both
coordinates and lie strictly on one side of a line through `y` misses, in the torus, the image
of `y`. -/
theorem proj_affine_ne {n : ℕ} (y : EuclideanSpace ℝ (Fin 2))
    (p : Fin (n + 1) → EuclideanSpace ℝ (Fin 2)) (α β : ℝ)
    (hbox : ∀ k i, |p k i - y i| < 1)
    (hpos : ∀ k, 0 < α * (p k 0 - y 0) + β * (p k 1 - y 1))
    (s : stdSimplex ℝ (Fin (n + 1))) : proj (SingularSimplex.affine p s) ≠ proj y := by
  intro h
  have h1 : ∑ k, (s : Fin (n + 1) → ℝ) k = 1 := s.2.2
  have hd : ∀ i, ∑ k, s k * (p k i - y i) = SingularSimplex.affine p s i - y i := by
    intro i
    rw [affine_apply_coord]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, one_mul]
  have hzero : ∀ i, SingularSimplex.affine p s i - y i = 0 := by
    intro i
    obtain ⟨m, hm⟩ := proj_eq_proj_iff.1 h i
    have hlt : SingularSimplex.affine p s i - y i < 1 := by
      have h2 := sum_mul_pos s (c := fun k => 1 - (p k i - y i))
        (fun k => by have := (abs_lt.1 (hbox k i)).2; linarith)
      have h3 : ∑ k, s k * (1 - (p k i - y i)) =
          ∑ k, (s : Fin (n + 1) → ℝ) k - ∑ k, s k * (p k i - y i) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [h3, h1, hd i] at h2
      linarith
    have hgt : -1 < SingularSimplex.affine p s i - y i := by
      have h2 := sum_mul_pos s (c := fun k => 1 + (p k i - y i))
        (fun k => by have := (abs_lt.1 (hbox k i)).1; linarith)
      have h3 : ∑ k, s k * (1 + (p k i - y i)) =
          ∑ k, (s : Fin (n + 1) → ℝ) k + ∑ k, s k * (p k i - y i) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [h3, h1, hd i] at h2
      linarith
    have hm0 : m = 0 := by
      have h2 : (m : ℝ) < 1 := by rw [← hm]; linarith
      have h3 : (-1 : ℝ) < m := by rw [← hm]; linarith
      have h4 : m < 1 := by exact_mod_cast h2
      have h5 : -1 < m := by exact_mod_cast h3
      omega
    rw [hm0] at hm
    simp only [Int.cast_zero] at hm
    linarith
  have hp := sum_mul_pos s hpos
  have hsum : ∑ k, s k * (α * (p k 0 - y 0) + β * (p k 1 - y 1)) =
      α * ∑ k, s k * (p k 0 - y 0) + β * ∑ k, s k * (p k 1 - y 1) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsum, hd 0, hd 1, hzero 0, hzero 1] at hp
  simp at hp

/-- The point of the plane with coordinates `a` and `b`. -/
def pt (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[a, b]

theorem pt_apply_zero (a b : ℝ) : pt a b 0 = a := rfl

theorem pt_apply_one (a b : ℝ) : pt a b 1 = b := rfl

theorem pt_add_pt (a b c d : ℝ) : pt a b + pt c d = pt (a + c) (b + d) := by
  ext i
  fin_cases i <;> simp [pt]

/-- The points of the plane with integer coordinates go to the neutral element of the torus. -/
theorem proj_pt_intCast (m n : ℤ) : proj (pt m n) = 0 := by
  rw [← proj_zero]
  refine proj_eq_proj_iff.2 fun i => ?_
  fin_cases i
  · exact ⟨-m, by simp [pt]⟩
  · exact ⟨-n, by simp [pt]⟩

theorem proj_pt_one_zero : proj (pt 1 0) = 0 := by
  simpa using proj_pt_intCast 1 0

theorem proj_pt_zero_one : proj (pt 0 1) = 0 := by
  simpa using proj_pt_intCast 0 1

/-- Translating an affine segment by a vector of the lattice does not change its chain in the
torus. -/
theorem affineChain_projMap_add_two (p0 p1 : EuclideanSpace ℝ (Fin 2))
    {v : EuclideanSpace ℝ (Fin 2)} (hv : proj v = 0) :
    affineChain (projMap 2) ![p0 + v, p1 + v] = affineChain (projMap 2) ![p0, p1] := by
  have h : ![p0 + v, p1 + v] = fun k => ![p0, p1] k + v := by
    funext k; fin_cases k <;> rfl
  rw [affineChain, h, affineSimplex_projMap_add _ hv]
  rfl

/-- Translating an affine triangle by a vector of the lattice does not change its chain in the
torus. -/
theorem affineChain_projMap_add_three (p0 p1 p2 : EuclideanSpace ℝ (Fin 2))
    {v : EuclideanSpace ℝ (Fin 2)} (hv : proj v = 0) :
    affineChain (projMap 2) ![p0 + v, p1 + v, p2 + v] = affineChain (projMap 2) ![p0, p1, p2] := by
  have h : ![p0 + v, p1 + v, p2 + v] = fun k => ![p0, p1, p2] k + v := by
    funext k; fin_cases k <;> rfl
  rw [affineChain, h, affineSimplex_projMap_add _ hv]
  rfl

/-- Translating the prism between two affine segments by a vector of the lattice does not change
its chain in the torus. -/
theorem affineEdgePrism_projMap_add (a0 a1 b0 b1 : EuclideanSpace ℝ (Fin 2))
    {v : EuclideanSpace ℝ (Fin 2)} (hv : proj v = 0) :
    affineEdgePrism (projMap 2) (a0 + v) (a1 + v) (b0 + v) (b1 + v) =
      affineEdgePrism (projMap 2) a0 a1 b0 b1 := by
  rw [affineEdgePrism, affineEdgePrism, affineChain_projMap_add_three _ _ _ hv,
    affineChain_projMap_add_three _ _ _ hv]

/-- The unit square of the plane, cut along its diagonal into the triangle with vertices
`(0, 0)`, `(1, 0)`, `(1, 1)` minus the triangle with vertices `(0, 0)`, `(0, 1)`, `(1, 1)`, read
in the torus: a singular `2`-chain of the torus of dimension two. -/
noncomputable def fundamentalCycle : singularChain (FlatTorus 2) 2 :=
  affineChain (projMap 2) ![pt 0 0, pt 1 0, pt 1 1] -
    affineChain (projMap 2) ![pt 0 0, pt 0 1, pt 1 1]

/-- The square is a cycle of the torus: its opposite sides are the same singular simplices. -/
theorem singularChainBoundary_fundamentalCycle :
    singularChainBoundary (FlatTorus 2) 2 fundamentalCycle = 0 := by
  have e1 : affineChain (projMap 2) ![pt 1 0, pt 1 1] =
      affineChain (projMap 2) ![pt 0 0, pt 0 1] := by
    have h := affineChain_projMap_add_two (pt 0 0) (pt 0 1) proj_pt_one_zero
    simpa [pt_add_pt] using h
  have e2 : affineChain (projMap 2) ![pt 0 1, pt 1 1] =
      affineChain (projMap 2) ![pt 0 0, pt 1 0] := by
    have h := affineChain_projMap_add_two (pt 0 0) (pt 1 0) proj_pt_zero_one
    simpa [pt_add_pt] using h
  rw [fundamentalCycle, map_sub, singularChainBoundary_affineChain_three,
    singularChainBoundary_affineChain_three, e1, e2]
  abel

/-- The offset `pt u w` from a point: both coordinates less than one in absolute value, and on
the positive side of the line `α u + β w = 0`. -/
theorem pt_offset (α β u w : ℝ) (hu : |u| < 1) (hw : |w| < 1) (h : 0 < α * u + β * w) :
    |pt u w 0| < 1 ∧ |pt u w 1| < 1 ∧ 0 < α * pt u w 0 + β * pt u w 1 :=
  ⟨hu, hw, h⟩

/-- Shrinking an offset keeps its coordinates small and keeps it on the same side of a line. -/
theorem smul_offset {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {α β : ℝ} {d : EuclideanSpace ℝ (Fin 2)}
    (h : |d 0| < 1 ∧ |d 1| < 1 ∧ 0 < α * d 0 + β * d 1) :
    |(ε • d) 0| < 1 ∧ |(ε • d) 1| < 1 ∧ 0 < α * (ε • d) 0 + β * (ε • d) 1 := by
  have key : ∀ i, |(ε • d) i| ≤ |d i| := by
    intro i
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hε]
    exact mul_le_of_le_one_left (abs_nonneg _) hε1
  refine ⟨(key 0).trans_lt h.1, (key 1).trans_lt h.2.1, ?_⟩
  rw [PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  have := mul_pos hε h.2.2
  linarith

/-- An affine triangle of the plane whose vertices differ from `y` by offsets with small
coordinates on one side of a line misses, in the torus, the image of `y`. -/
theorem affineChain_three_mem_compl (y d0 d1 d2 : EuclideanSpace ℝ (Fin 2)) (α β : ℝ)
    (h0 : |d0 0| < 1 ∧ |d0 1| < 1 ∧ 0 < α * d0 0 + β * d0 1)
    (h1 : |d1 0| < 1 ∧ |d1 1| < 1 ∧ 0 < α * d1 0 + β * d1 1)
    (h2 : |d2 0| < 1 ∧ |d2 1| < 1 ∧ 0 < α * d2 0 + β * d2 1) :
    affineChain (projMap 2) ![y + d0, y + d1, y + d2] ∈
      singularChainsIn (FlatTorus 2) {proj y}ᶜ 2 := by
  refine affineChain_mem_singularChainsIn _ _ fun s => proj_affine_ne y _ α β ?_ ?_ s
  · intro k i
    fin_cases k <;> fin_cases i <;> simp
    exacts [h0.1, h0.2.1, h1.1, h1.2.1, h2.1, h2.2.1]
  · intro k
    fin_cases k <;> simp
    exacts [h0.2.2, h1.2.2, h2.2.2]

/-- **The square is locally a small triangle.**  For every point `y` of the plane and every
`0 < ε ≤ 1`, the square differs from the small triangle around `y` with vertices
`y + ε (-1/3, -1/3)`, `y + ε (2/3, -1/3)`, `y + ε (-1/3, 2/3)`, read in the torus, by a boundary
and a chain that misses the image of `y`. -/
theorem exists_boundary_eq_fundamentalCycle_sub (y : EuclideanSpace ℝ (Fin 2)) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ (w : singularChain (FlatTorus 2) 3) (u : singularChain (FlatTorus 2) 2),
      u ∈ singularChainsIn (FlatTorus 2) {proj y}ᶜ 2 ∧
        singularChainBoundary (FlatTorus 2) 3 w =
          fundamentalCycle -
            affineChain (projMap 2) ![y + ε • pt (-1 / 3) (-1 / 3), y + ε • pt (2 / 3) (-1 / 3),
              y + ε • pt (-1 / 3) (2 / 3)] - u := by
  -- the prisms over opposite sides of the square agree in the torus
  have hE1 : affineEdgePrism (projMap 2) (pt 0 1) (pt 1 1) (y + pt (-2 / 3) (2 / 3))
      (y + pt (1 / 3) (2 / 3)) =
      affineEdgePrism (projMap 2) (pt 0 0) (pt 1 0) (y + pt (-2 / 3) (-1 / 3))
        (y + pt (1 / 3) (-1 / 3)) := by
    have h := affineEdgePrism_projMap_add (pt 0 0) (pt 1 0) (y + pt (-2 / 3) (-1 / 3))
      (y + pt (1 / 3) (-1 / 3)) proj_pt_zero_one
    rw [add_assoc, add_assoc, pt_add_pt, pt_add_pt, pt_add_pt, pt_add_pt] at h
    norm_num at h ⊢
    exact h
  have hE2 : affineEdgePrism (projMap 2) (pt 1 0) (pt 1 1) (y + pt (1 / 3) (-1 / 3))
      (y + pt (1 / 3) (2 / 3)) =
      affineEdgePrism (projMap 2) (pt 0 0) (pt 0 1) (y + pt (-2 / 3) (-1 / 3))
        (y + pt (-2 / 3) (2 / 3)) := by
    have h := affineEdgePrism_projMap_add (pt 0 0) (pt 0 1) (y + pt (-2 / 3) (-1 / 3))
      (y + pt (-2 / 3) (2 / 3)) proj_pt_one_zero
    rw [add_assoc, add_assoc, pt_add_pt, pt_add_pt, pt_add_pt, pt_add_pt] at h
    norm_num at h ⊢
    exact h
  refine ⟨-(affinePrism (projMap 2) (y + pt (-2 / 3) (-1 / 3)) (y + pt (1 / 3) (-1 / 3))
        (y + pt (1 / 3) (2 / 3)) (y + ε • pt (-1 / 3) (-1 / 3)) (y + ε • pt (2 / 3) (-1 / 3))
        (y + ε • pt (-1 / 3) (2 / 3)) +
      affinePrism (projMap 2) (pt 0 0) (pt 1 0) (pt 1 1) (y + pt (-2 / 3) (-1 / 3))
        (y + pt (1 / 3) (-1 / 3)) (y + pt (1 / 3) (2 / 3)) -
      affinePrism (projMap 2) (pt 0 0) (pt 0 1) (pt 1 1) (y + pt (-2 / 3) (-1 / 3))
        (y + pt (-2 / 3) (2 / 3)) (y + pt (1 / 3) (2 / 3))),
    affineEdgePrism (projMap 2) (y + pt (-2 / 3) (-1 / 3)) (y + pt (1 / 3) (2 / 3))
        (y + ε • pt (-1 / 3) (-1 / 3)) (y + ε • pt (-1 / 3) (2 / 3)) -
      affineEdgePrism (projMap 2) (y + pt (-2 / 3) (-1 / 3)) (y + pt (1 / 3) (-1 / 3))
        (y + ε • pt (-1 / 3) (-1 / 3)) (y + ε • pt (2 / 3) (-1 / 3)) -
      affineEdgePrism (projMap 2) (y + pt (1 / 3) (-1 / 3)) (y + pt (1 / 3) (2 / 3))
        (y + ε • pt (2 / 3) (-1 / 3)) (y + ε • pt (-1 / 3) (2 / 3)) -
      affineChain (projMap 2) ![y + pt (-2 / 3) (-1 / 3), y + pt (-2 / 3) (2 / 3),
        y + pt (1 / 3) (2 / 3)], ?_, ?_⟩
  · refine Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_) ?_
    · exact Submodule.sub_mem _
        (affineChain_three_mem_compl y _ _ _ (-3) 2
          (pt_offset _ _ _ _ (by norm_num [abs_lt]) (by norm_num [abs_lt]) (by norm_num))
          (smul_offset hε hε1
            (pt_offset _ _ _ _ (by norm_num [abs_lt]) (by norm_num [abs_lt]) (by norm_num)))
          (smul_offset hε hε1
            (pt_offset _ _ _ _ (by norm_num [abs_lt]) (by norm_num [abs_lt]) (by norm_num))))
        (affineChain_three_mem_compl y _ _ _ (-3) 2
          (pt_offset _ _ _ _ (by norm_num [abs_lt]) (by norm_num [abs_lt]) (by norm_num))
          (pt_offset _ _ _ _ (by norm_num [abs_lt]) (by norm_num [abs_lt]) (by norm_num))
          (smul_offset hε hε1
            (pt_offset _ _ _ _ (by norm_num [abs_lt]) (by norm_num [abs_lt]) (by norm_num))))
    · exact Submodule.sub_mem _
        (affineChain_three_mem_compl y _ _ _ 0 (-1)
          (pt_offset _ _ _ _ (by norm_num [abs_lt]) (by norm_num [abs_lt]) (by norm_num))
          (smul_offset hε hε1
            (pt_offset _ _ _ _ (by norm_num [abs_lt]) (by norm_num [abs_lt]) (by norm_num)))
          (smul_offset hε hε1
            (pt_offset _ _ _ _ (by norm_num [abs_lt]) (by norm_num [abs_lt]) (by norm_num))))
        (affineChain_three_mem_compl y _ _ _ 0 (-1)
          (pt_offset _ _ _ _ (by norm_num [abs_lt]) (by norm_num [abs_lt]) (by norm_num))
          (pt_offset _ _ _ _ (by norm_num [abs_lt]) (by norm_num [abs_lt]) (by norm_num))
          (smul_offset hε hε1
            (pt_offset _ _ _ _ (by norm_num [abs_lt]) (by norm_num [abs_lt]) (by norm_num))))
    · exact Submodule.sub_mem _
        (affineChain_three_mem_compl y _ _ _ 3 2
          (pt_offset _ _ _ _ (by norm_num [abs_lt]) (by norm_num [abs_lt]) (by norm_num))
          (smul_offset hε hε1
            (pt_offset _ _ _ _ (by norm_num [abs_lt]) (by norm_num [abs_lt]) (by norm_num)))
          (smul_offset hε hε1
            (pt_offset _ _ _ _ (by norm_num [abs_lt]) (by norm_num [abs_lt]) (by norm_num))))
        (affineChain_three_mem_compl y _ _ _ 3 2
          (pt_offset _ _ _ _ (by norm_num [abs_lt]) (by norm_num [abs_lt]) (by norm_num))
          (pt_offset _ _ _ _ (by norm_num [abs_lt]) (by norm_num [abs_lt]) (by norm_num))
          (smul_offset hε hε1
            (pt_offset _ _ _ _ (by norm_num [abs_lt]) (by norm_num [abs_lt]) (by norm_num))))
    · exact affineChain_three_mem_compl y _ _ _ (-1) 1
        (pt_offset _ _ _ _ (by norm_num [abs_lt]) (by norm_num [abs_lt]) (by norm_num))
        (pt_offset _ _ _ _ (by norm_num [abs_lt]) (by norm_num [abs_lt]) (by norm_num))
        (pt_offset _ _ _ _ (by norm_num [abs_lt]) (by norm_num [abs_lt]) (by norm_num))
  · rw [map_neg, map_sub, map_add, singularChainBoundary_affinePrism,
      singularChainBoundary_affinePrism, singularChainBoundary_affinePrism, hE1, hE2,
      fundamentalCycle]
    abel

/-- A point of the plane with coordinates in the unit disc has norm at most one. -/
theorem norm_pt_le_one {u w : ℝ} (h : u ^ 2 + w ^ 2 ≤ 1) : ‖pt u w‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, pt_apply_zero, pt_apply_one, Real.norm_eq_abs,
    Real.norm_eq_abs, sq_abs, sq_abs]
  exact Real.sqrt_le_one.2 h

/-- A basis of the plane made of the multiples by `ε > 0` of the two vectors of the standard
basis, in their order: it has the standard orientation. -/
theorem exists_basis_smul {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)),
      (∀ i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))),
        B i = if (i : ℕ) = 0 then ε • pt 1 0 else ε • pt 0 1) ∧
      B.orientation = (Orientation.euclidean 2).toFun 0 := by
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := finrank_euclideanSpace_fin
  refine ⟨((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
    (finCongr hfin.symm)).unitsSMul fun _ => Units.mk0 ε hε.ne', ?_, ?_⟩
  · rintro ⟨i, hi⟩
    rw [Basis.unitsSMul_apply, Basis.reindex_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply]
    have hi2 : i < 2 := by omega
    interval_cases i
    · ext j
      fin_cases j <;> simp [pt, Units.smul_def]
    · ext j
      fin_cases j <;> simp [pt, Units.smul_def]
  · rw [Basis.orientation_unitsSMul]
    refine (Module.Ray.units_smul_of_pos _ ?_ _).trans (Basis.orientation_reindex _ _)
    rw [Units.val_inv_eq_inv_val, Units.coe_prod]
    simp only [Units.val_mk0, Finset.prod_const]
    positivity

/-- **The torus.**  The unit square, cut into two triangles, is a fundamental cycle of the torus
of dimension two with its standard orientation. -/
theorem isFundamentalCycle_fundamentalCycle :
    IsFundamentalCycle (orientation 2) fundamentalCycle := by
  refine ⟨finrank_euclideanSpace_fin, ?_, fun x _ => ?_⟩
  · rw [singularChainBoundary_fundamentalCycle]
    exact Submodule.zero_mem _
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_extChartAt_target (I := 𝓡 2) x)
      (extChartAt (𝓡 2) x x) (mem_extChartAt_target x)
    have hxy : proj (extChartAt (𝓡 2) x x) = x := proj_extChartAt x (mem_extChartAt_source x)
    have hε : 0 < min 1 (δ / 2) := lt_min one_pos (half_pos hδ)
    have hε1 : min 1 (δ / 2) ≤ 1 := min_le_left _ _
    have hεδ : min 1 (δ / 2) < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
    obtain ⟨w, u, hu, hw⟩ :=
      exists_boundary_eq_fundamentalCycle_sub (extChartAt (𝓡 2) x x) hε hε1
    rw [hxy] at hu
    obtain ⟨B, hB1, hB2⟩ := exists_basis_smul hε
    have hmem : ∀ {c d : ℝ}, c ^ 2 + d ^ 2 ≤ 1 →
        extChartAt (𝓡 2) x x + min 1 (δ / 2) • pt c d ∈ Metric.ball (extChartAt (𝓡 2) x x) δ := by
      intro c d hcd
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hε]
      calc min 1 (δ / 2) * ‖pt c d‖ ≤ min 1 (δ / 2) * 1 :=
            mul_le_mul_of_nonneg_left (norm_pt_le_one hcd) hε.le
        _ < δ := by rw [mul_one]; exact hεδ
    refine ⟨![extChartAt (𝓡 2) x x + min 1 (δ / 2) • pt (-1 / 3) (-1 / 3),
        extChartAt (𝓡 2) x x + min 1 (δ / 2) • pt (2 / 3) (-1 / 3),
        extChartAt (𝓡 2) x x + min 1 (δ / 2) • pt (-1 / 3) (2 / 3)], B,
      ⟨fun _ => 1 / 3, fun _ => by norm_num, by simp⟩,
      SingularSimplex.affineSimplex (projMap 2)
        ![extChartAt (𝓡 2) x x + min 1 (δ / 2) • pt (-1 / 3) (-1 / 3),
          extChartAt (𝓡 2) x x + min 1 (δ / 2) • pt (2 / 3) (-1 / 3),
          extChartAt (𝓡 2) x x + min 1 (δ / 2) • pt (-1 / 3) (2 / 3)],
      w, u, 1, ?_, Or.inl ⟨hB2, rfl⟩, fun _ => by norm_num, ?_, ?_, hu, hw⟩
    · intro i k hk
      refine (hB1 i).trans ?_
      have hi2 : (i : ℕ) < 2 := lt_of_lt_of_eq i.2 finrank_euclideanSpace_fin
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi2 with h0 | h1
      · have hi0 : (i : ℕ) = 0 := by omega
        obtain rfl : k = 1 := Fin.ext (by simpa [hi0] using hk)
        rw [if_pos hi0]
        ext j
        fin_cases j <;> simp [pt]
        ring
      · obtain rfl : k = 2 := Fin.ext (by simpa [h1] using hk)
        rw [if_neg (by omega)]
        ext j
        fin_cases j <;> simp [pt]
        ring
    · ext j
      fin_cases j <;> simp [Fin.sum_univ_three, pt] <;> ring
    · intro t
      constructor
      · refine hball ((convex_ball _ δ).sum_mem (fun k _ => t.2.1 k) t.2.2 fun k _ => ?_)
        fin_cases k
        · exact hmem (by norm_num)
        · exact hmem (by norm_num)
        · exact hmem (by norm_num)
      · change SingularSimplex.toMap (SingularSimplex.affineSimplex (projMap 2) _) t = _
        rw [SingularSimplex.affineSimplex, SingularSimplex.toMap_ofMap, extChartAt_symm_apply]
        rfl

end FlatTorus

end Manifold
