/-
The subdivision of the boundary of the standard triangle at the midpoints of its edges.
-/
import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
import Mathlib.Analysis.InnerProductSpace.PiL2
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Boundary

/-!
# The midpoint subdivision of the boundary of the standard triangle

The six half edges of the boundary of the standard triangle form the complex `subTri`.  A cycle
`p` of six points of a vector space gives the map `bwd p` that is linear on each half edge and
takes their end points `hexPt j` to the `p j`.

* `PLTorusModel.PolygonSphere.hexPt`, `subTri`, `mem_bdry_space`: the subdivision.
* `PLTorusModel.PolygonSphere.bwd`, `bwd_eq`: the map of a cycle of six points.
-/

open Geometry Geometry.SimplicialComplex Set

noncomputable section

namespace PLTorusModel.PolygonSphere

/-- A corner of the standard triangle. -/
def cr (k : Fin 3) : Fin 3 →₀ ℝ := Finsupp.single k 1

/-- The corners and the midpoints of the edges, in their cyclic order. -/
def hexPt : Fin 6 → (Fin 3 →₀ ℝ) :=
  ![cr 0, AffineMap.lineMap (cr 0) (cr 1) (1 / 2 : ℝ), cr 1,
    AffineMap.lineMap (cr 1) (cr 2) (1 / 2 : ℝ), cr 2, AffineMap.lineMap (cr 2) (cr 0) (1 / 2 : ℝ)]

/-- The coordinates of the six points. -/
def hexC : Fin 6 → Fin 3 → ℝ :=
  ![![1, 0, 0], ![1 / 2, 1 / 2, 0], ![0, 1, 0], ![0, 1 / 2, 1 / 2], ![0, 0, 1], ![1 / 2, 0, 1 / 2]]

theorem lineMap_apply' (p q : Fin 3 →₀ ℝ) (t : ℝ) (k : Fin 3) :
    AffineMap.lineMap p q t k = (1 - t) * p k + t * q k := by
  rw [AffineMap.lineMap_apply_module, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]

theorem hexPt_apply (j : Fin 6) (k : Fin 3) : hexPt j k = hexC j k := by
  fin_cases j <;> fin_cases k <;>
    norm_num [hexPt, hexC, cr, lineMap_apply', Finsupp.single_apply] <;> decide

/-- The weights of a point of the boundary relative to the six points. -/
def coef (y : Fin 3 →₀ ℝ) : Fin 6 → ℝ :=
  ![max 0 (2 * y 0 - 1), 2 * min (y 0) (y 1), max 0 (2 * y 1 - 1), 2 * min (y 1) (y 2),
    max 0 (2 * y 2 - 1), 2 * min (y 2) (y 0)]

/-- The weights of the point at `t` on the `j`-th half edge. -/
def wt (j : Fin 6) (t : ℝ) : Fin 6 → ℝ := Pi.single j (1 - t) + Pi.single (j + 1) t

theorem coef_lineMap (j : Fin 6) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    coef (AffineMap.lineMap (hexPt j) (hexPt (j + 1)) t) = wt j t := by
  obtain ⟨h0, h1⟩ := ht
  funext m
  fin_cases j <;> fin_cases m <;>
    simp only [Fin.reduceFinMk, Fin.reduceAdd, Fin.isValue, coef, wt, lineMap_apply', hexPt_apply,
      hexC, Matrix.cons_val, Pi.add_apply, Pi.single_apply, Fin.reduceEq, ↓reduceIte] <;>
    norm_num <;>
    (try simp only [max_def, min_def]) <;> (try split_ifs) <;> linarith

theorem sum_wt (j : Fin 6) (t : ℝ) : ∑ m, wt j t m = 1 := by
  simp only [wt, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
    ↓reduceIte, sub_add_cancel]

theorem lineMap_eq_sum {V : Type*} [AddCommGroup V] [Module ℝ V] (p : Fin 6 → V) (j : Fin 6)
    (t : ℝ) : AffineMap.lineMap (p j) (p (j + 1)) t = ∑ m, wt j t m • p m := by
  simp only [wt, Pi.add_apply, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul,
    zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, AffineMap.lineMap_apply_module]

theorem wt_eq_of_lineMap_eq {V : Type*} [AddCommGroup V] [Module ℝ V] {p : Fin 6 → V}
    (hp : AffineIndependent ℝ p) {j j' : Fin 6} {t t' : ℝ}
    (h : AffineMap.lineMap (p j) (p (j + 1)) t = AffineMap.lineMap (p j') (p (j' + 1)) t') :
    wt j t = wt j' t' := by
  rw [affineIndependent_iff_eq_of_fintype_affineCombination_eq] at hp
  refine hp _ _ (sum_wt j t) (sum_wt j' t') ?_
  rw [Finset.affineCombination_eq_linear_combination _ _ _ (sum_wt j t),
    Finset.affineCombination_eq_linear_combination _ _ _ (sum_wt j' t'), ← lineMap_eq_sum,
    ← lineMap_eq_sum, h]

theorem wt_eq_cases {j j' : Fin 6} {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (h : wt j t = wt j' t') :
    (j = j' ∧ t = t') ∨ (j' = j + 1 ∧ t = 1 ∧ t' = 0) ∨ (j = j' + 1 ∧ t = 0 ∧ t' = 1) := by
  obtain ⟨h0, h1⟩ := ht
  obtain ⟨h0', h1'⟩ := ht'
  have e : ∀ m, wt j t m = wt j' t' m := fun m => congrFun h m
  have e0 := e 0
  have e1 := e 1
  have e2 := e 2
  have e3 := e 3
  have e4 := e 4
  have e5 := e 5
  fin_cases j <;> fin_cases j' <;>
    simp only [Fin.reduceFinMk, Fin.reduceAdd, Fin.isValue, wt, Pi.add_apply, Pi.single_apply,
      Fin.reduceEq, ↓reduceIte] at e0 e1 e2 e3 e4 e5 ⊢ <;>
    norm_num at e0 e1 e2 e3 e4 e5 ⊢ <;>
    first
    | linarith
    | (constructor <;> linarith)

theorem hexPt_ne (j : Fin 6) : hexPt j ≠ hexPt (j + 1) := by
  intro h
  have h' : AffineMap.lineMap (hexPt j) (hexPt (j + 1)) (0 : ℝ) =
      AffineMap.lineMap (hexPt (j + 1)) (hexPt (j + 1 + 1)) (0 : ℝ) := by
    rw [AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_zero, h]
  have hw := coef_lineMap j 0 ⟨le_rfl, zero_le_one⟩
  rw [h', coef_lineMap (j + 1) 0 ⟨le_rfl, zero_le_one⟩] at hw
  rcases wt_eq_cases ⟨le_rfl, zero_le_one⟩ ⟨le_rfl, zero_le_one⟩ hw with
    ⟨hj, -⟩ | ⟨-, h1, -⟩ | ⟨-, -, h1⟩
  · have hne : ∀ i : Fin 6, i + 1 ≠ i := by decide
    exact hne j hj
  · norm_num at h1
  · norm_num at h1

theorem sub_pair {α : Type*} [DecidableEq α] {p q : α} {u : Finset α} (h : u ⊆ {p, q})
    (hu : u.Nonempty) : u = {p} ∨ u = {q} ∨ u = {p, q} := by
  by_cases hp : p ∈ u <;> by_cases hq : q ∈ u
  · exact Or.inr (Or.inr (Finset.Subset.antisymm h
      (Finset.insert_subset hp (Finset.singleton_subset_iff.2 hq))))
  · refine Or.inl (Finset.eq_singleton_iff_unique_mem.2 ⟨hp, fun x hx => ?_⟩)
    rcases Finset.mem_insert.1 (h hx) with hx' | hx'
    · exact hx'
    · exact absurd (Finset.mem_singleton.1 hx' ▸ hx) hq
  · refine Or.inr (Or.inl (Finset.eq_singleton_iff_unique_mem.2 ⟨hq, fun x hx => ?_⟩))
    rcases Finset.mem_insert.1 (h hx) with hx' | hx'
    · exact absurd (hx' ▸ hx) hp
    · exact Finset.mem_singleton.1 hx'
  · obtain ⟨x, hx⟩ := hu
    rcases Finset.mem_insert.1 (h hx) with hx' | hx'
    · exact absurd (hx' ▸ hx) hp
    · exact absurd (Finset.mem_singleton.1 hx' ▸ hx) hq

/-- The vertices and sides of a cycle of six points. -/
def hexFaces {V : Type*} [DecidableEq V] (p : Fin 6 → V) : Set (Finset V) :=
  {s | ∃ j, s = {p j} ∨ s = {p j, p (j + 1)}}

theorem subset_side {V : Type*} [DecidableEq V] {p : Fin 6 → V} {s : Finset V}
    (hs : s ∈ hexFaces p) : ∃ j, s ⊆ {p j, p (j + 1)} := by
  obtain ⟨j, rfl | rfl⟩ := hs
  · exact ⟨j, Finset.singleton_subset_iff.2 (Finset.mem_insert_self _ _)⟩
  · exact ⟨j, subset_rfl⟩

theorem lineMap_mem_hull {V : Type*} [AddCommGroup V] [Module ℝ V] {p q : V} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (u : Set V) (hp : t ≠ 1 → p ∈ u) (hq : t ≠ 0 → q ∈ u) :
    AffineMap.lineMap p q t ∈ convexHull ℝ u := by
  by_cases h0 : t = 0
  · rw [h0, AffineMap.lineMap_apply_zero]
    exact subset_convexHull ℝ u (hp (by rw [h0]; norm_num))
  by_cases h1 : t = 1
  · rw [h1, AffineMap.lineMap_apply_one]
    exact subset_convexHull ℝ u (hq (by rw [h1]; norm_num))
  exact (convex_convexHull ℝ u).lineMap_mem (subset_convexHull ℝ u (hp h1))
    (subset_convexHull ℝ u (hq h0)) ht

theorem hull_rep {V : Type*} [AddCommGroup V] [Module ℝ V] [DecidableEq V] {p : Fin 6 → V}
    {s : Finset V} (hs : s ∈ hexFaces p) {y : V} (hy : y ∈ convexHull ℝ (s : Set V)) :
    ∃ j t, t ∈ Icc (0 : ℝ) 1 ∧ y = AffineMap.lineMap (p j) (p (j + 1)) t ∧
      (t ≠ 1 → p j ∈ s) ∧ (t ≠ 0 → p (j + 1) ∈ s) := by
  obtain ⟨j, rfl | rfl⟩ := hs
  · rw [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff] at hy
    refine ⟨j, 0, ⟨le_rfl, zero_le_one⟩, by rw [hy, AffineMap.lineMap_apply_zero],
      fun _ => Finset.mem_singleton_self _, fun h => absurd rfl h⟩
  · rw [Finset.coe_pair, convexHull_pair, segment_eq_image_lineMap] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    exact ⟨j, t, ht, rfl, fun _ => Finset.mem_insert_self _ _,
      fun _ => Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

/-- The boundary subdivided at the midpoints of its edges. -/
def subTri : SimplicialComplex ℝ (Fin 3 →₀ ℝ) where
  faces := hexFaces hexPt
  isRelLowerSet_faces := by
    intro s hs
    obtain ⟨j, hj⟩ := subset_side hs
    refine ⟨?_, fun u hus hu => ?_⟩
    · obtain ⟨j', rfl | rfl⟩ := hs
      · exact Finset.singleton_nonempty _
      · exact Finset.insert_nonempty _ _
    · rcases sub_pair (Finset.Subset.trans hus hj) hu with rfl | rfl | rfl
      · exact ⟨j, Or.inl rfl⟩
      · exact ⟨j + 1, Or.inl rfl⟩
      · exact ⟨j, Or.inr rfl⟩
  indep := by
    intro s hs
    obtain ⟨j, hj⟩ := subset_side hs
    refine (affineIndependent_of_ne ℝ (hexPt_ne j)).range.mono fun x hx => ?_
    rcases Finset.mem_insert.1 (hj hx) with rfl | hx'
    · exact ⟨0, rfl⟩
    · exact ⟨1, (Finset.mem_singleton.1 hx').symm⟩
  inter_subset_convexHull := by
    intro s s' hs hs' y hy
    obtain ⟨j, t, ht, rfl, hp, hq⟩ := hull_rep hs hy.1
    obtain ⟨j', t', ht', he, hp', hq'⟩ := hull_rep hs' hy.2
    have hw := coef_lineMap j t ht
    rw [he, coef_lineMap j' t' ht'] at hw
    rcases wt_eq_cases ht ht' hw.symm with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact lineMap_mem_hull ht _ (fun h => ⟨hp h, hp' h⟩) fun h => ⟨hq h, hq' h⟩
    · exact lineMap_mem_hull ht _ (fun h => absurd rfl h)
        fun h => ⟨hq h, hp' (by norm_num)⟩
    · exact lineMap_mem_hull ht _ (fun h => ⟨hp h, hq' (by norm_num)⟩)
        fun h => absurd rfl h

theorem mem_subTri_space {y : Fin 3 →₀ ℝ} : y ∈ subTri.space ↔
    ∃ j t, t ∈ Icc (0 : ℝ) 1 ∧ y = AffineMap.lineMap (hexPt j) (hexPt (j + 1)) t := by
  rw [SimplicialComplex.space, mem_iUnion₂]
  constructor
  · rintro ⟨s, hs, hy⟩
    obtain ⟨j, t, ht, rfl, -, -⟩ := hull_rep hs hy
    exact ⟨j, t, ht, rfl⟩
  · rintro ⟨j, t, ht, rfl⟩
    exact ⟨_, ⟨j, Or.inr rfl⟩, lineMap_mem_hull ht _
      (fun _ => Finset.mem_insert_self _ _)
      fun _ => Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩

/-- The edge that contains a half edge. -/
def sideOf : Fin 6 → Fin 3 := ![0, 0, 1, 1, 2, 2]

/-- The parameter on the edge of the point at `t` on a half edge. -/
def sigma (j : Fin 6) (t : ℝ) : ℝ := ![t / 2, (1 + t) / 2, t / 2, (1 + t) / 2, t / 2, (1 + t) / 2] j

theorem side_eq (j : Fin 6) (t : ℝ) : AffineMap.lineMap (hexPt j) (hexPt (j + 1)) t =
    AffineMap.lineMap (cr (sideOf j)) (cr (sideOf j + 1)) (sigma j t) := by
  ext k
  fin_cases j <;> fin_cases k <;>
    simp only [Fin.reduceFinMk, Fin.reduceAdd, Fin.isValue, lineMap_apply', hexPt_apply, hexC,
      sideOf, sigma, cr, Matrix.cons_val, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte] <;>
    ring

theorem sigma_mem (j : Fin 6) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : sigma j t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := ht
  fin_cases j <;>
    simp only [Fin.reduceFinMk, sigma, Matrix.cons_val] <;>
    constructor <;> linarith

theorem corner_seg (a : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ∃ j t, t ∈ Icc (0 : ℝ) 1 ∧
    AffineMap.lineMap (cr a) (cr (a + 1)) s = AffineMap.lineMap (hexPt j) (hexPt (j + 1)) t := by
  obtain ⟨h0, h1⟩ := hs
  rcases le_total s (1 / 2) with h | h
  · refine ⟨![0, 2, 4] a, 2 * s, ⟨by linarith, by linarith⟩, ?_⟩
    ext k
    fin_cases a <;> fin_cases k <;>
      simp only [Fin.reduceFinMk, Fin.reduceAdd, Fin.isValue, lineMap_apply', hexPt_apply, hexC,
        cr, Matrix.cons_val, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte] <;>
      ring
  · refine ⟨![1, 3, 5] a, 2 * s - 1, ⟨by linarith, by linarith⟩, ?_⟩
    ext k
    fin_cases a <;> fin_cases k <;>
      simp only [Fin.reduceFinMk, Fin.reduceAdd, Fin.isValue, lineMap_apply', hexPt_apply, hexC,
        cr, Matrix.cons_val, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte] <;>
      ring

theorem mem_bdry_space {y : Fin 3 →₀ ℝ} : y ∈ (stdSimplexBoundary 2).space ↔
    ∃ j t, t ∈ Icc (0 : ℝ) 1 ∧ y = AffineMap.lineMap (hexPt j) (hexPt (j + 1)) t := by
  rw [SimplicialComplex.space, mem_iUnion₂]
  constructor
  · rintro ⟨s, ⟨u, ⟨-, hu⟩, rfl⟩, hy⟩
    obtain ⟨m, hm⟩ : ∃ m, m ∉ u := by
      by_contra hc
      exact hu (Finset.eq_univ_iff_forall.2 fun m => not_not.1 fun h => hc ⟨m, h⟩)
    have key : ∀ i m : Fin 3, i ≠ m → i = m + 1 ∨ i = m + 1 + 1 := by decide
    have hsub : u.image (fun i => Finsupp.single i (1 : ℝ)) ⊆ {cr (m + 1), cr (m + 1 + 1)} := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      rcases key i m (fun h => hm (h ▸ hi)) with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hy' := convexHull_mono (Finset.coe_subset.2 hsub) hy
    rw [Finset.coe_pair, convexHull_pair, segment_eq_image_lineMap] at hy'
    obtain ⟨s, hs, rfl⟩ := hy'
    obtain ⟨j, t, ht, he⟩ := corner_seg (m + 1) hs
    exact ⟨j, t, ht, he⟩
  · rintro ⟨j, t, ht, rfl⟩
    have hne : ∀ a : Fin 3, ({a, a + 1} : Finset (Fin 3)) ≠ Finset.univ := by decide
    refine ⟨_, ⟨{sideOf j, sideOf j + 1}, ⟨Finset.insert_nonempty _ _, hne _⟩, rfl⟩, ?_⟩
    beta_reduce
    rw [Finset.image_insert, Finset.image_singleton, Finset.coe_pair, convexHull_pair, side_eq]
    exact lineMap_mem_segment ℝ _ _ (sigma_mem j ht)

/-- The coordinate that parameterises a half edge. -/
def phiK : Fin 6 → Fin 3 := ![1, 1, 2, 2, 0, 0]

/-- The offset in the parameter of a half edge. -/
def phiC : Fin 6 → ℝ := ![0, 1, 0, 1, 0, 1]

/-- The affine parameter of the `j`-th half edge. -/
def phi (j : Fin 6) : (Fin 3 →₀ ℝ) →ᵃ[ℝ] ℝ :=
  ((2 : ℝ) • (Finsupp.lapply (phiK j) : (Fin 3 →₀ ℝ) →ₗ[ℝ] ℝ)).toAffineMap -
    AffineMap.const ℝ (Fin 3 →₀ ℝ) (phiC j)

theorem phi_lineMap (j : Fin 6) (t : ℝ) :
    phi j (AffineMap.lineMap (hexPt j) (hexPt (j + 1)) t) = t := by
  simp only [phi, AffineMap.coe_sub, Pi.sub_apply, LinearMap.coe_toAffineMap, LinearMap.smul_apply,
    Finsupp.lapply_apply, AffineMap.const_apply, smul_eq_mul, lineMap_apply', hexPt_apply]
  fin_cases j <;>
    simp only [Fin.reduceFinMk, Fin.reduceAdd, Fin.isValue, hexC, phiK, phiC,
      Matrix.cons_val] <;>
    ring

theorem subTri_finite : subTri.faces.Finite :=
  ((Set.finite_range fun j => ({hexPt j} : Finset (Fin 3 →₀ ℝ))).union
    (Set.finite_range fun j => ({hexPt j, hexPt (j + 1)} : Finset (Fin 3 →₀ ℝ)))).subset
    fun _ ⟨j, h⟩ => h.elim (fun h => Or.inl ⟨j, h.symm⟩) fun h => Or.inr ⟨j, h.symm⟩

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The map that is linear on each half edge and takes `hexPt j` to `p j`. -/
def bwd (p : Fin 6 → E) (y : Fin 3 →₀ ℝ) : E := ∑ m, coef y m • p m

theorem bwd_eq (p : Fin 6 → E) {y : Fin 3 →₀ ℝ} {j : Fin 6} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hy : y = AffineMap.lineMap (hexPt j) (hexPt (j + 1)) t) :
    bwd p y = AffineMap.lineMap (p j) (p (j + 1)) t := by
  rw [bwd, hy, coef_lineMap j t ht, ← lineMap_eq_sum]

end PLTorusModel.PolygonSphere

end
