/-
Simplicial cycles of the boundary of a simplex.
-/
import Canon.Lemmas.SimplicialComplex.ChainOrderIso
import Canon.Lemmas.SingularHomology.CoefficientChange
import Mathlib.Data.Finset.Sort

/-!
# The top-dimensional cycle of the boundary of a simplex

Let `s` be a set of `q + 3` vertices of an abstract simplicial complex `A` with ordered vertices
all of whose faces with `q + 2` vertices are simplices of `A`.  The alternating sum of these
faces is a cycle of the simplicial chain complex of `A`
(`AbstractSimplicialComplex.d_sum_faceOfFinset`).

This is applied to `AbstractSimplicialComplex.simplexSphere n`, the complex of the nonempty
proper subsets of `Fin (n + 2)`: the boundary of the `(n + 1)`-simplex, a triangulated
`n`-sphere.  Its `n`-simplices are the complements `simplexSphere.facet n k` of the vertices
`k`, and the alternating sum `simplexSphere.cycle n` of these is a cycle in which every
`n`-simplex has coefficient `±1`.  For `n = 1`, the boundary of a triangle, every `1`-cycle is
an integer multiple of this cycle, and its homology class generates the homology in degree `1`
freely.
-/

universe u v

open Finset AlgebraicTopology

namespace AbstractSimplicialComplex

section Faces

variable {V : Type u} [LinearOrder V] (A : AbstractSimplicialComplex V) (R : Type v) [Ring R]

/-- The face of a set `s` of `q + 2` vertices opposite to its `j`-th vertex, when all these faces
are simplices of `A`: a `q`-simplex of `A`. -/
def faceOfFinset {q : ℕ} (s : Finset V) (hs : s.card = q + 2)
    (hmem : ∀ j : Fin (q + 2), s.erase (s.orderEmbOfFin hs j) ∈ A) (j : Fin (q + 2)) :
    A.Simplex q where
  vertices := s.erase (s.orderEmbOfFin hs j)
  mem := hmem j
  card_eq := by rw [card_erase_of_mem (orderEmbOfFin_mem s hs j), hs]; rfl

/-- The alternating sum of the faces of a set of `q + 3` vertices, all of whose faces are
simplices of `A`, is a cycle. -/
theorem d_sum_faceOfFinset {q : ℕ} (s : Finset V) (hs : s.card = q + 3)
    (hmem : ∀ j : Fin (q + 3), s.erase (s.orderEmbOfFin hs j) ∈ A) :
    ((A.simplicialChainComplex R).d (q + 1) q).hom
      (∑ j : Fin (q + 3), ((-1) ^ (j : ℕ) : ℤ) •
        Finsupp.single (A.faceOfFinset s hs hmem j) (1 : R)) = 0 := by
  rw [d_hom_succ]
  change simplicialBoundaryMap A R q (∑ j : Fin (q + 3), ((-1) ^ (j : ℕ) : ℤ) •
    Finsupp.single (A.faceOfFinset s hs hmem j) (1 : R)) = 0
  simp only [map_sum, map_zsmul, simplicialBoundaryMap, Finsupp.linearCombination_single,
    one_smul, Finset.smul_sum, smul_smul, ← pow_add]
  refine Fin.sum_sum_neg_one_pow_smul_eq_zero
    (fun j i => Finsupp.single ((A.faceOfFinset s hs hmem j).deleteVertex i) (1 : R))
    fun j i hji => ?_
  congr 1
  exact Simplex.ext (erase_erase_orderEmbOfFin s hs j i hji _ _)

end Faces

/-- The boundary of the `(n + 1)`-simplex: the abstract simplicial complex on `Fin (n + 2)`
whose simplices are the nonempty proper subsets. -/
def simplexSphere (n : ℕ) : AbstractSimplicialComplex (Fin (n + 2)) where
  faces := {s | s.Nonempty ∧ s ≠ univ}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, fun t hts ht => ⟨ht, ?_⟩⟩
    rintro rfl
    exact hs.2 (univ_subset_iff.1 hts)
  singleton_mem v := ⟨singleton_nonempty v, fun h => by
    have hc := congrArg card h
    rw [card_singleton, card_univ, Fintype.card_fin] at hc
    omega⟩

namespace simplexSphere

variable (n : ℕ)

/-- The `n`-simplex of the boundary of the `(n + 1)`-simplex opposite to the vertex `k`: its
vertices are all the others. -/
def facet (k : Fin (n + 2)) : (simplexSphere n).Simplex n where
  vertices := {k}ᶜ
  mem := by
    have hc : ({k}ᶜ : Finset (Fin (n + 2))).card = n + 1 := by
      rw [card_compl, card_singleton, Fintype.card_fin]; rfl
    exact ⟨card_pos.1 (by omega), fun h => by
      have := mem_univ k
      rw [← h, mem_compl] at this
      exact this (mem_singleton_self k)⟩
  card_eq := by rw [card_compl, card_singleton, Fintype.card_fin]; rfl

/-- Every `n`-simplex of the boundary of the `(n + 1)`-simplex is opposite to exactly one
vertex. -/
theorem facet_bijective : Function.Bijective (facet n) := by
  refine ⟨fun j k hjk => ?_, fun t => ?_⟩
  · exact singleton_injective (compl_injective (congrArg Simplex.vertices hjk))
  · have hc : (t.verticesᶜ).card = 1 := by
      rw [card_compl, t.card_eq, Fintype.card_fin]
      omega
    obtain ⟨k, hk⟩ := card_eq_one.1 hc
    exact ⟨k, Simplex.ext (by
      change ({k}ᶜ : Finset (Fin (n + 2))) = t.vertices
      rw [← hk, compl_compl])⟩

/-- The alternating sum `∑ k, (-1) ^ k ⟨facet k⟩` of the `n`-simplices of the boundary of the
`(n + 1)`-simplex. -/
noncomputable def cycle : (simplexSphere n).Simplex n →₀ ℤ :=
  ∑ k : Fin (n + 2), ((-1) ^ (k : ℕ) : ℤ) • Finsupp.single (facet n k) (1 : ℤ)

/-- The coefficient in the alternating sum of the simplex opposite to the vertex `k` is
`(-1) ^ k`. -/
theorem cycle_apply_facet (k : Fin (n + 2)) : cycle n (facet n k) = (-1) ^ (k : ℕ) := by
  classical
  rw [cycle, Finsupp.finsetSum_apply,
    Finset.sum_eq_single k (fun j _ hjk => by
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (fun h => hjk ((facet_bijective n).1 h).symm),
        smul_zero]) (fun hk => absurd (mem_univ k) hk),
    Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- Every `n`-simplex has coefficient `±1` in the alternating sum. -/
theorem isUnit_cycle_apply (s : (simplexSphere n).Simplex n) : IsUnit (cycle n s) := by
  obtain ⟨k, rfl⟩ := (facet_bijective n).2 s
  rw [cycle_apply_facet]
  exact (isUnit_one.neg).pow _

/-- The alternating sum of the `n`-simplices of the boundary of the `(n + 1)`-simplex is a
cycle. -/
theorem d_cycle :
    (((simplexSphere n).simplicialChainComplex ℤ).d n (n - 1)).hom (cycle n) = 0 := by
  cases n with
  | zero =>
    have h : ((simplexSphere 0).simplicialChainComplex ℤ).d 0 (0 - 1) = 0 :=
      ((simplexSphere 0).simplicialChainComplex ℤ).shape _ _ (by simp)
    rw [h]
    rfl
  | succ q =>
    have hs : (univ : Finset (Fin (q + 3))).card = q + 3 := by
      rw [card_univ, Fintype.card_fin]
    have hv : ∀ j : Fin (q + 3), (univ : Finset (Fin (q + 3))).orderEmbOfFin hs j = j :=
      fun j => orderEmbOfFin_eq_of_strictMono hs (f := id) (fun x => mem_univ x) strictMono_id j
    have hmem : ∀ j : Fin (q + 3), (univ : Finset (Fin (q + 3))).erase
        ((univ : Finset (Fin (q + 3))).orderEmbOfFin hs j) ∈ simplexSphere (q + 1) := by
      intro j
      rw [hv, ← compl_singleton]
      exact (facet (q + 1) j).mem
    have hface : ∀ j : Fin (q + 3),
        (simplexSphere (q + 1)).faceOfFinset univ hs hmem j = facet (q + 1) j := by
      intro j
      refine Simplex.ext ?_
      change (univ : Finset (Fin (q + 3))).erase
        ((univ : Finset (Fin (q + 3))).orderEmbOfFin hs j) = {j}ᶜ
      rw [hv, compl_singleton]
    have key := d_sum_faceOfFinset (simplexSphere (q + 1)) ℤ univ hs hmem
    simp only [hface] at key
    exact key

/-- Every `n`-chain is the combination of the `n`-simplices with its coefficients. -/
theorem eq_sum_facet (c : (simplexSphere n).Simplex n →₀ ℤ) :
    c = ∑ k : Fin (n + 2), c (facet n k) • Finsupp.single (facet n k) (1 : ℤ) := by
  classical
  refine Finsupp.ext fun s => ?_
  obtain ⟨j, rfl⟩ := (facet_bijective n).2 s
  rw [Finsupp.finsetSum_apply,
    Finset.sum_eq_single j (fun k _ hkj => by
      rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (fun h => hkj ((facet_bijective n).1 h).symm),
        smul_zero]) (fun hj => absurd (mem_univ j) hj),
    Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- There is no `(n + 1)`-simplex in the boundary of the `(n + 1)`-simplex. -/
theorem isEmpty_simplex_succ : IsEmpty ((simplexSphere n).Simplex (n + 1)) :=
  ⟨fun t => t.mem.2 ((card_eq_iff_eq_univ _).1 (by rw [t.card_eq, Fintype.card_fin]))⟩

variable (q : ℕ)

/-- The vertices of the face of the simplex opposite to `j` obtained by deleting its `m`-th
vertex are all the vertices but `j` and `j.succAbove m`. -/
theorem vertices_deleteVertex_facet (j : Fin (q + 3)) (m : Fin (q + 2)) :
    ((facet (q + 1) j).deleteVertex m).vertices = ({j, j.succAbove m} : Finset (Fin (q + 3)))ᶜ := by
  have hc : ({j}ᶜ : Finset (Fin (q + 3))).card = q + 1 + 1 := (facet (q + 1) j).card_eq
  have hv : (facet (q + 1) j).vertex m = j.succAbove m :=
    (orderEmbOfFin_compl_singleton_apply hc m).trans (by rw [Fin.cast_eq_self])
  have h : ((facet (q + 1) j).deleteVertex m).vertices =
      ({j}ᶜ : Finset (Fin (q + 3))).erase ((facet (q + 1) j).vertex m) := rfl
  rw [h, hv]
  ext x
  simp only [mem_erase, mem_compl, mem_singleton, mem_insert, not_or]
  exact and_comm

/-- The `q`-simplex of the boundary of the `(q + 2)`-simplex whose vertices are all the
vertices but `0` and `k`. -/
def ridge (k : Fin (q + 3)) (hk : k ≠ 0) : (simplexSphere (q + 1)).Simplex q where
  vertices := ({0, k} : Finset (Fin (q + 3)))ᶜ
  mem := by
    have hc : (({0, k} : Finset (Fin (q + 3)))ᶜ).card = q + 1 := by
      rw [card_compl, card_pair hk.symm, Fintype.card_fin]; rfl
    exact ⟨card_pos.1 (by omega), fun h => by
      have := mem_univ (0 : Fin (q + 3))
      rw [← h, mem_compl] at this
      exact this (mem_insert_self _ _)⟩
  card_eq := by rw [card_compl, card_pair hk.symm, Fintype.card_fin]; rfl

/-- The face of the simplex opposite to `j` obtained by deleting its `m`-th vertex is the
simplex on the vertices other than `0` and `k` exactly in two cases: `j = 0` and the `m`-th of
the other vertices is `k`, or `j = k` and `m = 0`. -/
theorem deleteVertex_facet_eq_ridge_iff (k : Fin (q + 3)) (hk : k ≠ 0) (j : Fin (q + 3))
    (m : Fin (q + 2)) :
    (facet (q + 1) j).deleteVertex m = ridge q k hk ↔ (j = 0 ∧ m.succ = k) ∨ (j = k ∧ m = 0) := by
  have h0 : k.succAbove (0 : Fin (q + 2)) = 0 := Fin.succAbove_ne_zero_zero hk
  rw [Simplex.ext_iff, vertices_deleteVertex_facet]
  change ({j, j.succAbove m} : Finset (Fin (q + 3)))ᶜ = ({0, k} : Finset (Fin (q + 3)))ᶜ ↔ _
  rw [compl_inj_iff]
  constructor
  · intro h
    have hj : j = 0 ∨ j = k := by
      have : j ∈ ({0, k} : Finset (Fin (q + 3))) := h ▸ mem_insert_self _ _
      simpa only [mem_insert, mem_singleton] using this
    have hm : j.succAbove m = 0 ∨ j.succAbove m = k := by
      have : j.succAbove m ∈ ({0, k} : Finset (Fin (q + 3))) :=
        h ▸ mem_insert_of_mem (mem_singleton_self _)
      simpa only [mem_insert, mem_singleton] using this
    rcases hj with rfl | rfl
    · rcases hm with hm | hm
      · exact absurd hm (Fin.succAbove_ne 0 m)
      · exact Or.inl ⟨rfl, by rwa [Fin.succAbove_zero] at hm⟩
    · rcases hm with hm | hm
      · exact Or.inr ⟨rfl, Fin.succAbove_right_injective (hm.trans h0.symm)⟩
      · exact absurd hm (Fin.succAbove_ne j m)
  · rintro (⟨rfl, hm⟩ | ⟨rfl, rfl⟩)
    · rw [Fin.succAbove_zero, hm]
    · rw [h0, pair_comm]

/-- In a `(q + 1)`-cycle of the boundary of the `(q + 2)`-simplex, the coefficient of the
simplex opposite to the vertex `k` is `(-1) ^ k` times the coefficient of the simplex opposite
to the vertex `0`. -/
theorem apply_facet_of_d_eq_zero (c : (simplexSphere (q + 1)).Simplex (q + 1) →₀ ℤ)
    (hc : (((simplexSphere (q + 1)).simplicialChainComplex ℤ).d (q + 1) q).hom c = 0)
    (k : Fin (q + 3)) : c (facet (q + 1) k) = (-1) ^ (k : ℕ) * c (facet (q + 1) 0) := by
  classical
  by_cases hk : k = 0
  · subst hk
    rw [Fin.val_zero, pow_zero, one_mul]
  have hc' : simplicialBoundaryMap (simplexSphere (q + 1)) ℤ q c = 0 := by
    rw [← d_hom_succ]
    exact hc
  have hsum : simplicialBoundaryMap (simplexSphere (q + 1)) ℤ q c =
      ∑ j : Fin (q + 3), c (facet (q + 1) j) • ∑ m : Fin (q + 2), ((-1) ^ (m : ℕ) : ℤ) •
        Finsupp.single ((facet (q + 1) j).deleteVertex m) (1 : ℤ) := by
    conv_lhs => rw [eq_sum_facet (q + 1) c]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, simplicialBoundaryMap, Finsupp.linearCombination_single, one_smul]
  have hval := congrArg (fun f : (simplexSphere (q + 1)).Simplex q →₀ ℤ => f (ridge q k hk))
    (hsum.symm.trans hc')
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply,
    deleteVertex_facet_eq_ridge_iff, Finsupp.zero_apply, smul_eq_mul] at hval
  rw [Finset.sum_eq_add (0 : Fin (q + 3)) k (Ne.symm hk) (fun j _ hj => by
      rw [Finset.sum_eq_zero (fun m _ => by
        rw [if_neg (fun h => h.elim (fun h => hj.1 h.1) (fun h => hj.2 h.1)), mul_zero]), mul_zero])
      (fun h => absurd (mem_univ _) h) (fun h => absurd (mem_univ _) h)] at hval
  obtain ⟨p, rfl⟩ := Fin.exists_succ_eq.2 hk
  rw [Finset.sum_eq_single p (fun m _ hm => by
      rw [if_neg (fun h => h.elim (fun h => hm (Fin.succ_injective _ h.2))
        (fun h => (Fin.succ_ne_zero p h.1.symm))), mul_zero])
      (fun h => absurd (mem_univ _) h),
    Finset.sum_eq_single (0 : Fin (q + 2)) (fun m _ hm => by
      rw [if_neg (fun h => h.elim (fun h => Fin.succ_ne_zero p h.1) (fun h => hm h.2)), mul_zero])
      (fun h => absurd (mem_univ _) h),
    if_pos (Or.inl ⟨rfl, rfl⟩), if_pos (Or.inr ⟨rfl, rfl⟩)] at hval
  rw [Fin.val_succ, pow_succ]
  simp only [Fin.val_zero, pow_zero, mul_one] at hval
  linarith

/-- Every `(q + 1)`-cycle of the boundary of the `(q + 2)`-simplex is an integer multiple of
the alternating sum of the `(q + 1)`-simplices. -/
theorem eq_smul_cycle_of_d_eq_zero (c : (simplexSphere (q + 1)).Simplex (q + 1) →₀ ℤ)
    (hc : (((simplexSphere (q + 1)).simplicialChainComplex ℤ).d (q + 1) q).hom c = 0) :
    c = c (facet (q + 1) 0) • cycle (q + 1) := by
  refine Finsupp.ext fun s => ?_
  obtain ⟨k, rfl⟩ := (facet_bijective (q + 1)).2 s
  rw [Finsupp.smul_apply, cycle_apply_facet, apply_facet_of_d_eq_zero q c hc k, smul_eq_mul,
    mul_comm]

/-- The alternating sum of the `(q + 1)`-simplices is a cycle of the simplicial chain complex. -/
theorem isCycle_cycle :
    IsCycle ℤ ((simplexSphere (q + 1)).simplicialChainComplex ℤ) (q + 1) (cycle (q + 1)) :=
  (isCycle_succ_iff ℤ q _).2 (d_cycle (q + 1))

/-- The class of an integer multiple of the alternating sum of the `(q + 1)`-simplices is the
multiple of its class. -/
theorem cycleClass_zsmul_cycle (m : ℤ) :
    cycleClass ℤ ((simplexSphere (q + 1)).simplicialChainComplex ℤ) (q + 1)
        (m • cycle (q + 1)) =
      m • cycleClass ℤ ((simplexSphere (q + 1)).simplicialChainComplex ℤ) (q + 1)
        (cycle (q + 1)) :=
  (cycleClass_smul ℤ (q + 1) m _ (isCycle_cycle q)).trans (int_smul_eq_zsmul _ m _)

/-- The class of the alternating sum of the `(q + 1)`-simplices generates the homology of the
boundary of the `(q + 2)`-simplex in degree `q + 1`. -/
theorem exists_zsmul_cycleClass
    (x : ((simplexSphere (q + 1)).simplicialChainComplex ℤ).homology (q + 1)) :
    ∃ m : ℤ, x = m • cycleClass ℤ ((simplexSphere (q + 1)).simplicialChainComplex ℤ) (q + 1)
      (cycle (q + 1)) := by
  obtain ⟨c, hc, rfl⟩ := exists_cycleClass ℤ (q + 1) x
  have hd := (isCycle_succ_iff ℤ q c).1 hc
  let c' : (simplexSphere (q + 1)).Simplex (q + 1) →₀ ℤ := c
  refine ⟨c' (facet (q + 1) 0), ?_⟩
  rw [← cycleClass_zsmul_cycle]
  exact congrArg _ (eq_smul_cycle_of_d_eq_zero q c' hd)

/-- An integer multiple of the class of the alternating sum of the `(q + 1)`-simplices vanishes
only for the multiple `0`: the class generates the homology freely. -/
theorem zsmul_cycleClass_eq_zero_iff (m : ℤ) :
    m • cycleClass ℤ ((simplexSphere (q + 1)).simplicialChainComplex ℤ) (q + 1)
      (cycle (q + 1)) = 0 ↔ m = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zero_smul]⟩
  rw [← cycleClass_zsmul_cycle] at h
  obtain ⟨y, hy⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ (q + 1) _ ((isCycle_cycle q).smul ℤ _ m) h
  have := isEmpty_simplex_succ (q + 1)
  let y' : (simplexSphere (q + 1)).Simplex (q + 1 + 1) →₀ ℤ := y
  have hy0 : y' = 0 := Finsupp.ext fun t => isEmptyElim t
  have hdy : (((simplexSphere (q + 1)).simplicialChainComplex ℤ).d (q + 1 + 1) (q + 1)).hom
      y = 0 := by
    change (((simplexSphere (q + 1)).simplicialChainComplex ℤ).d (q + 1 + 1) (q + 1)).hom y' = 0
    rw [hy0]
    exact map_zero _
  have hz : m • cycle (q + 1) = 0 := hy.symm.trans hdy
  have h0 := congrArg (fun f : (simplexSphere (q + 1)).Simplex (q + 1) →₀ ℤ =>
    f (facet (q + 1) 0)) hz
  simpa only [Finsupp.smul_apply, cycle_apply_facet, Fin.val_zero, pow_zero, smul_eq_mul, mul_one,
    Finsupp.zero_apply] using h0

/-- The cycles of the boundary of the `(q + 2)`-simplex in degree `q + 1` with coefficients `±1`
are the alternating sum of the `(q + 1)`-simplices and its opposite. -/
noncomputable def unitCycleEquiv :
    {c : (simplexSphere (q + 1)).Simplex (q + 1) →₀ ℤ // (∀ s, IsUnit (c s)) ∧
      (((simplexSphere (q + 1)).simplicialChainComplex ℤ).d (q + 1) (q + 1 - 1)).hom c = 0} ≃
      ℤˣ where
  toFun c := (c.2.1 (facet (q + 1) 0)).unit
  invFun u := ⟨(u : ℤ) • cycle (q + 1), fun s => by
      rw [Finsupp.smul_apply, smul_eq_mul]
      exact u.isUnit.mul (isUnit_cycle_apply (q + 1) s), by
      exact (map_smul (((simplexSphere (q + 1)).simplicialChainComplex ℤ).d (q + 1)
        (q + 1 - 1)).hom (u : ℤ) (cycle (q + 1))).trans
        ((congrArg _ (d_cycle (q + 1))).trans (smul_zero _))⟩
  left_inv c := Subtype.ext (by
    change ((c.2.1 (facet (q + 1) 0)).unit : ℤ) • cycle (q + 1) = c.1
    rw [IsUnit.unit_spec]
    exact (eq_smul_cycle_of_d_eq_zero q c.1 c.2.2).symm)
  right_inv u := Units.ext (by
    change (((u : ℤ) • cycle (q + 1)) (facet (q + 1) 0)) = u
    rw [Finsupp.smul_apply, cycle_apply_facet, Fin.val_zero, pow_zero, smul_eq_mul, mul_one])

end simplexSphere

end AbstractSimplicialComplex
