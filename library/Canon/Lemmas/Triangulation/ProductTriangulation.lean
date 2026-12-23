/-
The product of two triangulations.
-/
import Canon.Lemmas.Triangulation.PrismTriangulation
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The product of two triangulations

Let `S` and `T` be triangulations of the spaces `X` and `Y`.  Their product is the triangulation of
`X × Y` with the pairs of vertices as vertices, numbered lexicographically, and as simplices the
chains of pairs, in the product order, over a simplex of `S` and a simplex of `T`.

A point of the realisation with the weights `z` goes to the points with the weights `∑ j, z (i, j)`
and `∑ i, z (i, j)`.  Conversely the weights `x` of a point of `S` and `y` of a point of `T` are
stacked in the order of the vertices to divisions of one interval, and the weight of `(i, j)` is the
length of the overlap of the parts `i` and `j`.

## Main definitions and results

* `TriangulationB.prodComplex`: the simplices of the product.
* `TriangulationB.prodHomeomorph`: its realisation is the product of the realisations.
* `TriangulationB.prod`: the product as a triangulation of `X × Y`.
-/

namespace TriangulationB

open AbstractSimplicialComplex

section Overlap

variable {n m : ℕ}

/-- A partial sum as a sum over all indices. -/
theorem partialSum_eq_sum_ite (x : Fin n → ℝ) (a : ℕ) :
    partialSum x a = ∑ i : Fin n, if (i : ℕ) < a then x i else 0 := by
  have h := Fin.sum_univ_eq_sum_range
    (fun k => if k < a then if h : k < n then x ⟨k, h⟩ else 0 else 0) n
  simp only [Fin.is_lt, dite_true, Fin.eta] at h
  rw [h, partialSum, ← Finset.sum_filter]
  refine (Finset.sum_subset (fun k hk => Finset.mem_range.2 (Finset.mem_filter.1 hk).2)
    fun k hk hk' => dif_neg fun hn => hk' ?_).symm
  exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hn, Finset.mem_range.1 hk⟩

/-- The length of the overlap of the parts `p.1` and `p.2` of an interval that is divided into parts
of the lengths `x` and into parts of the lengths `y`. -/
noncomputable def overlap (x : Fin n → ℝ) (y : Fin m → ℝ) (p : Fin n × Fin m) : ℝ :=
  min (partialSum x (p.1 + 1)) (partialSum y (p.2 + 1)) - min (partialSum x p.1)
    (partialSum y (p.2 + 1)) - (min (partialSum x (p.1 + 1)) (partialSum y p.2) -
      min (partialSum x p.1) (partialSum y p.2))

variable {x : Fin n → ℝ} {y : Fin m → ℝ}

theorem overlap_nonneg (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) (p : Fin n × Fin m) :
    0 ≤ overlap x y p := by
  have h₁ := partialSum_mono hx (Nat.le_succ p.1)
  have h₂ := partialSum_mono hy (Nat.le_succ p.2)
  unfold overlap
  simp only [min_def]
  split_ifs <;> linarith

theorem overlap_ne_zero (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) {p : Fin n × Fin m}
    (h : overlap x y p ≠ 0) : partialSum x p.1 < partialSum y (p.2 + 1) ∧
      partialSum y p.2 < partialSum x (p.1 + 1) := by
  have h₁ := partialSum_mono hx (Nat.le_succ p.1)
  have h₂ := partialSum_mono hy (Nat.le_succ p.2)
  refine ⟨lt_of_not_ge fun h' => h ?_, lt_of_not_ge fun h' => h ?_⟩ <;> unfold overlap
  · rw [min_eq_right h', min_eq_right (h'.trans h₁), min_eq_right (h₂.trans h'),
      min_eq_right (h₂.trans (h'.trans h₁)), sub_self, sub_self, sub_zero]
  · rw [min_eq_left h', min_eq_left (h₁.trans h'), min_eq_left (h'.trans h₂),
      min_eq_left (h₁.trans (h'.trans h₂)), sub_self]

/-- Overlaps are in increasing order. -/
theorem snd_le_of_overlap_ne_zero (hx : ∀ i, 0 ≤ x i) (hy : ∀ j, 0 ≤ y j) {p q : Fin n × Fin m}
    (hp : overlap x y p ≠ 0) (hq : overlap x y q ≠ 0) (h : p.1 < q.1) : p.2 ≤ q.2 := by
  by_contra h'
  have h₁ := (overlap_ne_zero hx hy hp).2
  have h₂ := (overlap_ne_zero hx hy hq).1
  have h₃ := partialSum_mono hx (show (p.1 : ℕ) + 1 ≤ q.1 from h)
  have h₄ := partialSum_mono hy (show (q.2 : ℕ) + 1 ≤ p.2 from not_le.1 h')
  linarith

theorem sum_overlap_snd (hx : ∀ i, 0 ≤ x i) (h : ∑ i, x i = ∑ j, y j)
    (i : Fin n) : ∑ j, overlap x y (i, j) = x i := by
  have h₁ : partialSum x (i + 1) ≤ partialSum y m := by
    rw [partialSum_self, ← h, ← partialSum_self]
    exact partialSum_mono hx i.2
  have h₂ := partialSum_mono hx (Nat.le_succ i)
  have h₃ := partialSum_mono hx (Nat.zero_le i)
  have h₄ := Fin.sum_univ_eq_sum_range (fun k => min (partialSum x (i + 1)) (partialSum y (k + 1)) -
    min (partialSum x i) (partialSum y (k + 1)) - (min (partialSum x (i + 1)) (partialSum y k) -
      min (partialSum x i) (partialSum y k))) m
  rw [Finset.sum_range_sub (fun k => min (partialSum x (i + 1)) (partialSum y k) -
    min (partialSum x i) (partialSum y k))] at h₄
  refine h₄.trans ?_
  rw [partialSum_zero] at h₃ ⊢
  rw [min_eq_left h₁, min_eq_left (h₂.trans h₁), min_eq_right h₃, min_eq_right (h₃.trans h₂),
    partialSum_succ]
  ring

theorem overlap_swap (i : Fin n) (j : Fin m) : overlap x y (i, j) = overlap y x (j, i) := by
  simp only [overlap, min_comm (partialSum x _)]
  ring

theorem sum_overlap_fst (hy : ∀ j, 0 ≤ y j) (h : ∑ i, x i = ∑ j, y j)
    (j : Fin m) : ∑ i, overlap x y (i, j) = y j := by
  exact (Finset.sum_congr rfl fun i _ => overlap_swap i j).trans (sum_overlap_snd hy h.symm j)

/-- **Weights on a chain of pairs are the overlaps of their sums.** -/
theorem eq_overlap {z : Fin n × Fin m → ℝ} (hz : ∀ p, 0 ≤ z p)
    (hc : ∀ p q, z p ≠ 0 → z q ≠ 0 → p.1 < q.1 → p.2 ≤ q.2) (p : Fin n × Fin m) :
    z p = overlap (fun i => ∑ j, z (i, j)) (fun j => ∑ i, z (i, j)) p := by
  let F (a b : ℕ) : ℝ := ∑ p, if (p.1 : ℕ) < a ∧ (p.2 : ℕ) < b then z p else 0
  have hrow (a : ℕ) : partialSum (fun i => ∑ j, z (i, j)) a =
      ∑ p, if (p.1 : ℕ) < a then z p else 0 := by
    rw [partialSum_eq_sum_ite, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  have hcol (b : ℕ) : partialSum (fun j => ∑ i, z (i, j)) b =
      ∑ p, if (p.2 : ℕ) < b then z p else 0 := by
    rw [partialSum_eq_sum_ite, Fintype.sum_prod_type_right]
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp
  have hF (a b : ℕ) : min (partialSum (fun i => ∑ j, z (i, j)) a)
      (partialSum (fun j => ∑ i, z (i, j)) b) = F a b := by
    rw [hrow, hcol]
    have h₁ : F a b ≤ ∑ p, if (p.1 : ℕ) < a then z p else 0 :=
      Finset.sum_le_sum fun p _ => by
        have := hz p
        split_ifs <;> linarith
    have h₂ : F a b ≤ ∑ p, if (p.2 : ℕ) < b then z p else 0 :=
      Finset.sum_le_sum fun p _ => by
        have := hz p
        split_ifs <;> linarith
    by_cases h : ∃ p, z p ≠ 0 ∧ (p.1 : ℕ) < a ∧ b ≤ p.2
    · obtain ⟨p, hp, hpa, hpb⟩ := h
      refine (min_eq_right ?_).trans ?_
      all_goals
        have h₃ : (∑ p, if (p.2 : ℕ) < b then z p else 0) = F a b :=
          Finset.sum_congr rfl fun q _ => by
            by_cases hq : z q = 0
            · simp [hq]
            by_cases hqb : (q.2 : ℕ) < b
            · have : (q.1 : ℕ) < a := by
                by_contra hqa
                have := hc p q hp hq (Fin.lt_def.2 (by omega))
                have : (p.2 : ℕ) ≤ q.2 := this
                omega
              simp [hqb, this]
            · simp [hqb]
      · rwa [h₃]
      · exact h₃
    · push Not at h
      have h₃ : (∑ p, if (p.1 : ℕ) < a then z p else 0) = F a b :=
        Finset.sum_congr rfl fun q _ => by
          by_cases hq : z q = 0
          · simp [hq]
          by_cases hqa : (q.1 : ℕ) < a
          · simp [hqa, h q hq hqa]
          · simp [hqa]
      rw [min_eq_left (h₃ ▸ h₂), h₃]
  simp only [overlap, hF, F, ← Finset.sum_sub_distrib]
  refine ((Finset.sum_eq_single p (fun q _ hq => ?_) fun h => absurd (Finset.mem_univ p) h).trans
    ?_).symm
  · have : (q.1 : ℕ) ≠ p.1 ∨ (q.2 : ℕ) ≠ p.2 := by
      by_contra! h
      exact hq (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
    split_ifs <;> first | ring1 | omega
  · simp

end Overlap

section Weights

variable {n m : ℕ}

/-- The weights of the first vertices. -/
def fstWeights (z : Fin (n * m) → ℝ) (i : Fin n) : ℝ :=
  ∑ j, z (finProdFinEquiv (i, j))

/-- The weights of the second vertices. -/
def sndWeights (z : Fin (n * m) → ℝ) (j : Fin m) : ℝ :=
  ∑ i, z (finProdFinEquiv (i, j))

theorem sum_fstWeights (z : Fin (n * m) → ℝ) : ∑ i, fstWeights z i = ∑ k, z k := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  rfl

theorem sum_sndWeights (z : Fin (n * m) → ℝ) : ∑ j, sndWeights z j = ∑ k, z k := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type_right]
  rfl

theorem divNat_finProdFinEquiv (p : Fin n × Fin m) : (finProdFinEquiv p).divNat = p.1 :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply p)

theorem modNat_finProdFinEquiv (p : Fin n × Fin m) : (finProdFinEquiv p).modNat = p.2 :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply p)

theorem fstWeights_mem_closedFace {s : Finset (Fin (n * m))} {z : Fin (n * m) → ℝ}
    (hz : z ∈ closedFace s) : fstWeights z ∈ closedFace (s.image Fin.divNat) :=
  ⟨⟨fun _ => Finset.sum_nonneg fun _ _ => hz.1.1 _, (sum_fstWeights z).trans hz.1.2⟩,
    fun i hi => Finset.sum_eq_zero fun j _ => hz.2 _ fun h =>
      hi (Finset.mem_image.2 ⟨_, h, divNat_finProdFinEquiv (i, j)⟩)⟩

theorem sndWeights_mem_closedFace {s : Finset (Fin (n * m))} {z : Fin (n * m) → ℝ}
    (hz : z ∈ closedFace s) : sndWeights z ∈ closedFace (s.image Fin.modNat) :=
  ⟨⟨fun _ => Finset.sum_nonneg fun _ _ => hz.1.1 _, (sum_sndWeights z).trans hz.1.2⟩,
    fun j hj => Finset.sum_eq_zero fun i _ => hz.2 _ fun h =>
      hj (Finset.mem_image.2 ⟨_, h, modNat_finProdFinEquiv (i, j)⟩)⟩

end Weights

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (S : TriangulationB X)
  (T : TriangulationB Y)

/-- The simplices of the product: chains of pairs of vertices over a simplex of each factor. -/
def prodFaces : Set (Finset (Fin (S.numVertices * T.numVertices))) :=
  {s | s.image Fin.divNat ∈ S.faces ∧ s.image Fin.modNat ∈ T.faces ∧
    ∀ k ∈ s, ∀ l ∈ s, k.divNat < l.divNat → k.modNat ≤ l.modNat}

/-- The product of two triangulations as one of Mathlib's abstract simplicial complexes. -/
def prodComplex : AbstractSimplicialComplex (Fin (S.numVertices * T.numVertices)) where
  faces := S.prodFaces T
  isRelLowerSet_faces := fun _ hs =>
    ⟨Finset.image_nonempty.1 (S.nonempty_of_mem _ hs.1), fun _ hts ht =>
      ⟨S.down_closed _ hs.1 _ (Finset.image_subset_image hts) (ht.image _),
        T.down_closed _ hs.2.1 _ (Finset.image_subset_image hts) (ht.image _),
        fun _ hk _ hl => hs.2.2 _ (hts hk) _ (hts hl)⟩⟩
  singleton_mem := fun k =>
    ⟨by rw [Finset.image_singleton]; exact S.singleton_mem _,
      by rw [Finset.image_singleton]; exact T.singleton_mem _, fun a ha b hb h => by
        rw [Finset.mem_singleton.1 ha, Finset.mem_singleton.1 hb] at h ⊢⟩

variable {S T}

/-- The weights of a point of the product are the overlaps of their sums. -/
theorem apply_eq_overlap {z : Fin (S.numVertices * T.numVertices) → ℝ}
    (hz : z ∈ (S.prodComplex T).stdRealization) (p : Fin S.numVertices × Fin T.numVertices) :
    z (finProdFinEquiv p) = overlap (fstWeights z) (sndWeights z) p := by
  obtain ⟨s, hs, hzs⟩ := Set.mem_iUnion₂.1 hz
  refine eq_overlap (z := fun p => z (finProdFinEquiv p)) (fun p => hzs.1.1 _)
    (fun p q hp hq h => ?_) p
  have := hs.2.2 _ (mem_of_mem_closedFace_of_ne_zero hzs hp) _
    (mem_of_mem_closedFace_of_ne_zero hzs hq)
  rw [divNat_finProdFinEquiv, divNat_finProdFinEquiv, modNat_finProdFinEquiv,
    modNat_finProdFinEquiv] at this
  exact this h

variable (S T)

/-- The map from the realisation of the product to the product of the realisations. -/
def prodMap (z : (S.prodComplex T).stdRealization) :
    S.complex.stdRealization × T.complex.stdRealization :=
  (⟨fstWeights z.1, by
      obtain ⟨s, hs, hzs⟩ := Set.mem_iUnion₂.1 z.2
      exact Set.mem_iUnion₂.2 ⟨_, hs.1, fstWeights_mem_closedFace hzs⟩⟩,
    ⟨sndWeights z.1, by
      obtain ⟨s, hs, hzs⟩ := Set.mem_iUnion₂.1 z.2
      exact Set.mem_iUnion₂.2 ⟨_, hs.2.1, sndWeights_mem_closedFace hzs⟩⟩)

theorem continuous_prodMap : Continuous (S.prodMap T) := by
  refine Continuous.prodMk (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
    (Continuous.subtype_mk (continuous_pi fun j => ?_) _) <;>
  exact continuous_finsetSum _ fun _ _ => (continuous_apply _).comp continuous_subtype_val

theorem bijective_prodMap : Function.Bijective (S.prodMap T) := by
  constructor
  · intro z z' h
    refine Subtype.ext (funext fun k => ?_)
    obtain ⟨p, rfl⟩ := finProdFinEquiv.surjective k
    rw [apply_eq_overlap z.2, apply_eq_overlap z'.2]
    exact congrArg₂ (overlap · · p) (congrArg (fun q => (q.1 : Fin S.numVertices → ℝ)) h)
      (congrArg (fun q => (q.2 : Fin T.numVertices → ℝ)) h)
  · rintro ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
    obtain ⟨s, hs, hxs⟩ := Set.mem_iUnion₂.1 hx
    obtain ⟨t, ht, hyt⟩ := Set.mem_iUnion₂.1 hy
    have hx0 : ∀ i, 0 ≤ x i := hxs.1.1
    have hy0 : ∀ j, 0 ≤ y j := hyt.1.1
    have hxy : ∑ i, x i = ∑ j, y j := hxs.1.2.trans hyt.1.2.symm
    let z : Fin (S.numVertices * T.numVertices) → ℝ := fun k => overlap x y (finProdFinEquiv.symm k)
    have hz₁ : fstWeights z = x := funext fun i => by
      simp only [fstWeights, z, Equiv.symm_apply_apply]
      exact sum_overlap_snd hx0 hxy i
    have hz₂ : sndWeights z = y := funext fun j => by
      simp only [sndWeights, z, Equiv.symm_apply_apply]
      exact sum_overlap_fst hy0 hxy j
    have hz0 : ∀ k, 0 ≤ z k := fun k => overlap_nonneg hx0 hy0 _
    have hsum : ∑ k, z k = 1 := by rw [← sum_fstWeights, hz₁, hxs.1.2]
    have hne : (Finset.univ.filter fun k => z k ≠ 0).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
      rw [Finset.sum_eq_zero fun k hk => not_not.1 (h hk)] at hsum
      exact zero_ne_one hsum
    refine ⟨⟨z, Set.mem_iUnion₂.2 ⟨Finset.univ.filter fun k => z k ≠ 0, ⟨?_, ?_, ?_⟩,
      ⟨hz0, hsum⟩, fun k hk => ?_⟩⟩, Prod.ext (Subtype.ext hz₁) (Subtype.ext hz₂)⟩
    · refine S.down_closed s hs _ (fun i hi => ?_) (hne.image _)
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hi
      refine mem_of_mem_closedFace_of_ne_zero hxs fun h => (Finset.mem_filter.1 hk).2 ?_
      rw [← hz₁] at h
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hz0 _).1 h k.modNat (Finset.mem_univ _)
      exact (congrArg z (finProdFinEquiv.apply_symm_apply k).symm).trans this
    · refine T.down_closed t ht _ (fun j hj => ?_) (hne.image _)
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hj
      refine mem_of_mem_closedFace_of_ne_zero hyt fun h => (Finset.mem_filter.1 hk).2 ?_
      rw [← hz₂] at h
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hz0 _).1 h k.divNat (Finset.mem_univ _)
      exact (congrArg z (finProdFinEquiv.apply_symm_apply k).symm).trans this
    · exact fun k hk l hl h => snd_le_of_overlap_ne_zero hx0 hy0 (Finset.mem_filter.1 hk).2
        (Finset.mem_filter.1 hl).2 h
    · by_contra h
      exact hk (Finset.mem_filter.2 ⟨Finset.mem_univ k, h⟩)

/-- The realisation of the product is the product of the realisations. -/
noncomputable def prodHomeomorph :
    (S.prodComplex T).stdRealization ≃ₜ S.complex.stdRealization × T.complex.stdRealization :=
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (S.bijective_prodMap T))
    (S.continuous_prodMap T)

/-- **The product of two triangulations.** -/
noncomputable def prod : TriangulationB (X × Y) :=
  TriangulationB.ofHomeomorph (S.prodComplex T)
    ((S.prodHomeomorph T).trans (S.toHomeomorph.prodCongr T.toHomeomorph))

end TriangulationB
