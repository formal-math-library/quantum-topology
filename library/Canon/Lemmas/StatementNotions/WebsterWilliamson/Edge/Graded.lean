import Canon.Lemmas.StatementNotions.WebsterWilliamson.Edge.WordComplex

/-!
# The Koszul homology of a vertex

The relations of the letters form a regular sequence. So the homology of the Koszul complex of a
vertex is that of the Koszul complex of the relations that close the strands, on the ring of the
vertex, in every weight.

## Main definitions

* `StatementNotions.WebsterWilliamson.Edge.closingDiff`: the differential on the ring of a vertex.
* `StatementNotions.WebsterWilliamson.Edge.residue`: the chains modulo the relations of the letters.

## Main results

* `StatementNotions.WebsterWilliamson.Edge.exists_cycle`: every cycle is the residue of a cycle.
* `StatementNotions.WebsterWilliamson.Edge.mem_boundaries`: a cycle is a boundary if its residue is.
-/

open MvPolynomial Soergel

noncomputable section

namespace StatementNotions.WebsterWilliamson

attribute [local instance] weightedGradedAlgebra in
/-- The components of a multiple of a homogeneous polynomial. -/
theorem weightedHomogeneousComponent_mul {σ K : Type*} [CommRing K] {w : σ → ℤ}
    {r : MvPolynomial σ K} {i : ℤ} (hr : IsWeightedHomogeneous w r i) (x : MvPolynomial σ K)
    (j : ℤ) :
    weightedHomogeneousComponent w (i + j) (r * x) = r * weightedHomogeneousComponent w j x := by
  rw [← weightedDecomposition.decompose'_apply, ← weightedDecomposition.decompose'_apply]
  exact DirectSum.coe_decompose_mul_add_of_left_mem (weightedHomogeneousSubmodule K w) hr

/-- The Koszul differential of a part of the indices. -/
theorem koszulOn_map {ι ι' A M : Type*} [LinearOrder ι] [LinearOrder ι'] [CommRing A]
    [AddCommGroup M] [Module A M] (φ : ι ↪o ι') (f : ι' → A) (T J : Finset ι) (z : Finset ι' → M) :
    koszulOn f (T.map φ.toEmbedding) z (J.map φ.toEmbedding) =
      koszulOn (fun i => f (φ i)) T (fun J => z (J.map φ.toEmbedding)) J := by
  rw [koszulOn_apply, koszulOn_apply, ← Finset.map_sdiff, Finset.sum_map]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (J.map φ.toEmbedding).filter (· < φ i) = (J.filter (· < i)).map φ.toEmbedding := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_map, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨⟨b, hb, rfl⟩, h⟩
      exact ⟨b, ⟨hb, φ.lt_iff_lt.1 h⟩, rfl⟩
    · rintro ⟨b, ⟨hb, h⟩, rfl⟩
      exact ⟨⟨b, hb, rfl⟩, φ.lt_iff_lt.2 h⟩
  rw [Finset.map_insert, indexSign, indexSign, RelEmbedding.coe_toEmbedding, h, Finset.card_map]

namespace Edge

variable {K : Type} [CommRing K] {n : ℕ} {w : List (Fin (n - 1) × Bool)}
  {T : Finset (Fin w.length)}

variable (K T) in
theorem diff_eq_koszulOn (x : Finset (Index w) → Poly K w) (J : Finset (Index w)) :
    diff K w T x J = koszulOn (relation K w T) Finset.univ x J := by
  rw [koszulOn_apply, ← Finset.compl_eq_univ_sdiff]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← indexSign_insert_self]
  rfl

variable (T) in
/-- Half the weight of a relation. -/
def relationWeight (b : Index w) : ℕ :=
  1 + (Finset.univ.filter fun a => special a = b ∧ ¬ IsTriangular T a).card

theorem halfWeight_insert {b : Index w} {B : Finset (Index w)} (hb : b ∉ B) :
    halfWeight w T (insert b B) = halfWeight w T B + relationWeight T b := by
  have h : (Finset.univ.filter fun a => special a ∈ insert b B ∧ ¬ IsTriangular T a) =
      (Finset.univ.filter fun a => special a ∈ B ∧ ¬ IsTriangular T a) ∪
        Finset.univ.filter fun a => special a = b ∧ ¬ IsTriangular T a := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert, Finset.mem_univ, true_and]
    tauto
  rw [halfWeight, halfWeight, relationWeight, Finset.card_insert_of_notMem hb, h,
    Finset.card_union_of_disjoint]
  · ring
  · exact Finset.disjoint_filter.2 fun a _ h h' => hb (h'.1 ▸ h.1)

theorem special_eq_iff {a a' : Fin w.length} {q : Fin n} :
    special a' = finProdFinEquiv (a.succ, q) ↔ a' = a ∧ q = fst a := by
  rw [special, finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, Fin.succ_inj]
  exact ⟨fun ⟨h, h'⟩ => ⟨h, h ▸ h'.symm⟩, fun ⟨h, h'⟩ => ⟨h, h ▸ h'.symm⟩⟩

theorem special_ne {a : Fin w.length} {q : Fin n} : special a ≠ finProdFinEquiv (0, q) :=
  fun h => Fin.succ_ne_zero a (congrArg Prod.fst (finProdFinEquiv.injective h))

theorem isWeightedHomogeneous_sub (x y : Fin (w.length + 1) × Fin n) :
    IsWeightedHomogeneous (fun _ => (2 : ℤ)) (X x - X y : Poly K w) 2 :=
  (isWeightedHomogeneous_X K _ x).sub (isWeightedHomogeneous_X K _ y)

theorem isWeightedHomogeneous_relation (b : Index w) :
    IsWeightedHomogeneous (fun _ => (2 : ℤ)) (relation K w T b) (2 * relationWeight T b) := by
  obtain ⟨⟨r, q⟩, rfl⟩ := finProdFinEquiv.surjective b
  cases r using Fin.cases with
  | zero =>
    rw [relation_zero]
    simpa [relationWeight, special_ne] using isWeightedHomogeneous_sub _ _
  | succ a =>
    rw [relation_succ, relationWeight]
    simp only [special_eq_iff]
    have h₁ (x y z t : Fin (w.length + 1) × Fin n) :
        IsWeightedHomogeneous (fun _ => (2 : ℤ)) (X x + X y - X z - X t : Poly K w) 2 :=
      (((isWeightedHomogeneous_X K _ x).add (isWeightedHomogeneous_X K _ y)).sub
        (isWeightedHomogeneous_X K _ z)).sub (isWeightedHomogeneous_X K _ t)
    split_ifs with hq ht hq'
    · have h : (Finset.univ.filter fun a' => (a' = a ∧ q = fst a) ∧ ¬ IsTriangular T a') = ∅ :=
        Finset.filter_false_of_mem fun a' _ h => h.2 (h.1.1 ▸ ht)
      rw [h, mul_one, Finset.card_empty, add_zero, Nat.cast_one, mul_one]
      exact isWeightedHomogeneous_sub _ _
    · have h : (Finset.univ.filter fun a' => (a' = a ∧ q = fst a) ∧ ¬ IsTriangular T a') = {a} := by
        ext a'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h => h.1.1, fun h => ⟨⟨h, hq⟩, h ▸ ht⟩⟩
      rw [h, Finset.card_singleton, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      exact (isWeightedHomogeneous_sub _ _).mul (isWeightedHomogeneous_sub _ _)
    · simpa [hq] using h₁ _ _ _ _
    · simpa [hq] using isWeightedHomogeneous_sub _ _

theorem mem_chains {p : ℕ} {s : ℤ} {x : Finset (Index w) → Poly K w} : x ∈ chains K w T p s ↔
    ∀ B, (B.card = p → IsWeightedHomogeneous (fun _ => (2 : ℤ)) (x B) (s - 2 * halfWeight w T B)) ∧
      (B.card ≠ p → x B = 0) := by
  simp only [chains, Submodule.mem_pi, Set.mem_univ, true_implies]
  refine forall_congr' fun B => ?_
  split_ifs with h
  · exact ⟨fun h' => ⟨fun _ => h', fun h'' => absurd h h''⟩, fun h' => h'.1 h⟩
  · exact ⟨fun h' => ⟨fun h'' => absurd h'' h, fun _ => h'⟩, fun h' => h'.2 h⟩

variable (T) in
/-- The part of degree `p` and weight `s` of a chain. -/
def component (p : ℕ) (s : ℤ) (x : Finset (Index w) → Poly K w) : Finset (Index w) → Poly K w :=
  fun B => if B.card = p then
    weightedHomogeneousComponent (fun _ => (2 : ℤ)) (s - 2 * halfWeight w T B) (x B) else 0

theorem component_mem_chains (p : ℕ) (s : ℤ) (x : Finset (Index w) → Poly K w) :
    component T p s x ∈ chains K w T p s :=
  mem_chains.2 fun B => by
    rw [component]
    split_ifs with h
    · exact ⟨fun _ => weightedHomogeneousComponent_isWeightedHomogeneous _ _, fun h' => absurd h h'⟩
    · exact ⟨fun h' => absurd h' h, fun _ => rfl⟩

theorem diff_component (p : ℕ) (s : ℤ) (x : Finset (Index w) → Poly K w) (B : Finset (Index w)) :
    diff K w T (component T p s x) B = if B.card + 1 = p then
      weightedHomogeneousComponent (fun _ => (2 : ℤ)) (s - 2 * halfWeight w T B)
        (diff K w T x B) else 0 := by
  rw [diff_eq_koszulOn, diff_eq_koszulOn, koszulOn_apply, koszulOn_apply, map_sum]
  have h {i : Index w} (hi : i ∈ Finset.univ \ B) := (Finset.mem_sdiff.1 hi).2
  split_ifs with hB
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [component, Finset.card_insert_of_notMem (h hi), if_pos hB, map_zsmul, smul_eq_mul,
      smul_eq_mul, ← weightedHomogeneousComponent_mul (isWeightedHomogeneous_relation i),
      halfWeight_insert (h hi)]
    congr 3
    push_cast
    ring
  · refine Finset.sum_eq_zero fun i hi => ?_
    rw [component, Finset.card_insert_of_notMem (h hi), if_neg hB, smul_zero, smul_zero]

variable (w) in
/-- The index of the relation that closes a strand. -/
def closing : Fin n ↪o Index w :=
  .ofStrictMono (fun q => finProdFinEquiv (0, q)) fun q q' h => by
    rw [Fin.lt_def, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
    exact Nat.add_lt_add_right h _

theorem closing_apply (q : Fin n) : closing w q = finProdFinEquiv (0, q) := rfl

theorem map_closing_univ_union :
    Finset.univ.map (closing w).toEmbedding ∪ letterIndices w = Finset.univ := by
  refine Finset.eq_univ_of_forall fun b => ?_
  obtain ⟨⟨r, q⟩, rfl⟩ := finProdFinEquiv.surjective b
  rw [Finset.mem_union, mem_letterIndices]
  by_cases hr : r = 0
  · exact .inl (Finset.mem_map.2 ⟨q, Finset.mem_univ q, hr ▸ rfl⟩)
  · exact .inr hr

variable (K T) in
theorem isKoszulQuotient : IsKoszulQuotient (relation K w T)
    (Finset.univ.map (closing w).toEmbedding) Finset.univ (letterIdeal K T).mkQ := by
  refine map_closing_univ_union (w := w) ▸ IsKoszulQuotient.of_isRegularFamily
    (isRegularFamily_relation T) (Finset.disjoint_left.2 fun b hb hb' => ?_)
  obtain ⟨q, -, rfl⟩ := Finset.mem_map.1 hb
  exact mem_letterIndices.1 hb' rfl

theorem halfWeight_map_closing (I : Finset (Fin n)) :
    halfWeight w T (I.map (closing w).toEmbedding) = missing w T + I.card := by
  have h (a : Fin w.length) : special a ∉ I.map (closing w).toEmbedding := fun h => by
    obtain ⟨q, -, h⟩ := Finset.mem_map.1 h
    exact special_ne h.symm
  rw [halfWeight, Finset.card_map, missing]
  simp [h]

variable (K T) in
/-- The families of degree `p` and weight `s` in the ring of a vertex. -/
def reduced (p : ℕ) (s : ℤ) : Submodule K (Finset (Fin n) → LetterRing K T) :=
  Submodule.pi Set.univ fun I => if I.card = p then grade K T (s - 2 * p - 2 * missing w T) else ⊥

theorem mem_reduced {p : ℕ} {s : ℤ} {x : Finset (Fin n) → LetterRing K T} :
    x ∈ reduced K T p s ↔ ∀ I, (I.card = p → x I ∈ grade K T (s - 2 * p - 2 * missing w T)) ∧
      (I.card ≠ p → x I = 0) := by
  simp only [reduced, Submodule.mem_pi, Set.mem_univ, true_implies]
  refine forall_congr' fun B => ?_
  split_ifs with h <;> simp [h]

variable (K T) in
/-- The Koszul differential of the relations that close the strands. -/
def closingDiff :
    (Finset (Fin n) → LetterRing K T) →ₗ[Poly K w] (Finset (Fin n) → LetterRing K T) :=
  koszulOn (fun q => X (0, q) - X (Fin.last _, q) : Fin n → Poly K w) Finset.univ

variable (K T) in
/-- A chain modulo the relations of the letters. -/
def residue : (Finset (Index w) → Poly K w) →ₗ[K] (Finset (Fin n) → LetterRing K T) :=
  LinearMap.pi fun I => (Ideal.Quotient.mkₐ K (letterIdeal K T)).toLinearMap ∘ₗ
    LinearMap.proj (I.map (closing w).toEmbedding)

theorem residue_mem_reduced {p : ℕ} {s : ℤ} {x : Finset (Index w) → Poly K w}
    (hx : x ∈ chains K w T p s) : residue K T x ∈ reduced K T p s := by
  rw [mem_chains] at hx
  have hI (I : Finset (Fin n)) := hx (I.map (closing w).toEmbedding)
  simp only [halfWeight_map_closing, Finset.card_map] at hI
  refine mem_reduced.2 fun I => ⟨fun h => ⟨_, ?_, rfl⟩, fun h => ?_⟩
  · have h₁ : s - 2 * ((missing w T + I.card : ℕ) : ℤ) = s - 2 * p - 2 * missing w T := by
      rw [h]
      push_cast
      ring
    exact h₁ ▸ (hI I).1 h
  · exact (congrArg (Ideal.Quotient.mk _) ((hI I).2 h)).trans (map_zero _)

theorem closingDiff_residue (x : Finset (Index w) → Poly K w) :
    closingDiff K T (residue K T x) = residue K T (diff K w T x) := by
  funext I
  have h := (isKoszulQuotient K T).comm x (J := I.map (closing w).toEmbedding)
    (Finset.map_subset_map.2 (Finset.subset_univ I))
  rw [koszulOn_map, ← diff_eq_koszulOn] at h
  refine Eq.trans ?_ h
  simp only [closing_apply, relation_zero]
  rfl

theorem mem_cycles {p : ℕ} {s : ℤ} {x : Finset (Index w) → Poly K w} :
    x ∈ cycles K w T p s ↔ x ∈ chains K w T p s ∧ diff K w T x = 0 :=
  Iff.rfl

attribute [local instance] weightedGradedAlgebra in
variable (K T) in
theorem isHomogeneous_letterIdeal :
    (letterIdeal K T).IsHomogeneous (weightedHomogeneousSubmodule K fun _ => (2 : ℤ)) :=
  Ideal.homogeneous_span _ _ fun _ ⟨b, _, hb⟩ => ⟨_, hb ▸ isWeightedHomogeneous_relation b⟩

theorem mk_weightedHomogeneousComponent {x : Poly K w} {s : ℤ}
    (hx : Ideal.Quotient.mk (letterIdeal K T) x ∈ grade K T s) :
    Ideal.Quotient.mk (letterIdeal K T) (weightedHomogeneousComponent (fun _ => (2 : ℤ)) s x) =
      Ideal.Quotient.mk _ x := by
  obtain ⟨h, hs, hx⟩ := hx
  have h₁ : x - h ∈ letterIdeal K T := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).1 hx.symm
  have h₂ := weightedHomogeneousComponent_mem_of_mem K _ (isHomogeneous_letterIdeal K T) h₁ s
  rw [map_sub, IsWeightedHomogeneous.weightedHomogeneousComponent_same hs] at h₂
  exact ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 h₂).trans hx

/-- A family for the sets of strands as a family for the sets of relations. -/
theorem exists_extension {M : Type*} (z : Finset (Fin n) → M) :
    ∃ z' : Finset (Index w) → M, ∀ I, z' (I.map (closing w).toEmbedding) = z I :=
  ⟨fun J => z (Finset.univ.filter fun q => closing w q ∈ J), fun I => congrArg z (by
    ext q
    simp)⟩

theorem exists_eq_map_closing {J : Finset (Index w)}
    (hJ : J ⊆ Finset.univ.map (closing w).toEmbedding) :
    ∃ I : Finset (Fin n), J = I.map (closing w).toEmbedding := by
  obtain ⟨I, -, h⟩ := Finset.subset_map_iff.1 hJ
  exact ⟨I, h⟩

theorem koszulOn_extension {z : Finset (Fin n) → LetterRing K T}
    {z' : Finset (Index w) → LetterRing K T} (h : ∀ I, z' (I.map (closing w).toEmbedding) = z I)
    (I : Finset (Fin n)) :
    koszulOn (relation K w T) (Finset.univ.map (closing w).toEmbedding) z'
      (I.map (closing w).toEmbedding) = closingDiff K T z I := by
  rw [koszulOn_map]
  simp only [closing_apply, relation_zero, h]
  rfl

theorem exists_cycle {p : ℕ} {s : ℤ} {z : Finset (Fin n) → LetterRing K T}
    (hz : z ∈ reduced K T p s) (hz' : closingDiff K T z = 0) :
    ∃ x ∈ cycles K w T p s, residue K T x = z := by
  obtain ⟨z', h⟩ := exists_extension (w := w) z
  obtain ⟨x, hx, hxz⟩ := (isKoszulQuotient K T).exists_cycle z' fun J hJ => by
    obtain ⟨I, rfl⟩ := exists_eq_map_closing hJ
    rw [koszulOn_extension h, hz']
    rfl
  refine ⟨component T p s x, mem_cycles.2 ⟨component_mem_chains p s x, ?_⟩, funext fun I => ?_⟩
  · funext B
    rw [diff_component, diff_eq_koszulOn, hx B (Finset.subset_univ B), map_zero, ite_self]
    rfl
  · have h₁ : Ideal.Quotient.mk (letterIdeal K T) (x (I.map (closing w).toEmbedding)) = z I :=
      (hxz _ (Finset.map_subset_map.2 (Finset.subset_univ I))).trans (h I)
    have h₂ := residue_mem_reduced (component_mem_chains (T := T) p s x)
    by_cases hI : I.card = p
    · have h₃ : s - 2 * halfWeight w T (I.map (closing w).toEmbedding) =
          s - 2 * p - 2 * missing w T := by
        rw [halfWeight_map_closing, hI]
        push_cast
        ring
      have h₄ : component T p s x (I.map (closing w).toEmbedding) =
          weightedHomogeneousComponent (fun _ => (2 : ℤ)) (s - 2 * p - 2 * missing w T)
            (x (I.map (closing w).toEmbedding)) := by
        rw [component, Finset.card_map, if_pos hI, h₃]
      refine (congrArg (Ideal.Quotient.mk _) h₄).trans ?_
      rw [mk_weightedHomogeneousComponent (h₁ ▸ (mem_reduced.1 hz I).1 hI), h₁]
    · rw [(mem_reduced.1 h₂ I).2 hI, (mem_reduced.1 hz I).2 hI]

theorem mem_boundaries {p : ℕ} {s : ℤ} {x : Finset (Index w) → Poly K w}
    (hx : x ∈ cycles K w T p s) {z : Finset (Fin n) → LetterRing K T}
    (hz : closingDiff K T z = residue K T x) : x ∈ boundaries K w T p s := by
  obtain ⟨hx, hx'⟩ := mem_cycles.1 hx
  obtain ⟨z', h⟩ := exists_extension (w := w) z
  obtain ⟨y, hy⟩ := (isKoszulQuotient K T).exists_boundary x (fun J _ => by
    rw [← diff_eq_koszulOn, hx']
    rfl) z' fun J hJ => by
      obtain ⟨I, rfl⟩ := exists_eq_map_closing hJ
      rw [koszulOn_extension h, hz]
      rfl
  refine ⟨component T (p + 1) s y, component_mem_chains _ s y, funext fun B => ?_⟩
  rw [diff_component, diff_eq_koszulOn, hy B (Finset.subset_univ B)]
  split_ifs with hB
  · exact IsWeightedHomogeneous.weightedHomogeneousComponent_same
      ((mem_chains.1 hx B).1 (Nat.succ_injective hB))
  · exact ((mem_chains.1 hx B).2 fun h => hB (congrArg Nat.succ h)).symm

end Edge

end StatementNotions.WebsterWilliamson
