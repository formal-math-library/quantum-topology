/-
The part of a cut list in the boundary of the list before the cut.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutList
import Canon.Manifold3.TopologicalHaken.Proofs.BoundaryTest.ListedBoundary
import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.AvoidedLines

/-!
# The old boundary in a cut list

The labels of a cut list are faces of cells, each with the keys of its corners.  A point of the
cut list goes to the point with the same weights on the centres of the faces, so the weights of
its image are on the labels that the keys of its faces use.  It is in the boundary of the space
before the cut exactly when all these labels are in one side.

## Main definitions and results

* `NormalSurfaces.Haken.Hierarchy.cutBoundaryPairs`, with `primrec_cutBoundaryPairs`;
* `NormalSurfaces.Haken.Hierarchy.exists_homeomorph_cutBoundaryPairs`.
-/

open Set Function Topology NormalSurface TetrahedralGluing Manifold3
open NormalSurfaces.Retriangulate

namespace NormalSurfaces.Haken.Hierarchy

/-- The keys lie in one side of the list. -/
def inSomeSide (d : ℕ × List (List ℕ)) (keys : List (List ℕ)) : Bool :=
  anyBelow (d.1 + 1) fun u => anyBelow (d.1 + 1) fun v => anyBelow (d.1 + 1) fun w =>
    isSide d u v w && keys.all fun key => allBelow (d.1 + 1) fun i =>
      decide (key.getD (i + 1) 0 = 0) || decide (i = u ∨ i = v ∨ i = w)

/-- The pairs of labels of the cut list whose faces lie in one side. -/
def cutBoundaryPairs (d : ℕ × List (List ℕ)) (l : List ℕ) : List (ℕ × ℕ) :=
  ((List.range ((cutList d l).1 + 1)).flatMap fun a =>
    (List.range ((cutList d l).1 + 1)).map fun b => (a, b)).filter fun p =>
      inSomeSide d ((allFaces (cutCells d l)).getD (p.1 - 1) [] ++
        (allFaces (cutCells d l)).getD (p.2 - 1) [])

/-- The test of one side is primitive recursive. -/
theorem primrec_inSomeSide {α : Type*} [Primcodable α] {d : α → ℕ × List (List ℕ)}
    {ks : α → List (List ℕ)} (hd : Primrec d) (hks : Primrec ks) :
    Primrec fun x => inSomeSide (d x) (ks x) := by
  have h3 : Primrec fun q : ((α × ℕ) × ℕ) × ℕ => q.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hu : Primrec fun q : ((α × ℕ) × ℕ) × ℕ => q.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hv : Primrec fun q : ((α × ℕ) × ℕ) × ℕ => q.1.2 := Primrec.snd.comp Primrec.fst
  have h5 : Primrec fun q : ((((α × ℕ) × ℕ) × ℕ) × List ℕ) × ℕ => q.1.1 :=
    Primrec.fst.comp Primrec.fst
  have hbad : Primrec fun q : ((((α × ℕ) × ℕ) × ℕ) × List ℕ) × ℕ =>
      decide (q.1.2.getD (q.2 + 1) 0 = 0) ||
        decide (q.2 = q.1.1.1.1.2 ∨ q.2 = q.1.1.1.2 ∨ q.2 = q.1.1.2) :=
    Primrec.or.comp (Primrec.eq.comp ((Primrec.list_getD 0).comp
        (Primrec.snd.comp Primrec.fst) (Primrec.succ.comp Primrec.snd)) (Primrec.const 0)).decide
      ((Primrec.eq.comp Primrec.snd (hu.comp h5)).or
        ((Primrec.eq.comp Primrec.snd (hv.comp h5)).or
          (Primrec.eq.comp Primrec.snd (Primrec.snd.comp h5)))).decide
  have hn : Primrec fun x => (d x).1 + 1 := Primrec.succ.comp (Primrec.fst.comp hd)
  exact primrec_anyBelow hn (primrec_anyBelow (hn.comp Primrec.fst)
    (primrec_anyBelow (hn.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.and.comp (primrec_isSide (hd.comp h3) hu hv Primrec.snd)
        (primrec_list_all (hks.comp h3)
          (primrec_allBelow (hn.comp (h3.comp Primrec.fst)) hbad.to₂).to₂)).to₂).to₂).to₂

/-- The marked pairs are primitive recursive. -/
theorem primrec_cutBoundaryPairs : Primrec₂ cutBoundaryPairs := by
  have hn : Primrec fun x : (ℕ × List (List ℕ)) × List ℕ => (cutList x.1 x.2).1 + 1 :=
    Primrec.succ.comp (Primrec.fst.comp (primrec_cutList.comp Primrec.fst Primrec.snd))
  have hF : Primrec fun q : ((ℕ × List (List ℕ)) × List ℕ) × (ℕ × ℕ) =>
      allFaces (cutCells q.1.1 q.1.2) :=
    primrec_allFaces.comp (primrec_cutCells.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst))
  exact (primrec_list_filter (Primrec.list_flatMap (Primrec.list_range.comp hn)
      (Primrec.list_map (Primrec.list_range.comp (hn.comp Primrec.fst))
        (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂)
    (primrec_inSomeSide (Primrec.fst.comp Primrec.fst)
      (Primrec.list_append.comp
        ((Primrec.list_getD []).comp hF (Primrec.nat_sub.comp
          (Primrec.fst.comp Primrec.snd) (Primrec.const 1)))
        ((Primrec.list_getD []).comp hF (Primrec.nat_sub.comp
          (Primrec.snd.comp Primrec.snd) (Primrec.const 1))))).to₂).to₂

variable {d : ℕ × List (List ℕ)}

/-- The keys are in one side when one side holds all labels that they use. -/
theorem inSomeSide_iff {keys : List (List ℕ)} :
    inSomeSide d keys = true ↔ ∃ a b e : Fin (d.1 + 1), isSide d a b e = true ∧
      ∀ key ∈ keys, ∀ i : Fin (d.1 + 1), key.getD (i + 1) 0 ≠ 0 → i = a ∨ i = b ∨ i = e := by
  simp only [inSomeSide, anyBelow_iff, allBelow_iff, Bool.and_eq_true, List.all_eq_true,
    Bool.or_eq_true, decide_eq_true_iff]
  constructor
  · rintro ⟨a, ha, b, hb, e, he, hs, h⟩
    refine ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨e, he⟩, hs, fun key hk i hi => ?_⟩
    simp only [Fin.ext_iff]
    exact (h key hk i i.isLt).resolve_left hi
  · rintro ⟨a, b, e, hs, h⟩
    refine ⟨a, a.isLt, b, b.isLt, e, e.isLt, hs, fun key hk i hi => or_iff_not_imp_left.2 fun hne =>
      ?_⟩
    simpa only [Fin.ext_iff] using h key hk ⟨i, hi⟩ hne

/-- A pair of labels is marked when the keys of both faces are in one side. -/
theorem mem_cutBoundaryPairs {l : List ℕ} {a b : ℕ} :
    (a, b) ∈ cutBoundaryPairs d l ↔ (a ≤ (cutList d l).1 ∧ b ≤ (cutList d l).1) ∧
      inSomeSide d ((allFaces (cutCells d l)).getD (a - 1) [] ++
        (allFaces (cutCells d l)).getD (b - 1) []) = true := by
  simp [cutBoundaryPairs, List.mem_flatMap, -List.getD_eq_getElem?_getD]

/-- The members of a flag shrink. -/
theorem faceKeys_range_antitone {cells : List (List (List ℕ × List ℕ))}
    {cell : List (List ℕ × List ℕ)} (g : ℕ → ℕ) {i j : ℕ} (hij : i ≤ j) {key : List ℕ}
    (h : key ∈ faceKeys cells cell ((List.range j).map g)) :
    key ∈ faceKeys cells cell ((List.range i).map g) := by
  simp only [faceKeys, List.mem_filter, List.any_eq_true, Bool.and_eq_true, List.all_eq_true,
    List.mem_map, List.mem_range, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at h ⊢
  obtain ⟨hk, c, hc, he, hall⟩ := h
  exact ⟨hk, c, hc, he, fun k hk => hall k (hk.trans_le hij)⟩

/-- A point is in the boundary when one side holds all labels with weight. -/
theorem mem_boundary_tetrahedraSpace_iff
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d)) (z : tetrahedraSpace d) :
    z ∈ TopManifold.boundary 3 (tetrahedraSpace d) ↔
      ∃ a b e : Fin (d.1 + 1), isSide d a b e = true ∧
        ∀ i, (z : Fin (d.1 + 1) → ℝ) i ≠ 0 → i = a ∨ i = b ∨ i = e := by
  have hstd : (z : Fin (d.1 + 1) → ℝ) ∈ stdSimplex ℝ (Fin (d.1 + 1)) := by
    obtain ⟨l, -, hz⟩ := mem_iUnion₂.1 z.2
    exact hz.1
  rw [← Subtype.val_injective.mem_set_image (a := z), image_boundary_eq_sideSpace hM,
    space_spanComplex, mem_iUnion₂]
  constructor
  · rintro ⟨u, hu, hzu⟩
    obtain ⟨a, b, e, hs, rfl⟩ := mem_boundaryTriangles_quadSets.1 (Finset.mem_coe.1 hu)
    refine ⟨a, b, e, hs, fun i hi => ?_⟩
    simpa using not_imp_comm.1 (hzu.2 i) hi
  · rintro ⟨a, b, e, hs, h⟩
    refine ⟨{a, b, e}, Finset.mem_coe.2 (mem_boundaryTriangles_quadSets.2 ⟨a, b, e, hs, rfl⟩),
      hstd, fun i hi => not_not.1 fun hne => hi ?_⟩
    simpa using h i hne

/-- With nonnegative weights, a chain point has weight on a coordinate exactly when a weighted
set has a point with weight there. -/
theorem chainPoint_apply_ne_zero_iff {A ι : Type*} [Fintype A] {f : A → Finset (ι → ℝ)}
    {x : A → ℝ} (hx : ∀ a, 0 ≤ x a) {i : ι} (hf : ∀ a, ∀ w ∈ f a, 0 ≤ w i) :
    chainPoint f x i ≠ 0 ↔ ∃ a, x a ≠ 0 ∧ ∃ w ∈ f a, w i ≠ 0 := by
  have hterm : ∀ a, ∀ w ∈ f a, 0 ≤ ((f a).card : ℝ)⁻¹ * w i := fun a w hw =>
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (hf a w hw)
  have hc : ∀ a, centreOf (f a) i = ∑ w ∈ f a, ((f a).card : ℝ)⁻¹ * w i := fun a => by
    simp [centreOf, Finset.sum_apply]
  have hnn : ∀ a, 0 ≤ centreOf (f a) i := fun a => by
    rw [hc]
    exact Finset.sum_nonneg (hterm a)
  simp only [chainPoint, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Ne, Finset.sum_eq_zero_iff_of_nonneg fun a _ => mul_nonneg (hx a) (hnn a), not_forall]
  simp only [Finset.mem_univ, true_implies, mul_eq_zero, not_or]
  refine exists_congr fun a => and_congr_right fun _ => ?_
  rw [hc, Finset.sum_eq_zero_iff_of_nonneg (hterm a), not_forall]
  refine exists_congr fun w => ?_
  rw [Classical.not_imp, mul_eq_zero, inv_eq_zero, Nat.cast_eq_zero, Finset.card_eq_zero]
  exact and_congr_right fun hw => by simp [Finset.ne_empty_of_mem hw]

/-- A weighted label names a listed face. -/
theorem getD_mem_allFaces {cells : List (List (List ℕ × List ℕ))}
    {x : Fin ((chainList cells).1 + 1) → ℝ} (hx : x ∈ tetrahedraSpace (chainList cells))
    {a : Fin ((chainList cells).1 + 1)} (ha : x a ≠ 0) :
    (a : ℕ) ≠ 0 ∧ (allFaces cells).getD ((a : ℕ) - 1) [] ∈ allFaces cells := by
  obtain ⟨l, hl', hpl⟩ := mem_iUnion₂.1 hx
  have hal : (a : ℕ) ∈ l := by
    by_contra hn
    exact ha (hpl.2 a fun hf => hn (Finset.mem_filter.1 hf).2)
  obtain ⟨F, hF, rfl⟩ := List.mem_map.1 hl'
  obtain ⟨C, hC, hCa⟩ := List.mem_map.1 hal
  have hC' : C ∈ allFaces cells := mem_allFaces.2 ⟨F, hF, hC⟩
  rw [← hCa, Nat.add_sub_cancel, List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 hC'),
    List.getElem_idxOf]
  exact ⟨Nat.succ_ne_zero _, hC'⟩

/-- The keys of a cut list are points with positive totals. -/
theorem headI_pos_of_mem_allKeys {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    {y : Fin (tetraList d).length × Fin 10 → ℕ} {key : List ℕ}
    (hkey : key ∈ allKeys (cutCells d (coordinateList y))) : 0 < key.headI := by
  obtain ⟨cell, hm, hc'⟩ := List.mem_flatMap.1 hkey
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hc'
  obtain ⟨t, ht, hm⟩ := List.mem_flatMap.1 hm
  obtain ⟨pl, hpl, rfl⟩ := List.mem_map.1 hm
  obtain ⟨-, hpl⟩ := List.mem_filter.1 hpl
  rw [allBelow_iff] at hpl
  let pos : Position y ⟨t, List.mem_range.1 ht⟩ := fun k => ⟨pl.getD k 0, Nat.lt_succ_of_le (by
    rw [← coordAt_coordinateList y ⟨t, List.mem_range.1 ht⟩ (k.castLE (by norm_num))]
    exact of_decide_eq_true (hpl k k.isLt))⟩
  obtain ⟨f, D, hD, e⟩ := (IsLabelledNumbers.isListedCell hV pos fun k => rfl).2 c hc
  obtain ⟨D', hD', ⟨hpos, -⟩, -⟩ := reduceKey_spec (num := (List.range (d.1 + 1)).map f) hD
  rw [e, hD']
  exact hpos

/-- Weights of total one on at most two labels are on one pair of labels. -/
theorem exists_pair_of_card_le_two {N : ℕ} {x : Fin N → ℝ} (hsum : ∑ i, x i = 1)
    (hcard : (Finset.univ.filter fun i => x i ≠ 0).card ≤ 2) :
    ∃ u v, x u ≠ 0 ∧ x v ≠ 0 ∧ ∀ i, x i ≠ 0 → i = u ∨ i = v := by
  classical
  obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
  by_cases hone : ∃ v, v ≠ u ∧ x v ≠ 0
  · obtain ⟨v, hne, hv⟩ := hone
    refine ⟨u, v, hu, hv, fun w hw => ?_⟩
    by_contra hcon
    push Not at hcon
    have h3 : ({u, v, w} : Finset _).card = 3 :=
      Finset.card_eq_three.2 ⟨u, v, w, hne.symm, hcon.1.symm, hcon.2.symm, rfl⟩
    have := Finset.card_le_card (show ({u, v, w} : Finset _) ⊆
        Finset.univ.filter fun i => x i ≠ 0 by simp [Finset.insert_subset_iff, hu, hv, hw])
    omega
  · push Not at hone
    exact ⟨u, u, hu, hu, fun w hw => .inl (by_contra fun hne => hw (hone w hne))⟩

/-- One weighted label names a face that has the keys of all weighted faces. -/
theorem exists_label_of_largest_face {cells : List (List (List ℕ × List ℕ))}
    {x : Fin ((chainList cells).1 + 1) → ℝ} (hx : x ∈ tetrahedraSpace (chainList cells)) :
    ∃ u, x u ≠ 0 ∧ ∀ a, x a ≠ 0 → ∀ key ∈ (allFaces cells).getD ((a : ℕ) - 1) [],
      key ∈ (allFaces cells).getD ((u : ℕ) - 1) [] := by
  classical
  obtain ⟨m, hm, hpm⟩ := mem_iUnion₂.1 hx
  obtain ⟨F, hF, rfl⟩ := List.mem_map.1 hm
  obtain ⟨cell, -, c, -, π, -, rfl⟩ := mem_allFlags.1 hF
  let g : ℕ → List ℕ := fun i =>
    ((List.range i).map fun k => π.getD k 0).map fun k => c.2.getD k 0
  have hidx : ∀ a, x a ≠ 0 →
      ∃ i, (allFaces cells).getD ((a : ℕ) - 1) [] = faceKeys cells cell (g i) := by
    intro a ha
    obtain ⟨C, hC, hCa⟩ := List.mem_map.1
      (Finset.mem_filter.1 (by_contra fun hn => ha (hpm.2 a hn))).2
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hC
    refine ⟨i, ?_⟩
    have hC' := mem_allFaces.2 ⟨_, hF, hC⟩
    rw [← hCa, Nat.add_sub_cancel, List.getD_eq_getElem _ _ (List.idxOf_lt_length_iff.2 hC'),
      List.getElem_idxOf]
  choose! ix hix using hidx
  obtain ⟨u₀, -, hu₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hpm.1.2.trans_ne one_ne_zero)
  obtain ⟨u, hu, hmin⟩ := (Finset.univ.filter fun a => x a ≠ 0).exists_min_image ix
    ⟨u₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hu₀⟩⟩
  refine ⟨u, (Finset.mem_filter.1 hu).2, fun a ha key hk => ?_⟩
  rw [hix a ha] at hk
  rw [hix u (Finset.mem_filter.1 hu).2]
  simp only [g, List.map_map] at hk ⊢
  exact faceKeys_range_antitone _ (hmin a (Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩)) hk

/-- **The part of the cut list in the old boundary is marked by the pairs.** -/
theorem exists_homeomorph_cutBoundaryPairs
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
    {y : Fin (tetraList d).length × Fin 10 → ℕ} (hy : IsLabelledNumbers V y)
    (hsub : cutComplement V y ⊆ tetrahedraSpace d) :
    ∃ h : tetrahedraSpace (cutList d (coordinateList y)) ≃ₜ ↥(cutComplement V y),
      (∀ p : tetrahedraSpace (cutList d (coordinateList y)),
        (p : Fin ((cutList d (coordinateList y)).1 + 1) → ℝ) ∈
            avoidedLines _ (cutBoundaryPairs d (coordinateList y)) ↔
          (⟨h p, hsub (h p).2⟩ : tetrahedraSpace d) ∈ TopManifold.boundary 3 (tetrahedraSpace d) ∧
            (Finset.univ.filter fun a : Fin ((cutList d (coordinateList y)).1 + 1) =>
              (p : Fin ((cutList d (coordinateList y)).1 + 1) → ℝ) a ≠ 0).card ≤ 2) ∧
      (∀ p q : tetrahedraSpace (cutList d (coordinateList y)),
        support (q : Fin ((cutList d (coordinateList y)).1 + 1) → ℝ) ⊆
          support (p : Fin ((cutList d (coordinateList y)).1 + 1) → ℝ) →
        (⟨h p, hsub (h p).2⟩ : tetrahedraSpace d) ∈ TopManifold.boundary 3 (tetrahedraSpace d) →
        (⟨h q, hsub (h q).2⟩ : tetrahedraSpace d) ∈ TopManifold.boundary 3 (tetrahedraSpace d)) ∧
      ∀ p : tetrahedraSpace (cutList d (coordinateList y)),
        (∀ a b : Fin ((cutList d (coordinateList y)).1 + 1),
          (p : Fin ((cutList d (coordinateList y)).1 + 1) → ℝ) a ≠ 0 →
          (p : Fin ((cutList d (coordinateList y)).1 + 1) → ℝ) b ≠ 0 →
            ((a : ℕ), (b : ℕ)) ∈ cutBoundaryPairs d (coordinateList y)) →
        (⟨h p, hsub (h p).2⟩ : tetrahedraSpace d) ∈ TopManifold.boundary 3 (tetrahedraSpace d) := by
  classical
  unfold cutList
  have hl := IsLabelledNumbers.isCellListing (x := y) hV
  obtain ⟨φ, hφ⟩ := hl.exists_homeomorph hy.isCellFamily
  have hfaces : ∀ C ∈ allFaces (cutCells d (coordinateList y)), ∀ key ∈ C,
      key ∈ allKeys (cutCells d (coordinateList y)) := by
    intro C hC key hkey
    obtain ⟨F, hF, hCF⟩ := mem_allFaces.1 hC
    obtain ⟨cell, -, c, -, π, -, rfl⟩ := mem_allFlags.1 hF
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hCF
    exact (List.mem_filter.1 hkey).1
  -- the keys of the faces with weight
  let face : Fin ((chainList (cutCells d (coordinateList y))).1 + 1) → List (List ℕ) := fun a =>
    (allFaces (cutCells d (coordinateList y))).getD ((a : ℕ) - 1) []
  have hval : ∀ (p : tetrahedraSpace (chainList (cutCells d (coordinateList y))))
      (i : Fin (d.1 + 1)),
      ((φ p : Fin (d.1 + 1) → ℝ) i ≠ 0 ↔ ∃ a, (p : Fin _ → ℝ) a ≠ 0 ∧ ∃ key ∈ face a,
        key.getD (i + 1) 0 ≠ 0) := by
    intro p i
    have hnn : ∀ a, 0 ≤ (p : Fin ((chainList (cutCells d (coordinateList y))).1 + 1) → ℝ) a := by
      obtain ⟨l, -, hpl⟩ := mem_iUnion₂.1 p.2
      exact hpl.1.1
    rw [hφ, chainPoint_apply_ne_zero_iff hnn fun a w hw => ?_]
    · refine exists_congr fun a => and_congr_right fun ha => ?_
      obtain ⟨ha0, hmem⟩ := getD_mem_allFaces p.2 ha
      rw [IsCellListing.labelFace, if_neg ha0, Finset.exists_mem_image]
      simp only [List.mem_toFinset]
      refine exists_congr fun key => and_congr_right fun hk => ?_
      have := headI_pos_of_mem_allKeys hV (hfaces _ hmem key hk)
      simp [keyPoint, this.ne', -List.getD_eq_getElem?_getD]
    · simp only [IsCellListing.labelFace] at hw
      split_ifs at hw
      · simp at hw
      · obtain ⟨key, -, rfl⟩ := Finset.mem_image.1 hw
        exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  refine ⟨φ.trans (Homeomorph.setCongr IsLabelledNumbers.iUnion_cell), ?_⟩
  have hbd : ∀ p : tetrahedraSpace (chainList (cutCells d (coordinateList y))),
      ((⟨φ.trans (Homeomorph.setCongr IsLabelledNumbers.iUnion_cell) p,
          hsub (φ.trans (Homeomorph.setCongr IsLabelledNumbers.iUnion_cell) p).2⟩ :
          tetrahedraSpace d) ∈
            TopManifold.boundary 3 (tetrahedraSpace d) ↔
        ∃ a b e : Fin (d.1 + 1), isSide d a b e = true ∧
          ∀ l, (p : Fin _ → ℝ) l ≠ 0 → ∀ key ∈ face l, ∀ i : Fin (d.1 + 1),
            key.getD (i + 1) 0 ≠ 0 → i = a ∨ i = b ∨ i = e) := by
    intro p
    rw [mem_boundary_tetrahedraSpace_iff hM]
    refine exists_congr fun a => exists_congr fun b => exists_congr fun e =>
      and_congr_right fun _ => ?_
    change (∀ i, (φ p : Fin (d.1 + 1) → ℝ) i ≠ 0 → _) ↔ _
    simp only [hval]
    exact ⟨fun h l hl key hk i hi => h i ⟨l, hl, key, hk, hi⟩,
      fun h i ⟨l, hl, key, hk, hi⟩ => h l hl key hk i hi⟩
  refine ⟨fun p => ?_, fun p q hpq h => ?_, fun p h => ?_⟩
  · rw [hbd]
    constructor
    · rintro ⟨⟨u, v⟩, hm, hsupp⟩
      obtain ⟨⟨hu', hv'⟩, hside⟩ := mem_cutBoundaryPairs.1 hm
      obtain ⟨a, b, e', hs, hkeys⟩ := inSomeSide_iff.1 hside
      refine ⟨⟨a, b, e', hs, fun l hl key hk => hkeys key (List.mem_append.2 ?_)⟩, ?_⟩
      · rcases hsupp l hl with (h : (l : ℕ) = u) | (h : (l : ℕ) = v)
        · exact .inl (h ▸ hk)
        · exact .inr (h ▸ hk)
      · refine (Finset.card_le_card (t := {⟨u, Nat.lt_succ_of_le hu'⟩, ⟨v, Nat.lt_succ_of_le hv'⟩})
          fun l hl => ?_).trans Finset.card_le_two
        simpa [Fin.ext_iff] using hsupp l (Finset.mem_filter.1 hl).2
    · rintro ⟨⟨a, b, e, hs, h⟩, hcard⟩
      obtain ⟨_, -, hpl⟩ := mem_iUnion₂.1 p.2
      obtain ⟨u, v, hu, hv, huv⟩ := exists_pair_of_card_le_two hpl.1.2 hcard
      refine ⟨((u : ℕ), (v : ℕ)), List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨u, List.mem_range.2 u.isLt,
        List.mem_map_of_mem (List.mem_range.2 v.isLt)⟩, inSomeSide_iff.2 ⟨a, b, e, hs, ?_⟩⟩,
        fun i hi => (huv i hi).imp (congrArg Fin.val) (congrArg Fin.val)⟩
      intro key hk
      rcases List.mem_append.1 hk with hk | hk
      exacts [h u hu key hk, h v hv key hk]
  · rw [hbd] at h ⊢
    obtain ⟨a, b, e, hs, h⟩ := h
    exact ⟨a, b, e, hs, fun l hl => h l (hpq hl)⟩
  · rw [hbd]
    obtain ⟨u, hu, htop⟩ := exists_label_of_largest_face p.2
    obtain ⟨a, b, e, hs, hkeys⟩ := inSomeSide_iff.1 (mem_cutBoundaryPairs.1 (h u u hu hu)).2
    exact ⟨a, b, e, hs, fun l hl key hk => hkeys key (List.mem_append_left _ (htop l hl key hk))⟩

end NormalSurfaces.Haken.Hierarchy
