/-
Octagons become squares in the subdivision.
-/
import Canon.Lemmas.NormalSurface.Gluing.CellCounts
import Canon.Lemmas.NormalSurface.Gluing.MinimalSphere
import Canon.Lemmas.NormalSurfaces.Crushing.SignedEdges
import Canon.Lemmas.NormalSurfaces.OctagonSubdivision.EndPairs

/-!
# The coordinates in an octagon subdivision

An octagon that meets the edge between the corners `π 0` and `π 1` of the tetrahedron `t₀` twice
becomes, after the subdivision, a square in each tetrahedron round the segment between the two
new points and a triangle at each of the corners `a`, `b` in the two tetrahedra at `ab`, likewise
for `c`, `d`.  Triangles are copied.  These coordinates solve the matching equations of the
subdivision, have no octagon, keep the Euler characteristic and miss a corner of each vertex if
the old ones do.  Signs of the gluing go over to the subdivision.

## Main results

* `NormalSurfaces.octagonCoordinates`: the coordinates.
* `NormalSurfaces.solvesAll_octagonCoordinates`, `NormalSurfaces.isCompatible_octagonCoordinates`,
  `NormalSurfaces.octagonCount_octagonCoordinates`,
  `NormalSurfaces.hasEulerCharacteristic_octagonCoordinates`,
  `NormalSurfaces.exists_corner_octagonCoordinates`: their properties.
* `NormalSurfaces.hasSigns_octagonSubdivision`: the signs.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces

open Equiv TetrahedralGluing NormalSurface

variable {n : ℕ} (g : TetrahedralGluing (Fin n)) (t₀ : Fin n) (π : Perm (Fin 4))

/-- The octagon that meets the edge between `π 0` and `π 1` twice. -/
def octagonType : Fin 10 :=
  ⟨6 + ((π 0).val ^^^ (π 1).val), by revert π; decide⟩

/-- Every octagon type has a naming of the corners. -/
theorem exists_octagonType_eq : ∀ {k : Fin 10}, 7 ≤ k.val → ∃ π : Perm (Fin 4),
    octagonType π = k := by
  decide +kernel

/-- The four triangles and the octagon of the cut tetrahedron. -/
def cutType (c : Fin 5) : Fin 10 :=
  if h : c.val < 4 then (π ⟨c, h⟩).castLE (by norm_num) else octagonType π

/-- The same five types when no corner is renamed. -/
def plainType : Fin 5 → Fin 10 :=
  ![0, 1, 2, 3, 7]

/-- The five types are different. -/
theorem cutType_injective : Function.Injective (cutType π) := by
  revert π
  decide +kernel

/-- Renaming the corners renames the types. -/
theorem arcNumber_cutType : ∀ (π : Perm (Fin 4)) (c : Fin 5) (i b : Fin 4),
    arcNumber (cutType π c) (π i) (π b) = arcNumber (plainType c) i b := by
  decide +kernel

/-- What each of the eight gets of the five numbers, for each type of piece. -/
def octagonTerms : Fin 8 → Fin 10 → Finset (Fin 5) :=
  ![![{0, 4}, {1, 4}, {2}, ∅, ∅, ∅, ∅, ∅, ∅, ∅],
    ![{0, 4}, {1, 4}, ∅, {3}, ∅, ∅, ∅, ∅, ∅, ∅],
    ![{0}, ∅, {2, 4}, {3, 4}, ∅, ∅, ∅, ∅, ∅, ∅],
    ![∅, {1}, {2, 4}, {3, 4}, ∅, ∅, ∅, ∅, ∅, ∅],
    ![{0}, ∅, {2}, ∅, ∅, ∅, {4}, ∅, ∅, ∅],
    ![{0}, ∅, ∅, {3}, ∅, {4}, ∅, ∅, ∅, ∅],
    ![∅, {1}, {2}, ∅, ∅, {4}, ∅, ∅, ∅, ∅],
    ![∅, {1}, ∅, {3}, ∅, ∅, {4}, ∅, ∅, ∅]]

/-- The coordinates on the subdivision. -/
def octagonCoordinates (x : Fin n × Fin 10 → ℕ) (p : Fin (n + 7) × Fin 10) : ℕ :=
  match (octagonIndex t₀).symm p.1 with
  | .inl t => x (t.1, p.2)
  | .inr k => ∑ c ∈ octagonTerms k p.2, x (t₀, cutType π c)

/-- The arcs in a face of one of the eight, as a combination of the five numbers. -/
def cellCoef (k : Fin 8) (a b : Fin 4) (c : Fin 5) : ℕ :=
  ∑ m, if c ∈ octagonTerms k m then arcNumber m a b else 0

variable {t₀ π}
variable {x : Fin n × Fin 10 → ℕ}

/-- A sum of combinations of five numbers is the combination of the sums. -/
theorem sum_combination {A : Type*} [Fintype A] (G : A → Fin 5 → ℕ) (u : Fin 5 → ℕ) :
    ∑ a, ∑ c, G a c * u c = ∑ c, (∑ a, G a c) * u c := by
  simp only [Finset.sum_mul]
  exact Finset.sum_comm

/-- The value inside the eight. -/
theorem octagonCoordinates_octagonCellIndex (k : Fin 8) (m : Fin 10) :
    octagonCoordinates t₀ π x (octagonCellIndex t₀ k, m) =
      ∑ c ∈ octagonTerms k m, x (t₀, cutType π c) := by
  have h : (octagonIndex t₀).symm (octagonCellIndex t₀ k) = .inr k :=
    (octagonIndex t₀).symm_apply_apply (.inr k)
  simp [octagonCoordinates, h]

/-- The value off the eight. -/
theorem octagonCoordinates_castAdd {t : Fin n} (h : t ≠ t₀) (m : Fin 10) :
    octagonCoordinates t₀ π x (Fin.castAdd 7 t, m) = x (t, m) := by
  have h' : (octagonIndex t₀).symm (Fin.castAdd 7 t) = .inl ⟨t, h⟩ :=
    (octagonIndex t₀).symm_apply_apply (.inl ⟨t, h⟩)
  simp [octagonCoordinates, h']

/-- The arcs inside the eight. -/
theorem arcSum_octagonCellIndex (k : Fin 8) (a b : Fin 4) :
    arcSum (octagonCoordinates t₀ π x) (octagonCellIndex t₀ k, a) b =
      ∑ c, cellCoef k a b c * x (t₀, cutType π c) := by
  have h : ∀ m, arcNumber m a b * ∑ c ∈ octagonTerms k m, x (t₀, cutType π c) =
      ∑ c, (if c ∈ octagonTerms k m then arcNumber m a b else 0) * x (t₀, cutType π c) := fun m =>
          by
    simp [ite_mul, Finset.mul_sum, Finset.sum_ite_mem]
  simp only [arcSum, octagonCoordinates_octagonCellIndex, h]
  exact sum_combination _ _

/-- The arcs off the eight. -/
theorem arcSum_castAdd {t : Fin n} (h : t ≠ t₀) (a b : Fin 4) :
    arcSum (octagonCoordinates t₀ π x) (Fin.castAdd 7 t, a) b = arcSum x (t, a) b := by
  simp [arcSum, octagonCoordinates_castAdd h]

/-- Sums over the types in the cut tetrahedron run over five of them. -/
theorem sum_cutType (hx : ∀ m : Fin 10, 4 ≤ m.val → m ≠ octagonType π → x (t₀, m) = 0)
    (G : Fin 10 → ℕ) : ∑ m, G m * x (t₀, m) = ∑ c, G (cutType π c) * x (t₀, cutType π c) := by
  refine (Fintype.sum_of_injective _ (cutType_injective π) _ _ (fun m hm => ?_)
    fun c => rfl).symm
  have h4 : 4 ≤ m.val := by
    by_contra h
    push Not at h
    have := π⁻¹ ⟨m, h⟩ |>.isLt
    refine hm ⟨(π⁻¹ ⟨m, h⟩).castLE (by norm_num), ?_⟩
    simp [cutType]
  have h7 : m ≠ octagonType π := fun e => hm ⟨4, by simp [cutType, e]⟩
  simp [hx m h4 h7]

/-- The arcs in a face of the cut tetrahedron. -/
theorem arcSum_cut (hx : ∀ m : Fin 10, 4 ≤ m.val → m ≠ octagonType π → x (t₀, m) = 0)
    (i b : Fin 4) :
    arcSum x (t₀, π i) (π b) = ∑ c, arcNumber (plainType c) i b * x (t₀, cutType π c) := by
  rw [arcSum, sum_cutType hx fun m => arcNumber m (π i) (π b)]
  simp [arcNumber_cutType]

/-- The tetrahedron at a port has the arcs of the cut one. -/
theorem cellCoef_octagonPortCell : ∀ (i b : Fin 4) (c : Fin 5),
    cellCoef (octagonPortCell i) i b c = arcNumber (plainType c) i b := by
  decide +kernel

/-- A face that comes from the gluing has its arcs. -/
theorem arcSum_octagonFace (hx : ∀ m : Fin 10, 4 ≤ m.val → m ≠ octagonType π → x (t₀, m) = 0)
    (f : Fin n × Fin 4) (b : Fin 4) :
    arcSum (octagonCoordinates t₀ π x) (octagonFace t₀ π f) (octagonFrame t₀ π f.1 b) =
      arcSum x f b := by
  by_cases h : f.1 = t₀
  · obtain ⟨t, a⟩ := f
    obtain ⟨i, rfl⟩ := π.surjective a
    obtain ⟨b, rfl⟩ := π.surjective b
    subst h
    simp [octagonFace, octagonFrame, arcSum_octagonCellIndex, arcSum_cut hx,
      cellCoef_octagonPortCell]
  · simp [octagonFace, octagonFrame, h, arcSum_castAdd]

/-- Across an inner face the arcs agree. -/
theorem cellCoef_swap : ∀ {k j : Fin 8} {a a' : Fin 4}, octagonNeighbour k a = some (j, a') →
    ∀ b c, cellCoef k a b c = cellCoef j a' (swap a a' b) c := by
  decide +kernel

/-- **The coordinates solve the matching equations of the subdivision.** -/
theorem solvesAll_octagonCoordinates
    (hx : ∀ m : Fin 10, 4 ≤ m.val → m ≠ octagonType π → x (t₀, m) = 0)
    (hs : SolvesAll g.matchingEquations x) :
    SolvesAll (octagonSubdivision g t₀ π).matchingEquations (octagonCoordinates t₀ π x) := by
  rw [solvesAll_matchingEquations_iff] at hs ⊢
  intro F b
  rcases exists_octagonFace_eq t₀ π F with ⟨f, rfl⟩ | ⟨k, hk, hsome⟩
  · obtain ⟨b, rfl⟩ := (octagonFrame t₀ π f.1).surjective b
    obtain ⟨h1, h2⟩ := octagonSubdivision_outer g t₀ π f
    rw [h1, h2]
    simp [arcSum_octagonFace hx, hs f b]
  · obtain ⟨s, a⟩ := F
    obtain ⟨⟨j, a'⟩, hn⟩ := Option.isSome_iff_exists.1 hsome
    simp only at hk hn
    subst hk
    obtain ⟨h1, h2⟩ := octagonSubdivision_inner g t₀ π hn
    rw [h1, h2, arcSum_octagonCellIndex, arcSum_octagonCellIndex]
    simp [cellCoef_swap hn b]

/-- At most one type of square or octagon is in each of the eight. -/
theorem octagonTerms_middle : ∀ (k : Fin 8) (m l : Fin 10), 4 ≤ m.val → 4 ≤ l.val → m ≠ l →
    octagonTerms k m = ∅ ∨ octagonTerms k l = ∅ := by
  decide +kernel

/-- The coordinates are compatible. -/
theorem isCompatible_octagonCoordinates (hc : IsCompatible x) :
    IsCompatible (octagonCoordinates t₀ π x) := by
  intro s m l hm hl hne
  obtain ⟨⟨t, ht⟩ | k, rfl⟩ := (octagonIndex t₀).surjective s
  · simpa [octagonIndex, octagonCoordinates_castAdd ht] using hc t m l hm hl hne
  · rcases octagonTerms_middle k m l hm hl hne with h | h <;>
      simp [octagonIndex, octagonCoordinates_octagonCellIndex, h]

/-- The eight have no octagon. -/
theorem octagonTerms_octagon : ∀ (k : Fin 8) (m : Fin 10), 7 ≤ m.val → octagonTerms k m = ∅ := by
  decide +kernel

/-- The coordinates have no octagon. -/
theorem octagonCount_octagonCoordinates
    (ho : ∀ t, t ≠ t₀ → ∀ m : Fin 10, 7 ≤ m.val → x (t, m) = 0) :
    octagonCount (octagonCoordinates t₀ π x) = 0 := by
  have h : ∀ (s : Fin (n + 7)) (m : Fin 10), 7 ≤ m.val →
      octagonCoordinates t₀ π x (s, m) = 0 := fun s m hm => by
    obtain ⟨⟨t, ht⟩ | k, rfl⟩ := (octagonIndex t₀).surjective s
    · simpa [octagonIndex, octagonCoordinates_castAdd ht] using ho t ht m hm
    · simp [octagonIndex, octagonCoordinates_octagonCellIndex, octagonTerms_octagon k m hm]
  simp [octagonCount, h _ 7 (by decide), h _ 8 (by decide), h _ 9 (by decide)]

/-- Sums over the subdivision and over the gluing. -/
theorem sum_octagonIndex {M : Type*} [AddCommMonoid M] {F : Fin (n + 7) → M} {G : Fin n → M}
    (h : ∀ t, t ≠ t₀ → F (Fin.castAdd 7 t) = G t) :
    ∑ s, F s + G t₀ = ∑ t, G t + ∑ k, F (octagonCellIndex t₀ k) := by
  rw [← Equiv.sum_comp (octagonIndex t₀) F, Fintype.sum_sum_type,
    Fintype.sum_eq_add_sum_subtype_ne G t₀]
  simp only [octagonIndex, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr]
  rw [Fintype.sum_congr _ _ fun t : {t // t ≠ t₀} => h t.1 t.2]
  abel

/-- The points on an edge of the eight, as a combination of the five numbers. -/
def cellEdgeCoef (k : Fin 8) (i j : Fin 4) (c : Fin 5) : ℕ :=
  cellCoef k (thirdCorner i j) i c + cellCoef k (thirdCorner i j) j c

/-- Edges with old names carry the points of the cut tetrahedron. -/
theorem cellEdgeCoef_octagonSlot : ∀ (i j : Fin 4) (c : Fin 5), i ≠ j →
    cellEdgeCoef (octagonSlot (i.castLE (by norm_num)) (j.castLE (by norm_num))).1
      (octagonSlot (i.castLE (by norm_num)) (j.castLE (by norm_num))).2.1
      (octagonSlot (i.castLE (by norm_num)) (j.castLE (by norm_num))).2.2 c =
    arcNumber (plainType c) (thirdCorner i j) i + arcNumber (plainType c) (thirdCorner i j) j := by
  decide +kernel

/-- The points on an edge of the eight. -/
theorem edgeCount_octagonCellIndex (k : Fin 8) {i j : Fin 4} (h : i ≠ j) :
    edgeCount (octagonCoordinates t₀ π x) ⟨(octagonCellIndex t₀ k, i, j), h⟩ =
      ∑ c, cellEdgeCoef k i j c * x (t₀, cutType π c) := by
  simp [edgeCount, arcSum_octagonCellIndex, cellEdgeCoef, add_mul, Finset.sum_add_distrib]

/-- The points on the new edges, counted in both directions. -/
theorem sum_newEdge : ∀ c, (∑ p : NewEdge, cellEdgeCoef (octagonSlot p.1.1 p.1.2).1
    (octagonSlot p.1.1 p.1.2).2.1 (octagonSlot p.1.1 p.1.2).2.2 c) =
      ![4, 4, 4, 4, 10] c := by
  decide +kernel

/-- The points on all edges of the subdivision. -/
theorem coordinateWeight_octagonCoordinates
    (hx : ∀ m : Fin 10, 4 ≤ m.val → m ≠ octagonType π → x (t₀, m) = 0)
    (hs : SolvesAll g.matchingEquations x) :
    (octagonSubdivision g t₀ π).coordinateWeight (octagonCoordinates t₀ π x) =
      g.coordinateWeight x + ∑ c, ![2, 2, 2, 2, 5] c * x (t₀, cutType π c) := by
  have hs' := (solvesAll_matchingEquations_iff _ _).1 (solvesAll_octagonCoordinates g hx hs)
  let := Fintype.ofFinite g.EdgeClass
  let := Fintype.ofFinite (octagonSubdivision g t₀ π).EdgeClass
  unfold coordinateWeight
  rw [← Equiv.sum_comp (octagonEdgeEquiv g t₀ π), Fintype.sum_sum_type]
  have hold : ∀ C : g.EdgeClass, edgeCount (octagonCoordinates t₀ π x)
      ((octagonSubdivision g t₀ π).exists_edgeClass (octagonEdgeEquiv g t₀ π (.inl C))).choose =
        edgeCount x (g.exists_edgeClass C).choose := fun C => by
    generalize ho : (g.exists_edgeClass C).choose = o
    obtain ⟨⟨t, i, j⟩, hij⟩ := o
    have hC := (g.exists_edgeClass C).choose_spec
    rw [ho] at hC
    by_cases ht : t = t₀
    · subst ht
      obtain ⟨i, rfl⟩ := π.surjective i
      obtain ⟨j, rfl⟩ := π.surjective j
      have hij' : i ≠ j := fun e => hij (congrArg π e)
      have hsl := octagonSlot_ne (u := i.castLE (by norm_num : 4 ≤ 6))
        (v := j.castLE (by norm_num)) fun e => hij' (Fin.castLE_injective _ e)
      refine Eq.trans ((octagonSubdivision g t π).edgeCount_eq_of_edgeClass_eq hs'
        (o' := ⟨(octagonCellIndex t
            (octagonSlot (i.castLE (by norm_num)) (j.castLE (by norm_num))).1,
          (octagonSlot (i.castLE (by norm_num)) (j.castLE (by norm_num))).2), hsl⟩) ?_) ?_
      · rw [((octagonSubdivision g t π).exists_edgeClass _).choose_spec, ← hC]
        exact Subtype.ext (by
          simp [octagonEdgeEquiv, octagonEdge, edgeClass, octagonLift_endPair, liftPair,
            nameClass])
      · refine (edgeCount_octagonCellIndex (π := π) (x := x) _ hsl).trans ?_
        rw [edgeCount_eq x _ (c := π (thirdCorner i j))
            (π.injective.ne (thirdCorner_ne i j).1) (π.injective.ne (thirdCorner_ne i j).2),
          arcSum_cut hx, arcSum_cut hx, ← Finset.sum_add_distrib]
        simp [cellEdgeCoef_octagonSlot i j _ hij', add_mul]
    · refine Eq.trans ((octagonSubdivision g t₀ π).edgeCount_eq_of_edgeClass_eq hs'
        (o' := ⟨(Fin.castAdd 7 t, i, j), hij⟩) ?_) ?_
      · rw [((octagonSubdivision g t₀ π).exists_edgeClass _).choose_spec, ← hC]
        exact Subtype.ext (by
          simp [octagonEdgeEquiv, octagonEdge, edgeClass, octagonLift_endPair, liftPair, ht])
      · simp [edgeCount, arcSum_castAdd ht]
  have hnew : ∀ p : NewEdge, edgeCount (octagonCoordinates t₀ π x)
      ((octagonSubdivision g t₀ π).exists_edgeClass (octagonEdgeEquiv g t₀ π (.inr p))).choose =
        ∑ c, cellEdgeCoef (octagonSlot p.1.1 p.1.2).1 (octagonSlot p.1.1 p.1.2).2.1
          (octagonSlot p.1.1 p.1.2).2.2 c * x (t₀, cutType π c) := fun p => by
    refine Eq.trans ((octagonSubdivision g t₀ π).edgeCount_eq_of_edgeClass_eq hs'
      (o' := ⟨(octagonCellIndex t₀ (octagonSlot p.1.1 p.1.2).1, (octagonSlot p.1.1 p.1.2).2),
        octagonSlot_ne p.2.2⟩) ?_) (edgeCount_octagonCellIndex _ _)
    exact ((octagonSubdivision g t₀ π).exists_edgeClass _).choose_spec
  simp only [hold, hnew]
  rw [sum_combination fun (p : NewEdge) c => cellEdgeCoef (octagonSlot p.1.1 p.1.2).1
    (octagonSlot p.1.1 p.1.2).2.1 (octagonSlot p.1.1 p.1.2).2.2 c]
  simp only [sum_newEdge, Fin.sum_univ_five]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  omega

/-- The arcs in all faces of the eight and in those of the cut tetrahedron. -/
theorem sum_cellCoef : ∀ c, (∑ k, ∑ a, ∑ b, cellCoef k a b c) = ![15, 15, 15, 15, 40] c ∧
    (∑ i, ∑ b, arcNumber (plainType c) i b) = ![3, 3, 3, 3, 8] c ∧
      (∑ k, ∑ m, if c ∈ octagonTerms k m then 1 else 0) = ![5, 5, 5, 5, 12] c := by
  decide +kernel

/-- **The Euler characteristic is kept.** -/
theorem hasEulerCharacteristic_octagonCoordinates
    (hx : ∀ m : Fin 10, 4 ≤ m.val → m ≠ octagonType π → x (t₀, m) = 0)
    (hs : SolvesAll g.matchingEquations x) {χ : ℤ} (hχ : g.HasEulerCharacteristic x χ) :
    (octagonSubdivision g t₀ π).HasEulerCharacteristic (octagonCoordinates t₀ π x) χ := by
  unfold HasEulerCharacteristic eulerTwice at hχ ⊢
  have hw := coordinateWeight_octagonCoordinates g hx hs
  have hA := sum_octagonIndex (t₀ := t₀)
    (F := fun s => ∑ a, ∑ b, arcSum (octagonCoordinates t₀ π x) (s, a) b)
    (G := fun t => ∑ a, ∑ b, arcSum x (t, a) b) fun t ht => by simp [arcSum_castAdd ht]
  have hP := sum_octagonIndex (t₀ := t₀) (F := fun s => ∑ m, octagonCoordinates t₀ π x (s, m))
    (G := fun t => ∑ m, x (t, m)) fun t ht => by simp [octagonCoordinates_castAdd ht]
  have hA8 : (∑ k, ∑ a, ∑ b,
      arcSum (octagonCoordinates t₀ π x) (octagonCellIndex t₀ k, a) b) =
        ∑ c, (![15, 15, 15, 15, 40] c : ℕ) * x (t₀, cutType π c) := by
    simp only [arcSum_octagonCellIndex, sum_combination, (sum_cellCoef _).1]
  have hA0 : (∑ a, ∑ b, arcSum x (t₀, a) b) =
      ∑ c, (![3, 3, 3, 3, 8] c : ℕ) * x (t₀, cutType π c) := by
    rw [← Equiv.sum_comp π, Fintype.sum_congr _ _ fun i => (Equiv.sum_comp π _).symm]
    simp only [arcSum_cut hx, sum_combination, (sum_cellCoef _).2.1]
  have hP8 : (∑ k, ∑ m, octagonCoordinates t₀ π x (octagonCellIndex t₀ k, m)) =
      ∑ c, (![5, 5, 5, 5, 12] c : ℕ) * x (t₀, cutType π c) := by
    have h : ∀ k m, ∑ c ∈ octagonTerms k m, x (t₀, cutType π c) =
        ∑ c, (if c ∈ octagonTerms k m then 1 else 0) * x (t₀, cutType π c) := fun k m => by
      simp [ite_mul, Finset.sum_ite_mem]
    simp only [octagonCoordinates_octagonCellIndex, h, sum_combination, (sum_cellCoef _).2.2]
  have hP0 : (∑ m, x (t₀, m)) = ∑ c, x (t₀, cutType π c) := by
    simpa using sum_cutType hx fun _ => 1
  simp only [hA8, hA0, hP8, hP0, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hA hP hw
  rw [hw]
  simp only [Fintype.sum_prod_type, ← Nat.cast_sum] at hχ ⊢
  omega

/-- Triangles at new points are absent, and each old corner is somewhere copied. -/
theorem octagonTerms_triangle :
    (∀ k i, 4 ≤ (octagonName k i).val → octagonTerms k (i.castLE (by norm_num)) = ∅) ∧
      ∀ i : Fin 4, ∃ k p, octagonName k p = i.castLE (by norm_num) ∧
        octagonTerms k (p.castLE (by norm_num)) = {i.castLE (by norm_num)} := by
  decide +kernel

/-- **If the old coordinates miss a corner of each vertex, so do the new ones.** -/
theorem exists_corner_octagonCoordinates
    (hlink : ∀ c : Fin n × Fin 4, ∃ d : Fin n × Fin 4,
      g.endPair (d.1, d.2, d.2) = g.endPair (c.1, c.2, c.2) ∧
        x (d.1, d.2.castLE (by norm_num)) = 0) (c : Fin (n + 7) × Fin 4) :
    ∃ d : Fin (n + 7) × Fin 4,
      (octagonSubdivision g t₀ π).endPair (d.1, d.2, d.2) =
        (octagonSubdivision g t₀ π).endPair (c.1, c.2, c.2) ∧
        octagonCoordinates t₀ π x (d.1, d.2.castLE (by norm_num)) = 0 := by
  obtain ⟨s, i⟩ := c
  have key : ∀ (t : Fin n) (a : Fin 4), ∃ d : Fin (n + 7) × Fin 4,
      (octagonSubdivision g t₀ π).endPair (d.1, d.2, d.2) =
        octagonLift g t₀ π (g.endPair (t, a, a)) ∧
        octagonCoordinates t₀ π x (d.1, d.2.castLE (by norm_num)) = 0 := fun t a => by
    obtain ⟨⟨u, b⟩, hd, hd0⟩ := hlink (t, a)
    rw [← hd, octagonLift_endPair]
    by_cases hu : u = t₀
    · subst hu
      obtain ⟨b, rfl⟩ := π.surjective b
      obtain ⟨k, p, hp, hterm⟩ := octagonTerms_triangle.2 b
      refine ⟨(octagonCellIndex u k, p), ?_, ?_⟩
      · simp [endPair_octagonCellIndex, liftPair, hp]
      · simpa [octagonCoordinates_octagonCellIndex, hterm, cutType] using hd0
    · exact ⟨(Fin.castAdd 7 u, b), by simp [liftPair, hu],
        by simpa [octagonCoordinates_castAdd hu] using hd0⟩
  obtain ⟨⟨t, ht⟩ | k, rfl⟩ := (octagonIndex t₀).surjective s
  · simpa [octagonLift_endPair, liftPair, ht, octagonIndex] using key t i
  by_cases hnew : 4 ≤ (octagonName k i).val
  · exact ⟨(octagonCellIndex t₀ k, i), by simp [octagonIndex],
      by simp [octagonCoordinates_octagonCellIndex, octagonTerms_triangle.1 k i hnew]⟩
  push Not at hnew
  obtain ⟨d, hd, hd0⟩ := key t₀ (π ⟨_, hnew⟩)
  refine ⟨d, ?_, hd0⟩
  rw [hd, show octagonIndex t₀ (.inr k) = octagonCellIndex t₀ k from rfl, endPair_octagonCellIndex]
  simp [octagonLift_endPair, liftPair]

/-- Inner maps are odd. -/
theorem sign_octagonNeighbour : ∀ {k j : Fin 8} {a b : Fin 4},
    octagonNeighbour k a = some (j, b) → a ≠ b := by
  decide +kernel

/-- **The subdivision of a gluing with signs has signs.** -/
theorem hasSigns_octagonSubdivision (hs : HasSigns g) :
    HasSigns (octagonSubdivision g t₀ π) := by
  obtain ⟨μ, hμ⟩ := hs
  let ν : Fin n → ZMod 2 := fun t =>
    μ t + if Perm.sign (octagonFrame t₀ π t) = 1 then 0 else 1
  refine ⟨fun s => ν (((octagonIndex t₀).symm s).elim Subtype.val fun _ => t₀), fun F => ?_⟩
  have hidx : ∀ f, ((octagonIndex t₀).symm (octagonFace t₀ π f).1).elim Subtype.val
      (fun _ => t₀) = f.1 := fun f => by
    by_cases h : f.1 = t₀
    · rw [show (octagonFace t₀ π f).1 = octagonIndex t₀ (.inr (octagonPortCell (π⁻¹ f.2))) by
        simp [octagonFace, h, octagonIndex]]
      simp [h]
    · rw [show (octagonFace t₀ π f).1 = octagonIndex t₀ (.inl ⟨f.1, h⟩) by
        simp [octagonFace, h, octagonIndex]]
      simp
  rcases exists_octagonFace_eq t₀ π F with ⟨f, rfl⟩ | ⟨k, hk, hsome⟩
  · obtain ⟨h1, h2⟩ := octagonSubdivision_outer g t₀ π f
    simp only [h1, h2, hidx, ν, hμ f, map_mul, Perm.sign_inv]
    rcases Int.units_eq_one_or (Perm.sign (octagonFrame t₀ π (g.partner f).1)) with ha | ha <;>
      rcases Int.units_eq_one_or (Perm.sign (octagonFrame t₀ π f.1)) with hb | hb <;>
      rcases Int.units_eq_one_or (Perm.sign (g.vertexMap f)) with hc | hc <;>
      simp [ha, hb, hc, add_assoc, show (1 : ZMod 2) + 1 = 0 by decide]
  · obtain ⟨s, a⟩ := F
    obtain ⟨⟨j, b⟩, hn⟩ := Option.isSome_iff_exists.1 hsome
    simp only at hk hn
    subst hk
    obtain ⟨h1, h2⟩ := octagonSubdivision_inner g t₀ π hn
    have hcell : ∀ i, (octagonIndex t₀).symm (octagonCellIndex t₀ i) = .inr i := fun i =>
      (octagonIndex t₀).symm_apply_apply (.inr i)
    simp [h1, h2, hcell, sign_octagonNeighbour hn]

end NormalSurfaces
