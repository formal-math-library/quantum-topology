/-
The retriangulation of a cut complex, with its size.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.CollapseSheets
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.CutList

/-!
# The size of a cut retriangulation

A complex of `t` tetrahedra is cut along flat discs of weight at most `w`.  The chains of faces of
the cells list the cut complex with at most `1400 t (w + 1) ^ 7` tetrahedra.  The homeomorphism
onto the cut space is the restriction of a linear map, it takes each new tetrahedron into an old
one, and the part over each face of the old complex is a subcomplex.  The map that closes the
bands takes two points to one only if they are apart.

## Main results

* `LowDimensionalTopology.Tower.exists_chainList_retriangulation`: the same for the list of chains.
* `LowDimensionalTopology.Tower.exists_cut_retriangulation`.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A list made of boundedly many short pieces is short. -/
theorem length_flatMap_le {α β : Type*} (f : α → List β) (B : ℕ) (L : List α)
    (h : ∀ a ∈ L, (f a).length ≤ B) : (L.flatMap f).length ≤ L.length * B := by
  rw [List.length_flatMap]
  refine (List.sum_le_card_nsmul _ B fun z hz => ?_).trans (by simp)
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
  exact h a ha

/-- The number of lists in a box. -/
theorem length_boxList (N B : ℕ) : (boxList N B).length = (B + 1) ^ N := by
  induction N with
  | zero => simp [boxList]
  | succ N ih =>
    rw [boxList, iterate_succ_apply', ← boxList, List.length_flatMap, pow_succ']
    simp [ih]

/-- No more tetrahedra are kept than are listed. -/
theorem length_tetraList_le (c : ℕ × List (List ℕ)) : (tetraList c).length ≤ c.2.length := by
  have h : ∀ L : List (List ℕ), (L.foldr insertNew []).length ≤ L.length := fun L => by
    induction L with
    | nil => simp
    | cons a L ih =>
      simp only [List.foldr_cons, insertNew]
      cases decide ((L.foldr insertNew []).idxOf a < (L.foldr insertNew []).length) <;>
        simp only [cond_true, cond_false, List.length_cons] <;> omega
  exact (h _).trans (by simp)

/-- The number of different faces. -/
theorem length_allFaces_le (cells : List (List (List ℕ × List ℕ))) :
    (allFaces cells).length ≤ (allFlags cells).length * 4 := by
  refine ((nodup_foldr_addFace _).subperm fun C hC => mem_foldr_addFace.1 hC).length_le.trans ?_
  rw [← List.flatMap_id]
  refine length_flatMap_le id 4 _ fun F hF => ?_
  obtain ⟨cell, -, c, -, π, -, rfl⟩ := mem_allFlags.1 hF
  simp [flagFaces]

/-- A cell has boundedly many corners. -/
theorem length_cellCorners_le (ts : List (List ℕ)) (n : ℕ) (l : List ℕ) (t : ℕ) (p : List ℕ) :
    (cellCorners ts n l t p).length ≤ 228 := by
  have h₁ : (vertexCorners l t p).length ≤ 4 := by
    rw [vertexCorners, List.length_map]
    exact (List.length_filter_le _ _).trans_eq List.length_range
  have h₂ : (edgeCorners l t p).length ≤ 14 * (4 * 4) := by
    refine (length_flatMap_le _ (4 * 4) _ fun i _ => ?_).trans
      (Nat.mul_le_mul_right _ ((List.length_filter_le _ _).trans_eq List.length_range))
    refine (length_flatMap_le _ 4 _ fun a _ => ?_).trans_eq (by rw [List.length_range])
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans_eq List.length_range
  rw [cellCorners, List.length_map, List.length_append]
  omega

variable {d : ℕ × List (List ℕ)} {x : Fin (tetraList d).length × Fin 10 → ℕ}

/-- The number of flags of the cut complex. -/
theorem length_allFlags_cutCells_le {w : ℕ} (hw : ∀ t, ∑ k : Fin 10, x (t, k) ≤ w) :
    (allFlags (cutCells d (coordinateList x))).length ≤
      1368 * ((tetraList d).length * (w + 1) ^ 7) := by
  have hcells : (cutCells d (coordinateList x)).length ≤ (tetraList d).length * (w + 1) ^ 7 := by
    refine (length_flatMap_le _ ((w + 1) ^ 7) _ fun t ht => ?_).trans_eq
      (by rw [List.length_range])
    rw [List.length_map]
    refine (List.length_filter_le _ _).trans ?_
    rw [length_boxList]
    refine Nat.pow_le_pow_left (Nat.succ_le_succ (le_trans (le_of_eq ?_)
      ((Finset.sum_le_sum_of_subset (Finset.subset_univ (Finset.univ.map
        (Fin.castLEEmb (by norm_num : 7 ≤ 10))))).trans (hw ⟨t, List.mem_range.1 ht⟩)))) 7
    rw [sumBelow_eq_univ, Finset.sum_map]
    exact Finset.sum_congr rfl fun k _ =>
      coordAt_coordinateList x ⟨t, List.mem_range.1 ht⟩ (k.castLE (by norm_num))
  refine (length_flatMap_le _ (228 * 6) _ fun cell hcell => ?_).trans ?_
  · obtain ⟨t, -, hcell⟩ := List.mem_flatMap.1 hcell
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hcell
    refine (length_flatMap_le _ 6 _ fun c _ => ?_).trans
      (Nat.mul_le_mul_right _ (length_cellCorners_le _ _ _ _ _))
    simp [sideOrders]
  · rw [mul_comm 1368]
    exact Nat.mul_le_mul_right _ hcells

/-- The list of the chains of faces of the cut cells. -/
abbrev cutChains (d : ℕ × List (List ℕ)) (x : Fin (tetraList d).length × Fin 10 → ℕ) :
    ℕ × List (List ℕ) :=
  chainList (cutCells d (coordinateList x))

variable {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
  (hV : ∀ (t : Fin (tetraList d).length) (b : Fin 4), cornerLabel (tetraList d) t b = V t b)
include hV

/-- The centres of the faces of a listed flag lie in one old tetrahedron. -/
theorem exists_tetrahedron_of_flag {F : List (List (List ℕ))}
    (hF : F ∈ allFlags (cutCells d (coordinateList x))) :
    ∃ t, ∀ C ∈ F, centreOf (C.toFinset.image (keyPoint (d.1 + 1))) ∈
      placeMap V t '' stdSimplex ℝ (Fin 4) := by
  classical
  obtain ⟨⟨t, p⟩, j, S, hS, -, hlen, himg⟩ :=
    (IsLabelledNumbers.isCellListing hV).exists_flag hF
  refine ⟨t, fun C hC => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hC
  rw [← List.getD_eq_getElem _ [] hi, himg ⟨i, hlen ▸ hi⟩]
  have hne := IsFaceOf.nonempty (T := positionSides (x := x)) (v := positionPoint)
    (e := fun p => placeMap V p.1) ⟨S ⟨i, hlen ▸ hi⟩, ⟨j, (hS _).1⟩, rfl⟩
  refine ((convex_stdSimplex ℝ (Fin 4)).linear_image (placeMap V t)).sum_mem
    (fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _)) ?_ fun z hz => ?_
  · rw [Finset.sum_const, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Finset.card_pos.2 hne).ne')]
  · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨_, mem_stdSimplex_of_mem_cutBody (cutPoint_mem_cutBody k), rfl⟩

/-- Every face of a cell has a label. -/
theorem exists_labelFace_eq (c : Σ t, Position x t) (C : Finset (Fin (d.1 + 1) → ℝ))
    (hC : IsFaceOf positionSides positionPoint (fun p => placeMap V p.1) c C) :
    ∃ a, IsCellListing.labelFace (cutCells d (coordinateList x)) (keyPoint (d.1 + 1)) a = C := by
  classical
  obtain ⟨S, ⟨j, hj⟩, rfl⟩ := hC
  have hl := IsLabelledNumbers.isCellListing (x := x) hV
  obtain ⟨F, hF, hmem⟩ :=
    hl.exists_flag_of_chain (j := j) (𝒮 := {S}) (by simpa using hj) (by simp)
  obtain ⟨D, hD, hDe⟩ := hmem S (Finset.mem_singleton_self _)
  have hDmem : D ∈ allFaces (cutCells d (coordinateList x)) := mem_allFaces.2 ⟨F, hF, hD⟩
  exact ⟨⟨_, Nat.succ_lt_succ (List.idxOf_lt_length_iff.2 hDmem)⟩,
    (IsCellListing.labelFace_idxOf hDmem _).trans hDe⟩

/-- **The retriangulation by chains.**  The chains of faces of the cells list the cut space; the
vertex of a face goes to its centre. -/
theorem exists_chainList_retriangulation (h : IsLabelledNumbers V x) {w : ℕ}
    (hw : ∀ t, ∑ k : Fin 10, x (t, k) ≤ w) :
    ∃ (φ : Manifold3.tetrahedraSpace (cutChains d x) ≃ₜ ↥(cutComplement V x))
      (L q : (Fin ((cutChains d x).1 + 1) → ℝ) →ₗ[ℝ] (Fin (d.1 + 1) → ℝ)),
      (∀ v, L (Pi.single v 1) = centreOf
        (IsCellListing.labelFace (cutCells d (coordinateList x)) (keyPoint (d.1 + 1)) v)) ∧
      Manifold3.IsTetrahedronList (cutChains d x) ∧
      (tetraList (cutChains d x)).length ≤ 1400 * ((tetraList d).length * (w + 1) ^ 7) ∧
      (cutChains d x).1 ≤ 5600 * ((tetraList d).length * (w + 1) ^ 7) ∧
      (∀ y, (φ y : Fin (d.1 + 1) → ℝ) = L y) ∧
      (∀ l ∈ (cutChains d x).2, ∃ t, ∀ v : Fin ((cutChains d x).1 + 1), (v : ℕ) ∈ l →
        L (Pi.single v 1) ∈ placeMap V t '' stdSimplex ℝ (Fin 4)) ∧
      (∀ (y : Manifold3.tetrahedraSpace (cutChains d x)) (S : Finset (Fin (d.1 + 1))),
        (∀ i ∉ S, (φ y : Fin (d.1 + 1) → ℝ) i = 0) ↔
          ∀ v, (y : Fin ((cutChains d x).1 + 1) → ℝ) v ≠ 0 → ∀ i ∉ S, L (Pi.single v 1) i = 0) ∧
      MapsTo q (Manifold3.tetrahedraSpace (cutChains d x))
        (⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4)) ∧
      SurjOn q (Manifold3.tetrahedraSpace (cutChains d x))
        (⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4)) ∧
      InjOn q (Manifold3.tetrahedraSpace (cutChains d x) \ q ⁻¹' placedBand V x {0}) ∧
      (∀ z ∈ placedBand V x {0},
        (Manifold3.tetrahedraSpace (cutChains d x) ∩ q ⁻¹' {z}).ncard = 2) ∧
      (∀ (y : Manifold3.tetrahedraSpace (cutChains d x)) i, q y i = 0 ↔ L y i = 0) ∧
      (∃ ε > 0, ∀ y ∈ Manifold3.tetrahedraSpace (cutChains d x),
        ∀ y' ∈ Manifold3.tetrahedraSpace (cutChains d x),
          q y = q y' → y ≠ y' → ε ≤ dist (L y) (L y')) ∧
      ∀ y : Manifold3.tetrahedraSpace (cutChains d x),
        (q y ∈ placedBand V x {0} ↔
          (φ y : Fin (d.1 + 1) → ℝ) ∈ placedBand V x {r | |r| ≤ 1 / 4}) ∧
        (q y ∈ placedBand V x {0} ↔
          ∀ v, (y : Fin ((cutChains d x).1 + 1) → ℝ) v ≠ 0 →
            q (Pi.single v 1) ∈ placedBand V x {0}) := by
  classical
  unfold cutChains
  set cells := cutCells d (coordinateList x) with hcells
  obtain ⟨ψ, hψ⟩ :=
    (IsLabelledNumbers.isCellListing (x := x) hV).exists_homeomorph h.isCellFamily
  set f := IsCellListing.labelFace cells (keyPoint (d.1 + 1)) with hf
  let L : (Fin ((chainList cells).1 + 1) → ℝ) →ₗ[ℝ] (Fin (d.1 + 1) → ℝ) :=
    ∑ a, (LinearMap.proj a).smulRight (centreOf (f a))
  have hL : ∀ y, chainPoint f y = L y := fun y => by simp [L, chainPoint]
  have hcorner : ∀ l ∈ (chainList cells).2, ∃ t, ∀ v : Fin ((chainList cells).1 + 1),
      (v : ℕ) ∈ l → L (Pi.single v 1) ∈ placeMap V t '' stdSimplex ℝ (Fin 4) := by
    intro l hl
    obtain ⟨F, hF, rfl⟩ := List.mem_map.1 hl
    obtain ⟨t, ht⟩ := exists_tetrahedron_of_flag hV hF
    refine ⟨t, fun v hv => ?_⟩
    obtain ⟨C, hC, hCv⟩ := List.mem_map.1 hv
    have hlab : f v = C.toFinset.image (keyPoint (d.1 + 1)) := by
      rw [← IsCellListing.labelFace_idxOf (mem_allFaces.2 ⟨F, hF, hC⟩) (hCv ▸ v.isLt), hf]
      exact congrArg _ (Fin.ext hCv.symm)
    rw [← hL]
    simpa [chainPoint, Pi.single_apply, hlab] using ht C hC
  have hflags := length_allFlags_cutCells_le (d := d) hw
  have hlist := IsLabelledNumbers.isCellListing (x := x) hV
  have hinj : Injective f := hlist.labelFace_spec.1
  have hfull : ∀ c C, IsFaceOf positionSides positionPoint
      (fun p : Σ t, Position x t => placeMap V p.1) c C → ∃ a, f a = C :=
    exists_labelFace_eq hV
  have hY : Manifold3.tetrahedraSpace (chainList cells) = cutWeights V x f :=
    hlist.tetrahedraSpace_chainList h.isCellFamily
  have hmem : ∀ y : Manifold3.tetrahedraSpace (chainList cells), y.1 ∈ cutWeights V x f :=
    fun y => hY.subset y.2
  refine ⟨ψ.trans (Homeomorph.setCongr IsLabelledNumbers.iUnion_cell), L, collapseMap h f,
    fun v => by rw [← hL]; simp [chainPoint, Pi.single_apply],
    IsLabelledNumbers.isTetrahedronList_cutList hV h, ?_, ?_,
    fun y => (hψ y).trans (hL y.1), hcorner, fun y S => ?_,
    fun y hy => collapseMap_mem h (hY.subset hy),
    (surjOn_collapseMap h hinj hfull).mono hY.superset subset_rfl,
    (injOn_collapseMap h hinj hfull).mono (Set.sdiff_subset_sdiff_left hY.subset),
    fun z hz => by rw [hY]; exact ncard_collapseMap_preimage h hinj hfull hz,
    fun y i => by rw [← hL]; exact collapseMap_eq_zero_iff h (hmem y) i,
    (exists_separation_collapseMap h hinj hfull).imp fun ε hε => ⟨hε.1, fun y hy y' hy' he hne =>
      hL y ▸ hL y' ▸ hε.2 y (hY.subset hy) y' (hY.subset hy') he hne⟩,
    fun y => ⟨?_, collapseMap_mem_disc_iff_forall h (hmem y)⟩⟩
  · refine (length_tetraList_le _).trans
      (le_trans ?_ (Nat.mul_le_mul_right _ (show 1368 ≤ 1400 by norm_num)))
    exact (List.length_map ..).trans_le hflags
  · refine le_trans ((length_allFaces_le cells).trans (Nat.mul_le_mul_right 4 hflags)) ?_
    omega
  · have hy : ((ψ.trans (Homeomorph.setCongr IsLabelledNumbers.iUnion_cell)) y :
        Fin (d.1 + 1) → ℝ) = L y.1 := (hψ y).trans (hL y.1)
    obtain ⟨l, hl, hy0, hys⟩ := mem_iUnion₂.1 y.2
    obtain ⟨t, ht⟩ := hcorner l hl
    have hnonneg : ∀ v i, 0 ≤ y.1 v * L (Pi.single v 1) i := fun v i => by
      by_cases hv : y.1 v = 0
      · simp [hv]
      · obtain ⟨z, hz, hzv⟩ := ht v (by
          by_contra hvl
          exact hv (hys v (by simp [hvl])))
        refine mul_nonneg (hy0.1 v) ?_
        rw [← hzv, placeMap]
        simp only [LinearMap.coe_sum, LinearMap.coe_smulRight, Finset.sum_apply,
          LinearMap.proj_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
          mul_zero]
        exact Finset.sum_nonneg fun b _ => by split_ifs <;> simp [hz.1 b]
    have hsum : ∀ i, L y.1 i = ∑ v, y.1 v * L (Pi.single v 1) i := fun i => by
      have hy1 : y.1 = ∑ v, y.1 v • Pi.single v (1 : ℝ) := funext fun j => by
        rw [Finset.sum_apply, Finset.sum_eq_single j] <;> simp +contextual
      conv_lhs => rw [hy1]
      rw [map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun v _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul]
    rw [hy]
    refine ⟨fun hS v hv i hi => ?_, fun hS i hi =>
      (hsum i).trans (Finset.sum_eq_zero fun v _ => ?_)⟩
    · have := (Finset.sum_eq_zero_iff_of_nonneg fun u _ => hnonneg u i).1
        ((hsum i).symm.trans (hS i hi)) v
        (Finset.mem_univ v)
      exact (mul_eq_zero.1 this).resolve_left hv
    · by_cases hv : y.1 v = 0
      · simp [hv]
      · rw [hS v hv i hi, mul_zero]
  · rw [collapseMap_mem_disc_iff h (hmem y)]
    exact iff_of_eq (congrArg (· ∈ placedBand V x _) (hψ y).symm)

/-- **The cut retriangulation.**  The space cut along flat discs of weight at most `w` is the
space of a complex of at most `1400 t (w + 1) ^ 7` tetrahedra by a linear map, which takes each
tetrahedron into an old one; the points over a face of the old complex form a subcomplex.  A
linear map `q` closes the bands. -/
theorem exists_cut_retriangulation (h : IsLabelledNumbers V x) {w : ℕ}
    (hw : ∀ t, ∑ k : Fin 10, x (t, k) ≤ w) :
    ∃ (d' : ℕ × List (List ℕ)) (φ : Manifold3.tetrahedraSpace d' ≃ₜ ↥(cutComplement V x))
      (L q : (Fin (d'.1 + 1) → ℝ) →ₗ[ℝ] (Fin (d.1 + 1) → ℝ)),
      Manifold3.IsTetrahedronList d' ∧
      (tetraList d').length ≤ 1400 * ((tetraList d).length * (w + 1) ^ 7) ∧
      d'.1 ≤ 5600 * ((tetraList d).length * (w + 1) ^ 7) ∧
      (∀ y, (φ y : Fin (d.1 + 1) → ℝ) = L y) ∧
      (∀ l ∈ d'.2, ∃ t, ∀ v : Fin (d'.1 + 1), (v : ℕ) ∈ l →
        L (Pi.single v 1) ∈ placeMap V t '' stdSimplex ℝ (Fin 4)) ∧
      (∀ (y : Manifold3.tetrahedraSpace d') (S : Finset (Fin (d.1 + 1))),
        (∀ i ∉ S, (φ y : Fin (d.1 + 1) → ℝ) i = 0) ↔
          ∀ v, (y : Fin (d'.1 + 1) → ℝ) v ≠ 0 → ∀ i ∉ S, L (Pi.single v 1) i = 0) ∧
      MapsTo q (Manifold3.tetrahedraSpace d') (⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4)) ∧
      SurjOn q (Manifold3.tetrahedraSpace d') (⋃ t, placeMap V t '' stdSimplex ℝ (Fin 4)) ∧
      InjOn q (Manifold3.tetrahedraSpace d' \ q ⁻¹' placedBand V x {0}) ∧
      (∀ z ∈ placedBand V x {0}, (Manifold3.tetrahedraSpace d' ∩ q ⁻¹' {z}).ncard = 2) ∧
      (∀ (y : Manifold3.tetrahedraSpace d') i, q y i = 0 ↔ L y i = 0) ∧
      (∃ ε > 0, ∀ y ∈ Manifold3.tetrahedraSpace d', ∀ y' ∈ Manifold3.tetrahedraSpace d',
        q y = q y' → y ≠ y' → ε ≤ dist (L y) (L y')) ∧
      ∀ y : Manifold3.tetrahedraSpace d',
        (q y ∈ placedBand V x {0} ↔
          (φ y : Fin (d.1 + 1) → ℝ) ∈ placedBand V x {r | |r| ≤ 1 / 4}) ∧
        (q y ∈ placedBand V x {0} ↔
          ∀ v, (y : Fin (d'.1 + 1) → ℝ) v ≠ 0 → q (Pi.single v 1) ∈ placedBand V x {0}) := by
  obtain ⟨φ, L, q, -, hdata⟩ := exists_chainList_retriangulation hV h hw
  exact ⟨cutChains d x, φ, L, q, hdata⟩

end LowDimensionalTopology.Tower
