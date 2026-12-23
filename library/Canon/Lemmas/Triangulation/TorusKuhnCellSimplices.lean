/-
The lifted cells of the triangulated three-torus and its simplices.
-/
import Canon.Lemmas.EulerStructure.TorusKuhnCanonical
import Canon.Lemmas.Triangulation.TorusKuhnCellVertices
import Canon.Triangulation.Simplex

/-!
# The lifted cells as simplices of the triangulated three-torus

The vertices below the points of a lifted cell form a simplex of `TorusKuhn.triangulation 3`, and
every simplex is obtained from exactly one lifted cell.  For barycentric coordinates at these
vertices the lifted cell gives a point of `ℝ³` over the point of the torus.

## Main results

* `TorusKuhn.LiftedCell.exists_equiv_simplex`: the cells are the simplices.
* `TorusKuhn.LiftedCell.proj_liftPoint`: the lifted point lies over the point of the simplex.
-/

open AbstractSimplicialComplex Manifold.FlatTorus

namespace TorusKuhn.LiftedCell

/-- The vertices of the torus below the points of a lifted cell. -/
def vertices (c : List ℕ) : Finset (Fin (3 ^ 3)) :=
  (c.map fun v => Fin.ofNat (3 ^ 3) (vertexCode v)).toFinset

/-- The point of a lifted cell above a vertex. -/
def pointOver (c : List ℕ) (k : Fin (3 ^ 3)) : ℕ :=
  (c.find? fun v => vertexCode v = k).getD 0

/-- The lowest vertex of the cube of a lifted cell. -/
def base (c : List ℕ) (j : Fin 3) : Fin 3 := Fin.ofNat 3 (coord (c.headD 0) (4 ^ (j : ℕ)))

/-- The coordinates in which a vertex of a lifted cell is above the first point. -/
def upperSet (c : List ℕ) (k : Fin (3 ^ 3)) : Finset (Fin 3) :=
  Finset.univ.filter fun j : Fin 3 =>
    coord (pointOver c k) (4 ^ (j : ℕ)) ≠ coord (c.headD 0) (4 ^ (j : ℕ))

set_option synthInstance.maxSize 2000 in
set_option maxRecDepth 100000 in
/-- The vertices of a lifted cell are those of a chain of sets in the cube of its first point,
and the points above them are given by these sets. -/
theorem cubeVertex_upperSet : ∀ n < 4, ∀ c ∈ cells n, ∀ k ∈ vertices c,
    cubeVertex (base c) (upperSet c k) = k ∧
    (∀ j : Fin 3, coord (pointOver c k) (4 ^ (j : ℕ)) =
      coord (c.headD 0) (4 ^ (j : ℕ)) + if j ∈ upperSet c k then 1 else 0) ∧
    ∀ l ∈ vertices c, upperSet c k ⊆ upperSet c l ∨ upperSet c l ⊆ upperSet c k := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- The lifted cells are as many as the simplices. -/
theorem sum_length_cells : ∑ n : Fin 4, (cells n).length =
    Fintype.card ((Fin 3 → Fin 3) × BasedChain 3) := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- A lifted cell of dimension `n` lies over `n + 1` vertices and has `n + 1` points. -/
theorem card_vertices : ∀ n < 4, ∀ c ∈ cells n, (vertices c).card = n + 1 ∧ c.length = n + 1 := by
  decide +kernel

/-- The vertices below a lifted cell form a simplex. -/
theorem vertices_mem_faces {n : ℕ} (hn : n < 4) {c : List ℕ} (hc : c ∈ cells n) :
    vertices c ∈ (complex 3).faces := by
  refine ⟨Finset.card_pos.1 (by rw [(card_vertices n hn c hc).1]; exact Nat.succ_pos n), base c,
    fun k hk => ⟨upperSet c k, ((cubeVertex_upperSet n hn c hc k hk).1).symm⟩, fun S T hS hT => ?_⟩
  have eS := cubeVertex_injective _ (cubeVertex_upperSet n hn c hc _ hS).1
  have eT := cubeVertex_injective _ (cubeVertex_upperSet n hn c hc _ hT).1
  have h := (cubeVertex_upperSet n hn c hc _ hS).2.2 _ hT
  rwa [eS, eT] at h

/-- A code of a vertex is less than `27`. -/
theorem vertexCode_lt (v : ℕ) : vertexCode v < 3 ^ 3 := by
  unfold vertexCode
  omega

/-- Different lifted cells of one dimension lie over different sets of vertices. -/
theorem nodup_vertices {n : ℕ} (hn : n < 4) : ((cells n).map vertices).Nodup := by
  refine List.Nodup.of_map (fun S : Finset (Fin (3 ^ 3)) => ∑ k ∈ S, 2 ^ (k : ℕ)) ?_
  rw [List.map_map]
  have h : ∀ c ∈ cells n,
      ∑ k ∈ vertices c, 2 ^ (k : ℕ) = (c.map fun v => 2 ^ vertexCode v).sum := by
    intro c hc
    obtain ⟨h1, h2⟩ := card_vertices n hn c hc
    have hnd : (c.map fun v => Fin.ofNat (3 ^ 3) (vertexCode v)).Nodup :=
      Multiset.toFinset_card_eq_card_iff_nodup.1 (h1.trans ((List.length_map _).trans h2).symm)
    rw [vertices, List.sum_toFinset _ hnd, List.map_map]
    congr 1
    refine List.map_congr_left fun v _ => ?_
    show 2 ^ (vertexCode v % 3 ^ 3) = _
    rw [Nat.mod_eq_of_lt (vertexCode_lt v)]
  exact List.map_congr_left h ▸ nodup_vertexMask n hn

/-- The simplex below a lifted cell. -/
theorem exists_cell_of_simplex {n : ℕ} (s : (triangulation 3).Simplex n) :
    n < 4 ∧ ∃ c ∈ cells n, vertices c = s.1 := by
  classical
  let F := {s // s ∈ (complex 3).faces}
  have : Fintype F := Fintype.ofFinite _
  let f : (Σ m : Fin 4, Fin (cells m).length) → F := fun p =>
    ⟨vertices (cells p.1)[p.2], vertices_mem_faces p.1.2 (List.getElem_mem p.2.2)⟩
  have hf' : ∀ (m : Fin 4) (i : Fin (cells m).length),
      (vertices (cells m)[i]).card = (m : ℕ) + 1 := fun m i =>
    (card_vertices m m.2 _ (List.getElem_mem i.2)).1
  have hf : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).2 ⟨fun p q h => ?_, ?_⟩
    · have h0 : vertices (cells p.1)[p.2] = vertices (cells q.1)[q.2] := congrArg Subtype.val h
      obtain ⟨m, i⟩ := p
      obtain ⟨m', i'⟩ := q
      have h1 : (m : ℕ) + 1 = m' + 1 :=
        (hf' m i).symm.trans ((congrArg Finset.card h0).trans (hf' m' i'))
      obtain rfl : m = m' := Fin.ext (Nat.succ_injective h1)
      have h' : ((cells m).map vertices)[(i : ℕ)]'(by simp) =
          ((cells m).map vertices)[(i' : ℕ)]'(by simp) := by
        rw [List.getElem_map, List.getElem_map]
        exact h0
      exact congrArg (Sigma.mk m) (Fin.ext ((nodup_vertices m.2).getElem_inj_iff.1 h'))
    · rw [Fintype.card_sigma]
      simp only [Fintype.card_fin]
      rw [sum_length_cells]
      exact (Fintype.card_congr (Equiv.ofBijective _ (bijective_image_cubeVertex 3)))
  obtain ⟨⟨m, i⟩, hm⟩ := hf.2 ⟨s.1, s.2.1⟩
  have hs : vertices (cells m)[i] = s.1 := congrArg Subtype.val hm
  have hcard : (m : ℕ) + 1 = n + 1 :=
    (hf' m i).symm.trans ((congrArg Finset.card hs).trans s.2.2)
  obtain rfl : (m : ℕ) = n := Nat.succ_injective hcard
  exact ⟨m.2, _, List.getElem_mem i.2, hs⟩

/-- The simplices of the triangulated three-torus have dimension at most `3`. -/
theorem lt_four_of_simplex {n : ℕ} (s : (triangulation 3).Simplex n) : n < 4 :=
  (exists_cell_of_simplex s).1

/-- **The lifted cells of dimension `n` are the simplices of dimension `n`.** -/
theorem exists_equiv_simplex (n : ℕ) :
    ∃ e : Fin (cells n).length ≃ (triangulation 3).Simplex n,
      ∀ i, (e i).1 = vertices (cells n)[i] := by
  by_cases hn : n < 4
  swap
  · have : IsEmpty (Fin (cells n).length) := by
      rw [cells_eq_nil (not_lt.1 hn)]
      exact Fin.isEmpty
    have : IsEmpty ((triangulation 3).Simplex n) := ⟨fun s => hn (lt_four_of_simplex s)⟩
    exact ⟨Equiv.equivOfIsEmpty _ _, isEmptyElim⟩
  let f : Fin (cells n).length → (triangulation 3).Simplex n := fun i =>
    ⟨vertices (cells n)[i], vertices_mem_faces hn (List.getElem_mem i.2),
      (card_vertices n hn _ (List.getElem_mem i.2)).1⟩
  refine ⟨Equiv.ofBijective f ⟨fun i j h => ?_, fun s => ?_⟩, fun i => rfl⟩
  · have h0 : vertices (cells n)[i] = vertices (cells n)[j] := congrArg Subtype.val h
    have h' : ((cells n).map vertices)[(i : ℕ)]'(by simp) =
        ((cells n).map vertices)[(j : ℕ)]'(by simp) := by
      rw [List.getElem_map, List.getElem_map]
      exact h0
    exact Fin.ext ((nodup_vertices hn).getElem_inj_iff.1 h')
  · obtain ⟨-, c, hc, hcs⟩ := exists_cell_of_simplex s
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    exact ⟨⟨i, hi⟩, Subtype.ext hcs⟩

/-- The point of `ℝ³` with the given barycentric coordinates in a lifted cell. -/
noncomputable def liftPoint (c : List ℕ) : (Fin (3 ^ 3) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun y := WithLp.toLp 2 fun j =>
    (∑ k ∈ vertices c, y k * coord (pointOver c k) (4 ^ (j : ℕ))) / 3
  map_add' y z := by
    ext j
    simp [add_mul, Finset.sum_add_distrib, add_div]
  map_smul' a y := by
    ext j
    simp [mul_assoc, ← Finset.mul_sum, mul_div_assoc]

/-- The value of the lifted point. -/
theorem liftPoint_apply (c : List ℕ) (y : Fin (3 ^ 3) → ℝ) (j : Fin 3) :
    liftPoint c y j = (∑ k ∈ vertices c, y k * coord (pointOver c k) (4 ^ (j : ℕ))) / 3 := rfl

/-- Coordinates at the vertices of a lifted cell are coordinates in its cube. -/
theorem isCubePoint {n : ℕ} (hn : n < 4) {c : List ℕ} (hc : c ∈ cells n)
    {y : Fin (3 ^ 3) → ℝ} (hy : ∀ k, k ∉ vertices c → y k = 0) : IsCubePoint (base c) y := by
  refine ⟨fun k hk => ⟨upperSet c k,
    ((cubeVertex_upperSet n hn c hc k (by_contra fun h => hk (hy k h))).1).symm⟩,
    fun S T hS hT => ?_⟩
  have hS' : cubeVertex (base c) S ∈ vertices c := by_contra fun h => hS (hy _ h)
  have hT' : cubeVertex (base c) T ∈ vertices c := by_contra fun h => hT (hy _ h)
  have eS := cubeVertex_injective _ (cubeVertex_upperSet n hn c hc _ hS').1
  have eT := cubeVertex_injective _ (cubeVertex_upperSet n hn c hc _ hT').1
  have h := (cubeVertex_upperSet n hn c hc _ hS').2.2 _ hT'
  rwa [eS, eT] at h

/-- **The lifted point lies over the point of the simplex.** -/
theorem proj_liftPoint {n : ℕ} (hn : n < 4) {c : List ℕ} (hc : c ∈ cells n)
    (y : (complex 3).stdRealization) (hy : ∀ k, k ∉ vertices c → y.1 k = 0) :
    proj (liftPoint c y.1) = toTorus y := by
  rw [toTorus_eq y (isCubePoint hn hc hy), proj_eq_proj_iff]
  intro j
  have hmod : (base c j : ℕ) = coord (c.headD 0) (4 ^ (j : ℕ)) % 3 := rfl
  refine ⟨-((coord (c.headD 0) (4 ^ (j : ℕ)) / 3 : ℕ) : ℤ), ?_⟩
  have hsum : ∑ k ∈ vertices c, y.1 k = 1 := by
    rw [Finset.sum_subset (Finset.subset_univ _) fun k _ hk => hy k hk]
    exact ((complex 3).realization_subset_stdSimplex y.2).2
  have hw : weight y.1 j (base c j + 1) =
      ∑ k ∈ vertices c, if j ∈ upperSet c k then y.1 k else 0 := by
    unfold weight
    rw [← Finset.sum_subset (Finset.subset_univ (vertices c))
      fun k _ hk => by simp [hy k hk]]
    refine Finset.sum_congr rfl fun k hk => ?_
    conv_lhs => enter [1]; rw [← (cubeVertex_upperSet n hn c hc k hk).1, level_cubeVertex]
    by_cases hj : j ∈ upperSet c k
    · simp [hj]
    · simp [hj, (fin_three_add_one_ne (base c j)).symm]
  have hnum : ∑ k ∈ vertices c, y.1 k * (coord (pointOver c k) (4 ^ (j : ℕ)) : ℝ) =
      (coord (c.headD 0) (4 ^ (j : ℕ)) : ℝ) + weight y.1 j (base c j + 1) := by
    rw [hw, ← mul_one (coord (c.headD 0) (4 ^ (j : ℕ)) : ℝ), ← hsum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [(cubeVertex_upperSet n hn c hc k hk).2.1 j]
    split_ifs <;> push_cast <;> ring
  rw [liftPoint_apply, cubeAffine_apply, hnum, hmod]
  have hd := Nat.mod_add_div (coord (c.headD 0) (4 ^ (j : ℕ))) 3
  have hd' : ((coord (c.headD 0) (4 ^ (j : ℕ)) % 3 : ℕ) : ℝ) +
      3 * ((coord (c.headD 0) (4 ^ (j : ℕ)) / 3 : ℕ) : ℝ) =
        (coord (c.headD 0) (4 ^ (j : ℕ)) : ℝ) := by
    exact_mod_cast congrArg (fun m : ℕ => (m : ℝ)) hd
  rw [Int.cast_neg, Int.cast_natCast]
  linarith

end TorusKuhn.LiftedCell
