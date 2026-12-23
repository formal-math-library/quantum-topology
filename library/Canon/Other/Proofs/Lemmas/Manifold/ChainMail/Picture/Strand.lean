import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.JoinShadow
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.Map

/-!
# The strands of the picture

At each side of a triangle three strands go along the route, at the three points of its end disc
where the middles of the sides go. A strand is a leg curve up to the arch and, on either side,
part of the arch of its pair; both curves are defined for any places `q` of `n` strands in the
disc. Each edge ring is made, tetrahedron by tetrahedron, of the image of
an arc of the model of the block.

## Main definitions

* `Canon.ChainMail.middleWeights`, `Canon.ChainMail.strandDisc`: the three points;
* `Canon.ChainMail.IsStrandPlacement`: places of any number of strands in the disc that serve
  for a bundle;
* `Canon.ChainMail.legStrand`, `Canon.ChainMail.archStrand`: the curves of a strand;
* `Canon.ChainMail.legInterval`: where a strand runs along its leg;
* `Canon.ChainMail.blockRing`, `Canon.ChainMail.ringArc`: the arcs of the edge rings;
* `Canon.ChainMail.blockArcEnds`, `Canon.ChainMail.blockArcEdge`: the six arcs of a block.

## Main results

* `Canon.ChainMail.strandDisc_props`: the places of the three points;
* `Canon.ChainMail.legStrand_eq_archStrand`: the two curves agree where both are defined;
* `Canon.ChainMail.pictureMap_image_edgeRing`: the picture of an edge ring.
-/

open Set

noncomputable section

namespace Canon.ChainMail

attribute [local instance high] instBEqOfDecidableEq

/-- The middle of the `m`-th side of a triangle at height `1/2`, in the order of a bundle of a
positive side: the sides `12`, `01`, `02`. -/
def middleWeights : Fin 3 → Fin 3 → ℝ :=
  ![![1 / 6, 5 / 12, 5 / 12], ![5 / 12, 5 / 12, 1 / 6], ![5 / 12, 1 / 6, 5 / 12]]

/-- The disc coordinates of the `m`-th strand of a bundle, from left to right. -/
def strandDisc (m : Fin 3) : ℝ × ℝ := faceDisc true (middleWeights m)

/-- The three points are from left to right, mirror symmetric, below the axis, and on the circle
of radius `1/16`. -/
theorem strandDisc_props :
    (strandDisc 1).1 = 0 ∧ (strandDisc 0).1 < 0 ∧ (strandDisc 2).1 = -(strandDisc 0).1 ∧
      (strandDisc 2).2 = (strandDisc 0).2 ∧ (∀ m, (strandDisc m).2 < 0) ∧
      ∀ m, (strandDisc m).1 ^ 2 + (strandDisc m).2 ^ 2 = (1 / 16) ^ 2 := by
  have hs : discShare 0 = 1 := by
    rw [discShare, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by norm_num)), sub_zero]
  have key : ∀ m, strandDisc m =
      let q := ![((-1 / 4 : ℝ), (1 / 6 : ℝ)), (0, -1 / 3), (1 / 4, 1 / 6)] m
      let a : ℝ × ℝ := (q.1, q.2 - 3 / 4 * planeLength q)
      (1 / 16 : ℝ) • ((planeLength a)⁻¹ • a) := by
    intro m
    have hg : faceGauge 0 (middleWeights m 0 - middleWeights m 1,
        2 / 3 * (2 * middleWeights m 2 - middleWeights m 0 - middleWeights m 1)) = 1 / 2 := by
      fin_cases m <;> simp [middleWeights, faceGauge, apexSign] <;>
        norm_num [abs_of_nonneg, abs_of_nonpos]
    simp only [strandDisc, faceDisc, hg, cellDirection, cellArm, hs, cellTurn]
    fin_cases m <;> ext <;> simp [middleWeights] <;> norm_num
  set L₀ := planeLength ((-1 / 4 : ℝ), (1 / 6 : ℝ)) with hL₀
  have hL : 9 / 10 * (1 / 4) < L₀ := by
    have := planeLength_sq ((-1 / 4 : ℝ), (1 / 6 : ℝ))
    have := planeLength_nonneg ((-1 / 4 : ℝ), (1 / 6 : ℝ))
    rw [← hL₀] at *
    nlinarith
  have hmirror : planeLength ((1 / 4 : ℝ), (1 / 6 : ℝ)) = L₀ := by
    rw [hL₀]; norm_num [planeLength]
  have h1 : planeLength ((0 : ℝ), (-1 / 3 : ℝ)) = 1 / 3 := by
    rw [planeLength, show (0 : ℝ) ^ 2 + (-1 / 3) ^ 2 = (1 / 3) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  set A := planeLength ((-1 / 4 : ℝ), 1 / 6 - 3 / 4 * L₀) with hA
  have hA0 : 0 < A := planeLength_pos fun h => by simpa using congrArg Prod.fst h
  have hA' : planeLength ((1 / 4 : ℝ), 1 / 6 - 3 / 4 * L₀) = A := by
    rw [hA]; norm_num [planeLength]
  have hB : planeLength ((0 : ℝ), -1 / 3 - 3 / 4 * (1 / 3)) = 7 / 12 := by
    rw [planeLength, show (0 : ℝ) ^ 2 + (-1 / 3 - 3 / 4 * (1 / 3)) ^ 2 = (7 / 12) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have e0 : strandDisc 0 = (1 / 16 : ℝ) • (A⁻¹ • ((-1 / 4 : ℝ), 1 / 6 - 3 / 4 * L₀)) := by
    rw [key]; simp only [Matrix.cons_val_zero, ← hL₀, ← hA]
  have e1 : strandDisc 1 = (0, -1 / 16) := by
    rw [key]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero, h1, hB]; ext <;> norm_num
  have e2 : strandDisc 2 = (1 / 16 : ℝ) • (A⁻¹ • ((1 / 4 : ℝ), 1 / 6 - 3 / 4 * L₀)) := by
    rw [key]; simp only [Matrix.cons_val, hmirror, hA']
  have hneg : A⁻¹ * (1 / 6 - 3 / 4 * L₀) < 0 :=
    mul_neg_of_pos_of_neg (inv_pos.2 hA0) (by linarith)
  have hsq := planeLength_sq ((-1 / 4 : ℝ), 1 / 6 - 3 / 4 * L₀)
  rw [← hA] at hsq
  have hq : 0 < A⁻¹ * (1 / 4) := mul_pos (inv_pos.2 hA0) (by norm_num)
  have hAA : A⁻¹ * A = 1 := inv_mul_cancel₀ hA0.ne'
  refine ⟨by simp [e1], ?_, ?_, by simp [e0, e2], fun m => ?_, fun m => ?_⟩
  · simp [e0]; linarith
  · simp [e0, e2]; ring
  · fin_cases m <;> simp [e0, e1, e2] <;> linarith
  · fin_cases m <;> simp [e0, e1, e2] <;> norm_num
    all_goals linear_combination (-(A⁻¹) ^ 2 / 256) * hsq + (A⁻¹ * A + 1) / 256 * hAA

/-- Places of `n` strands in the disc of a bundle, from left to right, mirror symmetric, below the
axis and within the circle of radius `1/16`. -/
structure IsStrandPlacement {n : ℕ} (q : Fin n → ℝ × ℝ) : Prop where
  /-- From left to right. -/
  strictMono : StrictMono fun m => (q m).1
  /-- Mirror symmetric. -/
  rev : ∀ m, q m.rev = (-(q m).1, (q m).2)
  /-- Below the axis. -/
  neg : ∀ m, (q m).2 < 0
  /-- Within the circle. -/
  sq_add_sq_le : ∀ m, (q m).1 ^ 2 + (q m).2 ^ 2 ≤ (1 / 16) ^ 2

namespace IsStrandPlacement

variable {n : ℕ} {q : Fin n → ℝ × ℝ}

theorem abs_le (hq : IsStrandPlacement q) (m : Fin n) :
    |(q m).1| ≤ 1 / 16 ∧ |(q m).2| ≤ 1 / 16 := by
  have h := hq.sq_add_sq_le m
  constructor <;> refine abs_le_of_sq_le_sq ?_ (by norm_num)
  · nlinarith [sq_nonneg (q m).2]
  · nlinarith [sq_nonneg (q m).1]

theorem abs_fst_le (hq : IsStrandPlacement q) (m : Fin n) : |(q m).1| ≤ 1 / 8 :=
  (hq.abs_le m).1.trans (by norm_num)

theorem abs_snd_le (hq : IsStrandPlacement q) (m : Fin n) : |(q m).2| ≤ 1 / 8 :=
  (hq.abs_le m).2.trans (by norm_num)

end IsStrandPlacement

theorem isStrandPlacement_strandDisc : IsStrandPlacement strandDisc := by
  obtain ⟨h1, h0, h2, h3, hneg, hc⟩ := strandDisc_props
  refine ⟨fun i j hij => ?_, fun m => ?_, hneg, fun m => (hc m).le⟩
  · fin_cases i <;> fin_cases j <;> simp [h1, h2] at hij ⊢ <;> linarith
  · fin_cases m
    · exact Prod.ext h2 h3
    · exact Prod.ext (by simp [h1]) rfl
    · exact Prod.ext (by simp [h2]) h3.symm

theorem abs_strandDisc_le (m : Fin 3) :
    |(strandDisc m).1| ≤ 1 / 16 ∧ |(strandDisc m).2| ≤ 1 / 16 :=
  isStrandPlacement_strandDisc.abs_le m

theorem abs_strandDisc_fst_le (m : Fin 3) : |(strandDisc m).1| ≤ 1 / 8 :=
  isStrandPlacement_strandDisc.abs_fst_le m

variable {β : Type*} [DecidableEq β] {n : ℕ} (q : Fin n → ℝ × ℝ) (L L' : List β)

/-- The part of the `m`-th strand at an entry of the row along its leg, by the height. -/
def legStrand (x : β) (m : Fin n) (h : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  legPoint L L' x h (q m).1 (q m).2

/-- The heights at which a strand runs along its leg, from the start of its route to the arch. -/
def legInterval (x : β) (m : Fin 3) : Set ℝ :=
  Ioo (legHeight (holeOf L x) 1 (strandDisc m).1)
    (archHeight L' - archRadius (L'.idxOf x) (strandDisc m).1)

/-- The part of the `m`-th strand at an entry of the row on the arch of its pair. -/
def archStrand (x : β) (m : Fin n) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  archPoint (archCentre (L'.idxOf x)) (archHeight L')
    (archRadius (L'.idxOf x) (q m).1) (q m).2 t

variable {q L L'}

/-- Up on its straight part a leg strand is the left branch or the right branch of the arch. -/
theorem legStrand_eq_archStrand (hq : IsStrandPlacement q) (hp : L.Perm L') (x : β) (m : Fin n)
    {h : ℝ} (h₀ : stepStart L'.length ≤ h)
    (h₁ : h ≤ archHeight L' - archRadius (L'.idxOf x) (q m).1) :
    legStrand q L L' x m h = archStrand q L' x m
      ((if L'.idxOf x % 2 = 0 then -1 else 1) *
        ((archHeight L' - h) / archRadius (L'.idxOf x) (q m).1)) := by
  have hu := hq.abs_fst_le m
  obtain ⟨r0, -⟩ := archRadius_mem (L'.idxOf x) hu
  rw [legStrand, archStrand]
  by_cases hx : L'.idxOf x % 2 = 0
  · rw [if_pos hx, neg_one_mul]
    exact legPoint_eq_archPoint_left hp hx hu h₀ h₁
  · rw [if_neg hx, one_mul]
    have e : archHeight L' - archRadius (L'.idxOf x) (q m).1 *
        ((archHeight L' - h) / archRadius (L'.idxOf x) (q m).1) = h := by
      rw [mul_div_cancel₀ _ (by linarith), sub_sub_cancel]
    have key := legPoint_eq_archPoint_right hp hx
      (t := (archHeight L' - h) / archRadius (L'.idxOf x) (q m).1)
      (v := (q m).2) (by rw [one_le_div (by linarith)]; linarith) (by rwa [e])
    rwa [e] at key

/-- The strand that closes the `m`-th strand of a left entry is the mirrored one of the right. -/
theorem archStrand_mirror (hq : IsStrandPlacement q) {x y : β} (hx : L'.idxOf x % 2 = 0)
    (hy : L'.idxOf y = L'.idxOf x + 1) (m : Fin n) :
    archStrand q L' y m.rev = archStrand q L' x m := by
  funext t
  simp only [archStrand]
  have ec : archCentre (L'.idxOf y) = archCentre (L'.idxOf x) := by
    simp only [archCentre, show L'.idxOf y / 2 = L'.idxOf x / 2 by omega]
  have hy2 : L'.idxOf y % 2 ≠ 0 := by omega
  rw [ec, hq.rev, archRadius, archRadius, if_neg hy2, if_pos hx, sub_eq_add_neg]

/-- The ring round the middle of the edge `ij` in one tetrahedron. -/
def blockRing (i j : Fin 4) : Set (Fin 4 → ℝ) :=
  {w ∈ stdSimplex ℝ (Fin 4) | w i = w j ∧ (∀ k, k ≠ i → k ≠ j → w k + 1 / 4 ≤ w i) ∧
    ∃ k, k ≠ i ∧ k ≠ j ∧ w k + 1 / 4 = w i}

/-- The left and the right end of the six arcs `p`, `q`, `r`, `s`, `t`, `u` of a block, by hole and
strand of the bundle there. -/
def blockArcEnds : Fin 6 → (Fin 4 × Fin 3) × (Fin 4 × Fin 3) :=
  ![((0, 0), (3, 2)), ((0, 1), (2, 1)), ((0, 2), (1, 0)), ((1, 1), (2, 0)), ((2, 2), (3, 1)),
    ((1, 2), (3, 0))]

/-- The edges of a tetrahedron along which the six arcs of its block run. -/
def blockArcEdge (positive : Bool) : Fin 6 → Fin 4 × Fin 4 :=
  if positive then ![(1, 3), (0, 1), (0, 3), (0, 2), (1, 2), (2, 3)]
  else ![(0, 3), (0, 1), (1, 3), (1, 2), (0, 2), (2, 3)]

theorem blockArcEdge_lt (positive : Bool) (n : Fin 6) :
    (blockArcEdge positive n).1 < (blockArcEdge positive n).2 := by
  revert n; cases positive <;> decide

theorem exists_blockArcEdge (positive : Bool) {i j : Fin 4} (h : i < j) :
    ∃ n, blockArcEdge positive n = (i, j) := by
  revert i j; cases positive <;> decide

/-- A strand at a hole lies on one end of one arc. -/
theorem existsUnique_blockArcEnds (k : Fin 4) (m : Fin 3) :
    ∃! n, (blockArcEnds n).1 = (k, m) ∨ (blockArcEnds n).2 = (k, m) := by
  unfold ExistsUnique
  revert k m; decide

variable {V : Type} [DecidableEq V] [Fintype V] (T : OrientedSingularManifold V)

/-- The part of an edge ring in one tetrahedron, put in place. -/
def ringArc (t : T.Simplex 3) (i j : Fin 4) : Set (EuclideanSpace ℝ (Fin 3)) :=
  placeBlock (blockRow T) (capRow T) (tetPlace T) (holeSide T) t ''
    (blockMap (isPositive T t) '' blockRing i j)

variable {T}

/-- A point of the part is a point of the ring in the tetrahedron. -/
theorem mem_blockRing_iff {t : T.Simplex 3} {x : Space T} (ht : x ∈ tetPart T t) {i j : Fin 4}
    (hij : i < j) :
    tetWeights T t x ∈ blockRing i j ↔ x ∈ edgeRing T (t.edge i j hij) := by
  have hs : ∑ k, x.1 (t k) = 1 := by
    rw [← sum_coord x, ← Finset.sum_subset (Finset.subset_univ t.vertices) fun v _ hv => ht v hv]
    exact (Finset.sum_image fun i _ j _ e => t.injective e).symm
  constructor
  · rintro ⟨-, he, hle, k, hk, hk', hk''⟩
    refine ⟨he, fun u hu hu' => ?_, t k, fun e => hk (t.injective e), fun e => hk' (t.injective e),
      hk''⟩
    by_cases hv : u ∈ t.vertices
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hv
      exact hle l (fun e => hu (e ▸ rfl)) fun e => hu' (e ▸ rfl)
    · rw [ht u hv]
      show 0 + 1 / 4 ≤ tetWeights T t x i
      have := coord_nonneg x (t k)
      simp only [tetWeights] at hk'' ⊢
      linarith
  · rintro ⟨he, hle, u, hu, hu', hu''⟩
    refine ⟨⟨fun k => coord_nonneg x _, hs⟩, he,
      fun k hk hk' => hle _ (fun e => hk (t.injective e)) fun e => hk' (t.injective e), ?_⟩
    by_cases hv : u ∈ t.vertices
    · obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hv
      exact ⟨l, fun e => hu (e ▸ rfl), fun e => hu' (e ▸ rfl), hu''⟩
    · obtain ⟨k, hk, hk'⟩ : ∃ k, k ≠ i ∧ k ≠ j := by
        clear hu'' hle hu hu' hv he hij
        revert i j; decide
      refine ⟨k, hk, hk', le_antisymm
        (hle _ (fun e => hk (t.injective e)) fun e => hk' (t.injective e)) ?_⟩
      rw [← show x.1 u + 1 / 4 = tetWeights T t x i from hu'', ht u hv]
      exact add_le_add (coord_nonneg x _) le_rfl

/-- A point of the model is the coordinates of a point of the tetrahedron. -/
theorem exists_tetWeights_eq (t : T.Simplex 3) {w : Fin 4 → ℝ}
    (hw : w ∈ stdSimplex ℝ (Fin 4)) : ∃ x : Space T, x ∈ tetPart T t ∧ tetWeights T t x = w := by
  refine ⟨OrderedSimplicialComplex.Simplex.toRealization t ⟨w, hw⟩, fun u hu => ?_,
    funext fun i => ?_⟩
  · show stdSimplex.map t.1 ⟨w, hw⟩ u = 0
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    exact Finset.sum_eq_zero fun k hk => absurd
      (Finset.mem_image.2 ⟨k, Finset.mem_univ k, (Finset.mem_filter.1 hk).2⟩) hu
  · show stdSimplex.map t.1 ⟨w, hw⟩ (t i) = w i
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
      Finset.sum_eq_single i (fun k hk hki =>
        absurd (t.injective (Finset.mem_filter.1 hk).2) hki) (by simp)]
    rfl

/-- The picture of an edge ring is made of the arcs in the tetrahedra round the edge. -/
theorem pictureMap_image_edgeRing [Nontrivial V] (e : T.Simplex 1) :
    pictureMap T '' {x | x.1 ∈ edgeRing T e} =
      ⋃ (t) (i : Fin 4) (j : Fin 4) (h : i < j) (_ : t.edge i j h = e), ringArc T t i j := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨t, ht⟩ := exists_mem_tetPart x.1 (by norm_num) x.2
    have hmem : ∀ v, 0 < x.1.1 v → ∃ k, t k = v := fun v hv => by
      have : v ∈ t.vertices := by
        by_contra h
        exact hv.ne' (ht v h)
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 this
      exact ⟨k, rfl⟩
    obtain ⟨he, hle, u, hu, hu', hu''⟩ := hx
    have hpos : 0 < x.1.1 (e 0) := by linarith [coord_nonneg x.1 u]
    obtain ⟨i, hi⟩ := hmem _ hpos
    obtain ⟨j, hj⟩ := hmem (e 1) (he ▸ hpos)
    have hij : i < j := by
      rcases lt_trichotomy i j with h | h | h
      · exact h
      · exact absurd (e.injective ((hi.symm.trans (congrArg _ h)).trans hj)) (by decide)
      · have h₁ := t.2.1 j i h
        rw [hi, hj] at h₁
        exact absurd h₁ (OrderedSimplicialComplex.rel_asymm (e.2.1 0 1 Fin.zero_lt_one))
    have hedge : t.edge i j hij = e := Subtype.ext (funext fun k => by
      fin_cases k
      · exact hi
      · exact hj)
    simp only [mem_iUnion]
    refine ⟨t, i, j, hij, hedge, _, ⟨tetWeights T t x.1, ?_, rfl⟩, (pictureMap_eq ht).symm⟩
    rw [mem_blockRing_iff ht hij, hedge]
    exact ⟨he, hle, u, hu, hu', hu''⟩
  · simp only [iUnion_subset_iff]
    rintro t i j h rfl _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨x, ht, rfl⟩ := exists_tetWeights_eq t hw.1
    have hx := (mem_blockRing_iff ht h).1 hw
    exact ⟨⟨x, lowSet_mono (by norm_num) (edgeRing_subset_levelSet _ hx).1⟩, hx, pictureMap_eq ht⟩

end Canon.ChainMail

end
