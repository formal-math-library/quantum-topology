/-
A circle of singular edges along which two sheets are swapped.
-/
import Canon.Lemmas.FurtherTheory.ShadowFrames.ListedTriangles
import Canon.Lemmas.StatementNotions.ShadowCircles.Sheets
import Canon.Lemmas.TensorCat.PointedPivotal
import Canon.Lemmas.TensorCat.Shadow.PointedModels
import Canon.Lemmas.Topology.PiecewiseLinear.ShadowPointed

/-!
# A projective plane with a disc on a line

A disc is glued to a projective plane along a line `0 1 2`.  The line is a circle of singular edges.
The plane lies on two sides of it at each point, and the two sides change places once round the
line.  With the square root `-1` of the trivial twist the contraction is `-1` there, while the
multiplicity space has dimension one.

## Main definitions

* `StatementNotions.ShadowCircles.planeWithDisc`: the complex.

## Main results

* `StatementNotions.ShadowCircles.sheetStep_planeWithDisc`: the two sides of the plane are swapped.
* `StatementNotions.ShadowCircles.vertexEdgeFactor_planeWithDisc`: the contraction.
-/

open CategoryTheory TensorCat TensorCat.Pointed TensorCat.Pointed.ShadowModels

noncomputable section

namespace StatementNotions.ShadowCircles

open FurtherTheory.ShadowFrames Geometry Geometry.SimplicialComplex
  Geometry.SimplicialComplex.TriangleModel

/-- The ten triangles of the plane and the three of the disc with the centre `6`. -/
def planeTriangles : Finset (Finset (Fin 7)) :=
  {{0, 1, 3}, {0, 1, 5}, {0, 2, 3}, {0, 2, 4}, {0, 4, 5}, {1, 2, 4}, {1, 2, 5}, {1, 3, 4},
    {2, 3, 5}, {3, 4, 5}, {0, 1, 6}, {1, 2, 6}, {0, 2, 6}}

theorem card_planeTriangles : ∀ t ∈ planeTriangles, t.card = 3 := by decide +kernel

/-- A projective plane with a disc on the line `0 1 2`. -/
abbrev planeWithDisc : SimplicialComplex ℝ (Fin 7 →₀ ℝ) :=
  TriangleModel.complex planeTriangles

theorem isListed_planeWithDisc : IsListed planeWithDisc planeTriangles pt :=
  ⟨pt_injective, mem_faces_iff _⟩

/-- The triangles, with the orders in which they induce `0 → 1 → 2` on the line. -/
def positiveTriples : Finset (Fin 7 × Fin 7 × Fin 7) :=
  {(0, 1, 3), (0, 1, 5), (2, 0, 3), (2, 0, 4), (4, 0, 5), (1, 2, 4), (1, 2, 5), (3, 1, 4),
    (2, 3, 5), (3, 4, 5), (0, 1, 6), (1, 2, 6), (2, 0, 6)}

/-- The sign of an order of a triangle. -/
def planeSign (a : Fin 3 → Fin 7) : ℤ :=
  if (a 0, a 1, a 2) ∈ positiveTriples ∨ (a 1, a 2, a 0) ∈ positiveTriples ∨
    (a 2, a 0, a 1) ∈ positiveTriples then 1 else -1

theorem planeSign_comp_perm : ∀ a : Fin 3 → Fin 7, ∀ π : Equiv.Perm (Fin 3),
    Function.Injective a → (∃ t ∈ planeTriangles, Finset.univ.image a ⊆ t) →
      planeSign (a ∘ π) = (Equiv.Perm.sign π : ℤ) * planeSign a := by
  decide +kernel

theorem planeSign_opposite : ∀ a b x y : Fin 7, a ≠ b →
    (∀ c ∈ [a, b], Function.Injective ![c, x, y] ∧
      ∃ t ∈ planeTriangles, Finset.univ.image ![c, x, y] ⊆ t) →
      (planeTriangles.filter fun u => x ∈ u ∧ y ∈ u).card < 3 →
        planeSign ![a, x, y] = -planeSign ![b, x, y] := by
  decide +kernel

/-- The two open discs, oriented. -/
def planeOrientation : planeWithDisc.RegionOrientation :=
  isListed_planeWithDisc.orientation card_planeTriangles planeSign
    (fun a _ _ => by unfold planeSign; split_ifs <;> simp) planeSign_comp_perm planeSign_opposite

/-- The third points at the edges of the line, the disc first or last. -/
def planeSide : Fin 7 → Fin 7 → Fin 3 → Fin 7
  | 0, 1 => ![6, 3, 5]
  | 1, 0 => ![5, 3, 6]
  | 1, 2 => ![6, 4, 5]
  | 2, 1 => ![5, 4, 6]
  | 2, 0 => ![6, 4, 3]
  | 0, 2 => ![4, 3, 6]
  | _, _ => 0

/-- The next point and the last one on the line. -/
def planePair : Fin 7 → Fin 2 → Fin 7
  | 0 => ![1, 2]
  | 1 => ![2, 0]
  | _ => ![0, 1]

/-- Triangles that a third one joins at `i` lie in one corner. -/
theorem sameCorner_planeWithDisc {i : Fin 7} {s t u : Finset (Fin 7)}
    (h : Near planeTriangles i s t) (h' : Near planeTriangles i t u) :
    planeWithDisc.SameCorner (pt i) (s.image pt) (u.image pt) :=
  (sameCorner_of_near card_planeTriangles h).trans (sameCorner_of_near card_planeTriangles h')

/-- The singular edges are those of the line. -/
theorem isSingularEdge_planeWithDisc (w x : Fin 7 →₀ ℝ) :
    planeWithDisc.IsSingularEdge w x ↔
      ∃ i j : Fin 7, w = pt i ∧ x = pt j ∧ j ∈ nbrs planeTriangles i := by
  simp only [isSingularEdge_iff card_planeTriangles, nbrs, Finset.mem_filter, Finset.mem_univ,
    true_and]

/-- Orders of the triangles, by numbers. -/
theorem isOrderedFace_planeWithDisc (i j l : Fin 7) :
    planeWithDisc.IsOrderedFace ![pt i, pt j, pt l] ↔
      i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ ∃ t ∈ planeTriangles, {i, j, l} ⊆ t := by
  rw [isOrderedFace_triple, ← image_triple, image_mem_faces, pt_injective.ne_iff,
    pt_injective.ne_iff, pt_injective.ne_iff, and_iff_right (Finset.insert_nonempty _ _)]

/-- A frame that goes round the line. -/
def planeFrame : planeWithDisc.GermFrame where
  side w x l := pt (planeSide (idx w) (idx x) l)
  isFirst w x := idx x = planePair (idx w) 0
  pairNumbering w l := pt (planePair (idx w) l)
  quadNumbering _ _ := 0
  side_spec w x h := by
    obtain ⟨i, j, rfl, rfl, h'⟩ := (isSingularEdge_planeWithDisc w x).1 h
    have key : ∀ i, ∀ j ∈ nbrs planeTriangles i, Function.Injective (planeSide i j) ∧ ∀ l,
        (i ≠ j ∧ i ≠ l ∧ j ≠ l ∧ ∃ t ∈ planeTriangles, {i, j, l} ⊆ t) ↔
          ∃ m, planeSide i j m = l := by
      decide +kernel
    obtain ⟨h1, h2⟩ := key i j h'
    simp only [idx_pt]
    refine ⟨pt_injective.comp h1, fun y => ⟨fun hy => ?_, ?_⟩⟩
    · obtain ⟨l, rfl⟩ := eq_image_of_mem_faces hy.2
        (Finset.mem_image_of_mem ![pt i, pt j, y] (Finset.mem_univ 2))
      obtain ⟨m, rfl⟩ := (h2 l).1 ((isOrderedFace_planeWithDisc i j l).1 hy)
      exact ⟨m, rfl⟩
    · rintro ⟨m, rfl⟩
      exact (isOrderedFace_planeWithDisc i j _).2 ((h2 _).2 ⟨m, rfl⟩)
  isFirst_spec w x h := by
    obtain ⟨i, j, rfl, rfl, h'⟩ := (isSingularEdge_planeWithDisc w x).1 h
    rw [idx_pt, idx_pt]
    clear h
    revert i j
    decide +kernel
  pair_spec w h := by
    obtain ⟨i, rfl⟩ := exists_pt_of_branches card_planeTriangles (ne_of_eq_of_ne h two_ne_zero)
    rw [ncard_branches_pt card_planeTriangles] at h
    have key : ∀ i, (nbrs planeTriangles i).card = 2 →
        Finset.univ.image (planePair i) = nbrs planeTriangles i ∧ ∀ l : Fin 3,
          ∃ t ∈ planeTriangles,
            Near planeTriangles i {i, planePair i 0, planeSide i (planePair i 0) l} t ∧
            Near planeTriangles i t {i, planePair i 1, planeSide i (planePair i 1) l.rev} := by
      decide +kernel
    obtain ⟨hr, hc⟩ := key i h
    simp only [idx_pt]
    refine ⟨?_, fun l => ?_⟩
    · rw [branches_pt card_planeTriangles, ← hr, Finset.coe_image, Finset.coe_univ, Set.image_univ,
        Set.range_comp']
    · obtain ⟨t, -, h1, h2⟩ := hc l
      simpa [Finset.image_insert] using sameCorner_planeWithDisc h1 h2
  quad_spec w h := by
    obtain ⟨i, rfl⟩ := exists_pt_of_branches card_planeTriangles (ne_of_eq_of_ne h four_ne_zero)
    rw [ncard_branches_pt card_planeTriangles] at h
    exact absurd h (by revert i; decide +kernel)

/-- **Two sheets are swapped.**  Once round the line the triangle `0 1 3` comes back to `0 1 5`. -/
theorem sheetStep_planeWithDisc : Relation.ReflTransGen (SheetStep planeWithDisc)
    (pt 0, pt 1, pt 3) (pt 0, pt 1, pt 5) := by
  have step : ∀ i j l j' l' : Fin 7, j ≠ j' → j' ∈ nbrs planeTriangles i →
      (i ≠ j' ∧ i ≠ l' ∧ j' ≠ l' ∧ ∃ t ∈ planeTriangles, {i, j', l'} ⊆ t) →
      (∃ t ∈ planeTriangles, Near planeTriangles i {i, j, l} t ∧
        Near planeTriangles i t {i, j', l'}) →
      SheetStep planeWithDisc (pt i, pt j, pt l) (pt i, pt j', pt l') := by
    intro i j l j' l' h1 h2 h3 h4
    obtain ⟨t, -, h5, h6⟩ := h4
    refine .corner _ _ _ _ _ (pt_injective.ne h1)
      ((isSingularEdge_planeWithDisc _ _).2 ⟨i, j', rfl, rfl, h2⟩)
      ((isOrderedFace_planeWithDisc i j' l').2 h3) ?_
    rw [← image_triple, ← image_triple]
    exact sameCorner_planeWithDisc h5 h6
  refine .tail (.tail (.tail (.tail (.tail (.tail .refl (.turn _ _ _))
    (step 1 0 3 2 4 ?_ ?_ ?_ ?_)) (.turn _ _ _)) (step 2 1 4 0 4 ?_ ?_ ?_ ?_)) (.turn _ _ _))
    (step 0 2 4 1 5 ?_ ?_ ?_ ?_) <;> decide +kernel

/-- The unit object as the only colour. -/
def unitColour (_ : Unit) : Pointed flat :=
  ⟨0⟩

open PointedShadow

theorem deg_unitColour : ∀ x : Unit × Bool, (legObj unitColour x).deg = 0
  | (_, true) => rfl
  | (_, false) => neg_zero

theorem isAdmissible_unitColour (x y z : Unit × Bool) : IsAdmissible unitColour x y z := by
  simp only [IsAdmissible, deg_unitColour, add_zero]

theorem capFactor_unitColour (x : Unit × Bool) : capFactor unitColour (fun _ => 1) x = 1 := by
  unfold capFactor
  split_ifs <;> simp [flat]

theorem firstFactor_unitColour (x y z : Unit × Bool) :
    firstFactor unitColour (fun _ => (-1 : ℚ)) x y z = -1 := by
  simp [firstFactor, flat]

theorem lastFactor_unitColour (x y z : Unit × Bool) :
    lastFactor unitColour (fun _ => (-1 : ℚ)) x y z = -1 := by
  simp [lastFactor, flat]

/-- With the root `-1` the vectors at the two ends of an edge of the line have the product `1`, and
`-1` where the two sides of the plane change places. -/
theorem scalar_mul_scalar_planeWithDisc (s : EdgeStates ℚ unitColour planeOrientation planeFrame
    fun _ => ()) {i j : Fin 7} (hij : j ∈ nbrs planeTriangles i) (hj : j = planePair i 0) :
    scalar (germVector ℚ (autOfUnits fun _ => 1) unitColour (fun _ => -1) planeOrientation
        planeFrame (fun _ => ()) s (pt i) (pt j)) *
      scalar (germVector ℚ (autOfUnits fun _ => 1) unitColour (fun _ => -1) planeOrientation
        planeFrame (fun _ => ()) s (pt j) (pt i)) = if i = 2 then -1 else 1 := by
  have hf : planeWithDisc.IsSingularEdge (pt i) (pt j) ∧ planeFrame.isFirst (pt i) (pt j) :=
    ⟨(isSingularEdge_planeWithDisc _ _).2 ⟨i, j, rfl, rfl, hij⟩, by simpa [planeFrame] using hj⟩
  have hn : ¬(planeWithDisc.IsSingularEdge (pt j) (pt i) ∧ planeFrame.isFirst (pt j) (pt i)) :=
    fun h => (planeFrame.isFirst_spec _ _ hf.1).1 hf.2 h.2
  rw [scalar_germVector_first unitColour _ _ s hf, scalar_germVector_second unitColour _ _ s hn hf]
  have hside : ∀ i j, planeFrame.side (pt i) (pt j) = pt ∘ planeSide i j := fun i j => by
    ext l : 1
    simp [planeFrame]
  have hr := fun f => scalar_relist unitColour (fun _ => (-1 : ℚ)) pt pt_injective
    (germLeg planeOrientation (fun _ => ()) (pt j) (pt i)) _ (fun _ => rfl)
    (fun l => planeSide i j l.rev) (planeSide j i)
    (by clear * - hij hj; revert i j; decide +kernel)
    (p := ![planeFrame.side (pt i) (pt j) 2, planeFrame.side (pt i) (pt j) 1,
      planeFrame.side (pt i) (pt j) 0])
    (q := planeFrame.side (pt j) (pt i))
    (by rw [hside]; ext l : 1; fin_cases l <;> rfl) (hside j i) f
  have hs := fun l => germLeg_swap planeOrientation (fun _ => ())
    (isOrderedFace_side planeFrame hf.1 l)
  rw [hr, scalar_recast unitColour (by exact (hs 2).symm) (by exact (hs 1).symm)
    (by exact (hs 0).symm), scalar_dualGermVector unitColour _ (isAdmissible_unitColour _ _ _)]
  simp only [capFactor_unitColour, mul_one, relistFactor, firstFactor_unitColour,
    lastFactor_unitColour]
  rw [mul_left_comm, mul_inv_cancel₀ (scalar_basis_ne_zero unitColour _ _), mul_one]
  clear * - hij hj
  revert i j
  decide +kernel

/-- **The contraction where two sheets are swapped.**  With the root `-1` of the trivial twist it is
`-1` round the line, for the unit object as the only colour. -/
theorem vertexEdgeFactor_planeWithDisc :
    vertexEdgeFactor ℚ (autOfUnits fun _ => 1) unitColour (fun _ => -1) planeOrientation planeFrame
      (fun _ => ()) = -1 := by
  let u := uniqueStates (k := ℚ) (ε := planeOrientation) (F := planeFrame) (col := fun _ => ())
    unitColour fun _ => isAdmissible_unitColour _ _ _
  have hb : ∀ {m : ℕ} {S : Finset (Fin 7)}, m ≠ 0 →
      (∀ i, (nbrs planeTriangles i).card = m ↔ i ∈ S) →
        ∀ w, (planeWithDisc.branches w).ncard = m ↔ ∃ i ∈ S, pt i = w := by
    refine fun hm hS w => ⟨fun h => ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := exists_pt_of_branches card_planeTriangles (ne_of_eq_of_ne h hm)
      exact ⟨i, (hS i).1 (by rw [← h, ncard_branches_pt card_planeTriangles]), rfl⟩
    · rintro ⟨i, hi, rfl⟩
      rw [ncard_branches_pt card_planeTriangles, (hS i).2 hi]
  rw [vertexEdgeFactor, finsum_unique, finprod_valence {0, 1, 2} _ pt pt_injective
    (hb two_ne_zero (by decide +kernel)), finprod_valence ∅ _ pt pt_injective
    (hb four_ne_zero (by decide +kernel)), Finset.prod_empty, mul_one]
  let A : (Fin 7 →₀ ℝ) → (Fin 7 →₀ ℝ) → ℚ := fun w x => scalar (germVector ℚ
    (autOfUnits fun _ => 1) unitColour (fun _ => -1) planeOrientation planeFrame (fun _ => ())
    default w x)
  have hA : ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), A (pt i) (pt (planePair i 0)) *
      A (pt (planePair i 0)) (pt i) = if i = 2 then -1 else 1 := fun i hi =>
    scalar_mul_scalar_planeWithDisc default (by revert i; decide +kernel) rfl
  have hp : ∀ i ∈ ({0, 1, 2} : Finset (Fin 7)), pairValue ℚ (autOfUnits fun _ => 1) unitColour
      (fun _ => -1) planeOrientation planeFrame (fun _ => ()) default (pt i) =
        A (pt i) (pt (planePair i 0)) * A (pt i) (pt (planePair i 1)) := fun i hi => by
    have hl := germLeg_pairNumbering planeOrientation planeFrame (col := fun _ => ())
      (fun _ _ _ _ => rfl) ((hb two_ne_zero (by decide +kernel) (pt i)).2 ⟨i, hi, rfl⟩)
    have e : ∀ l, pt (planePair i l) = planeFrame.pairNumbering (pt i) l := fun l => by
      simp [planeFrame]
    rw [pairValue, multiplicityPairing_eq, scalar_recast unitColour (hl 2) (hl 1) (hl 0), e, e]
    simp only [capFactor_unitColour, mul_one, A]
  rw [Finset.prod_congr rfl hp]
  have h0 := hA 0 (by decide)
  have h1 := hA 1 (by decide)
  have h2 := hA 2 (by decide)
  have e : ∏ i ∈ ({0, 1, 2} : Finset (Fin 7)), A (pt i) (pt (planePair i 0)) *
      A (pt i) (pt (planePair i 1)) = A (pt 0) (pt 1) * A (pt 0) (pt 2) *
        (A (pt 1) (pt 2) * A (pt 1) (pt 0) * (A (pt 2) (pt 0) * A (pt 2) (pt 1))) := by
    simp [planePair]
  change A (pt 0) (pt 1) * A (pt 1) (pt 0) = 1 at h0
  change A (pt 1) (pt 2) * A (pt 2) (pt 1) = 1 at h1
  change A (pt 2) (pt 0) * A (pt 0) (pt 2) = -1 at h2
  rw [e]
  linear_combination A (pt 1) (pt 2) * A (pt 2) (pt 1) * (A (pt 2) (pt 0) * A (pt 0) (pt 2)) * h0 +
    A (pt 2) (pt 0) * A (pt 0) (pt 2) * h1 + h2

/-- The multiplicity spaces along the line have dimension one. -/
theorem finrank_unitColour (x y z : Unit × Bool) :
    Module.finrank ℚ (multiplicitySpace unitColour x y z) = 1 := by
  rw [finrank_hom]
  exact if_pos (isAdmissible_unitColour x y z)

/-- **No dimension.**  Where two sheets are swapped the contraction round a circle need not be the
dimension of a multiplicity space. -/
theorem vertexEdgeFactor_planeWithDisc_ne_finrank :
    vertexEdgeFactor ℚ (autOfUnits fun _ => 1) unitColour (fun _ => -1) planeOrientation planeFrame
      (fun _ => ()) ≠ Module.finrank ℚ (germSpace unitColour planeOrientation planeFrame
        (fun _ => ()) (pt 0) (pt 1)) := by
  rw [vertexEdgeFactor_planeWithDisc, finrank_unitColour]
  norm_num

end StatementNotions.ShadowCircles

end
