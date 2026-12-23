import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Picture.Rows
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CraneYetter.Word

/-!
# The rows of the Crane–Yetter word

The entries of the row of blocks and of the row of caps by their places, and the four strands of
the bundle at a side: their directions and their triangles. A strand of a bundle is named by the
vertex of the tetrahedron that its triangle omits.

## Main definitions

* `Canon.CraneYetter.simplexPlace`, `Canon.CraneYetter.fingerSide`: the place of the block of a
  4-simplex and the side put out at one of its fingers;
* `Canon.CraneYetter.strandUp`, `Canon.CraneYetter.strandTriangle`: a strand's direction and
  triangle.

## Main results

* `Canon.CraneYetter.idxOf_fingerSide`, `Canon.CraneYetter.idxOf_capRow`;
* `Canon.CraneYetter.idxOf_capRow_fingerSide_ne`: the five fingers of a block go to five pairs;
* `Canon.CraneYetter.sideEnds_eq`: the bundle at a side, strand by strand.
-/

noncomputable section

namespace Canon.CraneYetter

open SlicedTangle

attribute [local instance high] instBEqOfDecidableEq

universe u v

variable {V : Type u} [DecidableEq V] [Fintype V] (W : OrientedCombinatorialFourManifold V)

/-- Whether a 4-simplex is positive. -/
def isPositive (ξ : W.Simplex 4) : Bool := decide (W.sign ξ = 1)

/-- The place of the block of a 4-simplex in the row. -/
def simplexPlace (ξ : W.Simplex 4) : ℕ := (Finset.univ.toList : List (W.Simplex 4)).idxOf ξ

/-- The face at a finger of a block. -/
def fingerFace (positive : Bool) : Fin 5 → Fin 5 :=
  if positive then ![4, 1, 3, 0, 2] else ![2, 0, 3, 1, 4]

/-- The sign of the side at a finger of a block: `true` where it is `+`. -/
def fingerSign (positive : Bool) (k : Fin 5) : Bool :=
  if positive then decide ((fingerFace positive k : ℕ) % 2 = 0)
  else decide ((fingerFace positive k : ℕ) % 2 = 1)

/-- The side put out at a finger of the block of a 4-simplex. -/
def fingerSide (ξ : W.Simplex 4) (k : Fin 5) : W.Simplex 3 × Bool :=
  side W (ξ, fingerFace (isPositive W ξ) k)

/-- Whether a strand of a bundle points up: the last two do. -/
def strandUp : Fin 4 → Bool := ![false, false, true, true]

/-- The vertex of a tetrahedron omitted by the triangle of a strand of the bundle at one of its
sides. -/
def strandFace (b : Bool) : Fin 4 → Fin 4 := if b then ![2, 0, 1, 3] else ![3, 1, 0, 2]

/-- The triangle of a strand of the bundle at a side. -/
def strandTriangle (x : W.Simplex 3 × Bool) (m : Fin 4) : W.Simplex 2 :=
  x.1.face (strandFace x.2 m)

variable {W}

theorem strandUp_rev (m : Fin 4) : strandUp m.rev = !strandUp m := by revert m; decide

theorem fingerFace_bijective (positive : Bool) : Function.Bijective (fingerFace positive) := by
  cases positive <;> decide

theorem strandFace_rev (b : Bool) (m : Fin 4) : strandFace (!b) m = strandFace b m.rev := by
  revert b m; decide

/-- The strand closing a strand in the other bundle of the pair has the same triangle. -/
theorem strandTriangle_rev (τ : W.Simplex 3) (b : Bool) (m : Fin 4) :
    strandTriangle W (τ, !b) m = strandTriangle W (τ, b) m.rev :=
  congrArg τ.face (strandFace_rev b m)

omit [Fintype V] in
/-- A triangle of a tetrahedron is the face opposite the vertex it omits. -/
theorem face_eq_triangle {K : OrderedSimplicialComplex V} (τ : K.Simplex 3) :
    τ.face 0 = τ.triangle 1 2 3 (by decide) ∧ τ.face 1 = τ.triangle 0 2 3 (by decide) ∧
      τ.face 2 = τ.triangle 0 1 3 (by decide) ∧ τ.face 3 = τ.triangle 0 1 2 (by decide) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact Subtype.ext (funext fun x => by fin_cases x <;> rfl)

/-- The bundle at a side, strand by strand. -/
theorem sideEnds_eq {κ : Type v} (ec : W.Simplex 2 → κ) (x : W.Simplex 3 × Bool) :
    sideEnds W ec x = List.ofFn fun m => (ec (strandTriangle W x m), strandUp m) := by
  obtain ⟨τ, _ | _⟩ := x <;>
    simp [sideEnds, bundle, strandTriangle, strandFace, strandUp, List.ofFn_succ,
      face_eq_triangle τ]

theorem blockRow_nodup : (blockRow W).Nodup := by
  refine (blockRow_perm_capRow W).nodup_iff.2 (List.nodup_flatMap.2 ⟨fun τ _ => ?_, ?_⟩)
  · simp [tetrahedronSides]
  · refine (Finset.nodup_toList _).imp fun {a b} hab => ?_
    intro p hp hq
    simp only [tetrahedronSides, List.mem_cons, List.not_mem_nil, or_false] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with hq | hq <;> exact hab (congrArg Prod.fst hq)

theorem capRow_nodup : (capRow W).Nodup :=
  (blockRow_perm_capRow W).nodup_iff.1 blockRow_nodup

theorem mem_capRow (x : W.Simplex 3 × Bool) : x ∈ capRow W :=
  List.mem_flatMap.2 ⟨x.1, by simp, by obtain ⟨τ, _ | _⟩ := x <;> simp [tetrahedronSides]⟩

theorem mem_blockRow (x : W.Simplex 3 × Bool) : x ∈ blockRow W :=
  (blockRow_perm_capRow W).mem_iff.2 (mem_capRow x)

theorem blockSides_eq (ξ : W.Simplex 4) : blockSides W ξ = List.ofFn (fingerSide W ξ) := by
  by_cases h : W.sign ξ = 1 <;>
    simp [blockSides, blockOrder, fingerSide, isPositive, fingerFace, h, List.ofFn_succ]

/-- The side at a finger is the face there with its sign. -/
theorem fingerSide_eq (ξ : W.Simplex 4) (k : Fin 5) :
    fingerSide W ξ k =
      (ξ.face (fingerFace (isPositive W ξ) k), fingerSign (isPositive W ξ) k) := by
  refine Prod.ext rfl ?_
  show decide (W.sign ξ * (-1) ^ (fingerFace (isPositive W ξ) k : ℕ) = 1) = _
  rcases Int.units_eq_one_or (W.sign ξ) with h | h <;> fin_cases k <;>
    simp [isPositive, fingerFace, fingerSign, h, pow_succ]

/-- Every side is put out at exactly one finger of one block. -/
theorem fingerSide_bijective :
    Function.Bijective fun p : W.Simplex 4 × Fin 5 => fingerSide W p.1 p.2 := by
  refine (side_bijective W).comp
    (f := fun p : W.Simplex 4 × Fin 5 => (p.1, fingerFace (isPositive W p.1) p.2)) ?_
  refine ⟨fun p q h => ?_, fun p => ?_⟩
  · obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    rw [h₁] at h₂
    exact Prod.ext h₁ ((fingerFace_bijective _).1 h₂)
  · obtain ⟨k, hk⟩ := (fingerFace_bijective (isPositive W p.1)).2 p.2
    exact ⟨(p.1, k), Prod.ext rfl hk⟩

theorem simplexPlace_injective : Function.Injective (simplexPlace W) := fun ξ η h =>
  (List.idxOf_inj (by simp)).1 h

/-- The place of a side in the row of blocks. -/
theorem idxOf_fingerSide (ξ : W.Simplex 4) (k : Fin 5) :
    (blockRow W).idxOf (fingerSide W ξ k) = 5 * simplexPlace W ξ + (k : ℕ) := by
  have hd : (blockSides W ξ).Nodup :=
    (List.nodup_flatMap.1 (show (blockRow W).Nodup from blockRow_nodup)).1 ξ (by simp)
  rw [blockRow, ChainMail.idxOf_flatMap (n := 5) _ (fun a => by simp [blockSides_eq])
    (show (blockRow W).Nodup from blockRow_nodup) (a := ξ) (by simp)
    (by rw [blockSides_eq]; exact List.mem_ofFn.2 ⟨k, rfl⟩)]
  congr 1
  have hk : k.1 < (blockSides W ξ).length := by rw [blockSides_eq, List.length_ofFn]; exact k.2
  have he : (blockSides W ξ)[k.1] = fingerSide W ξ k := by
    simp only [blockSides_eq, List.getElem_ofFn]
  rw [← he, hd.idxOf_getElem]

/-- The positive side of a tetrahedron stands at an even place of the row of caps, the other
next. -/
theorem idxOf_capRow (τ : W.Simplex 3) :
    (capRow W).idxOf (τ, true) % 2 = 0 ∧
      (capRow W).idxOf (τ, false) = (capRow W).idxOf (τ, true) + 1 := by
  have hd : (List.flatMap (tetrahedronSides W) Finset.univ.toList).Nodup := capRow_nodup (W := W)
  rw [capRow, ChainMail.idxOf_flatMap (n := 2) _ (fun _ => rfl) hd (a := τ) (by simp)
      (by simp [tetrahedronSides]),
    ChainMail.idxOf_flatMap (n := 2) _ (fun _ => rfl) hd (a := τ) (by simp)
      (by simp [tetrahedronSides])]
  simp [tetrahedronSides]

/-- Two sides go to one pair only if they are sides of one tetrahedron. -/
theorem idxOf_capRow_div_two_inj {x y : W.Simplex 3 × Bool}
    (h : (capRow W).idxOf x / 2 = (capRow W).idxOf y / 2) : x.1 = y.1 := by
  obtain ⟨τ, b⟩ := x
  obtain ⟨σ, c⟩ := y
  obtain ⟨h₀, h₁⟩ := idxOf_capRow τ
  obtain ⟨h₂, h₃⟩ := idxOf_capRow σ
  have he : (capRow W).idxOf (τ, true) = (capRow W).idxOf (σ, true) := by
    cases b <;> cases c <;> omega
  exact (Prod.mk.inj ((List.idxOf_inj (mem_capRow _)).1 he)).1

omit [Fintype V] in
private theorem face_inj {K : OrderedSimplicialComplex V} {n : ℕ} (s : K.Simplex (n + 1))
    {i j : Fin (n + 2)} (h : s.face i = s.face j) : i = j := by
  have h' : i.succAbove = j.succAbove :=
    funext fun x => s.injective (congrFun (congrArg Subtype.val h) x)
  exact Fin.succAbove_left_injective h'

/-- The five fingers of a block go to five different pairs. -/
theorem idxOf_capRow_fingerSide_ne (ξ : W.Simplex 4) {k l : Fin 5} (hkl : k ≠ l) :
    (capRow W).idxOf (fingerSide W ξ k) / 2 ≠ (capRow W).idxOf (fingerSide W ξ l) / 2 :=
  fun h => hkl ((fingerFace_bijective _).1 (face_inj ξ (idxOf_capRow_div_two_inj h)))

end Canon.CraneYetter

end
