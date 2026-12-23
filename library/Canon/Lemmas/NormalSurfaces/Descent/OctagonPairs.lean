/-
The pairs that an octagon step leaves.
-/
import Canon.Lemmas.NormalSurfaces.Descent.CrushPairs
import Canon.Lemmas.NormalSurfaces.OctagonSubdivision.Coordinates

/-!
# The measure after an octagon step

After the subdivision of `t₀` the squares of a sphere below the new coordinates lie round the new
segment and in tetrahedra that had squares before.  Crushing along such a sphere deletes the four
tetrahedra round the segment and makes two pairs of the four others, and every pair of the
gluing stays a pair.  So the tetrahedra outside pairs become fewer.

## Main results

* `NormalSurfaces.IsPairFrame.octagonSubdivision`: pairs away from `t₀` survive the subdivision.
* `NormalSurfaces.isPairFrame_crushed_octagon`: the two new pairs.
* `NormalSurfaces.pairMeasure_crushed_octagon_lt`: the measure.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv TetrahedralGluing NormalSurface

namespace NormalSurfaces

variable {n : ℕ} {g : TetrahedralGluing (Fin n)} {t₀ : Fin n} {π : Perm (Fin 4)}

/-- The type of the squares in the four tetrahedra round the new segment. -/
def axisType : Fin 8 → Fin 3 :=
  ![0, 0, 0, 0, 2, 1, 1, 2]

/-- The renamings that make the first four of the eight into two pairs. -/
def cellFrame : Fin 8 → Perm (Fin 4) :=
  ![swap 0 1 * swap 0 2 * swap 0 3, swap 0 1 * swap 0 2, swap 0 3 * swap 0 2 * swap 0 1,
    swap 1 3 * swap 1 2, 1, 1, 1, 1]

/-- The other tetrahedron of the pair. -/
def cellMate : Fin 8 → Fin 8 :=
  ![1, 0, 3, 2, 4, 5, 6, 7]

/-- The eight are different. -/
theorem octagonCellIndex_injective (t₀ : Fin n) : Function.Injective (octagonCellIndex t₀) :=
  (octagonIndex t₀).injective.comp Sum.inr_injective

/-- A pair without `t₀` is one of the subdivision. -/
theorem IsPairFrame.octagonSubdivision {t : Fin n} {ρ : Perm (Fin 4)} (h : IsPairFrame g t ρ)
    (h₀ : ¬IsPairTetrahedron g t₀) :
    IsPairFrame (octagonSubdivision g t₀ π) (Fin.castAdd 7 t) ρ := by
  have key : ∀ {u v : Fin n} {a b : Fin 4}, u ≠ t₀ → v ≠ t₀ → g.partner (u, a) = (v, b) →
      (NormalSurfaces.octagonSubdivision g t₀ π).partner (Fin.castAdd 7 u, a) =
          (Fin.castAdd 7 v, b) ∧
        (NormalSurfaces.octagonSubdivision g t₀ π).vertexMap (Fin.castAdd 7 u, a) =
          g.vertexMap (u, a) := by
    intro u v a b hu hv he
    obtain ⟨h1, h2⟩ := octagonSubdivision_outer g t₀ π (u, a)
    simp only [octagonFace, octagonFrame, he, if_neg hu, if_neg hv] at h1 h2
    exact ⟨h1, by simpa using h2⟩
  have ht : t ≠ t₀ := fun e => h₀ (e ▸ ⟨ρ, h⟩)
  obtain ⟨s₁, σ₁, -, hσ₁, h5', -⟩ := h.exists_across
  obtain ⟨h1, h2, s', σ', hne', h3, h4, h5, h6⟩ := h
  have hs : s' ≠ t₀ := fun e => h₀ ⟨σ₁, by
    rw [← e, show s' = s₁ from congrArg Prod.fst (h5.symm.trans h5')]
    exact hσ₁⟩
  obtain ⟨a1, a2⟩ := key ht ht h1
  obtain ⟨b1, b2⟩ := key hs hs h3
  obtain ⟨c1, c2⟩ := key ht hs h5
  exact ⟨a1, a2.trans h2, Fin.castAdd 7 s', σ',
    fun e => hne' (Fin.castAdd_injective n 7 e), b1, b2.trans h4, c1, c2.trans h6⟩

/-- A face whose chain passes two deleted tetrahedra. -/
theorem crushed_partner_two {z : Fin n × Fin 10 → ℕ} {i j : Fin (survivors z).card}
    {a b : Fin 4} {u v : Fin n × Fin 4} {p q : Fin 3} (hu : g.partner (survivorEmb z i, a) = u)
    (hp : squareTypes z u.1 = some p) (hv : g.partner (u.1, squareMate p u.2) = v)
    (hq : squareTypes z v.1 = some q)
    (hj : g.partner (v.1, squareMate q v.2) = (survivorEmb z j, b)) :
    (crushed g z).partner (i, a) = (j, b) ∧
      (crushed g z).vertexMap (i, a) = g.vertexMap (v.1, squareMate q v.2) *
        swap v.2 (squareMate q v.2) * (g.vertexMap (u.1, squareMate p u.2) *
          swap u.2 (squareMate p u.2)) * g.vertexMap (survivorEmb z i, a) := by
  set f : Survivor (squareTypes z) × Fin 4 := ((survivorEquiv z).symm i, a)
  have e1 : chainStep g (squareTypes z) u = v := by
    simp [chainStep, chainTurn, hp, hv]
  have e2 : chainStep g (squareTypes z) v = (survivorEmb z j, b) := by
    simp [chainStep, chainTurn, hq, hj]
  have hf : g.partner (f.1.1, f.2) = u := hu
  have hu' : g.partner (((survivorEquiv z).symm i).1, a) = u := hu
  have hlen : chainLength g f = 2 := by
    refine (Nat.find_eq_iff _).2 ⟨?_, fun m hm => ?_⟩
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_zero_apply,
        hf, e1, e2]
      exact squareTypes_survivorEmb j
    · rw [hf]
      obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
      · simp [hp]
      · simp [e1, hq]
  constructor
  · refine Prod.ext (survivorEmb_injective ?_) ?_ <;>
      simp [crushed, TetrahedralGluing.reindex, crush, crushPartner, f, hlen, hu', e1, e2,
        survivorEmb]
  · simp [crushed, TetrahedralGluing.reindex, crush, crushMap, iterMap, stepMap, turnMap,
      chainTurn, f, hlen, hu', hp, hq, e1, survivorEmb, mul_assoc]

variable {z : Fin (n + 7) × Fin 10 → ℕ}

/-- **Crushing makes two pairs of the four tetrahedra at the old edges.** -/
theorem isPairFrame_crushed_octagon
    (hcore : ∀ k : Fin 8, k.val < 4 → squareTypes z (octagonCellIndex t₀ k) = none)
    (haxis : ∀ k : Fin 8, 4 ≤ k.val →
      squareTypes z (octagonCellIndex t₀ k) = some (axisType k))
    {i : Fin (survivors z).card} {k : Fin 8} (hk : k.val < 4)
    (hi : survivorEmb z i = octagonCellIndex t₀ k) :
    IsPairFrame (crushed (octagonSubdivision g t₀ π) z) i (cellFrame k) := by
  have table : ∀ k : Fin 8, k.val < 4 →
      ((cellMate k).val < 4 ∧ cellMate k ≠ k ∧
        octagonNeighbour k (cellFrame k 3) = some (cellMate k, cellFrame (cellMate k) 3) ∧
        swap (cellFrame k 3) (cellFrame (cellMate k) 3) =
          cellFrame (cellMate k) * (cellFrame k)⁻¹) ∧
      ∃ l r : Fin 8, ∃ c d : Fin 4, 4 ≤ l.val ∧ 4 ≤ r.val ∧
        octagonNeighbour k (cellFrame k 1) = some (l, c) ∧
        octagonNeighbour l (squareMate (axisType l) c) = some (r, d) ∧
        octagonNeighbour r (squareMate (axisType r) d) = some (k, cellFrame k 2) ∧
        swap (squareMate (axisType r) d) (cellFrame k 2) * swap d (squareMate (axisType r) d) *
          (swap (squareMate (axisType l) c) d * swap c (squareMate (axisType l) c)) *
            swap (cellFrame k 1) c = swap (cellFrame k 1) (cellFrame k 2) := by
    decide +kernel
  have hfold : ∀ {k : Fin 8}, k.val < 4 → ∀ {i : Fin (survivors z).card},
      survivorEmb z i = octagonCellIndex t₀ k →
        (crushed (octagonSubdivision g t₀ π) z).partner (i, cellFrame k 1) =
            (i, cellFrame k 2) ∧
          (crushed (octagonSubdivision g t₀ π) z).vertexMap (i, cellFrame k 1) =
            swap (cellFrame k 1) (cellFrame k 2) := by
    intro k hk i hi
    obtain ⟨-, l, r, c, d, hl, hr, e1, e2, e3, e4⟩ := table k hk
    obtain ⟨p1, v1⟩ := octagonSubdivision_inner g t₀ π e1
    obtain ⟨p2, v2⟩ := octagonSubdivision_inner g t₀ π e2
    obtain ⟨p3, v3⟩ := octagonSubdivision_inner g t₀ π e3
    obtain ⟨h1, h2⟩ := crushed_partner_two (g := octagonSubdivision g t₀ π) (i := i) (j := i)
      (b := cellFrame k 2) (hi ▸ p1) (haxis l hl) p2 (haxis r hr) (hi ▸ p3)
    refine ⟨h1, h2.trans ?_⟩
    rw [hi, v1, v2, v3]
    exact e4
  obtain ⟨⟨hm, hne, e, hperm⟩, -⟩ := table k hk
  obtain ⟨j, hj⟩ := exists_survivorEmb_eq (hcore (cellMate k) hm)
  obtain ⟨p, v⟩ := octagonSubdivision_inner g t₀ π e
  obtain ⟨q1, q2⟩ := crushed_partner_eq (g := octagonSubdivision g t₀ π) (x := z) (i := i) (j := j)
    (a := cellFrame k 3) (by rw [hi, hj]; exact p)
  refine ⟨(hfold hk hi).1, (hfold hk hi).2, j, cellFrame (cellMate k), fun e' => hne ?_,
    (hfold hm hj).1, (hfold hm hj).2, q1, ?_⟩
  · exact octagonCellIndex_injective t₀ (by rw [← hi, ← hj, e'])
  · rw [q2, hi, v, hperm]

variable {x : Fin n × Fin 10 → ℕ}

/-- **An octagon step lowers the tetrahedra outside pairs.** -/
theorem pairMeasure_crushed_octagon_lt (h₀ : ¬IsPairTetrahedron g t₀)
    (hx : ∀ t, IsPairTetrahedron g t → squareTypes x t = none)
    (hsupp : ∀ p, z p ≠ 0 → octagonCoordinates t₀ π x p ≠ 0)
    (haxis : ∀ k : Fin 8, 4 ≤ k.val → squareTypes z (octagonCellIndex t₀ k) ≠ none) :
    pairMeasure (crushed (octagonSubdivision g t₀ π) z) < pairMeasure g := by
  classical
  have hterm : ∀ (k : Fin 8) (j : Fin 3), octagonTerms k ⟨j.val + 4, by omega⟩ ≠ ∅ →
      4 ≤ k.val ∧ j = axisType k := by decide +kernel
  have hsquare : ∀ (k : Fin 8) (j : Fin 3),
      z (octagonCellIndex t₀ k, ⟨j.val + 4, by omega⟩) ≠ 0 → 4 ≤ k.val ∧ j = axisType k := by
    intro k j hz
    refine hterm k j fun e => hsupp _ hz ?_
    rw [octagonCoordinates_octagonCellIndex, e, Finset.sum_empty]
  have hsome : ∀ {t : Fin (n + 7)} {j : Fin 3}, squareTypes z t = some j →
      z (t, ⟨j.val + 4, by omega⟩) ≠ 0 := fun h => by
    simpa using List.find?_some h
  have hcore : ∀ k : Fin 8, k.val < 4 → squareTypes z (octagonCellIndex t₀ k) = none :=
    fun k hk => squareTypes_eq_none_iff.2 fun j => by_contra fun h =>
      absurd (hsquare k j h).1 (by omega)
  have haxis' : ∀ k : Fin 8, 4 ≤ k.val →
      squareTypes z (octagonCellIndex t₀ k) = some (axisType k) := fun k hk => by
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (haxis k hk)
    rw [hj, (hsquare k j (hsome hj)).2]
  have hold : ∀ t, IsPairTetrahedron g t →
      squareTypes z (Fin.castAdd 7 t) = none := fun t ht => squareTypes_eq_none_iff.2 fun j =>
    by_contra fun h => hsupp _ h (by
      rw [octagonCoordinates_castAdd fun e => h₀ (by rw [← e]; exact ht)]
      exact squareTypes_eq_none_iff.1 (hx t ht) j)
  let S := Finset.univ.filter fun i =>
    ¬IsPairTetrahedron (crushed (octagonSubdivision g t₀ π) z) i
  have hS : ∀ i ∈ S, ∃ t, t ≠ t₀ ∧ ¬IsPairTetrahedron g t ∧
      survivorEmb z i = Fin.castAdd 7 t := by
    intro i hi
    have hi' := (Finset.mem_filter.1 hi).2
    obtain ⟨⟨t, ht⟩ | k, he⟩ := (octagonIndex t₀).surjective (survivorEmb z i)
    · refine ⟨t, ht, fun hp => hi' ?_, he.symm⟩
      obtain ⟨ρ, hρ⟩ := hp
      obtain ⟨s, σ, -, hσ, h5, -⟩ := hρ.exists_across
      have hst : s ≠ t₀ := fun e => h₀ (by rw [← e]; exact ⟨σ, hσ⟩)
      obtain ⟨o1, -⟩ := octagonSubdivision_outer g t₀ π (t, ρ 3)
      simp only [octagonFace, if_neg ht, h5, if_neg hst] at o1
      refine ⟨ρ, IsPairFrame.crushed (he ▸ hρ.octagonSubdivision h₀) ?_⟩
      rw [← he]
      exact (congrArg (squareTypes z) (congrArg Prod.fst o1)).trans (hold s ⟨σ, hσ⟩)
    · have hk : k.val < 4 := by
        by_contra hk
        exact haxis k (by omega)
          ((congrArg (squareTypes z) he).trans (squareTypes_survivorEmb i))
      exact absurd ⟨_, isPairFrame_crushed_octagon hcore haxis' hk he.symm⟩ hi'
  choose f hf₀ hf₁ hf₂ using hS
  calc pairMeasure (crushed (octagonSubdivision g t₀ π) z) = S.attach.card := by
        rw [Finset.card_attach]; rfl
    _ = (S.attach.image fun i => f i.1 i.2).card :=
        (Finset.card_image_of_injective _ fun i j h => Subtype.ext (survivorEmb_injective
          (by rw [hf₂ i.1 i.2, hf₂ j.1 j.2]; exact congrArg _ h))).symm
    _ ≤ ((Finset.univ.filter fun t => ¬IsPairTetrahedron g t).erase t₀).card :=
        Finset.card_le_card fun t ht => by
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ht
          exact Finset.mem_erase.2 ⟨hf₀ _ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, hf₁ _ _⟩⟩
    _ < pairMeasure g := Finset.card_erase_lt_of_mem
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, h₀⟩)

end NormalSurfaces
