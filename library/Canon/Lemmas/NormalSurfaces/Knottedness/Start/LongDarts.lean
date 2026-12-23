/-
The darts along the edges of the tetrahedra, named by face and edge.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.EdgeCrossing
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.FaceWeight

/-!
# Long darts by face and edge

A dart along an edge of a tetrahedron is named by the face of its hexagon and by its edge: each
face has one for each of its edges, and the two darts of a tetrahedron at one edge are flips of
one another. The finitely many cases of darts round a triangle and round a hexagon of one
tetrahedron are listed.

## Main definitions

* `IsStageData.edgeSet`, `IsStageData.faceOf`: edge and face of a long dart.
-/

namespace NormalSurfaces.Knottedness

open Equiv TruncatedTetrahedron PatternedComplex Stage

namespace TruncatedTetrahedron

/-- The vertex opposite to the hexagon of a dart along an edge. -/
def longOpposite (x : Dart) : Fin 4 := turnAbout (farEnd x) (turnAbout (farEnd x) x.1)

/-- A face has a dart along each of its edges. -/
theorem exists_long_opposite : ∀ a p q : Fin 4, p ≠ a → q ≠ a → p ≠ q →
    ∃ x : Dart, x.2.1 = x.2.2 ∧ longOpposite x = a ∧
      (x.1 = p ∧ farEnd x = q ∨ x.1 = q ∧ farEnd x = p) := by
  decide +kernel

/-- Darts along one edge are flips of one another, and equal in one hexagon. -/
theorem long_unique : ∀ x y : Dart, x.2.1 = x.2.2 → y.2.1 = y.2.2 →
    (y.1 = x.1 ∧ farEnd y = farEnd x ∨ y.1 = farEnd x ∧ farEnd y = x.1) →
    (y = x ∨ y = flip x) ∧ (longOpposite y = longOpposite x → y = x) := by
  decide +kernel

/-- The hexagon of a dart along an edge. -/
theorem region_of_long : ∀ x : Dart, x.2.1 = x.2.2 → region x = .hexagon (longOpposite x) := by
  decide +kernel

/-- The three darts round a triangle. -/
theorem triangle_rim : ∀ (x : Dart) (a : Fin 4), region x = .triangle a →
    x.2.1 ≠ x.2.2 ∧ (flip x).1 = x.1 ∧ farEnd x ≠ a ∧ farEnd (flip x) ≠ a ∧
      farEnd x ≠ farEnd (flip x) := by
  decide +kernel

/-- Three rim steps lead round a triangle, passing different darts. -/
theorem triangle_cycle : ∀ (x : Dart) (a : Fin 4), region x = .triangle a →
    (fun y => rot (flip y))^[3] x = x ∧
      ∀ i < 3, ∀ j < 3, (fun y => rot (flip y))^[i] x = (fun y => rot (flip y))^[j] x → i = j := by
  decide +kernel

/-- Each pair of other ends has one dart round a triangle, and in either order. -/
theorem exists_triangle_ends : ∀ k p q r : Fin 4, [k, p, q, r].Nodup →
    ∃ x : Dart, region x = .triangle k ∧
      (farEnd x = p ∧ farEnd (flip x) = q ∧ farEnd (flip (rot (flip x))) = r ∨
        farEnd x = r ∧ farEnd (flip x) = q ∧ farEnd (flip (rot (flip x))) = p) := by
  decide +kernel

/-- A dart round a triangle is known by the far ends at its two ends. -/
theorem triangle_unique : ∀ x y : Dart, region x = .triangle x.1 ∧ region y = .triangle y.1 ∧
    x.1 = y.1 →
    (farEnd x = farEnd y ∧ farEnd (flip x) = farEnd (flip y) ∨
      farEnd x = farEnd (flip y) ∧ farEnd (flip x) = farEnd y) → x = y := by
  decide +kernel

/-- Six rim steps lead round a hexagon, passing different darts. -/
theorem hexagon_cycle : ∀ (x : Dart) (a : Fin 4), region x = .hexagon a →
    (fun y => rot (flip y))^[6] x = x ∧
      ∀ i < 6, ∀ j < 6, (fun y => rot (flip y))^[i] x = (fun y => rot (flip y))^[j] x → i = j := by
  decide +kernel

/-- From a long dart on every second dart round a hexagon is long. -/
theorem hexagon_long : ∀ (x : Dart) (a : Fin 4), region x = .hexagon a → x.2.1 = x.2.2 →
    (let N := fun y => rot (flip y)
    (N^[2] x).2.1 = (N^[2] x).2.2 ∧ (N^[4] x).2.1 = (N^[4] x).2.2 ∧
      (N x).2.1 ≠ (N x).2.2 ∧ (N^[3] x).2.1 ≠ (N^[3] x).2.2 ∧
        (N^[5] x).2.1 ≠ (N^[5] x).2.2) := by
  decide +kernel

/-- The long darts round a hexagon follow the edges of its face. -/
theorem hexagon_ends : ∀ (x : Dart) (a : Fin 4), region x = .hexagon a → x.2.1 = x.2.2 →
    (let N := fun y => rot (flip y)
    farEnd x = (N^[2] x).1 ∧ farEnd (N^[2] x) = (N^[4] x).1 ∧ farEnd (N^[4] x) = x.1 ∧
      ∀ j, j ≠ a → j = x.1 ∨ j = farEnd x ∨ j = (N^[4] x).1) := by
  decide +kernel

/-- Beside a triangle the far end lies on the face of the hexagon. -/
theorem farEnd_ne_of_short : ∀ (x : Dart) (c : Fin 4), region (flip x) = .hexagon c →
    region x = .triangle x.1 → farEnd x ≠ c := by
  decide +kernel

end TruncatedTetrahedron

namespace IsStageData

variable {V : Type*} [DecidableEq V] {n : ℕ} {v : Fin n → Fin 4 → V} (h : IsStageData v)

variable (v) in
/-- The ends of the edge of a dart. -/
def edgeSet (d : Fin (n * 36)) : Finset V := {tailVertex v d, farVertex v d}

/-- The face opposite to which a long dart has its hexagon. -/
def facePlace (d : Fin (n * 36)) : Fin n × Fin 4 :=
  ((dartEquiv n d).1, longOpposite (dartEquiv n d).2)

variable (v) in
/-- The vertices of the face of a long dart. -/
def faceOf (d : Fin (n * 36)) : Finset V := faceSet v (facePlace d)

/-- The kinds of long darts. -/
theorem kindOf_eq_of_long {d : Fin (n * 36)} (hd : IsLong n d) :
    kindOf v (dartEquiv n d) =
      if (partner v (facePlace d)).isSome then .glued else .lake := by
  simp only [kindOf, region_of_long _ hd]
  rfl

/-- The vertex set of the face of a dart holds its edge. -/
theorem edgeSet_subset_faceOf {d : Fin (n * 36)} (hd : IsLong n d) :
    edgeSet v d ⊆ faceOf v d := by
  obtain ⟨hx, hy, -⟩ := ne_of_region_eq_hexagon _ _ (region_of_long _ hd)
  simp only [edgeSet, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  exact ⟨Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hx, Finset.mem_univ _⟩),
    Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hy, Finset.mem_univ _⟩)⟩

/-- A dart is along an edge with two different ends. -/
theorem card_edgeSet (h : IsStageData v) (d : Fin (n * 36)) : (edgeSet v d).card = 2 :=
  Finset.card_pair fun e => Fin.succAbove_ne _ _ ((h.injective _ e).symm)

/-- The edge is that of the flipped dart. -/
theorem edgeSet_reverse {d : Fin (n * 36)} (hd : IsLong n d) :
    edgeSet v (reverse n d) = edgeSet v d := by
  simp only [edgeSet, (ends_reverse hd).1, (ends_reverse hd).2]
  exact Finset.pair_comm _ _

/-- The edge is that of the glued dart. -/
theorem edgeSet_gluePerm {d : Fin (n * 36)} (hk : kindOf v (dartEquiv n d) = .glued)
    (hd : IsLong n d) : edgeSet v (gluePerm h d) = edgeSet v d := by
  simp only [edgeSet, (h.ends_gluePerm hk hd).1, (h.ends_gluePerm hk hd).2]
  exact Finset.pair_comm _ _

/-- Every edge of a face has a long dart in its hexagon. -/
theorem exists_long_of_subset {p : Fin n × Fin 4} {e : Finset V} (he : e ⊆ faceSet v p)
    (h2 : e.card = 2) : ∃ d, IsLong n d ∧ facePlace d = p ∧ edgeSet v d = e := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 h2
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (he (Finset.mem_insert_self _ _))
  obtain ⟨j, hj, rfl⟩ :=
    Finset.mem_image.1 (he (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  obtain ⟨z, hz, hop, hends⟩ := exists_long_opposite p.2 i j (Finset.mem_erase.1 hi).1
    (Finset.mem_erase.1 hj).1 fun e => hxy (congrArg _ e)
  refine ⟨(dartEquiv n).symm (p.1, z), by simpa [IsLong] using hz, by simp [facePlace, hop], ?_⟩
  rcases hends with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;>
    simp [edgeSet, tailVertex, oldVertex, farVertex, e₁, e₂, Finset.pair_comm]

include h in
/-- Long darts of one tetrahedron at one edge. -/
theorem eq_or_eq_reverse {d d' : Fin (n * 36)} (hd : IsLong n d) (hd' : IsLong n d')
    (hc : (dartEquiv n d').1 = (dartEquiv n d).1) (he : edgeSet v d' = edgeSet v d) :
    (d' = d ∨ d' = reverse n d) ∧ (facePlace d' = facePlace d → d' = d) := by
  have hm₁ : tailVertex v d' ∈ edgeSet v d := he ▸ Finset.mem_insert_self _ _
  have hm₂ : farVertex v d' ∈ edgeSet v d :=
    he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hne : (dartEquiv n d').2.1 ≠ farEnd (dartEquiv n d').2 := (Fin.succAbove_ne _ _).symm
  simp only [edgeSet, Finset.mem_insert, Finset.mem_singleton, tailVertex, oldVertex, farVertex,
    hc, (h.injective _).eq_iff] at hm₁ hm₂
  obtain ⟨h₁, h₂⟩ := long_unique (dartEquiv n d).2 (dartEquiv n d').2 hd hd' (by
    rcases hm₁ with e₁ | e₁ <;> rcases hm₂ with e₂ | e₂
    · exact absurd (e₁.trans e₂.symm) hne
    · exact Or.inl ⟨e₁, e₂⟩
    · exact Or.inr ⟨e₁, e₂⟩
    · exact absurd (e₁.trans e₂.symm) hne)
  refine ⟨h₁.imp (fun e => (dartEquiv n).injective (Prod.ext hc e)) fun e =>
    (dartEquiv n).injective ?_, fun e => (dartEquiv n).injective (Prod.ext hc
      (h₂ (congrArg Prod.snd e)))⟩
  rw [dartEquiv_lift]
  exact Prod.ext hc e

/-- The gluing of a long dart goes to the matched face. -/
theorem facePlace_gluePerm {d : Fin (n * 36)} (hk : kindOf v (dartEquiv n d) = .glued)
    (hd : IsLong n d) : Matched v (facePlace d) (facePlace (gluePerm h d)) := by
  obtain ⟨a, q, hr, e⟩ := exists_matched_of_kind h hk
  obtain ⟨-, h₂, h₃⟩ := glueFun_of_matched h hr e
  have ha : a = (facePlace d).2 := Region.hexagon.inj (hr.symm.trans (region_of_long _ hd))
  have hq : facePlace (gluePerm h d) = q := by
    refine Prod.ext ?_ ?_
    · simp only [facePlace, dartEquiv_gluePerm, h₂]
    · refine Region.hexagon.inj ((region_of_long _ (h.isLong_gluePerm hk hd)).symm.trans ?_)
      rw [dartEquiv_gluePerm, h₂]
      exact h₃
  rw [hq]
  subst ha
  exact e

/-- A step along an old rim is a step or two along the new one. -/
theorem sameRegion_oldDart_next (d : Fin (n * 36)) :
    h.start.SameRegion (h.oldDart d) (h.oldDart (turn n (reverse n d))) := by
  have e : ∀ u, h.start.next (truncEquiv (C := stage v h) (boundaryBridge v) u) =
      (truncEquiv (C := stage v h) (boundaryBridge v)
        (truncNext (isTruncatable_boundaryBridge h) u) : Fin h.start.size) :=
    truncate_next _
  by_cases hb : boundaryBridge v (turn n (turn n (reverse n d))) = true
  · have : h.start.next (h.start.next (h.oldDart d)) = h.oldDart (turn n (reverse n d)) := by
      rw [show h.oldDart d = (truncEquiv (C := stage v h) (boundaryBridge v) (.old d) :
        Fin h.start.size) from rfl, e, e]
      show truncEquiv _ (truncNext _ (truncNext _ _)) = truncEquiv _ _
      rw [show truncNext (isTruncatable_boundaryBridge h) (TruncDart.old (C := stage v h) d) =
        .back ⟨turn n (turn n (reverse n d)), hb⟩ from dif_pos hb]
      exact congrArg (fun z => truncEquiv (C := stage v h) (boundaryBridge v) (TruncDart.old z))
        ((stage v h).rot_rot_rot (turn n (reverse n d)))
    rw [← this]
    exact Perm.sameCycle_apply_right.2
      (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _))
  · have : h.start.next (h.oldDart d) = h.oldDart (turn n (reverse n d)) :=
      (e _).trans (congrArg _ (dif_neg hb))
    rw [← this]
    exact Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)

/-- **Long darts at one face lie in one region of the first stage.** -/
theorem sameRegion_oldDart {d d' : Fin (n * 36)} (hd : IsLong n d) (hd' : IsLong n d')
    (hp : facePlace d' = facePlace d) : h.start.SameRegion (h.oldDart d) (h.oldDart d') := by
  obtain ⟨k, hk⟩ := exists_next_pow_eq (dartEquiv n d).2 (dartEquiv n d').2 (by
    rw [region_of_long _ hd, region_of_long _ hd']
    exact congrArg Region.hexagon (congrArg Prod.snd hp).symm)
  have key : ∀ j, dartEquiv n ((fun e => turn n (reverse n e))^[j] d) =
      ((dartEquiv n d).1, (⇑(TruncatedTetrahedron.rot * TruncatedTetrahedron.flip))^[j]
        (dartEquiv n d).2) ∧
      h.start.SameRegion (h.oldDart d) (h.oldDart ((fun e => turn n (reverse n e))^[j] d)) := by
    intro j
    induction j with
    | zero => exact ⟨rfl, Perm.SameCycle.refl _ _⟩
    | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine ⟨?_, ih.2.trans (h.sameRegion_oldDart_next _)⟩
      rw [dartEquiv_lift, dartEquiv_lift, ih.1]
      rfl
  obtain ⟨e, hs⟩ := key k.1
  rw [hk] at e
  have : (fun e => turn n (reverse n e))^[k.1] d = d' :=
    (dartEquiv n).injective (e.trans (Prod.ext (congrArg Prod.fst hp).symm rfl))
  rwa [this] at hs

/-- A cochain has one value on the long darts at a face. -/
theorem cross_oldDart_eq {H : Type*} [Group H] (c : h.start.Cochain H) {d d' : Fin (n * 36)}
    (hd : IsLong n d) (hd' : IsLong n d') (hp : facePlace d' = facePlace d) :
    c.cross (h.oldDart d') = c.cross (h.oldDart d) := by
  obtain ⟨k, hk⟩ := (h.sameRegion_oldDart hd hd' hp).exists_nat_pow_eq
  rw [← hk]
  clear hk
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Perm.mul_apply, c.cross_next, ih]

/-- The region of a long dart holds the vertices of its face. -/
theorem regionSet_oldDart {d : Fin (n * 36)} (hd : IsLong n d) :
    h.regionSet (h.oldDart d) = faceOf v d := by
  simp only [regionSet, oldDart, symm_apply_apply]
  show rimVertices.regionVertices v d = _
  simp only [rimVertices.regionVertices, region_of_long _ hd]
  rfl

end IsStageData

end NormalSurfaces.Knottedness
