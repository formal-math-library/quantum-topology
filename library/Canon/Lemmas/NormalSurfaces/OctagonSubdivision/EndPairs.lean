/-
The vertices and edges of an octagon subdivision.
-/
import Canon.Lemmas.NormalSurfaces.OctagonSubdivision.Gluing
import Canon.Lemmas.NormalSurface.Gluing.EdgeClasses
import Canon.Lemmas.Topology.TetrahedralGluing.Replacement

/-!
# The end pairs of an octagon subdivision

An end pair inside the eight tetrahedra is fixed by the names of its two ends: two old names give
an end pair of the cut tetrahedron, and with a new name it is the only one of its class.  Hence
the classes of end pairs of the subdivision are those of the gluing and the ordered pairs of names
with a new name among them.

## Main results

* `NormalSurfaces.endPair_octagonCellIndex`: inside the eight the class depends on the names.
* `NormalSurfaces.octagonLift`, `NormalSurfaces.octagonLower`: the two maps of classes.
* `NormalSurfaces.octagonEdgeEquiv`: the classes of oriented edges.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces

open Equiv TetrahedralGluing TetrahedralGluing.Patch

variable {n : ℕ} (g : TetrahedralGluing (Fin n)) (t₀ : Fin n) (π : Perm (Fin 4))

/-- A tetrahedron of the eight and two of its corners with given names. -/
def octagonSlot (u v : Fin 6) : Fin 8 × Fin 4 × Fin 4 :=
  (((List.finRange 8).flatMap fun k => (List.finRange 4).flatMap fun i =>
    (List.finRange 4).map fun j => (k, i, j)).find? fun x =>
      octagonName x.1 x.2.1 = u ∧ octagonName x.1 x.2.2 = v).getD (0, 0, 0)

/-- Every ordered pair of names has such corners. -/
theorem octagonName_octagonSlot : ∀ u v : Fin 6,
    octagonName (octagonSlot u v).1 (octagonSlot u v).2.1 = u ∧
      octagonName (octagonSlot u v).1 (octagonSlot u v).2.2 = v := by
  decide +kernel

/-- The class of the end pairs with given names. -/
def nameClass (u v : Fin 6) : (octagonSubdivision g t₀ π).EndPair :=
  (octagonSubdivision g t₀ π).endPair (octagonCellIndex t₀ (octagonSlot u v).1, (octagonSlot u v).2)

/-- A step across an inner face keeps the class. -/
theorem endPair_innerNext {x y : Fin 8 × Fin 4 × Fin 4} (h : y ∈ octagonPatch.innerNext x) :
    (octagonSubdivision g t₀ π).endPair (octagonCellIndex t₀ y.1, y.2) =
      (octagonSubdivision g t₀ π).endPair (octagonCellIndex t₀ x.1, x.2) := by
  simp only [innerNext, List.mem_filterMap] at h
  obtain ⟨a, -, ha⟩ := h
  split_ifs at ha with h'
  push Not at h'
  cases hk : octagonNeighbour x.1 a with
  | none => simp [octagonPatch, hk] at ha
  | some jb =>
    obtain ⟨j, b⟩ := jb
    simp [octagonPatch, hk] at ha
    obtain ⟨h1, h2⟩ := octagonSubdivision_inner g t₀ π hk
    have := (octagonSubdivision g t₀ π).endPair_map (t := octagonCellIndex t₀ x.1) h'.1 h'.2
    rw [h1, h2] at this
    rw [← ha]
    exact this

/-- Near end pairs of the eight have one class. -/
theorem endPair_of_innerNear : ∀ {m : ℕ} {x y : Fin 8 × Fin 4 × Fin 4},
    octagonPatch.InnerNear m x y →
      (octagonSubdivision g t₀ π).endPair (octagonCellIndex t₀ x.1, x.2) =
        (octagonSubdivision g t₀ π).endPair (octagonCellIndex t₀ y.1, y.2)
  | 0, _, _, h => by rw [show _ = _ from h]
  | _ + 1, _, _, .inl h => by rw [h]
  | _ + 1, _, _, .inr ⟨_, hz, h⟩ =>
    (endPair_innerNext g t₀ π hz).symm.trans (endPair_of_innerNear h)

/-- End pairs of the eight with the same names are near. -/
theorem innerNear_octagonSlot : ∀ k i j,
    octagonPatch.InnerNear 4 (k, i, j) (octagonSlot (octagonName k i) (octagonName k j)) := by
  decide +kernel

/-- Inside the eight the class of an end pair is that of its names. -/
theorem endPair_octagonCellIndex (k : Fin 8) (i j : Fin 4) :
    (octagonSubdivision g t₀ π).endPair (octagonCellIndex t₀ k, i, j) =
      nameClass g t₀ π (octagonName k i) (octagonName k j) :=
  endPair_of_innerNear g t₀ π (innerNear_octagonSlot k i j)

/-- The tetrahedron at a port has the old names. -/
theorem octagonName_octagonPortCell : ∀ {l i : Fin 4}, i ≠ l →
    octagonName (octagonPortCell l) i = i.castLE (by norm_num) := by
  decide

/-- An end pair of the gluing as one of the subdivision. -/
def liftPair (x : Fin n × Fin 4 × Fin 4) : (octagonSubdivision g t₀ π).EndPair :=
  if x.1 = t₀ then
    nameClass g t₀ π ((π⁻¹ x.2.1).castLE (by norm_num)) ((π⁻¹ x.2.2).castLE (by norm_num))
  else (octagonSubdivision g t₀ π).endPair (Fin.castAdd 7 x.1, x.2)

/-- An end pair in a face of the gluing, as seen in the face it becomes. -/
theorem liftPair_eq_octagonFace (f : Fin n × Fin 4) {i j : Fin 4} (hi : f.2 ≠ i) (hj : f.2 ≠ j) :
    liftPair g t₀ π (f.1, i, j) = (octagonSubdivision g t₀ π).endPair
      ((octagonFace t₀ π f).1, octagonFrame t₀ π f.1 i, octagonFrame t₀ π f.1 j) := by
  by_cases h : f.1 = t₀
  · simp only [liftPair, octagonFace, octagonFrame, h, if_true]
    rw [endPair_octagonCellIndex, octagonName_octagonPortCell (π⁻¹.injective.ne hi.symm),
      octagonName_octagonPortCell (π⁻¹.injective.ne hj.symm)]
  · simp [liftPair, octagonFace, octagonFrame, h]

/-- The classes of the gluing as classes of the subdivision. -/
def octagonLift : g.EndPair → (octagonSubdivision g t₀ π).EndPair :=
  Quot.lift (liftPair g t₀ π) fun x y hxy => by
    obtain ⟨a, hi, hj, rfl⟩ := hxy
    obtain ⟨h1, h2⟩ := octagonSubdivision_outer g t₀ π (x.1, a)
    have hne : ∀ k, a ≠ k → (g.partner (x.1, a)).2 ≠ g.vertexMap (x.1, a) k := fun k hk =>
      g.vertexMap_self (x.1, a) ▸ (g.vertexMap (x.1, a)).injective.ne hk
    have hlab : ∀ f : Fin n × Fin 4, (octagonFace t₀ π f).2 = octagonFrame t₀ π f.1 f.2 :=
      fun f => by by_cases h : f.1 = t₀ <;> simp [octagonFace, octagonFrame, h]
    rw [liftPair_eq_octagonFace g t₀ π (g.partner (x.1, a)) (hne _ hi) (hne _ hj),
      show x = ((x.1, a).1, x.2.1, x.2.2) from rfl,
      liftPair_eq_octagonFace g t₀ π (x.1, a) hi hj]
    have := (octagonSubdivision g t₀ π).endPair_map (t := (octagonFace t₀ π (x.1, a)).1)
      (a := (octagonFace t₀ π (x.1, a)).2) (i := octagonFrame t₀ π x.1 x.2.1)
      (j := octagonFrame t₀ π x.1 x.2.2)
      (by rw [hlab]; exact (octagonFrame t₀ π x.1).injective.ne hi)
      (by rw [hlab]; exact (octagonFrame t₀ π x.1).injective.ne hj)
    rw [h1, h2] at this
    simpa using this.symm

/-- The lift of a class, at a representative. -/
theorem octagonLift_endPair (x : Fin n × Fin 4 × Fin 4) :
    octagonLift g t₀ π (g.endPair x) = liftPair g t₀ π x :=
  rfl

/-- The class of the gluing at two names, or the names themselves. -/
def lowerNames (u v : Fin 6) : g.EndPair ⊕ (Fin 6 × Fin 6) :=
  if h : u.val < 4 ∧ v.val < 4 then .inl (g.endPair (t₀, π ⟨u, h.1⟩, π ⟨v, h.2⟩)) else .inr (u, v)

/-- The class of the gluing or the names at an end pair of the subdivision. -/
def lowerPair (y : Fin (n + 7) × Fin 4 × Fin 4) : g.EndPair ⊕ (Fin 6 × Fin 6) :=
  match (octagonIndex t₀).symm y.1 with
  | .inl t => .inl (g.endPair (t.1, y.2))
  | .inr k => lowerNames g t₀ π (octagonName k y.2.1) (octagonName k y.2.2)

/-- The value inside the eight. -/
theorem lowerPair_octagonCellIndex (k : Fin 8) (i j : Fin 4) :
    lowerPair g t₀ π (octagonCellIndex t₀ k, i, j) =
      lowerNames g t₀ π (octagonName k i) (octagonName k j) := by
  have h : (octagonIndex t₀).symm (octagonCellIndex t₀ k) = .inr k :=
    (octagonIndex t₀).symm_apply_apply (.inr k)
  simp [lowerPair, h]

/-- The value off the eight. -/
theorem lowerPair_castAdd {t : Fin n} (h : t ≠ t₀) (i j : Fin 4) :
    lowerPair g t₀ π (Fin.castAdd 7 t, i, j) = .inl (g.endPair (t, i, j)) := by
  have h' : (octagonIndex t₀).symm (Fin.castAdd 7 t) = .inl ⟨t, h⟩ :=
    (octagonIndex t₀).symm_apply_apply (.inl ⟨t, h⟩)
  simp [lowerPair, h']

/-- Two old names. -/
theorem lowerNames_castLE (i j : Fin 4) :
    lowerNames g t₀ π (i.castLE (by norm_num)) (j.castLE (by norm_num)) =
      .inl (g.endPair (t₀, π i, π j)) := by
  simp [lowerNames]

/-- A face that comes from the gluing has its end pairs there. -/
theorem lowerPair_octagonFace (f : Fin n × Fin 4) {i j : Fin 4} (hi : f.2 ≠ i) (hj : f.2 ≠ j) :
    lowerPair g t₀ π
      ((octagonFace t₀ π f).1, octagonFrame t₀ π f.1 i, octagonFrame t₀ π f.1 j) =
        .inl (g.endPair (f.1, i, j)) := by
  by_cases h : f.1 = t₀
  · simp only [octagonFace, octagonFrame, h, if_true, lowerPair_octagonCellIndex,
      octagonName_octagonPortCell (π⁻¹.injective.ne hi.symm),
      octagonName_octagonPortCell (π⁻¹.injective.ne hj.symm), lowerNames_castLE]
    simp
  · simp [octagonFace, octagonFrame, h, lowerPair_castAdd]

/-- Every face of the subdivision is an inner one or comes from the gluing. -/
theorem exists_octagonFace_eq (F : Fin (n + 7) × Fin 4) :
    (∃ f, octagonFace t₀ π f = F) ∨
      ∃ k, octagonCellIndex t₀ k = F.1 ∧ (octagonNeighbour k F.2).isSome := by
  obtain ⟨s, a⟩ := F
  obtain ⟨⟨t, ht⟩ | k, rfl⟩ := (octagonIndex t₀).surjective s
  · exact Or.inl ⟨(t, a), by simp [octagonFace, ht, octagonIndex]⟩
  · cases hk : octagonNeighbour k a with
    | some jb => exact Or.inr ⟨k, rfl, by simp [hk]⟩
    | none =>
      have hport : ∀ k a, octagonNeighbour k a = none → k = octagonPortCell a := by decide
      refine Or.inl ⟨(t₀, π a), ?_⟩
      simp [octagonFace, hport k a hk, octagonIndex]

/-- Names are kept across inner faces. -/
theorem octagonName_swap : ∀ {k j : Fin 8} {a b i : Fin 4}, octagonNeighbour k a = some (j, b) →
    a ≠ i → octagonName j (swap a b i) = octagonName k i := by
  decide +kernel

/-- The classes of the subdivision as classes of the gluing or names. -/
def octagonLower : (octagonSubdivision g t₀ π).EndPair → g.EndPair ⊕ (Fin 6 × Fin 6) :=
  Quot.lift (lowerPair g t₀ π) fun x y hxy => by
    obtain ⟨a, hi, hj, rfl⟩ := hxy
    obtain ⟨s, i, j⟩ := x
    rcases exists_octagonFace_eq t₀ π (s, a) with ⟨f, hf⟩ | ⟨k, hk, hsome⟩
    · simp only [octagonFace] at hf
      have hF : octagonFace t₀ π f = (s, a) := hf
      have hlab : (octagonFace t₀ π f).2 = octagonFrame t₀ π f.1 f.2 := by
        by_cases h : f.1 = t₀ <;> simp [octagonFace, octagonFrame, h]
      obtain ⟨i, rfl⟩ := (octagonFrame t₀ π f.1).surjective i
      obtain ⟨j, rfl⟩ := (octagonFrame t₀ π f.1).surjective j
      obtain ⟨h1, h2⟩ := octagonSubdivision_outer g t₀ π f
      rw [hF] at h1 h2 hlab
      simp only at hi hj hlab ⊢
      rw [hlab, (octagonFrame t₀ π f.1).injective.ne_iff] at hi hj
      rw [h1, h2, show s = (octagonFace t₀ π f).1 by rw [hF],
        lowerPair_octagonFace g t₀ π f hi hj]
      simp only [Perm.coe_mul, Function.comp_apply, Perm.coe_inv, Equiv.symm_apply_apply]
      rw [lowerPair_octagonFace g t₀ π (g.partner f)
        (g.vertexMap_self f ▸ (g.vertexMap f).injective.ne hi)
        (g.vertexMap_self f ▸ (g.vertexMap f).injective.ne hj), g.endPair_map hi hj]
    · obtain ⟨⟨k', b⟩, hk'⟩ := Option.isSome_iff_exists.1 hsome
      simp only at hk hk'
      subst hk
      obtain ⟨h1, h2⟩ := octagonSubdivision_inner g t₀ π hk'
      simp only at hi hj ⊢
      rw [h1, h2, lowerPair_octagonCellIndex, lowerPair_octagonCellIndex,
        octagonName_swap hk' hi, octagonName_swap hk' hj]

/-- The value at a representative. -/
theorem octagonLower_endPair (y : Fin (n + 7) × Fin 4 × Fin 4) :
    octagonLower g t₀ π ((octagonSubdivision g t₀ π).endPair y) = lowerPair g t₀ π y :=
  rfl

/-- Lowering a class given by names. -/
theorem octagonLower_nameClass (u v : Fin 6) :
    octagonLower g t₀ π (nameClass g t₀ π u v) = lowerNames g t₀ π u v := by
  refine (lowerPair_octagonCellIndex g t₀ π (octagonSlot u v).1 (octagonSlot u v).2.1
    (octagonSlot u v).2.2).trans ?_
  rw [(octagonName_octagonSlot u v).1, (octagonName_octagonSlot u v).2]

/-- Lowering undoes lifting. -/
theorem octagonLower_octagonLift (C : g.EndPair) :
    octagonLower g t₀ π (octagonLift g t₀ π C) = .inl C := by
  obtain ⟨⟨t, i, j⟩, rfl⟩ := g.exists_endPair C
  by_cases h : t = t₀
  · simp [octagonLift_endPair, liftPair, h, octagonLower_nameClass, lowerNames_castLE]
  · simp [octagonLift_endPair, liftPair, h, octagonLower_endPair, lowerPair_castAdd]

/-- The names of an edge at a new point. -/
abbrev NewEdge : Type := {p : Fin 6 × Fin 6 // (4 ≤ p.1.val ∨ 4 ≤ p.2.val) ∧ p.1 ≠ p.2}

/-- The corners of an end pair of the eight differ exactly when the names do. -/
theorem octagonSlot_ne : ∀ {u v : Fin 6}, u ≠ v →
    (octagonSlot u v).2.1 ≠ (octagonSlot u v).2.2 := by
  decide +kernel

/-- Lifting keeps edges apart from vertices. -/
theorem tail_octagonLift_ne {C : g.EndPair} (hC : g.tail C ≠ C) :
    (octagonSubdivision g t₀ π).tail (octagonLift g t₀ π C) ≠ octagonLift g t₀ π C := by
  obtain ⟨o, ho⟩ := g.exists_edgeClass ⟨C, hC⟩
  obtain rfl : g.endPair o.1 = C := congrArg Subtype.val ho
  obtain ⟨⟨t, i, j⟩, hij⟩ := o
  intro e
  simp only [octagonLift_endPair, liftPair] at e
  split_ifs at e
  · exact octagonSlot_ne (fun e => hij (by simpa using π⁻¹.injective (Fin.castLE_injective _ e)))
      (((octagonSubdivision g t₀ π).isVertexPair_iff_of_eq e).1 rfl)
  · exact hij (((octagonSubdivision g t₀ π).isVertexPair_iff_of_eq e).1 rfl)

/-- The map of edges. -/
def octagonEdge : g.EdgeClass ⊕ NewEdge → (octagonSubdivision g t₀ π).EdgeClass
  | .inl C => ⟨octagonLift g t₀ π C.1, tail_octagonLift_ne g t₀ π C.2⟩
  | .inr p => (octagonSubdivision g t₀ π).edgeClass
      ⟨(octagonCellIndex t₀ (octagonSlot p.1.1 p.1.2).1, (octagonSlot p.1.1 p.1.2).2),
        octagonSlot_ne p.2.2⟩

/-- The classes of oriented edges of the subdivision are those of the gluing and the new ones. -/
theorem octagonEdge_bijective : Function.Bijective (octagonEdge g t₀ π) := by
  have hlow : ∀ E, octagonLower g t₀ π (octagonEdge g t₀ π E).1 =
      E.map Subtype.val Subtype.val := by
    rintro (C | p)
    · exact octagonLower_octagonLift g t₀ π C.1
    · refine (octagonLower_nameClass g t₀ π p.1.1 p.1.2).trans (dif_neg fun h => ?_)
      have := p.2.1
      omega
  refine ⟨fun E E' h => ?_, fun D => ?_⟩
  · refine Sum.map_injective.2 ⟨Subtype.val_injective, Subtype.val_injective⟩ ?_
    rw [← hlow, h, hlow]
  obtain ⟨⟨⟨s, i, j⟩, hij⟩, rfl⟩ := (octagonSubdivision g t₀ π).exists_edgeClass D
  obtain ⟨⟨t, ht⟩ | k, rfl⟩ := (octagonIndex t₀).surjective s
  · refine ⟨.inl (g.edgeClass ⟨(t, i, j), hij⟩), Subtype.ext ?_⟩
    simp [octagonEdge, edgeClass, octagonLift_endPair, liftPair, ht, octagonIndex]
  have hne : ∀ k i j, i ≠ j → octagonName k i ≠ octagonName k j := by decide +kernel
  have hval : ((octagonSubdivision g t₀ π).edgeClass
      ⟨(octagonIndex t₀ (.inr k), i, j), hij⟩).1 =
        nameClass g t₀ π (octagonName k i) (octagonName k j) :=
    endPair_octagonCellIndex g t₀ π k i j
  have hn : octagonName k i ≠ octagonName k j := hne k i j hij
  generalize octagonName k i = u at hval hn
  generalize octagonName k j = v at hval hn
  by_cases h : 4 ≤ u.val ∨ 4 ≤ v.val
  · exact ⟨.inr ⟨(u, v), h, hn⟩, Subtype.ext hval.symm⟩
  push Not at h
  refine ⟨.inl (g.edgeClass ⟨(t₀, π ⟨u, h.1⟩, π ⟨v, h.2⟩), π.injective.ne fun e => hn ?_⟩),
    Subtype.ext ?_⟩
  · exact Fin.ext (Fin.ext_iff.1 e :)
  · refine Eq.trans ?_ hval.symm
    simp [octagonEdge, edgeClass, octagonLift_endPair, liftPair]

/-- The classes of oriented edges of the subdivision. -/
noncomputable def octagonEdgeEquiv :
    g.EdgeClass ⊕ NewEdge ≃ (octagonSubdivision g t₀ π).EdgeClass :=
  Equiv.ofBijective _ (octagonEdge_bijective g t₀ π)

end NormalSurfaces
