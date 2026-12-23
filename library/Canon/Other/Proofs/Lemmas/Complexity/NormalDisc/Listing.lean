import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Good
import Canon.Other.Proofs.Lemmas.Complexity.NormalDisc.Check
import Mathlib.Data.Finset.Sort

/-!
# Complexes given by lists

A list of tetrahedra with increasing vertices, without repetition, lists a complex. Sums over its
disc types, crossings and arcs of coordinates are then the sums in the lists.

## Main definitions

* `Canon.Complexity.NormalDisc.Lists`: a list lists the tetrahedra of a complex.
* `Canon.Complexity.NormalDisc.coordsOf`: the signed coordinates in a list of values.
-/

-- the instances on nested products of the vertices need a longer search
set_option synthInstance.maxSize 500

namespace Canon.Complexity.NormalDisc

open TetraComplex

variable {V : Type} [LinearOrder V]

/-- The vertex set of a listed tetrahedron. -/
def tetSet (q : Tet V) : Finset V := (vertices q).toFinset

/-- The part and the tetrahedron of a disc type as sets. -/
def typeSet (t : DiscType V) : Finset V × Finset V := (tetSet t.1, t.2.toFinset)

/-- The list has each tetrahedron of the complex once, its vertices in increasing order. -/
structure Lists (K : TetraComplex V) (l : List (Tet V)) : Prop where
  increasing : ∀ q ∈ l, q.1 < q.2.1 ∧ q.2.1 < q.2.2.1 ∧ q.2.2.1 < q.2.2.2
  nodup : l.Nodup
  mem_tets : ∀ s, s ∈ K.tets ↔ ∃ q ∈ l, tetSet q = s

/-- The signed coordinates in a list of values at disc types. -/
def coordsOf (E : List (DiscType V × ℤ)) (s U : Finset V) : ℤ :=
  sumWhere E fun t => decide (typeSet t = (s, U))

/-- An element of a list is an element of its set. -/
theorem isIn_iff {U : List V} {x : V} : isIn U x = true ↔ x ∈ U.toFinset := by
  simp [isIn]

/-- Inclusion of lists is inclusion of their sets. -/
theorem isPartOf_iff {e U : List V} : isPartOf e U = true ↔ e.toFinset ⊆ U.toFinset := by
  simp [isPartOf, Finset.subset_iff, isIn_iff]

/-- A part separates an edge when it has one of its ends. -/
theorem separates_iff {U e : List V} (he : e.Nodup) :
    separates U e = true ↔ (U.toFinset ∩ e.toFinset).card = 1 := by
  have : (e.filter (isIn U)).toFinset = U.toFinset ∩ e.toFinset := by
    ext x; simp [isIn_iff, and_comm]
  rw [separates, decide_eq_true_eq, ← this, List.toFinset_card_of_nodup (he.filter _)]

/-- A part leaves an arc round a corner when it meets the face in the corner or in the rest. -/
theorem leavesArc_iff {U F : List V} {a : V} (ha : a ∈ F) :
    leavesArc U F a = true ↔
      (U.toFinset ∩ F.toFinset = {a} ∨ U.toFinset ∩ F.toFinset = F.toFinset.erase a) := by
  simp only [leavesArc, Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq, Finset.ext_iff,
    Finset.mem_inter, Finset.mem_singleton, Finset.mem_erase, List.mem_toFinset]
  refine or_congr ⟨fun h x => ?_, fun h x hx => ?_⟩ ⟨fun h x => ?_, fun h x hx => ?_⟩
  · by_cases hx : x ∈ F
    · have := Bool.eq_iff_iff.1 (h x hx)
      simp only [isIn_iff, List.mem_toFinset, decide_eq_true_eq] at this
      simp [hx, this]
    · simp only [hx, and_false, false_iff]
      exact fun e => hx (e ▸ ha)
  · rw [Bool.eq_iff_iff]
    simp only [isIn_iff, List.mem_toFinset, decide_eq_true_eq]
    simpa [hx] using h x
  · by_cases hx : x ∈ F
    · have := Bool.eq_iff_iff.1 (h x hx)
      simp only [isIn_iff, List.mem_toFinset, Bool.not_eq_true', decide_eq_false_iff_not] at this
      simp [hx, this]
    · simp [hx]
  · rw [Bool.eq_iff_iff]
    simp only [isIn_iff, List.mem_toFinset, Bool.not_eq_true', decide_eq_false_iff_not]
    simpa [hx] using h x

variable {K : TetraComplex V} {l : List (Tet V)}

/-- The vertices of a listed tetrahedron, sorted. -/
theorem Lists.sort_tetSet (h : Lists K l) {q : Tet V} (hq : q ∈ l) :
    (tetSet q).sort (· ≤ ·) = vertices q := by
  obtain ⟨a, b, c, d⟩ := q
  obtain ⟨h₁, h₂, h₃⟩ := h.increasing _ hq
  dsimp only at h₁ h₂ h₃
  have n : (vertices (a, b, c, d)).Nodup := by
    simp [vertices, h₁.ne, (h₁.trans h₂).ne, (h₁.trans (h₂.trans h₃)).ne, h₂.ne,
      (h₂.trans h₃).ne, h₃.ne]
  refine (List.toFinset_sort _ n).2 ?_
  simp [vertices, h₁.le, (h₁.trans h₂).le, (h₁.trans (h₂.trans h₃)).le, h₂.le,
      (h₂.trans h₃).le, h₃.le]

/-- The set tells the tetrahedron. -/
theorem Lists.tetSet_injOn (h : Lists K l) {q r : Tet V} (hq : q ∈ l) (hr : r ∈ l)
    (e : tetSet q = tetSet r) : q = r := by
  have hv := (h.sort_tetSet hq).symm.trans (e ▸ h.sort_tetSet hr)
  obtain ⟨a, b, c, d⟩ := q
  obtain ⟨a', b', c', d'⟩ := r
  simpa [vertices, and_assoc] using hv

/-- The parts of a listed tetrahedron, as sets, are the seven parts of its set. -/
theorem Lists.parts_spec (h : Lists K l) {q : Tet V} (hq : q ∈ l) :
    ((parts q).map List.toFinset).Nodup ∧
      ((parts q).map List.toFinset).toFinset = discParts (tetSet q) := by
  obtain ⟨a, b, c, d⟩ := q
  obtain ⟨h₁, h₂, h₃⟩ := h.increasing _ hq
  dsimp only at h₁ h₂ h₃
  have e : tetSet (a, b, c, d) = {a, b, c, d} := by simp [tetSet, vertices]
  have e' : ((parts (a, b, c, d)).map List.toFinset).toFinset =
      ({{a}, {b}, {c}, {d}, {a, b}, {a, c}, {a, d}} : Finset (Finset V)) := by
    simp [parts]
  refine ⟨?_, by rw [e, e', discParts_four h₁ h₂ h₃]⟩
  have hne := And.intro h₁.ne (And.intro (h₁.trans h₂).ne (And.intro (h₁.trans (h₂.trans h₃)).ne
    (And.intro h₂.ne (And.intro (h₂.trans h₃).ne h₃.ne))))
  refine List.Nodup.of_map
    (fun U => [decide (a ∈ U), decide (b ∈ U), decide (c ∈ U), decide (d ∈ U)])
    ?_
  simp [parts, hne, hne.1.symm, hne.2.1.symm, hne.2.2.1.symm, hne.2.2.2.1.symm,
    hne.2.2.2.2.1.symm, hne.2.2.2.2.2.symm]

/-- The set of a listed type tells it. -/
theorem Lists.typeSet_injOn (h : Lists K l) {t u : DiscType V} (ht : t ∈ discTypes l)
    (hu : u ∈ discTypes l) (e : typeSet t = typeSet u) : t = u := by
  simp only [discTypes, List.mem_flatMap, List.mem_map] at ht hu
  obtain ⟨q, hq, U, hU, rfl⟩ := ht
  obtain ⟨r, hr, W, hW, rfl⟩ := hu
  obtain ⟨e₁, e₂⟩ := Prod.mk.injEq .. ▸ e
  obtain rfl := h.tetSet_injOn hq hr e₁
  rw [List.inj_on_of_nodup_map (h.parts_spec hq).1 hU hW e₂]

/-- The disc types are listed once. -/
theorem Lists.nodup_discTypes (h : Lists K l) : (discTypes l).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun q hq => ?_, h.nodup.imp fun {q r} hqr => ?_⟩
  · exact ((h.parts_spec hq).1.of_map _).map fun U W e => (Prod.mk.injEq .. ▸ e).2
  · rintro t ht ht'
    simp only [List.mem_map] at ht ht'
    obtain ⟨U, -, rfl⟩ := ht
    obtain ⟨W, -, e⟩ := ht'
    exact hqr (Prod.mk.injEq .. ▸ e).1.symm

/-- The sets of a listed type: a tetrahedron of the complex and one of its parts. -/
theorem Lists.typeSet_mem (h : Lists K l) {t : DiscType V} (ht : t ∈ discTypes l) :
    (typeSet t).1 ∈ K.tets ∧ (typeSet t).2 ∈ discParts (typeSet t).1 := by
  simp only [discTypes, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨q, hq, U, hU, rfl⟩ := ht
  refine ⟨(h.mem_tets _).2 ⟨q, hq, rfl⟩, ?_⟩
  show U.toFinset ∈ discParts (tetSet q)
  rw [← (h.parts_spec hq).2]
  exact List.mem_toFinset.2 (List.mem_map_of_mem hU)

/-- Every part of every tetrahedron is listed. -/
theorem Lists.exists_typeSet (h : Lists K l) {s U : Finset V} (hs : s ∈ K.tets)
    (hU : U ∈ discParts s) : ∃ t ∈ discTypes l, typeSet t = (s, U) := by
  obtain ⟨q, hq, rfl⟩ := (h.mem_tets s).1 hs
  rw [← (h.parts_spec hq).2] at hU
  obtain ⟨W, hW, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hU)
  exact ⟨(q, W), List.mem_flatMap.2 ⟨q, hq, List.mem_map_of_mem hW⟩, rfl⟩

/-- A sum over the disc types is a sum over tetrahedra and parts. -/
theorem Lists.sum_discTypes (h : Lists K l) (g : Finset V → Finset V → ℤ) :
    ∑ t ∈ (discTypes l).toFinset, g (typeSet t).1 (typeSet t).2 =
      ∑ s ∈ K.tets, ∑ U ∈ discParts s, g s U := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun t _ => (⟨(typeSet t).1, (typeSet t).2⟩ : (_ : Finset V) × Finset V))
    (fun t ht => Finset.mem_sigma.2 (h.typeSet_mem (List.mem_toFinset.1 ht)))
    (fun t ht u hu e => h.typeSet_injOn (List.mem_toFinset.1 ht) (List.mem_toFinset.1 hu)
      (Prod.ext (congrArg Sigma.fst e) (eq_of_heq (Sigma.mk.injEq .. ▸ e).2)))
    (fun p hp => ?_) fun t _ => rfl
  obtain ⟨hs, hU⟩ := Finset.mem_sigma.1 hp
  obtain ⟨t, ht, e⟩ := h.exists_typeSet hs hU
  exact ⟨t, List.mem_toFinset.2 ht, by simp [e]⟩

variable {E : List (DiscType V × ℤ)}

/-- A list of values at the disc types is the list of its coordinates. -/
theorem Lists.eq_map_coordsOf (h : Lists K l) (hE : E.map Prod.fst = discTypes l) :
    E = (discTypes l).map fun t => (t, coordsOf E (typeSet t).1 (typeSet t).2) := by
  have hn : E.Nodup := (hE ▸ h.nodup_discTypes).of_map _
  rw [← hE, List.map_map]
  refine (List.map_id E).symm.trans (List.map_congr_left fun x hx => ?_)
  have hx' : x.1 ∈ discTypes l := hE ▸ List.mem_map_of_mem hx
  refine Prod.ext rfl ?_
  simp only [id_eq, Function.comp_apply, coordsOf]
  rw [sumWhere, ← List.sum_toFinset _ hn, Finset.sum_eq_single x]
  · simp
  · intro y hy hne
    have hy' : y.1 ∈ discTypes l := hE ▸ List.mem_map_of_mem (List.mem_toFinset.1 hy)
    have : typeSet y.1 ≠ typeSet x.1 := fun e => hne
      (List.inj_on_of_nodup_map (hE ▸ h.nodup_discTypes) (List.mem_toFinset.1 hy) hx
        (h.typeSet_injOn hy' hx' e))
    simp [this]
  · exact fun hn => absurd (List.mem_toFinset.2 hx) hn

/-- A tested sum over a list of values is the tested sum of its coordinates. -/
theorem Lists.sumWhere_eq (h : Lists K l) (hE : E.map Prod.fst = discTypes l)
    (p : DiscType V → Bool) (P : Finset V → Finset V → Prop) [∀ s U, Decidable (P s U)]
    (hp : ∀ t ∈ discTypes l, (p t = true ↔ P (typeSet t).1 (typeSet t).2)) :
    sumWhere E p = ∑ s ∈ K.tets, ∑ U ∈ discParts s, if P s U then coordsOf E s U else 0 := by
  rw [← h.sum_discTypes fun s U => if P s U then coordsOf E s U else 0, sumWhere]
  conv_lhs => rw [h.eq_map_coordsOf hE, List.map_map]
  rw [← List.sum_toFinset _ h.nodup_discTypes]
  refine Finset.sum_congr rfl fun t ht => ?_
  have := hp t (List.mem_toFinset.1 ht)
  cases hb : p t
  · rw [hb] at this
    simp [hb, show ¬P (typeSet t).1 (typeSet t).2 from fun e => by simpa using this.2 e]
  · rw [hb] at this
    simp [hb, show P (typeSet t).1 (typeSet t).2 from this.1 rfl]

/-- A tested sum within one tetrahedron. -/
theorem Lists.sumWhere_tet_eq (h : Lists K l) (hE : E.map Prod.fst = discTypes l) {q : Tet V}
    (hq : q ∈ l) (p : List V → Bool) (P : Finset V → Prop) [DecidablePred P]
    (hp : ∀ U ∈ parts q, (p U = true ↔ P U.toFinset)) :
    sumWhere E (fun t => decide (t.1 = q) && p t.2) =
      ∑ U ∈ discParts (tetSet q) with P U, coordsOf E (tetSet q) U := by
  rw [h.sumWhere_eq hE _ (fun s U => s = tetSet q ∧ P U) fun t ht => ?_]
  · rw [Finset.sum_eq_single (tetSet q), Finset.sum_filter]
    · simp
    · exact fun s _ hs => Finset.sum_eq_zero fun U _ => if_neg fun e => hs e.1
    · exact fun hn => absurd ((h.mem_tets _).2 ⟨q, hq, rfl⟩) hn
  · simp only [discTypes, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨r, hr, U, hU, rfl⟩ := ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, typeSet]
    refine ⟨fun ⟨e, h'⟩ => ?_, fun ⟨e, h'⟩ => ?_⟩
    · subst e; exact ⟨rfl, (hp U hU).1 h'⟩
    · obtain rfl := h.tetSet_injOn hr hq e
      exact ⟨rfl, (hp U hU).2 h'⟩

/-- The arcs in a list are those of its coordinates. -/
theorem Lists.arcsIn_eq (h : Lists K l) (hE : E.map Prod.fst = discTypes l) {q : Tet V}
    (hq : q ∈ l) {F : List V} {a : V} (ha : a ∈ F) :
    arcsIn E q F a = arcTotal (coordsOf E) (tetSet q) F.toFinset a :=
  h.sumWhere_tet_eq hE hq (fun U => leavesArc U F a)
    (fun U => U ∩ F.toFinset = {a} ∨ U ∩ F.toFinset = F.toFinset.erase a)
    fun _ _ => leavesArc_iff ha

/-- The crossings in a list are those of its coordinates. -/
theorem Lists.crossingIn_eq (h : Lists K l) (hE : E.map Prod.fst = discTypes l) {q : Tet V}
    (hq : q ∈ l) {e : List V} (he : e.Nodup) :
    crossingIn E q e =
      ∑ U ∈ discParts (tetSet q) with (U ∩ e.toFinset).card = 1, coordsOf E (tetSet q) U :=
  h.sumWhere_tet_eq hE hq (fun U => separates U e) (fun U => (U ∩ e.toFinset).card = 1)
    fun _ _ => separates_iff he

end Canon.Complexity.NormalDisc
