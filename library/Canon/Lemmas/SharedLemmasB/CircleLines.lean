/-
Chord diagrams on lines and chord diagrams on circles.
-/
import Canon.Lemmas.ChordDiagram.DegreeGE
import Canon.Lemmas.StrandChord.CircleClosure
import Canon.Lemmas.StrandChord.ClosureBijective
import Canon.Lemmas.StrandChord.Closures
import Canon.StrandChord.LinesAlgebra

/-!
# Closing the lines of a chord diagram to circles

The library has the chord diagrams modulo the four-term relations twice: on `p` lines, the
algebra `StrandChord.LinesAlgebra R p`, and on `k` circles, the space `ChordDiagram.Space R k`.
Closing every line to a circle leads from the first to the second.

* `SharedLemmasB.CircleLines.closeLine`: for one line this is an isomorphism of algebras; stacking
  goes to the connected sum.
* `SharedLemmasB.CircleLines.closures_surjective`: for `k` lines it is onto, that is, every chord
  diagram on `k` circles can be cut open to one on `k` lines.
-/

namespace SharedLemmasB.CircleLines

open ChordDiagram StrandChord

variable (R : Type*) [CommRing R]

/-- The algebra of chord diagrams on one line is the algebra of chord diagrams on a circle: the
isomorphism closes the line. -/
noncomputable def closeLine : LinesAlgebra R 1 ≃ₐ[R] Space R 1 :=
  AlgEquiv.ofBijective
    (AlgHom.ofLinearMap (ChordAlgebra.closure R [0]) (ChordAlgebra.closure_single_one R)
      (ChordAlgebra.closure_single_mul R))
    (ChordAlgebra.closure_single_bijective R)

/-- Closing the line sends the diagrams with `n` chords to diagrams with `n` chords. -/
theorem closeLine_mem_degree {n : ℕ} {x : LinesAlgebra R 1}
    (hx : x ∈ ChordAlgebra.degreePart R (Fin 1) n) : closeLine R x ∈ Space.degree R 1 n :=
  ChordAlgebra.closure_mem_degree R [0] hx

section Cut

variable {k : ℕ} (w : Fin k → List ℕ)

/-- Equality of places on the closed curves is decidable: a shortcut for the search. -/
local instance decidableEqPlace : DecidableEq (Fin k ×ₗ ℕ ×ₗ ℕᵒᵈ) := inferInstance

/-- The places of a family of words. -/
abbrev Place : Type := Σ c, Fin (w c).length

/-- The letter at a place of a family of words. -/
def letter (z : Place w) : ℕ := (w z.1)[z.2]

/-- The chords of a family of words: the pairs of different places with the same letter. -/
def chords : Finset (Sym2 (Place w)) :=
  (Finset.univ.filter fun q : Place w × Place w => q.1 ≠ q.2 ∧ letter w q.1 = letter w q.2).image
    fun q => s(q.1, q.2)

variable {w}

/-- Two places are joined by a chord when they differ and carry the same letter. -/
theorem mk_mem_chords {x y : Place w} : s(x, y) ∈ chords w ↔ x ≠ y ∧ letter w x = letter w y := by
  simp only [chords, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists,
    Sym2.eq_iff]
  constructor
  · rintro ⟨a, b, ⟨h, h'⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [⟨h, h'⟩, ⟨h.symm, h'.symm⟩]
  · exact fun h => ⟨x, y, h, Or.inl ⟨rfl, rfl⟩⟩

/-- In a Gauss code each letter stands at two places. -/
theorem card_letter (hw : IsCode w) (x : Place w) :
    (Finset.univ.filter fun z => letter w z = letter w x).card = 2 := by
  rw [← hw x.1 _ (List.getElem_mem x.2.2), Finset.card_filter, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.card_filter]
  exact card_filter_getElem_eq_count (w c) _

/-- In a Gauss code a place with the letter of two different places is one of the two. -/
theorem eq_or_eq (hw : IsCode w) {x y z : Place w} (h : x ≠ y) (hy : letter w y = letter w x)
    (hz : letter w z = letter w x) : z = x ∨ z = y := by
  by_contra! hne
  have h3 := Finset.card_le_card (s := {x, y, z})
    (t := Finset.univ.filter fun z => letter w z = letter w x) fun a ha => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> simp [hy, hz]
  rw [card_letter hw, Finset.card_eq_three.mpr ⟨x, y, z, h, hne.1.symm, hne.2.symm, rfl⟩] at h3
  omega

/-- The chords of a Gauss code form a chord set. -/
theorem isChordSet_chords (hw : IsCode w) : IsChordSet (chords w) := by
  constructor
  · intro c hc
    induction c using Sym2.ind with
    | _ x y => exact fun h => (mk_mem_chords.mp hc).1 (Sym2.mk_isDiag_iff.mp h)
  · intro c hc c' hc' x hx hx'
    obtain ⟨y, rfl⟩ := hx
    obtain ⟨z, rfl⟩ := hx'
    obtain ⟨h, hy⟩ := mk_mem_chords.mp hc
    obtain ⟨h', hz⟩ := mk_mem_chords.mp hc'
    rcases eq_or_eq hw h hy.symm hz.symm with rfl | rfl
    exacts [absurd rfl h', rfl]

/-- In a Gauss code every place is the end point of a chord. -/
theorem mem_chordPoints_chords (hw : IsCode w) (x : Place w) : x ∈ chordPoints (chords w) := by
  obtain ⟨y, hy, hne⟩ := Finset.exists_mem_ne (by rw [card_letter hw x]; norm_num) x
  exact mem_chordPoints.mpr ⟨s(x, y), mk_mem_chords.mpr
    ⟨hne.symm, (Finset.mem_filter.mp hy).2.symm⟩, Sym2.mem_mk_left x y⟩

/-- The set of chords at a place of a Gauss code determines the letter, and conversely. -/
theorem chordsAt_eq_iff (hw : IsCode w) {x y : Place w} :
    chordsAt (chords w) x = chordsAt (chords w) y ↔ letter w x = letter w y := by
  have hU := isChordSet_chords hw
  obtain ⟨c, hc, hx⟩ := mem_chordPoints.mp (mem_chordPoints_chords hw x)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hy : c ∈ chordsAt (chords w) y := by
      rw [← h, hU.chordsAt_eq hc hx]
      exact Finset.mem_singleton_self c
    obtain ⟨z, rfl⟩ := hx
    rcases Sym2.mem_iff.mp (Finset.mem_filter.mp hy).2 with rfl | rfl
    exacts [rfl, (mk_mem_chords.mp hc).2]
  · by_cases hxy : x = y
    · rw [hxy]
    · have hm := mk_mem_chords.mpr ⟨hxy, h⟩
      rw [hU.chordsAt_eq hm (Sym2.mem_mk_left x y), hU.chordsAt_eq hm (Sym2.mem_mk_right x y)]

variable (w) in
/-- The place of a letter on the lines: the word of a circle is written on its line from the
top to the bottom. -/
def point (z : Place w) : Fin k × ℕ := (z.1, (w z.1).length - 1 - z.2)

/-- Different places lie at different points of the lines. -/
theorem point_injective : Function.Injective (point w) := by
  rintro ⟨c, i⟩ ⟨c', i'⟩ h
  obtain rfl : c = c' := congrArg Prod.fst h
  have h2 : (w c).length - 1 - (i : ℕ) = (w c).length - 1 - (i' : ℕ) := congrArg Prod.snd h
  have hi : (i : ℕ) < (w c).length := i.2
  have hi' : (i' : ℕ) < (w c).length := i'.2
  rw [show i = i' from Fin.ext (by omega)]

/-- The chords of a Gauss code, written on the lines, form a valid raw chord set. -/
theorem isValid_chords (hw : IsCode w) : Raw.IsValid ((chords w).image (Sym2.map (point w))) := by
  have hU := isChordSet_chords hw
  refine ⟨fun c hc => ?_, fun c hc c' hc' hne => ?_⟩
  · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    rw [Sym2.isDiag_map point_injective]
    exact hU.not_isDiag d hd
  · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp hc'
    rw [Finset.disjoint_left]
    intro z hz hz'
    obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hz)
    obtain ⟨x', hx', h⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hz')
    obtain rfl := point_injective h
    exact hne (congrArg _ (hU.eq_of_mem d hd d' hd' x' hx hx'))

/-- Every chord diagram on circles is cut open: the diagram on lines with the chords of a Gauss
code closes up to the diagram of the code. -/
theorem closures_of_chords (hw : IsCode w) :
    ChordAlgebra.closures R id (fun i => [i])
        (LinesAlgebra.cls R (Diagram.ofRaw ((chords w).image (Sym2.map (point w))))) =
      Space.of R (OnCircles.mk w hw) := by
  have ho : ∀ s : Fin k, s ∈ [id s] := fun s => List.mem_singleton_self s
  have hφ : Function.Injective (walksKey id (fun i : Fin k => [i]) ∘ point w) :=
    (walksKey_injective ho).comp point_injective
  obtain ⟨a, ha⟩ : ∃ a : Finset (Sym2 (Place w)) → ℕ,
      ∀ x, a (chordsAt (chords w) x) = letter w x :=
    ⟨_, Function.FactorsThrough.extend_apply (fun x y h => (chordsAt_eq_iff hw).mp h) 0⟩
  rw [LinesAlgebra.cls, ChordAlgebra.closures_of R ho,
    Diagram.closuresClass_ofRaw R ho (isValid_chords hw), Finset.image_image, ← Sym2.map_comp,
    Space.ofLines_image_of_sort R walksCirc hφ.injOn
      (l := fun i => (List.finRange (w i).length).map (Sigma.mk i))
      (fun i x _ => mem_chordPoints_chords hw x) (fun i => ?_) a
      (fun x _ y _ h => (chordsAt_eq_iff hw).mpr (by rw [← ha, h, ha])),
    ← Space.ofWords_of_isCode]
  · congr 1
    funext i
    rw [List.map_map, List.map_map, ← List.ofFn_eq_map]
    exact (congrArg List.ofFn (funext fun j => ha ⟨i, j⟩)).trans List.ofFn_getElem
  · refine sort_eq_of_pairwise_lt ?_ fun z => ?_
    · rw [List.map_map, List.pairwise_map]
      refine (List.pairwise_lt_finRange _).imp fun {b c} h => ?_
      refine (walksKey_lt_walksKey (comp := id) (o := fun i => [i]) (x := point w ⟨i, b⟩)
        (y := point w ⟨i, c⟩) rfl).mpr (Or.inr ⟨rfl, ?_⟩)
      have hc := c.2
      change (w i).length - 1 - (c : ℕ) < (w i).length - 1 - (b : ℕ)
      have : (b : ℕ) < c := h
      omega
    · simp only [List.mem_map, List.mem_finRange, true_and, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
        exact ⟨⟨_, mem_chordPoints_chords hw _, rfl⟩, rfl⟩
      · rintro ⟨⟨⟨i', j⟩, -, rfl⟩, rfl⟩
        exact ⟨_, ⟨j, rfl⟩, rfl⟩

/-- Every chord diagram on circles is the closure of one on lines: closing the lines is onto. -/
theorem closures_surjective (k : ℕ) :
    Function.Surjective (ChordAlgebra.closures R id fun i : Fin k => [i]) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← Space.span_range_of, Submodule.span_le]
  rintro _ ⟨D, rfl⟩
  obtain ⟨w, hw, rfl⟩ : ∃ w hw, D = OnCircles.mk w hw := by
    obtain ⟨S, w, hw, rfl⟩ := D
    exact ⟨w, hw, rfl⟩
  exact ⟨_, closures_of_chords R hw⟩

end Cut

end SharedLemmasB.CircleLines
