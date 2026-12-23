/-
The closure of one strand: from chord diagrams on a strand to chord diagrams on a circle.
-/
import Canon.Lemmas.StrandChord.ClosureChords
import Canon.Lemmas.StrandChord.ClosureCyclic
import Canon.Lemmas.StrandChord.Completed
import Canon.Lemmas.ChordDiagram.Completion
import Canon.Lemmas.ChordDiagram.Deframing
import Canon.Lemmas.ChordDiagram.Product

/-!
# The closure of one strand

Closing a strand to a circle sends the algebra of chord diagrams on one strand to the algebra of
chord diagrams on a circle, and stacking goes to the connected sum.

* `StrandChord.Diagram.strandLetters_mul`: the end points of a strand of a product, read from
  the top: those of the upper factor, then those of the lower one.
* `StrandChord.ChordAlgebra.closure_single_mul`, `StrandChord.ChordAlgebra.closure_single_one`:
  the closure of one strand is multiplicative and sends the unit to the unit.
* `StrandChord.ChordAlgebra.closure_mem_degree`: the closure keeps the number of chords.
* `StrandChord.circleClosure`: the closure of a formal sum of chord diagrams on one strand,
  term by term, with `circleClosure_one` and `circleClosure_mul`.
-/

namespace ChordDiagram

/-- A chord set has twice as many end points as chords. -/
theorem IsChordSet.card_chordPoints {α : Type*} [DecidableEq α] {U : Finset (Sym2 α)}
    (hU : IsChordSet U) : (chordPoints U).card = 2 * U.card := by
  unfold chordPoints
  rw [Finset.card_biUnion]
  · rw [Finset.sum_congr rfl fun c hc => Sym2.card_toFinset_of_not_isDiag c (hU.not_isDiag c hc),
      Finset.sum_const, smul_eq_mul, mul_comm]
  · intro c hc c' hc' hne
    show Disjoint c.toFinset c'.toFinset
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact hne (hU.eq_of_mem c hc c' hc' x (Sym2.mem_toFinset.mp hx) (Sym2.mem_toFinset.mp hx'))

/-- The word of a set of chords on a line has one letter for every end point. -/
theorem length_lineWord {K : Type*} [LinearOrder K] (U : Finset (Sym2 K)) :
    (lineWord U).length = (chordPoints U).card := by
  unfold lineWord firstPlaces lineLetters
  rw [List.length_map, List.length_map, Finset.length_sort]

end ChordDiagram

namespace StrandChord

open ChordDiagram

variable {ι : Type*} [DecidableEq ι]

namespace Diagram

/-- The letters of a strand of a product: the letters of the upper factor, its chords moved up
by the number of end points of the lower factor, followed by the letters of the lower factor. -/
theorem strandLetters_mul (D E : Diagram ι) (x : ι) :
    (D * E).strandLetters x =
      (D.strandLetters x).map
          (Finset.image (Sym2.map fun z : ι × ℕ => (z.1, z.2 + E.count z.1))) ++
        E.strandLetters x := by
  have hinj : Function.Injective (fun z : ι × ℕ => (z.1, z.2 + E.count z.1)) := by
    intro a b hab
    simp only [Prod.mk.injEq] at hab
    obtain ⟨h1, h2⟩ := hab
    refine Prod.ext h1 ?_
    rw [h1] at h2
    exact Nat.add_right_cancel h2
  have low : ∀ h, h < E.count x →
      chordsAt (D * E).chords (x, h) = chordsAt E.chords (x, h) := by
    intro h hh
    ext c
    simp only [chordsAt, Finset.mem_filter, chords_mul, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hc | ⟨c', -, rfl⟩, hx⟩
      · exact ⟨hc, hx⟩
      · obtain ⟨z, -, hz⟩ := Sym2.mem_map.mp hx
        have h1 : z.1 = x := congrArg Prod.fst hz
        have h2 : z.2 + E.count z.1 = h := congrArg Prod.snd hz
        rw [h1] at h2
        omega
    · rintro ⟨hc, hx⟩
      exact ⟨Or.inl hc, hx⟩
  have high : ∀ h, chordsAt (D * E).chords (x, E.count x + h) =
      (chordsAt D.chords (x, h)).image
        (Sym2.map fun z : ι × ℕ => (z.1, z.2 + E.count z.1)) := by
    intro h
    ext c
    simp only [chordsAt, Finset.mem_filter, chords_mul, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hc | ⟨c', hc', rfl⟩, hx⟩
      · have := (E.mem_points_iff x (E.count x + h)).mp (Raw.mem_points.mpr ⟨c, hc, hx⟩)
        omega
      · refine ⟨c', ⟨hc', ?_⟩, rfl⟩
        obtain ⟨z, hz, hzx⟩ := Sym2.mem_map.mp hx
        have h1 : z.1 = x := congrArg Prod.fst hzx
        have h2 : z.2 + E.count z.1 = E.count x + h := congrArg Prod.snd hzx
        rw [h1] at h2
        have : z = (x, h) := Prod.ext h1 (by show z.2 = h; omega)
        rw [← this]
        exact hz
    · rintro ⟨c', ⟨hc', hx⟩, rfl⟩
      refine ⟨Or.inr ⟨c', hc', rfl⟩, Sym2.mem_map.mpr ⟨(x, h), hx, ?_⟩⟩
      show (x, h + E.count x) = (x, E.count x + h)
      rw [Nat.add_comm]
  unfold strandLetters
  rw [count_mul, Nat.add_comm (D.count x), List.range_add, List.reverse_append, List.map_append,
    List.map_map]
  congr 1
  · rw [← List.map_reverse, List.map_map]
    refine List.map_congr_left fun h _ => ?_
    exact high h
  · refine List.map_congr_left fun h hh => ?_
    rw [List.mem_reverse, List.mem_range] at hh
    exact low h hh

end Diagram

namespace ChordAlgebra

variable (R : Type*) [CommRing R]

/-- The closure of one strand sends the product of the classes of two diagrams to the connected
sum of their closures. -/
theorem closure_single_of_mul_of (D E : Diagram (Fin 1)) :
    closure R [0] (of R (Fin 1) D * of R (Fin 1) E) =
      closure R [0] (of R (Fin 1) D) * closure R [0] (of R (Fin 1) E) := by
  have ho : ∀ s : Fin 1, s ∈ [(0 : Fin 1)] := fun s => by
    rw [Subsingleton.elim s 0]
    exact List.mem_singleton_self 0
  have hnd : [(0 : Fin 1)].Nodup := List.nodup_singleton 0
  have hs : sumWords 0 (fun _ : Fin 1 => D.closureWord [0]) (fun _ : Fin 1 => E.closureWord [0])
      = fun _ : Fin 1 => (D.closureWord [0]).map (fun a => 2 * a + 1) ++
          (E.closureWord [0]).map (fun a => 2 * a) := by
    funext c
    rw [Subsingleton.elim c 0]
    unfold sumWords spliceWords
    exact prependAt_self _ _ _
  rw [← map_mul, closure_of_eq_ofWords R ho, closure_of R ho D, closure_of R ho E,
    Space.mul_eq_connectedSum, Space.connectedSum_of_mk, hs,
    Diagram.closureWord_eq_firstPlaces ho hnd, Diagram.closureWord_eq_firstPlaces ho hnd,
    Diagram.closureWord_eq_firstPlaces ho hnd]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [Diagram.strandLetters_mul]
  set A := D.strandLetters 0 with hA
  set B := E.strandLetters 0 with hB
  set G : Finset (Sym2 (Fin 1 × ℕ)) → Finset (Sym2 (Fin 1 × ℕ)) :=
    Finset.image (Sym2.map fun z : Fin 1 × ℕ => (z.1, z.2 + E.count z.1)) with hG
  have hσ : Function.Injective (fun z : Fin 1 × ℕ => (z.1, z.2 + E.count z.1)) := by
    intro a b hab
    simp only [Prod.mk.injEq] at hab
    obtain ⟨h1, h2⟩ := hab
    refine Prod.ext h1 ?_
    rw [h1] at h2
    exact Nat.add_right_cancel h2
  have hGinj : Function.Injective G := Finset.image_injective (Sym2.map.injective hσ)
  -- the letters of the upper factor are not letters of the lower one
  have hdisj : ∀ L ∈ A, G L ∉ B := by
    intro L hL hGL
    rw [hA] at hL
    rw [hB] at hGL
    unfold Diagram.strandLetters at hL hGL
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hL
    obtain ⟨h', hh', e⟩ := List.mem_map.mp hGL
    rw [List.mem_reverse, List.mem_range] at hh
    obtain ⟨c, hc, hxc⟩ := Raw.mem_points.mp ((D.mem_points_iff 0 h).mpr hh)
    have hmem : Sym2.map (fun z : Fin 1 × ℕ => (z.1, z.2 + E.count z.1)) c ∈
        chordsAt E.chords ((0 : Fin 1), h') := by
      rw [e]
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hc, hxc⟩)
    have hE := (Finset.mem_filter.mp hmem).1
    have hpt : ((0 : Fin 1), h + E.count 0) ∈ Raw.points E.chords :=
      Raw.mem_points.mpr ⟨_, hE, Sym2.mem_map.mpr ⟨(0, h), hxc, rfl⟩⟩
    have := (E.mem_points_iff 0 (h + E.count 0)).mp hpt
    omega
  set a : Finset (Sym2 (Fin 1 × ℕ)) → ℕ := fun L =>
    if L ∈ B then 2 * B.idxOf L else 2 * (A.map G).idxOf L + 1 with ha
  have haA : ∀ L ∈ A.map G, a L = 2 * (A.map G).idxOf L + 1 := by
    intro L hL
    obtain ⟨L', hL', rfl⟩ := List.mem_map.mp hL
    rw [ha]
    exact if_neg (hdisj L' hL')
  have haB : ∀ L ∈ B, a L = 2 * B.idxOf L := fun L hL => by
    rw [ha]
    exact if_pos hL
  have hainj : ∀ s ∈ A.map G ++ B, ∀ t ∈ A.map G ++ B, a s = a t → s = t := by
    intro s hs t ht hst
    rcases List.mem_append.mp hs with hs | hs <;> rcases List.mem_append.mp ht with ht | ht
    · rw [haA s hs, haA t ht] at hst
      exact (List.idxOf_inj hs).1 (by omega)
    · rw [haA s hs, haB t ht] at hst
      omega
    · rw [haB s hs, haA t ht] at hst
      omega
    · rw [haB s hs, haB t ht] at hst
      exact (List.idxOf_inj hs).1 (by omega)
  rw [Space.ofWords_firstPlaces R (A.map G ++ B) a hainj]
  congr 1
  funext _
  rw [List.map_append]
  congr 1
  · have h1 : (A.map G).map a = (A.map G).map fun L => 2 * (A.map G).idxOf L + 1 :=
      List.map_congr_left fun L hL => haA L hL
    have h2 : (firstPlaces A).map (fun a => 2 * a + 1) =
        (A.map G).map fun L => 2 * (A.map G).idxOf L + 1 := by
      rw [← firstPlaces_map A G fun s _ t _ h => hGinj h]
      unfold firstPlaces
      rw [List.map_map]
      rfl
    rw [h1, h2]
  · have h1 : B.map a = B.map fun L => 2 * B.idxOf L :=
      List.map_congr_left fun L hL => haB L hL
    have h2 : (firstPlaces B).map (fun a => 2 * a) = B.map fun L => 2 * B.idxOf L := by
      unfold firstPlaces
      rw [List.map_map]
      rfl
    rw [h1, h2]

/-- The closure of one strand is multiplicative: stacking goes to the connected sum. -/
theorem closure_single_mul (x y : ChordAlgebra R (Fin 1)) :
    closure R [0] (x * y) = closure R [0] x * closure R [0] y := by
  have hx : x ∈ Submodule.span R (Set.range (of R (Fin 1))) := by
    rw [span_range_of]
    exact Submodule.mem_top
  have hy : y ∈ Submodule.span R (Set.range (of R (Fin 1))) := by
    rw [span_range_of]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, add_mul, ha, hb]
  | smul c a _ ha => simp only [map_smul, smul_mul_assoc, ha]
  | mem x hx =>
    obtain ⟨D, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add, mul_add, ha, hb]
    | smul c a _ ha => simp only [map_smul, mul_smul_comm, ha]
    | mem y hy =>
      obtain ⟨E, rfl⟩ := hy
      exact closure_single_of_mul_of R D E

/-- The closure of one strand sends the unit to the unit. -/
theorem closure_single_one : closure R [0] (1 : ChordAlgebra R (Fin 1)) = 1 := by
  have ho : ∀ s : Fin 1, s ∈ [(0 : Fin 1)] := fun s => by
    rw [Subsingleton.elim s 0]
    exact List.mem_singleton_self 0
  have hw : (1 : Diagram (Fin 1)).closureWord [0] = [] := by
    unfold Diagram.closureWord
    rw [Diagram.chords_one, Finset.image_empty, lineWord_empty]
  rw [← map_one (of R (Fin 1)), closure_of_eq_ofWords R ho, hw,
    Space.ofWords_of_isCode R isCode_empty, Space.one_eq_of]

variable {R} in
/-- The Gauss word of the closure of a diagram has two letters for every chord. -/
theorem _root_.StrandChord.Diagram.length_closureWord {o : List ι} (ho : ∀ s, s ∈ o)
    (D : Diagram ι) : (D.closureWord o).length = 2 * D.degree := by
  unfold Diagram.closureWord Diagram.degree
  rw [length_lineWord, (isChordSet_image_walkKey ho D.isValid_chords).card_chordPoints,
    Finset.card_image_of_injective _ (Sym2.map.injective (walkKey_injective ho))]

/-- The closure keeps the number of chords: it sends the part of degree `d` of the algebra of
chord diagrams on strands into the part of degree `d` of the space of chord diagrams on a
circle. -/
theorem closure_mem_degree (o : List ι) {d : ℕ} {x : ChordAlgebra R ι}
    (hx : x ∈ degreePart R ι d) : closure R o x ∈ Space.degree R 1 d := by
  by_cases ho : ∀ s, s ∈ o
  · unfold degreePart at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨D, hD, rfl⟩ := hy
      have h := Space.of_mem_degree R
        (OnCircles.mk (fun _ : Fin 1 => D.closureWord o) (D.isCode_closureWord ho))
      rw [OnCircles.order_mk, Fin.sum_univ_one, D.length_closureWord ho,
        Nat.mul_div_cancel_left _ Nat.two_pos, hD] at h
      rw [closure_of R ho]
      exact h
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add a b _ _ ha hb =>
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    | smul c a _ ha =>
      rw [map_smul]
      exact Submodule.smul_mem _ c ha
  · rw [closure_eq_zero R ho]
    exact Submodule.zero_mem _

end ChordAlgebra

variable (R : Type*) [CommRing R]

/-- The closure of a formal sum of chord diagrams on one strand: the closure of every term. -/
noncomputable def circleClosure : CompletedChordAlgebra R (Fin 1) →ₗ[R] Space.Completed R 1 where
  toFun x d := ⟨ChordAlgebra.closure R [0]
      (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 1)) d x),
    ChordAlgebra.closure_mem_degree R [0] (GradedCompletion.component_mem d x)⟩
  map_add' x y := by
    funext d
    exact Subtype.ext (by simp only [map_add]; rfl)
  map_smul' r x := by
    funext d
    exact Subtype.ext (by simp only [map_smul]; rfl)

/-- The terms of the closure of a formal sum are the closures of its terms. -/
theorem circleClosure_apply (x : CompletedChordAlgebra R (Fin 1)) (d : ℕ) :
    (circleClosure R x d : Space R 1) = ChordAlgebra.closure R [0]
      (GradedCompletion.component (ChordAlgebra.degreePart R (Fin 1)) d x) :=
  rfl

/-- The closure of one strand sends the unit formal sum to the unit. -/
theorem circleClosure_one : circleClosure R 1 = 1 := by
  funext d
  apply Subtype.ext
  rw [circleClosure_apply, GradedCompletion.component_one, Space.Completed.one_apply]
  split_ifs
  · exact ChordAlgebra.closure_single_one R
  · exact map_zero _

/-- The closure of one strand is multiplicative on formal sums: stacking goes to the connected
sum. -/
theorem circleClosure_mul (x y : CompletedChordAlgebra R (Fin 1)) :
    circleClosure R (x * y) = circleClosure R x * circleClosure R y := by
  funext d
  apply Subtype.ext
  rw [circleClosure_apply, GradedCompletion.component_mul, map_sum, Space.Completed.mul_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [ChordAlgebra.closure_single_mul, circleClosure_apply, circleClosure_apply]

end StrandChord
