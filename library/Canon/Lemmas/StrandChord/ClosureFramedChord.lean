/-
A chord with both end points on one strand comes out of a closure as a factor.
-/
import Canon.Lemmas.StrandChord.CircleClosure
import Canon.Lemmas.StrandChord.ClosureIsolated

/-!
# Isolated chords in the closure, with framing

In the space of chord diagrams on a circle in which isolated chords are kept, a chord of a
diagram on strands whose two end points are neighbours on one strand comes out of the closure as
the class `Θ` of the diagram with one chord.

* `StrandChord.Diagram.exists_strandLetters_mul_chord_mul`: the letters of the strands of
  `D * chord j j * E` are those of `D * E`, renamed, with the new chord as a doubled letter on
  the strand `j`.
* `StrandChord.ChordAlgebra.closure_mul_chord_mul`,
  `StrandChord.ChordAlgebra.closurePerm_mul_chord_mul`: the closure of `x * chord j j * y` is `Θ`
  times the closure of `x * y`.

In the space of unframed chord diagrams the class `Θ` is zero, and the statement becomes
`StrandChord.ChordAlgebra.toReduced_closurePerm_mul_chord_mul`.
-/

namespace StrandChord

open ChordDiagram

variable {ι : Type*} [DecidableEq ι]

namespace Diagram

/-- The number of end points on each strand of the diagram with one chord, both of whose end
points lie on the strand `j`. -/
theorem count_chord_diag (j a : ι) : (chord j j).count a = if a = j then 2 else 0 := by
  unfold count
  rw [chords_chord_diag, Raw.points_singleton]
  by_cases h : a = j
  · subst h
    rw [if_pos rfl, Finset.filter_insert, if_pos rfl, Finset.filter_singleton, if_pos rfl]
    exact Finset.card_pair (by simp)
  · rw [if_neg h, Finset.filter_insert, if_neg (fun e : j = a => h e.symm),
      Finset.filter_singleton, if_neg (fun e : j = a => h e.symm)]
    rfl

/-- The letters of the strands of the diagram with one chord on the strand `j`: the chord, twice,
on the strand `j`. -/
theorem strandLetters_chord_diag (j x : ι) :
    (chord j j).strandLetters x =
      if x = j then [{s((j, 0), (j, 1))}, {s((j, 0), (j, 1))}] else [] := by
  unfold strandLetters
  rw [count_chord_diag, chords_chord_diag]
  by_cases h : x = j
  · subst h
    rw [if_pos rfl, if_pos rfl]
    simp [List.range_succ, chordsAt, Finset.filter_singleton]
  · rw [if_neg h, if_neg h]
    rfl

/-- A word read strand by strand, with a doubled letter `L L` inserted on the strand `j`: the
word with and the word without the doubled letter, cut at the place of the insertion. -/
theorem exists_flatMap_eq_append_cons_cons {T : Type*} {o : List ι} (hnd : o.Nodup) {j : ι}
    (hj : j ∈ o) (A B : ι → List T) (L : T) :
    ∃ P Q, o.flatMap (fun x => A x ++ (if x = j then [L, L] else []) ++ B x) = P ++ L :: L :: Q ∧
      o.flatMap (fun x => A x ++ B x) = P ++ Q := by
  obtain ⟨o₁, o₂, rfl⟩ := List.append_of_mem hj
  rw [List.nodup_middle, List.nodup_cons, List.mem_append, not_or] at hnd
  have e : ∀ o' : List ι, j ∉ o' →
      o'.flatMap (fun x => A x ++ (if x = j then [L, L] else []) ++ B x) =
        o'.flatMap (fun x => A x ++ B x) := by
    intro o' ho'
    refine List.flatMap_congr fun x hx => ?_
    rw [if_neg (fun e : x = j => ho' (e ▸ hx)), List.append_nil]
  refine ⟨o₁.flatMap (fun x => A x ++ B x) ++ A j, B j ++ o₂.flatMap (fun x => A x ++ B x), ?_, ?_⟩
  · rw [List.flatMap_append, List.flatMap_cons, if_pos rfl, e o₁ hnd.1.1, e o₂ hnd.1.2]
    simp
  · rw [List.flatMap_append, List.flatMap_cons]
    simp

/-- The letters of the strands of a product with a factor `chord j j`, compared with those of
the product without this factor: the end points above the new chord move up by two, and the
strand `j` gets the new chord as a doubled letter. -/
theorem exists_strandLetters_mul_chord_mul (D E : Diagram ι) (j : ι) :
    ∃ (g : Finset (Sym2 (ι × ℕ)) → Finset (Sym2 (ι × ℕ))) (L : Finset (Sym2 (ι × ℕ)))
      (A B : ι → List (Finset (Sym2 (ι × ℕ)))), Function.Injective g ∧ (∀ ℓ, g ℓ ≠ L) ∧
      (∀ x, (D * chord j j * E).strandLetters x =
        A x ++ (if x = j then [L, L] else []) ++ B x) ∧
      ∀ x, ((D * E).strandLetters x).map g = A x ++ B x := by
  -- the map of the end points that makes room for the new chord
  set ins : ι × ℕ → ι × ℕ :=
    fun z => if z.1 = j ∧ E.count j ≤ z.2 then (z.1, z.2 + 2) else z with hins
  have hins_inj : Function.Injective ins := by
    intro a b hab
    simp only [hins] at hab
    split_ifs at hab with h1 h2 h2
    · exact Prod.ext (Prod.mk.inj hab).1 (Nat.add_right_cancel (Prod.mk.inj hab).2)
    · exact absurd ⟨hab ▸ h1.1, hab ▸ (by simp only; omega)⟩ h2
    · exact absurd ⟨hab.symm ▸ h2.1, hab.symm ▸ (by simp only; omega)⟩ h1
    · exact hab
  set L : Finset (Sym2 (ι × ℕ)) := {s((j, E.count j), (j, E.count j + 1))} with hL
  refine ⟨Finset.image (Sym2.map ins), L,
    fun x => ((D.strandLetters x).map
      (Finset.image (Sym2.map fun z : ι × ℕ => (z.1, z.2 + E.count z.1)))).map
        (Finset.image (Sym2.map ins)),
    fun x => (E.strandLetters x).map (Finset.image (Sym2.map ins)),
    Finset.image_injective (Sym2.map.injective hins_inj), ?_, ?_, ?_⟩
  · -- the new chord is not in the image
    intro ℓ h
    have hmem : s((j, E.count j), (j, E.count j + 1)) ∈ Finset.image (Sym2.map ins) ℓ := by
      rw [h, hL]
      exact Finset.mem_singleton_self _
    obtain ⟨c, -, hc⟩ := Finset.mem_image.mp hmem
    have hz : (j, E.count j) ∈ Sym2.map ins c := by
      rw [hc]
      exact Sym2.mem_mk_left _ _
    obtain ⟨z, -, hz⟩ := Sym2.mem_map.mp hz
    simp only [hins] at hz
    split_ifs at hz with h1
    · have := (Prod.mk.inj hz).2
      omega
    · exact h1 ⟨by rw [hz], by rw [hz]⟩
  · intro x
    beta_reduce
    rw [strandLetters_mul, strandLetters_mul, strandLetters_chord_diag, List.map_append,
      List.map_map, List.map_map]
    congr 1
    · congr 1
      · -- the letters of `D`
        refine List.map_congr_left fun ℓ _ => ?_
        simp only [Function.comp_apply, Finset.image_image]
        refine Finset.image_congr fun c _ => ?_
        simp only [Function.comp_apply, Sym2.map_map]
        refine congrArg (fun f => Sym2.map f c) (funext fun z => ?_)
        simp only [hins, count_chord_diag]
        by_cases hz : z.1 = j
        · rw [if_pos hz, if_pos ⟨hz, by rw [hz]; omega⟩]
          exact Prod.ext rfl (by simp only; omega)
        · rw [if_neg hz, if_neg (fun h => hz h.1), add_zero]
      · -- the new chord
        by_cases hx : x = j
        · rw [if_pos hx, if_pos hx, List.map_cons, List.map_cons, List.map_nil,
            Finset.image_singleton, Sym2.map_mk, hL]
          simp only [zero_add, Nat.add_comm 1]
        · rw [if_neg hx, if_neg hx, List.map_nil]
    · -- the letters of `E` do not move
      symm
      conv_rhs => rw [← List.map_id (E.strandLetters x)]
      refine List.map_congr_left fun ℓ hℓ => ?_
      unfold strandLetters at hℓ
      obtain ⟨h, -, rfl⟩ := List.mem_map.mp hℓ
      rw [id]
      conv_rhs => rw [← Finset.image_id (s := chordsAt E.chords (x, h))]
      refine Finset.image_congr fun c hc => ?_
      have hcE : c ∈ E.chords := (Finset.mem_filter.mp hc).1
      rw [id]
      have hid : c = Sym2.map id c := by rw [Sym2.map_id, id]
      conv_rhs => rw [hid]
      refine Sym2.map_congr fun z hz => ?_
      have hlt := (E.mem_points_iff z.1 z.2).mp (Raw.mem_points.mpr ⟨c, hcE, hz⟩)
      have hnot : ¬(z.1 = j ∧ E.count j ≤ z.2) := by
        rintro ⟨h1, h2⟩
        rw [h1] at hlt
        omega
      simp only [hins]
      rw [if_neg hnot, id]
  · intro x
    beta_reduce
    rw [strandLetters_mul, List.map_append]

/-- The closure of a product with a factor `chord j j`: the class of its Gauss word is the class
of the diagram with one chord times the class of the Gauss word of the product without this
factor. -/
theorem ofWords_closureWord_mul_chord_mul (R : Type*) [CommRing R] {o : List ι}
    (ho : ∀ s, s ∈ o) (hnd : o.Nodup) (D E : Diagram ι) (j : ι) :
    Space.ofWords R (fun _ : Fin 1 => (D * chord j j * E).closureWord o) =
      Space.of R (OnCircles.mk ![[0, 0]] (by decide)) *
        Space.ofWords R (fun _ : Fin 1 => (D * E).closureWord o) := by
  obtain ⟨g, L, A, B, hg, hL, h1, h2⟩ := exists_strandLetters_mul_chord_mul D E j
  obtain ⟨P, Q, hPQ', hPQ⟩ := exists_flatMap_eq_append_cons_cons hnd (ho j) A B L
  have hW' : o.flatMap (D * chord j j * E).strandLetters = P ++ L :: L :: Q := by
    rw [← hPQ']
    exact List.flatMap_congr fun x _ => h1 x
  have hW : (o.flatMap (D * E).strandLetters).map g = P ++ Q := by
    rw [← hPQ, List.map_flatMap]
    exact List.flatMap_congr fun x _ => h2 x
  have hLPQ : L ∉ P ++ Q := by
    rw [← hW]
    intro h
    obtain ⟨ℓ, -, hℓ⟩ := List.mem_map.mp h
    exact hL ℓ hℓ
  have hsub : ∀ s ∈ P ++ Q, s ∈ P ++ L :: L :: Q := by
    intro s hs
    rcases List.mem_append.mp hs with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have hnot : ∀ S : List (Finset (Sym2 (ι × ℕ))), (∀ s ∈ S, s ∈ P ++ Q) →
      (P ++ L :: L :: Q).idxOf L ∉ S.map (P ++ L :: L :: Q).idxOf := by
    intro S hS h
    obtain ⟨ℓ, hℓ, e⟩ := List.mem_map.mp h
    have : ℓ = L := (List.idxOf_inj (hsub ℓ (hS ℓ hℓ))).1 e
    exact hLPQ (this ▸ hS ℓ hℓ)
  have e1 : firstPlaces (P ++ L :: L :: Q) =
      P.map (P ++ L :: L :: Q).idxOf ++ (P ++ L :: L :: Q).idxOf L ::
        (P ++ L :: L :: Q).idxOf L :: Q.map (P ++ L :: L :: Q).idxOf := by
    unfold firstPlaces
    rw [List.map_append, List.map_cons, List.map_cons]
  have e2 : Space.ofWords R (fun _ : Fin 1 => firstPlaces (P ++ Q)) =
      Space.ofWords R (fun _ : Fin 1 =>
        P.map (P ++ L :: L :: Q).idxOf ++ Q.map (P ++ L :: L :: Q).idxOf) := by
    rw [← List.map_append]
    exact Space.ofWords_firstPlaces R (P ++ Q) (P ++ L :: L :: Q).idxOf
      fun s hs t _ h => (List.idxOf_inj (hsub s hs)).1 h
  have e3 : firstPlaces (o.flatMap (D * E).strandLetters) = firstPlaces (P ++ Q) := by
    rw [← hW]
    exact (firstPlaces_map _ g fun s _ t _ h => hg h).symm
  rw [closureWord_eq_firstPlaces ho hnd, closureWord_eq_firstPlaces ho hnd, hW', e3, e1, e2]
  exact Space.ofWords_append_cons_cons R _ _
    (hnot P fun s hs => List.mem_append_left _ hs) (hnot Q fun s hs => List.mem_append_right _ hs)

end Diagram

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R]

/-- An isolated chord comes out of a closure as a factor: the closure of `x * chord j j * y` is
the class of the diagram with one chord times the closure of `x * y`. -/
theorem closure_mul_chord_mul {o : List ι} (hnd : o.Nodup) (j : ι) (x y : ChordAlgebra R ι) :
    closure R o (x * of R ι (chord j j) * y) =
      Space.of R (OnCircles.mk ![[0, 0]] (by decide)) * closure R o (x * y) := by
  by_cases ho : ∀ s, s ∈ o
  · have hx : x ∈ Submodule.span R (Set.range (of R ι)) := by
      rw [span_range_of]
      exact Submodule.mem_top
    have hy : y ∈ Submodule.span R (Set.range (of R ι)) := by
      rw [span_range_of]
      exact Submodule.mem_top
    induction hx using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add, add_mul, ha, hb, mul_add]
    | smul c a _ ha => simp only [map_smul, smul_mul_assoc, ha, mul_smul_comm]
    | mem x hx =>
      obtain ⟨D, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | zero => simp
      | add a b _ _ ha hb => simp only [map_add, mul_add, ha, hb]
      | smul c a _ ha => simp only [map_smul, mul_smul_comm, ha]
      | mem y hy =>
        obtain ⟨E, rfl⟩ := hy
        rw [← map_mul, ← map_mul, ← map_mul, closure_of_eq_ofWords R ho,
          closure_of_eq_ofWords R ho]
        exact ofWords_closureWord_mul_chord_mul R ho hnd D E j
  · rw [closure_eq_zero R ho]
    simp

/-- An isolated chord comes out of a closure along a permutation as a factor (the framed twin of
`StrandChord.ChordAlgebra.toReduced_closurePerm_mul_chord_mul`). -/
theorem closurePerm_mul_chord_mul [Fintype ι] (s : Equiv.Perm ι) (x₀ j : ι)
    (x y : ChordAlgebra R ι) :
    closurePerm R s x₀ (x * of R ι (chord j j) * y) =
      Space.of R (OnCircles.mk ![[0, 0]] (by decide)) * closurePerm R s x₀ (x * y) := by
  unfold closurePerm
  by_cases ho : ∀ a, a ∈ List.iterate (⇑s⁻¹) x₀ (Fintype.card ι)
  · exact closure_mul_chord_mul R (Equiv.Perm.nodup_iterate_of_mem ho) j x y
  · rw [closure_eq_zero R ho]
    simp

end ChordAlgebra

end StrandChord
