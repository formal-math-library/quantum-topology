/-
The deframing operator fixes the closure of the zigzag of the Knizhnik–Zamolodchikov associator.
-/
import Canon.Lemmas.ChordDiagram.Deframing
import Canon.Lemmas.StrandChord.ClosureTurn
import Canon.Lemmas.StrandChord.GlueAlgebra
import Canon.Lemmas.StrandChord.KZ
import Canon.Lemmas.StrandChord.Zigzag
import Canon.Lemmas.KZAssociator.Shift
import Canon.StrandChord.KZAssociator
import Canon.Lemmas.RingTheory.FreeAlgebraWords

/-!
# Deframing the closure of the zigzag

The zigzag of the Knizhnik–Zamolodchikov associator `Φ_KZ`, closed to a circle, is a series of
chord diagrams on a circle without framing part: the deframing operator fixes each of its terms
(`StrandChord.deframe_closure_component_zigzag_kzAssociator`).

The proof works with words.  A term of `Φ_KZ` is the value of a noncommutative polynomial `y` in
two letters at the chords `c u₀₁`, `c u₁₂` on three strands.

* For a word in the two letters, the closure of its zigzag is, up to sign, the class of an
  explicit Gauss word (`StrandChord.zigzagWord`,
  `StrandChord.ChordAlgebra.closure_glue_zigzag_prod_chord`), and the deframing of that class is
  a sum over the sets of letters that are kept
  (`StrandChord.deframe_ofWords_zigzagWord`).
* The same sum is the closure, on five strands with the second and the last turned, of the value
  of the word at `c u₀₁ - c u₃₄`, `c u₁₂ - c u₃₄`: the chords `u₃₄` become nested isolated chords
  (`StrandChord.ChordAlgebra.closure_glue_turn_prod_chord_five`,
  `StrandChord.ChordAlgebra.deframe_closure_glue_zigzag_lift`).
* The chord `u₃₄` commutes with `u₀₁` and `u₁₂`, so the value of `Φ_KZ` does not change when a
  multiple of it is added to both (`StrandChord.lift_component_phi_add_chord`).
-/

/-- The product of multiples by one scalar is the multiple of the product by a power of the
scalar. -/
theorem List.prod_map_smul_eq_pow_smul {R A α : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (c : R) (f : α → A) (l : List α) :
    (l.map fun x => c • f x).prod = c ^ l.length • (l.map f).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.length_cons,
      smul_mul_smul_comm, pow_succ']

/-- A product of sums `a • f (u i) + b • f v` over a list of named factors, expanded over the
sets `J` of names of the factors in which the first summand is taken. -/
theorem List.prod_map_smul_add_smul {R A M α : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    [Monoid M] (f : M →* A) (a b : R) (u : α → M) (v : M) (l : List (ℕ × α))
    (hl : (l.map Prod.fst).Nodup) :
    (l.map fun c => a • f (u c.2) + b • f v).prod
      = ∑ J ∈ (l.map Prod.fst).toFinset.powerset,
          (a ^ (l.filter fun c => c.1 ∈ J).length * b ^ (l.filter fun c => c.1 ∉ J).length) •
            f ((l.map fun c => if c.1 ∈ J then u c.2 else v).prod) := by
  induction l with
  | nil => simp
  | cons c l ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    have hc : c.1 ∉ (l.map Prod.fst).toFinset := fun h => hl.1 (List.mem_toFinset.mp h)
    rw [List.map_cons, List.prod_cons, ih hl.2, List.map_cons, List.toFinset_cons,
      Finset.sum_powerset_insert hc, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J hJ => ?_
    have hJ' : c.1 ∉ J := fun h => hc (Finset.mem_powerset.mp hJ h)
    have hne : ∀ c' ∈ l, c'.1 ≠ c.1 := fun c' hc' h =>
      hl.1 (h ▸ List.mem_map.mpr ⟨c', hc', rfl⟩)
    have h1 : (l.map fun c' => if c'.1 ∈ insert c.1 J then u c'.2 else v)
        = l.map fun c' => if c'.1 ∈ J then u c'.2 else v := by
      refine List.map_congr_left fun c' hc' => ?_
      simp only [Finset.mem_insert, hne c' hc', false_or]
    have h2 : (l.filter fun c' => c'.1 ∈ insert c.1 J) = l.filter fun c' => c'.1 ∈ J := by
      refine List.filter_congr fun c' hc' => ?_
      simp only [Finset.mem_insert, hne c' hc', false_or]
    have h3 : (l.filter fun c' => c'.1 ∉ insert c.1 J) = l.filter fun c' => c'.1 ∉ J := by
      refine List.filter_congr fun c' hc' => ?_
      simp only [Finset.mem_insert, hne c' hc', false_or]
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, if_neg hJ',
      if_pos (Finset.mem_insert_self _ _), h1, List.filter_cons_of_neg (by simpa using hJ'),
      List.filter_cons_of_pos (by simpa using hJ'),
      List.filter_cons_of_pos (by simp), List.filter_cons_of_neg (by simp), h2, h3,
      List.length_cons, List.length_cons, map_mul, map_mul, add_mul, smul_mul_smul_comm,
      smul_mul_smul_comm, pow_succ, pow_succ, add_comm]
    congr 2 <;> ring

/-- Every list has a naming of its places by different natural numbers. -/
theorem List.exists_map_snd_eq {α : Type*} (w : List α) :
    ∃ l : List (ℕ × α), (l.map Prod.fst).Nodup ∧ l.map Prod.snd = w := by
  refine ⟨w.zipIdx.map Prod.swap, ?_, ?_⟩
  · rw [List.map_map]
    have : (Prod.fst ∘ Prod.swap : α × ℕ → ℕ) = Prod.snd := rfl
    rw [this, List.zipIdx_map_snd]
    exact List.nodup_range' _
  · rw [List.map_map]
    have : (Prod.snd ∘ Prod.swap : α × ℕ → α) = Prod.fst := rfl
    rw [this, List.zipIdx_map_fst]

/-- The value of an algebra map out of the free algebra on a word: the product of the values of
its letters, the letters being named. -/
theorem FreeAlgebra.lift_basisFreeMonoid_eq_prod (R : Type*) [CommSemiring R] {A : Type*}
    [Semiring A] [Algebra R A] {X : Type*} (g : X → A) (w : FreeMonoid X) (l : List (ℕ × X))
    (hl : l.map Prod.snd = FreeMonoid.toList w) :
    FreeAlgebra.lift R g (FreeAlgebra.basisFreeMonoid R X w) = (l.map fun c => g c.2).prod := by
  rw [FreeAlgebra.basisFreeMonoid_apply, FreeMonoid.lift_apply, map_list_prod, List.map_map, ← hl,
    List.map_map]
  congr 1
  refine List.map_congr_left fun c _ => ?_
  simp

namespace ChordDiagram

variable (R : Type*) [CommRing R]

/-- Nested chords at the end of a word on a circle are isolated chords: the class of a word
`P L L⁻¹`, where the letters of `L` are distinct and do not occur in `P`, is the product of a
power of the diagram with one chord and the class of `P`. -/
theorem Space.ofWords_append_append_reverse (P L : List ℕ) (hL : L.Nodup)
    (hPL : ∀ a ∈ L, a ∉ P) :
    Space.ofWords R (fun _ : Fin 1 => P ++ (L ++ L.reverse))
      = Space.of R (OnCircles.mk ![[0, 0]] (by decide)) ^ L.length
        * Space.ofWords R (fun _ : Fin 1 => P) := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton L a ih =>
    rw [List.nodup_append] at hL
    have haL : a ∉ L := fun h => hL.2.2 a h a (List.mem_singleton_self a) rfl
    have haP : a ∉ P := hPL a (List.mem_append_right _ (List.mem_singleton_self a))
    have e : P ++ (L ++ [a] ++ (L ++ [a]).reverse) = (P ++ L) ++ a :: a :: L.reverse := by
      simp
    rw [e, Space.ofWords_append_cons_cons R (P ++ L) L.reverse
        (fun h => (List.mem_append.mp h).elim haP haL) (fun h => haL (List.mem_reverse.mp h)),
      List.append_assoc, ih hL.1 fun b hb => hPL b (List.mem_append_left _ hb),
      List.length_append, List.length_singleton, pow_succ', mul_assoc]

/-- The formula for the deframing operator on the class of a word on one circle in which every
letter occurs twice. -/
theorem deframe_ofWords_eq_sum_pow_mul {W : List ℕ} (hW : ∀ a ∈ W, W.count a = 2) :
    deframe R 1 (Space.ofWords R (fun _ : Fin 1 => W))
      = ∑ J ∈ W.toFinset.powerset,
          (-Space.of R (OnCircles.mk ![[0, 0]] (by decide))) ^ (W.toFinset.card - J.card)
            * Space.ofWords R (fun _ : Fin 1 => W.filter (· ∈ J)) := by
  have hw : IsCode (fun _ : Fin 1 => W) := isCode_one_iff.mpr hW
  rw [Space.ofWords_of_isCode R hw, deframe_of_mk_eq_sum_pow_mul R hw]

end ChordDiagram

namespace StrandChord

open ChordDiagram

/-! ### The closure of a product of chords on turned strands -/

section Turn

variable {ι : Type*} [DecidableEq ι]

namespace Diagram

/-- The Gauss word of the closure of a product of chords between different strands, some of the
strands being turned upside down: strand by strand, the names of the chords that end on the
strand, in the order of the product, and in the opposite order on a turned strand. -/
theorem closureWord_glue_turn_prod_chord {T : Type*} [DecidableEq T] {o : List ι}
    (ho : ∀ s, s ∈ o) (hnd : o.Nodup) (r : ι → Bool) (cs : List (T × ι × ι))
    (hcs : ∀ c ∈ cs, c.2.1 ≠ c.2.2) (hT : (cs.map Prod.fst).Nodup) :
    (((cs.map fun c => chord c.2.1 c.2.2).prod).glue (fun s => (s, 0)) r).closureWord o
      = firstPlaces (o.flatMap fun x =>
          if r x then ((cs.filter fun c => c.2.1 = x ∨ c.2.2 = x).map Prod.fst).reverse
          else (cs.filter fun c => c.2.1 = x ∨ c.2.2 = x).map Prod.fst) := by
  obtain ⟨g, -, hg2, hg3⟩ := exists_strandLetters_prod_chord cs hcs hT
  rw [closureWord_glue_turn ho hnd]
  have h : (o.flatMap fun x =>
        if r x then (((cs.map fun c => chord c.2.1 c.2.2).prod).strandLetters x).reverse
        else ((cs.map fun c => chord c.2.1 c.2.2).prod).strandLetters x)
      = (o.flatMap fun x =>
          if r x then ((cs.filter fun c => c.2.1 = x ∨ c.2.2 = x).map Prod.fst).reverse
          else (cs.filter fun c => c.2.1 = x ∨ c.2.2 = x).map Prod.fst).map g := by
    rw [List.map_flatMap]
    congr 1
    funext x
    rw [hg3 x]
    split_ifs
    · rw [List.map_reverse]
    · rfl
  rw [h]
  refine firstPlaces_map _ g ?_
  have hmem : ∀ u ∈ o.flatMap (fun x =>
      if r x then ((cs.filter fun c => c.2.1 = x ∨ c.2.2 = x).map Prod.fst).reverse
      else (cs.filter fun c => c.2.1 = x ∨ c.2.2 = x).map Prod.fst), u ∈ cs.map Prod.fst := by
    intro u hu
    obtain ⟨x, -, hu⟩ := List.mem_flatMap.mp hu
    have hu' : u ∈ (cs.filter fun c => c.2.1 = x ∨ c.2.2 = x).map Prod.fst := by
      split_ifs at hu
      · exact List.mem_reverse.mp hu
      · exact hu
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hu'
    exact List.mem_map.mpr ⟨c', List.mem_of_mem_filter hc', rfl⟩
  intro t ht t' ht' e
  exact hg2 t (hmem t ht) t' (hmem t' ht') e

/-- The sign under gluing of a chord between two different strands exactly one of which is
turned. -/
theorem glueSign_chord_of_xor {r : ι → Bool} {i j : ι} (h : i ≠ j) (hr : xor (r i) (r j) = true) :
    glueSign r (chord i j) = -1 := by
  unfold glueSign
  rw [chords_chord h, Raw.points_singleton]
  have hne : ((i, 0) : ι × ℕ) ≠ (j, 0) := fun e => h (Prod.mk.inj e).1
  by_cases hi : r i = true
  · have hj : r j = false := by
      rw [hi] at hr
      simpa using hr
    rw [Finset.filter_insert, if_pos hi, Finset.filter_singleton, if_neg (by simp [hj])]
    simp
  · have hi' : r i = false := by simpa using hi
    have hj : r j = true := by
      rw [hi'] at hr
      simpa using hr
    rw [Finset.filter_insert, if_neg hi, Finset.filter_singleton, if_pos hj]
    simp

/-- The sign under gluing of a product of chords between different strands each of which has
exactly one end on a turned strand. -/
theorem glueSign_prod_chord_of_xor {r : ι → Bool} (cs : List (ι × ι))
    (hcs : ∀ c ∈ cs, c.1 ≠ c.2 ∧ xor (r c.1) (r c.2) = true) :
    glueSign r ((cs.map fun c => chord c.1 c.2).prod) = (-1) ^ cs.length := by
  induction cs with
  | nil =>
    rw [List.map_nil, List.prod_nil, List.length_nil, pow_zero]
    exact glueSign_one r
  | cons c cs ih =>
    rw [List.map_cons, List.prod_cons, glueSign_mul,
      glueSign_chord_of_xor (hcs c List.mem_cons_self).1 (hcs c List.mem_cons_self).2,
      ih fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'), List.length_cons, pow_succ]
    ring

end Diagram

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R]

/-- The closure of a product of chords between different strands, some of the strands being
turned upside down: up to the sign of the turning, the class of the word that lists, strand by
strand, the names of the chords that end on the strand, in the order of the product, and in the
opposite order on a turned strand. -/
theorem closure_glue_turn_prod_chord {o : List ι} (ho : ∀ s, s ∈ o) (hnd : o.Nodup)
    (r : ι → Bool) (cs : List (ℕ × ι × ι)) (hcs : ∀ c ∈ cs, c.2.1 ≠ c.2.2)
    (hT : (cs.map Prod.fst).Nodup) :
    closure R o (glue R (fun s => (s, 0)) r
        (of R ι ((cs.map fun c => chord c.2.1 c.2.2).prod)))
      = glueSign r ((cs.map fun c => chord c.2.1 c.2.2).prod) •
        Space.ofWords R (fun _ : Fin 1 => o.flatMap fun x =>
          if r x then ((cs.filter fun c => c.2.1 = x ∨ c.2.2 = x).map Prod.fst).reverse
          else (cs.filter fun c => c.2.1 = x ∨ c.2.2 = x).map Prod.fst) := by
  have hp : Function.Injective (fun s : ι => (s, 0)) := fun a b h => (Prod.mk.inj h).1
  rw [glue_of R hp, map_zsmul, closure_of_eq_ofWords R ho,
    closureWord_glue_turn_prod_chord ho hnd r cs hcs hT,
    Space.ofWords_firstPlaces R _ id fun s _ t _ h => h, List.map_id]

/-- The closure of a product of named chords, each between two different strands exactly one of
which is turned upside down. -/
theorem closure_glue_turn_prod_chord_of_xor {α : Type*} {o : List ι} (ho : ∀ s, s ∈ o)
    (hnd : o.Nodup) (r : ι → Bool) (e : ℕ × α → ι × ι) (l : List (ℕ × α))
    (he : ∀ c ∈ l, (e c).1 ≠ (e c).2 ∧ xor (r (e c).1) (r (e c).2) = true)
    (hl : (l.map Prod.fst).Nodup) :
    closure R o (glue R (fun s => (s, 0)) r
        (of R ι ((l.map fun c => chord (e c).1 (e c).2).prod)))
      = (-1 : R) ^ l.length •
        Space.ofWords R (fun _ : Fin 1 => o.flatMap fun x =>
          if r x then ((l.filter fun c => (e c).1 = x ∨ (e c).2 = x).map Prod.fst).reverse
          else (l.filter fun c => (e c).1 = x ∨ (e c).2 = x).map Prod.fst) := by
  have e1 : ((l.map fun c => (c.1, e c)).map fun c => chord c.2.1 c.2.2)
      = l.map fun c => chord (e c).1 (e c).2 := by
    rw [List.map_map]
    rfl
  have e2 : ∀ x, ((l.map fun c => (c.1, e c)).filter fun c => c.2.1 = x ∨ c.2.2 = x).map Prod.fst
      = (l.filter fun c => (e c).1 = x ∨ (e c).2 = x).map Prod.fst := by
    intro x
    rw [List.filter_map, List.map_map]
    rfl
  have e3 : ((l.map e).map fun c => chord c.1 c.2) = l.map fun c => chord (e c).1 (e c).2 := by
    rw [List.map_map]
    rfl
  have h := closure_glue_turn_prod_chord R ho hnd r (l.map fun c => (c.1, e c))
    (by
      intro c hc
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
      exact (he c' hc').1)
    (by
      rw [List.map_map]
      exact hl)
  have hs := glueSign_prod_chord_of_xor (r := r) (l.map e) (by
    intro c hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    exact he c' hc')
  rw [e3, List.length_map] at hs
  rw [e1, hs] at h
  simp only [e2] at h
  rw [h, ← Int.cast_smul_eq_zsmul R]
  simp

end ChordAlgebra

end Turn

/-! ### The word of a zigzag -/

/-- The Gauss word of the closure of the zigzag of a word in two letters whose letters are
named: the names of the letters `0`, then all the names in the opposite order, then the names of
the letters `1`.  The first strand of a chord of the first kind lies on top, the middle strand,
on which every chord ends, is turned, and the last strand of a chord of the second kind lies at
the bottom. -/
def zigzagWord (l : List (ℕ × Fin 2)) : List ℕ :=
  (l.filter fun c => c.2 = 0).map Prod.fst ++
    ((l.map Prod.fst).reverse ++ (l.filter fun c => c.2 = 1).map Prod.fst)

/-- Every name occurs in the word of the zigzag twice as often as in the list of names. -/
theorem count_zigzagWord (l : List (ℕ × Fin 2)) (a : ℕ) :
    (zigzagWord l).count a = 2 * (l.map Prod.fst).count a := by
  unfold zigzagWord
  induction l with
  | nil => simp
  | cons c l ih =>
    obtain ⟨t, x⟩ := c
    simp only [List.count_append, List.count_reverse, List.map_cons, List.reverse_cons,
      List.filter_cons] at ih ⊢
    fin_cases x <;> simp [List.count_cons] at ih ⊢ <;> omega

/-- The names in the word of the zigzag are the names of the letters. -/
theorem mem_zigzagWord {l : List (ℕ × Fin 2)} {a : ℕ} :
    a ∈ zigzagWord l ↔ a ∈ l.map Prod.fst := by
  rw [← List.count_pos_iff, ← List.count_pos_iff, count_zigzagWord]
  omega

/-- Keeping the letters with names in a set keeps their names in the word of the zigzag. -/
theorem zigzagWord_filter (l : List (ℕ × Fin 2)) (J : Finset ℕ) :
    (zigzagWord l).filter (· ∈ J) = zigzagWord (l.filter fun c => c.1 ∈ J) := by
  unfold zigzagWord
  simp only [List.filter_append, List.filter_map, List.filter_reverse, List.filter_filter]
  have h : ∀ x : Fin 2, (fun a : ℕ × Fin 2 => ((fun y => decide (y ∈ J)) ∘ Prod.fst) a &&
      decide (a.2 = x)) = fun a => decide (a.2 = x) && decide (a.1 ∈ J) := by
    intro x
    funext a
    simp [Bool.and_comm]
  rw [h 0, h 1]
  rfl

/-- The deframing of the class of the word of a zigzag: the sum, over the sets `J` of names, of
the word of the letters with names in `J` times a power of minus the diagram with one chord. -/
theorem deframe_ofWords_zigzagWord (R : Type*) [CommRing R] (l : List (ℕ × Fin 2))
    (hl : (l.map Prod.fst).Nodup) :
    deframe R 1 (Space.ofWords R (fun _ : Fin 1 => zigzagWord l))
      = ∑ J ∈ (l.map Prod.fst).toFinset.powerset,
          (-Space.of R (OnCircles.mk ![[0, 0]] (by decide))) ^ (l.filter fun c => c.1 ∉ J).length
            * Space.ofWords R (fun _ : Fin 1 => zigzagWord (l.filter fun c => c.1 ∈ J)) := by
  have hW : ∀ a ∈ zigzagWord l, (zigzagWord l).count a = 2 := by
    intro a ha
    rw [count_zigzagWord, List.count_eq_one_of_mem hl (mem_zigzagWord.mp ha)]
  have htf : (zigzagWord l).toFinset = (l.map Prod.fst).toFinset := by
    ext a
    rw [List.mem_toFinset, List.mem_toFinset, mem_zigzagWord]
  rw [deframe_ofWords_eq_sum_pow_mul R hW, htf]
  refine Finset.sum_congr rfl fun J hJ => ?_
  have hcard : (l.filter fun c => c.1 ∉ J).length = (l.map Prod.fst).toFinset.card - J.card := by
    have e : ((l.filter fun c => c.1 ∉ J).map Prod.fst) = (l.map Prod.fst).filter (· ∉ J) := by
      rw [List.filter_map]
      rfl
    calc (l.filter fun c => c.1 ∉ J).length
        = ((l.map Prod.fst).filter (· ∉ J)).length := by rw [← e, List.length_map]
      _ = ((l.map Prod.fst).filter (· ∉ J)).toFinset.card :=
        (List.toFinset_card_of_nodup (hl.filter _)).symm
      _ = ((l.map Prod.fst).toFinset \ J).card := by
        congr 1
        ext x
        simp
      _ = (l.map Prod.fst).toFinset.card - J.card :=
        Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hJ)
  rw [zigzagWord_filter, hcard]

/-! ### Closures of products of the two chords -/

/-- The two strands joined by a chord of the first or of the second kind on three strands: the
first two strands, or the last two. -/
def zigzagEnds (x : Fin 2) : Fin 3 × Fin 3 :=
  if x = 0 then (0, 1) else (1, 2)

/-- The two strands joined by a chord on five strands: a chord of the first kind joins the first
two strands, a chord of the second kind the second and the third, and a chord of no kind the
last two strands. -/
def zigzagEndsFive : Option (Fin 2) → Fin 5 × Fin 5
  | some x => if x = 0 then (0, 1) else (1, 2)
  | none => (3, 4)

namespace ChordAlgebra

open Diagram

variable (R : Type*) [CommRing R]

/-- The closure of a glued zigzag is the closure, along the three strands in their order, of the
element with its middle strand turned. -/
theorem closure_glue_zigzag (x : ChordAlgebra R (Fin 3)) :
    closure R [0] (glue R ![((0 : Fin 1), 2), (0, 1), (0, 0)] ![false, true, false] x)
      = closure R [0, 1, 2] (glue R (fun s : Fin 3 => (s, 0)) ![false, true, false] x) := by
  have hp : Function.Injective (fun s : Fin 3 => (s, 0)) := fun a b h => (Prod.mk.inj h).1
  have hp' : Function.Injective ![((0 : Fin 1), 2), (0, 1), (0, 0)] := by decide
  rw [← glue_glue R hp hp' ![false, true, false] (fun _ => false) hp' (fun _ => rfl)
      (fun a b _ h => Or.inl h) (fun a => (Bool.xor_false _).symm) x,
    closure_glue R hp' (o := [0, 1, 2]) (o' := [0]) (by decide) (by decide) (by decide)]

/-- The closure of the zigzag of a product of named chords of the two kinds: up to sign, the
class of the word of the zigzag. -/
theorem closure_glue_zigzag_prod_chord (l : List (ℕ × Fin 2)) (hl : (l.map Prod.fst).Nodup) :
    closure R [0] (glue R ![((0 : Fin 1), 2), (0, 1), (0, 0)] ![false, true, false]
        (of R (Fin 3) ((l.map fun c => chord (zigzagEnds c.2).1 (zigzagEnds c.2).2).prod)))
      = (-1 : R) ^ l.length • Space.ofWords R (fun _ : Fin 1 => zigzagWord l) := by
  have key : ∀ x : Fin 2, (zigzagEnds x).1 ≠ (zigzagEnds x).2 ∧
      xor (![false, true, false] (zigzagEnds x).1) (![false, true, false] (zigzagEnds x).2)
        = true := by decide
  have k0 : ∀ x : Fin 2, decide ((zigzagEnds x).1 = 0 ∨ (zigzagEnds x).2 = 0) = decide (x = 0) := by
    decide
  have k1 : ∀ x : Fin 2, decide ((zigzagEnds x).1 = 1 ∨ (zigzagEnds x).2 = 1) = true := by decide
  have k2 : ∀ x : Fin 2, decide ((zigzagEnds x).1 = 2 ∨ (zigzagEnds x).2 = 2) = decide (x = 1) := by
    decide
  rw [closure_glue_zigzag, closure_glue_turn_prod_chord_of_xor R (by decide) (by decide)
    ![false, true, false] (fun c : ℕ × Fin 2 => zigzagEnds c.2) l (fun c _ => key c.2) hl]
  have h0 : (l.filter fun c => (zigzagEnds c.2).1 = 0 ∨ (zigzagEnds c.2).2 = 0)
      = l.filter fun c => c.2 = 0 :=
    List.filter_congr fun c _ => k0 c.2
  have h1 : (l.filter fun c => (zigzagEnds c.2).1 = 1 ∨ (zigzagEnds c.2).2 = 1) = l :=
    List.filter_eq_self.mpr fun c _ => k1 c.2
  have h2 : (l.filter fun c => (zigzagEnds c.2).1 = 2 ∨ (zigzagEnds c.2).2 = 2)
      = l.filter fun c => c.2 = 1 :=
    List.filter_congr fun c _ => k2 c.2
  congr 2
  funext _
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h0, h1, h2]
  rfl

/-- The closure, along five strands the second and the last of which are turned, of a product of
named chords, those with names in `J` of the two kinds on the first three strands and the others
joining the last two strands: the chords on the last two strands become nested isolated chords,
that is a power of the diagram with one chord, and the others give the word of the zigzag. -/
theorem closure_glue_turn_prod_chord_five (J : Finset ℕ) (l : List (ℕ × Fin 2))
    (hl : (l.map Prod.fst).Nodup) :
    closure R [0, 1, 2, 3, 4] (glue R (fun s : Fin 5 => (s, 0)) ![false, true, false, false, true]
        (of R (Fin 5) ((l.map fun c => chord (zigzagEndsFive (if c.1 ∈ J then some c.2 else none)).1
          (zigzagEndsFive (if c.1 ∈ J then some c.2 else none)).2).prod)))
      = (-1 : R) ^ l.length •
        (Space.of R (OnCircles.mk ![[0, 0]] (by decide)) ^ (l.filter fun c => c.1 ∉ J).length *
          Space.ofWords R (fun _ : Fin 1 => zigzagWord (l.filter fun c => c.1 ∈ J))) := by
  rw [closure_glue_turn_prod_chord_of_xor R (by decide) (by decide)
    ![false, true, false, false, true]
    (fun c : ℕ × Fin 2 => zigzagEndsFive (if c.1 ∈ J then some c.2 else none)) l
    (fun c _ => by
      obtain ⟨t, x⟩ := c
      by_cases hJ : t ∈ J
      · fin_cases x <;> simp [zigzagEndsFive, hJ]
      · simp [zigzagEndsFive, hJ]) hl]
  have h0 : (l.filter fun c => (zigzagEndsFive (if c.1 ∈ J then some c.2 else none)).1 = 0 ∨
        (zigzagEndsFive (if c.1 ∈ J then some c.2 else none)).2 = 0)
      = (l.filter fun c => c.1 ∈ J).filter fun c => c.2 = 0 := by
    rw [List.filter_filter]
    refine List.filter_congr fun c _ => ?_
    obtain ⟨t, x⟩ := c
    by_cases hJ : t ∈ J
    · fin_cases x <;> simp [zigzagEndsFive, hJ]
    · simp [zigzagEndsFive, hJ]
  have h1 : (l.filter fun c => (zigzagEndsFive (if c.1 ∈ J then some c.2 else none)).1 = 1 ∨
        (zigzagEndsFive (if c.1 ∈ J then some c.2 else none)).2 = 1)
      = l.filter fun c => c.1 ∈ J := by
    refine List.filter_congr fun c _ => ?_
    obtain ⟨t, x⟩ := c
    by_cases hJ : t ∈ J
    · fin_cases x <;> simp [zigzagEndsFive, hJ]
    · simp [zigzagEndsFive, hJ]
  have h2 : (l.filter fun c => (zigzagEndsFive (if c.1 ∈ J then some c.2 else none)).1 = 2 ∨
        (zigzagEndsFive (if c.1 ∈ J then some c.2 else none)).2 = 2)
      = (l.filter fun c => c.1 ∈ J).filter fun c => c.2 = 1 := by
    rw [List.filter_filter]
    refine List.filter_congr fun c _ => ?_
    obtain ⟨t, x⟩ := c
    by_cases hJ : t ∈ J
    · fin_cases x <;> simp [zigzagEndsFive, hJ]
    · simp [zigzagEndsFive, hJ]
  have h3 : (l.filter fun c => (zigzagEndsFive (if c.1 ∈ J then some c.2 else none)).1 = 3 ∨
        (zigzagEndsFive (if c.1 ∈ J then some c.2 else none)).2 = 3)
      = l.filter fun c => c.1 ∉ J := by
    refine List.filter_congr fun c _ => ?_
    obtain ⟨t, x⟩ := c
    by_cases hJ : t ∈ J
    · fin_cases x <;> simp [zigzagEndsFive, hJ]
    · simp [zigzagEndsFive, hJ]
  have h4 : (l.filter fun c => (zigzagEndsFive (if c.1 ∈ J then some c.2 else none)).1 = 4 ∨
        (zigzagEndsFive (if c.1 ∈ J then some c.2 else none)).2 = 4)
      = l.filter fun c => c.1 ∉ J := by
    refine List.filter_congr fun c _ => ?_
    obtain ⟨t, x⟩ := c
    by_cases hJ : t ∈ J
    · fin_cases x <;> simp [zigzagEndsFive, hJ]
    · simp [zigzagEndsFive, hJ]
  have hw : ([0, 1, 2, 3, 4] : List (Fin 5)).flatMap (fun x =>
        if ![false, true, false, false, true] x = true then
          ((l.filter fun c => (zigzagEndsFive (if c.1 ∈ J then some c.2 else none)).1 = x ∨
            (zigzagEndsFive (if c.1 ∈ J then some c.2 else none)).2 = x).map Prod.fst).reverse
        else (l.filter fun c => (zigzagEndsFive (if c.1 ∈ J then some c.2 else none)).1 = x ∨
          (zigzagEndsFive (if c.1 ∈ J then some c.2 else none)).2 = x).map Prod.fst)
      = zigzagWord (l.filter fun c => c.1 ∈ J) ++
        ((l.filter fun c => c.1 ∉ J).map Prod.fst ++
          ((l.filter fun c => c.1 ∉ J).map Prod.fst).reverse) := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h0, h1, h2, h3, h4]
    unfold zigzagWord
    simp
  rw [hw, Space.ofWords_append_append_reverse R _ _
    (hl.sublist (List.filter_sublist.map Prod.fst)) (fun a ha ha' => by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
      obtain ⟨c', hc', e⟩ := List.mem_map.mp (mem_zigzagWord.mp ha')
      have h1 := (List.mem_filter.mp hc).2
      have h2 := (List.mem_filter.mp hc').2
      simp only [decide_eq_true_eq] at h1 h2
      exact h1 (e ▸ h2)), List.length_map]

/-- The closure of the zigzag of the value of a word at the two chords on three strands, scaled
by `c`. -/
theorem closure_glue_zigzag_lift_basis (c : R) (l : List (ℕ × Fin 2))
    (hl : (l.map Prod.fst).Nodup) :
    closure R [0] (glue R ![((0 : Fin 1), 2), (0, 1), (0, 0)] ![false, true, false]
        (l.map fun c' => (![c • of R (Fin 3) (chord 0 1), c • of R (Fin 3) (chord 1 2)] :
          Fin 2 → ChordAlgebra R (Fin 3)) c'.2).prod)
      = c ^ l.length • (-1 : R) ^ l.length • Space.ofWords R (fun _ : Fin 1 => zigzagWord l) := by
  have e : (l.map fun c' => (![c • of R (Fin 3) (chord 0 1), c • of R (Fin 3) (chord 1 2)] :
        Fin 2 → ChordAlgebra R (Fin 3)) c'.2)
      = l.map fun c' => c • of R (Fin 3) (chord (zigzagEnds c'.2).1 (zigzagEnds c'.2).2) := by
    refine List.map_congr_left fun c' _ => ?_
    obtain ⟨t, x⟩ := c'
    fin_cases x <;> rfl
  have e' : (l.map fun c' => of R (Fin 3) (chord (zigzagEnds c'.2).1 (zigzagEnds c'.2).2))
      = (l.map fun c' => chord (zigzagEnds c'.2).1 (zigzagEnds c'.2).2).map (of R (Fin 3)) := by
    rw [List.map_map]
    rfl
  rw [e, List.prod_map_smul_eq_pow_smul, e', ← map_list_prod, map_smul, map_smul,
    closure_glue_zigzag_prod_chord R l hl]

/-- The closure, along five strands the second and the last of which are turned, of the value of
a word at the sums of the two chords on the first three strands, scaled by `a`, and the chord
between the last two strands, scaled by `b`. -/
theorem closure_glue_turn_lift_basis_five (a b : R) (l : List (ℕ × Fin 2))
    (hl : (l.map Prod.fst).Nodup) :
    closure R [0, 1, 2, 3, 4] (glue R (fun s : Fin 5 => (s, 0)) ![false, true, false, false, true]
        (l.map fun c' => (![a • of R (Fin 5) (chord 0 1) + b • of R (Fin 5) (chord 3 4),
          a • of R (Fin 5) (chord 1 2) + b • of R (Fin 5) (chord 3 4)] :
            Fin 2 → ChordAlgebra R (Fin 5)) c'.2).prod)
      = ∑ J ∈ (l.map Prod.fst).toFinset.powerset,
          (a ^ (l.filter fun c' => c'.1 ∈ J).length * b ^ (l.filter fun c' => c'.1 ∉ J).length) •
            (-1 : R) ^ l.length •
              (Space.of R (OnCircles.mk ![[0, 0]] (by decide)) ^
                  (l.filter fun c' => c'.1 ∉ J).length *
                Space.ofWords R (fun _ : Fin 1 => zigzagWord (l.filter fun c' => c'.1 ∈ J))) := by
  have e : (l.map fun c' => (![a • of R (Fin 5) (chord 0 1) + b • of R (Fin 5) (chord 3 4),
        a • of R (Fin 5) (chord 1 2) + b • of R (Fin 5) (chord 3 4)] :
          Fin 2 → ChordAlgebra R (Fin 5)) c'.2)
      = l.map fun c' => a • of R (Fin 5)
          (chord (zigzagEndsFive (some c'.2)).1 (zigzagEndsFive (some c'.2)).2) +
        b • of R (Fin 5) (chord (zigzagEndsFive none).1 (zigzagEndsFive none).2) := by
    refine List.map_congr_left fun c' _ => ?_
    obtain ⟨t, x⟩ := c'
    fin_cases x <;> rfl
  rw [e, List.prod_map_smul_add_smul (of R (Fin 5)) a b
    (fun x : Fin 2 => chord (zigzagEndsFive (some x)).1 (zigzagEndsFive (some x)).2)
    (chord (zigzagEndsFive none).1 (zigzagEndsFive none).2) l hl, map_sum, map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  have e2 : (l.map fun c' => if c'.1 ∈ J then
        chord (zigzagEndsFive (some c'.2)).1 (zigzagEndsFive (some c'.2)).2
      else chord (zigzagEndsFive none).1 (zigzagEndsFive none).2)
      = l.map fun c' => chord (zigzagEndsFive (if c'.1 ∈ J then some c'.2 else none)).1
          (zigzagEndsFive (if c'.1 ∈ J then some c'.2 else none)).2 := by
    refine List.map_congr_left fun c' _ => ?_
    split_ifs <;> rfl
  rw [map_smul, map_smul, e2, closure_glue_turn_prod_chord_five R J l hl]

/-- The closure of the zigzag of the value of a noncommutative polynomial at the two chords on
three strands is its closure on five strands, the second and the last of them turned. -/
theorem closure_glue_turn_lift_five (c : R) (y : FreeAlgebra R (Fin 2)) :
    closure R [0, 1, 2, 3, 4] (glue R (fun s : Fin 5 => (s, 0)) ![false, true, false, false, true]
        (FreeAlgebra.lift R ![c • of R (Fin 5) (chord 0 1), c • of R (Fin 5) (chord 1 2)] y))
      = closure R [0] (glue R ![((0 : Fin 1), 2), (0, 1), (0, 0)] ![false, true, false]
        (FreeAlgebra.lift R ![c • of R (Fin 3) (chord 0 1), c • of R (Fin 3) (chord 1 2)] y)) := by
  have key : ((closure R [0, 1, 2, 3, 4]).comp
        (glue R (fun s : Fin 5 => (s, 0)) ![false, true, false, false, true])).comp
        (FreeAlgebra.lift R ![c • of R (Fin 5) (chord 0 1),
          c • of R (Fin 5) (chord 1 2)]).toLinearMap
      = ((closure R [0]).comp
        (glue R ![((0 : Fin 1), 2), (0, 1), (0, 0)] ![false, true, false])).comp
        (FreeAlgebra.lift R ![c • of R (Fin 3) (chord 0 1),
          c • of R (Fin 3) (chord 1 2)]).toLinearMap := by
    refine (FreeAlgebra.basisFreeMonoid R (Fin 2)).ext fun w => ?_
    obtain ⟨l, hl1, hl2⟩ := (FreeMonoid.toList w).exists_map_snd_eq
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [FreeAlgebra.lift_basisFreeMonoid_eq_prod R _ w l hl2,
      FreeAlgebra.lift_basisFreeMonoid_eq_prod R _ w l hl2,
      closure_glue_zigzag_lift_basis R c l hl1]
    have h5 := closure_glue_turn_lift_basis_five R c 0 l hl1
    simp only [zero_smul, add_zero] at h5
    rw [h5, Finset.sum_eq_single_of_mem (l.map Prod.fst).toFinset
      (Finset.mem_powerset.mpr subset_rfl)]
    · have hmem : ∀ c' ∈ l, c'.1 ∈ (l.map Prod.fst).toFinset := fun c' hc' =>
        List.mem_toFinset.mpr (List.mem_map.mpr ⟨c', hc', rfl⟩)
      have e1 : (l.filter fun c' => c'.1 ∈ (l.map Prod.fst).toFinset) = l :=
        List.filter_eq_self.mpr fun c' hc' => decide_eq_true (hmem c' hc')
      have e2 : (l.filter fun c' => c'.1 ∉ (l.map Prod.fst).toFinset) = [] :=
        List.filter_eq_nil_iff.mpr fun c' hc' => by
          simp only [decide_eq_true_eq, not_not]
          exact hmem c' hc'
      rw [e1, e2, List.length_nil, pow_zero, mul_one, pow_zero, one_mul]
    · intro J hJ hne
      have hex : ∃ c' ∈ l, c'.1 ∉ J := by
        obtain ⟨x, hx, hxJ⟩ := Finset.not_subset.mp fun h =>
          hne (Finset.Subset.antisymm (Finset.mem_powerset.mp hJ) h)
        obtain ⟨c', hc', rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        exact ⟨c', hc', hxJ⟩
      obtain ⟨c', hc', hc'J⟩ := hex
      have hpos : (l.filter fun c' => c'.1 ∉ J).length ≠ 0 := by
        rw [Ne, List.length_eq_zero_iff]
        exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hc', by simpa using hc'J⟩)
      rw [zero_pow hpos, mul_zero, zero_smul]
  exact LinearMap.congr_fun key y

/-- The deframing of the closure of the zigzag of the value of a noncommutative polynomial at
the two chords on three strands, scaled by `c`: its closure on five strands, the second and the
last of them turned, after the chord between the last two strands, scaled by `-c`, has been
added to both chords. -/
theorem deframe_closure_glue_zigzag_lift (c : R) (y : FreeAlgebra R (Fin 2)) :
    deframe R 1 (closure R [0] (glue R ![((0 : Fin 1), 2), (0, 1), (0, 0)] ![false, true, false]
        (FreeAlgebra.lift R ![c • of R (Fin 3) (chord 0 1), c • of R (Fin 3) (chord 1 2)] y)))
      = closure R [0, 1, 2, 3, 4]
        (glue R (fun s : Fin 5 => (s, 0)) ![false, true, false, false, true]
          (FreeAlgebra.lift R ![c • of R (Fin 5) (chord 0 1) + (-c) • of R (Fin 5) (chord 3 4),
            c • of R (Fin 5) (chord 1 2) + (-c) • of R (Fin 5) (chord 3 4)] y)) := by
  have key : (((deframe R 1).comp (closure R [0])).comp
        (glue R ![((0 : Fin 1), 2), (0, 1), (0, 0)] ![false, true, false])).comp
        (FreeAlgebra.lift R ![c • of R (Fin 3) (chord 0 1),
          c • of R (Fin 3) (chord 1 2)]).toLinearMap
      = ((closure R [0, 1, 2, 3, 4]).comp
        (glue R (fun s : Fin 5 => (s, 0)) ![false, true, false, false, true])).comp
        (FreeAlgebra.lift R ![c • of R (Fin 5) (chord 0 1) + (-c) • of R (Fin 5) (chord 3 4),
          c • of R (Fin 5) (chord 1 2) + (-c) • of R (Fin 5) (chord 3 4)]).toLinearMap := by
    refine (FreeAlgebra.basisFreeMonoid R (Fin 2)).ext fun w => ?_
    obtain ⟨l, hl1, hl2⟩ := (FreeMonoid.toList w).exists_map_snd_eq
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [FreeAlgebra.lift_basisFreeMonoid_eq_prod R _ w l hl2,
      FreeAlgebra.lift_basisFreeMonoid_eq_prod R _ w l hl2,
      closure_glue_zigzag_lift_basis R c l hl1,
      closure_glue_turn_lift_basis_five R c (-c) l hl1, map_smul, map_smul,
      deframe_ofWords_zigzagWord R l hl1, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    have hd : l.length = (l.filter fun c' => c'.1 ∈ J).length +
        (l.filter fun c' => c'.1 ∉ J).length := by
      rw [List.length_eq_length_filter_add (fun c' : ℕ × Fin 2 => decide (c'.1 ∈ J))]
      congr 2
      refine List.filter_congr fun c' _ => ?_
      simp
    rw [← neg_one_smul R (Space.of R (OnCircles.mk ![[0, 0]] (by decide))), smul_pow,
      smul_mul_assoc, smul_smul, smul_smul, smul_smul]
    congr 1
    nth_rewrite 1 [hd]
    ring
  exact LinearMap.congr_fun key y

end ChordAlgebra

/-! ### The Knizhnik–Zamolodchikov associator -/

open ChordAlgebra Diagram KZAssociator in
/-- The value of a term of the Knizhnik–Zamolodchikov series at the two chords on the first
three of five strands does not change when a multiple of the chord between the last two strands
is added to both chords: that chord commutes with them. -/
theorem lift_component_phi_add_chord (c b : ℂ) (d : ℕ) :
    FreeAlgebra.lift ℂ ![c • of ℂ (Fin 5) (chord 0 1) + b • of ℂ (Fin 5) (chord 3 4),
        c • of ℂ (Fin 5) (chord 1 2) + b • of ℂ (Fin 5) (chord 3 4)]
        (GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) d KZ.phi)
      = FreeAlgebra.lift ℂ ![c • of ℂ (Fin 5) (chord 0 1), c • of ℂ (Fin 5) (chord 1 2)]
        (GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) d KZ.phi) := by
  set a₁ : degreePart ℂ (Fin 5) 1 := chordPart ℂ c 0 1 with ha₁
  set a₂ : degreePart ℂ (Fin 5) 1 := chordPart ℂ c 1 2 with ha₂
  set g : degreePart ℂ (Fin 5) 1 := chordPart ℂ b 3 4 with hg
  have hg1 : (g : ChordAlgebra ℂ (Fin 5)) * a₁ = a₁ * g := by
    rw [hg, ha₁, coe_chordPart, coe_chordPart, smul_mul_smul_comm, smul_mul_smul_comm,
      of_chord_mul_comm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      mul_comm]
  have hg2 : (g : ChordAlgebra ℂ (Fin 5)) * a₂ = a₂ * g := by
    rw [hg, ha₂, coe_chordPart, coe_chordPart, smul_mul_smul_comm, smul_mul_smul_comm,
      of_chord_mul_comm (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      mul_comm]
  have h1 : kzPhi (a₁ + g) (a₂ + g) = kzPhi a₁ a₂ := by
    rw [kzPhi_add_left a₁ (a₂ + g) g hg1 (by rw [Submodule.coe_add, mul_add, add_mul, hg2]),
      kzPhi_add_right a₁ a₂ g hg1 hg2]
  have e1 := map_lift_phi (a₁ + g) (a₂ + g) fun d x hx =>
    FreeAlgebra.lift_mem_of_mem_gradedPart (fun i => by
      fin_cases i
      · exact (a₁ + g).2
      · exact (a₂ + g).2) d x hx
  have e2 := map_lift_phi a₁ a₂ fun d x hx =>
    FreeAlgebra.lift_mem_of_mem_gradedPart (fun i => by
      fin_cases i
      · exact a₁.2
      · exact a₂.2) d x hx
  have h := congrArg (GradedCompletion.component (degreePart ℂ (Fin 5)) d)
    (e1.trans (h1.trans e2.symm))
  rwa [GradedCompletion.component_map, GradedCompletion.component_map] at h

open ChordAlgebra in
/-- **The deframing operator fixes the closure of the zigzag of the Knizhnik–Zamolodchikov
associator**, term by term: the closure of every term of the zigzag of `Φ_KZ` is its own
deframing, so it is the image under the deframing section of its class among unframed chord
diagrams. -/
theorem deframe_closure_component_zigzag_kzAssociator (d : ℕ) :
    deframe ℂ 1 (closure ℂ [0]
        (GradedCompletion.component (degreePart ℂ (Fin 1)) d (zigzag ℂ kzAssociator)))
      = closure ℂ [0]
        (GradedCompletion.component (degreePart ℂ (Fin 1)) d (zigzag ℂ kzAssociator)) := by
  have hz : GradedCompletion.component (degreePart ℂ (Fin 1)) d (zigzag ℂ kzAssociator)
      = glue ℂ ![((0 : Fin 1), 2), (0, 1), (0, 0)] ![false, true, false]
        (FreeAlgebra.lift ℂ ![(2 * (Real.pi : ℂ) * Complex.I)⁻¹ • of ℂ (Fin 3) (Diagram.chord 0 1),
            (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • of ℂ (Fin 3) (Diagram.chord 1 2)]
          (GradedCompletion.component (FreeAlgebra.gradedPart ℂ (Fin 2)) d KZ.phi)) := by
    unfold zigzag kzAssociator CompletedChordAlgebra.evalChords
    rw [CompletedChordAlgebra.component_glue, GradedCompletion.component_map]
  rw [hz, deframe_closure_glue_zigzag_lift, lift_component_phi_add_chord,
    closure_glue_turn_lift_five]

end StrandChord
