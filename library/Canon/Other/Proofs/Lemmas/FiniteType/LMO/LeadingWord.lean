import Canon.Other.Proofs.Lemmas.FiniteType.LMO.BracketContraction
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.TripodReading

/-!
# The chords that reach the graph of a matching

In the standard configuration of a matching every slot has a ring and a meridian, linked to each
other, and the meridians are linked as the matching joins the slots. Of all the products of chords
along these links only one leaves every circle with enough ends beside the commutators at the
vertices: `2n - 1` chords along each ring and its meridian and one along each pair. Its reading is
a multiple of the graph of the matching.

## Main definitions

* `Canon.FiniteType.LMO.slotLinks`: the linked pairs of strands.
* `Canon.FiniteType.LMO.standardDegree`: the numbers of chords that reach the graph.

## Main results

* `Canon.FiniteType.LMO.tripodReading_prod_eq_zero_of_ne`.
* `Canon.FiniteType.LMO.tripodReading_prod_standard`.
-/

noncomputable section

namespace Canon.FiniteType

open StrandBlocks HorizontalChordAlgebra Gluing BracketWord

/-- A concatenation over a list without repetitions with one non-empty piece is that piece. -/
theorem flatMap_eq_single {ι β : Type*} {f : ι → List β} {a : ι} : ∀ {l : List ι}, l.Nodup →
    a ∈ l → (∀ b ∈ l, b ≠ a → f b = []) → l.flatMap f = f a
  | [], _, h, _ => absurd h List.not_mem_nil
  | c :: l, hnd, h, hf => by
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons]
    rcases eq_or_ne c a with rfl | hc
    · rw [List.flatMap_eq_nil_iff.2 fun b hb =>
        hf b (List.mem_cons_of_mem _ hb) fun e => hnd.1 (e ▸ hb), List.append_nil]
    · rw [hf c List.mem_cons_self hc, List.nil_append,
        flatMap_eq_single hnd.2 ((List.mem_cons.1 h).resolve_left (Ne.symm hc))
          fun b hb => hf b (List.mem_cons_of_mem _ hb)]

/-- The abelian image of a product of chords between different strands. -/
theorem abelianHom_chordWordProd {R : Type*} [CommRing R] {m : ℕ} (l : List (Fin m × Fin m))
    (hl : ∀ y ∈ l, y.1 ≠ y.2) : abelianHom (chordWordProd R l) =
      (l.map fun y => (MvPolynomial.X s(y.1, y.2) : MvPolynomial (Sym2 (Fin m)) R)).prod := by
  induction l with
  | nil => simp [chordWordProd]
  | cons y l ih =>
    rw [List.forall_mem_cons] at hl
    have := ih hl.2
    simp only [chordWordProd, List.map_cons, List.prod_cons, map_mul] at this ⊢
    rw [this, abelianHom, lift_chord, pairVariable, if_neg hl.1]

/-- The ends on a strand of a word written from blocks. -/
theorem ends_flatMap {ι β : Type*} {m : ℕ} (f : ι → List (β × (Fin m × Fin m))) (s : Fin m) :
    ∀ l : List ι, StrandLoop.ends (l.flatMap f) s = l.flatMap fun b => StrandLoop.ends (f b) s
  | [] => by simp [StrandLoop.ends]
  | b :: l => by simp [List.flatMap_cons, StrandLoop.ends_append, ends_flatMap f s l]

namespace LMO

variable {n m k : ℕ} (pos : (Fin (2 * n) × Fin 3) × Bool → Fin m)
  (p : Equiv.Perm (Fin (2 * n) × Fin 3))

/-- The link of the ring and the meridian of a slot. -/
def ringLink (s : Fin (2 * n) × Fin 3) : Sym2 (Fin m) := s(pos (s, false), pos (s, true))

/-- The link of the meridians of a slot and of its partner. -/
def pairLink (s : Fin (2 * n) × Fin 3) : Sym2 (Fin m) := s(pos (s, true), pos (p s, true))

/-- All links of the configuration. -/
def slotLinks : Finset (Sym2 (Fin m)) :=
  Finset.univ.image (ringLink pos) ∪ Finset.univ.image (pairLink pos p)

/-- The numbers of chords along the links in the product that reaches the graph. -/
def standardDegree (z : Sym2 (Fin m)) : ℕ :=
  if z ∈ Finset.univ.image (ringLink pos) then 2 * n - 1
  else if z ∈ Finset.univ.image (pairLink pos p) then 1 else 0

/-- The strand of the bracket at a vertex. -/
def bracketStrand (b : Fin (2 * n)) : Fin m := pos ((b, 0), false)

/-- The strands at the two other slots of a vertex. -/
def legStrand (j : Fin 2) (b : Fin (2 * n)) : Fin m := pos ((b, j.succ), false)

/-- The head of the word of a circle: the bracket or a leg on rings, nothing on meridians. -/
def slotHead {α : Type*} (x : (Fin (2 * n) × Fin 3) × Bool) :
    List ((α ⊕ Fin (2 * n) × Fin 2) ⊕
      Fin (2 * n) × (α ⊕ Fin (2 * n) × Fin 2) × (α ⊕ Fin (2 * n) × Fin 2)) :=
  cond x.2 [] [![.inr (x.1.1, .inr (x.1.1, 1), .inr (x.1.1, 0)), .inl (.inr (x.1.1, 0)),
    .inl (.inr (x.1.1, 1))] x.1.2]

variable {pos p} (hpos : Function.Injective pos) (hp : Function.Involutive p) (hne : ∀ a, p a ≠ a)

section
include hpos

/-- The strands of a vertex are different. -/
theorem vertexStrands_ne (b : Fin (2 * n)) :
    bracketStrand pos b ≠ legStrand pos 0 b ∧ bracketStrand pos b ≠ legStrand pos 1 b ∧
      legStrand pos 0 b ≠ legStrand pos 1 b := by
  refine ⟨?_, ?_, ?_⟩ <;> exact fun h => by simpa using congrArg (fun y => y.1.2) (hpos h)

/-- The word of a strand with its head. -/
theorem tripodWord_pos {α : Type*} (u : List (α × (Fin m × Fin m)))
    (x : (Fin (2 * n) × Fin 3) × Bool) :
    tripodWord (bracketStrand pos) (legStrand pos 0) (legStrand pos 1) u (.inr (pos x)) =
      slotHead x ++ ((StrandLoop.ends u (pos x)).reverse.map fun a => .inl (.inl a)) := by
  simp only [tripodWord, Sum.elim_inr]
  refine congrArg (· ++ _) ?_
  obtain ⟨⟨b, j⟩, β⟩ := x
  have hiff : ∀ (i : Fin 3) (b' : Fin (2 * n)),
      pos ((b, j), β) = pos ((b', i), false) ↔ b = b' ∧ j = i ∧ β = false := fun i b' => by
    rw [hpos.eq_iff]
    simp [Prod.ext_iff, and_assoc]
  cases β
  · rw [flatMap_eq_single (List.nodup_finRange _) (List.mem_finRange b) fun b' _ hb => ?_]
    · simp only [tripodItem, bracketStrand, legStrand, hiff, slotHead, cond_false]
      fin_cases j <;> simp
    · simp only [tripodItem, bracketStrand, legStrand, hiff, Ne.symm hb, false_and, if_false]
  · simp [tripodItem, bracketStrand, legStrand, hiff, slotHead, List.flatMap_eq_nil_iff]

/-- Each bracket is on one circle. -/
theorem sum_count_names_tripodWord_pos {α : Type*} (e : Fin k ≃ (Fin (2 * n) × Fin 3) × Bool)
    {x : Fin k → Fin m} (hx : ∀ c, x c = pos (e c)) (u : List (α × (Fin m × Fin m)))
    (b : Fin (2 * n)) : ∑ c, (names (tripodWord (bracketStrand pos) (legStrand pos 0)
      (legStrand pos 1) u (.inr (x c)))).count b = 1 := by
  simp only [hx, tripodWord_pos hpos, names_append,
    show ∀ l : List α, names (l.map fun a => (Sum.inl (Sum.inl a) :
      (α ⊕ Fin (2 * n) × Fin 2) ⊕
        Fin (2 * n) × (α ⊕ Fin (2 * n) × Fin 2) × (α ⊕ Fin (2 * n) × Fin 2))) = [] from
      fun l => by induction l <;> simp [names, *], List.append_nil]
  rw [Equiv.sum_comp e fun y => List.count b (names (slotHead (α := α) y)),
    Finset.sum_eq_single ((b, 0), false)]
  · simp [slotHead, names]
  · rintro ⟨⟨b', j⟩, β⟩ - h
    cases β
    · fin_cases j <;> simp [slotHead, names, List.count_eq_zero]
      intro e
      exact h (by simp [e])
    · simp [slotHead, names]
  · simp

end

variable {R : Type} [CommRing R] [Algebra ℚ R] {x : Fin k → Fin m}
  (hg : IsGluing (CupTree.closureGluing 1 x)) (e : Fin k ≃ (Fin (2 * n) × Fin 3) × Bool)
  (hx : ∀ c, x c = pos (e c))

include hpos

omit [Algebra ℚ R] in
/-- The link through the ring of a slot. -/
theorem pos_mem_ringLink {s t : Fin (2 * n) × Fin 3} {β : Bool} :
    pos (s, β) ∈ ringLink pos t ↔ s = t := by
  cases β <;> simp [ringLink, hpos.eq_iff, Prod.ext_iff]

omit [Algebra ℚ R] in
/-- The links of pairs avoid the rings. -/
theorem pos_mem_pairLink {s t : Fin (2 * n) × Fin 3} {β : Bool} :
    pos (s, β) ∈ pairLink pos p t ↔ β = true ∧ (s = t ∨ s = p t) := by
  cases β <;> simp [pairLink, hpos.eq_iff, Prod.ext_iff]

omit [Algebra ℚ R] in
/-- Links of different kinds differ. -/
theorem ringLink_ne_pairLink (s t : Fin (2 * n) × Fin 3) : ringLink pos s ≠ pairLink pos p t := by
  intro h
  have := (pos_mem_ringLink hpos (s := s) (t := s) (β := false)).2 rfl
  rw [h, pos_mem_pairLink hpos] at this
  simp at this

omit [Algebra ℚ R] in
/-- The link of a ring and its meridian names the slot. -/
theorem ringLink_injective : Function.Injective (ringLink pos) := fun s t h => by
  have := (pos_mem_ringLink hpos (s := s) (t := s) (β := false)).2 rfl
  rwa [h, pos_mem_ringLink hpos] at this

include hp

omit [Algebra ℚ R] in
/-- A link of a pair names it. -/
theorem pairLink_eq_iff {s t : Fin (2 * n) × Fin 3} :
    pairLink pos p s = pairLink pos p t ↔ t = s ∨ t = p s := by
  simp only [pairLink, Sym2.eq_iff, hpos.eq_iff, Prod.mk.injEq, and_true]
  constructor
  · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩)
    · exact .inl rfl
    · exact .inr (hp t).symm
  · rintro (rfl | rfl)
    · simp
    · simp [hp s]

include hne

omit [Algebra ℚ R] in
/-- Every pair has two slots. -/
theorem sum_pairLink (f : Sym2 (Fin m) → ℕ) :
    ∑ s, f (pairLink pos p s) = 2 * ∑ z ∈ Finset.univ.image (pairLink pos p), f z := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := pairLink pos p)
    (t := Finset.univ.image (pairLink pos p)) fun s hs => Finset.mem_image_of_mem _ hs,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hz
  rw [show Finset.univ.filter (fun t => pairLink pos p t = pairLink pos p s) = {s, p s} by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, pairLink_eq_iff hpos hp]
    constructor
    · rintro (rfl | rfl)
      · exact .inl rfl
      · exact .inr (hp t).symm
    · rintro (rfl | rfl)
      · exact .inl rfl
      · exact .inr (hp s).symm]
  rw [Finset.sum_pair (hne s).symm,
    (pairLink_eq_iff hpos hp).2 (Or.inr (hp s).symm : s = p s ∨ s = p (p s))]
  omega

omit [Algebra ℚ R] in
/-- Twice the chords of a product, slot by slot. -/
theorem two_mul_sum_slotLinks (f : Sym2 (Fin m) → ℕ) :
    2 * ∑ z ∈ slotLinks pos p, f z =
      ∑ s, (2 * f (ringLink pos s) + f (pairLink pos p s)) := by
  rw [slotLinks, Finset.sum_union (Finset.disjoint_left.2 fun z hz hz' => ?_),
    Finset.sum_image (ringLink_injective hpos).injOn, Finset.sum_add_distrib,
    sum_pairLink hpos hp hne, mul_add, Finset.mul_sum]
  obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hz
  obtain ⟨t, -, ht⟩ := Finset.mem_image.1 hz'
  exact ringLink_ne_pairLink hpos s t ht.symm

omit [Algebra ℚ R] in
/-- With the right number of chords, all distributions but the standard one leave some circle
short. -/
theorem exists_short_of_ne {f : Sym2 (Fin m) → ℕ}
    (hsum : 2 * ∑ z ∈ slotLinks pos p, f z + 2 * (3 * (2 * n)) ≤
      (4 * n + 1) * (3 * (2 * n)))
    (hsupp : ∀ z, f z ≠ 0 → z ∈ slotLinks pos p) (hf : f ≠ standardDegree pos p) :
    ∃ s, f (ringLink pos s) < 2 * n - 1 ∨ f (ringLink pos s) + f (pairLink pos p s) < 2 * n := by
  by_contra hall
  push Not at hall
  refine hf ?_
  have hcard : Fintype.card (Fin (2 * n) × Fin 3) = 3 * (2 * n) := by simp [mul_comm]
  have hsum' : ∑ s, (2 * f (ringLink pos s) + f (pairLink pos p s) + 2) ≤
      ∑ _s : Fin (2 * n) × Fin 3, (4 * n + 1) := by
    rw [Finset.sum_add_distrib, ← two_mul_sum_slotLinks hpos hp hne, Finset.sum_const,
      Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul, smul_eq_mul]
    linarith [hsum]
  have heq := (Finset.sum_eq_sum_iff_of_le fun s _ => show (4 * n + 1) ≤ _ by
    have := hall s; omega).1 (le_antisymm (Finset.sum_le_sum fun s _ => by
      have := hall s; omega) hsum')
  funext z
  rw [standardDegree]
  split_ifs with hr hq
  · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hr
    have := heq s (Finset.mem_univ s)
    have := hall s
    omega
  · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hq
    have := heq s (Finset.mem_univ s)
    have := hall s
    omega
  · by_contra h
    rcases Finset.mem_union.1 (hsupp z h) with h' | h'
    · exact hr h'
    · exact hq h'

omit [Algebra ℚ R] in
/-- The standard numbers of chords in all. -/
theorem two_mul_sum_standardDegree :
    2 * ∑ z ∈ slotLinks pos p, standardDegree pos p z + 2 * (3 * (2 * n)) =
      (2 * (2 * n - 1) + 3) * (3 * (2 * n)) := by
  rw [two_mul_sum_slotLinks hpos hp hne, Finset.sum_congr rfl fun s _ => by
    rw [standardDegree, if_pos (Finset.mem_image_of_mem _ (Finset.mem_univ s)), standardDegree,
      if_neg fun h => ?_, if_pos (Finset.mem_image_of_mem _ (Finset.mem_univ s))]
    obtain ⟨t, -, ht⟩ := Finset.mem_image.1 h
    exact ringLink_ne_pairLink hpos t s ht]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    smul_eq_mul]
  ring

variable (n) in
omit hpos hp hne [Algebra ℚ R] in
/-- The order of the standard product. -/
theorem card_order (hn : 0 < n) (e : Fin k ≃ (Fin (2 * n) × Fin 3) × Bool) {A : ℕ}
    (hA : A + 2 * (2 * n) = n + n * k) :
    2 * A + 2 * (3 * (2 * n)) = (2 * (2 * n - 1) + 3) * (3 * (2 * n)) := by
  have hk : k = 12 * n := by
    have := Fintype.card_congr e
    simp at this
    omega
  subst hk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [show 2 * (j.succ) - 1 = 2 * j + 1 by omega]
  simp only [Nat.succ_eq_add_one] at hA ⊢
  linarith

include hx

/-- A product of chords with another distribution on the links reads zero. -/
theorem tripodReading_prod_eq_zero_of_ne (hn : 0 < n) {A : ℕ}
    (hA : A + 2 * (2 * n) = n + n * k) {f : Sym2 (Fin m) → ℕ}
    (hf : f ∈ (slotLinks pos p).piAntidiag A) (hne' : f ≠ standardDegree pos p) :
    tripodReading (R := R) (bracketStrand pos) (legStrand pos 0) (legStrand pos 1) hg n
      (chordWordProd R ((slotLinks pos p).toList.flatMap fun z =>
        List.replicate (f z) z.out)) = 0 := by
  rw [Finset.mem_piAntidiag] at hf
  set l := (slotLinks pos p).toList.flatMap fun z => List.replicate (f z) z.out with hl
  have hmk : ∀ z : Sym2 (Fin m), s(z.out.1, z.out.2) = z := fun z => z.out_eq
  have hlen : l.length = A := by
    rw [hl, List.length_flatMap]
    simp only [List.length_replicate]
    rw [Finset.sum_map_toList, hf.1]
  have hdiag : ∀ z ∈ slotLinks pos p, z.out.1 ≠ z.out.2 := fun z hz h => by
    have hz' : z.IsDiag := by
      rw [← hmk z, h]; exact Sym2.diag_isDiag _
    rcases Finset.mem_union.1 hz with hz | hz <;> obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hz
    · simp [ringLink, hpos.eq_iff] at hz'
    · simp [pairLink, hpos.eq_iff, (hne s).symm] at hz'
  have hkey : tripodReading (R := R) (bracketStrand pos) (legStrand pos 0) (legStrand pos 1) hg n
      (chordWordProd R
          (((List.finRange l.length).map fun i => (i, l.get i)).map Prod.snd)) = 0 := by
    obtain ⟨s, hs⟩ := exists_short_of_ne hpos hp hne (f := f) (by
      have := card_order n hn e hA
      rw [hf.1]
      rw [show 2 * (2 * n - 1) + 3 = 4 * n + 1 by omega] at this
      exact this.le) hf.2 hne'
    set u := (List.finRange l.length).map fun i => (i, l.get i) with hu
    have hends : ∀ (t : Fin (2 * n) × Fin 3) β, (StrandLoop.ends u (pos (t, β))).length =
        f (ringLink pos t) + if β then f (pairLink pos p t) else 0 := fun t β => by
      have h1 : (StrandLoop.ends u (pos (t, β))).length =
          l.countP fun y => decide (y.1 = pos (t, β) ∨ y.2 = pos (t, β)) := by
        rw [StrandLoop.ends, List.length_map, hu, List.filter_map, List.length_map,
          ← List.countP_eq_length_filter]
        conv_rhs => rw [← List.map_get_finRange l]
        rw [List.countP_map]
        rfl
      rw [h1, hl, List.countP_flatMap]
      simp only [Function.comp_def, List.countP_replicate]
      rw [Finset.sum_map_toList]
      have hmem : ∀ z : Sym2 (Fin m), (z.out.1 = pos (t, β) ∨ z.out.2 = pos (t, β)) ↔
          pos (t, β) ∈ z := fun z => by
        conv_rhs => rw [← hmk z, Sym2.mem_iff]
        simp only [eq_comm]
      simp only [decide_eq_true_eq, hmem]
      rw [slotLinks, Finset.sum_union (Finset.disjoint_left.2 fun z hz hz' => by
          obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hz
          obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hz'
          exact ringLink_ne_pairLink hpos a b hb.symm),
        Finset.sum_image (ringLink_injective hpos).injOn,
        Finset.sum_eq_single t (fun a _ ha => if_neg fun h =>
          ha ((pos_mem_ringLink hpos).1 h).symm) (by simp),
        if_pos ((pos_mem_ringLink hpos).2 rfl)]
      refine congrArg _ ?_
      cases β
      · rw [if_neg Bool.false_ne_true]
        refine Finset.sum_eq_zero fun z hz => if_neg fun h => ?_
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hz
        exact absurd ((pos_mem_pairLink hpos).1 h).1 Bool.false_ne_true
      · rw [if_pos rfl, Finset.sum_eq_single (pairLink pos p t) (fun z hz hz' => if_neg fun h => ?_)
          (fun h => absurd (Finset.mem_image_of_mem _ (Finset.mem_univ t)) h),
          if_pos ((pos_mem_pairLink hpos).2 ⟨rfl, .inl rfl⟩)]
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hz
        refine hz' ((pairLink_eq_iff hpos hp).2 ?_)
        rcases ((pos_mem_pairLink hpos).1 h).2 with rfl | rfl
        · exact .inl rfl
        · exact .inr rfl
    have hu₁ : u.map Prod.fst = List.finRange l.length := by
      rw [hu, List.map_map]; exact List.map_id _
    have hd : ∀ y ∈ u, y.2.1 ≠ y.2.2 := fun y hy => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
      have hm : l.get i ∈ (slotLinks pos p).toList.flatMap fun z => List.replicate (f z) z.out :=
        List.get_mem l i
      obtain ⟨z, hz, hzi⟩ := List.mem_flatMap.1 hm
      show (l.get i).1 ≠ (l.get i).2
      rw [List.eq_of_mem_replicate hzi]
      exact hdiag z (Finset.mem_toList.1 hz)
    have hD : Fintype.card (Fin l.length ⊕ Fin (2 * n) × Fin 2) = n + n * k := by
      simp [hlen]
      omega
    have hnil : ∀ ls : List (Fin l.length), names (ls.map fun a => (Sum.inl (Sum.inl a) :
        (Fin l.length ⊕ Fin (2 * n) × Fin 2) ⊕ Fin (2 * n) ×
          (Fin l.length ⊕ Fin (2 * n) × Fin 2) × (Fin l.length ⊕ Fin (2 * n) × Fin 2))) = [] :=
      fun ls => by induction ls <;> simp [names, *]
    have hexp : ∀ (σ : Fin (2 * n) → Bool) (ls : List (Fin l.length)),
        (expand σ (ls.map fun a => (Sum.inl (Sum.inl a) :
          (Fin l.length ⊕ Fin (2 * n) × Fin 2) ⊕ Fin (2 * n) ×
            (Fin l.length ⊕ Fin (2 * n) × Fin 2) × (Fin l.length ⊕ Fin (2 * n) × Fin 2)))).length =
          ls.length :=
      fun σ ls => by induction ls <;> simp [expand, *]
    obtain ⟨β, hβ⟩ : ∃ β, (expand (fun _ => false) (slotHead (α := Fin l.length) (s, β))).length +
        (StrandLoop.ends u (pos (s, β))).length <
          2 * n + (names (slotHead (α := Fin l.length) (s, β))).length := by
      rcases hs with h | h
      · refine ⟨false, ?_⟩
        rw [hends]
        obtain ⟨b, j⟩ := s
        fin_cases j <;> simp [slotHead, expand, names] at h ⊢ <;> omega
      · refine ⟨true, ?_⟩
        rw [hends]
        simpa [slotHead, expand, names] using h
    refine tripodReading_chordWordProd_eq_zero _ _ _ hg (fun b => (vertexStrands_ne hpos b).1)
      (fun b => (vertexStrands_ne hpos b).2.1) (fun b => (vertexStrands_ne hpos b).2.2) u
      (hu₁ ▸ List.nodup_finRange _) (fun a => hu₁ ▸ List.mem_finRange a) hd hD
      (sum_count_names_tripodWord_pos hpos e hx u) (c := e.symm (s, β)) ?_
    rw [hx, e.apply_symm_apply, tripodWord_pos hpos, expand_append, names_append, hnil,
      List.append_nil, List.length_append, hexp, List.length_reverse]
    exact hβ
  rw [List.map_map] at hkey
  rwa [show (Prod.snd ∘ fun i => (i, l.get i)) = l.get from rfl, List.map_get_finRange] at hkey

omit hne

/-- The standard product reads the graph of the matching. -/
theorem tripodReading_prod_standard (hne : ∀ a, p a ≠ a) (hn : 0 < n) {A : ℕ}
    (hA : A + 2 * (2 * n) = n + n * k) :
    ∃ l : List (Fin m × Fin m), (∀ y ∈ l, y.1 ≠ y.2) ∧
      (l.map fun y => (MvPolynomial.X s(y.1, y.2) : MvPolynomial (Sym2 (Fin m)) R)).prod =
        ∏ z ∈ slotLinks pos p, MvPolynomial.X z ^ standardDegree pos p z ∧
      tripodReading (R := R) (bracketStrand pos) (legStrand pos 0) (legStrand pos 1) hg n
        (chordWordProd R l) = slotFactor (-(2 * n : R)) (⟨0, by omega⟩ : Fin (2 * n)) ^
            (3 * (2 * n)) • Ideal.Quotient.mk (degreeGTIdeal R n)
          (JacobiModule.mk (matchingDiagram p hp hne) trivial : TrivalentSpace R) := by
  classical
  let γ := {z // z ∈ Finset.univ.image (pairLink pos p)}
  let μ : Fin (2 * n) × Fin 3 → γ := fun s =>
    ⟨pairLink pos p s, Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩
  let rung : Fin (2 * n) × Fin 3 → List (((Fin (2 * n) × Fin 3) × Fin (2 * n - 1) ⊕ γ) ×
      (Fin m × Fin m)) := fun s =>
    (List.finRange (2 * n - 1)).reverse.map fun j =>
      (.inl (s, j), (pos (s, false), pos (s, true)))
  let u : List (((Fin (2 * n) × Fin 3) × Fin (2 * n - 1) ⊕ γ) × (Fin m × Fin m)) :=
    (Finset.univ : Finset (Fin (2 * n) × Fin 3)).toList.flatMap rung ++
      (Finset.univ : Finset γ).toList.map fun g => (.inr g, g.1.out)
  have hmk : ∀ z : Sym2 (Fin m), s(z.out.1, z.out.2) = z := fun z => z.out_eq
  have hd : ∀ y ∈ u, y.2.1 ≠ y.2.2 := fun y hy => by
    rcases List.mem_append.1 hy with hy | hy
    · obtain ⟨s, -, hy⟩ := List.mem_flatMap.1 hy
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
      simp [hpos.eq_iff]
    · obtain ⟨⟨g, hg'⟩, -, rfl⟩ := List.mem_map.1 hy
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hg'
      intro h
      have hz : (pairLink pos p s).IsDiag := by
        rw [← hmk (pairLink pos p s), show (pairLink pos p s).out.1 = _ from h]
        exact Sym2.diag_isDiag _
      simp [pairLink, hpos.eq_iff, (hne s).symm] at hz
  have hfst : u.map Prod.fst = (Finset.univ : Finset (Fin (2 * n) × Fin 3)).toList.flatMap
      (fun s => (List.finRange (2 * n - 1)).reverse.map fun j => Sum.inl (s, j)) ++
        (Finset.univ : Finset γ).toList.map Sum.inr := by
    simp [u, rung, List.map_flatMap, List.map_map, Function.comp_def]
  have hcover : ∀ a, a ∈ u.map Prod.fst := by
    rw [hfst]
    rintro (⟨s, j⟩ | g) <;> simp
  have hlen : (u.map Prod.fst).length =
      Fintype.card ((Fin (2 * n) × Fin 3) × Fin (2 * n - 1) ⊕ γ) := by
    rw [hfst]
    simp [List.length_flatMap, Finset.card_univ, mul_comm]
  have hnd : (u.map Prod.fst).Nodup := by
    rw [← List.dedup_eq_self]
    refine (List.dedup_sublist _).eq_of_length ?_
    rw [← List.card_toFinset, Finset.eq_univ_of_forall fun a => List.mem_toFinset.2 (hcover a),
      Finset.card_univ, hlen]
  have hX : (((u.map Prod.snd).map fun y =>
      (MvPolynomial.X s(y.1, y.2) : MvPolynomial (Sym2 (Fin m)) R))).prod =
        ∏ z ∈ slotLinks pos p, MvPolynomial.X z ^ standardDegree pos p z := by
    rw [slotLinks, Finset.prod_union (Finset.disjoint_left.2 fun z hz hz' => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hz
      obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hz'
      exact ringLink_ne_pairLink hpos a b hb.symm), List.map_map]
    simp only [u, List.map_append, List.prod_append, List.map_map]
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [Finset.prod_image (ringLink_injective hpos).injOn, ← Finset.prod_map_toList,
        List.map_flatMap, List.flatMap_def, List.prod_flatten, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun s _ => ?_)
      rw [standardDegree, if_pos (Finset.mem_image_of_mem _ (Finset.mem_univ s))]
      simp [rung, Function.comp_def, ringLink]
    · rw [Finset.prod_map_toList]
      refine Eq.trans ?_ (Finset.prod_coe_sort _ _)
      refine Finset.prod_congr (Finset.ext fun g => ?_) fun g _ => ?_
      · exact iff_of_true (@Finset.mem_univ _ (_) g) (@Finset.mem_univ _ (_) g)
      obtain ⟨g, hg'⟩ := g
      obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hg'
      rw [standardDegree, if_neg, if_pos hg', pow_one]
      · simp [hmk]
      · intro h
        obtain ⟨t, -, ht⟩ := Finset.mem_image.1 h
        exact ringLink_ne_pairLink hpos t s ht
  have hcardγ : 2 * Fintype.card γ = 3 * (2 * n) := by
    have h := sum_pairLink hpos hp hne fun _ => 1
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at h
    simp only [γ, Fintype.card_coe]
    rw [← h]
    simp [mul_comm]
  have hD : Fintype.card (((Fin (2 * n) × Fin 3) × Fin (2 * n - 1) ⊕ γ) ⊕ Fin (2 * n) × Fin 2) =
      n + n * k := by
    have := card_order n hn e hA
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    generalize 2 * n - 1 = r at this ⊢
    nlinarith
  refine ⟨u.map Prod.snd, fun y hy => ?_, hX, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    exact hd z hz
  have hends : ∀ x', StrandLoop.ends u (pos x') =
      ((List.finRange (2 * n - 1)).reverse.map fun j => Sum.inl (x'.1, j)) ++
        cond x'.2 [Sum.inr (μ x'.1)] [] := by
    rintro ⟨t, β⟩
    simp only [u, StrandLoop.ends_append, ends_flatMap]
    refine congrArg₂ (· ++ ·) ?_ ?_
    · rw [flatMap_eq_single (Finset.nodup_toList _) (Finset.mem_toList.2 (Finset.mem_univ t))]
      · simp only [rung, StrandLoop.ends]
        rw [List.filter_eq_self.2 (fun y hy => ?_), List.map_map]
        · rfl
        · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
          cases β <;> simp
      · intro a _ ha
        simp only [rung, StrandLoop.ends]
        rw [List.filter_eq_nil_iff.2 (fun y hy => ?_), List.map_nil]
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hy
        simp [hpos.eq_iff, Prod.ext_iff]
        exact ⟨fun h₁ h₂ => absurd (Prod.ext h₁ h₂) ha, fun h₁ h₂ => absurd (Prod.ext h₁ h₂) ha⟩
    · rw [show ((Finset.univ : Finset γ).toList.map fun g => ((Sum.inr g :
          (Fin (2 * n) × Fin 3) × Fin (2 * n - 1) ⊕ γ), g.1.out)) =
        (Finset.univ : Finset γ).toList.flatMap fun g => [(Sum.inr g, g.1.out)] from
          List.map_eq_flatMap, ends_flatMap]
      have hmem : ∀ g : γ, StrandLoop.ends [((Sum.inr g :
          (Fin (2 * n) × Fin 3) × Fin (2 * n - 1) ⊕ γ), g.1.out)] (pos (t, β)) =
          if pos (t, β) ∈ g.1 then [Sum.inr g] else [] := fun g => by
        have : (g.1.out.1 = pos (t, β) ∨ g.1.out.2 = pos (t, β)) ↔ pos (t, β) ∈ g.1 := by
          conv_rhs => rw [← hmk g.1, Sym2.mem_iff]
          simp only [eq_comm]
        simp only [StrandLoop.ends, List.filter_singleton]
        by_cases h : pos (t, β) ∈ g.1
        · simp [this.2 h, h]
        · simp [this.not.2 h, h]
      cases β
      · refine List.flatMap_eq_nil_iff.2 fun g _ => ?_
        obtain ⟨g, hg'⟩ := g
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hg'
        rw [hmem, if_neg fun h => Bool.false_ne_true ((pos_mem_pairLink hpos).1 h).1]
      · rw [flatMap_eq_single (a := μ t) (Finset.nodup_toList _)
          (Finset.mem_toList.2 (Finset.mem_univ _)) fun g _ hgt => ?_, hmem,
          if_pos ((pos_mem_pairLink hpos).2 ⟨rfl, .inl rfl⟩), cond_true]
        obtain ⟨g, hg'⟩ := g
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hg'
        rw [hmem, if_neg fun h => hgt (Subtype.ext ((pairLink_eq_iff hpos hp).2 ?_))]
        rcases ((pos_mem_pairLink hpos).1 h).2 with rfl | rfl
        · exact .inl rfl
        · exact .inr rfl
  let ε : ((Fin (2 * n) × Fin 3) × Fin (2 * n - 1) ⊕ γ) ⊕ Fin (2 * n) × Fin 2 ≃ SlotChord n γ :=
    (Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) (Equiv.sumComm _ _))
  rw [tripodReading_chordWordProd _ _ _ hg (fun b => (vertexStrands_ne hpos b).1)
    (fun b => (vertexStrands_ne hpos b).2.1) (fun b => (vertexStrands_ne hpos b).2.2) u hnd hcover
    hd hD, ← bracketSum_mapWord ε (Equiv.refl (Fin (2 * n)))]
  have hword : (fun c => mapWord ε (Equiv.refl (Fin (2 * n)))
      ((Sum.elim (fun c => tripodWord (bracketStrand pos) (legStrand pos 0) (legStrand pos 1) u
        (.inr (x c))) fun c => c.elim0 : (Skeleton.circles k).Component → _) c)) =
      Sum.elim (fun c => slotBracketWord μ (e c)) fun c => c.elim0 := by
    funext c
    rcases c with c | c
    · simp only [Sum.elim_inl, hx, tripodWord_pos hpos, hends]
      obtain ⟨⟨b, j⟩, β⟩ := e c
      cases β
      · fin_cases j <;> simp [slotHead, slotBracketWord, mapWord, ε, List.ofFn_eq_map,
          List.map_map, Function.comp_def]
      · simp [slotHead, slotBracketWord, mapWord, ε, List.ofFn_eq_map, List.map_map,
          Function.comp_def]
    · exact c.elim0
  rw [hword, iotaChord_bracketSum_slotBracketWord hn p hp hne ?_ ?_ ?_]
  · rw [← Ideal.Quotient.mkₐ_eq_mk R, map_smul]
  · rintro ⟨g, hg'⟩
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hg'
    exact ⟨s, rfl⟩
  · intro s t
    rw [show μ s = μ t ↔ pairLink pos p s = pairLink pos p t from Subtype.ext_iff,
      pairLink_eq_iff hpos hp]
  · rw [← hD]
    exact Fintype.card_congr ε.symm

end LMO

end Canon.FiniteType

end
