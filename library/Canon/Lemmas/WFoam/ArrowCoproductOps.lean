import Canon.Lemmas.WFoam.ArrowCoproduct
import Canon.Lemmas.WFoam.ArrowValid

/-!
# The coproduct of arrow diagrams commutes with the auxiliary operations

The part of the coproduct of arrow diagrams with `p` arrows in the first factor
(`WFoamB.ArrowSpace.splitLin`) commutes with the orientation switch, the unzip, the deletion of
a long strand and wenjugation (`WFoamB.ArrowSpace.splitLin_auxLin`).
-/

namespace WFoamB

open Diagram TensorProduct

/-! ### Words restricted to a set of arrows and to its complement -/

namespace Mark

/-- Removing no chord and renaming none leaves a word unchanged. -/
theorem restrict_nil_id (w : List Mark) : Mark.restrict [] id w = w := by
  unfold Mark.restrict
  have h1 : w.filter (Mark.survives []) = w :=
    List.filter_eq_self.2 fun x _ => decide_eq_true fun c hc => absurd hc List.not_mem_nil
  have h2 : ∀ x : Mark, Mark.map id x = x := fun x => by rcases x with (c | c) | u <;> rfl
  rw [h1]
  conv_rhs => rw [← List.map_id w]
  exact List.map_congr_left fun x _ => h2 x

/-- A renaming of the chords sends wens to wens only. -/
theorem map_eq_wen_iff (f : ℕ → ℕ) (x : Mark) : Mark.map f x = Mark.wen ↔ x = Mark.wen := by
  rcases x with (c | c) | u
  · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  · exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- The restriction of a word that starts with a wen. -/
theorem restrict_cons_wen (cs : List ℕ) (f : ℕ → ℕ) (w : List Mark) :
    Mark.restrict cs f (Mark.wen :: w) = Mark.wen :: Mark.restrict cs f w := by
  unfold Mark.restrict
  rw [List.filter_cons_of_pos (Mark.survives_wen cs)]
  rfl

/-- The restriction of a word that starts with a mark that survives. -/
theorem restrict_cons_of_survives (cs : List ℕ) (f : ℕ → ℕ) {x : Mark}
    (hx : Mark.survives cs x = true) (w : List Mark) :
    Mark.restrict cs f (x :: w) = Mark.map f x :: Mark.restrict cs f w := by
  unfold Mark.restrict
  rw [List.filter_cons_of_pos hx]
  rfl

/-- The restriction of a word that starts with a mark that does not survive. -/
theorem restrict_cons_of_not_survives (cs : List ℕ) (f : ℕ → ℕ) {x : Mark}
    (hx : ¬ Mark.survives cs x = true) (w : List Mark) :
    Mark.restrict cs f (x :: w) = Mark.restrict cs f w := by
  unfold Mark.restrict
  rw [List.filter_cons_of_neg hx]

end Mark

/-- Two lists of chords are **complementary** on a word when every mark of the word that is not
a wen survives the removal of exactly one of them. -/
def Complementary (A B : List ℕ) (w : List Mark) : Prop :=
  ∀ x ∈ w, x ≠ Mark.wen → (Mark.survives A x = true ↔ ¬ Mark.survives B x = true)

/-- Two lists of chords that are complementary on a word are complementary on its tail. -/
theorem Complementary.tail {A B : List ℕ} {x : Mark} {w : List Mark}
    (h : Complementary A B (x :: w)) : Complementary A B w :=
  fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- Two lists of chords that are complementary on a word are complementary on every word all of
whose marks are marks of that word. -/
theorem Complementary.mono {A B : List ℕ} {w w' : List Mark} (h : Complementary A B w)
    (hsub : ∀ x ∈ w', x ∈ w) : Complementary A B w' :=
  fun y hy => h y (hsub y hy)

/-- The arrow ends of a word with a property that does not depend on the numbers of the arrows
are distributed between its restrictions to two complementary lists. -/
theorem Complementary.countP_add {A B : List ℕ} (f g : ℕ → ℕ) (q : Mark → Bool)
    (hq : q Mark.wen = false) (hqm : ∀ (h : ℕ → ℕ) (x : Mark), q (Mark.map h x) = q x) :
    ∀ {w : List Mark}, Complementary A B w →
      (Mark.restrict A f w).countP q + (Mark.restrict B g w).countP q = w.countP q
  | [], _ => rfl
  | x :: w, h => by
    have ih := Complementary.countP_add f g q hq hqm h.tail
    by_cases hx : x = Mark.wen
    · subst hx
      rw [Mark.restrict_cons_wen, Mark.restrict_cons_wen, List.countP_cons_of_neg (by simp [hq]),
        List.countP_cons_of_neg (by simp [hq]), List.countP_cons_of_neg (by simp [hq])]
      exact ih
    · have hc := h x List.mem_cons_self hx
      by_cases hA : Mark.survives A x = true
      · rw [Mark.restrict_cons_of_survives A f hA, Mark.restrict_cons_of_not_survives B g (hc.1 hA),
          List.countP_cons, List.countP_cons, hqm]
        omega
      · rw [Mark.restrict_cons_of_not_survives A f hA,
          Mark.restrict_cons_of_survives B g (not_not.1 (fun hB => hA (hc.2 hB))),
          List.countP_cons, List.countP_cons, hqm]
        omega

namespace ArrowOp

/-- The distributions of the marks of a word that starts with a wen. -/
theorem splitWord_cons_wen (w : List Mark) :
    splitWord (Mark.wen :: w) =
      (splitWord w).map fun p => (Mark.wen :: p.fst, Mark.wen :: p.snd) := by
  simp [splitWord]

/-- The distributions of the marks of a word that starts with an arrow end. -/
theorem splitWord_cons_of_ne {x : Mark} (hx : x ≠ Mark.wen) (w : List Mark) :
    splitWord (x :: w) =
      (splitWord w).flatMap fun p => [(x :: p.fst, p.snd), (p.fst, x :: p.snd)] := by
  simp [splitWord, hx]

end ArrowOp

/-- The sum over the distributions of a word that starts with an arrow end. -/
theorem ArrowOp.sum_map_flatMap_cons {P : Type*} [AddCommMonoid P] (x : Mark)
    (L : List (List Mark × List Mark)) (F : List Mark × List Mark → P) :
    ((L.flatMap fun p => [(x :: p.fst, p.snd), (p.fst, x :: p.snd)]).map F).sum =
      (L.map fun p => F (x :: p.fst, p.snd)).sum + (L.map fun p => F (p.fst, x :: p.snd)).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, ih]
    exact add_add_add_comm _ _ _ _

/-- A sum over the distributions of the marks of a word between two copies of its edge of a
tensor product that depends, in the first factor, on the restriction of the distribution to a
list of arrows and, in the second, on its restriction to a complementary list, is the tensor
product of the sums over the distributions of the two restricted words. -/
theorem Complementary.sum_splitWord {K : Type*} [Field K] {M N : Type*} [AddCommGroup M]
    [Module K M] [AddCommGroup N] [Module K N] {A B : List ℕ} (f g : ℕ → ℕ) (w : List Mark) :
    Complementary A B w →
      ∀ (G : List Mark × List Mark → M) (H : List Mark × List Mark → N),
        ((ArrowOp.splitWord w).map fun p =>
          G (Mark.restrict A f p.1, Mark.restrict A f p.2) ⊗ₜ[K]
            H (Mark.restrict B g p.1, Mark.restrict B g p.2)).sum =
        ((ArrowOp.splitWord (Mark.restrict A f w)).map G).sum ⊗ₜ[K]
          ((ArrowOp.splitWord (Mark.restrict B g w)).map H).sum := by
  induction w with
  | nil =>
    intro _ G H
    simp [ArrowOp.splitWord, Mark.restrict_nil]
  | cons x w ih =>
    intro h G H
    by_cases hx : x = Mark.wen
    · subst hx
      rw [ArrowOp.splitWord_cons_wen, Mark.restrict_cons_wen, Mark.restrict_cons_wen,
        ArrowOp.splitWord_cons_wen, ArrowOp.splitWord_cons_wen, List.map_map, List.map_map,
        List.map_map]
      have ih' := ih h.tail (fun p => G (Mark.wen :: p.1, Mark.wen :: p.2))
        (fun p => H (Mark.wen :: p.1, Mark.wen :: p.2))
      refine Eq.trans ?_ ih'
      refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
      simp only [Function.comp_apply, Mark.restrict_cons_wen]
    · have hc := h x List.mem_cons_self hx
      rw [ArrowOp.splitWord_cons_of_ne hx, ArrowOp.sum_map_flatMap_cons]
      by_cases hA : Mark.survives A x = true
      · have hB := hc.1 hA
        have hx' : Mark.map f x ≠ Mark.wen := fun e => hx ((Mark.map_eq_wen_iff f x).1 e)
        rw [Mark.restrict_cons_of_survives A f hA, Mark.restrict_cons_of_not_survives B g hB,
          ArrowOp.splitWord_cons_of_ne hx', ArrowOp.sum_map_flatMap_cons, TensorProduct.add_tmul,
          ← ih h.tail (fun p => G (Mark.map f x :: p.1, p.2)) H,
          ← ih h.tail (fun p => G (p.1, Mark.map f x :: p.2)) H]
        congr 1
        · refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
          simp only [Mark.restrict_cons_of_survives A f hA,
            Mark.restrict_cons_of_not_survives B g hB]
        · refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
          simp only [Mark.restrict_cons_of_survives A f hA,
            Mark.restrict_cons_of_not_survives B g hB]
      · have hB : Mark.survives B x = true := not_not.1 fun hB => hA (hc.2 hB)
        have hx' : Mark.map g x ≠ Mark.wen := fun e => hx ((Mark.map_eq_wen_iff g x).1 e)
        rw [Mark.restrict_cons_of_not_survives A f hA, Mark.restrict_cons_of_survives B g hB,
          ArrowOp.splitWord_cons_of_ne hx', ArrowOp.sum_map_flatMap_cons, TensorProduct.tmul_add,
          ← ih h.tail G (fun p => H (Mark.map g x :: p.1, p.2)),
          ← ih h.tail G (fun p => H (p.1, Mark.map g x :: p.2))]
        congr 1
        · refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
          simp only [Mark.restrict_cons_of_not_survives A f hA,
            Mark.restrict_cons_of_survives B g hB]
        · refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
          simp only [Mark.restrict_cons_of_not_survives A f hA,
            Mark.restrict_cons_of_survives B g hB]

namespace ArrowOp

/-- The restrictions of a distribution of the marks of a word form a distribution of the marks
of the restricted word. -/
theorem mem_splitWord_restrict (cs : List ℕ) (f : ℕ → ℕ) :
    ∀ {w : List Mark} {p : List Mark × List Mark}, p ∈ splitWord w →
      (Mark.restrict cs f p.1, Mark.restrict cs f p.2) ∈ splitWord (Mark.restrict cs f w)
  | [], p, hp => by
    simp only [splitWord, List.mem_singleton] at hp
    subst hp
    simp [splitWord, Mark.restrict_nil]
  | x :: w, p, hp => by
    by_cases hx : x = Mark.wen
    · subst hx
      rw [splitWord_cons_wen] at hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      rw [Mark.restrict_cons_wen, splitWord_cons_wen]
      simp only [Mark.restrict_cons_wen]
      exact List.mem_map.2 ⟨_, mem_splitWord_restrict cs f hq, rfl⟩
    · rw [splitWord_cons_of_ne hx] at hp
      obtain ⟨q, hq, hq'⟩ := List.mem_flatMap.1 hp
      have ih := mem_splitWord_restrict cs f hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
      by_cases hs : Mark.survives cs x = true
      · have hx' : Mark.map f x ≠ Mark.wen := fun e => hx ((Mark.map_eq_wen_iff f x).1 e)
        rw [Mark.restrict_cons_of_survives cs f hs, splitWord_cons_of_ne hx']
        refine List.mem_flatMap.2 ⟨_, ih, ?_⟩
        rcases hq' with rfl | rfl
        · simp [Mark.restrict_cons_of_survives cs f hs]
        · simp [Mark.restrict_cons_of_survives cs f hs]
      · rw [Mark.restrict_cons_of_not_survives cs f hs]
        rcases hq' with rfl | rfl
        · simpa [Mark.restrict_cons_of_not_survives cs f hs] using ih
        · simpa [Mark.restrict_cons_of_not_survives cs f hs] using ih

/-- An operation `T` on arrow diagrams, given by its signed terms, is **natural** at the
diagram `d` when its terms on every diagram obtained from `d` by removing some arrows (and
renaming the others) are read off from `d` in one of two ways. Either `d` has an arrow end
such that `T` has no term on any such diagram that keeps it. Or there are a word `w` and a
list `u` of marks of `d`, a property `q` of arrow ends and an operation `U` on diagrams that
depends on two words, such that the terms of `T` on a restriction of `d` are the diagrams
`U wi wo` of the restriction for the distributions `(wi, wo)` of the marks of the restricted
`w`, all with the sign `-1` to the number of the marks of the restricted `u` with `q`, and such
that `U` commutes with restriction. -/
def Natural (T : Diagram Unit → List (ℤ × Diagram Unit)) (d : Diagram Unit) : Prop :=
  (∃ x ∈ d.marks, x ≠ Mark.wen ∧ ∀ (cs : List ℕ) (f : ℕ → ℕ) (cs' : List Unit),
      Mark.survives cs x = true → T (d.reword (Mark.restrict cs f) cs') = []) ∨
  ∃ (w u : List Mark) (q : Mark → Bool)
    (U : List Mark → List Mark → Diagram Unit → Diagram Unit),
    (∀ x ∈ w, x ∈ d.marks) ∧ (∀ x ∈ u, x ∈ d.marks) ∧ q Mark.wen = false ∧
    (∀ (h : ℕ → ℕ) (x : Mark), q (Mark.map h x) = q x) ∧
    ∀ (cs : List ℕ) (f : ℕ → ℕ) (cs' : List Unit),
      (d.reword (Mark.restrict cs f) cs').Valid →
      T (d.reword (Mark.restrict cs f) cs') =
        (splitWord (Mark.restrict cs f w)).map (fun p =>
          ((-1) ^ (Mark.restrict cs f u).countP q,
            U p.1 p.2 (d.reword (Mark.restrict cs f) cs'))) ∧
      ∀ wi wo, (U wi wo d).reword (Mark.restrict cs f) cs' =
        U (Mark.restrict cs f wi) (Mark.restrict cs f wo) (d.reword (Mark.restrict cs f) cs')

end ArrowOp

namespace Diagram

/-- Removing no chord from the words and renaming none, with the same chords, gives back the
diagram. -/
theorem reword_restrict_nil_id {σ : Type} (d : Diagram σ) :
    d.reword (Mark.restrict [] id) d.chords = d := by
  have h : Mark.restrict [] id = id := funext Mark.restrict_nil_id
  rw [h]
  unfold reword
  simp only [id, Prod.mk.eta, List.map_id', List.map_id]
  rfl

end Diagram

/-- In a valid diagram with `n` arrows, the list of the arrows outside a set `S` and the list
of the arrows in `S` are complementary on the marks of the diagram when `S` consists of arrows
of the diagram. -/
theorem complementary_of_valid {d : Diagram Unit} (hd : d.Valid) (S : Finset ℕ) :
    Complementary ((List.range d.chords.length).filter fun c => c ∉ S)
      ((List.range d.chords.length).filter fun c => c ∈ S) d.marks := by
  intro x hx hw
  rcases ArrowFlow.mark_cases x with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
  · have hc := hd.chord_lt hx (c := c) rfl
    simp [List.mem_filter, hc]
  · have hc := hd.chord_lt hx (c := c) rfl
    simp [List.mem_filter, hc]
  · exact absurd rfl hw

namespace ArrowSpace

variable (K : Type*) [Field K] (o : Bool)

/-- The class of a formal combination given by its signed terms. -/
theorem mk_formalSum (ts : List (ℤ × Diagram Unit)) :
    mk K o (ArrowRel.formalSum K ts) = (ts.map fun t => (t.1 : K) • of K o t.2).sum := by
  induction ts with
  | nil => simp [ArrowFlow.formalSum_nil]
  | cons t ts ih =>
    rw [formalSum_cons, map_add, ih, List.map_cons, List.sum_cons]
    congr 1
    unfold of
    rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The coproduct of a formal combination of valid diagrams given by its signed terms. -/
theorem splitLin_formalSum (p : ℕ) {ts : List (ℤ × Diagram Unit)} (h : ∀ t ∈ ts, t.2.Valid) :
    splitLin K o p (ArrowRel.formalSum K ts) = (ts.map fun t => (t.1 : K) •
      ∑ S ∈ (Finset.range t.2.chords.length).powersetCard p, splitTerm K o t.2 S).sum := by
  induction ts with
  | nil => simp [ArrowFlow.formalSum_nil]
  | cons t ts ih =>
    rw [formalSum_cons, map_add, ih fun t' ht' => h t' (List.mem_cons_of_mem _ ht'),
      List.map_cons, List.sum_cons, splitLin_single, if_pos (h t List.mem_cons_self)]

/-- An auxiliary operation on a valid diagram, as a formal combination. -/
theorem auxLin_single_of_valid (i : (End ⊕ End ⊕ End) ⊕ Unit) {d : Diagram Unit} (hd : d.Valid)
    (c : K) : auxLin K i (Finsupp.single d c) = c • ArrowRel.formalSum K (ArrowOp.aux i d) := by
  unfold auxLin
  rw [Finsupp.linearCombination_single]
  unfold guard
  rw [if_pos hd, if_pos fun t ht => ArrowOp.valid_of_mem_aux hd i ht]

/-- An auxiliary operation on a diagram that is not valid gives zero. -/
theorem auxLin_single_of_not_valid (i : (End ⊕ End ⊕ End) ⊕ Unit) {d : Diagram Unit}
    (hd : ¬ d.Valid) (c : K) : auxLin K i (Finsupp.single d c) = 0 := by
  unfold auxLin
  rw [Finsupp.linearCombination_single]
  unfold guard
  rw [if_neg hd, ArrowFlow.formalSum_nil, smul_zero]

/-- An auxiliary operation on the class of a valid diagram. -/
theorem aux_of (i : (End ⊕ End ⊕ End) ⊕ Unit) {d : Diagram Unit} (hd : d.Valid) :
    aux K o i (of K o d) = ((ArrowOp.aux i d).map fun t => (t.1 : K) • of K o t.2).sum := by
  unfold of
  rw [aux_mk, auxLin_single_of_valid K i hd, one_smul, mk_formalSum]
  rfl

/-- For an operation that is natural at a valid diagram `d`, the terms of the coproduct of the
terms of the operation on `d` that belong to a set `S` of arrows give the tensor product of the
operation on `d` with only the arrows of `S` kept and on `d` with the arrows of `S` removed. -/
theorem sum_splitTerm_of_natural {T : Diagram Unit → List (ℤ × Diagram Unit)}
    (hT : ∀ d : Diagram Unit, d.Valid → ∀ t ∈ T d, t.2.Valid) {d : Diagram Unit} (hd : d.Valid)
    (hN : ArrowOp.Natural T d) (S : Finset ℕ) :
    (∀ t ∈ T d, t.2.chords.length = d.chords.length) ∧
    ((T d).map fun t => (t.1 : K) • splitTerm K o t.2 S).sum =
      ((T (d.removeChords ((List.range d.chords.length).filter fun c => c ∉ S))).map
        fun t => (t.1 : K) • of K o t.2).sum ⊗ₜ[K]
      ((T (d.removeChords ((List.range d.chords.length).filter fun c => c ∈ S))).map
        fun t => (t.1 : K) • of K o t.2).sum := by
  obtain ⟨fA, hfA⟩ := removeChords_eq ((List.range d.chords.length).filter fun c => c ∉ S) d
  obtain ⟨fB, hfB⟩ := removeChords_eq ((List.range d.chords.length).filter fun c => c ∈ S) d
  have hvA := ArrowFlow.valid_removeChords hd ((List.range d.chords.length).filter fun c => c ∉ S)
  have hvB := ArrowFlow.valid_removeChords hd ((List.range d.chords.length).filter fun c => c ∈ S)
  rw [← reword_eq] at hfA hfB
  have hcomp := complementary_of_valid hd S
  have hd0 : d.reword (Mark.restrict [] id) d.chords = d := reword_restrict_nil_id d
  rcases hN with ⟨x, hx, hxw, hz⟩ | ⟨w, u, q, U, hw, hu, hq, hqm, hsh⟩
  · have h0 : T d = [] := by
      have h := hz [] id d.chords (decide_eq_true fun c hc => absurd hc List.not_mem_nil)
      rwa [hd0] at h
    refine ⟨by rw [h0]; exact fun t ht => absurd ht List.not_mem_nil, ?_⟩
    rw [h0, List.map_nil, List.sum_nil]
    by_cases hsA : Mark.survives ((List.range d.chords.length).filter fun c => c ∉ S) x = true
    · have h := hz _ fA (removeChords ((List.range d.chords.length).filter fun c => c ∉ S)
        d).chords hsA
      rw [← hfA] at h
      rw [h, List.map_nil, List.sum_nil, TensorProduct.zero_tmul]
    · have hsB : Mark.survives ((List.range d.chords.length).filter fun c => c ∈ S) x = true :=
        not_not.1 fun h => hsA ((hcomp x hx hxw).2 h)
      have h := hz _ fB (removeChords ((List.range d.chords.length).filter fun c => c ∈ S)
        d).chords hsB
      rw [← hfB] at h
      rw [h, List.map_nil, List.sum_nil, TensorProduct.tmul_zero]
  · obtain ⟨h0, hU0⟩ := hsh [] id d.chords (by rw [hd0]; exact hd)
    rw [hd0, Mark.restrict_nil_id, Mark.restrict_nil_id] at h0
    have hlen : ∀ wi wo, (U wi wo d).chords = d.chords := by
      intro wi wo
      have h := congrArg Diagram.chords (hU0 wi wo)
      rw [chords_reword, hd0, Mark.restrict_nil_id, Mark.restrict_nil_id] at h
      exact h.symm
    obtain ⟨hTA, hUA⟩ := hsh _ fA (removeChords ((List.range d.chords.length).filter
      fun c => c ∉ S) d).chords (by rw [← hfA]; exact hvA)
    obtain ⟨hTB, hUB⟩ := hsh _ fB (removeChords ((List.range d.chords.length).filter
      fun c => c ∈ S) d).chords (by rw [← hfB]; exact hvB)
    rw [← hfA] at hTA hUA
    rw [← hfB] at hTB hUB
    refine ⟨?_, ?_⟩
    · intro t ht
      rw [h0] at ht
      obtain ⟨p, _, rfl⟩ := List.mem_map.1 ht
      rw [hlen]
    · have hterm : ∀ p ∈ ArrowOp.splitWord w, splitTerm K o (U p.1 p.2 d) S =
          of K o (U (Mark.restrict ((List.range d.chords.length).filter fun c => c ∉ S) fA p.1)
            (Mark.restrict ((List.range d.chords.length).filter fun c => c ∉ S) fA p.2)
            (d.removeChords ((List.range d.chords.length).filter fun c => c ∉ S))) ⊗ₜ[K]
          of K o (U (Mark.restrict ((List.range d.chords.length).filter fun c => c ∈ S) fB p.1)
            (Mark.restrict ((List.range d.chords.length).filter fun c => c ∈ S) fB p.2)
            (d.removeChords ((List.range d.chords.length).filter fun c => c ∈ S))) := by
        intro p hp
        have hUv : (U p.1 p.2 d).Valid :=
          hT d hd _ (by rw [h0]; exact List.mem_map.2 ⟨p, hp, rfl⟩)
        have hvalA : ((U p.1 p.2 d).reword
            (Mark.restrict ((List.range d.chords.length).filter fun c => c ∉ S) fA)
            (removeChords ((List.range d.chords.length).filter fun c => c ∉ S) d).chords).Valid := by
          rw [hUA]
          exact hT _ hvA _ (by
            rw [hTA]
            exact List.mem_map.2 ⟨_, ArrowOp.mem_splitWord_restrict _ fA hp, rfl⟩)
        have hvalB : ((U p.1 p.2 d).reword
            (Mark.restrict ((List.range d.chords.length).filter fun c => c ∈ S) fB)
            (removeChords ((List.range d.chords.length).filter fun c => c ∈ S) d).chords).Valid := by
          rw [hUB]
          exact hT _ hvB _ (by
            rw [hTB]
            exact List.mem_map.2 ⟨_, ArrowOp.mem_splitWord_restrict _ fB hp, rfl⟩)
        unfold splitTerm
        rw [hlen, ← of_reword_restrict o hUv _ fA _ hvalA, ← of_reword_restrict o hUv _ fB _ hvalB,
          hUA, hUB]
      have hsign : ((-1 : K)) ^ u.countP q =
          (-1) ^ (Mark.restrict ((List.range d.chords.length).filter fun c => c ∉ S) fA u).countP q *
          (-1) ^ (Mark.restrict ((List.range d.chords.length).filter fun c => c ∈ S) fB u).countP
            q := by
        rw [← pow_add, (hcomp.mono hu).countP_add fA fB q hq hqm]
      rw [h0, hTA, hTB, List.map_map, List.map_map, List.map_map]
      have e1 : ((ArrowOp.splitWord w).map ((fun t : ℤ × Diagram Unit =>
          (t.1 : K) • splitTerm K o t.2 S) ∘ fun p => ((-1) ^ u.countP q, U p.1 p.2 d))).sum =
          ((-1 : K)) ^ u.countP q • ((ArrowOp.splitWord w).map fun p =>
            of K o (U (Mark.restrict ((List.range d.chords.length).filter fun c => c ∉ S) fA p.1)
              (Mark.restrict ((List.range d.chords.length).filter fun c => c ∉ S) fA p.2)
              (d.removeChords ((List.range d.chords.length).filter fun c => c ∉ S))) ⊗ₜ[K]
            of K o (U (Mark.restrict ((List.range d.chords.length).filter fun c => c ∈ S) fB p.1)
              (Mark.restrict ((List.range d.chords.length).filter fun c => c ∈ S) fB p.2)
              (d.removeChords ((List.range d.chords.length).filter fun c => c ∈ S)))).sum := by
        rw [List.smul_sum, List.map_map]
        refine congrArg List.sum (List.map_congr_left fun p hp => ?_)
        simp only [Function.comp_apply]
        rw [hterm p hp]
        push_cast
        rfl
      have e2 : ∀ (c : ℤ) (V : List Mark → List Mark → Diagram Unit) (L : List (List Mark × List Mark)),
          (L.map ((fun t : ℤ × Diagram Unit => (t.1 : K) • of K o t.2) ∘
            fun p => (c, V p.1 p.2))).sum = (c : K) • (L.map fun p => of K o (V p.1 p.2)).sum := by
        intro c V L
        rw [List.smul_sum, List.map_map]
        rfl
      rw [e1, e2 _ (fun wi wo => U wi wo
          (d.removeChords ((List.range d.chords.length).filter fun c => c ∉ S))),
        e2 _ (fun wi wo => U wi wo
          (d.removeChords ((List.range d.chords.length).filter fun c => c ∈ S))),
        (hcomp.mono hw).sum_splitWord (K := K) fA fB w
        (fun p => of K o (U p.1 p.2
          (d.removeChords ((List.range d.chords.length).filter fun c => c ∉ S))))
        (fun p => of K o (U p.1 p.2
          (d.removeChords ((List.range d.chords.length).filter fun c => c ∈ S)))),
        TensorProduct.smul_tmul_smul, hsign]
      push_cast
      rfl

/-- The coproduct commutes with an auxiliary operation that is natural at every valid
diagram. -/
theorem splitLin_auxLin_of_natural (i : (End ⊕ End ⊕ End) ⊕ Unit)
    (hN : ∀ d : Diagram Unit, d.Valid → ArrowOp.Natural (ArrowOp.aux i) d) (p : ℕ)
    (x : Diagram Unit →₀ K) :
    splitLin K o p (auxLin K i x) =
      TensorProduct.map (aux K o i) (aux K o i) (splitLin K o p x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | single d c =>
    by_cases hd : d.Valid
    · have hT : ∀ d : Diagram Unit, d.Valid → ∀ t ∈ ArrowOp.aux i d, t.2.Valid :=
        fun d hd t ht => ArrowOp.valid_of_mem_aux hd i ht
      rw [auxLin_single_of_valid K i hd, map_smul, splitLin_formalSum K o p (hT d hd),
        splitLin_single, if_pos hd, map_smul, map_sum]
      congr 1
      have hlen := fun S => (sum_splitTerm_of_natural K o hT hd (hN d hd) S).1
      have hkey := fun S => (sum_splitTerm_of_natural K o hT hd (hN d hd) S).2
      have swap : ∀ L : List (ℤ × Diagram Unit),
          (∀ t ∈ L, t.2.chords.length = d.chords.length) →
          (L.map fun t => (t.1 : K) • ∑ S ∈ (Finset.range t.2.chords.length).powersetCard p,
            splitTerm K o t.2 S).sum =
          ∑ S ∈ (Finset.range d.chords.length).powersetCard p,
            (L.map fun t => (t.1 : K) • splitTerm K o t.2 S).sum := by
        intro L hL
        induction L with
        | nil => simp
        | cons t L ih =>
          rw [List.map_cons, List.sum_cons, ih fun t' ht' => hL t' (List.mem_cons_of_mem _ ht'),
            hL t List.mem_cons_self, Finset.smul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [List.map_cons, List.sum_cons]
      rw [swap _ (hlen ∅)]
      refine Finset.sum_congr rfl fun S _ => ?_
      rw [hkey S]
      unfold splitTerm
      rw [TensorProduct.map_tmul, aux_of K o i (ArrowFlow.valid_removeChords hd _),
        aux_of K o i (ArrowFlow.valid_removeChords hd _)]
    · rw [auxLin_single_of_not_valid K i hd, splitLin_single, if_neg hd, smul_zero, map_zero,
        map_zero]

end ArrowSpace

/-! ### Wenjugation and the orientation switch -/

namespace Diagram

/-- The marks of a diagram whose words have been restricted. -/
theorem marks_reword_restrict {σ τ : Type} (cs : List ℕ) (f : ℕ → ℕ) (cs' : List τ)
    (d : Diagram σ) :
    (d.reword (Mark.restrict cs f) cs').marks = Mark.restrict cs f d.marks :=
  marks_mapWords_restrict cs f d

/-- Two strands of a diagram with its skeleton that start at the same end are equal. -/
theorem HasSkeleton.eq_of_start {σ : Type} {d : Diagram σ} (h : d.HasSkeleton) {s s' : Strand}
    (hs : s ∈ d.strands) (hs' : s' ∈ d.strands) (he : s.1 = s'.1) : s = s' := by
  have hnd : (d.strands.map fun s => s.1).Nodup := by
    refine List.nodup_iff_count_le_one.2 fun e => ?_
    have h1 := List.nodup_iff_count_le_one.1 h.nodup_strandEnds e
    rw [count_strandEnds] at h1
    unfold starts at h1
    omega
  exact List.inj_on_of_nodup_map hnd hs hs' he

/-- The orientation switch commutes with a change of the words that respects reversal. -/
theorem switch_reword {d : Diagram Unit} (hd : d.HasSkeleton) (φ : List Mark → List Mark)
    (hrev : ∀ u, φ u.reverse = (φ u).reverse) (cs : List Unit) (ε : End) :
    (d.reword φ cs).switch id ε = (d.switch id ε).reword φ cs := by
  cases hs : d.strandAt ε with
  | none =>
    rw [ArrowFlow.switch_of_none ε hs,
      ArrowFlow.switch_of_none ε (by rw [strandAt_reword, hs]; rfl)]
  | some s =>
    have hs' : (d.reword φ cs).strandAt ε = some (s.1, φ s.2.1, s.2.2) := by
      rw [strandAt_reword, hs]
      rfl
    have hsm := (ArrowFlow.strandAt_some hs).1
    rw [ArrowFlow.switch_of_some ε hs, ArrowFlow.switch_of_some ε hs']
    have hst : ((d.strands.map fun t : Strand => (t.1, φ t.2.1, t.2.2)).map fun t : Strand =>
        if t = (s.1, φ s.2.1, s.2.2) then (s.2.2, (φ s.2.1).reverse, s.1) else t) =
        (d.strands.map fun t : Strand => if t = s then (s.2.2, s.2.1.reverse, s.1) else t).map
          fun t : Strand => (t.1, φ t.2.1, t.2.2) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun t ht => ?_
      simp only [Function.comp_apply]
      by_cases hts : t = s
      · subst hts
        rw [if_pos rfl, if_pos rfl, hrev]
      · have hne : ((t.1, φ t.2.1, t.2.2) : Strand) ≠ (s.1, φ s.2.1, s.2.2) := fun e =>
          hts (hd.eq_of_start ht hsm (Prod.mk.inj e).1)
        rw [if_neg hne, if_neg hts]
    have hch : ∀ (l l' : List Unit) (P : Unit × ℕ → Prop) [DecidablePred P],
        l.length = l'.length →
        (l.zipIdx.map fun a => if P a then a.1 else id a.1) = l' := by
      intro l l' P _ hl
      exact eq_of_length_eq_unit (by rw [List.length_map, List.length_zipIdx, hl])
    unfold reword setStrands setChords
    simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk]
    rw [hst, hch cs cs _ rfl]

end Diagram

namespace ArrowOp

/-- Whether a mark is an end of an arrow. -/
def isArrowEnd (x : Mark) : Bool := decide (x ≠ Mark.wen)

/-- The number of arrow ends of a word. -/
theorem length_sub_wenCount (w : List Mark) :
    w.length - wenCount w = w.countP isArrowEnd := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have hle : wenCount w ≤ w.length := List.count_le_length
    rcases ArrowFlow.mark_cases x with ⟨c, rfl⟩ | ⟨c, rfl⟩ | rfl
    · rw [List.length_cons, ArrowFlow.wenCount_over, List.countP_cons_of_pos (by rfl), ← ih]
      omega
    · rw [List.length_cons, ArrowFlow.wenCount_under, List.countP_cons_of_pos (by rfl), ← ih]
      omega
    · rw [List.length_cons, ArrowFlow.wenCount_wen, List.countP_cons_of_neg (by decide), ← ih]
      omega

/-- Wenjugation is natural at every diagram. -/
theorem natural_wenjugate (d : Diagram Unit) : Natural wenjugate d := by
  refine Or.inr ⟨[], d.marks, isTail, fun _ _ X => X.setVertices (X.vertices.map not),
    fun x hx => absurd hx List.not_mem_nil, fun x hx => hx, rfl, ?_, ?_⟩
  · intro h x
    rcases x with (c | c) | u <;> rfl
  · intro cs f cs' _
    refine ⟨?_, fun wi wo => rfl⟩
    unfold wenjugate
    rw [marks_reword_restrict]
    rfl

/-- The orientation switch is natural at every valid diagram. -/
theorem natural_switch (ε : End) {d : Diagram Unit} (hd : d.Valid) : Natural (switch ε) d := by
  cases hs : d.strandAt ε with
  | none =>
    refine Or.inr ⟨[], [], fun _ => false, fun _ _ X => X,
      fun x hx => absurd hx List.not_mem_nil, fun x hx => absurd hx List.not_mem_nil, rfl,
      fun _ _ => rfl, ?_⟩
    intro cs f cs' _
    refine ⟨?_, fun _ _ => rfl⟩
    unfold switch
    rw [strandAt_reword, hs]
    rfl
  | some s =>
    refine Or.inr ⟨[], s.2.1, isArrowEnd, fun _ _ X => X.switch id ε,
      fun x hx => absurd hx List.not_mem_nil, ?_, by decide, ?_, ?_⟩
    · intro x hx
      exact mem_marks_of_mem_words (List.mem_append_left _
        (List.mem_map.2 ⟨s, (ArrowFlow.strandAt_some hs).1, rfl⟩)) hx
    · intro h x
      rcases x with (c | c) | u <;> rfl
    · intro cs f cs' _
      refine ⟨?_, fun _ _ => ?_⟩
      · unfold switch
        rw [strandAt_reword, hs]
        simp only [Option.map_some]
        rw [length_sub_wenCount]
        rfl
      · exact (switch_reword hd.1 _ (Mark.restrict_reverse cs f) cs' ε).symm

end ArrowOp

/-! ### The deletion of a long strand -/

namespace Diagram

/-- Forgetting the chords without marks does nothing to a diagram all of whose chords have
their marks. -/
theorem compact_of_hasChords {X : Diagram Unit} (h : X.HasChords) : compact X = X := by
  have hun : (List.range X.chords.length).filter
      (fun c => decide (Mark.over c ∉ X.marks ∧ Mark.under c ∉ X.marks)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro c hc
    have hm : Mark.over c ∈ X.marks :=
      (List.mem_filter.1 (h.mem_iff.2 (mem_flatMap_over.2 hc))).1
    simp [hm]
  have hsh : shiftDown [] = id := by
    funext k
    simp [shiftDown]
  have hmap : ∀ w : List Mark, w.map (Mark.map id) = w := by
    intro w
    conv_rhs => rw [← List.map_id w]
    exact List.map_congr_left fun x _ => by rcases x with (c | c) | u <;> rfl
  unfold compact
  simp only [hun, hsh]
  have hch : ((X.chords.zipIdx.filter fun a => decide (a.2 ∉ ([] : List ℕ))).map Prod.fst) =
      X.chords := eq_of_length_eq_unit (by simp)
  rw [hch]
  unfold mapMarks setStrands setLoops setChords
  simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk, hmap, Prod.mk.eta,
    List.map_id']
  rfl

/-- Removing no chord does nothing to a diagram all of whose chords have their marks. -/
theorem removeChords_nil_of_hasChords {X : Diagram Unit} (h : X.HasChords) :
    removeChords [] X = X := by
  have hf : ∀ w : List Mark,
      w.filter (fun x => decide (∀ c ∈ ([] : List ℕ), x.chord ≠ some c)) = w := fun w =>
    List.filter_eq_self.2 fun x _ => decide_eq_true fun c hc => absurd hc List.not_mem_nil
  have hX : ((X.setStrands (X.strands.map fun s =>
      (s.1, s.2.1.filter fun x => decide (∀ c ∈ ([] : List ℕ), x.chord ≠ some c), s.2.2))).setLoops
      (X.loops.map fun w => w.filter fun x => decide (∀ c ∈ ([] : List ℕ), x.chord ≠ some c))) =
      X := by
    unfold setStrands setLoops
    simp only [strands_mk, ends_mk, vertices_mk, caps_mk, chords_mk, hf, Prod.mk.eta,
      List.map_id']
    rfl
  unfold removeChords
  rw [hX]
  exact compact_of_hasChords h

/-- A word of wens alone has no other mark. -/
theorem eq_wen_of_length_eq_wenCount {w : List Mark} (h : w.length = wenCount w) :
    ∀ x ∈ w, x = Mark.wen := fun x hx => ((List.count_eq_length.1 h.symm) x hx).symm

/-- The deletion of a long strand of a valid diagram that carries only wens removes the
strand and renumbers the remaining tangle ends. -/
theorem delete_of_wens {d : Diagram Unit} (hd : d.Valid) {ε : End} {i j : ℕ} {w : List Mark}
    (hs : d.strandAt ε = some (End.tangle i, w, End.tangle j)) (hw : w.length = wenCount w) :
    d.delete ε = ((d.setStrands (d.strands.erase (End.tangle i, w, End.tangle j))).mapEnds
      (ArrowFlow.cSh i j)).setEnds (d.ends - 2) := by
  have hsm := (ArrowFlow.strandAt_some hs).1
  have hX : (d.setStrands (d.strands.erase (End.tangle i, w, End.tangle j))).HasChords := by
    have hp : d.marks.Perm (w ++ marksOf (d.strands.erase (End.tangle i, w, End.tangle j))
        d.loops) := marksOf_perm (List.perm_cons_erase hsm) d.loops
    have hwf : w.filter (fun x => x ≠ Mark.wen) = [] :=
      List.filter_eq_nil_iff.2 fun x hx => by
        simp [eq_wen_of_length_eq_wenCount hw x hx]
    have h2 := (hp.filter fun x => x ≠ Mark.wen).symm.trans hd.2
    rw [List.filter_append, hwf, List.nil_append] at h2
    exact h2
  rw [ArrowFlow.delete_long ε hd hs, ArrowFlow.filterMap_chord_of_wens hw,
    removeChords_nil_of_hasChords hX]

/-- Erasing the strand at an end commutes with a change of the words. -/
theorem erase_strandAt_reword {σ τ : Type} (φ : List Mark → List Mark) (cs : List τ)
    {d : Diagram σ} {ε : End} {s : Strand} (hs : d.strandAt ε = some s) :
    (d.setStrands (d.strands.erase s)).reword φ cs =
      (d.reword φ cs).setStrands ((d.reword φ cs).strands.erase (s.1, φ s.2.1, s.2.2)) := by
  have ex : ((d.strands.erase s).map fun t : Strand => (t.1, φ t.2.1, t.2.2)) =
      (d.strands.map fun t : Strand => (t.1, φ t.2.1, t.2.2)).erase (s.1, φ s.2.1, s.2.2) :=
    map_erase_of_find? (fun t : Strand => (t.1, φ t.2.1, t.2.2))
      (fun t : Strand => decide (t.1 = ε ∨ t.2.2 = ε)) d.strands s hs
  unfold reword setStrands
  simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk]
  rw [ex]

/-- The restriction of a word of wens alone is a word of wens alone. -/
theorem length_restrict_of_wens (cs : List ℕ) (f : ℕ → ℕ) {w : List Mark}
    (h : w.length = wenCount w) :
    (Mark.restrict cs f w).length = wenCount (Mark.restrict cs f w) := by
  have h1 : (Mark.restrict cs f w).length ≤ w.length := by
    unfold Mark.restrict
    rw [List.length_map]
    exact List.length_filter_le _ _
  have h2 : wenCount (Mark.restrict cs f w) ≤ (Mark.restrict cs f w).length :=
    List.count_le_length
  rw [Mark.wenCount_restrict] at h2 ⊢
  omega

/-- The deletion of a long strand that carries only wens commutes with the removal of
arrows. -/
theorem delete_reword_restrict {d : Diagram Unit} (hd : d.Valid) {ε : End} {i j : ℕ}
    {w : List Mark} (hs : d.strandAt ε = some (End.tangle i, w, End.tangle j))
    (hw : w.length = wenCount w) (cs : List ℕ) (f : ℕ → ℕ) (cs' : List Unit)
    (hv : (d.reword (Mark.restrict cs f) cs').Valid) :
    (d.delete ε).reword (Mark.restrict cs f) cs' = (d.reword (Mark.restrict cs f) cs').delete ε := by
  have hs' : (d.reword (Mark.restrict cs f) cs').strandAt ε =
      some (End.tangle i, Mark.restrict cs f w, End.tangle j) := by
    rw [strandAt_reword, hs]
    rfl
  rw [delete_of_wens hd hs hw, delete_of_wens hv hs' (length_restrict_of_wens cs f hw),
    ← setEnds_reword, ← mapEnds_reword, erase_strandAt_reword _ _ hs]
  rfl

end Diagram

namespace ArrowOp

/-- The deletion of a long strand is natural at every valid diagram. -/
theorem natural_delete (ε : End) {d : Diagram Unit} (hd : d.Valid) : Natural (delete ε) d := by
  have triv : (∀ (cs : List ℕ) (f : ℕ → ℕ) (cs' : List Unit),
      delete ε (d.reword (Mark.restrict cs f) cs') = [(1, d.reword (Mark.restrict cs f) cs')]) →
      Natural (delete ε) d := by
    intro h
    refine Or.inr ⟨[], [], fun _ => false, fun _ _ X => X,
      fun x hx => absurd hx List.not_mem_nil, fun x hx => absurd hx List.not_mem_nil, rfl,
      fun _ _ => rfl, ?_⟩
    intro cs f cs' _
    exact ⟨h cs f cs', fun _ _ => rfl⟩
  cases hs : d.strandAt ε with
  | none =>
    refine triv fun cs f cs' => ?_
    unfold delete
    rw [strandAt_reword, hs]
    rfl
  | some s =>
    obtain ⟨a, w, b⟩ := s
    have hs' : ∀ (cs : List ℕ) (f : ℕ → ℕ) (cs' : List Unit),
        (d.reword (Mark.restrict cs f) cs').strandAt ε = some (a, Mark.restrict cs f w, b) := by
      intro cs f cs'
      rw [strandAt_reword, hs]
      rfl
    rcases a with i | a
    · rcases b with j | b
      · by_cases hw : w.length = wenCount w
        · refine Or.inr ⟨[], [], fun _ => false, fun _ _ X => X.delete ε,
            fun x hx => absurd hx List.not_mem_nil, fun x hx => absurd hx List.not_mem_nil, rfl,
            fun _ _ => rfl, ?_⟩
          intro cs f cs' hv
          refine ⟨?_, fun _ _ => delete_reword_restrict hd hs hw cs f cs' hv⟩
          rw [ArrowFlow.arrowDelete_long ε (hs' cs f cs'),
            if_pos (length_restrict_of_wens cs f hw)]
          rfl
        · have hex : ∃ x ∈ w, x ≠ Mark.wen := by
            by_contra hcon
            exact hw (List.count_eq_length.2 fun x hx =>
              (not_not.1 fun hne => hcon ⟨x, hx, hne⟩).symm).symm
          obtain ⟨x, hx, hxw⟩ := hex
          refine Or.inl ⟨x, mem_marks_of_mem_words (List.mem_append_left _
            (List.mem_map.2 ⟨_, (ArrowFlow.strandAt_some hs).1, rfl⟩)) hx, hxw, ?_⟩
          intro cs f cs' hsurv
          rw [ArrowFlow.arrowDelete_long ε (hs' cs f cs'), if_neg]
          intro hlen
          have hmem : Mark.map f x ∈ Mark.restrict cs f w :=
            List.mem_map.2 ⟨x, List.mem_filter.2 ⟨hx, hsurv⟩, rfl⟩
          exact hxw ((Mark.map_eq_wen_iff f x).1 (eq_wen_of_length_eq_wenCount hlen _ hmem))
      · refine triv fun cs f cs' => ?_
        unfold delete
        rw [hs' cs f cs']
    · refine triv fun cs f cs' => ?_
      unfold delete
      rw [hs' cs f cs']

end ArrowOp

/-! ### The unzip -/

namespace Diagram

variable {σ τ : Type} (φ : List Mark → List Mark) (cs : List τ)

/-- The marks of a diagram with an edge reversed are marks of the diagram. -/
theorem mem_marks_of_mem_switch {d : Diagram Unit} {ε : End} {x : Mark}
    (hx : x ∈ (d.switch id ε).marks) : x ∈ d.marks := by
  cases hs : d.strandAt ε with
  | none => rwa [ArrowFlow.switch_of_none ε hs] at hx
  | some s =>
    rw [ArrowFlow.switch_of_some ε hs] at hx
    have hsm := (ArrowFlow.strandAt_some hs).1
    obtain ⟨w, hw, hxw⟩ := List.mem_flatten.1 hx
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 hw
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
      by_cases hts : t = s
      · rw [if_pos hts] at hxw
        exact mem_marks_of_mem_words (List.mem_append_left _ (List.mem_map.2 ⟨s, hsm, rfl⟩))
          (List.mem_reverse.1 hxw)
      · rw [if_neg hts] at hxw
        exact mem_marks_of_mem_words (List.mem_append_left _ (List.mem_map.2 ⟨t, ht, rfl⟩)) hxw
    · exact mem_marks_of_mem_words (d := d)
        (List.mem_append_right _ (show w ∈ d.loops from hw)) hxw

/-- The unzip of an edge between two vertices, with given words on the two new edges, commutes
with a change of the words that respects concatenation. -/
theorem edgeUnzipWith_reword (happ : ∀ u v, φ (u ++ v) = φ u ++ φ v) (v v' : ℕ)
    (wi wo : List Mark) (d : Diagram σ) :
    edgeUnzipWith v v' (φ wi) (φ wo) (d.reword φ cs) =
      (edgeUnzipWith v v' wi wo d).reword φ cs := by
  cases hs : d.strandFrom (End.leg v 0) with
  | none =>
    have hs' : (d.reword φ cs).strandFrom (End.leg v 0) = none := by
      rw [strandFrom_reword, hs]
      rfl
    unfold edgeUnzipWith
    rw [hs, hs']
  | some s =>
    have hs' : (d.reword φ cs).strandFrom (End.leg v 0) = some (s.1, φ s.2.1, s.2.2) := by
      rw [strandFrom_reword, hs]
      rfl
    have ex : ((d.strands.erase s).map fun t : Strand => (t.1, φ t.2.1, t.2.2)) =
        (d.strands.map fun t : Strand => (t.1, φ t.2.1, t.2.2)).erase (s.1, φ s.2.1, s.2.2) :=
      map_erase_of_find? (fun t : Strand => (t.1, φ t.2.1, t.2.2))
        (fun t : Strand => decide (t.1 = End.leg v 0)) d.strands s hs
    have h1 : (d.reword φ cs).setStrands ((End.leg v 1, φ wi, End.leg v' 1) ::
        (End.leg v 2, φ wo, End.leg v' 2) ::
        (d.reword φ cs).strands.erase (s.1, φ s.2.1, s.2.2)) =
        (d.setStrands ((End.leg v 1, wi, End.leg v' 1) :: (End.leg v 2, wo, End.leg v' 2) ::
          d.strands.erase s)).reword φ cs := by
      unfold reword setStrands
      simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk, List.map_cons]
      rw [ex]
    unfold edgeUnzipWith
    rw [hs, hs']
    simp only []
    rw [h1, fuse_reword φ cs happ, fuse_reword φ cs happ, fuse_reword φ cs happ,
      fuse_reword φ cs happ, mapEnds_reword, setVertices_reword]
    rfl

/-- The unzip of a capped edge, with given words on the two new edges, commutes with a change
of the words that respects concatenation. -/
theorem discUnzipWith_reword (happ : ∀ u v, φ (u ++ v) = φ u ++ φ v) (v c : ℕ)
    (wi wo : List Mark) (d : Diagram σ) :
    discUnzipWith v c (φ wi) (φ wo) (d.reword φ cs) =
      (discUnzipWith v c wi wo d).reword φ cs := by
  cases hs : d.strandFrom (End.leg v 0) with
  | none =>
    have hs' : (d.reword φ cs).strandFrom (End.leg v 0) = none := by
      rw [strandFrom_reword, hs]
      rfl
    unfold discUnzipWith
    rw [hs, hs']
  | some s =>
    have hs' : (d.reword φ cs).strandFrom (End.leg v 0) = some (s.1, φ s.2.1, s.2.2) := by
      rw [strandFrom_reword, hs]
      rfl
    have ex : ((d.strands.erase s).map fun t : Strand => (t.1, φ t.2.1, t.2.2)) =
        (d.strands.map fun t : Strand => (t.1, φ t.2.1, t.2.2)).erase (s.1, φ s.2.1, s.2.2) :=
      map_erase_of_find? (fun t : Strand => (t.1, φ t.2.1, t.2.2))
        (fun t : Strand => decide (t.1 = End.leg v 0)) d.strands s hs
    have h1 : (mk (d.reword φ cs).ends (d.reword φ cs).vertices ((d.reword φ cs).caps + 1)
        ((End.leg v 1, φ wi, End.cap c) :: (End.leg v 2, φ wo, End.cap (d.reword φ cs).caps) ::
          (d.reword φ cs).strands.erase (s.1, φ s.2.1, s.2.2))
        (d.reword φ cs).loops (d.reword φ cs).chords : Diagram τ) =
        (mk d.ends d.vertices (d.caps + 1)
          ((End.leg v 1, wi, End.cap c) :: (End.leg v 2, wo, End.cap d.caps) ::
            d.strands.erase s) d.loops d.chords : Diagram σ).reword φ cs := by
      unfold reword
      simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk, List.map_cons]
      rw [ex]
    unfold discUnzipWith
    rw [hs, hs']
    simp only []
    rw [h1, fuse_reword φ cs happ, fuse_reword φ cs happ, mapEnds_reword, setVertices_reword]
    rfl

/-- Whether an edge between two vertices can be unzipped does not change with a change of the
words that keeps the number of wens. -/
theorem edgeUnzippable_reword (hwen : ∀ u, wenCount (φ u) = wenCount u) (v v' : ℕ)
    (d : Diagram σ) : EdgeUnzippable v v' (d.reword φ cs) ↔ EdgeUnzippable v v' d := by
  unfold EdgeUnzippable
  rw [isOut_reword, isOut_reword, strandFrom_reword, strandFrom_reword, strandFrom_reword,
    Option.isSome_map, Option.isSome_map, vertices_reword]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (and_congr Iff.rfl ?_))))
  constructor
  · rintro ⟨w', hw', hp⟩
    cases hs : d.strandFrom (End.leg v 0) with
    | none => rw [hs] at hw'; cases hw'
    | some s =>
      rw [hs] at hw'
      obtain ⟨a, w, b⟩ := s
      have e := Option.some.inj hw'
      have e1 : a = End.leg v 0 := (Prod.mk.inj e).1
      have e2 : φ w = w' := (Prod.mk.inj (Prod.mk.inj e).2).1
      have e3 : b = End.leg v' 0 := (Prod.mk.inj (Prod.mk.inj e).2).2
      subst e1 e2 e3
      exact ⟨w, rfl, by rw [← hwen w]; exact hp⟩
  · rintro ⟨w, hw, hp⟩
    exact ⟨φ w, by rw [hw]; rfl, by rw [hwen w]; exact hp⟩

/-- Whether a capped edge can be unzipped does not change with a change of the words. -/
theorem discUnzippable_reword (v c : ℕ) (d : Diagram σ) :
    DiscUnzippable v c (d.reword φ cs) ↔ DiscUnzippable v c d := by
  unfold DiscUnzippable
  rw [isOut_reword, isOut_reword, strandFrom_reword]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨w', hw'⟩
    cases hs : d.strandFrom (End.leg v 0) with
    | none => rw [hs] at hw'; cases hw'
    | some s =>
      rw [hs] at hw'
      obtain ⟨a, w, b⟩ := s
      have e := Option.some.inj hw'
      have e1 : a = End.leg v 0 := (Prod.mk.inj e).1
      have e3 : b = End.cap c := (Prod.mk.inj (Prod.mk.inj e).2).2
      subst e1 e3
      exact ⟨w, rfl⟩
  · rintro ⟨w, hw⟩
    exact ⟨φ w, by rw [hw]; rfl⟩

end Diagram

namespace ArrowOp

/-- The unzip from the stem of a vertex where no edge starts. -/
theorem unzipFrom_of_none {v : ℕ} {d : Diagram Unit} (h : d.strandFrom (End.leg v 0) = none) :
    unzipFrom v d = [(1, d)] := by
  unfold unzipFrom
  rw [h]

/-- The unzip from the stem of a vertex of an edge that stops at a tangle end. -/
theorem unzipFrom_of_tangle {v : ℕ} {d : Diagram Unit} {a : End} {w : List Mark} {k : ℕ}
    (h : d.strandFrom (End.leg v 0) = some (a, w, End.tangle k)) : unzipFrom v d = [(1, d)] := by
  unfold unzipFrom
  rw [h]

/-- The unzip from the stem of a vertex of an edge that stops at a vertex. -/
theorem unzipFrom_of_leg {v : ℕ} {d : Diagram Unit} {a : End} {w : List Mark} {v' : ℕ} {l : Leg}
    (h : d.strandFrom (End.leg v 0) = some (a, w, End.leg v' l)) :
    unzipFrom v d = if l = 0 ∧ EdgeUnzippable v v' d then
      (splitWord w).map fun p => (1, edgeUnzipWith v v' p.fst p.snd d) else [(1, d)] := by
  unfold unzipFrom
  rw [h]

/-- The unzip from the stem of a vertex of an edge that stops at a cap. -/
theorem unzipFrom_of_cap {v : ℕ} {d : Diagram Unit} {a : End} {w : List Mark} {c : ℕ}
    (h : d.strandFrom (End.leg v 0) = some (a, w, End.cap c)) :
    unzipFrom v d = if DiscUnzippable v c d then
      (splitWord w).map fun p => (1, discUnzipWith v c p.fst p.snd d) else [(1, d)] := by
  unfold unzipFrom
  rw [h]

/-- The terms of the unzip from the stem of a vertex on the diagrams obtained from a diagram by
removing some arrows: the diagrams `U wi wo` for the distributions `(wi, wo)` of the marks of a
word `w` of the diagram, restricted, where `U` commutes with the removal of arrows. -/
theorem unzipFrom_restrict (v : ℕ) (d : Diagram Unit) :
    ∃ (w : List Mark) (U : List Mark → List Mark → Diagram Unit → Diagram Unit),
      (∀ x ∈ w, x ∈ d.marks) ∧
      ∀ (cs : List ℕ) (f : ℕ → ℕ) (cs' : List Unit),
        unzipFrom v (d.reword (Mark.restrict cs f) cs') =
          (splitWord (Mark.restrict cs f w)).map (fun p =>
            (1, U p.1 p.2 (d.reword (Mark.restrict cs f) cs'))) ∧
        ∀ wi wo, (U wi wo d).reword (Mark.restrict cs f) cs' =
          U (Mark.restrict cs f wi) (Mark.restrict cs f wo)
            (d.reword (Mark.restrict cs f) cs') := by
  have triv : (∀ (cs : List ℕ) (f : ℕ → ℕ) (cs' : List Unit),
      unzipFrom v (d.reword (Mark.restrict cs f) cs') =
        [(1, d.reword (Mark.restrict cs f) cs')]) →
      ∃ (w : List Mark) (U : List Mark → List Mark → Diagram Unit → Diagram Unit),
      (∀ x ∈ w, x ∈ d.marks) ∧
      ∀ (cs : List ℕ) (f : ℕ → ℕ) (cs' : List Unit),
        unzipFrom v (d.reword (Mark.restrict cs f) cs') =
          (splitWord (Mark.restrict cs f w)).map (fun p =>
            (1, U p.1 p.2 (d.reword (Mark.restrict cs f) cs'))) ∧
        ∀ wi wo, (U wi wo d).reword (Mark.restrict cs f) cs' =
          U (Mark.restrict cs f wi) (Mark.restrict cs f wo)
            (d.reword (Mark.restrict cs f) cs') := fun h =>
    ⟨[], fun _ _ X => X, fun x hx => absurd hx List.not_mem_nil,
      fun cs f cs' => ⟨h cs f cs', fun _ _ => rfl⟩⟩
  cases hs : d.strandFrom (End.leg v 0) with
  | none =>
    refine triv fun cs f cs' => unzipFrom_of_none ?_
    rw [strandFrom_reword, hs]
    rfl
  | some s =>
    obtain ⟨a, w, b⟩ := s
    have hs' : ∀ (cs : List ℕ) (f : ℕ → ℕ) (cs' : List Unit),
        (d.reword (Mark.restrict cs f) cs').strandFrom (End.leg v 0) =
          some (a, Mark.restrict cs f w, b) := by
      intro cs f cs'
      rw [strandFrom_reword, hs]
      rfl
    have hwm : ∀ x ∈ w, x ∈ d.marks := fun x hx =>
      mem_marks_of_mem_words (List.mem_append_left _
        (List.mem_map.2 ⟨_, List.mem_of_find?_eq_some hs, rfl⟩)) hx
    rcases b with k | (⟨v', l⟩ | c)
    · exact triv fun cs f cs' => unzipFrom_of_tangle (hs' cs f cs')
    · by_cases hu : l = 0 ∧ EdgeUnzippable v v' d
      · refine ⟨w, edgeUnzipWith v v', hwm, fun cs f cs' => ⟨?_, fun wi wo =>
          (edgeUnzipWith_reword _ cs' (Mark.restrict_append cs f) v v' wi wo d).symm⟩⟩
        rw [unzipFrom_of_leg (hs' cs f cs'), if_pos ⟨hu.1,
          (edgeUnzippable_reword _ cs' (Mark.wenCount_restrict cs f) v v' d).2 hu.2⟩]
      · refine triv fun cs f cs' => ?_
        rw [unzipFrom_of_leg (hs' cs f cs'), if_neg fun h => hu ⟨h.1,
          (edgeUnzippable_reword _ cs' (Mark.wenCount_restrict cs f) v v' d).1 h.2⟩]
    · by_cases hu : DiscUnzippable v c d
      · refine ⟨w, discUnzipWith v c, hwm, fun cs f cs' => ⟨?_, fun wi wo =>
          (discUnzipWith_reword _ cs' (Mark.restrict_append cs f) v c wi wo d).symm⟩⟩
        rw [unzipFrom_of_cap (hs' cs f cs'), if_pos
          ((discUnzippable_reword _ cs' v c d).2 hu)]
      · refine triv fun cs f cs' => ?_
        rw [unzipFrom_of_cap (hs' cs f cs'), if_neg fun h => hu
          ((discUnzippable_reword _ cs' v c d).1 h)]

end ArrowOp

namespace ArrowOp

/-- The unzip at the stem of a vertex where an edge starts. -/
theorem unzip_stem_of_some {v : ℕ} {d : Diagram Unit} {s : Strand}
    (h : d.strandFrom (End.leg v 0) = some s) : unzip (End.leg v 0) d = unzipFrom v d := by
  unfold unzip
  simp only [if_true]
  rw [h]

/-- The unzip at the stem of a vertex where an edge from another vertex stops. -/
theorem unzip_stem_of_none_leg {v : ℕ} {d : Diagram Unit} {v' : ℕ} {l' : Leg} {w : List Mark} {b : End}
    (h1 : d.strandFrom (End.leg v 0) = none)
    (h2 : d.strandInto (End.leg v 0) = some (End.leg v' l', w, b)) :
    unzip (End.leg v 0) d = if l' = 0 then unzipFrom v' d else [(1, d)] := by
  unfold unzip
  simp only [if_true]
  rw [h1, h2]

/-- The unzip at the stem of a vertex where an edge from a cap stops. -/
theorem unzip_stem_of_none_cap {v : ℕ} {d : Diagram Unit} {c : ℕ} {w : List Mark} {b : End}
    (h1 : d.strandFrom (End.leg v 0) = none)
    (h2 : d.strandInto (End.leg v 0) = some (End.cap c, w, b)) :
    unzip (End.leg v 0) d =
      if DiscUnzippable v c
          (((d.switch id (End.leg v 0)).switch id (End.leg v 1)).switch id (End.leg v 2)) then
        (unzipFrom v
          (((d.switch id (End.leg v 0)).switch id (End.leg v 1)).switch id (End.leg v 2))).map
          fun t => (t.1, (t.2.switch id (End.cap c)).switch id (End.cap d.caps))
      else [(1, d)] := by
  unfold unzip
  simp only [if_true]
  rw [h1, h2]

/-- The unzip at the stem of a vertex where an edge from a tangle end stops. -/
theorem unzip_stem_of_none_tangle {v : ℕ} {d : Diagram Unit} {k : ℕ} {w : List Mark} {b : End}
    (h1 : d.strandFrom (End.leg v 0) = none)
    (h2 : d.strandInto (End.leg v 0) = some (End.tangle k, w, b)) :
    unzip (End.leg v 0) d = [(1, d)] := by
  unfold unzip
  simp only [if_true]
  rw [h1, h2]

/-- The unzip at the stem of a vertex where no edge starts or stops. -/
theorem unzip_stem_of_none_none {v : ℕ} {d : Diagram Unit}
    (h1 : d.strandFrom (End.leg v 0) = none)
    (h2 : d.strandInto (End.leg v 0) = none) :
    unzip (End.leg v 0) d = [(1, d)] := by
  unfold unzip
  simp only [if_true]
  rw [h1, h2]

/-- The unzip at an end that is not the stem of a vertex. -/
theorem unzip_of_not_stem {ε : End} (h : ∀ v, ε ≠ End.leg v 0) (d : Diagram Unit) :
    unzip ε d = [(1, d)] := by
  rcases ε with k | (⟨v, l⟩ | c)
  · rfl
  · have hl : l ≠ 0 := fun e => h v (by rw [e]; rfl)
    show (if l = 0 then _ else [(1, d)]) = _
    rw [if_neg hl]
  · rfl

/-- The unzip is natural at every valid diagram. -/
theorem natural_unzip (ε : End) {d : Diagram Unit} (hd : d.Valid) : Natural (unzip ε) d := by
  have nomem : ∀ x ∈ ([] : List Mark), x ∈ d.marks := fun x hx => absurd hx List.not_mem_nil
  have triv : (∀ (cs : List ℕ) (f : ℕ → ℕ) (cs' : List Unit),
      unzip ε (d.reword (Mark.restrict cs f) cs') = [(1, d.reword (Mark.restrict cs f) cs')]) →
      Natural (unzip ε) d := fun h =>
    Or.inr ⟨[], [], fun _ => false, fun _ _ X => X, nomem, nomem, rfl, fun _ _ => rfl,
      fun cs f cs' _ => ⟨h cs f cs', fun _ _ => rfl⟩⟩
  have ofFrom : ∀ v' : ℕ, (∀ (cs : List ℕ) (f : ℕ → ℕ) (cs' : List Unit),
      unzip ε (d.reword (Mark.restrict cs f) cs') =
        unzipFrom v' (d.reword (Mark.restrict cs f) cs')) → Natural (unzip ε) d := by
    intro v' h
    obtain ⟨w, U, hw, hU⟩ := unzipFrom_restrict v' d
    refine Or.inr ⟨w, [], fun _ => false, U, hw, nomem, rfl, fun _ _ => rfl,
      fun cs f cs' _ => ⟨?_, (hU cs f cs').2⟩⟩
    rw [h cs f cs', (hU cs f cs').1]
    rfl
  by_cases hε : ∃ v, ε = End.leg v 0
  · obtain ⟨v, rfl⟩ := hε
    cases h1 : d.strandFrom (End.leg v 0) with
    | some s =>
      refine ofFrom v fun cs f cs' =>
        unzip_stem_of_some (s := (s.1, Mark.restrict cs f s.2.1, s.2.2)) ?_
      rw [strandFrom_reword, h1]
      rfl
    | none =>
      have h1' : ∀ (cs : List ℕ) (f : ℕ → ℕ) (cs' : List Unit),
          (d.reword (Mark.restrict cs f) cs').strandFrom (End.leg v 0) = none := by
        intro cs f cs'
        rw [strandFrom_reword, h1]
        rfl
      cases h2 : d.strandInto (End.leg v 0) with
      | none =>
        refine triv fun cs f cs' => unzip_stem_of_none_none (h1' cs f cs') ?_
        rw [strandInto_reword, h2]
        rfl
      | some s =>
        obtain ⟨a, w, b⟩ := s
        have h2' : ∀ (cs : List ℕ) (f : ℕ → ℕ) (cs' : List Unit),
            (d.reword (Mark.restrict cs f) cs').strandInto (End.leg v 0) =
              some (a, Mark.restrict cs f w, b) := by
          intro cs f cs'
          rw [strandInto_reword, h2]
          rfl
        rcases a with k | (⟨v', l'⟩ | c)
        · exact triv fun cs f cs' => unzip_stem_of_none_tangle (h1' cs f cs') (h2' cs f cs')
        · by_cases hl : l' = 0
          · refine ofFrom v' fun cs f cs' => ?_
            rw [unzip_stem_of_none_leg (h1' cs f cs') (h2' cs f cs'), if_pos hl]
          · refine triv fun cs f cs' => ?_
            rw [unzip_stem_of_none_leg (h1' cs f cs') (h2' cs f cs'), if_neg hl]
        · have hk1 : (d.switch id (End.leg v 0)).HasSkeleton := (hasSkeleton_switch _ _ _).2 hd.1
          have hk2 : ((d.switch id (End.leg v 0)).switch id (End.leg v 1)).HasSkeleton :=
            (hasSkeleton_switch _ _ _).2 hk1
          have hk3 : (((d.switch id (End.leg v 0)).switch id (End.leg v 1)).switch id
              (End.leg v 2)).HasSkeleton := (hasSkeleton_switch _ _ _).2 hk2
          have hsw : ∀ (cs : List ℕ) (f : ℕ → ℕ) (cs' : List Unit),
              ((((d.reword (Mark.restrict cs f) cs').switch id (End.leg v 0)).switch id
                (End.leg v 1)).switch id (End.leg v 2)) =
              (((d.switch id (End.leg v 0)).switch id (End.leg v 1)).switch id
                (End.leg v 2)).reword (Mark.restrict cs f) cs' := by
            intro cs f cs'
            rw [switch_reword hd.1 _ (Mark.restrict_reverse cs f),
              switch_reword hk1 _ (Mark.restrict_reverse cs f),
              switch_reword hk2 _ (Mark.restrict_reverse cs f)]
          by_cases hD : DiscUnzippable v c
              (((d.switch id (End.leg v 0)).switch id (End.leg v 1)).switch id (End.leg v 2))
          · obtain ⟨ho1, ho2, w₃, hw₃⟩ := id hD
            refine Or.inr ⟨w₃, [], fun _ => false, fun wi wo X =>
              ((discUnzipWith v c wi wo (((X.switch id (End.leg v 0)).switch id
                (End.leg v 1)).switch id (End.leg v 2))).switch id (End.cap c)).switch id
                (End.cap X.caps), ?_, nomem, rfl, fun _ _ => rfl,
              fun cs f cs' _ => ⟨?_, fun wi wo => ?_⟩⟩
            · intro x hx
              have hx3 : x ∈ (((d.switch id (End.leg v 0)).switch id (End.leg v 1)).switch id
                  (End.leg v 2)).marks :=
                mem_marks_of_mem_words (List.mem_append_left _
                  (List.mem_map.2 ⟨_, List.mem_of_find?_eq_some hw₃, rfl⟩)) hx
              exact mem_marks_of_mem_switch (mem_marks_of_mem_switch
                (mem_marks_of_mem_switch hx3))
            · have hw₃' : ((((d.switch id (End.leg v 0)).switch id (End.leg v 1)).switch id
                  (End.leg v 2)).reword (Mark.restrict cs f) cs').strandFrom (End.leg v 0) =
                  some (End.leg v 0, Mark.restrict cs f w₃, End.cap c) := by
                rw [strandFrom_reword, hw₃]
                rfl
              have hD' := (discUnzippable_reword (Mark.restrict cs f) cs' v c _).2 hD
              beta_reduce
              rw [unzip_stem_of_none_cap (h1' cs f cs') (h2' cs f cs'), hsw cs f cs',
                if_pos hD', unzipFrom_of_cap hw₃', if_pos hD', List.map_map]
              rfl
            · have hsk1 : (discUnzipWith v c wi wo (((d.switch id (End.leg v 0)).switch id
                  (End.leg v 1)).switch id (End.leg v 2))).HasSkeleton :=
                hasSkeleton_discUnzipWith hk3 ho1 ho2 hw₃ wi wo
              have hsk2 : ((discUnzipWith v c wi wo (((d.switch id (End.leg v 0)).switch id
                  (End.leg v 1)).switch id (End.leg v 2))).switch id (End.cap c)).HasSkeleton :=
                (hasSkeleton_switch _ _ _).2 hsk1
              show (((discUnzipWith v c wi wo (((d.switch id (End.leg v 0)).switch id
                  (End.leg v 1)).switch id (End.leg v 2))).switch id (End.cap c)).switch id
                  (End.cap d.caps)).reword (Mark.restrict cs f) cs' =
                ((discUnzipWith v c (Mark.restrict cs f wi) (Mark.restrict cs f wo)
                  ((((d.reword (Mark.restrict cs f) cs').switch id (End.leg v 0)).switch id
                  (End.leg v 1)).switch id (End.leg v 2))).switch id (End.cap c)).switch id
                  (End.cap d.caps)
              rw [hsw cs f cs', discUnzipWith_reword _ cs' (Mark.restrict_append cs f),
                switch_reword hsk1 _ (Mark.restrict_reverse cs f),
                switch_reword hsk2 _ (Mark.restrict_reverse cs f)]
          · refine triv fun cs f cs' => ?_
            rw [unzip_stem_of_none_cap (h1' cs f cs') (h2' cs f cs'), hsw cs f cs',
              if_neg fun h => hD ((discUnzippable_reword (Mark.restrict cs f) cs' v c _).1 h)]
  · exact triv fun cs f cs' => unzip_of_not_stem (fun v e => hε ⟨v, e⟩) _

/-- Every auxiliary operation is natural at every valid diagram. -/
theorem natural_aux (i : (End ⊕ End ⊕ End) ⊕ Unit) {d : Diagram Unit} (hd : d.Valid) :
    Natural (aux i) d := by
  rcases i with (ε | ε | ε) | u
  · exact natural_switch ε hd
  · exact natural_unzip ε hd
  · exact natural_delete ε hd
  · exact natural_wenjugate d

end ArrowOp

namespace ArrowSpace

variable (K : Type*) [Field K] (o : Bool)

/-- The coproduct commutes with every auxiliary operation: the orientation switch, the unzip,
the deletion of a long strand and wenjugation. -/
theorem splitLin_auxLin (i : (End ⊕ End ⊕ End) ⊕ Unit) (p : ℕ) (x : Diagram Unit →₀ K) :
    splitLin K o p (auxLin K i x) =
      TensorProduct.map (aux K o i) (aux K o i) (splitLin K o p x) :=
  splitLin_auxLin_of_natural K o i (fun _ hd => ArrowOp.natural_aux i hd) p x

end ArrowSpace

end WFoamB
