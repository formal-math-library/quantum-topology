import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.BraidValue
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.HorizontalLoop
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.BracketSeries

/-!
# Chords times commutators of chords as words with brackets

A product of chords times commutators of two chords from one strand is an alternating sum of
words with brackets, each commutator one bracket on its middle strand. The closure of a pure
braid reads such a sum circle by circle.

## Main definitions

* `Canon.FiniteType.tripodWord`: the words of chords below which stand such commutators.

## Main results

* `Canon.FiniteType.toChordAlgebra_chordWordProd_mul_tripods`.
* `Canon.FiniteType.glue_extendStrands_bracketSum`.
-/

noncomputable section

namespace Canon

/-- A product of differences, last factor first, is the alternating sum over the choices of a
term in each. -/
theorem prod_reverse_sub_eq_sum_sign {A : Type*} [Ring A] : ∀ {d : ℕ} (a b : Fin d → A),
    (List.ofFn fun i => a i - b i).reverse.prod = ∑ s, FiniteType.BracketWord.sign s •
      (List.ofFn fun i => if s i then b i else a i).reverse.prod
  | 0, a, b => by simp [FiniteType.BracketWord.sign]
  | d + 1, a, b => by
    rw [List.ofFn_succ, List.reverse_cons, List.prod_append, List.prod_singleton,
      prod_reverse_sub_eq_sum_sign (fun i => a i.succ) fun i => b i.succ,
      ← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
      ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hs : ∀ c,
        FiniteType.BracketWord.sign ((Fin.consEquiv fun _ : Fin (d + 1) => Bool) (c, s)) =
        (if c then -1 else 1) * FiniteType.BracketWord.sign s := fun c => by
      simp [FiniteType.BracketWord.sign, Fin.prod_univ_succ, Fin.consEquiv]
    rw [hs, hs]
    simp only [Fin.consEquiv_apply, List.ofFn_succ, List.reverse_cons, List.prod_append,
      List.prod_singleton, Fin.cons_zero, Fin.cons_succ, if_true, if_false, Bool.false_eq_true,
      one_mul, neg_mul, neg_smul, mul_sub, smul_mul_assoc]
    abel

namespace FiniteType

open StrandBlocks StrandLoop BracketWord ChordWord HorizontalChordAlgebra Gluing

variable {R : Type*} [CommRing R] {α : Type*} {m v : ℕ} (q r p : Fin v → Fin m)

/-- The bracket and the two ends of the commutator `b` on the strand `s`. -/
def tripodItem (b : Fin v) (s : Fin m) :
    List ((α ⊕ Fin v × Fin 2) ⊕ Fin v × (α ⊕ Fin v × Fin 2) × (α ⊕ Fin v × Fin 2)) :=
  if s = q b then [.inr (b, .inr (b, 1), .inr (b, 0))]
  else if s = r b then [.inl (.inr (b, 0))] else if s = p b then [.inl (.inr (b, 1))] else []

/-- The words of the chords of `u` below which stand the commutators. -/
def tripodWord (u : List (α × (Fin m × Fin m))) (c : (Skeleton.strands m).Component) :
    List ((α ⊕ Fin v × Fin 2) ⊕ Fin v × (α ⊕ Fin v × Fin 2) × (α ⊕ Fin v × Fin 2)) :=
  c.elim (fun e => e.elim0) fun s =>
    (List.finRange v).flatMap (fun b => tripodItem q r p b s) ++
      ((StrandLoop.ends u s).reverse.map fun a => .inl (.inl a))

/-- The chords of the commutators in a choice of their orders. -/
def tripodChords (t : Fin v → Bool) (b : Fin v) :
    List ((α ⊕ Fin v × Fin 2) × (Fin m × Fin m)) :=
  if t b then [(.inr (b, 1), (q b, p b)), (.inr (b, 0), (q b, r b))]
  else [(.inr (b, 0), (q b, r b)), (.inr (b, 1), (q b, p b))]

/-- The ends of a word written from blocks, last block first. -/
theorem reverse_ends_flatMap_reverse {ι β : Type*} (f : ι → List (β × (Fin m × Fin m)))
    (s : Fin m) : ∀ l : List ι, (StrandLoop.ends (l.reverse.flatMap f) s).reverse =
      l.flatMap fun b => (StrandLoop.ends (f b) s).reverse
  | [] => rfl
  | b :: l => by
    simp [List.flatMap_cons, StrandLoop.ends_append, reverse_ends_flatMap_reverse f s l]

variable (hqr : ∀ b, q b ≠ r b) (hqp : ∀ b, q b ≠ p b) (hrp : ∀ b, r b ≠ p b)
include hqr hqp hrp

/-- The ends of the two chords of one commutator on a strand. -/
theorem reverse_ends_tripodChords (t : Fin v → Bool) (b : Fin v) (s : Fin m) :
    (StrandLoop.ends (tripodChords (α := α) q r p t b) s).reverse =
      expand t (tripodItem q r p b s) := by
  have h1 := hqr b
  have h2 := hqp b
  have h3 := hrp b
  unfold tripodChords tripodItem
  cases hb : t b
  all_goals
    rcases eq_or_ne s (q b) with rfl | hq
    · simp [StrandLoop.ends, expand, *]
    rcases eq_or_ne s (r b) with rfl | hr
    · simp [StrandLoop.ends, expand, *, Ne.symm h3]
    rcases eq_or_ne s (p b) with rfl | hp
    · simp [StrandLoop.ends, expand, *, Ne.symm h3]
    simp [StrandLoop.ends, expand, *, Ne.symm hq, Ne.symm hr, Ne.symm hp]

/-- A product of chords times commutators of two chords from one strand is the alternating sum
of the words with brackets. -/
theorem toChordAlgebra_chordWordProd_mul_tripods [DecidableEq α] [Fintype α]
    (u : List (α × (Fin m × Fin m))) (hu : (u.map Prod.fst).Nodup)
    (hcover : ∀ a, a ∈ u.map Prod.fst) (hd : ∀ x ∈ u, x.2.1 ≠ x.2.2) {D : ℕ}
    (hD : Fintype.card (α ⊕ Fin v × Fin 2) = D) :
    toChordAlgebra (chordWordProd R (u.map Prod.snd) *
        (List.ofFn fun b => (chord (q b) (r b) * chord (q b) (p b) -
          chord (q b) (p b) * chord (q b) (r b) : HorizontalChordAlgebra R m)).reverse.prod) =
      DirectSum.lof R ℕ _ D (bracketSum R D (tripodWord q r p u)) := by
  rw [prod_reverse_sub_eq_sum_sign, Finset.mul_sum, map_sum, bracketSum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [mul_smul_comm, map_zsmul, map_zsmul]
  refine congrArg _ ?_
  set w : List ((α ⊕ Fin v × Fin 2) × (Fin m × Fin m)) :=
    u.map (Prod.map Sum.inl id) ++ (List.finRange v).reverse.flatMap (tripodChords q r p t)
    with hw
  have hprod : chordWordProd R (w.map Prod.snd) = chordWordProd R (u.map Prod.snd) *
      (List.ofFn fun b => if t b then (chord (q b) (p b) * chord (q b) (r b) :
        HorizontalChordAlgebra R m) else chord (q b) (r b) * chord (q b) (p b)).reverse.prod := by
    rw [hw, List.map_append, chordWordProd_append, List.map_map, List.ofFn_eq_map,
      ← List.map_reverse]
    refine congrArg₂ (· * ·) rfl ?_
    induction (List.finRange v).reverse with
    | nil => simp [chordWordProd]
    | cons b l ih =>
      rw [List.flatMap_cons, List.map_append, chordWordProd_append, ih, List.map_cons,
        List.prod_cons]
      refine congrArg (· * _) ?_
      unfold tripodChords chordWordProd
      cases t b <;> simp
  have hsurj : ∀ a, a ∈ w.map Prod.fst := by
    rintro (a | ⟨b, j⟩)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (hcover a)
      exact List.mem_map.2 ⟨Prod.map Sum.inl id x,
        List.mem_append_left _ (List.mem_map_of_mem hx), rfl⟩
    · rw [hw, List.map_append, List.mem_append, List.map_flatMap, List.mem_flatMap]
      refine .inr ⟨b, by simp, ?_⟩
      unfold tripodChords
      fin_cases j <;> cases t b <;> simp
  have hlen : (w.map Prod.fst).length = Fintype.card (α ⊕ Fin v × Fin 2) := by
    have hu' : u.length = Fintype.card α := by
      rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup hu,
        Finset.eq_univ_of_forall fun a => List.mem_toFinset.2 (hcover a), Finset.card_univ]
    have hb : ∀ b, (tripodChords (α := α) q r p t b).length = 2 := fun b => by
      unfold tripodChords
      cases t b <;> rfl
    simp [hw, hu', List.length_flatMap, hb]
  have hnd : (w.map Prod.fst).Nodup := by
    rw [← List.dedup_eq_self]
    refine (List.dedup_sublist _).eq_of_length ?_
    rw [← List.card_toFinset, Finset.eq_univ_of_forall fun a => List.mem_toFinset.2 (hsurj a),
      Finset.card_univ, hlen]
  have hne : ∀ x ∈ w, x.2.1 ≠ x.2.2 := by
    intro x hx
    rw [hw, List.mem_append, List.mem_map, List.mem_flatMap] at hx
    rcases hx with ⟨y, hy, rfl⟩ | ⟨b, -, hb⟩
    · exact hd y hy
    · unfold tripodChords at hb
      split_ifs at hb <;> simp at hb <;> rcases hb with rfl | rfl <;>
        first | exact hqr b | exact hqp b
  rw [← hprod, ChordSum.toChordAlgebra_chordWordProd w Finset.univ hnd
    (fun a => ⟨fun _ => hsurj a, fun _ => Finset.mem_univ a⟩) hne]
  have hlof : ∀ k, k = D → ∀ f : (Skeleton.strands m).Component → List (α ⊕ Fin v × Fin 2),
      DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) k (classOf R k f) =
        DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) D (classOf R D f) := by
    rintro k rfl f; rfl
  refine (congrArg _ (classOf_congr (Equiv.subtypeUnivEquiv Finset.mem_univ)
    fun c => .of_eq ?_)).trans (hlof _ (by rw [Finset.card_univ, hD]) _)
  rw [show (⇑(Equiv.subtypeUnivEquiv (α := α ⊕ Fin v × Fin 2) Finset.mem_univ)) = Subtype.val
    from rfl, map_subtype_subList]
  simp only [Finset.mem_univ, decide_true, List.filter_true]
  rcases c with c | s
  · exact c.elim0
  have hu' : (StrandLoop.ends (u.map (Prod.map (Sum.inl (β := Fin v × Fin 2)) id)) s) =
      (StrandLoop.ends u s).map .inl := by
    simp [StrandLoop.ends, List.filter_map, Function.comp_def]
  have hinl : ∀ l : List α, expand t (l.map fun a =>
      (Sum.inl (Sum.inl a) : (α ⊕ Fin v × Fin 2) ⊕ Fin v × (α ⊕ Fin v × Fin 2) ×
        (α ⊕ Fin v × Fin 2))) = l.map .inl := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => simp [expand, ih]
  simp only [strandsWord, Sum.elim_inr, tripodWord, hw, StrandLoop.ends_append,
    List.reverse_append, expand_append, expand_flatMap, hinl, hu', ← List.map_reverse,
    reverse_ends_flatMap_reverse, reverse_ends_tripodChords q r p hqr hqp hrp]

omit hqr hqp hrp

/-- A family moved to the braided strands is empty on the returning ones. -/
theorem extendWord_natAdd_castAdd {γ : Type*} (f : (Skeleton.strands m).Component → List γ)
    (i : Fin m) : extendWord (Fin.natAddEmb m) f
        (Sum.inr (Fin.castAdd m i) : Fin 0 ⊕ Fin (m + m)) = [] := by
  unfold extendWord
  simp only [Sum.elim_inr]
  rw [Function.extend_apply']
  rintro ⟨j, hj⟩
  have := congrArg Fin.val hj
  simp at this
  omega

/-- A family moved to the braided strands, read on them. -/
theorem extendWord_natAdd_addNat {γ : Type*} (f : (Skeleton.strands m).Component → List γ)
    (i : Fin m) : extendWord (Fin.natAddEmb m) f (Sum.inr (i.addNat m) : Fin 0 ⊕ Fin (m + m)) =
      f (Sum.inr i : Fin 0 ⊕ Fin m) := by
  unfold extendWord
  simp only [Sum.elim_inr]
  rw [show i.addNat m = Fin.natAddEmb m i from Fin.ext (Nat.add_comm _ _)]
  exact (Fin.natAddEmb m : Fin m ↪ Fin (m + m)).injective.extend_apply _ _ _

/-- The closure of a pure braid reads a sum of words with brackets circle by circle. -/
theorem glue_extendStrands_bracketSum {β : Type*} [DecidableEq β] [Fintype β] [DecidableEq α]
    [Fintype α] {k d : ℕ} {x : Fin k → Fin m} (hp : IsGluing (CupTree.closureGluing 1 x))
    (L : (Skeleton.strands m).Component → List (α ⊕ β × α × α)) :
    FramedChordSpace.glue hp (FramedChordSpace.extendStrands (Fin.natAddEmb m)
        (bracketSum R d L)) =
      bracketSum R d (Sum.elim (fun c => L (.inr (x c))) fun c => c.elim0) := by
  rw [bracketSum, bracketSum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_zsmul, map_zsmul]
  refine congrArg _ ?_
  set f : (Skeleton.strands m).Component → List α := fun c => expand t (L c)
  set g : (Skeleton.circles k).Component → List α := fun c =>
    expand t ((Sum.elim (fun c => L (.inr (x c))) fun c => c.elim0) c)
  have hcnt : ∀ a, ∑ c, (g c).count a = ∑ c, (f c).count a := fun a => by
    have h := hp.sum_pieces fun s => (extendWord (Fin.natAddEmb m) f (.inr s)).count a
    simp only [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add]
    refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) (h.trans ?_)
    · simp [CupTree.closureGluing, Function.minimalPeriod_id, g, f, CupTree.leftStrand,
        CupTree.rightStrand, extendWord_natAdd_castAdd, extendWord_natAdd_addNat]
    · rw [Fin.sum_univ_add]
      have hnat : ∀ i : Fin m, Fin.natAdd m i = i.addNat m := fun i =>
        Fin.ext (Nat.add_comm _ _)
      simp only [hnat, extendWord_natAdd_castAdd, extendWord_natAdd_addNat, List.count_nil,
          Finset.sum_const_zero, zero_add, f]
  by_cases hw : Fintype.card α = d ∧ ∀ a, ∑ c, (f c).count a = 2
  · let e := Fintype.equivFinOfCardEq hw.1
    let w : ChordWord (Skeleton.strands m) (Fin d) := ⟨fun c => (f c).map e, fun a => by
      rw [← e.apply_symm_apply a, Finset.sum_congr rfl fun c _ =>
        List.count_map_of_injective _ _ e.injective _, hw.2]⟩
    rw [classOf_congr e (w' := w.word) (fun c => .of_eq rfl), classOf_word_fin,
      FramedChordSpace.extendStrands_ofDiagram, ChordDiagram.extendStrands_mk,
      FramedChordSpace.glue_ofDiagram_mk, glueClass, classOf_congr e fun c => .of_eq ?_]
    · rw [show glueSign (CupTree.closureGluing 1 x) _ = 1 from ?_, one_smul]
      refine Finset.prod_eq_one fun c _ => ?_
      simp [CupTree.closureGluing, Function.minimalPeriod_id, CupTree.leftStrand,
        CupTree.rightStrand, ChordWord.extendStrands, extendWord_natAdd_castAdd]
    rcases c with c | c
    · simp [glueWord, piece, CupTree.closureGluing, Function.minimalPeriod_id,
        CupTree.leftStrand, CupTree.rightStrand, w, f, g, ChordWord.extendStrands,
            extendWord_natAdd_castAdd, extendWord_natAdd_addNat]
    · exact c.elim0
  · rw [classOf, dif_neg hw, classOf, dif_neg fun h => hw ⟨h.1, fun a => (hcnt a).symm.trans
      (h.2 a)⟩]
    simp

end FiniteType

end Canon
