import Canon.Lemmas.WFoam.Eval.Restrict
import Canon.Lemmas.WFoam.Symbol.AltSum

/-!
# Leading terms of the evaluation

The value of a foam diagram with some of its crossings removed is the product of all the boxes,
the series at the removed crossings replaced by `1`. The alternating sum over the kept crossings
is therefore the product with `X.crossing s - 1` at every crossing: its terms of degree below the
number `n` of crossings vanish, and the term of degree `n` is the arrow diagram with an arrow for
every crossing, as soon as the boxes have leading term `1` and a positive crossing the linear
term `a`, the arrow from the upper to the lower strand.

## Main results

* `WFoamB.ArrowSpace.value_kept`, `WFoamB.ArrowSpace.altSum_value_eq_boxEval`.
* `WFoamB.ArrowSpace.altSum_value_of_lt`, `WFoamB.ArrowSpace.altSum_value_top`.
-/

namespace WFoamB

open Diagram

namespace ArrowSpace

open ArrowAlgebra

variable {K : Type*} [Field K] (o : Bool)

/-- The value of a diagram with the crossings in `S` only is the product of all its boxes, those
at the other crossings having the series `1`. -/
theorem value_kept (X : BoxValues K) {d : Diagram Bool} (hd : d.Valid) (S : Finset ℕ) :
    value K o X (d.kept S) = boxEval K o
      (Sum.elim (fun c => if c.1 ∈ S then X.two d (Sum.inl c) else 1) fun v => X.two d (Sum.inr v))
      (X.one d) d.slotAt d := by
  have h : d.kept S =
      removeChords ((List.range d.chords.length).filter fun c => decide (c ∉ S)) d := by
    rw [removeChords_eq_kept hd]
    exact kept_congr hd fun k hk => by simp [hk]
  rw [h, value_removeChords K o X hd]
  congr 1
  funext i
  rcases i with c | v
  · by_cases hc : c.1 ∈ S <;> simp [hc]
  · rfl

/-- The value is additive in the series of every box with two slots. -/
theorem boxEval_update_sub {ι₂ ι₁ : Type} [Fintype ι₂] [Fintype ι₁] [DecidableEq ι₂]
    (Y : ι₂ → Series K 2) (Y₁ : ι₁ → Series K 1) {σ : Type} (ψ : Site → List (BoxSlot ι₂ ι₁))
    (d : Diagram σ) (i : ι₂) (a b : Series K 2) :
    boxEval K o (Function.update Y i (a - b)) Y₁ ψ d =
      boxEval K o (Function.update Y i a) Y₁ ψ d -
        boxEval K o (Function.update Y i b) Y₁ ψ d := by
  classical
  have key : ∀ {N : ℕ} (e : BoxSlot ι₂ ι₁ ↪ Fin N), ∃ R : Series K N, ∀ x : Series K 2,
      boxProd e (Function.update Y i x) Y₁ = placeSeries K (fun j => e (Sum.inl (i, j)))
        (fun _ _ h => (Prod.mk.inj (Sum.inl.inj (e.injective h))).2) x * R := by
    intro N e
    refine ⟨(Finset.univ.erase (Sum.inl i)).noncommProd (boxTerm e Y Y₁)
      fun _ _ _ _ hab => commute_boxTerm e Y Y₁ hab, fun x => ?_⟩
    refine (Finset.mul_noncommProd_erase _ (Finset.mem_univ (Sum.inl i)) _
      fun _ _ _ _ hab => commute_boxTerm e _ Y₁ hab).symm.trans ?_
    refine congrArg₂ (· * ·) (by simp [boxTerm]) (Finset.noncommProd_congr rfl (fun c hc => ?_) _)
    rcases c with c | c
    · simp [boxTerm, Function.update_of_ne (fun h => (Finset.mem_erase.1 hc).1
        (congrArg Sum.inl h))]
    · rfl
  unfold boxEval
  obtain ⟨R, hR⟩ := key (Fintype.equivFin (BoxSlot ι₂ ι₁)).toEmbedding
  funext m
  simp only [hR, map_sub, sub_mul, fillSeries, Pi.sub_apply]

/-- The alternating sum of the values is the product with `X.crossing s - 1` at every
crossing. -/
theorem altSum_value_eq_boxEval (X : BoxValues K) {d : Diagram Bool} (hd : d.Valid) :
    altSum K (fun S => value K o X (d.kept S)) (Finset.range d.chords.length) =
      boxEval K o (Sum.elim (fun c => X.crossing d.chords[c.1] - 1) fun v => X.two d (Sum.inr v))
        (X.one d) d.slotAt d := by
  classical
  have key : ∀ U ⊆ Finset.range d.chords.length,
      ∀ Y : Fin d.chords.length ⊕ Fin d.vertices.length → Series K 2,
      altSum K (fun S => boxEval K o (Sum.elim (fun c => if c.1 ∈ U then
          (if c.1 ∈ S then X.crossing d.chords[c.1] else 1) else Y (Sum.inl c))
          fun v => Y (Sum.inr v)) (X.one d) d.slotAt d) U =
        boxEval K o (Sum.elim (fun c => if c.1 ∈ U then X.crossing d.chords[c.1] - 1
          else Y (Sum.inl c)) fun v => Y (Sum.inr v)) (X.one d) d.slotAt d := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _ Y
      simp
    | insert c U hc ih =>
      intro hU Y
      have hn : c < d.chords.length :=
        Finset.mem_range.1 (hU (Finset.mem_insert_self c U))
      have ih' := ih ((Finset.subset_insert c U).trans hU)
      let i : Fin d.chords.length ⊕ Fin d.vertices.length := Sum.inl ⟨c, hn⟩
      set Z := Sum.elim (fun c => if c.1 ∈ U then X.crossing d.chords[c.1] - 1 else Y (Sum.inl c))
        fun v => Y (Sum.inr v)
      have hx : ∀ x : Series K 2, Sum.elim (fun e => if e.1 ∈ U then
          X.crossing d.chords[e.1] - 1 else Function.update Y i x (Sum.inl e))
          (fun v => Function.update Y i x (Sum.inr v)) = Function.update Z i x := by
        intro x
        funext e
        rcases e with e | e
        · by_cases he : e = ⟨c, hn⟩
          · subst he
            simp [i, Z, hc]
          · simp [i, Z, he]
        · simp [i, Z]
      have hd' : Sum.elim (fun e => if e.1 ∈ insert c U then X.crossing d.chords[e.1] - 1
          else Y (Sum.inl e)) (fun v => Y (Sum.inr v)) =
            Function.update Z i (X.crossing d.chords[c] - 1) := by
        funext e
        rcases e with e | e
        · by_cases he : e = ⟨c, hn⟩
          · subst he
            simp [i]
          · simp [i, Z, he, Fin.val_ne_of_ne he]
        · simp [i, Z]
      rw [altSum_insert K _ hc, hd', boxEval_update_sub]
      refine congrArg₂ (· - ·) ?_ ?_
      · refine (altSum_congr fun S hS => ?_).trans
          ((ih' (Function.update Y i (X.crossing d.chords[c]))).trans (by rw [hx]))
        congr 1
        funext e
        rcases e with e | e
        · by_cases he : e = ⟨c, hn⟩
          · subst he
            simp [i, hc]
          · simp [i, he, Fin.val_ne_of_ne he]
        · simp [i]
      · refine (altSum_congr fun S hS => ?_).trans
          ((ih' (Function.update Y i 1)).trans (by rw [hx]))
        congr 1
        funext e
        rcases e with e | e
        · by_cases he : e = ⟨c, hn⟩
          · subst he
            simp [i, hc, show c ∉ S from fun h => hc (hS h)]
          · simp [i, he, Fin.val_ne_of_ne he]
        · simp [i]
  refine Eq.trans (altSum_congr fun S _ => ?_) ((key _ subset_rfl (X.two d)).trans ?_)
  · rw [value_kept o X hd S]
    congr 1
    funext i
    rcases i with c | v <;> simp [BoxValues.two]
  · congr 1
    funext e
    rcases e with e | e <;> simp

/-- The arrow from the first to the second of two strands, by its words. -/
theorem arrow_zero_one_val :
    (StrandDiagram.arrow (0 : Fin 2) 1).1 = ![[Sum.inl 0], [Sum.inr 0]] := by
  decide

/-- Arrows drawn on pairwise different strands, stacked in the order of the list. -/
theorem prod_reword_arrow {N n : ℕ} (s : Fin n × Fin 2 ↪ Fin N) {l : List (Fin n)}
    (hl : l.Nodup) :
    let D := (l.map fun c => (StrandDiagram.arrow (0 : Fin 2) 1).reword
      (collect fun j => s (c, j))).prod
    D.degree = l.length ∧
      (∀ c ∈ l, D.1 (s (c, 0)) = [Sum.inl (l.idxOf c)] ∧ D.1 (s (c, 1)) = [Sum.inr (l.idxOf c)]) ∧
        ∀ q, (∀ c ∈ l, ∀ j, s (c, j) ≠ q) → D.1 q = [] := by
  induction l with
  | nil =>
    exact ⟨StrandDiagram.degree_empty N, fun c hc => absurd hc List.not_mem_nil, fun q _ => rfl⟩
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.1 hl
    obtain ⟨ih1, ih2, ih3⟩ := ih hl'
    set E := (l.map fun c => (StrandDiagram.arrow (0 : Fin 2) 1).reword
      (collect fun j => s (c, j))).prod
    set A := (StrandDiagram.arrow (0 : Fin 2) 1).reword (collect fun j => s (a, j)) with hA
    have hf : Function.Injective fun j => s (a, j) := fun _ _ h =>
      (Prod.mk.inj (s.injective h)).2
    have hd : A.degree = 1 := by
      rw [hA, StrandDiagram.degree_reword (isRewiring_collect _)]
      rfl
    have hs : ∀ j, A.1 (s (a, j)) = ![[Sum.inl 0], [Sum.inr 0]] j := by
      intro j
      rw [hA, StrandDiagram.reword_val (isRewiring_collect _)]
      change (collect (fun j => s (a, j)) (s (a, j))).flatMap _ = _
      rw [collect_apply hf j, List.flatMap_singleton, arrow_zero_one_val]
    have ho : ∀ q, (∀ j, s (a, j) ≠ q) → A.1 q = [] := by
      intro q hq
      rw [hA, StrandDiagram.reword_val (isRewiring_collect _)]
      change (collect (fun j => s (a, j)) q).flatMap _ = _
      rw [collect_of_notMem hq]
      rfl
    simp only [List.map_cons, List.prod_cons]
    change (StrandDiagram.stack A E).degree = _ ∧ (∀ c ∈ a :: l, (StrandDiagram.stack A E).1 _ = _ ∧
      (StrandDiagram.stack A E).1 _ = _) ∧ ∀ q, _ → (StrandDiagram.stack A E).1 q = _
    rw [StrandDiagram.degree_stack, hd, ih1, StrandDiagram.stack_val, hd]
    refine ⟨by rw [List.length_cons, Nat.add_comm], fun c hc => ?_, fun q hq => ?_⟩
    · rcases List.mem_cons.1 hc with rfl | hc
      · have hz : ∀ j, E.1 (s (c, j)) = [] := fun j => ih3 _ fun b hb i h =>
          ha ((Prod.mk.inj (s.injective h)).1 ▸ hb)
        simp [hs, hz]
      · have hca : c ≠ a := fun h => ha (h ▸ hc)
        have hz : ∀ j, A.1 (s (c, j)) = [] := fun j => ho _ fun i h =>
          hca (Prod.mk.inj (s.injective h)).1.symm
        rw [List.idxOf_cons_ne _ hca.symm]
        simp [hz, (ih2 c hc).1, (ih2 c hc).2]
    · simp [ho q (hq a (List.mem_cons_self ..)), ih3 q fun c hc => hq c (List.mem_cons_of_mem a hc)]

/-- The term in the lowest possible degree of a product is the product of those terms. -/
theorem component_add_mul {N i j : ℕ} {x y : Series K N}
    (hx : x ∈ GradedCompletion.degreeGE (degreePart K N) i)
    (hy : y ∈ GradedCompletion.degreeGE (degreePart K N) j) :
    GradedCompletion.component (degreePart K N) (i + j) (x * y) =
      GradedCompletion.component (degreePart K N) i x *
        GradedCompletion.component (degreePart K N) j y := by
  rw [GradedCompletion.component_mul]
  refine Finset.sum_eq_single (i, j) (fun p hp hne => ?_) fun h =>
    absurd (Finset.mem_antidiagonal.2 (rfl : i + j = i + j)) h
  rw [Finset.mem_antidiagonal] at hp
  by_cases h : p.1 < i
  · rw [GradedCompletion.mem_degreeGE.1 hx _ h, zero_mul]
  · have h2 : p.2 < j := by
      rcases lt_trichotomy p.2 j with h2 | h2 | h2
      · exact h2
      · exact absurd (Prod.ext (by omega) h2) hne
      · omega
    rw [GradedCompletion.mem_degreeGE.1 hy _ h2, mul_zero]

/-- The terms of a box with two slots. -/
theorem component_boxTerm_inl {ι₂ ι₁ : Type} {N : ℕ} (e : BoxSlot ι₂ ι₁ ↪ Fin N)
    (Y : ι₂ → Series K 2) (Y₁ : ι₁ → Series K 1) (i : ι₂) (d : ℕ) :
    GradedCompletion.component (degreePart K N) d (boxTerm e Y Y₁ (Sum.inl i)) =
      placeHom K (fun j => e (Sum.inl (i, j)))
        (fun _ _ h => (Prod.mk.inj (Sum.inl.inj (e.injective h))).2)
        (GradedCompletion.component (degreePart K 2) d (Y i)) :=
  component_placeSeries _ _ d (Y i)

/-- The terms of a box with one slot. -/
theorem component_boxTerm_inr {ι₂ ι₁ : Type} {N : ℕ} (e : BoxSlot ι₂ ι₁ ↪ Fin N)
    (Y : ι₂ → Series K 2) (Y₁ : ι₁ → Series K 1) (i : ι₁) (d : ℕ) :
    GradedCompletion.component (degreePart K N) d (boxTerm e Y Y₁ (Sum.inr i)) =
      placeHom K (fun _ => e (Sum.inr i)) (fun _ _ _ => Subsingleton.elim _ _)
        (GradedCompletion.component (degreePart K 1) d (Y₁ i)) :=
  component_placeSeries _ _ d (Y₁ i)

section Boxes

variable {n : ℕ} {ν ι₁ : Type} [Fintype ν] [Fintype ι₁] {N : ℕ}

/-- A product of boxes, `n` of which have no term of degree `0`, starts in degree `n`. -/
theorem boxProd_mem_degreeGE (e : BoxSlot (Fin n ⊕ ν) ι₁ ↪ Fin N)
    (Y : Fin n ⊕ ν → Series K 2) (Y₁ : ι₁ → Series K 1)
    (h : ∀ c, GradedCompletion.component (degreePart K 2) 0 (Y (Sum.inl c)) = 0) :
    boxProd e Y Y₁ ∈ GradedCompletion.degreeGE (degreePart K N) n := by
  classical
  let w : (Fin n ⊕ ν) ⊕ ι₁ → ℕ := Sum.elim (Sum.elim (fun _ => 1) fun _ => 0) fun _ => 0
  have key : ∀ (s : Finset ((Fin n ⊕ ν) ⊕ ι₁)) comm,
      s.noncommProd (boxTerm e Y Y₁) comm ∈
        GradedCompletion.degreeGE (degreePart K N) (∑ a ∈ s, w a) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      rw [Finset.sum_empty, GradedCompletion.degreeGE_zero]
      trivial
    | insert a s ha ih =>
      intro comm
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha, Finset.sum_insert ha]
      refine GradedCompletion.mul_mem_degreeGE ?_ (ih _)
      rcases a with (c | v) | k
      · refine GradedCompletion.mem_degreeGE.2 fun d hd => ?_
        obtain rfl : d = 0 := by simpa [w] using hd
        rw [component_boxTerm_inl, h, map_zero]
      · simp [w]
      · simp [w]
  have hn : ∑ a, w a = n := by simp [w, Fintype.sum_sum_type]
  have h' := key Finset.univ fun _ _ _ _ hab => commute_boxTerm e Y Y₁ hab
  rw [hn] at h'
  exact h'

/-- The term of degree `n` of a product of boxes, `n` of which start with an arrow and the others
with `1`. -/
theorem component_boxProd (e : BoxSlot (Fin n ⊕ ν) ι₁ ↪ Fin N) (Y : Fin n ⊕ ν → Series K 2)
    (Y₁ : ι₁ → Series K 1)
    (h0 : ∀ c, GradedCompletion.component (degreePart K 2) 0 (Y (Sum.inl c)) = 0)
    (h1 : ∀ c, GradedCompletion.component (degreePart K 2) 1 (Y (Sum.inl c)) =
      ArrowAlgebra.of K (StrandDiagram.arrow 0 1))
    (hv : ∀ v, GradedCompletion.component (degreePart K 2) 0 (Y (Sum.inr v)) = 1)
    (hk : ∀ k, GradedCompletion.component (degreePart K 1) 0 (Y₁ k) = 1) :
    ∃ l : List (Fin n), l.Nodup ∧ (∀ c, c ∈ l) ∧
      GradedCompletion.component (degreePart K N) n (boxProd e Y Y₁) =
        ArrowAlgebra.of K (l.map fun c => (StrandDiagram.arrow (0 : Fin 2) 1).reword
          (collect fun j => e (Sum.inl (Sum.inl c, j)))).prod := by
  classical
  have key : ∀ (s : Finset ((Fin n ⊕ ν) ⊕ ι₁)) comm,
      ∃ l : List (Fin n), l.Nodup ∧ (∀ c, c ∈ l ↔ Sum.inl (Sum.inl c) ∈ s) ∧
        s.noncommProd (boxTerm e Y Y₁) comm ∈
          GradedCompletion.degreeGE (degreePart K N) l.length ∧
        GradedCompletion.component (degreePart K N) l.length
          (s.noncommProd (boxTerm e Y Y₁) comm) =
            ArrowAlgebra.of K (l.map fun c => (StrandDiagram.arrow (0 : Fin 2) 1).reword
              (collect fun j => e (Sum.inl (Sum.inl c, j)))).prod := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨[], List.nodup_nil, fun c => by simp, ?_, ?_⟩
      · rw [List.length_nil, GradedCompletion.degreeGE_zero]
        trivial
      · rw [List.length_nil, Finset.noncommProd_empty, GradedCompletion.component_zero_one]
        change (1 : ArrowAlgebra K N) = ArrowAlgebra.of K 1
        rw [ArrowAlgebra.of, ← MonoidAlgebra.one_def, map_one]
    | insert a s ha ih =>
      intro comm
      rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha]
      obtain ⟨l, hnd, hmem, hge, hcomp⟩ := ih (comm.mono fun _ => Finset.mem_insert_of_mem)
      have top : boxTerm e Y Y₁ a ∈ GradedCompletion.degreeGE (degreePart K N) 0 := by
        rw [GradedCompletion.degreeGE_zero]
        trivial
      rcases a with (c | v) | k
      · have hc : boxTerm e Y Y₁ (Sum.inl (Sum.inl c)) ∈
            GradedCompletion.degreeGE (degreePart K N) 1 :=
          GradedCompletion.mem_degreeGE.2 fun d hd => by
            obtain rfl : d = 0 := by omega
            rw [component_boxTerm_inl, h0, map_zero]
        refine ⟨c :: l, List.nodup_cons.2 ⟨fun h => ha ((hmem c).1 h), hnd⟩,
          fun b => by simp [hmem], ?_, ?_⟩
        · rw [List.length_cons, Nat.add_comm]
          exact GradedCompletion.mul_mem_degreeGE hc hge
        · rw [List.length_cons, Nat.add_comm, component_add_mul hc hge, hcomp, List.map_cons,
            List.prod_cons, ArrowAlgebra.of_mul]
          refine congrArg (· * _) ?_
          rw [component_boxTerm_inl, h1]
          exact placeHom_of _ _ _
      · refine ⟨l, hnd, fun b => by simp [hmem], ?_, ?_⟩
        · simpa using GradedCompletion.mul_mem_degreeGE top hge
        · have h2 := component_add_mul top hge
          rw [Nat.zero_add] at h2
          rw [h2, hcomp]
          refine (congrArg (· * _) ?_).trans (one_mul _)
          rw [component_boxTerm_inl, hv, map_one]
      · refine ⟨l, hnd, fun b => by simp [hmem], ?_, ?_⟩
        · simpa using GradedCompletion.mul_mem_degreeGE top hge
        · have h2 := component_add_mul top hge
          rw [Nat.zero_add] at h2
          rw [h2, hcomp]
          refine (congrArg (· * _) ?_).trans (one_mul _)
          rw [component_boxTerm_inr, hk, map_one]
  obtain ⟨l, hnd, hmem, -, hcomp⟩ := key Finset.univ fun _ _ _ _ hab => commute_boxTerm e Y Y₁ hab
  have hall : ∀ c, c ∈ l := fun c => (hmem c).2 (Finset.mem_univ _)
  have hlen : l.length = n := by
    rw [← List.toFinset_card_of_nodup hnd, Finset.eq_univ_of_forall fun c => List.mem_toFinset.2
      (hall c), Finset.card_univ, Fintype.card_fin]
  exact ⟨l, hnd, hall, (congrArg (fun m => GradedCompletion.component (degreePart K N) m
    (boxProd e Y Y₁)) hlen).symm.trans hcomp⟩

end Boxes

/-- The alternating sum of the values vanishes in the degrees below the number of crossings. -/
theorem altSum_value_of_lt (X : BoxValues K) {d : Diagram Bool} (hd : d.Valid)
    (h : ∀ s, GradedCompletion.component (degreePart K 2) 0 (X.crossing s) = 1) {j : ℕ}
    (hj : j < d.chords.length) :
    altSum K (fun S => value K o X (d.kept S) j) (Finset.range d.chords.length) = 0 := by
  have hp : altSum K (fun S => value K o X (d.kept S) j) (Finset.range d.chords.length) =
      altSum K (fun S => value K o X (d.kept S)) (Finset.range d.chords.length) j := by
    simp [altSum, Finset.sum_apply]
  rw [hp, altSum_value_eq_boxEval o X hd, boxEval, fillSeries,
    GradedCompletion.mem_degreeGE.1 (boxProd_mem_degreeGE _ _ _ fun c => ?_) j hj, map_zero]
  simp [h, -GradedCompletion.component_apply]

/-- The alternating sum of the values of a diagram with positive crossings is, in the degree of
the number of crossings, the arrow diagram with an arrow at every crossing. -/
theorem altSum_value_top (X : BoxValues K) {d : Diagram Bool} (hd : d.Valid)
    (hpos : ∀ s ∈ d.chords, s = true)
    (h0 : GradedCompletion.component (degreePart K 2) 0 (X.crossing true) = 1)
    (h1 : GradedCompletion.component (degreePart K 2) 1 (X.crossing true) =
      ArrowAlgebra.of K (StrandDiagram.arrow 0 1))
    (hV : ∀ v t b c, GradedCompletion.component (degreePart K 2) 0 (X.vertex v t b c) = 1)
    (hC : ∀ u, GradedCompletion.component (degreePart K 1) 0 (X.cap u) = 1) :
    altSum K (fun S => value K o X (d.kept S) d.chords.length)
        (Finset.range d.chords.length) = of K o (d.mapChords fun _ => ()) := by
  classical
  have hp : altSum K (fun S => value K o X (d.kept S) d.chords.length)
      (Finset.range d.chords.length) = altSum K (fun S => value K o X (d.kept S))
        (Finset.range d.chords.length) d.chords.length := by
    simp [altSum, Finset.sum_apply]
  let ι := BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps)
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hlab := hd.isLabelling_slotAt
  have hc : ∀ c : Fin d.chords.length, d.chords[c.1] = true := fun c =>
    hpos _ (List.getElem_mem c.2)
  obtain ⟨l, hnd, hall, hcomp⟩ := component_boxProd e.toEmbedding
    (Sum.elim (fun c => X.crossing d.chords[c.1] - 1) fun v => X.two d (Sum.inr v)) (X.one d)
    (fun c => by simp [hc, h0, -GradedCompletion.component_apply])
    (fun c => by simp [hc, h1, GradedCompletion.component_one, -GradedCompletion.component_apply])
    (fun v => hV _ _ _ _) fun k => hC _
  rw [hp, altSum_value_eq_boxEval o X hd, boxEval_eq K o _ _ hlab e, fillSeries, hcomp,
    fill_of K o (hlab.map e).isFrame]
  let s : Fin d.chords.length × Fin 2 ↪ Fin (Fintype.card ι) :=
    ⟨fun p => e (Sum.inl (Sum.inl p.1, p.2)), fun p q h => by
      have := (Prod.mk.inj (Sum.inl.inj (e.injective h)))
      exact Prod.ext (Sum.inl.inj this.1) this.2⟩
  obtain ⟨hdeg, hword, hnil⟩ := prod_reword_arrow s hnd
  have hlen : l.length = d.chords.length := by
    rw [← List.toFinset_card_of_nodup hnd, Finset.eq_univ_of_forall fun c => List.mem_toFinset.2
      (hall c), Finset.card_univ, Fintype.card_fin]
  set D := (l.map fun c => (StrandDiagram.arrow (0 : Fin 2) 1).reword
    (collect fun j => e.toEmbedding (Sum.inl (Sum.inl c, j)))).prod
  let τ : ℕ → ℕ := fun c => if h : c < d.chords.length then l.idxOf ⟨c, h⟩ else c
  have hd' : (d.mapChords fun _ => ()).Valid := by
    refine ⟨hd.1, ?_⟩
    rw [show (d.mapChords fun _ => ()).chords.length = d.chords.length from List.length_map _]
    exact hd.2
  refine (of_eq_of_rename o hd'
    (StrandDiagram.valid_fillIn (hlab.map e).isFrame D) τ ?_).symm
  set F := slotWord fun i => (D.1 i).map endMark
  have hF : ∀ u, F (Mark.over (e u).1) = (D.1 (e u)).map endMark := fun u => by
    change (if h : (e u).1 < _ then _ else []) = _
    rw [dif_pos (e u).2]
  have hmark : ∀ m ∈ d.marks,
      (siteWord (fun x => (d.slotAt x).map e) (Sum.inl m)).flatMap F = [Mark.map τ m] := by
    intro m hm
    rcases hd.mark_lt hm with rfl | ⟨c, hc, rfl | rfl⟩
    · rfl
    · have : D.1 (e (Sum.inl (Sum.inl ⟨c, hc⟩, 0))) = [Sum.inl (l.idxOf ⟨c, hc⟩)] :=
        (hword _ (hall _)).1
      rw [siteWord, if_neg (fun h => by cases h)]
      simp only [slotAt, dif_pos hc, List.map_cons, List.map_nil, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      rw [hF, this]
      exact congrArg (fun k => [Mark.over k])
        (dif_pos (t := fun h => l.idxOf (⟨c, h⟩ : Fin d.chords.length)) (e := fun _ => c) hc).symm
    · have : D.1 (e (Sum.inl (Sum.inl ⟨c, hc⟩, 1))) = [Sum.inr (l.idxOf ⟨c, hc⟩)] :=
        (hword _ (hall _)).2
      rw [siteWord, if_neg (fun h => by cases h)]
      simp only [slotAt, dif_pos hc, List.map_cons, List.map_nil, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]
      rw [hF, this]
      exact congrArg (fun k => [Mark.under k])
        (dif_pos (t := fun h => l.idxOf (⟨c, h⟩ : Fin d.chords.length)) (e := fun _ => c) hc).symm
  have hend : ∀ ε : End,
      (siteWord (fun x => (d.slotAt x).map e) (Sum.inr ε)).flatMap F = [] := by
    intro ε
    refine List.flatMap_eq_nil_iff.2 fun y hy => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hi
    rw [hF]
    refine List.map_eq_nil_iff.2 (hnil (e u) fun c _ j h => ?_)
    have hu' := (d.nodup_slotAt _).2 u hu
    rw [← e.injective h] at hu'
    simp [siteOf] at hu'
  have hw : ∀ w ∈ d.words,
      ((w.map Sum.inl).flatMap (siteWord fun x => (d.slotAt x).map e)).flatMap F =
        w.map (Mark.map τ) := by
    intro w hw
    rw [List.flatMap_assoc, List.flatMap_map]
    exact (List.flatMap_congr fun m hm => hmark m (mem_marks_of_mem_words hw hm)).trans
      List.map_eq_flatMap.symm
  have hD : D.degree = d.chords.length := hdeg.trans hlen
  unfold StrandDiagram.fillIn frameWith
  rw [mapMarks_eq_reword, hD]
  simp only [Diagram.reword, mapChords, setChords, strands_mk, loops_mk, ends_mk, vertices_mk,
    caps_mk, List.map_map]
  refine Diagram.ext_of rfl rfl rfl ?_ ?_ ?_
  · refine List.map_congr_left fun t ht => ?_
    simp only [Function.comp_apply, strandSites, List.cons_append, List.flatMap_cons,
      List.flatMap_append, List.flatMap_nil, List.append_nil, List.flatMap_map]
    rw [hend, hend, List.nil_append, List.append_nil]
    refine Prod.ext rfl (Prod.ext (Eq.trans ?_ (hw t.2.1 (List.mem_append_left _
      (List.mem_map.2 ⟨t, ht, rfl⟩)))) rfl)
    rw [List.flatMap_map]
  · exact List.map_congr_left fun w hw' => hw w (List.mem_append_right _ hw')
  · exact eq_of_length_eq_unit (by simp [chords_mk])

end ArrowSpace

end WFoamB
