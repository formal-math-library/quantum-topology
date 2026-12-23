import Canon.Lemmas.WFoam.Eval.Reidemeister
import Canon.Lemmas.WFoam.ArrowCoproductRel

/-!
# Cap pull-out

An arrow diagram with a head next to a cap is zero, so a diagram on strands with a head at the
end of a strand dies when this strand is a slot next to a cap. A crossing differs from `1` by such
diagrams, and its series commutes with the value of the cap; hence cap pull-out keeps the value
of a foam diagram.

## Main definitions

* `WFoamB.ArrowAlgebra.headAt`: the combinations of diagrams with a head at an end of a strand.

## Main results

* `WFoamB.ArrowSpace.fill_eq_zero_of_mem_headAt`.
* `WFoamB.ArrowSpace.value_moveCP`.
-/

namespace WFoamB

open Diagram

namespace ArrowAlgebra

variable {K : Type*} [Field K] {n k : ℕ}

variable (K) in
/-- The combinations of diagrams with a head at the top (`top = true`) or at the bottom of
strand `j`. -/
noncomputable def headAt (top : Bool) (j : Fin n) : Submodule K (ArrowAlgebra K n) :=
  Submodule.span K {x | ∃ (D : StrandDiagram n) (a : ℕ),
    (if top then (D.1 j).getLast? else (D.1 j).head?) = some (Sum.inr a) ∧ x = of K D}

/-- Diagrams put below a head at the top, or above one at the bottom, keep it there. -/
theorem mul_mem_headAt {top : Bool} {j : Fin n} (y : ArrowAlgebra K n) {x : ArrowAlgebra K n}
    (hx : x ∈ headAt K top j) : (if top then y * x else x * y) ∈ headAt K top j := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => cases top <;> simpa [add_mul, mul_add] using add_mem ha hb
  | smul c a _ ha =>
    cases top <;> simpa [smul_mul_assoc, mul_smul_comm] using Submodule.smul_mem _ c ha
  | mem x hx =>
    obtain ⟨D, a, hD, rfl⟩ := hx
    induction y using induction_of with
    | h0 => simp
    | hadd p q hp hq => cases top <;> simpa [add_mul, mul_add] using add_mem hp hq
    | hof c E =>
      cases top
      · simp only [Bool.false_eq_true, if_false, mul_smul_comm, ← of_mul] at hD ⊢
        refine Submodule.smul_mem _ c (Submodule.subset_span ⟨_, a, ?_, rfl⟩)
        change ((StrandDiagram.stack D E).1 j).head? = _
        rw [StrandDiagram.stack_val, List.head?_append, hD]
        rfl
      · simp only [if_true, smul_mul_assoc, ← of_mul] at hD ⊢
        refine Submodule.smul_mem _ c (Submodule.subset_span ⟨_, a + E.degree, ?_, rfl⟩)
        change ((StrandDiagram.stack E D).1 j).getLast? = _
        rw [StrandDiagram.stack_val, List.getLast?_append, List.getLast?_map, hD]
        rfl

/-- Placing the strands places the heads. -/
theorem placeHom_mem_headAt {top : Bool} {j : Fin k} (f : Fin k → Fin n)
    (hf : Function.Injective f) {x : ArrowAlgebra K k} (hx : x ∈ headAt K top j) :
    placeHom K f hf x ∈ headAt K top (f j) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ c ha
  | mem x hx =>
    obtain ⟨D, a, hD, rfl⟩ := hx
    rw [placeHom_of]
    refine Submodule.subset_span ⟨_, a, ?_, rfl⟩
    rw [StrandDiagram.reword_val (isRewiring_collect f)]
    simpa [collect_apply hf] using hD

/-- A multiple of a series with heads at the top, or at the bottom, of a strand has heads
there too. -/
theorem component_mul_mem_headAt {top : Bool} {j : Fin n} (Y : Series K n) {X : Series K n}
    (h : ∀ d, GradedCompletion.component (degreePart K n) d X ∈ headAt K top j) (d : ℕ) :
    GradedCompletion.component (degreePart K n) d (if top then Y * X else X * Y) ∈
      headAt K top j := by
  cases top <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
    rw [GradedCompletion.component_mul] <;> refine Submodule.sum_mem _ fun p _ => ?_
  · exact mul_mem_headAt (top := false) _ (h _)
  · exact mul_mem_headAt (top := true) _ (h _)

/-- Placing the strands of a series places the heads. -/
theorem component_placeSeries_mem_headAt {top : Bool} {j : Fin k} (f : Fin k → Fin n)
    (hf : Function.Injective f) {X : Series K k}
    (h : ∀ d, GradedCompletion.component (degreePart K k) d X ∈ headAt K top j) (d : ℕ) :
    GradedCompletion.component (degreePart K n) d (placeSeries K f hf X) ∈
      headAt K top (f j) := by
  rw [component_placeSeries]
  exact placeHom_mem_headAt f hf (h d)

open Classical in
/-- Boxes that differ at one box, where the second series is `1`, have products that differ by a
multiple of that box minus `1`, from either side. -/
theorem exists_boxProd_sub_eq {ι₂ ι₁ : Type} [Fintype ι₂] [Fintype ι₁]
    (e : BoxSlot ι₂ ι₁ ↪ Fin n) {X₂ X₂' : ι₂ → Series K 2} (X₁ : ι₁ → Series K 1) {i₀ : ι₂}
    (hi₀' : X₂' i₀ = 1) (hne : ∀ i, i ≠ i₀ → X₂' i = X₂ i) (left : Bool) :
    ∃ Y : Series K n, boxProd e X₂ X₁ - boxProd e X₂' X₁ =
      if left then Y * placeSeries K (fun j => e (Sum.inl (i₀, j)))
          (fun _ _ h => (Prod.mk.inj (Sum.inl.inj (e.injective h))).2) (X₂ i₀ - 1)
      else placeSeries K (fun j => e (Sum.inl (i₀, j)))
          (fun _ _ h => (Prod.mk.inj (Sum.inl.inj (e.injective h))).2) (X₂ i₀ - 1) * Y := by
  set T := boxTerm (K := K) e X₂ X₁
  set T' := boxTerm (K := K) e X₂' X₁
  set A := (Finset.univ : Finset (ι₂ ⊕ ι₁)).erase (Sum.inl i₀)
  set Y := A.noncommProd T fun _ _ _ _ hab => commute_boxTerm _ _ _ hab
  refine ⟨Y, ?_⟩
  have e2 : T' (Sum.inl i₀) = 1 := by
    simp only [T', boxTerm, hi₀', map_one]
  have e3 : A.noncommProd T' (fun _ _ _ _ hab => commute_boxTerm _ _ _ hab) = Y := by
    refine Finset.noncommProd_congr rfl (fun a ha => ?_) _
    rcases a with a | a
    · simp only [T, T', boxTerm, hne a fun e => Finset.ne_of_mem_erase ha (congrArg Sum.inl e)]
    · rfl
  have hm := Finset.mem_univ (Sum.inl i₀ : ι₂ ⊕ ι₁)
  cases left
  · have p1 : boxProd e X₂ X₁ = T (Sum.inl i₀) * Y :=
      (Finset.mul_noncommProd_erase _ hm T _ _).symm
    have p2 : boxProd e X₂' X₁ = Y :=
      (Finset.mul_noncommProd_erase _ hm T' _ _).symm.trans (by rw [e2, one_mul, e3])
    rw [if_neg Bool.false_ne_true, map_sub, map_one, sub_mul, one_mul, p1, p2]
    rfl
  · have p1 : boxProd e X₂ X₁ = Y * T (Sum.inl i₀) :=
      (Finset.noncommProd_erase_mul _ hm T _ _).symm
    have p2 : boxProd e X₂' X₁ = Y :=
      (Finset.noncommProd_erase_mul _ hm T' _ _).symm.trans (by rw [e2, mul_one, e3])
    rw [if_pos rfl, map_sub, map_one, mul_sub, mul_one, p1, p2]
    rfl

variable [CharZero K]

/-- A crossing differs from `1` by diagrams with heads at both ends of the strand below. -/
theorem component_crossingSeries_sub_one_mem_headAt (top s : Bool) (d : ℕ) :
    GradedCompletion.component (degreePart K 2) d (crossingSeries K s - 1) ∈
      headAt K top (1 : Fin 2) := by
  rw [map_sub, component_crossingSeries, GradedCompletion.component_one]
  rcases d with _ | m
  · rw [if_pos rfl, pow_zero, pow_zero, show of K (1 : StrandDiagram 2) = 1 by
      rw [of, ← MonoidAlgebra.one_def, map_one]]
    simp
  · rw [if_neg m.succ_ne_zero, sub_zero]
    refine Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨_, if top then m else 0, ?_, rfl⟩)
    rw [pow_arrow_val]
    cases top
    · simp [List.range_succ_eq_map]
    · simp [List.range_succ]

/-- The crossing of sign `-1` commutes with what the one of sign `1` commutes with. -/
theorem commute_crossingSeries {Z : Series K 2} (h : Commute (crossingSeries K true) Z)
    (s : Bool) : Commute (crossingSeries K s) Z := by
  cases s
  · have h1 : crossingSeries K true * crossingSeries K false = (1 : Series K 2) :=
      crossing_mul_crossing_not true
    have h2 : crossingSeries K false * crossingSeries K true = (1 : Series K 2) :=
      crossing_mul_crossing_not false
    calc crossingSeries K false * Z
        = crossingSeries K false * Z * (crossingSeries K true * crossingSeries K false) := by
          rw [h1, mul_one]
      _ = crossingSeries K false * (Z * crossingSeries K true) * crossingSeries K false := by
          simp only [mul_assoc]
      _ = crossingSeries K false * crossingSeries K true * Z * crossingSeries K false := by
          rw [← h.eq]
          simp only [mul_assoc]
      _ = Z * crossingSeries K false := by rw [h2, one_mul]
  · exact h

/-- The numbering of the slots of one box with two slots and one with one. -/
def capSlots : BoxSlot (Fin 1) (Fin 1) ≃ Fin 3 :=
  (Equiv.sumCongr ((Equiv.uniqueProd (Fin 2) (Fin 1))) (Equiv.refl _)).trans finSumFinEquiv

omit [CharZero K] in
theorem boxProd_capSlots (X : Fin 1 → Series K 2) (Y : Fin 1 → Series K 1) :
    boxProd capSlots.toEmbedding X Y = tensorSeries (X 0) (Y 0) := by
  unfold boxProd
  simp only [show (Finset.univ : Finset (Fin 1 ⊕ Fin 1)) = insert (Sum.inl 0) {Sum.inr 0} by decide]
  rw [Finset.noncommProd_insert_of_notMem _ _ _ _ (by decide), Finset.noncommProd_singleton]
  simp only [boxTerm, tensorSeries]
  exact congrArg₂ (· * ·) (placeSeries_congr _ (by decide) _) (placeSeries_congr _ (by decide) _)

omit [CharZero K] in
/-- On merged slots a box with two slots and the cap change their order when, switched to an
edge running to the cap, their series commute. -/
theorem rewordSeries_cap {R : Series K 2} {C : Series K 1} (sw : Bool)
    (hRC : Commute (switchSeries K ![false, sw] R) (placeSeries K ![1] (by decide) C))
    {g g' : Fin 2 → List (Fin 3)} (hg : IsRewiring g) (hg' : IsRewiring g')
    (h : g = reverseLists ![false, sw] ![[0], [1, 2]])
    (h' : g' = reverseLists ![false, sw] ![[0], [2, 1]]) :
    rewordSeries K g hg (boxProd capSlots.toEmbedding (fun _ => R)
        fun _ => switchSeries K (fun _ => sw) C) =
      rewordSeries K g' hg' (boxProd capSlots.toEmbedding (fun _ => R)
        fun _ => switchSeries K (fun _ => sw) C) := by
  subst h h'
  have h1 : IsRewiring (![[0], [1, 2]] : Fin 2 → List (Fin 3)) := by unfold IsRewiring; decide
  have h2 : IsRewiring (![[0], [2, 1]] : Fin 2 → List (Fin 3)) := by unfold IsRewiring; decide
  let S : Fin 2 → Bool := ![false, sw]
  let T : Fin 3 → Bool := fun i => S (![0, 1, 1] i)
  have hsw : switchSeries K T (boxProd capSlots.toEmbedding
      (fun _ => switchSeries K S R) fun _ => C) = boxProd capSlots.toEmbedding
      (fun _ => R) fun _ => switchSeries K (fun _ => sw) C := by
    rw [switchSeries_boxProd]
    congr 1
    · funext k
      rw [switchSeries_switchSeries]
      refine (congrArg (fun u => switchSeries K u R) (funext fun i => ?_)).trans
        (switchSeries_false R)
      fin_cases k
      fin_cases i <;> cases sw <;> rfl
    · funext k
      fin_cases k
      rfl
  have hT : ∀ g₀ : Fin 2 → List (Fin 3), g₀ = ![[0], [1, 2]] ∨ g₀ = ![[0], [2, 1]] →
      ∀ q, ∀ i ∈ g₀ q, T i = S q := by
    intro g₀ h₀ q i hi
    rcases h₀ with rfl | rfl <;> fin_cases q <;> simp at hi <;>
      first | (subst hi; rfl) | (rcases hi with rfl | rfl <;> rfl)
  rw [← hsw, ← switchSeries_rewordSeries h1 (hT _ (Or.inl rfl)),
    ← switchSeries_rewordSeries h2 (hT _ (Or.inr rfl))]
  congr 1
  rw [boxProd_capSlots]
  set R' := switchSeries K S R
  have hswap : tensorSeries R' C = rewordSeries K (![[1], [2], [0]] : Fin 3 → List (Fin 3))
      (by unfold IsRewiring; decide) (tensorSeries C R') := by
    have e : tensorSeries R' C = placeSeries K ![(2 : Fin 3), 0, 1] (by decide)
        (tensorSeries C R') := by
      simp only [tensorSeries, map_mul, placeSeries_placeSeries]
      have c := commute_placeSeries (K := K) ![(0 : Fin 3), 1] (by decide) ![(2 : Fin 3)]
        (by decide) (by decide) R' C
      refine (congrArg₂ (· * ·) (placeSeries_congr _ (by decide) _)
        (placeSeries_congr _ (by decide) _)).trans (c.eq.trans ?_)
      exact congrArg₂ (· * ·) (placeSeries_congr _ (by decide) _)
        (placeSeries_congr _ (by decide) _)
    rw [e, placeSeries_eq_rewordSeries]
    congr 2
    decide
  refine (rewordSeries_tensor_two (K := K) (fun i : Fin 2 => i) (fun _ _ h => h) ![(1 : Fin 2)]
    (by decide) h1 (by decide) R' C).trans ?_
  refine ((congrArg (· * _) (placeSeries_id _ R')).trans hRC.eq).trans ?_
  conv_rhs => rw [hswap, rewordSeries_rewordSeries]
  exact ((rewordSeries_tensor_two (K := K) ![(1 : Fin 2)] (by decide) (fun i : Fin 2 => i)
    (fun _ _ h => h) (g := fun q => (![[0], [2, 1]] q).flatMap ![[1], [2], [0]])
    (by unfold IsRewiring; decide) (by decide) C R').trans
      (congrArg _ (placeSeries_id _ _))).symm

end ArrowAlgebra

namespace Diagram

variable {σ : Type}

/-- A valid arrow diagram with the head of `a` next to the cap `k` is the CP diagram of `a` and
`k` made from itself. -/
theorem Valid.cpTerm_eq {d : Diagram Unit} (hd : d.Valid) {k a : ℕ}
    (h : NextTo (Mark.under a) (End.cap k) d) : ArrowRel.cpTerm d k a = d := by
  obtain ⟨s, hs, h⟩ := h
  have hnd : (d.marks.filter fun x => x ≠ Mark.wen).Nodup :=
    hd.2.nodup_iff.2 (nodup_flatMap_passages List.nodup_range)
  have hne : Mark.under a ≠ Mark.wen := fun e => by cases e
  have hcnt : d.marks.count (Mark.under a) ≤ 1 := by
    rw [← List.count_filter (p := fun x => decide (x ≠ Mark.wen)) (decide_eq_true hne)]
    exact List.nodup_iff_count_le_one.1 hnd _
  have hhead : Mark.under a ∈ s.2.1 := by
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · exact List.mem_of_head? h
    · exact List.mem_of_getLast? h
  obtain ⟨u, v, huv⟩ := List.mem_iff_append.1 hs
  have hsplit : (d.strands.map fun t => t.2.1).flatten.count (Mark.under a) +
      d.loops.flatten.count (Mark.under a) ≤ 1 := by
    rw [← List.count_append, ← List.flatten_append]
    exact hcnt
  have hpos := List.count_pos_iff.2 hhead
  rw [huv, List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
    List.count_append, List.count_append] at hsplit
  have hloop : ∀ w ∈ d.loops, Mark.under a ∉ w := fun w hw hm => by
    have := List.count_pos_iff.2 (List.mem_flatten.2 ⟨w, hw, hm⟩)
    omega
  have hother : ∀ t ∈ d.strands, t ≠ s → Mark.under a ∉ t.2.1 := fun t ht hts hm => by
    rw [huv] at ht
    rcases List.mem_append.1 ht with ht | ht
    · have := List.count_pos_iff.2 (List.mem_flatten.2
        ⟨t.2.1, List.mem_map.2 ⟨t, ht, rfl⟩, hm⟩ : Mark.under a ∈ (u.map fun t => t.2.1).flatten)
      omega
    · have := List.count_pos_iff.2 (List.mem_flatten.2
        ⟨t.2.1, List.mem_map.2 ⟨t, (List.mem_cons.1 ht).resolve_left hts, rfl⟩, hm⟩ :
          Mark.under a ∈ (v.map fun t => t.2.1).flatten)
      omega
  have hnp := (hd.1.nodup_iff).2 (nodup_skeletonEnds d)
  have huniq : ∀ t ∈ d.strands, (t.1 = End.cap k ∨ t.2.2 = End.cap k) → t = s := by
    intro t ht hk
    by_contra hts
    have hsk : End.cap k = s.1 ∨ End.cap k = s.2.2 := h.imp (·.1.symm) (·.1.symm)
    have hp := (List.nodup_flatMap.1 hnp).2
    have : Std.Symm (Function.onFun List.Disjoint fun s : Strand => [s.1, s.2.2]) :=
      ⟨fun _ _ h => List.disjoint_symm h⟩
    have hdj : List.Disjoint [t.1, t.2.2] [s.1, s.2.2] := hp.forall ht hs hts
    refine hdj (a := End.cap k) ?_ (by simpa using hsk)
    rcases hk with e | e <;> simp [e]
  have hse : s.1 ≠ s.2.2 := by
    have := (List.nodup_flatMap.1 hnp).1 s hs
    simpa using this
  have hstay : ∀ w : List Mark, Mark.under a ∉ w →
      w.flatMap (fun e => if e = Mark.under a then [] else [e]) = w := fun w hw => by
    refine (List.flatMap_congr (g := fun e => [e]) fun e he => ?_).trans
      (List.flatMap_singleton' w)
    rw [if_neg fun (h : e = Mark.under a) => hw (h ▸ he)]
  unfold ArrowRel.cpTerm insertAt bindMarks setLoops setStrands
  simp only [strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk, List.map_map]
  conv_rhs => rw [← mk_eta d]
  refine congrArg₂ (fun u v => Diagram.mk _ _ _ u v _) ?_ ?_
  · refine (List.map_congr_left fun t ht => ?_).trans (List.map_id _)
    simp only [Function.comp_apply, id_eq]
    have hmem : s.2.1 ∈ d.words := List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩)
    have hcnt' : s.2.1.count (Mark.under a) ≤ 1 :=
      le_trans ((List.sublist_flatten_of_mem hmem).count_le _) hcnt
    by_cases hts : t = s
    · subst hts
      rcases h with ⟨h1, h⟩ | ⟨h1, h⟩
      · obtain ⟨r, hr⟩ := List.head?_eq_some_iff.1 h
        have hnr : Mark.under a ∉ r := fun hm => by
          have := List.count_pos_iff.2 hm
          rw [hr, List.count_cons_self] at hcnt'
          omega
        rw [if_pos h1, hr, List.flatMap_cons, if_pos rfl, hstay r hnr, List.nil_append, ← hr]
      · obtain ⟨r, hr⟩ := List.getLast?_eq_some_iff.1 h
        have hnr : Mark.under a ∉ r := fun hm => by
          have := List.count_pos_iff.2 hm
          rw [hr, List.count_append, List.count_singleton_self] at hcnt'
          omega
        rw [if_neg (h1 ▸ hse), if_pos h1, hr, List.flatMap_append, List.flatMap_singleton,
          if_pos rfl, hstay r hnr, List.append_nil, ← hr]
    · have h1 : ¬ (t.1 = End.cap k) := fun e => hts (huniq t ht (Or.inl e))
      have h2 : ¬ (t.2.2 = End.cap k) := fun e => hts (huniq t ht (Or.inr e))
      rw [if_neg h1, if_neg h2]
      exact Prod.ext rfl (Prod.ext (hstay _ (hother t ht hts)) rfl)
  · exact (List.map_congr_left fun w hw => hstay w (hloop w hw)).trans (List.map_id _)

/-- Two neighbouring sites may hand their slots to each other. -/
theorem IsLabelling.of_pair {α : Type*} [Fintype α] {d : Diagram σ}
    {ψ ψ' : Site → List α} (hψ : d.IsLabelling ψ) (hd : d.Valid) {a b : Site} {L₀ : List Site}
    (hL₀ : L₀ ∈ d.siteLists) (hab : [a, b] <:+: L₀) (ha : a ≠ Sum.inl Mark.wen)
    (hb : b ≠ Sum.inl Mark.wen) (h : ∀ x, x ≠ a → x ≠ b → ψ' x = ψ x)
    (hpair : ψ' a ++ ψ' b = ψ a ++ ψ b) : d.IsLabelling ψ' := by
  refine ⟨hψ.1, Eq.trans ?_ hψ.2⟩
  let T : (Site → List α) → Site → List α := fun φ z => if z = Sum.inl Mark.wen then [] else φ z
  have key := hd.flatMap_merge hL₀ hab ha hb (f := T ψ) (f' := T ψ')
    (fun x h1 h2 => by simp only [T, h x h1 h2]) (by simp [T, ha, hb, hpair])
  have conv : ∀ φ : Site → List α, d.sites.flatMap φ = d.siteLists.flatten.flatMap (T φ) := by
    intro φ
    rw [sites_eq_filter]
    induction d.siteLists.flatten with
    | nil => rfl
    | cons z l ih =>
      rw [List.filter_cons, List.flatMap_cons, ← ih]
      by_cases hz : z = Sum.inl Mark.wen <;> simp [T, hz]
  rw [conv, conv, ← List.flatMap_id, List.flatMap_assoc, List.flatMap_assoc]
  exact congrArg _ (List.flatMap_congr fun L hL => key L hL)

end Diagram

namespace ArrowSpace

open ArrowAlgebra

variable (K : Type*) [Field K] (o : Bool) {σ : Type} {n : ℕ}

/-- A valid arrow diagram with a head next to a cap is zero. -/
theorem of_eq_zero_of_nextTo_cap {d : Diagram Unit} (hd : d.Valid) {k a : ℕ}
    (h : NextTo (Mark.under a) (End.cap k) d) : of K o d = 0 := by
  rw [← hd.cpTerm_eq h]
  obtain ⟨s, hs, h⟩ := h
  refine of_cpTerm K o hd ?_ ?_
  · refine lt_of_mem_skeletonEnds.2.2 (hd.1.mem_iff.1 (List.mem_flatMap.2 ⟨s, hs, ?_⟩))
    rcases h with ⟨e, -⟩ | ⟨e, -⟩ <;> simp [e]
  · refine hd.chord_lt (x := Mark.under a) (mem_marks_of_mem_words (List.mem_append_left _
      (List.mem_map.2 ⟨s, hs, rfl⟩)) ?_) rfl
    rcases h with ⟨-, h⟩ | ⟨-, h⟩
    · exact List.mem_of_head? h
    · exact List.mem_of_getLast? h

/-- A head at the end of a strand dies in a frame where this strand is the slot next to a cap
at that end. -/
theorem fill_eq_zero_of_mem_headAt {F : Diagram Unit} (hF : F.IsFrame n) {top : Bool} {j : Fin n}
    {k : ℕ} {s : Strand} (hs : s ∈ F.strands)
    (h : if top then s.2.2 = End.cap k ∧ s.2.1.getLast? = some (Mark.over j.1)
      else s.1 = End.cap k ∧ s.2.1.head? = some (Mark.over j.1))
    {x : ArrowAlgebra K n} (hx : x ∈ headAt K top j) : fill K o F x = 0 := by
  induction hx using Submodule.span_induction with
  | zero => exact map_zero _
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, ha, smul_zero]
  | mem x hx =>
    obtain ⟨D, a, hD, rfl⟩ := hx
    rw [fill_of K o hF]
    let φ : List Mark → List Mark := fun w => w.flatMap (slotWord fun i => (D.1 i).map endMark)
    refine of_eq_zero_of_nextTo_cap K o (StrandDiagram.valid_fillIn hF D) (k := k) (a := a)
      ⟨(s.1, φ s.2.1, s.2.2), List.mem_map.2 ⟨s, hs, rfl⟩, ?_⟩
    have hslot : slotWord (fun i => (D.1 i).map endMark) (Mark.over j.1) =
        (D.1 j).map endMark := dif_pos j.2
    cases top <;> simp only [Bool.false_eq_true, if_false, if_true] at h hD
    · obtain ⟨r, hr⟩ := List.head?_eq_some_iff.1 h.2
      refine Or.inl ⟨h.1, ?_⟩
      simp only [φ, hr, List.flatMap_cons, hslot, List.head?_append, List.head?_map, hD]
      rfl
    · obtain ⟨r, hr⟩ := List.getLast?_eq_some_iff.1 h.2
      refine Or.inr ⟨h.1, ?_⟩
      simp only [φ, hr, List.flatMap_append, List.flatMap_singleton, hslot,
        List.getLast?_append, List.getLast?_map, hD]
      rfl

variable [CharZero K]

open Classical in
/-- A crossing whose lower strand ends next to a cap in the frame may be left out. -/
theorem boxEval_eq_of_nextTo_cap {ι₂ ι₁ : Type} [Fintype ι₂] [Fintype ι₁]
    {X₂ X₂' : ι₂ → Series K 2} (X₁ : ι₁ → Series K 1) {i₀ : ι₂} {t : Bool}
    (hi₀ : X₂ i₀ = crossingSeries K t) (hi₀' : X₂' i₀ = 1) (hne : ∀ i, i ≠ i₀ → X₂' i = X₂ i)
    {d : Diagram σ} {ψ : Site → List (BoxSlot ι₂ ι₁)} (hψ : d.IsLabelling ψ) {k : ℕ} {top : Bool}
    {s : Strand} (hs : s ∈ d.strands) (hk : (if top then s.2.2 else s.1) = End.cap k)
    (h : (if top then (ψ (Sum.inr (End.cap k))).getLast? else (ψ (Sum.inr (End.cap k))).head?) =
      some (Sum.inl (i₀, 1))) :
    boxEval K o X₂ X₁ ψ d = boxEval K o X₂' X₁ ψ d := by
  set e := Fintype.equivFin (BoxSlot ι₂ ι₁)
  funext m
  simp only [boxEval, fillSeries]
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  set F := d.frameWith fun x => (ψ x).map e
  let w : List Mark := (strandSites s).flatMap (siteWord fun x => (ψ x).map e)
  refine fill_eq_zero_of_mem_headAt K o (IsLabelling.isFrame (hψ.map e))
    (s := (s.1, w, s.2.2)) (top := top) (k := k) (j := e (Sum.inl (i₀, 1)))
    (List.mem_map.2 ⟨s, hs, rfl⟩) ?_ ?_
  · cases top <;> simp only [Bool.false_eq_true, if_false, if_true] at hk h ⊢ <;>
      refine ⟨hk, ?_⟩ <;> simp only [w, strandSites, hk]
    · simp only [List.cons_append, List.flatMap_cons, siteWord, List.head?_append, List.head?_map,
        h]
      rfl
    · simp only [List.flatMap_append, List.flatMap_singleton, siteWord, List.getLast?_append,
        List.getLast?_map, h]
      rfl
  -- the other boxes factor out
  obtain ⟨Y, hY⟩ := exists_boxProd_sub_eq e.toEmbedding X₁ hi₀' hne top
  rw [hY, hi₀]
  refine component_mul_mem_headAt Y ?_ m
  exact component_placeSeries_mem_headAt (j := (1 : Fin 2)) (fun j => e (Sum.inl (i₀, j)))
    (fun _ _ h => (Prod.mk.inj (Sum.inl.inj (e.injective h))).2)
    (component_crossingSeries_sub_one_mem_headAt top t)

/-- Cap pull-out keeps the value. -/
theorem value_moveCP (X : BoxValues K) (hX : ∀ s, X.crossing s = crossingSeries K s)
    {C : Series K 1} (hC : Commute (crossingSeries K true) (placeSeries K ![1] (by decide) C))
    (hcap : ∀ u, X.cap u = switchSeries K (fun _ => !u) C)
    {d d' : Diagram Bool} (hd : d.Valid) (h : MoveCP d d') :
    value K o X d' = value K o X d := by
  obtain ⟨c, hc, k, hk, hnx, rfl⟩ := h
  rw [crossings, List.mem_range] at hc
  rw [List.mem_range] at hk
  obtain ⟨s, hs, hse⟩ := hnx
  -- `top`: the edge runs to the cap
  obtain ⟨top, hkt, hab⟩ : ∃ top : Bool, (if top then s.2.2 else s.1) = End.cap k ∧
      (if top then [Sum.inl (Mark.under c), Sum.inr (End.cap k)]
        else [Sum.inr (End.cap k), Sum.inl (Mark.under c)]) <:+: strandSites s := by
    rcases hse with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨r, hr⟩ := List.head?_eq_some_iff.1 h2
      refine ⟨false, h1, ⟨[], r.map Sum.inl ++ [Sum.inr s.2.2], ?_⟩⟩
      simp [strandSites, h1, hr]
    · obtain ⟨r, hr⟩ := List.getLast?_eq_some_iff.1 h2
      refine ⟨true, h1, ⟨Sum.inr s.1 :: r.map Sum.inl, [], ?_⟩⟩
      simp [strandSites, h1, hr]
  have hL : strandSites s ∈ d.siteLists := List.mem_append_left _ (List.mem_map_of_mem hs)
  have hu : (Sum.inl (Mark.under c) : Site) ≠ Sum.inl Mark.wen := fun e => by cases e
  have hcw : (Sum.inr (End.cap k) : Site) ≠ Sum.inl Mark.wen := Sum.inr_ne_inl
  have hout : d.isOut (End.cap k) = top := by
    cases top
    · refine Bool.eq_false_iff.2 fun ho => ?_
      obtain ⟨t, ht, hte⟩ := List.mem_map.1 (isOut_iff.1 ho)
      have h0 : 2 ≤ d.strandEnds.count (End.cap k) := by
        rw [count_strandEnds]
        have h1 : 0 < d.starts.count (End.cap k) :=
          List.count_pos_iff.2 (List.mem_map.2 ⟨s, hs, hkt⟩)
        have h2 : 0 < d.stops.count (End.cap k) :=
          List.count_pos_iff.2 (List.mem_map.2 ⟨t, ht, hte⟩)
        omega
      have := List.nodup_iff_count_le_one.1 (HasSkeleton.nodup_strandEnds hd.1) (End.cap k)
      omega
    · exact isOut_iff.2 (List.mem_map.2 ⟨s, hs, hkt⟩)
  -- the crossing and the cap share the slots at the cap
  let U : BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps) :=
    Sum.inl (Sum.inl ⟨c, hc⟩, 1)
  let C₀ : BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps) := Sum.inr ⟨k, hk⟩
  let M : List (BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps)) → Site →
      List (BoxSlot (Fin d.chords.length ⊕ Fin d.vertices.length) (Fin d.caps)) := fun l x =>
    if x = Sum.inl (Mark.under c) then [] else if x = Sum.inr (End.cap k) then l else d.slotAt x
  let l₀ := if top then [U, C₀] else [C₀, U]
  let l₁ := if top then [C₀, U] else [U, C₀]
  have hMu : ∀ l, M l (Sum.inl (Mark.under c)) = [] := fun l => if_pos rfl
  have hMk : ∀ l, M l (Sum.inr (End.cap k)) = l := fun l => by
    exact (if_neg Sum.inr_ne_inl).trans (if_pos rfl)
  have hMo : ∀ l x, x ≠ Sum.inl (Mark.under c) → x ≠ Sum.inr (End.cap k) → M l x = d.slotAt x :=
    fun l x h1 h2 => by simp only [M]; rw [if_neg h1, if_neg h2]
  have hSu : d.slotAt (Sum.inl (Mark.under c)) = [U] := slotAt_under hc
  have hSk : d.slotAt (Sum.inr (End.cap k)) = [C₀] := dif_pos hk
  have hlab : d.IsLabelling (M l₀) := by
    cases top
    · exact hd.isLabelling_slotAt.of_pair hd hL hab hcw hu (fun x h1 h2 => hMo _ x h2 h1)
        (by rw [hMu, hMk, hSu, hSk]; rfl)
    · exact hd.isLabelling_slotAt.of_pair hd hL hab hu hcw (fun x h1 h2 => hMo _ x h1 h2)
        (by rw [hMu, hMk, hSu, hSk]; rfl)
  have hM : ∀ Y, boxEval K o Y (X.one d) d.slotAt d = boxEval K o Y (X.one d) (M l₀) d := fun Y =>
    boxEval_congr K o _ _ fun f => by
      symm
      cases top
      · refine hd.frameWith_eq_of_pair hL hab hcw hu (fun x h1 h2 => by rw [hMo _ x h2 h1]) ?_
        rw [hMu, hMk, hSu, hSk]
        rfl
      · refine hd.frameWith_eq_of_pair hL hab hu hcw (fun x h1 h2 => by rw [hMo _ x h1 h2]) ?_
        rw [hMu, hMk, hSu, hSk]
        rfl
  have hlab' : d.IsLabelling (M l₁) := by
    refine ⟨hlab.1, Eq.trans (Multiset.coe_eq_coe.2 (List.Perm.flatMap_left _ fun x _ => ?_))
      hlab.2⟩
    by_cases h1 : x = Sum.inl (Mark.under c)
    · subst h1; rw [hMu, hMu]
    by_cases h2 : x = Sum.inr (End.cap k)
    · subst h2
      rw [hMk, hMk]
      cases top
      · exact List.Perm.swap _ _ []
      · exact List.Perm.swap _ _ []
    rw [hMo _ x h1 h2, hMo _ x h1 h2]
  have hswap : ∀ (Y : Fin d.chords.length ⊕ Fin d.vertices.length → Series K 2),
      Commute (switchSeries K ![false, !top] (Y (Sum.inl ⟨c, hc⟩)))
        (placeSeries K ![1] (by decide) C) →
      boxEval K o Y (X.one d) (M l₀) d = boxEval K o Y (X.one d) (M l₁) d := by
    intro Y hY
    refine boxEval_congr_sites K o (p := 2)
      ⟨fun _ : Fin 1 => Sum.inl ⟨c, hc⟩, fun i j _ => Subsingleton.elim i j⟩
      ⟨fun _ : Fin 1 => ⟨k, hk⟩, fun i j _ => Subsingleton.elim i j⟩
      (fun i _ => rfl) (fun i _ => rfl) ![Sum.inl (Mark.over c), Sum.inr (End.cap k)] capSlots
      (g := ![[Sum.inl (0, 0)], if top then [Sum.inl (0, 1), Sum.inr 0]
        else [Sum.inr 0, Sum.inl (0, 1)]])
      (g' := ![[Sum.inl (0, 0)], if top then [Sum.inr 0, Sum.inl (0, 1)]
        else [Sum.inl (0, 1), Sum.inr 0]])
      (gn := reverseLists ![false, !top] ![[0], [1, 2]])
      (gn' := reverseLists ![false, !top] ![[0], [2, 1]])
      (IsRewiring.reverseLists (by unfold IsRewiring; decide) _)
      (IsRewiring.reverseLists (by unfold IsRewiring; decide) _)
      (fun q => by fin_cases q <;> cases top <;> rfl)
      (fun q => by fin_cases q <;> cases top <;> rfl)
      (fun q => by fin_cases q <;> cases top <;> simp) ?_ hlab ?_ ?_ ?_
    · have e2 : (fun _ : Fin 1 => X.one d ⟨k, hk⟩) =
          fun _ => switchSeries K (fun _ => !top) C :=
        funext fun _ => (hcap _).trans (by rw [hout])
      refine Eq.trans (congrArg (fun u => rewordSeries K _ _ (boxProd capSlots.toEmbedding _ u)) e2)
        (Eq.trans ?_
          (congrArg (fun u => rewordSeries K _ _ (boxProd capSlots.toEmbedding _ u)) e2).symm)
      exact rewordSeries_cap (!top) hY _ _ rfl rfl
    · intro q
      fin_cases q
      · exact (hMo _ _ (fun e => ArrowFlow.over_ne_under c c (Sum.inl.inj e)) Sum.inl_ne_inr).trans
          (slotAt_over hc)
      · refine (hMk _).trans ?_
        cases top <;> rfl
    · intro q
      fin_cases q
      · exact (hMo _ _ (fun e => ArrowFlow.over_ne_under c c (Sum.inl.inj e)) Sum.inl_ne_inr).trans
          (slotAt_over hc)
      · refine (hMk _).trans ?_
        cases top <;> rfl
    · intro x hx
      by_cases h1 : x = Sum.inl (Mark.under c)
      · subst h1
        refine ⟨(hMu _).trans (hMu _).symm, fun _ _ => ?_, fun _ => ?_⟩ <;> simp [hMu]
      have h2 : x ≠ Sum.inr (End.cap k) := fun e => hx 1 e.symm
      have h0 : x ≠ Sum.inl (Mark.over c) := fun e => hx 0 e.symm
      refine ⟨by rw [hMo _ x h1 h2, hMo _ x h1 h2], fun i j hm => ?_, fun i hm => ?_⟩ <;>
        rw [hMo _ x h1 h2] at hm <;> have he := eq_siteOf_of_mem_slotAt hm
      · rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl
        · exact h0 he.symm
        · exact h1 he.symm
      · exact h2 he.symm
  have hdead : ∀ (Y : Fin d.chords.length ⊕ Fin d.vertices.length → Series K 2),
      Y (Sum.inl ⟨c, hc⟩) = 1 → (∀ i, i ≠ Sum.inl ⟨c, hc⟩ → Y i = X.two d i) →
      boxEval K o (X.two d) (X.one d) (M l₁) d = boxEval K o Y (X.one d) (M l₁) d := by
    intro Y h1 h2
    refine boxEval_eq_of_nextTo_cap K o (X.one d) (t := d.chords[c]) ?_ h1 h2 hlab' hs hkt ?_
    · exact hX _
    · rw [hMk]
      cases top <;> rfl
  rw [value_removeChords K o X hd]
  unfold value
  set Y := Sum.elim (fun c' : Fin d.chords.length => if c'.1 ∈ [c] then 1 else X.two d (Sum.inl c'))
    fun v => X.two d (Sum.inr v) with hY
  have hY1 : Y (Sum.inl ⟨c, hc⟩) = 1 := if_pos List.mem_cons_self
  have hcr : X.two d (Sum.inl ⟨c, hc⟩) = crossingSeries K d.chords[c] := hX _
  rw [hM, hM (X.two d), hswap Y (by rw [hY1, switchSeries_one]; exact Commute.one_left _),
    hswap (X.two d) (by rw [hcr, switchSeries_crossingSeries]; exact commute_crossingSeries hC _)]
  refine (hdead Y hY1 ?_).symm
  rintro (c' | v) hi
  · exact if_neg fun hm => hi (congrArg Sum.inl (Fin.ext (List.mem_singleton.1 hm)))
  · rfl

end ArrowSpace

end WFoamB
