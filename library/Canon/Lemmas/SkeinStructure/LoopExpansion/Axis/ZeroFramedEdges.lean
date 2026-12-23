/-
The value at framing zero of a diagram on its edges, split at a ring component.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramCaps
import Canon.Lemmas.Kontsevich.Combinatorial.NormalizedFraming
import Canon.Lemmas.SkeinStructure.LoopExpansion.AxisEdges
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.RingedValue
import Canon.Lemmas.SkeinStructure.LoopExpansion.RingCircle
import Canon.Lemmas.StrandChord.ClosureBijective
import Canon.Lemmas.StrandChord.ClosureExpChord
import Canon.Lemmas.StrandChord.PlatHump

/-!
# The value at framing zero split at a ring component

A component that is a ring at the left of a bundle has no self-crossing and one maximum.  So the
value at framing zero of the diagram is, on the edges, a product of a group-like series off the
ring, the element of the ring with one bead whose closure is the inverse value at the hump, and a
second group-like series off the ring.

* `SkeinStructure.LoopExpansion.pull_eq_self_of_supportedOn`: cabling that is the identity on
  the strands of a series.
* `SkeinStructure.LoopExpansion.isComulSquare_circleClosure_iff`: closing one strand keeps
  and reflects group-likeness.
* `SkeinStructure.LoopExpansion.isComulSquare_framingSeries`: framing series are group-like.
* `SkeinStructure.LoopExpansion.selfWrithe_ringBundleLeft`,
  `numMaxima_eq_one_of_comp`: the ring as a component.
* `SkeinStructure.LoopExpansion.exists_edgesValue_zeroFramed_ringBundleLeft`: the value.
-/

open StrandChord GradedCompletion
open ChordDiagram (Space)
open Kontsevich (Level ParenthesizedDiagram)

noncomputable section

namespace SkeinStructure.LoopExpansion

section Supported

variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- Cabling along a map that is the identity over some strands fixes what lies on these. -/
theorem pull_eq_self_of_mem_supportedOn {S : Set ι} {g : ι → Option ι}
    (hg : ∀ i a, a ∈ S → (g i = some a ↔ i = a)) {x : ChordAlgebra R ι}
    (hx : x ∈ ChordAlgebra.supportedOn R S) : ChordAlgebra.pull R g x = x := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]
  | add a b _ _ ha hb => rw [map_add, ha, hb]
  | smul r a _ ha => rw [map_smul, ha]
  | mem y hy =>
    obtain ⟨D, hD, rfl⟩ := hy
    have hS : ∀ c ∈ D.chords, ∀ z ∈ c, z.1 ∈ S := fun c hc z hz => hD z.1
      (Finset.card_ne_zero.2 ⟨z, Finset.mem_filter.2
        ⟨Finset.mem_biUnion.2 ⟨c, hc, Sym2.mem_toFinset.2 hz⟩, rfl⟩⟩)
    have hkey : ∀ c ∈ D.chords, Sym2.map (Prod.map g id) c = Sym2.map (Prod.map some id) c :=
      fun c hc => Sym2.map_congr fun z hz =>
        Prod.ext ((hg z.1 z.1 (hS c hc z hz)).2 rfl) rfl
    have hback : ∀ c, ∀ d ∈ D.chords,
        Sym2.map (Prod.map g id) c = Sym2.map (Prod.map some id) d → c = d := by
      intro c d hd h
      induction c using Sym2.ind with
      | _ u v =>
        induction d using Sym2.ind with
        | _ x y =>
          have hu : ∀ u x : ι × ℕ, x.1 ∈ S → Prod.map g id u = Prod.map some id x → u = x :=
            fun u x hxS e => Prod.ext ((hg u.1 x.1 hxS).1 (congrArg Prod.fst e))
              (congrArg Prod.snd e :)
          have hxS := hS _ hd x (Sym2.mem_mk_left x y)
          have hyS := hS _ hd y (Sym2.mem_mk_right x y)
          simp only [Sym2.map_mk, Sym2.eq_iff] at h ⊢
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact Or.inl ⟨hu _ _ hxS h1, hu _ _ hyS h2⟩
          · exact Or.inr ⟨hu _ _ hyS h1, hu _ _ hxS h2⟩
    have hlift : Diagram.rawLifts g D.chords = {D.chords} := by
      ext U
      rw [Diagram.mem_rawLifts, Finset.mem_singleton]
      constructor
      · rintro ⟨hcard, himage⟩
        refine Finset.eq_of_subset_of_card_le (fun c hc => ?_) hcard.ge
        obtain ⟨d, hd, hcd⟩ := Finset.mem_image.1 (himage ▸ Finset.mem_image_of_mem _ hc)
        exact hback c d hd hcd.symm ▸ hd
      · rintro rfl
        exact ⟨rfl, Finset.image_congr hkey⟩
    rw [ChordAlgebra.pull_of, Diagram.sum_map_lifts, hlift, Finset.sum_singleton,
      Diagram.ofRaw_chords]

/-- Cabling along a map that is the identity over some strands fixes a formal sum on these. -/
theorem pull_eq_self_of_supportedOn {S : Set ι} {g : ι → Option ι}
    (hg : ∀ i a, a ∈ S → (g i = some a ↔ i = a)) {x : CompletedChordAlgebra R ι}
    (hx : CompletedChordAlgebra.SupportedOn R S x) : CompletedChordAlgebra.pull R g x = x :=
  GradedCompletion.ext fun d => by
    rw [CompletedChordAlgebra.component_pull]
    exact pull_eq_self_of_mem_supportedOn hg (hx d)

omit [DecidableEq ι] [Fintype ι] in
/-- **Closing one strand keeps and reflects group-likeness.** -/
theorem isComulSquare_circleClosure_iff
    (b : CompletedChordAlgebra R (Fin 1)) :
    Space.Completed.IsComulSquare (circleClosure R b) ↔
      CompletedChordAlgebra.IsComulSquare R b := by
  set C := LinearEquiv.ofBijective _ (ChordAlgebra.closure_single_bijective R) with hC
  have hcl : ∀ x, ChordDiagram.comul R 1 (ChordAlgebra.closure R [0] x) =
      TensorProduct.congr C C (ChordAlgebra.comul R (Fin 1) x) := fun x => by
    have h := ChordAlgebra.comul_closures R (fun _ : Fin 1 => (0 : Fin 1)) (fun _ => [0]) x
    rw [ChordAlgebra.closures_eq_closure R (o := fun _ : Fin 1 => [(0 : Fin 1)])
      (fun s => List.mem_singleton.2 (Subsingleton.elim s 0))] at h
    exact h
  refine forall_congr' fun d => ?_
  rw [circleClosure_apply, hcl, ← (TensorProduct.congr C C).injective.eq_iff, map_sum]
  rfl

end Supported

section Edges

/-- The series `exp (α Θ)` is group-like. -/
theorem isComulSquare_framingSeries {R : Type*} [CommRing R] [Algebra ℚ R] (α : R) :
    Space.Completed.IsComulSquare (framingSeries R α) := by
  have h : circleClosure R (GradedCompletion.exp
      (α • CompletedChordAlgebra.ofDiagram R (Diagram.chord (0 : Fin 1) 0))) =
        framingSeries R α := by
    funext d
    refine Subtype.ext ?_
    have := closure_component_mul_exp_smul_chord R (1 : CompletedChordAlgebra R (Fin 1)) α d
    rw [one_mul] at this
    rw [circleClosure_apply, this, Finset.sum_eq_single (0, d)]
    · rw [component_one, if_pos rfl, ChordAlgebra.closure_single_one, mul_one, framingSeries_apply]
    · rintro ⟨i, j⟩ hij hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
      rw [component_one, if_neg (fun e : i = 0 => hne (by simp_all)), map_zero, mul_zero,
        smul_zero]
    · exact fun hd => absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add d)) hd
  rw [← h, isComulSquare_circleClosure_iff]
  exact CompletedChordAlgebra.isComulSquare_exp_smul_chord α 0 0

variable {m : ℕ} {D : ParenthesizedDiagram (m + 1)} {up down : List Level.Shape} {pos : Bool}
  {P t : FreeMagma Unit} {hi : 0 < t.length} {c : Fin (m + 1)}

/-- A ring at the left of a bundle does not cross itself. -/
theorem selfWrithe_ringBundleLeft
    (hl : D.levels = up ++ (ringBundleLeftShapes pos P t 0 hi ++ down))
    (hwalk : ∀ y, y ∈ D.walk c ↔
      IsRingPlace up.length (ringBundleLeftMiddle pos P t 0 hi) y) :
    D.selfWrithe c = 0 := by
  rw [ParenthesizedDiagram.selfWrithe, List.sum_ofFn]
  refine Finset.sum_eq_zero fun j _ => ?_
  set ls := ringBundleLeftMiddle pos P t 0 hi with hls
  have hj := j.isLt
  cases hlev : D.levels[(j : ℕ)] with
  | @crossing b s i hs =>
    simp only [ParenthesizedDiagram.selfSign]
    rw [if_neg]
    rintro ⟨h₁, h₂⟩
    obtain ⟨d, hd, e₁, e₂⟩ := (hwalk _).1 h₁
    obtain ⟨d', -, e₁', e₂'⟩ := (hwalk _).1 h₂
    simp only at e₁ e₂ e₁' e₂'
    have hdd : d' = d := by omega
    subst d'
    have hi0 : i = 0 := by
      rcases e₂' with e | e
      · omega
      · rcases e₂ with e' | e' <;> omega
    have hget : D.levels[(j : ℕ)] = (ls ++ [Level.Shape.cup (graftLeaf (.of () * P) t 0) 0
        (hi := leaf_lt_leftRingTree P t hi)])[d]'(by simp; omega) := by
      simp only [hl, ringBundleLeftShapes, ← hls, e₁]
      rw [List.getElem_append_right (by omega)]
      simp only [show up.length + 1 + d - up.length = d + 1 by omega, List.cons_append,
        List.getElem_cons_succ]
      rw [List.getElem_append_left (by simp; omega)]
    rw [hlev] at hget
    rcases Nat.lt_or_ge d ls.length with hlt | hge
    · rw [List.getElem_append_left hlt] at hget
      have := (fixesFirst_of_mem_ringBundleLeftMiddle pos P t hi _ (List.getElem_mem hlt)).2.1
      simp [← hget, Level.Shape.thru, hi0] at this
    · rw [List.getElem_append_right hge] at hget
      simp at hget
  | cap => simp [ParenthesizedDiagram.selfSign]
  | cup => simp [ParenthesizedDiagram.selfSign]
  | move => simp [ParenthesizedDiagram.selfSign]

/-- A component with two edges, one going up and one going down, has one maximum. -/
theorem numMaxima_eq_one_of_comp (p : Fin (m + 1) → D.Strand)
    (hp : ∀ c, D.componentOf (p c) = c) {a b : Fin (2 * D.maxima)}
    (hab : StrandChord.Plat.isUp b = !StrandChord.Plat.isUp a)
    (hcomp : ∀ e, (D.isBase_pairBelow p hp).comp e = c ↔ e = a ∨ e = b) :
    D.numMaxima c = 1 := by
  rw [D.numMaxima_eq_period p hp, ← ParenthesizedDiagram.card_comp_even_eq_period
    (D.isBase_pairBelow p hp)]
  obtain ⟨x, y, hx, hy, h⟩ : ∃ x y, StrandChord.Plat.isUp x = true ∧
      StrandChord.Plat.isUp y = false ∧
      ∀ e, (D.isBase_pairBelow p hp).comp e = c ↔ e = x ∨ e = y := by
    cases ha : StrandChord.Plat.isUp a
    · exact ⟨b, a, by simp [hab, ha], ha, fun e => (hcomp e).trans or_comm⟩
    · exact ⟨a, b, ha, by simp [hab, ha], hcomp⟩
  simp only [StrandChord.Plat.isUp, decide_eq_true_eq] at hx
  refine Finset.card_eq_one.2 ⟨StrandChord.Plat.slot x, Finset.ext fun e => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, h]
  constructor
  · rintro (e' | e')
    · rw [← e', StrandChord.Plat.slot_even]
    · rw [← e', StrandChord.Plat.isUp_even] at hy
      exact absurd hy (by decide)
  · rintro rfl
    exact Or.inl (StrandChord.Plat.even_slot hx)

variable {k : Type*} [Field k] [CharZero k] {Φ : CompletedChordAlgebra k (Fin 3)}

/-- **The value at framing zero split at a ring.** If the component `c` is a ring at the left of a
bundle, there are group-like series `A₀` and `B₀` on the edges off `c` and a bead `b₀` on the
downward edge `q` of the ring, closing to the inverse value at the hump, such that the value at
framing zero is the value on edges of `A₀`, the element of the ring with the bead, and `B₀`. -/
theorem exists_edgesValue_zeroFramed_ringBundleLeft
    (hl : D.levels = up ++ (ringBundleLeftShapes pos P t 0 hi ++ down))
    (hwalk : ∀ y, y ∈ D.walk c ↔
      IsRingPlace up.length (ringBundleLeftMiddle pos P t 0 hi) y)
    (h : IsAssociator k Φ) (hΦ : CompletedChordAlgebra.IsComulSquare k Φ)
    (p : Fin (m + 1) → D.Strand) (hp : ∀ c, D.componentOf (p c) = c) :
    let comp := (D.isBase_pairBelow p hp).comp
    let p₀ : Fin (2 * D.maxima) → Option {e // comp e ≠ c} :=
      fun s => if hs : comp s ≠ c then some ⟨s, hs⟩ else none
    ∃ (a b q : Fin (2 * D.maxima)) (cab : Fin (2 * D.maxima) → Option (Fin 3))
      (A₀ B₀ : CompletedChordAlgebra k {e // comp e ≠ c})
      (b₀ : CompletedChordAlgebra k (Fin 1)),
      a ≠ b ∧ StrandChord.Plat.isUp b = !StrandChord.Plat.isUp a ∧
      StrandChord.Plat.isUp a = D.isUp (up.length + 1, 0) ∧
      (∀ e, comp e = c ↔ e = a ∨ e = b) ∧
      cab a = some 2 ∧ cab b = some 1 ∧
      (∀ e, e ≠ a → e ≠ b → cab e = some 0 ∨ cab e = none) ∧
      (∀ e, cab e = some 0 ↔
        ∃ z : D.Strand, ∃ q < P.length, z.1 = (up.length + 1, 2 + q) ∧ D.edge z = e) ∧
      (q = a ∨ q = b) ∧ StrandChord.Plat.isUp q = false ∧
      component (ChordAlgebra.degreePart k _) 0 A₀ = 1 ∧
      component (ChordAlgebra.degreePart k _) 0 B₀ = 1 ∧
      component (ChordAlgebra.degreePart k (Fin 1)) 0 b₀ = 1 ∧
      CompletedChordAlgebra.IsComulSquare k A₀ ∧ CompletedChordAlgebra.IsComulSquare k B₀ ∧
      CompletedChordAlgebra.IsComulSquare k b₀ ∧
      circleClosure k b₀ = Ring.inverse (ParenthesizedDiagram.humpValue Φ) ∧
      IsRingPieces Subtype.val p₀
        (StrandChord.Plat.order D.platPerm (fun c => D.pairBelow (p c)) c) ∧
      ∀ d, circleClass k (m + 1) (zeroFramedValue D Φ d : Space k (m + 1)) =
        edgesValue StrandChord.Plat.isUp comp
          (StrandChord.Plat.order D.platPerm fun c => D.pairBelow (p c)) d
          (CompletedChordAlgebra.pull k p₀ A₀ *
            ((pullU k cab (ringElement h pos)).val *
              CompletedChordAlgebra.pull k (beadOn q) b₀) *
            CompletedChordAlgebra.pull k p₀ B₀) := by
  intro comp p₀
  obtain ⟨a, b, cab, A, B, hne, hup, hua, hcomp, hca, hcb, hcab, hcab0, hA, hB, hA0, hB0, hAB,
      hsteps⟩ :=
    exists_left_steps_ringBundleLeft hl hwalk h p hp
  obtain ⟨hAsq, hBsq⟩ := hAB hΦ
  obtain ⟨q, hq, hqu⟩ : ∃ q, (q = a ∨ q = b) ∧ StrandChord.Plat.isUp q = false := by
    cases ha : StrandChord.Plat.isUp a
    exacts [⟨a, Or.inl rfl, ha⟩, ⟨b, Or.inr rfl, by simp [hup, ha]⟩]
  obtain ⟨s, hs, hsu⟩ := exists_downward_edge D p hp
  have hbase := D.isBase_pairBelow p hp
  set s' := Function.update s c q with hs'
  have hs'c : ∀ i, hbase.comp (s' i) = i := fun i => by
    by_cases hic : i = c
    · subst hic
      rw [hs', Function.update_self]
      exact (hcomp q).2 hq
    · rw [hs', Function.update_of_ne hic]
      exact hs i
  have hs'u : ∀ i, StrandChord.Plat.isUp (s' i) = false := fun i => by
    by_cases hic : i = c
    · subst hic
      rwa [hs', Function.update_self]
    · rw [hs', Function.update_of_ne hic]
      exact hsu i
  obtain ⟨β, hβ0, hβ, hzero⟩ := exists_beads_circleClass_zeroFramedValue D h p hp hs'c hs'u
  have hν := (ParenthesizedDiagram.isComulSquare_humpValue h.component_zero hΦ).ringInverse
    (ParenthesizedDiagram.humpValue_apply_zero h.component_zero)
  have hβsq : ∀ i, CompletedChordAlgebra.IsComulSquare k (β i) := fun i => by
    rw [← isComulSquare_circleClosure_iff, hβ i,
      Space.Completed.mul_eq_connectedSum]
    exact (isComulSquare_framingSeries _).connectedSum (hν.pow _) 0
  have hβc : circleClosure k (β c) = Ring.inverse (ParenthesizedDiagram.humpValue Φ) := by
    rw [hβ c, selfWrithe_ringBundleLeft hl hwalk, numMaxima_eq_one_of_comp p hp hup hcomp]
    simp [framingSeries_zero]
  -- the beads of the other circles go to the lower series
  set others := (((List.finRange (m + 1)).erase c).map fun i =>
    CompletedChordAlgebra.pull k (beadOn (s' i)) (β i)).prod with hothers
  have hbeads : beads s' β = CompletedChordAlgebra.pull k (beadOn q) (β c) * others := by
    have hperm := List.perm_cons_erase (List.mem_finRange c)
    have hcomm : ∀ l : List (Fin (m + 1)), (l.map fun i =>
        CompletedChordAlgebra.pull k (beadOn (s' i)) (β i)).Pairwise Commute := fun l =>
      List.pairwise_map.2 (List.pairwise_of_forall fun _ _ =>
        CompletedChordAlgebra.commute_pull_beadOn _ _ _)
    have hprod := List.Perm.prod_eq'
      (hperm.map fun i => CompletedChordAlgebra.pull k (beadOn (s' i)) (β i)) (hcomm _)
    rw [List.map_cons, List.prod_cons] at hprod
    rw [beads, hothers, hprod, hs', Function.update_self]
  have hB' : CompletedChordAlgebra.SupportedOn k {e | comp e ≠ c} (B * others) := by
    refine hB.mul (supportedOn_list_prod fun X hX => ?_)
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hX
    have hic : i ≠ c := ((List.nodup_finRange _).mem_erase_iff.1 hi).1
    refine (CompletedChordAlgebra.supportedOn_pull_beadOn _ _).mono fun e he => ?_
    rw [Set.mem_singleton_iff.1 he]
    exact fun e' => hic ((hs'c i).symm.trans e')
  have hothers0 : component (ChordAlgebra.degreePart k (Fin (2 * D.maxima))) 0 others = 1 :=
    component_zero_list_prod fun X hX => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hX
      exact CompletedChordAlgebra.component_zero_pull_eq_one k _ (hβ0 i)
  have hotherssq : CompletedChordAlgebra.IsComulSquare k others :=
    CompletedChordAlgebra.IsComulSquare.list_prod fun X hX => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hX
      exact (hβsq i).pull _
  -- series without ends on the ring come from the edges off it
  have hrestrict : ∀ X, CompletedChordAlgebra.SupportedOn k {e | comp e ≠ c} X →
      CompletedChordAlgebra.pull k p₀
        (CompletedChordAlgebra.pull k (fun z : {e // comp e ≠ c} => some z.1) X) = X :=
    fun X hX => by
      rw [CompletedChordAlgebra.pull_pull]
      refine pull_eq_self_of_supportedOn (fun i j hj => ?_) hX
      simp only [p₀]
      by_cases hic : comp i ≠ c
      · simp [dif_pos hic]
      · rw [dif_neg hic]
        exact iff_of_false nofun fun e => hic (e ▸ hj)
  have hcut : Jacobi.IsCutting (StrandChord.Plat.order D.platPerm fun c => D.pairBelow (p c)) :=
    ⟨hbase.nodup_order, fun i j hij e hei hej =>
      hij (((hbase.mem_order_iff e i).1 hei).symm.trans ((hbase.mem_order_iff e j).1 hej)),
      fun e => ⟨hbase.comp e, (hbase.mem_order_iff e _).2 rfl⟩⟩
  refine ⟨a, b, q, cab,
    CompletedChordAlgebra.pull k (fun z : {e // comp e ≠ c} => some z.1) A,
    CompletedChordAlgebra.pull k (fun z : {e // comp e ≠ c} => some z.1) (B * others), β c,
    hne, hup, hua, hcomp, hca, hcb, hcab, hcab0, hq, hqu,
    CompletedChordAlgebra.component_zero_pull_eq_one k _ hA0,
    CompletedChordAlgebra.component_zero_pull_eq_one k _
      (by rw [component_zero_mul, hB0, hothers0, one_mul]),
    hβ0 c, hAsq.pull _, (hBsq.mul hotherssq).pull _, hβsq c, hβc,
    isRingPieces_offRing hcut (fun e => (hbase.mem_order_iff e _).2 rfl) c, fun d => ?_⟩
  rw [hzero, hrestrict A hA, hrestrict _ hB', hbeads, hsteps]
  refine congrArg _ ?_
  have hc := CompletedChordAlgebra.commute_pull_beadOn q (β c) B
  simp only [mul_assoc]
  rw [← mul_assoc B, hc.eq, mul_assoc]

end Edges

end SkeinStructure.LoopExpansion

end
