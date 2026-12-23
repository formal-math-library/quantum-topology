import Canon.Lemmas.WFoam.StrandMap.Reword
import Canon.Lemmas.WFoam.ArrowCoproductOps
import Canon.Lemmas.WFoam.ArrowCoproductJuxt
import Canon.Lemmas.WFoam.ArrowCoproductRel

/-!
# Arrow diagrams on strands inserted in a frame

A *frame* with `n` slots is a diagram whose marks, apart from wens, are `Mark.over i` for
`i < n`, each once. A diagram on `n` strands is inserted in a frame by writing the word of its
strand `i` in the place of the slot `i`. This respects TC, 4T and RI, so it gives a linear map
`WFoamB.ArrowSpace.fill K o F : 𝒜ˢʷ(↑ₙ) → Raw`, which turns joining of strands into joining of
slots (`WFoamB.ArrowSpace.fill_regroup`) and commutes with disjoint unions and with the action
of wiring diagrams.

## Main definitions

* `WFoamB.Diagram.IsFrame`, `WFoamB.Diagram.regroup`.
* `WFoamB.StrandDiagram.fillIn`, `WFoamB.ArrowSpace.fill`.
-/

namespace WFoamB

open Diagram

/-- A letter of a strand diagram as a mark. -/
def endMark : ℕ ⊕ ℕ → Mark :=
  Sum.elim Mark.over Mark.under

theorem endMark_injective : Function.Injective endMark := by
  rintro (a | a) (b | b) h <;> cases h <;> rfl

theorem endMark_ne_wen (x : ℕ ⊕ ℕ) : endMark x ≠ Mark.wen := by
  rcases x with a | a <;> intro h <;> cases h

theorem map_endMark (σ : ℕ → ℕ) (x : ℕ ⊕ ℕ) :
    Mark.map σ (endMark x) = endMark (Sum.map σ σ x) := by
  cases x <;> rfl

namespace Diagram

variable {σ : Type} {n m : ℕ}

/-- The word that replaces a mark when the slot `i` is replaced by the word `w i`. -/
def slotWord (w : Fin n → List Mark) : Mark → List Mark
  | Mark.over i => if h : i < n then w ⟨i, h⟩ else []
  | Mark.under _ => []
  | Mark.wen => [Mark.wen]

/-- A frame with `n` slots: its ends are those of a skeleton and its marks, apart from the
wens, are the tails `0, …, n - 1`. -/
def IsFrame (F : Diagram Unit) (n : ℕ) : Prop :=
  F.HasSkeleton ∧ F.chords.length = n ∧
    (F.marks.filter fun x => x ≠ Mark.wen).Perm ((List.range n).map Mark.over)

/-- The frame in which the slot `q` is replaced by the slots of the list `g q`. -/
def regroup (g : Fin m → List (Fin n)) (F : Diagram Unit) : Diagram Unit :=
  F.reword (fun w => w.flatMap (slotWord fun q => (g q).map fun i => Mark.over i.1))
    (List.replicate n ())

/-- A frame has no head and no slot beyond its number of slots. -/
theorem IsFrame.eq_over {F : Diagram Unit} (hF : F.IsFrame n) {x : Mark} (hx : x ∈ F.marks)
    (hw : x ≠ Mark.wen) : ∃ i : Fin n, x = Mark.over i.1 := by
  have h := hF.2.2.mem_iff.1 (List.mem_filter.2 ⟨hx, decide_eq_true hw⟩)
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
  exact ⟨⟨i, List.mem_range.1 hi⟩, rfl⟩

/-- The marks, apart from the wens, of a frame with substituted slots. -/
theorem IsFrame.filter_flatMap_perm {F : Diagram Unit} (hF : F.IsFrame n)
    (w : Fin n → List Mark) (hw : ∀ i, ∀ x ∈ w i, x ≠ Mark.wen) :
    ((F.marks.flatMap (slotWord w)).filter fun x => x ≠ Mark.wen).Perm
      ((List.finRange n).flatMap w) := by
  rw [List.filter_flatMap]
  have h1 : F.marks.flatMap (fun x => (slotWord w x).filter fun x => x ≠ Mark.wen) =
      (F.marks.filter fun x => x ≠ Mark.wen).flatMap (slotWord w) := by
    induction F.marks with
    | nil => rfl
    | cons x l ih =>
      rw [List.flatMap_cons, ih, List.filter_cons]
      rcases ArrowFlow.mark_cases x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
      · rw [if_pos (decide_eq_true fun h => by cases h), List.flatMap_cons]
        congr 1
        rw [List.filter_eq_self]
        intro z hz
        change z ∈ (if h : i < n then w ⟨i, h⟩ else []) at hz
        split_ifs at hz with hi
        · exact decide_eq_true (hw _ z hz)
        · simp at hz
      · rw [if_pos (decide_eq_true fun h => by cases h), List.flatMap_cons]
        rfl
      · rw [if_neg (by simp)]
        rfl
  rw [h1]
  refine (hF.2.2.flatMap_right _).trans (List.Perm.of_eq ?_)
  rw [List.flatMap_map, ← List.map_coe_finRange_eq_range, List.flatMap_map]
  exact List.flatMap_congr fun i _ => by
    change (if h : i.1 < n then w ⟨i.1, h⟩ else []) = w i
    rw [dif_pos i.2]

/-- Gluing tangle ends in pairs keeps the marks. -/
theorem marks_contractLast_perm (k : ℕ) : ∀ (l : ℕ) (d : Diagram σ),
    (contractLast k l d).marks.Perm d.marks
  | 0, d => List.Perm.refl _
  | l + 1, d => by
    refine (marks_contractLast_perm k l _).trans ?_
    unfold contract
    split_ifs
    · have h : ∀ (e : Diagram σ) (j : ℕ), (e.setEnds j).marks = e.marks := fun _ _ => rfl
      rw [h, marks_mapEnds']
      exact (marks_fuse_perm _ _).trans (List.Perm.of_eq (marks_mapEnds' _ _))
    · exact List.Perm.refl _

/-- The action of a wiring diagram keeps the marks. -/
theorem filter_marks_rewire_perm {ins : List (List Bool)} {out : List Bool}
    (W : WiringDiagram ins out) (d : Diagram σ) :
    ((Diagram.rewire W d).marks.filter fun x => x ≠ Mark.wen).Perm
      (d.marks.filter fun x => x ≠ Mark.wen) := by
  unfold Diagram.rewire
  split_ifs
  · refine ((marks_contractLast_perm _ _ _).filter _).trans
      ((filter_marks_juxt_perm _ _).trans (List.Perm.of_eq ?_))
    have h0 : ((ofWiring W : Diagram σ).marks.filter fun x => x ≠ Mark.wen) = [] :=
      List.eq_nil_iff_forall_not_mem.2 fun x hx => by
        have hv := (valid_ofWiring (σ := σ) W).2.mem_iff.1 hx
        simp [ofWiring] at hv
    rw [h0, List.nil_append]
    refine (List.map_congr_left fun x _ => ?_).trans (List.map_id _)
    rcases ArrowFlow.mark_cases x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl <;> rfl
  · exact List.Perm.refl _

theorem marks_reword' (φ : Mark → List Mark) {τ : Type} (cs : List τ) (F : Diagram σ) :
    (F.reword (fun w => w.flatMap φ) cs).marks = F.marks.flatMap φ := by
  unfold marks
  rw [words_reword]
  induction F.words with
  | nil => rfl
  | cons w l ih => rw [List.map_cons, List.flatten_cons, List.flatten_cons, ih, List.flatMap_append]

/-- Replacing slots by slots gives a frame. -/
theorem IsFrame.regroup {F : Diagram Unit} (hF : F.IsFrame m) {g : Fin m → List (Fin n)}
    (hg : IsRewiring g) : (F.regroup g).IsFrame n := by
  refine ⟨?_, by simp [Diagram.regroup], ?_⟩
  · unfold HasSkeleton
    rw [Diagram.regroup, strandEnds_reword]
    exact hF.1
  · rw [Diagram.regroup, marks_reword']
    refine (hF.filter_flatMap_perm _ ?_).trans ?_
    · intro i x hx
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      exact fun h => by cases h
    · rw [← List.map_flatMap, ← List.map_coe_finRange_eq_range, List.map_map]
      exact List.Perm.map _ hg

/-- Substituting twice is substituting the composite. -/
theorem flatMap_slotWord_slotWord {g : Fin m → List (Fin n)} (w : Fin n → List Mark) (x : Mark) :
    (slotWord (fun q => (g q).map fun i => Mark.over i.1) x).flatMap (slotWord w) =
      slotWord (fun q => (g q).flatMap w) x := by
  rcases ArrowFlow.mark_cases x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
  · change (if h : i < m then _ else []).flatMap _ = if h : i < m then _ else []
    split_ifs with hi
    · rw [List.flatMap_map]
      exact List.flatMap_congr fun j _ => by
        change (if h : j.1 < n then w ⟨j.1, h⟩ else []) = w j
        rw [dif_pos j.2]
    · rfl
  · rfl
  · change [Mark.wen].flatMap _ = [Mark.wen]
    rw [List.flatMap_cons, List.flatMap_nil]
    rfl

end Diagram

/-! ### Inserting a diagram on strands -/

namespace StrandDiagram

variable {n m : ℕ}

/-- The arrow diagram in which strand `i` of `D` is written in the slot `i` of `F`. -/
def fillIn (F : Diagram Unit) (D : StrandDiagram n) : Diagram Unit :=
  F.reword (fun w => w.flatMap (slotWord fun i => (D.1 i).map endMark))
    (List.replicate D.degree ())

theorem chords_fillIn (F : Diagram Unit) (D : StrandDiagram n) :
    (D.fillIn F).chords.length = D.degree := by
  simp [fillIn]

/-- A diagram on strands in a frame is a valid arrow diagram. -/
theorem valid_fillIn {F : Diagram Unit} (hF : F.IsFrame n) (D : StrandDiagram n) :
    (D.fillIn F).Valid := by
  refine ⟨?_, ?_⟩
  · rw [fillIn, Diagram.strandEnds_reword]
    exact hF.1
  · rw [chords_fillIn, fillIn, Diagram.marks_reword']
    refine (hF.filter_flatMap_perm _ ?_).trans ?_
    · intro i x hx
      obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
      exact endMark_ne_wen e
    · rw [← List.map_flatMap]
      refine ((show (List.finRange n).flatMap D.1 = ArrowWord.ends D.1 from rfl) ▸
        D.2.map endMark).trans (List.Perm.of_eq ?_)
      rw [List.map_flatMap]
      rfl

/-- Moving an end of a diagram in a frame is moving the mark. -/
theorem fillIn_reattach (F : Diagram Unit) (D : StrandDiagram n)
    {x y : ℕ ⊕ ℕ} (hx : x ∈ ArrowWord.ends D.1) (hy : y ∈ ArrowWord.ends D.1) (hne : x ≠ y)
    (b : Bool) :
    (D.reattach x y b).fillIn F =
      ArrowRel.reattach (D.fillIn F) (endMark x) (endMark y) b := by
  have hd : (D.reattach x y b).degree = D.degree := by
    unfold degree
    rw [reattach_val D hx hy hne]
    exact (ArrowWord.isValid_move D.2 hx hy hne b).1
  unfold ArrowRel.reattach fillIn
  rw [bindMarks_eq_reword, Diagram.reword_reword, Diagram.chords_reword, hd, reattach_val D hx hy hne]
  refine Diagram.reword_congr (fun w _ => ?_) _
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun z _ => ?_
  rcases ArrowFlow.mark_cases z with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
  · change (if h : i < n then _ else []) = (if h : i < n then _ else []).flatMap _
    by_cases hi : i < n
    · rw [dif_pos hi, dif_pos hi, List.map_flatMap, List.flatMap_map]
      refine List.flatMap_congr fun e _ => ?_
      simp only [ArrowWord.move, endMark_injective.eq_iff]
      cases b <;> split_ifs <;> simp_all
    · rw [dif_neg hi, dif_neg hi]
      rfl
  · rfl
  · change [Mark.wen] = [Mark.wen].flatMap _
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, if_neg (endMark_ne_wen x).symm,
      if_neg (endMark_ne_wen y).symm]

/-- Renumbering the arrows of a diagram in a frame is renumbering the arrows. -/
theorem fillIn_rename (F : Diagram Unit) {D D' : StrandDiagram n} (σ : ℕ → ℕ)
    (h : D'.1 = ArrowWord.rename σ D.1) :
    D'.fillIn F = (D.fillIn F).mapMarks (Mark.map σ) := by
  have hd : D'.degree = D.degree := by
    unfold degree ArrowWord.degree ArrowWord.ends
    rw [h]
    simp [ArrowWord.rename, List.length_flatMap]
  unfold fillIn
  rw [mapMarks_eq_reword, Diagram.reword_reword, Diagram.chords_reword, hd]
  refine Diagram.reword_congr (fun w _ => ?_) _
  rw [List.map_flatMap]
  refine List.flatMap_congr fun z _ => ?_
  rcases ArrowFlow.mark_cases z with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
  · change (if h : i < n then _ else []) = (if h : i < n then _ else []).map _
    split_ifs with hi
    · rw [h]
      simp only [ArrowWord.rename, List.map_map]
      exact List.map_congr_left fun e _ => (map_endMark σ e).symm
    · rfl
  · rfl
  · rfl

/-- Joining strands is joining slots. -/
theorem fillIn_reword {g : Fin m → List (Fin n)} (hg : IsRewiring g) (F : Diagram Unit)
    (D : StrandDiagram n) : (D.reword g).fillIn F = D.fillIn (F.regroup g) := by
  unfold fillIn Diagram.regroup
  rw [Diagram.reword_reword, degree_reword hg, reword_val hg]
  refine Diagram.reword_congr (fun w _ => ?_) _
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun z _ => ?_
  rw [flatMap_slotWord_slotWord]
  simp only [List.map_flatMap]

/-- Two frames side by side receive two diagrams side by side. -/
theorem fillIn_juxt {p q : ℕ} {F₁ F₂ : Diagram Unit} (h₁ : F₁.IsFrame p)
    (D : StrandDiagram p) (E : StrandDiagram q) :
    (D.tensor E).fillIn (Diagram.juxt F₁ F₂) = Diagram.juxt (D.fillIn F₁) (E.fillIn F₂) := by
  have e1 : ∀ x ∈ F₁.marks, slotWord (fun i => ((D.tensor E).1 i).map endMark) x =
      slotWord (fun i => (D.1 i).map endMark) x := by
    intro x hx
    by_cases hw : x = Mark.wen
    · subst hw; rfl
    · obtain ⟨i, rfl⟩ := h₁.eq_over hx hw
      change (if h : i.1 < p + q then _ else []) = if h : i.1 < p then _ else []
      rw [dif_pos (by omega), dif_pos i.2, tensor_val]
      rw [show (⟨i.1, by omega⟩ : Fin (p + q)) = Fin.castAdd q i from rfl]
      simp only [Fin.addCases_left]
  have e2 : ∀ x, slotWord (fun i => ((D.tensor E).1 i).map endMark)
      (Mark.map (· + F₁.chords.length) x) =
      (slotWord (fun i => (E.1 i).map endMark) x).map (Mark.map (· + D.degree)) := by
    intro x
    rcases ArrowFlow.mark_cases x with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
    · change (if h : i + F₁.chords.length < p + q then _ else []) =
        (if h : i < q then _ else []).map _
      rw [h₁.2.1]
      by_cases hi : i < q
      · rw [dif_pos (by omega), dif_pos hi, tensor_val]
        rw [show (⟨i + p, by omega⟩ : Fin (p + q)) = Fin.natAdd p ⟨i, hi⟩ from
          Fin.ext (by simp [Nat.add_comm])]
        simp only [Fin.addCases_right]
        simp only [List.map_map]
        exact List.map_congr_left fun e _ => (map_endMark _ e).symm
      · rw [dif_neg (by omega), dif_neg hi]
        rfl
    · rfl
    · rfl
  unfold fillIn Diagram.juxt
  simp only [Diagram.reword, strands_mk, loops_mk, ends_mk, vertices_mk, caps_mk, chords_mk,
    degree_tensor, List.replicate_add, List.map_append, List.map_map, List.length_replicate]
  congr 2
  · refine List.map_congr_left fun s hs => ?_
    rw [List.flatMap_congr fun x hx => e1 x (mem_marks_of_mem_words
      (List.mem_append_left _ (List.mem_map.2 ⟨s, hs, rfl⟩)) hx)]
  · refine List.map_congr_left fun s _ => ?_
    simp only [Function.comp_apply, List.flatMap_map, List.map_flatMap]
    exact Prod.ext rfl (Prod.ext (List.flatMap_congr fun x _ => e2 x) rfl)
  · refine List.map_congr_left fun w hw => ?_
    exact List.flatMap_congr fun x hx => e1 x (mem_marks_of_mem_words
      (List.mem_append_right _ hw) hx)
  · refine List.map_congr_left fun w _ => ?_
    simp only [Function.comp_apply, List.flatMap_map, List.map_flatMap]
    exact List.flatMap_congr fun x _ => e2 x

/-- The action of a wiring diagram on a filled frame fills the wired frame. -/
theorem rewire_fillIn {ins : List (List Bool)} {out : List Bool} (W : WiringDiagram ins out)
    (F : Diagram Unit) (D : StrandDiagram n) :
    Diagram.rewire W (D.fillIn F) = D.fillIn (Diagram.rewire W F) :=
  rewire_reword _ _ List.flatMap_nil (fun _ _ => List.flatMap_append) W F

end StrandDiagram

namespace ArrowSpace

open StrandDiagram

variable (K : Type*) [Field K] (o : Bool) {n m : ℕ}

theorem respects_fillIn {F : Diagram Unit} (hF : F.IsFrame n) :
    ArrowAlgebra.Respects K fun D : StrandDiagram n => of K o (D.fillIn F) := by
  have hm : ∀ (D : StrandDiagram n) (x : ℕ ⊕ ℕ), Sum.elim id id x < D.degree →
      x ∈ ArrowWord.ends D.1 := fun D x h => (ArrowWord.IsValid.mem_ends D.2 x).2 h
  have hz : ∀ {ts : List (ℤ × Diagram Unit)}, ArrowRel.formalSum K ts ∈ ideal K o →
      (ts.map fun t => (t.1 : K) • of K o t.2).sum = 0 := fun h => by
    rw [← mk_formalSum]
    exact (Submodule.Quotient.mk_eq_zero _).2 h
  refine ⟨fun D D' σ h => ?_, fun D a b ha hb hab => ?_, fun D a b ha hb hab => ?_,
    fun D a ha => ?_⟩
  · exact of_eq_of_rename o (valid_fillIn hF D) (valid_fillIn hF D') σ (fillIn_rename F σ h)
  all_goals have hd := chords_fillIn F D
  · have e := fun β => fillIn_reattach F D (hm D (Sum.inl a) ha) (hm D (Sum.inl b) hb)
      (fun h => hab (Sum.inl.inj h)) β
    have h := hz (subset_ideal K o (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
      ⟨_, a, b, valid_fillIn hF D, Finset.mem_range.2 (by rwa [hd]),
        Finset.mem_range.2 (by rwa [hd]), hab, Or.inl rfl⟩)))))))
    simp only [ArrowAlgebra.sumTerms, StrandDiagram.tcTerms, ArrowRel.tcTerms, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, e] at h ⊢
    exact h
  · have e1 := fun β => fillIn_reattach F D (hm D (Sum.inr a) ha) (hm D (Sum.inl b) hb)
      Sum.inr_ne_inl β
    have e2 := fun β => fillIn_reattach F D (hm D (Sum.inr a) ha) (hm D (Sum.inr b) hb)
      (fun h => hab (Sum.inr.inj h)) β
    have h := hz (subset_ideal K o (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
      ⟨_, a, b, valid_fillIn hF D, Finset.mem_range.2 (by rwa [hd]),
        Finset.mem_range.2 (by rwa [hd]), hab, Or.inr rfl⟩)))))))
    simp only [ArrowAlgebra.sumTerms, StrandDiagram.fourTTerms, ArrowRel.fourTTerms,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, e1, e2] at h ⊢
    exact h
  · have e := fun β => fillIn_reattach F D (hm D (Sum.inr a) ha) (hm D (Sum.inl a) ha)
      Sum.inr_ne_inl β
    have h := hz (subset_ideal K o (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
      ⟨rfl, _, a, valid_fillIn hF D, Finset.mem_range.2 (by rwa [hd]), rfl⟩))))))
    simp only [ArrowAlgebra.sumTerms, StrandDiagram.riTerms, ArrowRel.riTerms, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, e] at h ⊢
    exact h

open Classical in
/-- A diagram on strands inserted in the frame `F`, linearly; zero when `F` is no frame with
`n` slots. -/
noncomputable def fill (F : Diagram Unit) : ArrowAlgebra K n →ₗ[K] Raw K o :=
  if h : F.IsFrame n then ArrowAlgebra.lift _ (respects_fillIn K o h) else 0

theorem fill_of {F : Diagram Unit} (hF : F.IsFrame n) (D : StrandDiagram n) :
    fill K o F (ArrowAlgebra.of K D) = of K o (D.fillIn F) := by
  unfold fill
  rw [dif_pos hF, ArrowAlgebra.lift_of]

/-- Joining strands is joining slots. -/
theorem fill_regroup {F : Diagram Unit} (hF : F.IsFrame m) {g : Fin m → List (Fin n)}
    (hg : IsRewiring g) (x : ArrowAlgebra K n) :
    fill K o (F.regroup g) x = fill K o F (ArrowAlgebra.reword K g hg x) := by
  induction x using ArrowAlgebra.induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof c D =>
    simp only [map_smul, ArrowAlgebra.reword_of, fill_of K o (hF.regroup hg), fill_of K o hF,
      fillIn_reword hg]

theorem isFrame_juxt {p q : ℕ} {F₁ F₂ : Diagram Unit} (h₁ : F₁.IsFrame p) (h₂ : F₂.IsFrame q) :
    (Diagram.juxt F₁ F₂).IsFrame (p + q) := by
  refine ⟨(hasSkeleton_juxt_iff_right h₁.1 F₂).2 h₂.1, ?_, ?_⟩
  · rw [chords_juxt, List.length_append, h₁.2.1, h₂.2.1]
  · refine (filter_marks_juxt_perm F₁ F₂).trans ((h₁.2.2.append (h₂.2.2.map _)).trans
      (List.Perm.of_eq ?_))
    rw [List.range_add, List.map_append, List.map_map, List.map_map, h₁.2.1]
    congr 1
    exact List.map_congr_left fun i _ => by simp [Mark.map, Nat.add_comm]

/-- Two frames side by side receive elements side by side. -/
theorem fill_juxt {p q : ℕ} {F₁ F₂ : Diagram Unit} (h₁ : F₁.IsFrame p) (h₂ : F₂.IsFrame q)
    (x : ArrowAlgebra K p) (y : ArrowAlgebra K q) :
    fill K o (Diagram.juxt F₁ F₂) (ArrowAlgebra.tensor K x y) =
      juxt K o (fill K o F₁ x) (fill K o F₂ y) := by
  induction x using ArrowAlgebra.induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hof c D =>
    induction y using ArrowAlgebra.induction_of with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hof e E =>
      simp only [map_smul, LinearMap.smul_apply, ArrowAlgebra.tensor_of,
        fill_of K o (isFrame_juxt h₁ h₂), fill_of K o h₁, fill_of K o h₂,
        juxt_of K o (valid_fillIn h₁ D) (valid_fillIn h₂ E), fillIn_juxt h₁]

theorem isFrame_rewire {F : Diagram Unit} (hF : F.IsFrame n) {ins : List (List Bool)}
    {out : List Bool} (W : WiringDiagram ins out) : (Diagram.rewire W F).IsFrame n := by
  -- the skeleton is that of the wired diagram without marks
  have hb : ((StrandDiagram.empty n).fillIn F).Valid := valid_fillIn hF _
  unfold fillIn at hb
  have h1 := hb.rewire W
  rw [rewire_reword _ _ List.flatMap_nil (fun _ _ => List.flatMap_append) W F] at h1
  refine ⟨?_, ?_, ?_⟩
  · have h2 := h1.1
    rwa [strandEnds_reword] at h2
  · rw [chords_rewire, hF.2.1]
  · exact (filter_marks_rewire_perm W F).trans hF.2.2

/-- The action of a wiring diagram on an inserted element. -/
theorem fill_rewire {F : Diagram Unit} (hF : F.IsFrame n) {ins : List (List Bool)}
    {out : List Bool} (W : WiringDiagram ins out) (x : ArrowAlgebra K n) :
    fill K o (Diagram.rewire W F) x = rewire K o W (fill K o F x) := by
  induction x using ArrowAlgebra.induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | hof c D =>
    simp only [map_smul, fill_of K o (isFrame_rewire hF W), fill_of K o hF]
    congr 1
    rw [← rewire_fillIn]
    have hv := valid_fillIn hF D
    rw [of, of, rewire_mk, rewireLin, Finsupp.linearCombination_single, one_smul]
    unfold guard
    rw [if_pos hv, if_pos (by simpa using hv.rewire W), mk_formalSum]
    simp [of]

end ArrowSpace

end WFoamB
