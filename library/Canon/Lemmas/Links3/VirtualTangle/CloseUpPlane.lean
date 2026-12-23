/-
The closures of plane tangle diagrams with four ends and of virtual tangle diagrams.
-/
import Canon.Diagram.Rational
import Canon.Lemmas.Diagram.Raw.SaddleSmoothing
import Canon.Lemmas.Links3.VirtualTangle.ArcEnds
import Canon.Lemmas.Links3.VirtualTangle.OfPD
import Canon.Lemmas.Links3.VirtualTangle.Wire
import Canon.Published3.VirtualTangle.CloseUp
import Canon.Published3.VirtualTangle.PlaneTangle

/-!
# Closures of plane tangle diagrams

The ends of a plane tangle diagram with four ends can be joined in two pairs of neighbours, which
gives its numerator and its denominator.  These are its closures as a virtual tangle diagram.

## Main results

* `Published3.Links.CloseUp.isIso_closeUp`: the closure of a plane tangle diagram.
* `Published3.Links.CloseUp.isIso_numerator` and `Published3.Links.CloseUp.isIso_denominator`.
-/

namespace Published3.Links.CloseUp

open BarNatan VirtualTangleDiagram Diagram

section Arcs

variable {n : ℕ} (A : ArcDiagram (Fin n) (fun _ => 4) 4) {b : Fin 4 → Fin 4} (hb : ∀ q, b (b q) = q)
  (hb' : ∀ q, b q ≠ q)

/-- The marked points of a diagram that is closed up. -/
abbrev Point (n : ℕ) : Type :=
  ArcDiagram.SubstEnd (Fin 1) (fun _ => 4) 0 (fun _ => Fin n) fun _ _ => 4

/-- The marked points of the diagram, in its closure. -/
def inner (x : ArcEnd (Fin n) (fun _ => 4) 4) : Point n := Sum.inr ⟨0, x⟩

/-- The ends of the outer arcs. -/
def outer (n : ℕ) (q : Fin 4) : Point n := Sum.inl (Sum.inr ⟨0, q⟩)

/-- The arcs of the diagram and the outer arcs. -/
abbrev arc : Point n → Point n :=
  ArcDiagram.substArc (outerArcs b hb hb') fun _ : Fin 1 => A

/-- The seam between the diagram and the outer arcs. -/
abbrev seam : Point n → Point n := ArcDiagram.substSeam

/-- The curves made of the arcs of the diagram and the outer arcs. -/
abbrev curves : Setoid (Point n) :=
  curveSetoid (ArcDiagram.substArc_involutive (outerArcs b hb hb') fun _ : Fin 1 => A)
    ArcDiagram.substSeam_involutive

/-- An outer arc leads from one of its ends to the other. -/
theorem arc_outer (q : Fin 4) : arc A hb hb' (outer n q) = outer n (b q) := rfl

/-- Two steps from an end lead along the outer arc and the next arc of the diagram. -/
theorem throughStep_throughStep (q : Fin 4) :
    throughStep (arc A hb hb') seam (throughStep (arc A hb hb') seam (inner (Sum.inl q))) =
      inner (A.pair (Sum.inl (b q))) := by
  have h₁ : throughStep (arc A hb hb') seam (inner (Sum.inl q)) = outer n (b q) :=
    (if_neg Sum.inl_ne_inr).trans rfl
  rw [h₁]
  exact (if_neg Sum.inr_ne_inl).trans rfl

/-- The curve through an outer arc, in a closure. -/
private def curve (q : Fin 4) : Quotient (curves A hb hb') := Quotient.mk _ (outer n q)

/-- A curve without a free end. -/
private def IsClosed (c : Quotient (curves A hb hb')) : Prop :=
  ∀ x, Quotient.mk (curves A hb hb') x = c → seam x ≠ x

/-- The two ends of an outer arc lie on one curve. -/
private theorem curve_apply (q : Fin 4) : curve A hb hb' (b q) = curve A hb hb' q :=
  (Quotient.sound (curveSetoid_apply_arc _ _ (outer n q))).symm

/-- The end of an outer arc lies on one curve with the end of the diagram. -/
private theorem mk_inner (q : Fin 4) :
    Quotient.mk (curves A hb hb') (inner (Sum.inl q)) = curve A hb hb' q :=
  (Quotient.sound (curveSetoid_apply_seam _ _ (outer n q))).symm

/-- The two ends of an arc of the diagram lie on one curve. -/
private theorem mk_inner_pair (x : ArcEnd (Fin n) (fun _ => 4) 4) :
    Quotient.mk (curves A hb hb') (inner (A.pair x)) = Quotient.mk _ (inner x) :=
  (Quotient.sound (curveSetoid_apply_arc _ _ (inner x))).symm

/-- A property that is passed on along arcs and through the seam holds on a whole curve. -/
private theorem of_mk_eq {f : Point n → Prop} (h₁ : ∀ z, f z → f (arc A hb hb' z))
    (h₂ : ∀ z, f z → f (seam z)) {x y : Point n}
    (h : Quotient.mk (curves A hb hb') x = Quotient.mk (curves A hb hb') y) (hx : f x) : f y := by
  have ha := ArcDiagram.substArc_involutive (outerArcs b hb hb') fun _ : Fin 1 => A
  have hs := ArcDiagram.substSeam_involutive (ι := Fin 1) (ks := fun _ => 4) (k := 0)
    (κ := fun _ => Fin n) (ls := fun _ _ => 4)
  have key := curveSetoid_eq_of_forall ha hs f
    (fun z => propext ⟨fun h => ha z ▸ h₁ _ h, h₁ z⟩)
    (fun z => propext ⟨fun h => hs z ▸ h₂ _ h, h₂ z⟩) (Quotient.exact h)
  exact key ▸ hx

/-- Half a turn at a crossing. -/
private def turn (i : Fin 4) : Fin 4 := i + 2

private theorem turn_turn : ∀ i, turn (turn i) = i := by decide

private theorem turn_ne : ∀ i, turn i ≠ i := by decide

/-- Among four different ends every end occurs. -/
private theorem mem_of_nodup : ∀ p p' r r' : Fin 4, [p, p', r, r'].Nodup →
    ∀ q, q = p ∨ q = p' ∨ q = r ∨ q = r' := by decide

variable {p p' r r' : Fin 4} (hp : b p = p') (hr : b r = r') (hd : [p, p', r, r'].Nodup)
include hp hr hd

/-- **The arcs of a closure.**  From a dart at a crossing one comes to the partner that it has after
the two pairs of ends are cut out of the arcs of the diagram. -/
theorem through_inner {y y' : Σ _ : Fin n, Fin 4}
    (h : detach (detach A.pair (Sum.inl p) (Sum.inl p')) (Sum.inl r) (Sum.inl r') (Sum.inr y) =
      Sum.inr y') :
    through (arc A hb hb') seam (inner (Sum.inr y)) = inner (Sum.inr y') := by
  let S : ArcEnd (Fin n) (fun _ => 4) 4 → ArcEnd (Fin n) (fun _ => 4) 4 :=
    Sum.map b fun x => ⟨x.1, turn x.2⟩
  have hS : Function.Involutive S := by
    rintro (q | ⟨c, i⟩)
    · exact congrArg Sum.inl (hb q)
    · exact congrArg (fun j => (Sum.inr ⟨c, j⟩ : ArcEnd (Fin n) (fun _ => 4) 4)) (turn_turn i)
  have hS' : ∀ x, S x ≠ x := by
    rintro (q | ⟨c, i⟩) hx
    · exact hb' q (Sum.inl_injective hx)
    · exact turn_ne i (eq_of_heq (Sigma.mk.inj (Sum.inr_injective hx)).2)
  have hall := fun q => mem_of_nodup p p' r r' hd q
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hd
  obtain ⟨⟨h₁, h₂, h₃⟩, ⟨h₄, h₅⟩, h₆, -⟩ := hd
  have hinl : ∀ {q q' : Fin 4}, q ≠ q' → (Sum.inl q : ArcEnd (Fin n) (fun _ => 4) 4) ≠ Sum.inl q' :=
    fun hq h => hq (Sum.inl_injective h)
  have hmem : ∀ q, (Sum.inl q : ArcEnd (Fin n) (fun _ => 4) 4) = Sum.inl p ∨
      (Sum.inl q : ArcEnd (Fin n) (fun _ => 4) 4) = Sum.inl p' ∨
      (Sum.inl q : ArcEnd (Fin n) (fun _ => 4) 4) = Sum.inl r ∨
      (Sum.inl q : ArcEnd (Fin n) (fun _ => 4) 4) = Sum.inl r' := fun q => by
    simpa using hall q
  have hinv := ArcDiagram.substArc_involutive (outerArcs b hb hb') fun _ : Fin 1 => A
  have hthr : ∀ m, (throughStep (arc A hb hb') seam)^[m] (inner (A.pair (Sum.inr y))) =
      inner (Sum.inr y') → through (arc A hb hb') seam (inner (Sum.inr y)) = inner (Sum.inr y') :=
    fun m hm => through_eq_of_iterate hinv ArcDiagram.substSeam_involutive rfl m hm rfl
  have hSp : S (Sum.inl p) = Sum.inl p' := congrArg Sum.inl hp
  have hSr : S (Sum.inl r) = Sum.inl r' := congrArg Sum.inl hr
  have hstep := throughStep_throughStep A hb hb'
  rcases h₇ : A.pair (Sum.inr y) with q | y₁
  · have hq := hmem q
    rw [← h₇] at hq
    rcases h₈ : A.pair (Sum.inl (b q)) with q₂ | y₂
    · have h₉ : A.pair (S (A.pair (Sum.inr y))) = Sum.inl q₂ := by rw [h₇]; exact h₈
      have hq₂ := hmem q₂
      rw [← h₉] at hq₂
      have h' := detach_detach_eq_of_apply_mem A.pair_pair A.pair_ne hS hS' hSp hSr
        (hinl h₁) (hinl h₂) (hinl h₃) (hinl h₄) (hinl h₅) (hinl h₆) Sum.inr_ne_inl Sum.inr_ne_inl
        Sum.inr_ne_inl Sum.inr_ne_inl hq hq₂
      refine hthr 4 ?_
      rw [h₇, Function.iterate_succ_apply, Function.iterate_succ_apply, hstep, h₈,
        Function.iterate_succ_apply, Function.iterate_one, hstep]
      exact congrArg inner ((congrArg (fun x => A.pair (S x)) h₉).symm.trans (h'.symm.trans h))
    · have h₉ : A.pair (S (A.pair (Sum.inr y))) = Sum.inr y₂ := by rw [h₇]; exact h₈
      have hne : ∀ q, A.pair (S (A.pair (Sum.inr y))) ≠ Sum.inl q := fun q => by
        rw [h₉]
        exact Sum.inr_ne_inl
      have h' := detach_detach_eq_of_apply_notMem A.pair_pair A.pair_ne hS hSp hSr
        (hinl h₁) (hinl h₂) (hinl h₃) (hinl h₄) (hinl h₅) (hinl h₆) Sum.inr_ne_inl Sum.inr_ne_inl
        Sum.inr_ne_inl Sum.inr_ne_inl hq (hne _) (hne _) (hne _) (hne _)
      refine hthr 2 ?_
      rw [h₇, Function.iterate_succ_apply, Function.iterate_one, hstep, h₈]
      exact congrArg inner (h₉.symm.trans (h'.symm.trans h))
  · have h' : detach A.pair (Sum.inl p) (Sum.inl p') (Sum.inr y) = Sum.inr y₁ :=
      detach_of_pair A.pair_pair h₇ Sum.inr_ne_inl Sum.inr_ne_inl Sum.inr_ne_inl Sum.inr_ne_inl
    have h'' := detach_of_pair (detach_detach A.pair_pair (Sum.inl p) (Sum.inl p')) h'
      (a := Sum.inl r) (b := Sum.inl r') Sum.inr_ne_inl Sum.inr_ne_inl Sum.inr_ne_inl Sum.inr_ne_inl
    exact hthr 0 (congrArg inner (h₇.trans (h''.symm.trans h)))

/-- **The closed curves of a closure** are those that arise when the two pairs of ends are cut out
of the arcs of the diagram one after the other. -/
theorem card_substLoop :
    Fintype.card (ArcDiagram.SubstLoop (outerArcs b hb hb') fun _ : Fin 1 => A) =
      (if A.pair (Sum.inl p) = Sum.inl p' then 1 else 0) +
        if detach A.pair (Sum.inl p) (Sum.inl p') (Sum.inl r) = Sum.inl r' then 1 else 0 := by
  classical
  have hall := fun q => mem_of_nodup p p' r r' hd q
  have hinj : ∀ {q q' : Fin 4}, q ≠ q' → (Sum.inl q : ArcEnd (Fin n) (fun _ => 4) 4) ≠ Sum.inl q' :=
    fun hq h => hq (Sum.inl_injective h)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    and_true] at hd
  obtain ⟨⟨h₁, h₂, h₃⟩, ⟨h₄, h₅⟩, h₆, -⟩ := hd
  let g := curve A hb hb'
  let P := IsClosed A hb hb'
  have hgp : g p' = g p := hp ▸ curve_apply A hb hb' p
  have hgr : g r' = g r := hr ▸ curve_apply A hb hb' r
  have hcard : Fintype.card (ArcDiagram.SubstLoop (outerArcs b hb hb') fun _ : Fin 1 => A) =
      (({g p, g r} : Finset (Quotient (curves A hb hb'))).filter P).card := by
    have h0 : Nat.card (ArcDiagram.SubstLoop (outerArcs b hb hb') fun _ : Fin 1 => A) =
        Set.ncard {c : Quotient (curves A hb hb') | P c} := rfl
    rw [← Nat.card_eq_fintype_card, h0, ← Set.ncard_coe_finset, Finset.coe_filter]
    congr 1
    ext c
    refine ⟨fun hc => ⟨?_, hc⟩, And.right⟩
    obtain ⟨q, rfl⟩ : ∃ q, g q = c := by
      induction c using Quotient.inductionOn with
      | h z =>
        rcases z with (q | ⟨i, q⟩) | ⟨i, (q | y)⟩
        · exact q.elim0
        · exact ⟨q, by rw [Subsingleton.elim i 0]; rfl⟩
        · exact ⟨q, by rw [Subsingleton.elim i 0]; exact (mk_inner A hb hb' q).symm⟩
        · exact absurd rfl (hc _ rfl)
    rcases hall q with rfl | rfl | rfl | rfl <;> simp [hgp, hgr]
  -- a curve that meets a crossing is not closed
  have hopen : ∀ {q y}, A.pair (Sum.inl q) = Sum.inr y → ¬ P (g q) := fun {q y} h hP =>
    hP (inner (Sum.inr y)) (by
      rw [← h]
      exact (mk_inner_pair A hb hb' _).trans (mk_inner A hb hb' q)) rfl
  have hinv : ∀ {x y}, A.pair x = y → A.pair y = x := fun h => h ▸ A.pair_pair _
  -- an arc and an outer arc with the same ends form a closed curve
  have hclosed : ∀ {q}, A.pair (Sum.inl q) = Sum.inl (b q) → P (g q) ∧
      ∀ q', g q = g q' → q' = q ∨ q' = b q := by
    intro q h
    let f : Point n → Prop := fun z => z = outer n q ∨ z = outer n (b q) ∨ z = inner (Sum.inl q) ∨
      z = inner (Sum.inl (b q))
    have hf₁ : ∀ z, f z → f (arc A hb hb' z) := by
      rintro _ (rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl ((arc_outer A hb hb' _).trans (by rw [hb]))
      · exact Or.inr (Or.inr (Or.inr (congrArg inner h)))
      · exact Or.inr (Or.inr (Or.inl (congrArg inner (hinv h))))
    have hf₂ : ∀ z, f z → f (seam z) := by
      rintro _ (rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    refine ⟨fun x hx => ?_, fun q' hq' => ?_⟩
    · rcases of_mk_eq A hb hb' hf₁ hf₂ hx.symm (Or.inl rfl) with rfl | rfl | rfl | rfl
      · exact Sum.inr_ne_inl
      · exact Sum.inr_ne_inl
      · exact Sum.inl_ne_inr
      · exact Sum.inl_ne_inr
    · rcases of_mk_eq A hb hb' hf₁ hf₂ hq' (Or.inl rfl) with h' | h' | h' | h'
      · exact Or.inl (eq_of_heq (Sigma.mk.inj (Sum.inr_injective (Sum.inl_injective h'))).2)
      · exact Or.inr (eq_of_heq (Sigma.mk.inj (Sum.inr_injective (Sum.inl_injective h'))).2)
      · exact absurd h' Sum.inl_ne_inr
      · exact absurd h' Sum.inl_ne_inr
  -- if all ends are joined to each other, then all curves through them are closed
  have hall' : (∀ q, ∃ q', A.pair (Sum.inl q) = Sum.inl q') → ∀ q, P (g q) := by
    intro h q x hx
    let f : Point n → Prop := fun z => (∃ q, z = outer n q) ∨ ∃ q, z = inner (Sum.inl q)
    have hf₁ : ∀ z, f z → f (arc A hb hb' z) := by
      rintro _ (⟨q, rfl⟩ | ⟨q, rfl⟩)
      · exact Or.inl ⟨b q, rfl⟩
      · obtain ⟨q', hq'⟩ := h q
        exact Or.inr ⟨q', congrArg inner hq'⟩
    have hf₂ : ∀ z, f z → f (seam z) := by
      rintro _ (⟨q, rfl⟩ | ⟨q, rfl⟩)
      · exact Or.inr ⟨q, rfl⟩
      · exact Or.inl ⟨q, rfl⟩
    rcases of_mk_eq A hb hb' hf₁ hf₂ hx.symm (Or.inl ⟨q, rfl⟩) with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact Sum.inr_ne_inl
    · exact Sum.inl_ne_inr
  have hjoin : ∀ {q q'}, A.pair (Sum.inl q) = Sum.inl q' → g q = g q' := fun {q q'} h =>
    ((mk_inner A hb hb' q).symm.trans ((mk_inner_pair A hb hb' _).symm.trans
      (congrArg (fun x => Quotient.mk (curves A hb hb') (inner x)) h))).trans (mk_inner A hb hb' q')
  have key := detach_apply_eq_iff (S := Equiv.swap (Sum.inl p) (Sum.inl p')) A.pair_pair A.pair_ne
    (Equiv.swap_apply_self _ _) (Equiv.swap_apply_left _ _) (hinj h₁) (hinj h₂) (hinj h₃) (hinj h₄)
    (hinj h₅)
  rw [hcard]
  simp only [key]
  by_cases hpp : A.pair (Sum.inl p) = Sum.inl p' <;> by_cases hrr : A.pair (Sum.inl r) = Sum.inl r'
  · have hP := hclosed (q := p) (hp.symm ▸ hpp)
    have hR := hclosed (q := r) (hr.symm ▸ hrr)
    have hne : g p ≠ g r := fun h => (hP.2 r h).elim (Ne.symm h₂) (hp.symm ▸ Ne.symm h₄)
    rw [if_pos hpp, if_pos (Or.inl hrr), Finset.filter_true_of_mem, Finset.card_pair hne]
    intro c hc
    rcases Finset.mem_insert.1 hc with rfl | hc
    · exact hP.1
    · exact Finset.mem_singleton.1 hc ▸ hR.1
  · have hP := (hclosed (q := p) (hp.symm ▸ hpp)).1
    have hR : ¬ P (g r) := by
      rcases h : A.pair (Sum.inl r) with q | y
      · have h' := hinv h
        rcases hall q with rfl | rfl | rfl | rfl
        · exact absurd (hpp.symm.trans h') (hinj h₄)
        · exact absurd ((hinv hpp).symm.trans h') (hinj h₂)
        · exact absurd h (A.pair_ne _)
        · exact absurd h hrr
      · exact hopen h
    simp [Finset.filter_insert, Finset.filter_singleton, hpp, hrr, hP, hR]
  · have hR := (hclosed (q := r) (hr.symm ▸ hrr)).1
    have hP : ¬ P (g p) := by
      rcases h : A.pair (Sum.inl p) with q | y
      · have h' := hinv h
        rcases hall q with rfl | rfl | rfl | rfl
        · exact absurd h (A.pair_ne _)
        · exact absurd h hpp
        · exact absurd (hrr.symm.trans h') (hinj (Ne.symm h₃))
        · exact absurd ((hinv hrr).symm.trans h') (hinj (Ne.symm h₂))
      · exact hopen h
    simp [Finset.filter_insert, Finset.filter_singleton, hpp, hrr, hP, hR]
  · by_cases hj : (A.pair (Sum.inl p) = Sum.inl r ∨ A.pair (Sum.inl p) = Sum.inl r') ∧
        (A.pair (Sum.inl p') = Sum.inl r ∨ A.pair (Sum.inl p') = Sum.inl r')
    · have hex : ∀ q, ∃ q', A.pair (Sum.inl q) = Sum.inl q' := by
        intro q
        rcases hj with ⟨u | u, v | v⟩
        · exact absurd ((hinv u).symm.trans (hinv v)) (hinj h₁)
        · rcases hall q with rfl | rfl | rfl | rfl
          exacts [⟨_, u⟩, ⟨_, v⟩, ⟨_, hinv u⟩, ⟨_, hinv v⟩]
        · rcases hall q with rfl | rfl | rfl | rfl
          exacts [⟨_, u⟩, ⟨_, v⟩, ⟨_, hinv v⟩, ⟨_, hinv u⟩]
        · exact absurd ((hinv u).symm.trans (hinv v)) (hinj h₁)
      have hg : g p = g r := hj.1.elim hjoin fun h => (hjoin h).trans hgr
      simp [Finset.filter_singleton, hpp, hrr, hj, ← hg, hall' hex p]
    · have hP : ¬ P (g p) := by
        rcases h : A.pair (Sum.inl p) with q | y
        · rcases h' : A.pair (Sum.inl p') with q' | y
          · refine absurd ⟨?_, ?_⟩ hj
            · rw [h]
              rcases hall q with rfl | rfl | rfl | rfl
              exacts [absurd h (A.pair_ne _), absurd h hpp, Or.inl rfl, Or.inr rfl]
            · rw [h']
              rcases hall q' with rfl | rfl | rfl | rfl
              exacts [absurd (hinv h') hpp, absurd h' (A.pair_ne _), Or.inl rfl, Or.inr rfl]
          · exact hgp ▸ hopen h'
        · exact hopen h
      have hR : ¬ P (g r) := by
        rcases h : A.pair (Sum.inl r) with q | y
        · rcases h' : A.pair (Sum.inl r') with q' | y
          · refine absurd ?_ hj
            rcases hall q with rfl | rfl | rfl | rfl
            · rcases hall q' with rfl | rfl | rfl | rfl
              · exact absurd ((hinv h).symm.trans (hinv h')) (hinj h₆)
              · exact ⟨Or.inl (hinv h), Or.inr (hinv h')⟩
              · exact absurd (hinv h') hrr
              · exact absurd h' (A.pair_ne _)
            · rcases hall q' with rfl | rfl | rfl | rfl
              · exact ⟨Or.inr (hinv h'), Or.inl (hinv h)⟩
              · exact absurd ((hinv h).symm.trans (hinv h')) (hinj h₆)
              · exact absurd (hinv h') hrr
              · exact absurd h' (A.pair_ne _)
            · exact absurd h (A.pair_ne _)
            · exact absurd h hrr
          · exact hgr ▸ hopen h'
        · exact hopen h
      simp [Finset.filter_insert, Finset.filter_singleton, hpp, hrr, hj, hP, hR]

end Arcs

/-- **The closure of a plane tangle diagram** with four ends, which are joined in two pairs of
neighbours, is its closure as a virtual tangle diagram along this pairing of the ends. -/
theorem isIso_closeUp (T : TangleB.PD 2 2) {e₁ e₁' e₂ e₂' : Fin 2 ⊕ Fin 2}
    (h : [e₁, e₁', e₂, e₂'].Nodup)
    (hadj : TangleB.PD.boundaryEquiv 2 2 e₁' ≠ TangleB.PD.boundaryEquiv 2 2 e₁ + 2)
    {b : Fin 4 → Fin 4} (hb : ∀ q, b (b q) = q) (hb' : ∀ q, b q ≠ q)
    (h₁ : b (TangleB.PD.boundaryEquiv 2 2 e₁) = TangleB.PD.boundaryEquiv 2 2 e₁')
    (h₂ : b (TangleB.PD.boundaryEquiv 2 2 e₂) = TangleB.PD.boundaryEquiv 2 2 e₂') :
    (VirtualTangleDiagram.closeUp b hb hb' (ofPlane T)).IsIso
      (ofPD (Diagram.closeUp T e₁ e₁' e₂ e₂' h hadj)) := by
  let n := T.numCrossings
  let φ := planeEnd n 2 2
  have hφ : ∀ u, φ (T.edge u) = (ofPlane T).arcs.pair (φ u) := fun u =>
    congrArg (fun x => φ (T.edge x)) (φ.symm_apply_apply u).symm
  have hφ' := map_detach φ.injective hφ (Sum.inr e₁) (Sum.inr e₁')
  have hd := h.map (TangleB.PD.boundaryEquiv 2 2).injective
  refine isIso_of_arcs_eq_reindex ((outerArcs b hb hb').subst fun _ => (ofPlane T).arcs)
    finSigmaFinEquiv (Equiv.uniqueSigma fun _ : Fin 1 => Fin n) rfl
    (ArcDiagram.eq_of_pair_eq ?_ ?_) ?_
  · rintro (q | ⟨c, i⟩)
    · exact q.elim0
    · have hx := map_detach φ.injective hφ' (Sum.inr e₂) (Sum.inr e₂') (Sum.inl (c, i))
      rw [detach_detach_inl T h] at hx
      exact (congrArg (fun z => ArcDiagram.reindexEnd (Equiv.uniqueSigma fun _ : Fin 1 => Fin n)
        (ArcDiagram.substProj (Sum.inr ⟨⟨0, c⟩, i⟩) z))
          (through_inner (ofPlane T).arcs hb hb' h₁ h₂ hd hx.symm)).symm
  · change T.loops + _ + _ = 0 + ∑ _ : Fin 1, T.loops + Fintype.card
      (ArcDiagram.SubstLoop (outerArcs b hb hb') fun _ : Fin 1 => (ofPlane T).arcs)
    rw [card_substLoop (ofPlane T).arcs hb hb' h₁ h₂ hd, Fin.sum_univ_one, zero_add, add_assoc]
    refine congrArg (T.loops + ·) (congrArg₂ (· + ·) (if_congr ?_ rfl rfl) (if_congr ?_ rfl rfl))
    · exact φ.injective.eq_iff.symm.trans (Eq.congr_left (hφ _))
    · exact φ.injective.eq_iff.symm.trans (Eq.congr_left (hφ' _))
  · rintro ⟨i, c⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have hc : PD.overOfOdd T.oddOver (c, 1) = T.oddOver c := by simp [PD.overOfOdd]
    exact hc.trans (congrArg (fun y : Σ _ : Fin 1, Fin n => T.oddOver y.2)
      (finSigmaFinEquiv.symm_apply_apply ⟨0, c⟩)).symm

/-- **The numerator** of a plane tangle diagram with four ends is its closure as a virtual tangle
diagram along the pairing of the two bottom ends and of the two top ends. -/
theorem isIso_numerator (T : TangleB.PD 2 2) :
    (VirtualTangleDiagram.closeUp ![1, 0, 3, 2] (by decide) (by decide) (ofPlane T)).IsIso
      (ofPD (numerator T)) :=
  isIso_closeUp T _ _ _ _ rfl rfl

/-- **The denominator** of a plane tangle diagram with four ends is its closure as a virtual tangle
diagram along the pairing of the two left ends and of the two right ends. -/
theorem isIso_denominator (T : TangleB.PD 2 2) :
    (VirtualTangleDiagram.closeUp ![3, 2, 1, 0] (by decide) (by decide) (ofPlane T)).IsIso
      (ofPD (denominator T)) :=
  isIso_closeUp T _ _ _ _ rfl rfl

end Published3.Links.CloseUp
