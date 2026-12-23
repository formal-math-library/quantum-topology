/-
Diagrams with projectors in some of their boxes.
-/
import Canon.Models.FurtherTheorems.FramedTangle.SideBoxes

/-!
# Projectors in some boxes

The arcs of a diagram carry boxes, which hold projectors or identity tangles.  In the cable a
projector next to a crossing makes another one on the same strand, on the other side of the
crossing, superfluous.

## Main definitions

* `FurtherTheorems.FramedTangle.boxesComplex`: the complex of the cable with given contents of the
  boxes.

## Main results

* `FurtherTheorems.FramedTangle.nonempty_homotopyEquiv_boxesComplex_empty`: one of two boxes at a hole
  can be emptied when the other one absorbs it.
* `FurtherTheorems.FramedTangle.nonempty_homotopyEquiv_boxesComplex_slide`: a projector slides through
  a crossing.
-/

open CategoryTheory BarNatan BarNatan.ArcDiagram FurtherTheory.ColouredLink

noncomputable section

namespace FurtherTheorems.FramedTangle

section Fill

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ} {ι κ : Type} {ks : ι → ℕ} {m : ℕ}
  {K : ∀ i, HomologicalComplex (Mat_ (ShiftedDotted R (ks i))) sh}
  {C : κ → HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) sh}

variable (K C) in
/-- The contents of a diagram with boxes: `K` in the holes and `C` in the boxes. -/
def fillBoxes :
    ∀ i : ι ⊕ₗ κ, HomologicalComplex (Mat_ (ShiftedDotted R (cutSizes ks (fun _ => m) i))) sh
  | Sum.inl i => K i
  | Sum.inr j => C j

/-- They are bounded above. -/
theorem boundedAbove_fillBoxes (hK : ∀ i, boundedAbove (K i)) (hC : ∀ j, boundedAbove (C j)) :
    ∀ i : ι ⊕ₗ κ, boundedAbove (fillBoxes K C i)
  | Sum.inl i => hK i
  | Sum.inr j => hC j

end Fill

variable {ι κ : Type} [Fintype ι] [LinearOrder ι] [LinearOrder κ] {k : ℕ}
  {A : ArcDiagram ι (fun _ => 4) k} {b : κ → Option (Fin 1 → ArcEnd ι (fun _ => 4) k)}
  {R : Type} [CommRing R] {sh : ComplexShape ℤ} (hc : StepsByOne sh) {m : ℕ}
  (hb : IsCut (n := fun _ : κ => 1) A b) (hA : A.IsDrawable)
  {K L : ι → HomologicalComplex (Mat_ (ShiftedDotted R (4 * m))) sh}
  (hK : ∀ i, boundedAbove (K i)) (hL : ∀ i, boundedAbove (L i))
  {C C' : κ → HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) sh}
  (hC : ∀ j, boundedAbove (C j)) (hC' : ∀ j, boundedAbove (C' j))

/-- The complex of the cable of a diagram with the boxes of `S`: `K` is in the holes and `C` in the
boxes. -/
def boxesComplex (S : Finset κ) : HomologicalComplex (Mat_ (ShiftedDotted R (k * m))) sh :=
  (boxedCable (fun _ => rfl) (keptArcs hb S)).aboveComplexOp
    (isDrawable_cable _ (isDrawable_keptArcs hb hA S)) hc
    (fillBoxes K fun x : {x // x ∈ S} => C x) (boundedAbove_fillBoxes hK fun x => hC x)

/-- **The diagram with all its boxes.** -/
theorem nonempty_boxesComplex_univ_iso [Fintype κ] (hD : (boxedCable (m := m)
      (ksm := fun _ => 4 * m) (fun _ => rfl) (cutBands A b hb)).IsDrawable) :
    Nonempty ((boxedCable (fun _ => rfl) (cutBands A b hb)).aboveComplexOp hD hc (fillBoxes K C)
      (boundedAbove_fillBoxes hK hC) ≅ boxesComplex hc hb hA hK hC Finset.univ) :=
  nonempty_aboveComplexOp_renameCable (boxedCable_sizes fun _ => rfl)
    (boxedCable_sizes fun _ => rfl) univSlots univSlots_sizes (keptArcs hb Finset.univ)
    (isDrawable_cable _ (isDrawable_keptArcs hb hA _)) (cutBands A b hb) hD
    (cutBands_pair_movedEnd hb) rfl hc _ (boundedAbove_fillBoxes hK fun x => hC x.1) _
    (boundedAbove_fillBoxes hK hC) (by rintro (i | x) <;> exact HEq.rfl)

section Erase

variable {S : Finset κ} {j j' : κ} {c : ι} {f f' : Fin 1 → ArcEnd ι (fun _ => 4) k}
  {out out' : Bool} {p p' : Fin 4}

/-- **A box on an arc goes into the hole** where the arc ends. -/
theorem nonempty_homotopyEquiv_boxesComplex_erase (hj : j ∈ S) (hf : b j = some f)
    (hp : (if out then f 0 else A.pair (f 0)) = Sum.inr ⟨c, p⟩) (hKL : ∀ i, i ≠ c → L i = K i)
    (e : Nonempty (HomotopyEquiv (L c) (attach hc out p (K c) (hK c) (C j) (hC j)))) :
    Nonempty (HomotopyEquiv (boxesComplex hc hb hA hK hC S)
      (boxesComplex hc hb hA hL hC (S.erase j))) :=
  nonempty_homotopyEquiv_refineCable
    (boxedCable_sizes (m := m) (ksm := fun _ : ι => 4 * m) fun _ => rfl)
    (boxedCable_sizes (m := m) (ksm := fun _ : ι => 4 * m) fun _ => rfl)
    (boxedCable_sizes (m := m) (ksm := fun _ : Fin 1 => 4 * m) fun _ => rfl)
    (eraseSlots S hj c) (eraseSlots_sizes S hj c) (keptArcs hb (S.erase j))
    (isDrawable_cable _ (isDrawable_keptArcs hb hA _)) (sideBox out p) _ HEq.rfl
    (isDrawable_cable _ (isDrawable_turnedSideBox 0 out p)) (sidePin 0 out p)
    (turnedSideBox_pair_outer 0 out p) (keptArcs hb S)
    (isDrawable_cable _ (isDrawable_keptArcs hb hA _)) (keptArcs_pair_erasedEnd S hj c hb hf hp)
    (keptArcs_pair_newEnd S hj c hb hf hp) rfl hc _ _ (boxFill (fun _ => K c) (C j))
    (boundedAbove_boxFill (fun _ => hK c) (hC j)) _ (boundedAbove_fillBoxes hK fun x => hC x.1)
    (by
      rintro ⟨i | x, hi⟩
      · exact heq_of_eq (hKL i fun e => hi (congrArg (fun i => toLex (Sum.inl i)) e))
      · exact HEq.rfl)
    (by
      rintro (i | x) <;> exact HEq.rfl) e

/-- **Two boxes at one hole go into it.** -/
theorem nonempty_homotopyEquiv_boxesComplex_erase_erase (hj : j ∈ S) (hj' : j' ∈ S) (hne : j ≠ j')
    (hf : b j = some f) (hf' : b j' = some f')
    (hp : (if out then f 0 else A.pair (f 0)) = Sum.inr ⟨c, p⟩)
    (hp' : (if out' then f' 0 else A.pair (f' 0)) = Sum.inr ⟨c, p'⟩)
    (hKL : ∀ i, i ≠ c → L i = K i) (e : Nonempty (HomotopyEquiv (L c)
      (attach hc out p (attach hc out' p' (K c) (hK c) (C j') (hC j'))
        (boundedAbove_attach hc _ _ (hK c) (hC j')) (C j) (hC j)))) :
    Nonempty (HomotopyEquiv (boxesComplex hc hb hA hK hC S)
      (boxesComplex hc hb hA hL hC ((S.erase j').erase j))) := by
  have hX := boundedAbove_attach hc out' p' (hK c) (hC j')
  obtain ⟨e₁⟩ := nonempty_homotopyEquiv_boxesComplex_erase hc hb hA hK (boundedAbove_update c hK hX)
    hC hj' hf' hp' (fun i hi => Function.update_of_ne hi _ _)
    ⟨.ofIso (eqToIso (Function.update_self c _ K))⟩
  obtain ⟨e⟩ := e
  obtain ⟨e'⟩ := nonempty_attach_congr hc out p hX (boundedAbove_update c hK hX c) (hC j) (hC j)
    ⟨.ofIso (eqToIso (Function.update_self c _ K).symm)⟩ ⟨.refl _⟩
  obtain ⟨e₂⟩ := nonempty_homotopyEquiv_boxesComplex_erase hc hb hA (boundedAbove_update c hK hX) hL
    hC (Finset.mem_erase.2 ⟨hne, hj⟩) hf hp
    (fun i hi => (hKL i hi).trans (Function.update_of_ne hi _ _).symm) ⟨e.trans e'⟩
  exact ⟨e₁.trans e₂⟩

/-- **One of two boxes at a hole can be emptied** when the other one absorbs it. -/
theorem nonempty_homotopyEquiv_boxesComplex_empty (hj : j ∈ S) (hj' : j' ∈ S) (hne : j ≠ j')
    (hf : b j = some f) (hf' : b j' = some f')
    (hp : (if out then f 0 else A.pair (f 0)) = Sum.inr ⟨c, p⟩)
    (hp' : (if out' then f' 0 else A.pair (f' 0)) = Sum.inr ⟨c, p'⟩)
    (hCC' : ∀ x, x ≠ j → C x = C' x) (hj₁ : C' j = idComplex R sh m)
    (e : Nonempty (HomotopyEquiv
      (attach hc out p (attach hc out' p' (K c) (hK c) (C j') (hC j'))
        (boundedAbove_attach hc _ _ (hK c) (hC j')) (C j) (hC j))
      (attach hc out' p' (K c) (hK c) (C j') (hC j')))) :
    Nonempty (HomotopyEquiv (boxesComplex hc hb hA hK hC S)
      (boxesComplex hc hb hA hK hC' S)) := by
  have hX := boundedAbove_attach hc out' p' (hK c) (hC j')
  -- the other box goes into the hole
  obtain ⟨L, hL, hKL, ⟨e₀⟩⟩ : ∃ (L : ι → HomologicalComplex (Mat_ (ShiftedDotted R (4 * m))) sh)
      (_ : ∀ i, boundedAbove (L i)), (∀ i, i ≠ c → L i = K i) ∧ Nonempty (HomotopyEquiv (L c)
        (attach hc out' p' (K c) (hK c) (C j') (hC j'))) :=
    ⟨_, boundedAbove_update c hK hX, fun i hi => Function.update_of_ne hi _ _,
      ⟨.ofIso (eqToIso (Function.update_self c _ K))⟩⟩
  obtain ⟨e⟩ := e
  obtain ⟨e₁⟩ := nonempty_homotopyEquiv_boxesComplex_erase_erase hc hb hA hK hL hC hj hj' hne hf hf'
    hp hp' hKL ⟨e₀.trans e.symm⟩
  obtain ⟨i⟩ := nonempty_attach_id hc out p hX
  obtain ⟨i'⟩ := nonempty_attach_congr hc out' p' (hK c) (hK c) (hC j') (hC' j') ⟨.refl _⟩
    ⟨.ofIso (eqToIso (hCC' j' hne.symm))⟩
  obtain ⟨i''⟩ := nonempty_attach_congr hc out p hX
    (boundedAbove_attach hc out' p' (hK c) (hC' j')) (boundedAbove_diagramComplex R sh _) (hC' j)
    ⟨i'⟩ ⟨.ofIso (eqToIso hj₁.symm)⟩
  obtain ⟨e₂⟩ := nonempty_homotopyEquiv_boxesComplex_erase_erase hc hb hA hK hL hC' hj hj' hne hf
    hf' hp hp' hKL ⟨e₀.trans (i.symm.trans i'')⟩
  obtain ⟨e₃⟩ := nonempty_homotopyEquiv_aboveComplexOp (boxedCable (fun _ => rfl) (keptArcs hb
    ((S.erase j').erase j))) (isDrawable_cable _ (isDrawable_keptArcs hb hA _)) hc
    (boundedAbove_fillBoxes hL fun x : {x // x ∈ (S.erase j').erase j} => hC x)
    (boundedAbove_fillBoxes hL fun x : {x // x ∈ (S.erase j').erase j} => hC' x) (by
      rintro (i | x)
      · exact ⟨.refl _⟩
      · exact ⟨.ofIso (eqToIso (hCC' x (Finset.mem_erase.1 x.2).1))⟩)
  exact ⟨e₁.trans (e₃.trans e₂.symm)⟩

open scoped Classical in
variable (m) in
/-- The contents of the boxes: `P` in those of `T` and identity tangles in the others. -/
def projectorsOn (P : HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) sh) (T : Set κ) (j : κ) :
    HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) sh :=
  if j ∈ T then P else idComplex R sh m

variable {P : HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) sh} (hP : boundedAbove P)

include hP in
omit [LinearOrder κ] in
/-- They are bounded above. -/
theorem boundedAbove_projectorsOn (T : Set κ) (j : κ) : boundedAbove (projectorsOn m P T j) := by
  rw [projectorsOn]
  split_ifs
  · exact hP
  · exact boundedAbove_diagramComplex R sh _

/-- **A projector makes another one superfluous** that it absorbs at a hole. -/
theorem nonempty_homotopyEquiv_boxesComplex_insert (hj : j ∈ S) (hj' : j' ∈ S) (hne : j ≠ j')
    (hf : b j = some f) (hf' : b j' = some f')
    (hp : (if out then f 0 else A.pair (f 0)) = Sum.inr ⟨c, p⟩)
    (hp' : (if out' then f' 0 else A.pair (f' 0)) = Sum.inr ⟨c, p'⟩)
    (e : Nonempty (HomotopyEquiv
      (attach hc out p (attach hc out' p' (K c) (hK c) P hP) (boundedAbove_attach hc _ _ (hK c) hP)
        P hP) (attach hc out' p' (K c) (hK c) P hP))) {T : Set κ} (hT : j' ∈ T) :
    Nonempty (HomotopyEquiv
      (boxesComplex hc hb hA hK (boundedAbove_projectorsOn hP (insert j T)) S)
      (boxesComplex hc hb hA hK (boundedAbove_projectorsOn hP T) S)) := by
  by_cases hj₀ : j ∈ T
  · rw [Set.insert_eq_of_mem hj₀]
    exact ⟨.refl _⟩
  have key : ∀ (D D' : HomologicalComplex (Mat_ (ShiftedDotted R (m + m))) sh)
      (hD : boundedAbove D) (hD' : boundedAbove D'), D = P → D' = P → Nonempty (HomotopyEquiv
        (attach hc out p (attach hc out' p' (K c) (hK c) D hD)
          (boundedAbove_attach hc _ _ (hK c) hD) D' hD')
        (attach hc out' p' (K c) (hK c) D hD)) := by
    rintro _ _ _ _ rfl rfl
    exact e
  refine nonempty_homotopyEquiv_boxesComplex_empty hc hb hA hK _ _ hj hj' hne hf hf' hp hp'
    (fun x hx => ?_) (if_neg hj₀) (key _ _ _ _ (if_pos (Set.mem_insert_of_mem j hT))
      (if_pos (Set.mem_insert j T)))
  rw [projectorsOn, projectorsOn, Set.mem_insert_iff, or_iff_right hx]

/-- **A projector slides through a crossing** along its strand, when one before the crossing absorbs
one behind it. -/
theorem nonempty_homotopyEquiv_boxesComplex_slide (hP : IsCategorifiedProjector hc P)
    {X : Bool → HomologicalComplex (Mat_ (ShiftedDotted R (4 * m))) sh}
    (hX : ∀ o, boundedAbove (X o)) (hs : Absorbs hc X hX P hP.boundedAbove) (o : ι → Bool)
    (hj : j ∈ S) (hj' : j' ∈ S) (hf : b j = some f) (hf' : b j' = some f')
    (hp : A.pair (f 0) = Sum.inr ⟨c, p⟩) (hp' : f' 0 = Sum.inr ⟨c, (p + 2 : Fin 4)⟩) (T : Set κ) :
    Nonempty (HomotopyEquiv
      (boxesComplex hc hb hA (fun i => hX (o i)) (boundedAbove_projectorsOn hP.boundedAbove
        (insert j T)) S)
      (boxesComplex hc hb hA (fun i => hX (o i)) (boundedAbove_projectorsOn hP.boundedAbove
        (insert j' T)) S)) := by
  obtain rfl | hne := eq_or_ne j j'
  · exact ⟨.refl _⟩
  have h : ∀ q r : Fin 4, q + 2 = r → Nonempty (HomotopyEquiv
      (attach hc true q (attach hc false r (X (o c)) (hX (o c)) P hP.boundedAbove)
        (boundedAbove_attach hc _ _ (hX (o c)) hP.boundedAbove) P hP.boundedAbove)
      (attach hc false r (X (o c)) (hX (o c)) P hP.boundedAbove)) := by
    rintro q _ rfl
    exact hs q (o c)
  obtain ⟨e⟩ := nonempty_homotopyEquiv_boxesComplex_insert hc hb hA (fun i => hX (o i))
    hP.boundedAbove hj' hj hne.symm hf' hf (out := true) (out' := false) hp' hp
    (h _ _ ((show ∀ p : Fin 4, p + 2 + 2 = p by decide) p)) (Set.mem_insert j T)
  obtain ⟨e'⟩ := nonempty_homotopyEquiv_boxesComplex_insert hc hb hA (fun i => hX (o i))
    hP.boundedAbove hj hj' hne hf hf' (out := false) (out' := true) hp hp'
    (nonempty_attach_of_absorbs hc (hX (o c)) hP (h _ _ rfl)) (Set.mem_insert j' T)
  rw [Set.insert_comm] at e
  exact ⟨e.symm.trans e'⟩

end Erase

end FurtherTheorems.FramedTangle

end
