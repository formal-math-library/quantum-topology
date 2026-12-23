/-
Bracketed words labelled by strands.
-/
import Canon.Lemmas.StandardForms.AssociatorIndependence.TreeRules
import Canon.Lemmas.Kontsevich.Combinatorial.SubstituteCoherence

/-!
# Words labelled by strands

The leaves of a bracketed word, numbered from the left, are labelled by the strands through the
points of a cut.  Labelling commutes with substitution, and its products of a twist are the
product of the word on numbered strands moved to the labels.

* `StandardForms.AssociatorIndependence.wordLabel_substAt`: labels and substitution.
* `StandardForms.AssociatorIndependence.Bundle.wordTree_move_strands`: moving to the labels.
-/

namespace StandardForms.AssociatorIndependence

open StrandChord StrandChord.CompletedChordAlgebra GradedCompletion

variable {α ι κ : Type*}

/-- A tree with its leaves, numbered from the left, labelled by `e`. -/
def label (e : ℕ → α) : FreeMagma Unit → FreeMagma α
  | .of _ => .of (e 0)
  | .mul x y => label e x * label (fun q => e (x.length + q)) y

/-- A word with its letters, numbered from the left, labelled by `e`. -/
def wordLabel (e : ℕ → α) (w : NonAssocWord Unit) : NonAssocWord α :=
  WithOne.recOneCoe 1 (fun t => (label e t : NonAssocWord α)) w

/-- Labels keep the number of leaves. -/
theorem length_label (e : ℕ → α) (t : FreeMagma Unit) : (label e t).length = t.length := by
  induction t generalizing e with
  | ih1 a => rfl
  | ih2 x y ihx ihy =>
    show (label e x).length + (label _ y).length = x.length + y.length
    rw [ihx, ihy]

/-- Only the labels of the leaves matter. -/
theorem label_congr {e e' : ℕ → α} (t : FreeMagma Unit) (h : ∀ q < t.length, e q = e' q) :
    label e t = label e' t := by
  induction t generalizing e e' with
  | ih1 a => exact congrArg FreeMagma.of (h 0 Nat.zero_lt_one)
  | ih2 x y ihx ihy =>
    have hlen : (x * y).length = x.length + y.length := rfl
    show label e x * label _ y = label e' x * label _ y
    rw [ihx fun q hq => h q (by omega), ihy fun q hq => h _ (by omega)]

/-- Labels may be renamed. -/
theorem map_label {β : Type*} (f : α → β) (e : ℕ → α) (t : FreeMagma Unit) :
    FreeMagma.map f (label e t) = label (f ∘ e) t := by
  induction t generalizing e with
  | ih1 a => rfl
  | ih2 x y ihx ihy =>
    rw [show label (f ∘ e) (x * y) = label (f ∘ e) x * label (fun q => f (e (x.length + q))) y
      from rfl, show label e (x * y) = label e x * label (fun q => e (x.length + q)) y from rfl,
      map_mul, ihx, ihy]
    rfl

/-- Only the labels of the letters matter. -/
theorem wordLabel_congr {e e' : ℕ → α} (w : NonAssocWord Unit)
    (h : ∀ q < w.length, e q = e' q) : wordLabel e w = wordLabel e' w := by
  induction w using WithOne.recOneCoe with
  | one => rfl
  | coe t => exact congrArg _ (label_congr t h)

/-- Labels of a product. -/
theorem wordLabel_mul (e : ℕ → α) (x y : NonAssocWord Unit) :
    wordLabel e (x * y) = wordLabel e x * wordLabel (fun q => e (x.length + q)) y := by
  induction x using WithOne.recOneCoe with
  | one =>
    simp only [one_mul, NonAssocWord.length_one, Nat.zero_add]
    exact (one_mul _).symm
  | coe s =>
    induction y using WithOne.recOneCoe with
    | one => rw [mul_one]; exact (mul_one _).symm
    | coe t => rfl

/-- **Labels and substitution.**  The labels of the outer tree at the leaves other than the
substituted one are those of the word. -/
theorem wordLabel_substAt (e f : ℕ → α) (v : NonAssocWord Unit) (t : FreeMagma Unit) {i : ℕ}
    (hi : i < t.length)
    (hf : ∀ q < t.length, q ≠ i → f q = e (if q < i then q else q + v.length - 1)) :
    wordLabel e (NonAssocWord.substAt v t i) =
      NonAssocWord.substAt (wordLabel (fun q => e (i + q)) v) (label f t) i := by
  induction t generalizing e f i with
  | ih1 a =>
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    show wordLabel e v = wordLabel (fun q => e (0 + q)) v
    simp only [Nat.zero_add]
  | ih2 x y ihx ihy =>
    have hlen : (x * y).length = x.length + y.length := rfl
    show wordLabel e (if i < x.length then NonAssocWord.substAt v x i * (y : NonAssocWord Unit)
        else (x : NonAssocWord Unit) * NonAssocWord.substAt v y (i - x.length)) =
      if i < (label f x).length then
        NonAssocWord.substAt _ (label f x) i * ((label _ y : FreeMagma α) : NonAssocWord α)
      else ((label f x : FreeMagma α) : NonAssocWord α) *
        NonAssocWord.substAt _ (label _ y) (i - (label f x).length)
    rw [length_label]
    split_ifs with h
    · rw [wordLabel_mul, ihx e f h fun q hq hne => hf q (by omega) hne]
      refine congrArg (_ * ·) ?_
      show ((label _ y : FreeMagma α) : NonAssocWord α) = _
      refine congrArg _ (label_congr y fun q hq => ?_)
      have hl := NonAssocWord.length_substAt v x i h
      rw [hf (x.length + q) (by omega) (by omega), if_neg (by omega)]
      exact congrArg e (by omega)
    · rw [wordLabel_mul]
      show ((label e x : FreeMagma α) : NonAssocWord α) *
        wordLabel (fun q => e (x.length + q)) (NonAssocWord.substAt v y (i - x.length)) = _
      rw [ihy (fun q => e (x.length + q)) (fun q => f (x.length + q)) (i := i - x.length)
        (by omega) fun q hq hne => ?_]
      · refine congrArg₂ (· * ·) (congrArg (fun s : FreeMagma α => (s : NonAssocWord α))
          (label_congr x fun q hq => ?_)) ?_
        · rw [hf q (by omega) (by omega), if_pos (by omega)]
        · refine congrArg (fun w => NonAssocWord.substAt w _ _) ?_
          refine wordLabel_congr v fun q _ => congrArg e ?_
          omega
      · rw [hf (x.length + q) (by omega) (by omega)]
        split_ifs <;> exact congrArg e (by omega)

variable [DecidableEq ι] [DecidableEq κ]

/-- The strands of a labelled tree. -/
theorem supp_label (e : ℕ → ι) (t : FreeMagma Unit) :
    supp (FreeMagma.map Sum.inl (label e t)) = (Finset.range t.length).image e := by
  induction t generalizing e with
  | ih1 a => rfl
  | ih2 x y ihx ihy =>
    show supp (FreeMagma.map Sum.inl (label e x)) ∪ supp (FreeMagma.map Sum.inl (label _ y)) = _
    rw [ihx, ihy, show (x * y).length = x.length + y.length from rfl, Finset.range_add,
      Finset.image_union, Finset.map_eq_image, Finset.image_image]
    rfl

/-- The strands of a labelled word. -/
theorem wordSupp_wordLabel (e : ℕ → ι) (w : NonAssocWord Unit) :
    wordSupp (wordLabel e w) = (Finset.range w.length).image e := by
  induction w using WithOne.recOneCoe with
  | one => rfl
  | coe t => exact supp_label e t

/-- A tree with different labels has disjoint branches. -/
theorem good_label {e : ℕ → ι} (t : FreeMagma Unit) (he : Set.InjOn e (Set.Iio t.length)) :
    Good (FreeMagma.map Sum.inl (label e t)) := by
  induction t generalizing e with
  | ih1 a => trivial
  | ih2 x y ihx ihy =>
    have hlen : (x * y).length = x.length + y.length := rfl
    refine ⟨ihx fun a ha b hb h => he (by simp at ha ⊢; omega) (by simp at hb ⊢; omega) h,
      ihy fun a ha b hb h => ?_, ?_⟩
    · have := he (show x.length + a ∈ Set.Iio (x * y).length by simp at ha ⊢; omega)
        (show x.length + b ∈ Set.Iio (x * y).length by simp at hb ⊢; omega) h
      omega
    · show Disjoint (supp (FreeMagma.map Sum.inl (label e x)))
        (supp (FreeMagma.map Sum.inl (label _ y)))
      rw [supp_label, supp_label, Finset.disjoint_left]
      rintro a ha hb
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨q, hq, hqp⟩ := Finset.mem_image.1 hb
      rw [Finset.mem_range] at hp hq
      have := he (show x.length + q ∈ Set.Iio (x * y).length by simp; omega)
        (show p ∈ Set.Iio (x * y).length by simp; omega) hqp
      omega

/-- A labelled tree with a bundle at a leaf has disjoint branches when the bundle avoids the
other labels. -/
theorem good_setLeaf {f : ℕ → ι} {S : Finset ι} (t : FreeMagma Unit) {i : ℕ} (hi : i < t.length)
    (hf : Set.InjOn f (Set.Iio t.length \ {i})) (hS : ∀ q < t.length, q ≠ i → f q ∉ S) :
    Good (setLeaf S (label f t) i) ∧
      ∀ a ∈ supp (setLeaf S (label f t) i), a ∈ S ∨ ∃ q < t.length, q ≠ i ∧ f q = a := by
  induction t generalizing f i with
  | ih1 a =>
    obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
    exact ⟨trivial, fun a ha => Or.inl ha⟩
  | ih2 x y ihx ihy =>
    have hlen : (x * y).length = x.length + y.length := rfl
    by_cases h : i < x.length
    · rw [show setLeaf S (label f (x * y)) i = setLeaf S (label f x) i *
        FreeMagma.map Sum.inl (label (fun q => f (x.length + q)) y) from
          if_pos (by rwa [length_label])]
      obtain ⟨hgx, hsx⟩ := ihx (f := f) h
        (fun a ha b hb e => hf (by simp at ha ⊢; omega) (by simp at hb ⊢; omega) e)
        fun q hq hne => hS q (by omega) hne
      refine ⟨⟨hgx, good_label y fun a ha b hb e => ?_, ?_⟩, fun a ha => ?_⟩
      · have := hf (show x.length + a ∈ Set.Iio (x * y).length \ {i} by simp at ha ⊢; omega)
          (show x.length + b ∈ Set.Iio (x * y).length \ {i} by simp at hb ⊢; omega) e
        omega
      · rw [supp_label, Finset.disjoint_left]
        intro a ha hb
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hb
        rw [Finset.mem_range] at hq
        rcases hsx _ ha with h' | ⟨p, hp, hpne, hpq⟩
        · exact hS (x.length + q) (by omega) (by omega) h'
        · have := hf (show p ∈ Set.Iio (x * y).length \ {i} by simp; omega)
            (show x.length + q ∈ Set.Iio (x * y).length \ {i} by simp; omega) hpq
          omega
      · rcases Finset.mem_union.1 ha with ha | ha
        · exact (hsx a ha).imp_right fun ⟨q, hq, h1, h2⟩ => ⟨q, by omega, h1, h2⟩
        · rw [supp_label] at ha
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ha
          rw [Finset.mem_range] at hq
          exact Or.inr ⟨x.length + q, by omega, by omega, rfl⟩
    · rw [show setLeaf S (label f (x * y)) i = FreeMagma.map Sum.inl (label f x) *
        setLeaf S (label (fun q => f (x.length + q)) y) (i - (label f x).length) from
          if_neg (by rwa [length_label]), length_label]
      obtain ⟨hgy, hsy⟩ := ihy (f := fun q => f (x.length + q)) (i := i - x.length) (by omega)
        (fun a ha b hb e => by
          have := hf (show x.length + a ∈ Set.Iio (x * y).length \ {i} by simp at ha ⊢; omega)
            (show x.length + b ∈ Set.Iio (x * y).length \ {i} by simp at hb ⊢; omega) e
          omega)
        fun q hq hne => hS _ (by omega) (by omega)
      refine ⟨⟨good_label x fun a ha b hb e => ?_, hgy, ?_⟩, fun a ha => ?_⟩
      · exact hf (by simp at ha ⊢; omega) (by simp at hb ⊢; omega) e
      · rw [supp_label, Finset.disjoint_left]
        intro a ha hb
        obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ha
        rw [Finset.mem_range] at hq
        rcases hsy _ hb with h' | ⟨p, hp, hpne, hpq⟩
        · exact hS q (by omega) (by omega) h'
        · have := hf (show x.length + p ∈ Set.Iio (x * y).length \ {i} by simp; omega)
            (show q ∈ Set.Iio (x * y).length \ {i} by simp; omega) hpq
          omega
      · rcases Finset.mem_union.1 ha with ha | ha
        · rw [supp_label] at ha
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 ha
          rw [Finset.mem_range] at hq
          exact Or.inr ⟨q, by omega, by omega, rfl⟩
        · exact (hsy a ha).imp_right fun ⟨q, hq, h1, h2⟩ =>
            ⟨x.length + q, by omega, by omega, h2⟩

namespace Bundle

variable {R : Type*} [CommRing R] [Fintype ι] (P : Bundle R)

/-- The product of a word on its numbered strands. -/
noncomputable def numbered (w : NonAssocWord Unit) :
    (CompletedChordAlgebra R (Fin w.length))ˣ :=
  if h : 0 < w.length then
    P.wordTree (wordLabel (fun q => (⟨q % w.length, Nat.mod_lt _ h⟩ : Fin w.length)) w)
  else 1

/-- The numbered product of the empty word. -/
theorem numbered_one : P.numbered 1 = 1 := rfl

/-- **Moving to the labels**: the numbered product, moved onto the strands of the labels, is
the product of the labelled word. -/
theorem wordTree_move_strands (w : NonAssocWord Unit) (e : ℕ → ι)
    {ρ : ι → Option (Fin w.length)}
    (hρ : ∀ a (q : Fin w.length), ρ a = some q ↔ e q = a) :
    pullU R ρ (P.numbered w) = P.wordTree (wordLabel e w) := by
  induction w using WithOne.recOneCoe with
  | one => rw [numbered_one, map_one]; rfl
  | coe t =>
    have h : 0 < NonAssocWord.length (t : NonAssocWord Unit) := FreeMagma.length_pos t
    rw [numbered, dif_pos h]
    show pullU R ρ (P.tree (FreeMagma.map Sum.inl (label _ t))) =
      P.tree (FreeMagma.map Sum.inl (label e t))
    rw [(P.pullU_tree_rename (e := fun q => e q.val) hρ _).1, map_label, map_label, map_label]
    refine congrArg _ (label_congr t fun q hq => ?_)
    show Sum.inl (e (q % _)) = Sum.inl (e q)
    rw [Nat.mod_eq_of_lt (by exact hq)]

/-- The product of a tree lives on its strands. -/
theorem supportedOn_tree (t : FreeMagma (Leaf ι)) :
    SupportedOn R (↑(supp t) : Set ι) (P.tree t).val := by
  induction t with
  | ih1 b =>
    cases b with
    | inl a =>
      refine (supportedOn_pull (beadOn a) P.g.val).mono fun c hc => ?_
      rw [Finset.mem_coe]
      show c ∈ ({a} : Finset ι)
      rw [Finset.mem_singleton]
      by_contra h
      exact hc (if_neg h)
    | inr S =>
      have h1 := supportedOn_pull (R := R) (fun _ : ι => (none : Option (Fin 1))) 1
      rw [map_one] at h1
      exact h1.mono fun c hc => absurd rfl hc
  | ih2 x y ihx ihy =>
    refine ((ihx.mono fun c hc => ?_).mul (ihy.mono fun c hc => ?_)).mul
      ((supportedOn_pull _ _).mono fun c hc => ?_)
    · exact Finset.mem_coe.2 (Finset.mem_union_left _ hc)
    · exact Finset.mem_coe.2 (Finset.mem_union_right _ hc)
    · by_contra h
      rw [Finset.mem_coe] at h
      exact hc (sides_eq_none (fun hx => h (Finset.mem_union_left _ hx))
        fun hy => h (Finset.mem_union_right _ hy))

/-- The product of a word lives on its strands. -/
theorem supportedOn_wordTree (w : NonAssocWord ι) :
    SupportedOn R (↑(wordSupp w) : Set ι) (P.wordTree w).val := by
  induction w using WithOne.recOneCoe with
  | one =>
    have h1 := supportedOn_pull (R := R) (fun _ : ι => (none : Option (Fin 1))) 1
    rw [map_one] at h1
    exact h1.mono fun c hc => absurd rfl hc
  | coe t => exact P.supportedOn_tree _

end Bundle

end StandardForms.AssociatorIndependence
