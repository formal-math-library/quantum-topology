import Canon.WFoam.ArrowAlgebra
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Weight systems of arrow diagrams on strands

A Lie algebra with a basis indexed by a finite type `κ` and structure constants `C`, and, for
every strand `i`, operators `T i c` (a tail with colour `c`) and `H i c` (a head with colour
`c`) in an algebra `A` give a weight system: an arrow diagram is sent to the sum over all
colourings of its arrows of the product, strand after strand and upwards along each strand, of
the operators of its arrow ends (`WFoamB.WeightSystem.diagramWeight`).

When the operators satisfy `WFoamB.WeightSystem.IsRep` (tails commute, operators on different
strands commute, heads represent the Lie algebra and act on the tails by the coadjoint action,
and the Lie algebra is unimodular), the weight system vanishes on TC, 4T and RI and is
multiplicative for stacking, so it is an algebra map on the algebra of arrow diagrams on
strands (`WFoamB.WeightSystem.weight`). These weight systems are those that Bar-Natan and
Dancso use to separate the primitive arrow diagrams.
-/

namespace WFoamB

namespace WeightSystem

variable {n : ℕ} {κ : Type*} [Fintype κ] {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A]

/-- The product, strand after strand and upwards along each strand, of the values of `g` at
the letters of a family of words. -/
def wordsProd (g : Fin n → ℕ ⊕ ℕ → A) (w : Fin n → List (ℕ ⊕ ℕ)) : A :=
  ((List.finRange n).map fun i => ((w i).map (g i)).prod).prod

/-- The letters of a family of words, each with its strand. -/
def placedLetters (w : Fin n → List (ℕ ⊕ ℕ)) : List (Fin n × (ℕ ⊕ ℕ)) :=
  (List.finRange n).flatMap fun i => (w i).map (Prod.mk i)

/-- The product of a family of words is the product over its letters with their strands. -/
theorem wordsProd_eq_prod (g : Fin n → ℕ ⊕ ℕ → A) (w : Fin n → List (ℕ ⊕ ℕ)) :
    wordsProd g w = ((placedLetters w).map fun p => g p.1 p.2).prod := by
  unfold wordsProd placedLetters
  generalize List.finRange n = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, ih, List.flatMap_cons, List.map_append, List.prod_append,
      List.map_map]
    rfl

/-- The product of a family of words depends only on the values at its letters. -/
theorem wordsProd_congr {g g' : Fin n → ℕ ⊕ ℕ → A} {w : Fin n → List (ℕ ⊕ ℕ)}
    (h : ∀ i, ∀ e ∈ w i, g i e = g' i e) : wordsProd g w = wordsProd g' w := by
  unfold wordsProd
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  exact congrArg List.prod (List.map_congr_left (h i))

/-- The product of a family of words in which every letter is replaced by a word. -/
theorem wordsProd_flatMap (g : Fin n → ℕ ⊕ ℕ → A) (f : ℕ ⊕ ℕ → List (ℕ ⊕ ℕ))
    (w : Fin n → List (ℕ ⊕ ℕ)) :
    wordsProd g (fun i => (w i).flatMap f) =
      wordsProd (fun i e => ((f e).map (g i)).prod) w := by
  unfold wordsProd
  refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
  beta_reduce
  generalize w i = l
  induction l with
  | nil => rfl
  | cons e t ih =>
    rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_cons, List.prod_cons]

/-- The product of a family of words is affine in the value at a letter that occurs once: it is
`P * x * Q`, where `x` is this value and `P`, `Q` do not depend on it. -/
theorem exists_slot {w : Fin n → List (ℕ ⊕ ℕ)} (hw : (ArrowWord.ends w).Nodup) {i : Fin n}
    {m : ℕ ⊕ ℕ} (hm : m ∈ w i) (g : Fin n → ℕ ⊕ ℕ → A) :
    ∃ P Q : A, ∀ h : Fin n → ℕ ⊕ ℕ → A, (∀ j e, e ≠ m → h j e = g j e) →
      wordsProd h w = P * h i m * Q := by
  have hmem : (i, m) ∈ placedLetters w :=
    List.mem_flatMap.2 ⟨i, List.mem_finRange i, List.mem_map.2 ⟨m, hm, rfl⟩⟩
  have hsnd : (placedLetters w).map Prod.snd = ArrowWord.ends w := by
    unfold placedLetters ArrowWord.ends
    rw [List.map_flatMap]
    simp [List.map_map, Function.comp_def]
  obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hmem
  have hnd : (l₁.map Prod.snd ++ m :: l₂.map Prod.snd).Nodup := by
    have h := hw
    rw [← hsnd, hl, List.map_append, List.map_cons] at h
    exact h
  have hnd' := List.nodup_append.1 hnd
  refine ⟨(l₁.map fun p => g p.1 p.2).prod, (l₂.map fun p => g p.1 p.2).prod, fun h hh => ?_⟩
  rw [wordsProd_eq_prod, hl, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
    ← mul_assoc]
  have e1 : (l₁.map fun p => h p.1 p.2) = l₁.map fun p => g p.1 p.2 :=
    List.map_congr_left fun p hp => hh p.1 p.2 fun he => by
      subst he
      exact hnd'.2.2 p.2 (List.mem_map.2 ⟨p, hp, rfl⟩) p.2 List.mem_cons_self rfl
  have e2 : (l₂.map fun p => h p.1 p.2) = l₂.map fun p => g p.1 p.2 :=
    List.map_congr_left fun p hp => hh p.1 p.2 fun he => by
      subst he
      exact (List.nodup_cons.1 hnd'.2.1).1 (List.mem_map.2 ⟨p, hp, rfl⟩)
  rw [e1, e2]

variable (T H : Fin n → κ → A)

/-- The operator of an arrow end on the strand `i` for a colouring of `d` arrows. -/
def letterOp {d : ℕ} (φ : Fin d → κ) (i : Fin n) : ℕ ⊕ ℕ → A
  | Sum.inl c => if h : c < d then T i (φ ⟨c, h⟩) else 1
  | Sum.inr c => if h : c < d then H i (φ ⟨c, h⟩) else 1

omit [Fintype κ] in
omit [Fintype κ] in
/-- The operator of a head. -/
theorem letterOp_inr {d : ℕ} (φ : Fin d → κ) (i : Fin n) (c : Fin d) :
    letterOp T H φ i (Sum.inr (c : ℕ)) = H i (φ c) :=
  dif_pos c.2

/-- The weight of a family of words with `d` arrows: the sum over the colourings of the
products of the operators of the arrow ends. -/
noncomputable def wordWeight (w : Fin n → List (ℕ ⊕ ℕ)) (d : ℕ) : A :=
  ∑ φ : Fin d → κ, wordsProd (letterOp T H φ) w

/-- The weight of an arrow diagram on strands. -/
noncomputable def diagramWeight (D : StrandDiagram n) : A :=
  wordWeight T H D.1 D.degree

/-- The operators of a weight system of arrow diagrams on strands: with `C c d b` the
coefficient of `e b` in the bracket of `e c` and `e d`, tails commute, operators on different
strands commute, on each strand the heads represent the Lie algebra and act on the tails by
the coadjoint action, the constants are antisymmetric and every adjoint operator has trace
zero. -/
structure IsRep (C : κ → κ → κ → K) : Prop where
  antisymm : ∀ c d b, C c d b = -C d c b
  unimodular : ∀ b, ∑ a, C b a a = 0
  commute_T : ∀ i j a b, Commute (T i a) (T j b)
  commute_HT : ∀ i j, i ≠ j → ∀ a b, Commute (H i a) (T j b)
  commute_HH : ∀ i j, i ≠ j → ∀ a b, Commute (H i a) (H j b)
  lie_HT : ∀ i c a, H i c * T i a - T i a * H i c = ∑ b, C b c a • T i b
  lie_HH : ∀ i c d, H i c * H i d - H i d * H i c = ∑ b, C c d b • H i b

variable {T H} {C : κ → κ → κ → K}

omit [Fintype κ] in
/-- Moving an end `m` next to an end `m'` replaces the value at `m` by `1` and the value at `m'`
by the product of the two values in their order. -/
theorem prod_map_move (g : ℕ ⊕ ℕ → A) (m m' : ℕ ⊕ ℕ) (below : Bool) (e : ℕ ⊕ ℕ) :
    ((ArrowWord.move m m' below e).map g).prod =
      if e = m then 1 else if e = m' then (if below then g m * g m' else g m' * g m) else g e := by
  unfold ArrowWord.move
  split_ifs <;> simp

/-- The weights of the two diagrams in which an end is moved below, respectively above,
another end differ, colouring by colouring, by the commutator of the two operators in the
place of the second end. -/
theorem diagramWeight_reattach_sub (D : StrandDiagram n) {m m' : ℕ ⊕ ℕ}
    (hm : m ∈ ArrowWord.ends D.1) {i : Fin n} (hm' : m' ∈ D.1 i) (hne : m ≠ m') :
    diagramWeight T H (D.reattach m m' true) - diagramWeight T H (D.reattach m m' false) =
      ∑ φ : Fin D.degree → κ, wordsProd
        (fun j e => if e = m then 1 else if e = m' then
          letterOp T H φ j m * letterOp T H φ j m' - letterOp T H φ j m' * letterOp T H φ j m
          else letterOp T H φ j e) D.1 := by
  have hm'' : m' ∈ ArrowWord.ends D.1 := List.mem_flatMap.2 ⟨i, List.mem_finRange i, hm'⟩
  unfold diagramWeight wordWeight
  rw [StrandDiagram.degree_reattach_eq D hm hm'' hne true,
    StrandDiagram.degree_reattach_eq D hm hm'' hne false,
    StrandDiagram.reattach_val D hm hm'' hne true, StrandDiagram.reattach_val D hm hm'' hne false,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun φ _ => ?_
  obtain ⟨P, Q, hPQ⟩ := exists_slot (A := A) D.2.nodup hm'
    (fun j e => if e = m then 1 else letterOp T H φ j e)
  rw [wordsProd_flatMap, wordsProd_flatMap, hPQ, hPQ, hPQ]
  · simp only [prod_map_move, if_neg hne.symm, if_true, Bool.false_eq_true, if_false,
      mul_sub, sub_mul]
  all_goals
    intro j e he
    simp only [prod_map_move, if_neg he]

/-- The weight vanishes on TC. -/
theorem diagramWeight_tc (hR : IsRep T H C) (D : StrandDiagram n) {a b : ℕ} (ha : a < D.degree)
    (hb : b < D.degree) (hab : a ≠ b) :
    diagramWeight T H (D.reattach (Sum.inl a) (Sum.inl b) true) -
      diagramWeight T H (D.reattach (Sum.inl a) (Sum.inl b) false) = 0 := by
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 ((D.2.mem_ends (Sum.inl b)).2 hb)
  rw [diagramWeight_reattach_sub D ((D.2.mem_ends (Sum.inl a)).2 ha) hi
    fun h => hab (Sum.inl.inj h)]
  refine Finset.sum_eq_zero fun φ _ => ?_
  obtain ⟨P, Q, hPQ⟩ := exists_slot (A := A) D.2.nodup hi
    (fun j e => if e = Sum.inl a then 1 else letterOp T H φ j e)
  rw [hPQ _ fun j e he => by simp only [if_neg he]]
  simp only [if_neg fun h : (Sum.inl b : ℕ ⊕ ℕ) = Sum.inl a => hab (Sum.inl.inj h).symm, if_true,
    letterOp, dif_pos ha, dif_pos hb, (hR.commute_T i i _ _).eq, sub_self, mul_zero, zero_mul]

/-- The weight vanishes on 4T. -/
theorem diagramWeight_fourT (hR : IsRep T H C) (D : StrandDiagram n) {a b : ℕ}
    (ha : a < D.degree) (hb : b < D.degree) (hab : a ≠ b) :
    (diagramWeight T H (D.reattach (Sum.inr a) (Sum.inl b) true) -
      diagramWeight T H (D.reattach (Sum.inr a) (Sum.inl b) false)) +
    (diagramWeight T H (D.reattach (Sum.inr a) (Sum.inr b) true) -
      diagramWeight T H (D.reattach (Sum.inr a) (Sum.inr b) false)) = 0 := by
  classical
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 ((D.2.mem_ends (Sum.inl b)).2 hb)
  obtain ⟨k, -, hk⟩ := List.mem_flatMap.1 ((D.2.mem_ends (Sum.inr b)).2 hb)
  have hma := (D.2.mem_ends (Sum.inr a)).2 ha
  have hne₁ : (Sum.inr a : ℕ ⊕ ℕ) ≠ Sum.inl b := Sum.inr_ne_inl
  have hne₂ : (Sum.inr a : ℕ ⊕ ℕ) ≠ Sum.inr b := fun h => hab (Sum.inr.inj h)
  rw [diagramWeight_reattach_sub D hma hi hne₁, diagramWeight_reattach_sub D hma hk hne₂]
  let A' : Fin D.degree := ⟨a, ha⟩
  let B' : Fin D.degree := ⟨b, hb⟩
  let G : (Fin D.degree → κ) → κ → κ → A := fun φ x y => wordsProd
    (fun j e => if e = Sum.inr a then 1 else if e = Sum.inl b then T j x
      else if e = Sum.inr b then H j y else letterOp T H φ j e) D.1
  have h1 : ∀ φ : Fin D.degree → κ,
      wordsProd (fun j e => if e = Sum.inr a then 1 else if e = Sum.inl b then
          letterOp T H φ j (Sum.inr a) * letterOp T H φ j (Sum.inl b) -
            letterOp T H φ j (Sum.inl b) * letterOp T H φ j (Sum.inr a)
          else letterOp T H φ j e) D.1 =
        ∑ x, C x (φ A') (φ B') • G φ x (φ B') := by
    intro φ
    obtain ⟨P, Q, hPQ⟩ := exists_slot (A := A) D.2.nodup hi
      (fun j e => if e = Sum.inr a then 1 else letterOp T H φ j e)
    have hG : ∀ x, G φ x (φ B') = P * T i x * Q := by
      intro x
      refine (hPQ _ fun j e he => ?_).trans ?_
      · simp only [if_neg he]
        by_cases h2 : e = Sum.inr b
        · subst h2
          simp [Ne.symm hne₂, letterOp, hb, B']
        · simp [h2]
      · simp
    rw [hPQ _ fun j e he => by simp only [if_neg he]]
    simp only [if_neg hne₁.symm, if_true, letterOp, dif_pos ha, dif_pos hb]
    rw [hR.lie_HT, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [hG, mul_smul_comm, smul_mul_assoc]
  have h2 : ∀ φ : Fin D.degree → κ,
      wordsProd (fun j e => if e = Sum.inr a then 1 else if e = Sum.inr b then
          letterOp T H φ j (Sum.inr a) * letterOp T H φ j (Sum.inr b) -
            letterOp T H φ j (Sum.inr b) * letterOp T H φ j (Sum.inr a)
          else letterOp T H φ j e) D.1 =
        ∑ x, C (φ A') (φ B') x • G φ (φ B') x := by
    intro φ
    obtain ⟨P, Q, hPQ⟩ := exists_slot (A := A) D.2.nodup hk
      (fun j e => if e = Sum.inr a then 1 else letterOp T H φ j e)
    have hG : ∀ x, G φ (φ B') x = P * H k x * Q := by
      intro x
      refine (hPQ _ fun j e he => ?_).trans ?_
      · simp only [if_neg he]
        by_cases h2 : e = Sum.inl b
        · subst h2
          simp [Ne.symm hne₁, letterOp, hb, B']
        · simp [h2]
      · simp [Ne.symm hne₂]
    rw [hPQ _ fun j e he => by simp only [if_neg he]]
    simp only [if_neg hne₂.symm, if_true, letterOp, dif_pos ha, dif_pos hb]
    rw [hR.lie_HH, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by rw [hG, mul_smul_comm, smul_mul_assoc]
  simp only [h1, h2]
  have hAB : A' ≠ B' := fun h => hab (congrArg Fin.val h)
  have hG' : ∀ φ x y z, G (Function.update φ B' z) x y = G φ x y := by
    intro φ x y z
    refine wordsProd_congr fun j e _ => ?_
    by_cases e1 : e = Sum.inr a
    · simp [e1]
    by_cases e2 : e = Sum.inl b
    · simp [e2]
    by_cases e3 : e = Sum.inr b
    · simp [e3]
    simp only [if_neg e1, if_neg e2, if_neg e3]
    rcases e with c | c <;>
    · simp only [letterOp]
      split_ifs with hc
      · rw [Function.update_of_ne]
        intro h
        have hcb : c = b := congrArg Fin.val h
        subst hcb
        first | exact e2 rfl | exact e3 rfl
      · rfl
  let τ : (Fin D.degree → κ) × κ → (Fin D.degree → κ) × κ :=
    fun p => (Function.update p.1 B' p.2, p.1 B')
  have hτ : Function.Involutive τ := fun p => by simp [τ]
  have hswap : ∑ φ : Fin D.degree → κ, ∑ x, C (φ A') (φ B') x • G φ (φ B') x =
      ∑ φ : Fin D.degree → κ, ∑ x, C (φ A') x (φ B') • G φ x (φ B') := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv hτ.toPerm _ _ fun p => ?_
    simp [τ, Function.update_of_ne hAB, hG']
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun φ _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [← add_smul, hR.antisymm x (φ A') (φ B'), neg_add_cancel, zero_smul]

/-- The weight vanishes on RI. -/
theorem diagramWeight_ri (hR : IsRep T H C) (D : StrandDiagram n) {a : ℕ} (ha : a < D.degree) :
    diagramWeight T H (D.reattach (Sum.inr a) (Sum.inl a) true) -
      diagramWeight T H (D.reattach (Sum.inr a) (Sum.inl a) false) = 0 := by
  classical
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 ((D.2.mem_ends (Sum.inl a)).2 ha)
  rw [diagramWeight_reattach_sub D ((D.2.mem_ends (Sum.inr a)).2 ha) hi Sum.inr_ne_inl]
  let A' : Fin D.degree := ⟨a, ha⟩
  rw [← Equiv.sum_comp (Equiv.funSplitAt A' κ).symm, Fintype.sum_prod_type_right]
  refine Finset.sum_eq_zero fun r _ => ?_
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨c₀⟩⟩
  · simp
  obtain ⟨P, Q, hPQ⟩ := exists_slot (A := A) D.2.nodup hi
    (fun j e => if e = Sum.inr a then 1
      else letterOp T H ((Equiv.funSplitAt A' κ).symm (c₀, r)) j e)
  have hsum : ∑ c, (H i c * T i c - T i c * H i c) = 0 := by
    simp only [hR.lie_HT]
    rw [Finset.sum_comm]
    simp [← Finset.sum_smul, hR.unimodular]
  rw [← zero_mul Q, ← mul_zero P, ← hsum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hPQ _ fun j e he => ?_]
  · simp [letterOp, ha, A', Equiv.funSplitAt, Equiv.piSplitAt]
  · simp only [if_neg he]
    by_cases h1 : e = Sum.inr a
    · simp [h1]
    simp only [if_neg h1]
    rcases e with k | k <;>
    · simp only [letterOp]
      split_ifs with hk
      · have hne : (⟨k, hk⟩ : Fin D.degree) ≠ A' := fun h => by
          have hka : k = a := congrArg Fin.val h
          subst hka
          first | exact he rfl | exact h1 rfl
        simp [Equiv.funSplitAt, Equiv.piSplitAt, hne]
      · rfl

/-- The weight does not depend on the numbering of the arrows. -/
theorem diagramWeight_rename (D D' : StrandDiagram n) (σ : ℕ → ℕ)
    (h : D'.1 = ArrowWord.rename σ D.1) : diagramWeight T H D' = diagramWeight T H D := by
  classical
  have hd : D'.degree = D.degree := by
    unfold StrandDiagram.degree
    rw [h, ArrowWord.degree_rename]
  have hends : ArrowWord.ends D'.1 = (ArrowWord.ends D.1).map (Sum.map σ σ) := by
    rw [h]
    unfold ArrowWord.ends ArrowWord.rename
    rw [List.map_flatMap]
  have hσ : ∀ c, c < D.degree → σ c < D.degree := by
    intro c hc
    have hmem : Sum.inl (σ c) ∈ ArrowWord.ends D'.1 := by
      rw [hends]
      exact List.mem_map.2 ⟨Sum.inl c, (D.2.mem_ends _).2 hc, rfl⟩
    exact hd ▸ (D'.2.mem_ends _).1 hmem
  have hinj : Function.Injective fun c : Fin D.degree => (⟨σ c, hσ c c.2⟩ : Fin D.degree) := by
    intro c c' hcc
    have hn : ((ArrowWord.ends D.1).map (Sum.map σ σ)).Nodup := hends ▸ D'.2.nodup
    have e := List.inj_on_of_nodup_map hn ((D.2.mem_ends (Sum.inl (c : ℕ))).2 c.2)
      ((D.2.mem_ends (Sum.inl (c' : ℕ))).2 c'.2) (by simpa [Fin.ext_iff] using hcc)
    exact Fin.ext (Sum.inl.inj e)
  unfold diagramWeight wordWeight
  rw [hd, h]
  refine Fintype.sum_bijective
    (fun φ : Fin D.degree → κ => fun c : Fin D.degree => φ ⟨σ c, hσ c c.2⟩) ?_ _ _ fun φ => ?_
  · exact (Equiv.arrowCongr (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)).symm
      (Equiv.refl κ)).bijective
  · unfold ArrowWord.rename
    rw [show (fun i => (D.1 i).map (Sum.map σ σ)) =
        fun i => (D.1 i).flatMap fun e => [Sum.map σ σ e] from
      funext fun i => (List.map_eq_flatMap ..), wordsProd_flatMap]
    refine wordsProd_congr fun j e he => ?_
    have hlt := D.2.lt he
    rcases e with c | c <;>
    · change c < D.degree at hlt
      simp [letterOp, hlt, hσ c hlt]

omit [Fintype κ] in
/-- A product of products of commuting factors. -/
theorem prod_map_mul {ι : Type*} {l : List ι} (hl : l.Nodup) (f g : ι → A)
    (h : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Commute (g i) (f j)) :
    (l.map fun i => f i * g i).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hl' := List.nodup_cons.1 hl
    have hc : Commute (g i) (l.map f).prod := Commute.list_prod_right _ _ fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact h i List.mem_cons_self j (List.mem_cons_of_mem _ hj) fun e => hl'.1 (e ▸ hj)
    simp only [List.map_cons, List.prod_cons,
      ih hl'.2 fun i hi j hj => h i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj)]
    rw [mul_assoc, ← mul_assoc (g i), hc.eq]
    simp only [mul_assoc]

omit [Fintype κ] in
/-- The product of a family of concatenated words splits when the operators of different strands
commute. -/
theorem wordsProd_append (g : Fin n → ℕ ⊕ ℕ → A) (w w' : Fin n → List (ℕ ⊕ ℕ))
    (h : ∀ i j, i ≠ j → ∀ e e', Commute (g i e) (g j e')) :
    wordsProd g (fun i => w i ++ w' i) = wordsProd g w * wordsProd g w' := by
  unfold wordsProd
  simp only [List.map_append, List.prod_append]
  refine prod_map_mul (List.nodup_finRange n) _ _ fun i _ j _ hij => ?_
  refine Commute.list_prod_left _ _ fun x hx => Commute.list_prod_right _ _ fun y hy => ?_
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨e', -, rfl⟩ := List.mem_map.1 hy
  exact h i j hij e e'

/-- The operators of arrow ends on different strands commute. -/
theorem commute_letterOp (hR : IsRep T H C) {d : ℕ} (φ : Fin d → κ) {i j : Fin n} (hij : i ≠ j)
    (e e' : ℕ ⊕ ℕ) : Commute (letterOp T H φ i e) (letterOp T H φ j e') := by
  rcases e with c | c <;> rcases e' with c' | c' <;> simp only [letterOp] <;> split_ifs <;>
  first
    | exact Commute.one_left _
    | exact Commute.one_right _
    | exact hR.commute_T _ _ _ _
    | exact (hR.commute_HT _ _ hij.symm _ _).symm
    | exact hR.commute_HT _ _ hij _ _
    | exact hR.commute_HH _ _ hij _ _

/-- The weight is multiplicative for stacking. -/
theorem diagramWeight_mul (hR : IsRep T H C) (D E : StrandDiagram n) :
    diagramWeight T H (D * E) = diagramWeight T H D * diagramWeight T H E := by
  classical
  change diagramWeight T H (StrandDiagram.stack D E) = _
  unfold diagramWeight wordWeight
  rw [StrandDiagram.degree_stack, StrandDiagram.stack_val, Finset.sum_mul_sum,
    ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Fin.appendEquiv D.degree E.degree).symm _ _ fun φ => ?_
  obtain ⟨⟨φ₁, φ₂⟩, rfl⟩ := (Fin.appendEquiv D.degree E.degree).surjective φ
  rw [Equiv.symm_apply_apply]
  unfold wordsProd
  simp only [List.map_append, List.prod_append, List.map_map]
  rw [prod_map_mul (List.nodup_finRange n)]
  · refine congrArg₂ (· * ·) ?_ ?_ <;>
      refine congrArg List.prod (List.map_congr_left fun i _ =>
        congrArg List.prod (List.map_congr_left fun e he => ?_))
    · have hlt := D.2.lt he
      rcases e with c | c <;>
      · change c < D.degree at hlt
        simp only [letterOp, dif_pos hlt, dif_pos (show c < D.degree + E.degree by omega)]
        exact congrArg _ (Fin.append_left φ₁ φ₂ ⟨c, hlt⟩)
    · have hlt := E.2.lt he
      rcases e with c | c <;>
      · change c < E.degree at hlt
        simp only [Function.comp_apply, Sum.map_inl, Sum.map_inr, letterOp, dif_pos hlt,
          dif_pos (show c + D.degree < D.degree + E.degree by omega)]
        refine congrArg _ ((congrArg _ (Fin.ext ?_)).trans (Fin.append_right φ₁ φ₂ ⟨c, hlt⟩))
        simp [Nat.add_comm]
  · intro i _ j _ hij
    refine Commute.list_prod_left _ _ fun x hx => Commute.list_prod_right _ _ fun y hy => ?_
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨e', -, rfl⟩ := List.mem_map.1 hy
    exact commute_letterOp hR _ hij _ _

/-- The weight of the diagram without arrows is `1`. -/
theorem diagramWeight_one : diagramWeight T H (1 : StrandDiagram n) = 1 := by
  change diagramWeight T H (StrandDiagram.empty n) = 1
  unfold diagramWeight wordWeight
  rw [StrandDiagram.degree_empty]
  simp [wordsProd, StrandDiagram.empty]

/-- The weight on formal combinations of diagrams. -/
noncomputable def combWeight (hR : IsRep T H C) :
    MonoidAlgebra K (StrandDiagram n) →ₐ[K] A :=
  MonoidAlgebra.lift K A (StrandDiagram n)
    { toFun := diagramWeight T H
      map_one' := diagramWeight_one
      map_mul' := diagramWeight_mul hR }

/-- The weight of a single diagram with a coefficient. -/
theorem combWeight_single (hR : IsRep T H C) (D : StrandDiagram n) (c : K) :
    combWeight hR (MonoidAlgebra.single D c) = c • diagramWeight T H D :=
  MonoidAlgebra.lift_single _ _ _

/-- The weight vanishes on the relations of arrow diagrams on strands. -/
theorem combWeight_rel (hR : IsRep T H C) {r : MonoidAlgebra K (StrandDiagram n)}
    (hr : r ∈ arrowRelations K n) : combWeight hR r = 0 := by
  rcases hr with (⟨D, D', σ, hσ, rfl⟩ | ⟨D, a, b, ha, hb, hab, hr⟩) | ⟨D, a, ha, rfl⟩
  · rw [map_sub, combWeight_single, combWeight_single, diagramWeight_rename D D' σ hσ, sub_self]
  · rcases hr with rfl | rfl <;>
      simp only [formalSum, StrandDiagram.tcTerms, StrandDiagram.fourTTerms, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero, map_add, combWeight_single,
        Int.cast_one, Int.cast_neg, one_smul, neg_smul]
    · rw [← sub_eq_add_neg]
      exact diagramWeight_tc hR D (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hab
    · rw [← diagramWeight_fourT hR D (Finset.mem_range.1 ha) (Finset.mem_range.1 hb) hab]
      abel
  · simp only [formalSum, StrandDiagram.riTerms, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, map_add, combWeight_single, Int.cast_one, Int.cast_neg, one_smul,
      neg_smul]
    rw [← sub_eq_add_neg]
    exact diagramWeight_ri hR D (Finset.mem_range.1 ha)

/-- The weight system, as an algebra map on the algebra of arrow diagrams on strands. -/
noncomputable def weight (hR : IsRep T H C) : ArrowAlgebra K n →ₐ[K] A :=
  Ideal.Quotient.liftₐ _ (combWeight hR) fun x hx => by
    have hle : TwoSidedIdeal.span (arrowRelations K n) ≤ TwoSidedIdeal.ker (combWeight hR) :=
      TwoSidedIdeal.span_le.2 fun r hr => (TwoSidedIdeal.mem_ker _).2 (combWeight_rel hR hr)
    exact (TwoSidedIdeal.mem_ker _).1 (hle (TwoSidedIdeal.mem_asIdeal.1 hx))

/-- The weight of the class of a diagram. -/
theorem weight_of (hR : IsRep T H C) (D : StrandDiagram n) :
    weight hR (ArrowAlgebra.of K D) = diagramWeight T H D := by
  refine (Ideal.Quotient.liftₐ_apply _ _ _ _).trans ?_
  change combWeight hR (MonoidAlgebra.single D 1) = _
  rw [combWeight_single, one_smul]

end WeightSystem

end WFoamB
