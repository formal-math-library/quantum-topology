import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RelativeCochains
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.SquareTable.Equations

/-!
# A cocycle with a non-zero square on the table

A cocycle on the realisation of the nested intervals takes on the straight simplices values that
obey the equations of the table. So its square, summed over the prisms of the twelve top
generators, is its value on the prism of the first generator. As those prisms form a cycle, a
cocycle that is odd on the first prism has a square that is no coboundary.
-/

noncomputable section

namespace Canon.LinkHomology.SquareTable

open RealizationCohomology Canon.ModTwoCochain

/-- The sum of the cup product over the sets of four positions, as a sum over a list. -/
theorem pairSum_four (A B : Finset (Fin 6) → ZMod 2) :
    CupI.pairSum 4 A B =
      (quads.map fun U => A (CupI.part U false) * B (CupI.part U true)).sum := by
  obtain ⟨h, hnd⟩ := quads_eq
  rw [CupI.pairSum, h, List.sum_toFinset _ hnd]

/-- A quadratic form symmetric off the diagonal is its diagonal. -/
theorem sum_symmetric {N : ℕ} (x : Fin N → ZMod 2) (M : Fin N → Fin N → Bool)
    (h : ∀ i j, i ≠ j → M i j = M j i) :
    ∑ i, x i * ∑ j, (if M i j then x j else 0) = ∑ i, if M i i then x i else 0 := by
  have hx : ∀ z : ZMod 2, z * z = z := by decide
  induction N with
  | zero => simp
  | succ N ih =>
    have hsym : ∑ i : Fin N, x i.succ * (if M i.succ 0 then x 0 else 0) =
        x 0 * ∑ i : Fin N, if M 0 i.succ then x i.succ else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [h 0 i.succ (Fin.succ_ne_zero i).symm]
      cases M i.succ 0 <;> simp [mul_comm]
    have ih' := ih (fun i => x i.succ) (fun i j => M i.succ j.succ)
      fun i j hij => h _ _ ((Fin.succ_injective _).ne hij)
    simp only [Fin.sum_univ_succ, mul_add, Finset.sum_add_distrib, hsym, ih']
    rw [add_assoc, ← add_assoc (x 0 * ∑ i : Fin N, _), CharTwo.add_self_eq_zero, zero_add]
    cases M 0 0 <;> simp [hx]

/-- Cancelling equal entries in pairs does not change a sum modulo two. -/
theorem sum_map_oddPart (x : Fin 48 × List ℕ → ZMod 2) (L : List (Fin 48 × List ℕ)) :
    ((oddPart L).map x).sum = (L.map x).sum := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    rw [oddPart, List.foldr_cons, List.map_cons, List.sum_cons, ← ih, ← oddPart]
    split_ifs with h
    · rw [((List.perm_cons_erase (List.contains_iff_mem.1 h)).map x).sum_eq, List.map_cons,
        List.sum_cons, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    · rfl

section Values

variable {F : BurnsideCubeFunctor 8} {gen : ∀ v, F.obj v ≃ {g : Fin 48 // vertex g = v}}
  (hedge : IsEdgeTable gen)

/-- The realisation of the nested intervals. -/
abbrev Space : Type := (nestedBoxes hedge).refinement.Realization

variable {f : Cochain (Space hedge) 3}

/-- The value of a cochain on the simplex of a label. -/
def labelValue (f : Cochain (Space hedge) 3) (l : Fin 48 × List ℕ) : ZMod 2 :=
  f (simplex hedge 3 l.1 l.2)

/-- A combination of the values on the unknowns. -/
def combination (f : Cochain (Space hedge) 3) (m : ℕ) : ZMod 2 :=
  ∑ i : Fin unknowns.length, if m.testBit i then labelValue hedge f unknowns[i] else 0

/-- The empty combination is zero. -/
theorem combination_zero : combination hedge f 0 = 0 := by
  simp [combination]

/-- Exclusive or adds combinations. -/
theorem combination_xor (a b : ℕ) :
    combination hedge f (a ^^^ b) = combination hedge f a + combination hedge f b := by
  simp only [combination, ← Finset.sum_add_distrib, Nat.testBit_xor]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases a.testBit i <;> cases b.testBit i <;> simp [CharTwo.add_self_eq_zero]

/-- An entry of chosen corners. -/
theorem getD_chooseCorners {m n : ℕ} (vs : List ℕ) (e : Fin m → Fin n) (j : Fin m) :
    (chooseCorners vs e).getD j 0 = vs.getD (e j) 0 := by
  simp [chooseCorners, List.getD_eq_getElem?_getD]

/-- Restricting a simplex of the table chooses its corners. -/
theorem simplex_comp {q p : ℕ} (g : Fin 48) (vs : List ℕ) (e : Fin (p + 1) → Fin (q + 1)) :
    (simplex hedge q g vs).comp ⟨stdSimplex.map e, stdSimplex.continuous_map _⟩ =
      simplex hedge p g (chooseCorners vs e) := by
  refine ContinuousMap.ext fun t => ?_
  rw [simplex_apply]
  simp only [getD_chooseCorners]
  refine congrArg₂ ((nestedBoxes hedge).prism _) (Subtype.ext ?_) ?_
  · exact (straightSimplex_comp _ e t).symm
  · exact (straightSimplex_comp _ e t).symm

/-- A face of a simplex of the table. -/
theorem face_simplex {q : ℕ} (g : Fin 48) (vs : List ℕ) (i : Fin (q + 2)) :
    (simplex hedge (q + 1) g vs).face i = simplex hedge q g (chooseCorners vs i.succAbove) :=
  simplex_comp hedge g vs i.succAbove

/-- A relative cochain vanishes at the base point. -/
theorem cochain_const {q : ℕ} {a : Cochain (Space hedge) q} (ha : IsRelCochain {{base _}} a) :
    a (ContinuousMap.const _ (base _)) = 0 :=
  ha _ ⟨_, rfl, by rintro _ ⟨t, rfl⟩; rfl⟩

/-- The value on a simplex, read in its lowest place. -/
theorem value_normalise {q : ℕ} {a : Cochain (Space hedge) q} (ha : IsRelCochain {{base _}} a)
    {g : Fin 48} {w : List ℕ} (hw : admissible q g w) :
    a (simplex hedge q g w) = (normalise g w).elim 0 fun h => a (simplex hedge q h w) := by
  rcases hn : normalise g w with - | h
  · rw [simplex_eq_base hedge hw hn, cochain_const hedge ha]
    rfl
  · rw [simplex_eq_simplex hedge hw hn]
    rfl

/-- What is looked up is in the table. -/
theorem mem_of_lookup {T : List ((Fin 48 × List ℕ) × ℕ)} {l : Fin 48 × List ℕ} {m : ℕ}
    (h : lookup T l = some m) : (l, m) ∈ T := by
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
  have h' := List.find?_some he
  rw [beq_iff_eq] at h'
  exact h' ▸ List.mem_of_find?_eq_some he

/-- A looked-up sum has the recorded value. -/
theorem lookupSum_value {T : List ((Fin 48 × List ℕ) × ℕ)}
    (hT : ∀ e ∈ T, labelValue hedge f e.1 = combination hedge f e.2) :
    ∀ (ws : List (List ℕ)) (m : ℕ), ws.foldr (fun w o =>
      match lookup T (0, w), o with
      | some a, some b => some (a ^^^ b)
      | _, _ => none) (some 0) = some m →
      (ws.map fun w => f (simplex hedge 3 0 w)).sum = combination hedge f m := by
  intro ws
  induction ws with
  | nil =>
    intro m hm
    cases hm
    simp [combination_zero]
  | cons w ws ih =>
    intro m hm
    rw [List.foldr_cons] at hm
    split at hm
    · rename_i a b ha hb
      cases hm
      have hw := hT ((0, w), a) (mem_of_lookup ha)
      simp only [labelValue] at hw
      rw [List.map_cons, List.sum_cons, ih _ hb, combination_xor, hw]
    · cases hm

variable (hf : IsRelCocycle {{base _}} f)
include hf

/-- A face has the value recorded for it. -/
theorem faceTerm_value {T : List ((Fin 48 × List ℕ) × ℕ)}
    (hT : ∀ e ∈ T, labelValue hedge f e.1 = combination hedge f e.2) {l : Fin 48 × List ℕ}
    {g : Fin 48} {w : List ℕ} {b : Bool} {m : ℕ} (h : faceTerm T l g w = some (b, m)) :
    f (simplex hedge 3 g w) =
      (if b then labelValue hedge f l else 0) + combination hedge f m := by
  rw [faceTerm] at h
  split_ifs at h with hw
  rw [value_normalise hedge hf.1 hw]
  rcases hn : normalise g w with - | h'
  · simp only [hn, Option.some.injEq, Prod.mk.injEq] at h
    simp [← h.1, ← h.2, combination_zero]
  simp only [hn] at h
  split_ifs at h with hl
  · obtain rfl := beq_iff_eq.1 hl
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    simp [← h.1, ← h.2, combination_zero, labelValue]
  · obtain ⟨m', hm', e⟩ := Option.map_eq_some_iff.1 h
    cases e
    simpa [labelValue] using hT _ (mem_of_lookup hm')

/-- The faces of a boundary sum to their recorded values. -/
theorem sumTerms_value {T : List ((Fin 48 × List ℕ) × ℕ)}
    (hT : ∀ e ∈ T, labelValue hedge f e.1 = combination hedge f e.2) (l : Fin 48 × List ℕ)
    (g : Fin 48) : ∀ (ws : List (List ℕ)) (b : Bool) (m : ℕ), sumTerms T l g ws = some (b, m) →
      (ws.map fun w => f (simplex hedge 3 g w)).sum =
        (if b then labelValue hedge f l else 0) + combination hedge f m
  | [], b, m, h => by
    simp only [sumTerms, Option.some.injEq, Prod.mk.injEq] at h
    simp [← h.1, ← h.2, combination_zero]
  | w :: ws, b, m, h => by
    rw [sumTerms] at h
    split at h
    · rename_i b₁ m₁ b₂ m₂ h₁ h₂
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [List.map_cons, List.sum_cons, faceTerm_value hedge hf hT h₁,
        sumTerms_value hT l g ws _ _ h₂, ← h.1, ← h.2, combination_xor]
      generalize labelValue hedge f l = x
      generalize combination hedge f m₁ = y
      generalize combination hedge f m₂ = z
      revert x y z
      cases b₁ <;> cases b₂ <;> decide
    · cases h

/-- Derived entries record true values of a cocycle. -/
theorem derive_value : ∀ (ds : List ((Fin 48 × List ℕ) × (Fin 48 × List ℕ)))
    (T T' : List ((Fin 48 × List ℕ) × ℕ)),
    (∀ e ∈ T, labelValue hedge f e.1 = combination hedge f e.2) → derive T ds = some T' →
      ∀ e ∈ T', labelValue hedge f e.1 = combination hedge f e.2
  | [], T, T', hT, h => by
    cases h
    exact hT
  | (l, s) :: ds, T, T', hT, h => by
    rw [derive] at h
    split at h
    · rename_i m hm
      refine derive_value ds _ T' (fun e he => ?_) h
      rcases List.mem_cons.1 he with rfl | he
      · have hsum := sumTerms_value hedge hf hT l s.1 _ _ _ hm
        have hzero := congrFun hf.2 (simplex hedge 4 s.1 s.2)
        rw [modTwoCoboundary_apply] at hzero
        simp only [face_simplex, Pi.zero_apply] at hzero
        rw [List.map_map] at hsum
        simp only [Function.comp_def, ← List.ofFn_eq_map, List.sum_ofFn, hzero, if_true] at hsum
        exact (CharTwo.add_eq_zero.1 hsum.symm)
      · exact hT e he
    · cases h

/-- The table of values holds for every cocycle. -/
theorem valueTable_value :
    ∀ e ∈ valueTable, labelValue hedge f e.1 = combination hedge f e.2 := by
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 derive_ne_none
  rw [valueTable, hT, Option.getD_some]
  refine derive_value hedge hf _ _ T (fun e he => ?_) hT
  obtain ⟨⟨l, i⟩, hp, rfl⟩ := List.mem_map.1 he
  obtain ⟨hi, hl⟩ := List.mem_zipIdx' hp
  dsimp only
  rw [hl, combination, Finset.sum_eq_single ⟨i, hi⟩]
  · simp [Nat.testBit_two_pow_self]
  · intro j _ hj
    rw [if_neg]
    simp only [Nat.testBit_two_pow, decide_eq_true_eq]
    exact fun e => hj (Fin.ext e.symm)
  · simp

omit hf in
/-- The value on a face is the value on the retained corners. -/
theorem valueOnFace_eq {q : ℕ} (a : Cochain (Space hedge) q) (σ : SingularSimplex (Space hedge) 5)
    (A : Finset (Fin 6)) (hq : q = 3) :
    valueOnFace a σ A = if A.card = 2 then a (σ.comp ⟨stdSimplex.map
      (fun j : Fin (q + 1) => keep A (j.cast (by omega))),
        stdSimplex.continuous_map _⟩) else 0 := by
  subst hq
  have hc : Aᶜ.card = 4 ↔ A.card = 2 := by
    rw [Finset.card_compl, Fintype.card_fin]
    have := A.card_le_univ
    rw [Fintype.card_fin] at this
    omega
  rw [valueOnFace]
  by_cases h : A.card = 2
  · rw [dif_pos (hc.2 h), if_pos h]
    have e : (Aᶜ.orderEmbOfFin (hc.2 h) : Fin 4 → Fin 6) = keep A :=
      (Finset.orderEmbOfFin_unique (hc.2 h) (keep_spec A h).1
        (fun i j hij => (keep_spec A h).2 i j hij)).symm
    refine congrArg a (congrArg σ.comp (ContinuousMap.ext fun t => ?_))
    show stdSimplex.map _ t = stdSimplex.map _ t
    rw [e]
    rfl
  · rw [dif_neg (mt hc.1 h), if_neg h]

/-- A term of the product is a product of two combinations. -/
theorem cupTerm_value (g : Fin 48) (vs : List ℕ) (U : Finset (Fin 6)) {a b : ℕ}
    (h : cupTerm g vs U = some (a, b)) :
    valueOnFace f (simplex hedge 5 g vs) (CupI.part U false) *
        valueOnFace f (simplex hedge 5 g vs) (CupI.part U true) =
      combination hedge f a * combination hedge f b := by
  rw [valueOnFace_eq hedge f _ _ rfl, valueOnFace_eq hedge f _ _ rfl]
  rw [cupTerm] at h
  by_cases hU : (CupI.part U false).card = 2 ∧ (CupI.part U true).card = 2
  swap
  · rw [if_neg hU] at h
    cases h
    rcases not_and_or.1 hU with hU | hU <;> simp [hU, combination_zero]
  rw [if_pos hU] at h
  rw [if_pos hU.1, if_pos hU.2]
  simp only [Fin.cast_refl, id_eq, simplex_comp]
  dsimp only at h
  split_ifs at h with hadm
  rw [Bool.and_eq_true] at hadm
  rw [value_normalise hedge hf.1 hadm.1, value_normalise hedge hf.1 hadm.2]
  generalize chooseCorners vs (keep (CupI.part U false)) = A at h ⊢
  generalize chooseCorners vs (keep (CupI.part U true)) = B at h ⊢
  rcases hA : normalise g A with - | h₁
  · simp only [hA, Option.some.injEq, Prod.mk.injEq] at h
    simp [← h.1, ← h.2, combination_zero]
  rcases hB : normalise g B with - | h₂
  · simp only [hA, hB, Option.some.injEq, Prod.mk.injEq] at h
    simp [← h.1, ← h.2, combination_zero]
  simp only [hA, hB] at h
  generalize hT : valueTable = T at h
  rcases ha : lookup T (h₁, A) with - | a'
  · rw [ha] at h
    cases h
  rcases hb : lookup T (h₂, B) with - | b'
  · rw [ha, hb] at h
    cases h
  rw [ha, hb] at h
  cases h
  exact congrArg₂ (· * ·) (valueTable_value hedge hf ((h₁, A), a) (hT ▸ mem_of_lookup ha))
    (valueTable_value hedge hf ((h₂, B), b) (hT ▸ mem_of_lookup hb))

omit hf in
/-- A sum of products is a quadratic form in the unknowns. -/
theorem sum_products (terms : List (ℕ × ℕ)) :
    (terms.map fun t => combination hedge f t.1 * combination hedge f t.2).sum =
      ∑ i : Fin unknowns.length,
        labelValue hedge f unknowns[i] * combination hedge f (formRow terms i) := by
  induction terms with
  | nil => simp [formRow, combination_zero]
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons, ih]
    conv_lhs => rw [combination, Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases h : t.1.testBit i with - | -
    · simp [formRow, h]
    · rw [show formRow (t :: ts) i = t.2 ^^^ formRow ts i by simp [formRow, h], combination_xor,
        mul_add]
      simp

/-- The square of a cocycle on the top generators is its value on the first prism. -/
theorem sum_square_topSimplices :
    (topSimplices.map fun s => square f (simplex hedge 5 s.1 s.2)).sum =
      ((tops 0).map fun w => f (simplex hedge 3 0 w)).sum := by
  obtain ⟨m, hm, hform⟩ := form_eq_firstPrism
  have hterm : ∀ s ∈ topSimplices, ∀ U ∈ quads, ∃ t, cupTerm s.1 s.2 U = some t := fun s hs U hU =>
    Option.isSome_iff_exists.1 (List.all_eq_true.1 cupTerms_ne_none _
      (by unfold cupTerms; exact List.mem_flatMap.2 ⟨s, hs, List.mem_map.2 ⟨U, hU, rfl⟩⟩))
  have hsq : ∀ s ∈ topSimplices, square f (simplex hedge 5 s.1 s.2) =
      ((quads.map fun U => cupTerm s.1 s.2 U).reduceOption.map fun t =>
        combination hedge f t.1 * combination hedge f t.2).sum := fun s hs => by
    refine (pairSum_four (valueOnFace f (simplex hedge 5 s.1 s.2))
      (valueOnFace f (simplex hedge 5 s.1 s.2))).trans ?_
    have key : ∀ l : List (Finset (Fin 6)), (∀ U ∈ l, U ∈ quads) →
        (l.map fun U => valueOnFace f (simplex hedge 5 s.1 s.2) (CupI.part U false) *
          valueOnFace f (simplex hedge 5 s.1 s.2) (CupI.part U true)).sum =
        ((l.map fun U => cupTerm s.1 s.2 U).reduceOption.map fun t =>
          combination hedge f t.1 * combination hedge f t.2).sum := by
      intro l hl
      induction l with
      | nil => simp [List.reduceOption]
      | cons U l ih =>
        obtain ⟨⟨a, b⟩, hab⟩ := hterm s hs U (hl U List.mem_cons_self)
        simp only [List.map_cons, List.sum_cons, hab,
          cupTerm_value hedge hf _ _ _ hab, ih fun V hV => hl V (List.mem_cons_of_mem _ hV)]
        simp [List.reduceOption]
    exact key quads fun _ h => h
  have hall : ∀ L : List (Fin 48 × List ℕ), (∀ s ∈ L, s ∈ topSimplices) →
      (L.map fun s => square f (simplex hedge 5 s.1 s.2)).sum =
      ((L.flatMap fun s => quads.map fun U => cupTerm s.1 s.2 U).reduceOption.map fun t =>
        combination hedge f t.1 * combination hedge f t.2).sum := by
    intro L hL
    induction L with
    | nil => simp [List.reduceOption]
    | cons s L ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons,
        hsq s (hL s List.mem_cons_self), ih fun t ht => hL t (List.mem_cons_of_mem _ ht)]
      simp [List.reduceOption, List.filterMap_append]
  refine (hall _ fun _ h => h).trans ?_
  rw [show (topSimplices.flatMap fun s => quads.map fun U => cupTerm s.1 s.2 U) = cupTerms by
    unfold cupTerms; rfl]
  rw [sum_products]
  have hquad := sum_symmetric (fun i => labelValue hedge f unknowns[i])
    (fun i j => (formRow cupTerms.reduceOption i).testBit j) fun i j hij => by
      simp only [hform i i.2 j j.2, if_neg (Fin.val_ne_of_ne hij)]
  refine hquad.trans ?_
  have hfirst : ((tops 0).map fun w => f (simplex hedge 3 0 w)).sum = combination hedge f m :=
    lookupSum_value hedge (valueTable_value hedge hf) _ m (by unfold firstPrism at hm; exact hm)
  rw [hfirst, combination]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hform i i.2 i i.2, if_pos rfl]

omit hf in
/-- The top simplices are a cycle on based cochains. -/
theorem sum_coboundary_topSimplices {a : Cochain (Space hedge) 4} (ha : IsRelCochain {{base _}} a) :
    (topSimplices.map fun s => modTwoCoboundary (Space hedge) 4 a (simplex hedge 5 s.1 s.2)).sum =
      0 := by
  have hone : ∀ s ∈ topSimplices, modTwoCoboundary (Space hedge) 4 a (simplex hedge 5 s.1 s.2) =
      (((List.finRange 6).filterMap fun i =>
        (normalise s.1 (chooseCorners s.2 (Fin.succAbove i))).map
          (·, chooseCorners s.2 (Fin.succAbove i))).map
        fun l => a (simplex hedge 4 l.1 l.2)).sum := fun s hs => by
    have hadm := List.all_eq_true.1 (List.all_eq_true.1 topSimplices_admissible s hs)
    rw [modTwoCoboundary_apply, Fin.sum_univ_def]
    generalize List.finRange 6 = L at hadm ⊢
    induction L with
    | nil => simp
    | cons i L ih =>
      have hi := value_normalise hedge ha (hadm i List.mem_cons_self)
      rw [List.map_cons, List.sum_cons, face_simplex, hi,
        ih fun j hj => hadm j (List.mem_cons_of_mem _ hj), List.filterMap_cons]
      rcases normalise s.1 (chooseCorners s.2 (Fin.succAbove i)) with - | h <;> simp
  rw [List.map_congr_left hone]
  have : ((topFaces).map fun l => a (simplex hedge 4 l.1 l.2)).sum = 0 := by
    rw [← sum_map_oddPart fun l => a (simplex hedge 4 l.1 l.2), oddPart_topFaces, List.map_nil,
      List.sum_nil]
  rw [topFaces, List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map,
    List.map_map] at this
  exact this

/-- A cocycle that is odd on the prism of the first generator has a square that is no
coboundary. -/
theorem hasSquare_of_cocycle
    (h : f (simplex hedge 3 0 [0, 1, 5, 13]) + f (simplex hedge 3 0 [0, 4, 5, 13]) +
      f (simplex hedge 3 0 [0, 4, 12, 13]) = 1) :
    HasSquare ({{base _}} : Set (Set (Space hedge))) 3 := by
  refine ⟨f, hf, fun ⟨a, ha, e⟩ => ?_⟩
  have hsum := sum_square_topSimplices hedge hf
  rw [← e, sum_coboundary_topSimplices hedge ha, tops_zero] at hsum
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hsum
  rw [← add_assoc, h] at hsum
  exact zero_ne_one hsum

end Values

end Canon.LinkHomology.SquareTable

end
