import Canon.Lemmas.WFoam.StrandMap.Fold
import Canon.Lemmas.WFoam.StrandMap.Cable

/-!
# The zigzag of arrow diagrams on three strands

The zigzag joins three strands to one, reversing the middle one with the sign of a switch. At
each of the two bends an element cabled on the two strands of the bend cancels but for its
deletion: the two places of the end next to the bend are one place of the zigzag, with opposite
signs. Elements on the two pairs of strands, one above the other, zigzag to a product of folds.

## Main results

* `WFoamB.ArrowAlgebra.zigzag`: the zigzag.
* `WFoamB.ArrowAlgebra.zigzag_cable_mul`, `zigzag_mul_cable`: cabled elements at the bends.
* `WFoamB.ArrowAlgebra.zigzag_placeHom_mul_placeHom`: the middle of the zigzag.
-/

namespace WFoamB

variable {m n d : ℕ}

namespace StrandDiagram

variable {f : Fin m → Fin n} {L : Fin d ⊕ Fin d → Fin m} {D : StrandDiagram n}

/-- Changing the strand of one end within its fibre gives a lift. -/
theorem IsLift.update (h : IsLift f L D) (x : Fin d ⊕ Fin d) {b : Fin m} (hb : f b = f (L x)) :
    IsLift f (Function.update L x b) D := by
  intro i z hz
  have h' := h i z hz
  obtain ⟨j, hj, -⟩ := Option.map_eq_some_iff.1 h'
  obtain ⟨y, rfl⟩ : ∃ y : Fin d ⊕ Fin d, endOf y = z := by
    rcases z with a | a <;> simp only [liftAt] at hj <;> split_ifs at hj with ha
    exacts [⟨Sum.inl ⟨a, ha⟩, rfl⟩, ⟨Sum.inr ⟨a, ha⟩, rfl⟩]
  rw [liftAt_endOf] at h' ⊢
  by_cases hy : y = x
  · subst hy
    rw [Function.update_self, Option.map_some, hb]
    exact h'
  · rwa [Function.update_of_ne hy]

/-- The other ends keep their strands. -/
theorem liftAt_update_of_ne (L : Fin d ⊕ Fin d → Fin m) {x : Fin d ⊕ Fin d} (b : Fin m)
    {z : ℕ ⊕ ℕ} (hz : z ≠ endOf x) : liftAt (Function.update L x b) z = liftAt L z := by
  rcases z with a | a <;> simp only [liftAt] <;> split_ifs with h <;> try rfl
  all_goals
    rw [Function.update_of_ne]
    rintro rfl
    exact hz rfl

/-- The three strands joined to one, the middle one reversed. -/
def zigzag (D : StrandDiagram 3) : StrandDiagram 1 :=
  (D.reverseOn ![false, true, false]).reword ![[0, 1, 2]]

theorem zigzag_val (D : StrandDiagram 3) :
    D.zigzag.1 = fun _ => D.1 0 ++ (D.1 1).reverse ++ D.1 2 := by
  rw [zigzag, reword_val (by unfold IsRewiring; decide), reverseOn_val]
  funext q
  fin_cases q
  simp

theorem degree_zigzag (D : StrandDiagram 3) : D.zigzag.degree = D.degree := by
  rw [zigzag, degree_reword (by unfold IsRewiring; decide), degree_reverseOn]

/-- The middle of a zigzag: an element on the lower bend, then one on the upper bend. -/
theorem zigzag_stack_middle (A B : StrandDiagram 2) :
    ((stack (A.reword (collect (![1, 2] : Fin 2 → Fin 3)))
        (B.reword (collect (![0, 1] : Fin 2 → Fin 3)))).1 1).length =
      (A.1 0).length + (B.1 1).length ∧
    ∃ τ : ℕ → ℕ, (stack (((B.reverseOn fun _ => true).reverseOn ![true, false]).reword ![[0, 1]])
        ((A.reverseOn ![true, false]).reword ![[0, 1]])).1 =
      ArrowWord.rename τ (stack (A.reword (collect (![1, 2] : Fin 2 → Fin 3)))
        (B.reword (collect (![0, 1] : Fin 2 → Fin 3)))).zigzag.1 := by
  have hA : (A.reword (collect (![1, 2] : Fin 2 → Fin 3))).1 = ![[], A.1 0, A.1 1] := by
    rw [reword_val (isRewiring_collect _)]
    funext q
    fin_cases q <;> simp [collect, List.finRange_succ]
  have hB : (B.reword (collect (![0, 1] : Fin 2 → Fin 3))).1 = ![B.1 0, B.1 1, []] := by
    rw [reword_val (isRewiring_collect _)]
    funext q
    fin_cases q <;> simp [collect, List.finRange_succ]
  have hd : (A.reword (collect (![1, 2] : Fin 2 → Fin 3))).degree = A.degree :=
    degree_reword (isRewiring_collect _) A
  have hF : IsRewiring (![[0, 1]] : Fin 1 → List (Fin 2)) := by unfold IsRewiring; decide
  refine ⟨by simp [stack_val, hA, hB],
    fun k => if k < A.degree then k + B.degree else k - A.degree, ?_⟩
  funext q
  obtain rfl : q = 0 := Subsingleton.elim _ _
  have e1 : ∀ l : List (ℕ ⊕ ℕ), l.map (Sum.map
        ((fun k => if k < A.degree then k + B.degree else k - A.degree) ∘ fun x => x + A.degree)
        ((fun k => if k < A.degree then k + B.degree else k - A.degree) ∘ fun x => x + A.degree)) =
      l := fun l => by
    refine (List.map_congr_left fun z _ => ?_).trans (List.map_id l)
    rcases z with k | k <;> simp
  have e2 : ∀ i, (A.1 i).map (Sum.map
        (fun k => if k < A.degree then k + B.degree else k - A.degree)
        (fun k => if k < A.degree then k + B.degree else k - A.degree)) =
      (A.1 i).map (Sum.map (· + B.degree) (· + B.degree)) := fun i => by
    refine List.map_congr_left fun z hz => ?_
    have := ArrowWord.IsValid.lt A.2 hz
    rcases z with k | k <;> simp only [Sum.elim_inl, Sum.elim_inr, id_eq] at this <;>
      simp [StrandDiagram.degree, this]
  simp [zigzag_val, stack_val, reword_val hF, reverseOn_val, hd, hA, hB, degree_reword hF,
    degree_reverseOn, ArrowWord.rename, e1, e2]

end StrandDiagram

namespace ArrowAlgebra

open StrandDiagram

variable {K : Type*} [Field K] {M : Type*} [AddCommGroup M] [Module K M]

/-- A linear map cancels on a cabling when moving one end within its pair changes the sign. -/
theorem map_cable_eq_zero {f : Fin m → Fin n} (F : ArrowAlgebra K m →ₗ[K] M)
    (D : StrandDiagram n) {x : Fin D.degree ⊕ Fin D.degree} {a b : Fin m} (hab : a ≠ b)
    (hf : f b = f a) (hx : endOf x ∈ D.1 (f a)) (hfib : ∀ j, f j = f a → j = a ∨ j = b)
    (h : ∀ L, IsLift f L D → L x = a →
      F (of K (liftTo f L D)) + F (of K (liftTo f (Function.update L x b) D)) = 0) :
    F (cable K f (of K D)) = 0 := by
  rw [cable_of f D rfl, liftSum, map_sum]
  have hLx : ∀ L, IsLift f L D → f (L x) = f a := fun L hL => by
    have := hL _ _ hx
    rwa [liftAt_endOf, Option.map_some, Option.some_inj] at this
  have hup : ∀ L : Fin D.degree ⊕ Fin D.degree → Fin m, L x = b → Function.update (Function.update L x a) x b = L := fun L e => by
    rw [Function.update_idem, ← e, Function.update_eq_self]
  refine Finset.sum_involution
    (fun L _ => Function.update L x (if L x = a then b else a)) (fun L hL => ?_)
    (fun L hL _ e => ?_) (fun L hL => ?_) (fun L hL => ?_)
  · have hL' := (Finset.mem_filter.1 hL).2
    rcases hfib _ (hLx L hL') with e | e
    · rw [if_pos e]
      exact h L hL' e
    · rw [if_neg (e ▸ hab.symm), add_comm]
      have := h _ (hL'.update x (b := a) (hLx L hL').symm) (Function.update_self ..)
      rwa [hup L e] at this
  · have e' := congrFun e x
    rw [Function.update_self] at e'
    rcases hfib _ (hLx L (Finset.mem_filter.1 hL).2) with h' | h'
    · rw [if_pos h'] at e'
      exact hab (h'.symm.trans e'.symm)
    · rw [if_neg (h' ▸ hab.symm)] at e'
      exact hab (e'.trans h')
  · have hL' := (Finset.mem_filter.1 hL).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hL'.update x ?_⟩
    rw [hLx L hL']
    split_ifs
    exacts [hf, rfl]
  · rcases hfib _ (hLx L (Finset.mem_filter.1 hL).2) with h' | h'
    · simp [h', hab.symm]
    · simp [h', hab.symm]

variable (K) in
/-- **The zigzag**: join three strands to one, reversing the middle one. -/
noncomputable def zigzag : ArrowAlgebra K 3 →ₗ[K] ArrowAlgebra K 1 :=
  reword K ![[0, 1, 2]] (by unfold IsRewiring; decide) ∘ₗ
    switchStrands K ![false, true, false]

theorem zigzag_of (D : StrandDiagram 3) :
    zigzag K (of K D) = (-1 : K) ^ (D.1 1).length • of K D.zigzag := by
  rw [zigzag, LinearMap.comp_apply, switchStrands_of, map_smul, reword_of, endsOn,
    show (List.finRange 3).filter ![false, true, false] = [1] by decide]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rfl

theorem zigzag_mem_degreePart (k : ℕ) (x : ArrowAlgebra K 3) (hx : x ∈ degreePart K 3 k) :
    zigzag K x ∈ degreePart K 1 k :=
  reword_mem_degreePart (by unfold IsRewiring; decide) k (switchStrands_mem_degreePart _ k x hx)

/-- A diagram all of whose ends lie over one strand has one lift when that strand is single. -/
theorem cable_eq_of_nil {f : Fin m → Fin 2} {a : Fin m} (ha : f a = 0)
    (hf : ∀ j, f j = 0 → j = a) {D : StrandDiagram 2} (hD : D.1 1 = []) :
    IsLift f (fun _ : Fin D.degree ⊕ Fin D.degree => a) D ∧
      cable K f (of K D) = of K (liftTo f (fun _ : Fin D.degree ⊕ Fin D.degree => a) D) := by
  have hi : ∀ (i : Fin 2) (z : ℕ ⊕ ℕ), z ∈ D.1 i → i = 0 := fun i z hz => by
    fin_cases i
    · rfl
    · exact absurd hz (by simp [hD])
  have hl : IsLift f (fun _ : Fin D.degree ⊕ Fin D.degree => a) D := fun i z hz => by
    obtain ⟨y, rfl⟩ := exists_endOf_of_mem rfl hz
    rw [liftAt_endOf, Option.map_some, ha, hi i _ hz]
  refine ⟨hl, ?_⟩
  rw [cable_of f D rfl, liftSum]
  refine Finset.sum_eq_single_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩)
    fun L hL hne => absurd (funext fun y => ?_) hne
  obtain ⟨i, hy⟩ := exists_strand_endOf rfl y
  have := (Finset.mem_filter.1 hL).2 i _ hy
  rw [liftAt_endOf, Option.map_some, Option.some_inj, hi i _ hy] at this
  exact hf _ this

/-- A diagram with nothing over the bend goes to the start of the zigzag. -/
theorem zigzag_cable_mul_of_nil {D : StrandDiagram 2} (hD : D.1 1 = []) (E : StrandDiagram 3) :
    zigzag K (cable K ![0, 1, 1] (of K D) * of K E) =
      cable K ![0] (of K D) * zigzag K (of K E) := by
  obtain ⟨h3, e3⟩ := cable_eq_of_nil (K := K) (f := (![0, 1, 1] : Fin 3 → Fin 2)) (a := 0) rfl
    (by decide) hD
  obtain ⟨h1, e1⟩ := cable_eq_of_nil (K := K) (f := (![0] : Fin 1 → Fin 2)) (a := 0) rfl
    (by decide) hD
  rw [e3, e1, ← of_mul, zigzag_of, zigzag_of, mul_smul_comm, ← of_mul]
  set A := liftTo ![0, 1, 1] (fun _ : Fin D.degree ⊕ Fin D.degree => (0 : Fin 3)) D
  have hA : A.1 0 = (liftTo ![0] (fun _ : Fin D.degree ⊕ Fin D.degree => (0 : Fin 1)) D).1 0 ∧
      A.1 1 = [] ∧ A.1 2 = [] := by
    rw [liftTo_val h3, liftTo_val h1]
    refine ⟨List.filter_congr fun z hz => ?_, by simp [hD], by simp [hD]⟩
    obtain ⟨y, rfl⟩ := exists_endOf_of_mem (i := (0 : Fin 2)) rfl hz
    simp [liftAt_endOf]
  change (-1 : K) ^ ((stack A E).1 1).length • of K (stack A E).zigzag =
    (-1 : K) ^ (E.1 1).length • of K (stack _ E.zigzag)
  refine congrArg₂ (fun (k : ℕ) (T : StrandDiagram 1) => (-1 : K) ^ k • of K T)
    (by simp [stack_val, hA.2.1]) (Subtype.ext (funext fun q => ?_))
  obtain rfl : q = 0 := Subsingleton.elim _ _
  simp only [zigzag_val, stack_val, hA.2.1, hA.2.2, hA.1, List.nil_append, List.map_append,
    List.map_reverse, List.append_assoc, degree_liftTo h3, degree_liftTo h1, A]

/-- A diagram with an end over the bend cancels. -/
theorem zigzag_cable_mul_of_cons {D : StrandDiagram 2} {e : ℕ ⊕ ℕ} {t : List (ℕ ⊕ ℕ)}
    (hD : D.1 1 = e :: t) (E : StrandDiagram 3) :
    zigzag K (cable K ![0, 1, 1] (of K D) * of K E) = 0 := by
  obtain ⟨x, rfl⟩ := exists_endOf_of_mem (i := (1 : Fin 2)) (D := D) rfl
    (z := e) (by rw [hD]; exact List.mem_cons_self)
  refine map_cable_eq_zero (f := (![0, 1, 1] : Fin 3 → Fin 2))
    (zigzag K ∘ₗ LinearMap.mulRight K (of K E)) D (x := x) (a := 1) (b := 2) (by decide) rfl
    (by rw [show (![0, 1, 1] : Fin 3 → Fin 2) 1 = 1 from rfl, hD]; exact List.mem_cons_self)
    (by decide) fun L hL hLx => ?_
  have hL' : IsLift ![0, 1, 1] (Function.update L x 2) D := hL.update x (by rw [hLx]; rfl)
  set A := liftTo ![0, 1, 1] L D
  set B := liftTo ![0, 1, 1] (Function.update L x 2) D
  have hne : ∀ z ∈ t, z ≠ endOf x := by
    have h1 := (List.nodup_flatMap.1 (ArrowWord.IsValid.nodup D.2)).1 1 (List.mem_finRange _)
    rw [hD] at h1
    exact fun z hz h => (List.nodup_cons.1 h1).1 (h ▸ hz)
  have hu : ∀ z, z ≠ endOf x → liftAt (Function.update L x 2) z = liftAt L z := fun z hz =>
    liftAt_update_of_ne L 2 hz
  have h0 : B.1 0 = A.1 0 := by
    rw [liftTo_val hL, liftTo_val hL']
    refine List.filter_congr fun z hz => ?_
    rw [hu]
    rintro rfl
    have := hL 0 _ hz
    rw [liftAt_endOf, hLx, Option.map_some] at this
    exact absurd (Option.some.inj this) (by decide)
  obtain ⟨p, q, hA1, hA2, hB1, hB2⟩ : ∃ p q, A.1 1 = endOf x :: p ∧ A.1 2 = q ∧ B.1 1 = p ∧
      B.1 2 = endOf x :: q := by
    refine ⟨t.filter fun z => decide (liftAt L z = some (1 : Fin 3)),
      t.filter fun z => decide (liftAt L z = some (2 : Fin 3)), ?_, ?_, ?_, ?_⟩
    all_goals
      first
        | rw [liftTo_val hL]
        | rw [liftTo_val hL']
      change List.filter _ (D.1 1) = _
      rw [hD, List.filter_cons, liftAt_endOf]
      simp only [hLx, Function.update_self]
      simp +decide
    all_goals exact List.filter_congr fun z hz => by rw [hu z (hne z hz)]
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, ← of_mul, zigzag_of]
  change (-1 : K) ^ ((stack A E).1 1).length • of K (stack A E).zigzag +
    (-1 : K) ^ ((stack B E).1 1).length • of K (stack B E).zigzag = 0
  have hw : (stack A E).zigzag = (stack B E).zigzag := by
    refine Subtype.ext (funext fun r => ?_)
    simp [zigzag_val, stack_val, h0, hA1, hA2, hB1, hB2, A, B, degree_liftTo hL,
      degree_liftTo hL']
  have hlen : ((stack A E).1 1).length = ((stack B E).1 1).length + 1 := by
    simp [stack_val, hA1, hB1]
  rw [hw, hlen, pow_succ, mul_neg_one, neg_smul, neg_add_cancel]

/-- **At the lower bend** a cabled element leaves its deletion. -/
theorem zigzag_cable_mul (y : ArrowAlgebra K 2) (X : ArrowAlgebra K 3) :
    zigzag K (cable K ![0, 1, 1] y * X) = cable K ![0] y * zigzag K X := by
  induction y using induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, add_mul, ha, hb]
  | hof c D =>
    induction X using induction_of with
    | h0 => simp
    | hadd a b ha hb => simp only [mul_add, map_add, ha, hb]
    | hof e E =>
      simp only [map_smul, smul_mul_smul_comm]
      congr 1
      cases hD : D.1 1 with
      | nil => exact zigzag_cable_mul_of_nil hD E
      | cons e₁ t =>
        rw [zigzag_cable_mul_of_cons hD E, cable_of (![0] : Fin 1 → Fin 2) D rfl, liftSum,
          Finset.sum_eq_zero fun L hL => ?_, zero_mul]
        obtain ⟨x, hx⟩ := exists_endOf_of_mem (i := (1 : Fin 2)) (D := D) rfl
          (z := e₁) (by rw [hD]; exact List.mem_cons_self)
        have := (Finset.mem_filter.1 hL).2 1 (endOf x) (by rw [hD, hx]; exact List.mem_cons_self)
        rw [liftAt_endOf, Option.map_some, Subsingleton.elim (L x) 0] at this
        exact absurd (Option.some.inj this) (by decide)

/-- A diagram with nothing over the upper bend goes to the end of the zigzag. -/
theorem zigzag_mul_cable_of_nil {D : StrandDiagram 2} (hD : D.1 0 = []) (E : StrandDiagram 3) :
    zigzag K (of K E * cable K ![0, 0, 1] (of K D)) =
      zigzag K (of K E) * cable K ![1] (of K D) := by
  have hi : ∀ (i : Fin 2) (z : ℕ ⊕ ℕ), z ∈ D.1 i → i = 1 := fun i z hz => by
    fin_cases i
    · exact absurd hz (by simp [hD])
    · rfl
  have key : ∀ {k : ℕ} (f : Fin k → Fin 2) (a : Fin k), f a = 1 → (∀ j, f j = 1 → j = a) →
      IsLift f (fun _ : Fin D.degree ⊕ Fin D.degree => a) D ∧
        cable K f (of K D) = of K (liftTo f (fun _ : Fin D.degree ⊕ Fin D.degree => a) D) := by
    intro k f a ha hf
    have hl : IsLift f (fun _ : Fin D.degree ⊕ Fin D.degree => a) D := fun i z hz => by
      obtain ⟨y, rfl⟩ := exists_endOf_of_mem rfl hz
      rw [liftAt_endOf, Option.map_some, ha, hi i _ hz]
    refine ⟨hl, ?_⟩
    rw [cable_of f D rfl, liftSum]
    refine Finset.sum_eq_single_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩)
      fun L hL hne => absurd (funext fun y => ?_) hne
    obtain ⟨i, hy⟩ := exists_strand_endOf rfl y
    have := (Finset.mem_filter.1 hL).2 i _ hy
    rw [liftAt_endOf, Option.map_some, Option.some_inj, hi i _ hy] at this
    exact hf _ this
  obtain ⟨h3, e3⟩ := key (![0, 0, 1] : Fin 3 → Fin 2) 2 rfl (by decide)
  obtain ⟨h1, e1⟩ := key (![1] : Fin 1 → Fin 2) 0 rfl (by decide)
  rw [e3, e1, ← of_mul, zigzag_of, zigzag_of, smul_mul_assoc, ← of_mul]
  set A := liftTo ![0, 0, 1] (fun _ : Fin D.degree ⊕ Fin D.degree => (2 : Fin 3)) D
  have hA : A.1 0 = [] ∧ A.1 1 = [] ∧
      A.1 2 = (liftTo ![1] (fun _ : Fin D.degree ⊕ Fin D.degree => (0 : Fin 1)) D).1 0 := by
    rw [liftTo_val h3, liftTo_val h1]
    refine ⟨by simp [hD], by simp [hD], List.filter_congr fun z hz => ?_⟩
    obtain ⟨y, rfl⟩ := exists_endOf_of_mem (i := (1 : Fin 2)) rfl hz
    simp [liftAt_endOf]
  change (-1 : K) ^ ((stack E A).1 1).length • of K (stack E A).zigzag =
    (-1 : K) ^ (E.1 1).length • of K (stack E.zigzag _)
  refine congrArg₂ (fun (k : ℕ) (T : StrandDiagram 1) => (-1 : K) ^ k • of K T)
    (by simp [stack_val, hA.2.1]) (Subtype.ext (funext fun q => ?_))
  obtain rfl : q = 0 := Subsingleton.elim _ _
  simp only [zigzag_val, stack_val, hA.1, hA.2.1, hA.2.2, List.map_nil, List.append_nil,
    List.append_assoc, degree_zigzag]

/-- A diagram with an end over the upper bend cancels. -/
theorem zigzag_mul_cable_of_concat {D : StrandDiagram 2} {e : ℕ ⊕ ℕ} {t : List (ℕ ⊕ ℕ)}
    (hD : D.1 0 = t ++ [e]) (E : StrandDiagram 3) :
    zigzag K (of K E * cable K ![0, 0, 1] (of K D)) = 0 := by
  obtain ⟨x, rfl⟩ := exists_endOf_of_mem (i := (0 : Fin 2)) (D := D) rfl
    (z := e) (by rw [hD]; exact List.mem_concat_self)
  refine map_cable_eq_zero (f := (![0, 0, 1] : Fin 3 → Fin 2))
    (zigzag K ∘ₗ LinearMap.mulLeft K (of K E)) D (x := x) (a := 0) (b := 1) (by decide) rfl
    (by rw [show (![0, 0, 1] : Fin 3 → Fin 2) 0 = 0 from rfl, hD]; exact List.mem_concat_self)
    (by decide) fun L hL hLx => ?_
  have hL' : IsLift ![0, 0, 1] (Function.update L x 1) D := hL.update x (by rw [hLx]; rfl)
  set A := liftTo ![0, 0, 1] L D
  set B := liftTo ![0, 0, 1] (Function.update L x 1) D
  have hne : ∀ z ∈ t, z ≠ endOf x := by
    have h1 := (List.nodup_flatMap.1 (ArrowWord.IsValid.nodup D.2)).1 0 (List.mem_finRange _)
    rw [hD] at h1
    exact fun z hz h => (List.nodup_append.1 h1).2.2 z hz _ List.mem_cons_self h
  have hu : ∀ z, z ≠ endOf x → liftAt (Function.update L x 1) z = liftAt L z := fun z hz =>
    liftAt_update_of_ne L 1 hz
  have h2 : B.1 2 = A.1 2 := by
    rw [liftTo_val hL, liftTo_val hL']
    refine List.filter_congr fun z hz => ?_
    rw [hu]
    rintro rfl
    have := hL 1 _ hz
    rw [liftAt_endOf, hLx, Option.map_some] at this
    exact absurd (Option.some.inj this) (by decide)
  obtain ⟨p, q, hA0, hA1, hB0, hB1⟩ : ∃ p q, A.1 0 = p ++ [endOf x] ∧ A.1 1 = q ∧ B.1 0 = p ∧
      B.1 1 = q ++ [endOf x] := by
    refine ⟨t.filter fun z => decide (liftAt L z = some (0 : Fin 3)),
      t.filter fun z => decide (liftAt L z = some (1 : Fin 3)), ?_, ?_, ?_, ?_⟩
    all_goals
      first
        | rw [liftTo_val hL]
        | rw [liftTo_val hL']
      change List.filter _ (D.1 0) = _
      rw [hD, List.filter_append, List.filter_singleton, liftAt_endOf]
      simp only [hLx, Function.update_self]
      simp +decide
    all_goals exact List.filter_congr fun z hz => by rw [hu z (hne z hz)]
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← of_mul, zigzag_of]
  change (-1 : K) ^ ((stack E A).1 1).length • of K (stack E A).zigzag +
    (-1 : K) ^ ((stack E B).1 1).length • of K (stack E B).zigzag = 0
  have hw : (stack E A).zigzag = (stack E B).zigzag := by
    refine Subtype.ext (funext fun r => ?_)
    simp [zigzag_val, stack_val, h2, hA0, hA1, hB0, hB1, A, B]
  have hlen : ((stack E B).1 1).length = ((stack E A).1 1).length + 1 := by
    simp [stack_val, hA1, hB1]
    omega
  rw [hw, hlen, pow_succ, mul_neg_one, neg_smul, add_neg_cancel]

/-- **At the upper bend** a cabled element leaves its deletion. -/
theorem zigzag_mul_cable (y : ArrowAlgebra K 2) (X : ArrowAlgebra K 3) :
    zigzag K (X * cable K ![0, 0, 1] y) = zigzag K X * cable K ![1] y := by
  induction y using induction_of with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, mul_add, ha, hb]
  | hof c D =>
    induction X using induction_of with
    | h0 => simp
    | hadd a b ha hb => simp only [add_mul, map_add, ha, hb]
    | hof e E =>
      simp only [map_smul, smul_mul_smul_comm]
      congr 1
      rcases (D.1 0).eq_nil_or_concat' with hD | ⟨t, e₁, hD⟩
      · exact zigzag_mul_cable_of_nil hD E
      · rw [zigzag_mul_cable_of_concat hD E, cable_of (![1] : Fin 1 → Fin 2) D rfl, liftSum,
          Finset.sum_eq_zero fun L hL => ?_, mul_zero]
        obtain ⟨x, hx⟩ := exists_endOf_of_mem (i := (0 : Fin 2)) (D := D) rfl
          (z := e₁) (by rw [hD]; exact List.mem_concat_self)
        have := (Finset.mem_filter.1 hL).2 0 (endOf x) (by rw [hD, hx]; exact List.mem_concat_self)
        rw [liftAt_endOf, Option.map_some, Subsingleton.elim (L x) 0] at this
        exact absurd (Option.some.inj this) (by decide)

variable [CharZero K]

/-- **Between the bends**: elements on the two pairs of strands, the one on the lower bend first,
give the fold of the second, reversed, times the fold of the first. -/
theorem zigzag_placeHom_mul_placeHom (a b : ArrowAlgebra K 2) :
    zigzag K (placeHom K (![1, 2] : Fin 2 → Fin 3) (by decide) a *
        placeHom K ![0, 1] (by decide) b) =
      fold K (switchStrands K (fun _ => true) b) * fold K a := by
  induction a using induction_of with
  | h0 => simp
  | hadd a a' ha ha' => simp only [map_add, add_mul, mul_add, ha, ha']
  | hof c A =>
    induction b using induction_of with
    | h0 => simp
    | hadd b b' hb hb' => simp only [map_add, add_mul, mul_add, hb, hb']
    | hof e B =>
      simp only [map_smul, smul_mul_smul_comm, mul_comm e c]
      congr 1
      have hev : Even (StrandDiagram.endsOn (fun _ : Fin 2 => true) B) :=
        ⟨B.degree, by
          unfold StrandDiagram.endsOn
          rw [List.filter_eq_self.2 fun i _ => rfl]
          exact (ArrowWord.length_ends B.2).trans (two_mul _)⟩
      have hp : ((-1 : K) ^ (B.1 0).length) = (-1) ^ (B.1 1).length := by
        have h : StrandDiagram.endsOn (fun _ : Fin 2 => true) B =
            (B.1 0).length + (B.1 1).length := by
          simp [StrandDiagram.endsOn, List.finRange_succ]
        rw [h] at hev
        rcases Nat.even_or_odd (B.1 0).length with h' | h'
        · rw [h'.neg_one_pow, ((Nat.even_add.1 hev).1 h').neg_one_pow]
        · rw [h'.neg_one_pow, (Nat.not_even_iff_odd.1 fun h'' =>
            Nat.not_even_iff_odd.2 h' ((Nat.even_add.1 hev).2 h'')).neg_one_pow]
      have hfold : ∀ C : StrandDiagram 2, fold K (of K C) =
          (-1 : K) ^ (C.1 0).length • of K ((C.reverseOn ![true, false]).reword ![[0, 1]]) := by
        intro C
        change foldLin K (of K C) = _
        rw [foldLin, LinearMap.comp_apply, switchStrands_of, map_smul, reword_of,
          StrandDiagram.endsOn, show (List.finRange 2).filter ![true, false] = [0] by decide]
        simp
      rw [placeHom_of, placeHom_of, ← of_mul, zigzag_of, switchStrands_of, hev.neg_one_pow,
        one_smul, hfold, hfold, smul_mul_smul_comm, ← of_mul, reverseOn_val]
      obtain ⟨hlen, τ, hτ⟩ := zigzag_stack_middle A B
      have hmul : ∀ {l} (X Y : StrandDiagram l), X * Y = StrandDiagram.stack X Y := fun _ _ => rfl
      rw [hmul, hmul]
      rw [hlen, pow_add, ← hp]
      simp only [if_true, List.length_reverse]
      rw [mul_comm]
      rw [of_eq_of_rename' τ hτ]

end ArrowAlgebra

end WFoamB
