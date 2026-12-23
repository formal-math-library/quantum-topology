import Canon.Other.Proofs.Knot.Diagram.Basic
import Canon.Other.Proofs.Lemmas.Complexity.Program.CodedList
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sets

/-!
# Counting classes in polynomial time

Two maps of a finite set, given as lists of numbers, divide it into classes by their closures; the
number of these classes is a polynomial-time function of the two lists.

## Main results

* `Canon.Complexity.classCount_eq`: the count on lists is `Canon.numClassesUnder`.
* `Canon.Complexity.isPolyTimeFun_classCount`.
-/

namespace Canon.Complexity

open Function

/-- The numbers that pass a test, kept in their order, by a fold. -/
theorem IsPolyTimeFun.filter {α β : Type} [BitCoded α] [BitCoded β] {l : α → List β}
    {p : α → β → Bool} (hl : IsPolyTimeFun l) (hp : IsPolyTimeFun fun q : α × β => p q.1 q.2) :
    IsPolyTimeFun fun a => (l a).filter (p a) :=
  (hl.flatMap (g := fun a b => bif p a b then [b] else [])
    (hp.bite (IsPolyTimeFun.id.snd.cons (const [])) (const []))).congr fun a => by
      induction l a with
      | nil => rfl
      | cons b m ih => cases h : p a b <;> simp [h, ih]

/-- One step of closing a set of indices, given by its bits, under two maps. -/
def classStep (F G : List ℕ) (S : List Bool) : List Bool :=
  (List.range S.length).map fun i => (S[i]?).getD false ||
    (List.range S.length).any fun j => (S[j]?).getD false &&
      (decide ((F[j]?).getD 0 = i) || decide ((G[j]?).getD 0 = i))

/-- The bits of the closure of one index. -/
def classVector (F G : List ℕ) (N x : ℕ) : List Bool :=
  (classStep F G)^[N] ((List.range N).map fun i => decide (i = x))

/-- The number of classes: of each class the least index is counted. -/
def classCount (F G : List ℕ) (N : ℕ) : ℕ :=
  ((List.range N).filter fun x =>
    (List.range x).all fun y => !decide (classVector F G N x = classVector F G N y)).length

theorem length_classStep (F G : List ℕ) (S : List Bool) :
    (classStep F G S).length = S.length := by
  simp [classStep]

theorem length_iterate_classStep (F G : List ℕ) (S : List Bool) (n : ℕ) :
    ((classStep F G)^[n] S).length = S.length := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', length_classStep, ih]

/-- The closure of one index is a polynomial-time function. -/
theorem isPolyTimeFun_classVector :
    IsPolyTimeFun fun p : (List ℕ × List ℕ) × ℕ × ℕ => classVector p.1.1 p.1.2 p.2.1 p.2.2 := by
  open IsPolyTimeFun in
  have hstep : IsPolyTimeFun fun q : (List ℕ × List ℕ) × List Bool =>
      classStep q.1.1 q.1.2 q.2 := by
    refine map (g := fun (q : (List ℕ × List ℕ) × List Bool) i => (q.2[i]?).getD false ||
      (List.range q.2.length).any fun j => (q.2[j]?).getD false &&
        (decide ((q.1.1[j]?).getD 0 = i) || decide ((q.1.2[j]?).getD 0 = i)))
      id.snd.listLength.listRange ?_
    refine ((id.fst.snd.getElem? id.snd).getD (const false)).or ?_
    refine any (p := fun (r : ((List ℕ × List ℕ) × List Bool) × ℕ) j =>
      (r.1.2[j]?).getD false &&
        (decide ((r.1.1.1[j]?).getD 0 = r.2) || decide ((r.1.1.2[j]?).getD 0 = r.2)))
      id.fst.snd.listLength.listRange ?_
    exact ((id.fst.fst.snd.getElem? id.snd).getD (const false)).and
      ((((id.fst.fst.fst.fst.getElem? id.snd).getD (const 0)).beq id.fst.snd).or
        (((id.fst.fst.fst.snd.getElem? id.snd).getD (const 0)).beq id.fst.snd))
  let f : (List ℕ × List ℕ) × List Bool → (List ℕ × List ℕ) × List Bool :=
    fun q => (q.1, classStep q.1.1 q.1.2 q.2)
  have e : ∀ (P : List ℕ × List ℕ) (S : List Bool) n,
      f^[n] (P, S) = (P, (classStep P.1 P.2)^[n] S) := fun P S n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih]
  have hz : IsPolyTimeFun fun p : (List ℕ × List ℕ) × ℕ × ℕ =>
      (List.range p.2.1).map fun i => decide (i = p.2.2) :=
    IsPolyTimeFun.id.snd.fst.listRange.map (g := fun p i => decide (i = p.2.2))
      (IsPolyTimeFun.id.snd.beq IsPolyTimeFun.id.fst.snd.snd)
  refine ((IsPolyTimeFun.iterateFrom (f := f) (IsPolyTimeFun.id.fst.pair hstep)
    (IsPolyTimeFun.id.fst.pair hz) IsPolyTimeFun.id.snd.fst (6 * Polynomial.X + 1)
    fun p i _ => ?_).snd).congr fun p => by rw [e]; rfl
  rw [e]
  have h := length_code_list_le (l := (classStep p.1.1 p.1.2)^[i]
    ((List.range p.2.1).map fun j => decide (j = p.2.2))) (C := 1) fun b _ => by simp [code_bool]
  rw [length_iterate_classStep, List.length_map, List.length_range] at h
  obtain ⟨⟨F, G⟩, N, x⟩ := p
  simp only [length_code_prod, length_code_nat, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one] at h ⊢
  omega

/-- The number of classes is a polynomial-time function. -/
theorem isPolyTimeFun_classCount :
    IsPolyTimeFun fun p : (List ℕ × List ℕ) × ℕ => classCount p.1.1 p.1.2 p.2 := by
  have hv : IsPolyTimeFun fun q : (((List ℕ × List ℕ) × ℕ) × ℕ) × ℕ =>
      decide (classVector q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 =
        classVector q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2) :=
    (isPolyTimeFun_classVector.comp (IsPolyTimeFun.id.fst.fst.fst.pair
      (IsPolyTimeFun.id.fst.fst.snd.pair IsPolyTimeFun.id.fst.snd))).beq
      (isPolyTimeFun_classVector.comp (IsPolyTimeFun.id.fst.fst.fst.pair
        (IsPolyTimeFun.id.fst.fst.snd.pair IsPolyTimeFun.id.snd)))
  have hfirst : IsPolyTimeFun fun r : ((List ℕ × List ℕ) × ℕ) × ℕ => (List.range r.2).all fun y =>
      !decide (classVector r.1.1.1 r.1.1.2 r.1.2 r.2 = classVector r.1.1.1 r.1.1.2 r.1.2 y) :=
    IsPolyTimeFun.all (p := fun (r : ((List ℕ × List ℕ) × ℕ) × ℕ) y =>
      !decide (classVector r.1.1.1 r.1.1.2 r.1.2 r.2 = classVector r.1.1.1 r.1.1.2 r.1.2 y))
      IsPolyTimeFun.id.snd.listRange hv.not
  exact ((IsPolyTimeFun.id.snd.listRange).filter (p := fun (p : (List ℕ × List ℕ) × ℕ) x =>
    (List.range x).all fun y => !decide
      (classVector p.1.1 p.1.2 p.2 x = classVector p.1.1 p.1.2 p.2 y)) hfirst).listLength

/-- The number of classes of computed lists. -/
theorem IsPolyTimeFun.classCount {α : Type} [BitCoded α] {F G : α → List ℕ} {N : α → ℕ}
    (hF : IsPolyTimeFun F) (hG : IsPolyTimeFun G) (hN : IsPolyTimeFun N) :
    IsPolyTimeFun fun a => Complexity.classCount (F a) (G a) (N a) :=
  IsPolyTimeFun.comp (f := fun a => ((F a, G a), N a))
    (g := fun p : (List ℕ × List ℕ) × ℕ => Complexity.classCount p.1.1 p.1.2 p.2)
    isPolyTimeFun_classCount ((hF.pair hG).pair hN)

section spec

variable {α : Type} [Fintype α] [DecidableEq α] {N : ℕ} (e : α ≃ Fin N)

/-- The bits of a set, along a numbering. -/
def setVector (S : Finset α) : List Bool :=
  List.ofFn fun i => decide (e.symm i ∈ S)

omit [Fintype α] in
theorem setVector_injective : Function.Injective (setVector e) := by
  intro S T h
  ext x
  have := congrFun (List.ofFn_injective h) (e x)
  simpa using this

variable {e} {f g : α → α} {F G : List ℕ}
  (hF : ∀ x, F[(e x : ℕ)]? = some (e (f x) : ℕ)) (hG : ∀ x, G[(e x : ℕ)]? = some (e (g x) : ℕ))

include hF hG

omit [Fintype α] in
theorem classStep_setVector (S : Finset α) :
    classStep F G (setVector e S) = setVector e (S ∪ S.image f ∪ S.image g) := by
  refine List.ext_getElem (by simp [classStep, setVector]) fun i h₁ h₂ => ?_
  have hi : i < N := by simpa [setVector] using h₂
  simp only [classStep, List.getElem_map, List.getElem_range]
  simp only [setVector, List.getElem_ofFn, List.length_ofFn, List.getElem?_ofFn, hi, dite_true,
    Option.getD_some]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range,
    Bool.and_eq_true, Finset.mem_union, Finset.mem_image, or_assoc]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨j, hj, hjS, hji⟩
    simp only [hj, dite_true, Option.getD_some, decide_eq_true_eq] at hjS
    obtain ⟨x, hx⟩ : ∃ x, e x = (⟨j, hj⟩ : Fin N) := e.surjective _
    have hxS : x ∈ S := by rwa [← hx, Equiv.symm_apply_apply] at hjS
    have hj' : j = (e x : ℕ) := by rw [hx]
    subst hj'
    rw [hF, hG] at hji
    rcases hji with h | h
    · exact .inl ⟨x, hxS, e.injective (Fin.ext (by simpa using h))⟩
    · exact .inr ⟨x, hxS, e.injective (Fin.ext (by simpa using h))⟩
  · rintro (⟨x, hx, hxi⟩ | ⟨x, hx, hxi⟩) <;> refine ⟨e x, (e x).isLt, by simp [hx], ?_⟩
    · left; rw [hF, hxi]; simp
    · right; rw [hG, hxi]; simp

theorem classVector_eq (x : α) :
    classVector F G N (e x) = setVector e (closureUnder f g x) := by
  have h₀ : (List.range N).map (fun i => decide (i = (e x : ℕ))) = setVector e {x} := by
    refine List.ext_getElem (by simp [setVector]) fun i h₁ h₂ => ?_
    simp only [setVector, List.getElem_map, List.getElem_range, List.getElem_ofFn,
      Finset.mem_singleton, Equiv.symm_apply_eq, Fin.ext_iff]
  rw [classVector, h₀, closureUnder, Fintype.card_congr e, Fintype.card_fin]
  suffices ∀ n S, (classStep F G)^[n] (setVector e S) =
      setVector e ((fun S => S ∪ S.image f ∪ S.image g)^[n] S) from this N {x}
  intro n S
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', ih, classStep_setVector hF hG]

/-- The count on lists is the number of classes. -/
theorem classCount_eq : classCount F G N = numClassesUnder f g := by
  let c : Fin N → Finset α := fun i => closureUnder f g (e.symm i)
  have hc : ∀ i : Fin N, classVector F G N i = setVector e (c i) := fun i => by
    simpa [c] using classVector_eq hF hG (e.symm i)
  have hcount : classCount F G N =
      (Finset.univ.filter fun i : Fin N => ∀ j, j < i → c i ≠ c j).card := by
    rw [classCount, ← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    refine Finset.card_bij' (fun i hi => (⟨i, by simp at hi; exact hi.1⟩ : Fin N))
      (fun i _ => (i : ℕ)) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, List.all_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro j hj he
      exact hi.2 j hj (by rw [hc ⟨i, hi.1⟩, hc j, he])
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      simp only [List.mem_toFinset, List.mem_filter, List.mem_range, List.all_eq_true,
        Bool.not_eq_true', decide_eq_false_iff_not]
      refine ⟨i.isLt, fun j hj he => hi ⟨j, hj.trans i.isLt⟩ hj ?_⟩
      rw [hc i, hc ⟨j, hj.trans i.isLt⟩] at he
      exact setVector_injective e he
    · intros; rfl
    · intros; rfl
  have himage : Finset.univ.image (closureUnder f g) = Finset.univ.image c := by
    ext S
    simp only [Finset.mem_image, Finset.mem_univ, true_and, c]
    exact ⟨fun ⟨x, hx⟩ => ⟨e x, by simpa using hx⟩, fun ⟨i, hi⟩ => ⟨_, hi⟩⟩
  rw [hcount, numClassesUnder, himage, ← Finset.card_image_of_injOn (f := c)]
  · congr 1
    refine Finset.Subset.antisymm (Finset.image_subset_image (Finset.subset_univ _)) fun S hS => ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hS
    obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun j => c j = c i) id
      ⟨i, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, id_eq] at hm hmin
    exact Finset.mem_image.2 ⟨m, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact fun j hj he => absurd (hmin j (he.symm.trans hm)) (not_le.2 hj), hm⟩
  · intro i hi j hj he
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hi hj
    rcases lt_trichotomy i j with h | h | h
    · exact absurd he.symm (hj i h)
    · exact h
    · exact absurd he (hi j h)

end spec

end Canon.Complexity
