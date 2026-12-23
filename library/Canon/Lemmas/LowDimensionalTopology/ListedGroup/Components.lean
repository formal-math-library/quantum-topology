/-
Components of listed complexes with trees of walks, and cocycles supported on them.
-/
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.Pairing
import Canon.Lemmas.LowDimensionalTopology.ListedGroup.Presentation

/-!
# Components of a listed complex

A component is given by a root and a list with a walk from the root to each of its labels and
nothing at the other labels.  Each pair of labels of the component then closes up to a loop at
the root, and values of pairs are summed along walks.

## Main definitions and results

* `LowDimensionalTopology.ListedGroup.componentTest`, `InComponent`, `edgeLoop`, `exists_componentTest`.
* `LowDimensionalTopology.ListedGroup.walkSum`, `IsComponentCocycle`, `componentCocycleTest`.
-/

open NormalSurfaces.Conjugacy (GenWord walkVal)

namespace LowDimensionalTopology.ListedGroup

variable {d : ℕ × List (List ℕ)} {v x y : ℕ} {Q : List (List ℕ)}

/-- Two labels of one member in the component of the listed walks. -/
def InComponent (d : ℕ × List (List ℕ)) (Q : List (List ℕ)) (x y : ℕ) : Prop :=
  SameMember d x y ∧ Q.getD x [] ≠ []

instance : Decidable (InComponent d Q x y) := inferInstanceAs (Decidable (_ ∧ _))

/-- The listed walks lead from the root to exactly the labels of its component. -/
def componentTest (d : ℕ × List (List ℕ)) (v : ℕ) (Q : List (List ℕ)) : Bool :=
  decide (SameMember d v v) && !decide (Q.getD v [] = []) &&
    (List.range (d.1 + 1)).all (fun x => decide (Q.getD x [] = []) ||
      isWalk d v x (Q.getD x [])) &&
    (List.range (pairBound d)).all fun k => !decide (SameMember d k.unpair.1 k.unpair.2) ||
      decide (decide (Q.getD k.unpair.1 [] = []) = decide (Q.getD k.unpair.2 [] = []))

/-- The meaning of the test. -/
theorem componentTest_iff : componentTest d v Q = true ↔ SameMember d v v ∧ Q.getD v [] ≠ [] ∧
    (∀ x ≤ d.1, Q.getD x [] ≠ [] → isWalk d v x (Q.getD x [])) ∧
    ∀ x y, SameMember d x y → Q.getD x [] ≠ [] → Q.getD y [] ≠ [] := by
  simp only [componentTest, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, List.all_eq_true, List.mem_range, Nat.lt_succ_iff, Bool.or_eq_true,
    decide_eq_decide, and_assoc]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr ?_ ?_
  · exact ⟨fun h x hx hne => (h x hx).resolve_left hne,
      fun h x hx => (em _).imp id (h x hx)⟩
  · refine ⟨fun h x y hxy hne hy => ?_, fun h k _ => ?_⟩
    · have := h (Nat.pair x y) (pair_lt_pairBound hxy.1 hxy.2.1)
      simp only [Nat.unpair_pair] at this
      exact hne ((this.resolve_left fun hn => hn hxy).2 hy)
    · by_cases hk : SameMember d k.unpair.1 k.unpair.2
      · exact Or.inr ⟨fun hx => by_contra fun hy => h _ _ hk.symm hy hx,
          fun hy => by_contra fun hx => h _ _ hk hx hy⟩
      · exact Or.inl hk

/-- The walk of a label of the component. -/
theorem isWalk_getD (h : componentTest d v Q = true) (hx : x ≤ d.1) (hne : Q.getD x [] ≠ []) :
    isWalk d v x (Q.getD x []) :=
  (componentTest_iff.1 h).2.2.1 x hx hne

/-- The labels that walks from the root reach are in the component. -/
theorem getD_ne_nil_of_isWalk (h : componentTest d v Q = true) {l : List ℕ}
    (hl : isWalk d v x l) : Q.getD x [] ≠ [] := by
  obtain ⟨-, hv, -, hcl⟩ := componentTest_iff.1 h
  have key : ∀ {a : ℕ} {l : List ℕ}, isWalk d a x l → Q.getD a [] ≠ [] → Q.getD x [] ≠ [] := by
    intro a l hl
    induction hl using walk_induction with
    | base hb => exact id
    | step a z r hw haz hr ih => exact fun ha => ih (hcl a z haz ha)
  exact key hl hv

/-- Every label of the complex is the root of a component. -/
theorem exists_componentTest (hv : SameMember d v v) : ∃ Q, componentTest d v Q = true := by
  classical
  let q : ℕ → List ℕ := fun x => if h : ∃ l, isWalk d v x l then h.choose else []
  refine ⟨(List.range (d.1 + 1)).map q, componentTest_iff.2 ?_⟩
  have hget : ∀ x ≤ d.1, ((List.range (d.1 + 1)).map q).getD x [] = q x := fun x hx => by
    rw [List.getD_eq_getElem _ _ (by simpa using hx.trans_lt (Nat.lt_succ_self _)),
      List.getElem_map, List.getElem_range]
  have hq : ∀ x, q x ≠ [] → isWalk d v x (q x) := fun x hne => by
    by_cases h : ∃ l, isWalk d v x l
    · simp only [q, dif_pos h]
      exact h.choose_spec
    · simp [q, dif_neg h] at hne
  have hq' : ∀ x l, isWalk d v x l → q x ≠ [] := fun x l hl hnil => by
    have h : ∃ l, isWalk d v x l := ⟨l, hl⟩
    have := h.choose_spec
    rw [show h.choose = [] by simpa [q, dif_pos h] using hnil] at this
    simp [isWalk] at this
  refine ⟨hv, ?_, fun x hx hne => ?_, fun x y hxy hne => ?_⟩
  · rw [hget v hv.1]
    exact hq' v [v] (isWalk_singleton.2 ⟨rfl, rfl, hv⟩)
  · rw [hget x hx] at hne ⊢
    exact hq x hne
  · rw [hget x hxy.1] at hne
    rw [hget y hxy.2.1]
    exact hq' y _ (isWalk_concat (hq x hne) hxy).1

/-- The loop at the root through a pair of labels. -/
def edgeLoop (Q : List (List ℕ)) (x y : ℕ) : List ℕ :=
  Q.getD x [] ++ (Q.getD y []).reverse

/-- A walk begins at its first label. -/
theorem eq_cons_of_isWalk {a b : ℕ} {l : List ℕ} (h : isWalk d a b l) : l = a :: l.tail := by
  induction h using walk_induction with
  | base => rfl
  | step => rfl

/-- The loop through a pair is a closed walk with the expected value. -/
theorem isWalk_edgeLoop (h : componentTest d v Q = true) (hxy : InComponent d Q x y) :
    isWalk d v v (edgeLoop Q x y) ∧ walkVal (stepVal d) (edgeLoop Q x y) =
      walkVal (stepVal d) (Q.getD x []) * stepVal d x y *
        (walkVal (stepVal d) (Q.getD y []))⁻¹ := by
  have hy := (componentTest_iff.1 h).2.2.2 x y hxy.1 hxy.2
  obtain ⟨h₁, e₁⟩ := isWalk_concat (isWalk_getD h hxy.1.1 hxy.2) hxy.1
  obtain ⟨h₂, e₂⟩ := isWalk_reverse (isWalk_getD h hxy.1.2.1 hy)
  obtain ⟨h₃, e₃⟩ := isWalk_append h₁ h₂
  have heq : Q.getD x [] ++ [y] ++ (Q.getD y []).reverse.tail = edgeLoop Q x y := by
    rw [List.append_assoc, List.singleton_append, ← eq_cons_of_isWalk h₂, edgeLoop]
  rw [heq] at h₃ e₃
  exact ⟨h₃, by rw [e₃, e₁, e₂]⟩

/-- The sum of a value of pairs along a walk. -/
def walkSum (c : ℕ → ℕ → ℤ) (l : List ℕ) : ℤ :=
  ((l.zip l.tail).map fun p => c p.1 p.2).sum

/-- The sum along a walk as a product of steps. -/
theorem ofAdd_walkSum (c : ℕ → ℕ → ℤ) :
    ∀ l, Multiplicative.ofAdd (walkSum c l) =
      walkVal (fun a b => Multiplicative.ofAdd (c a b)) l
  | [] => rfl
  | [_] => rfl
  | a :: b :: l => by
    rw [walkVal, ← ofAdd_walkSum c (b :: l), ← ofAdd_add]
    rfl

/-- A cocycle on all orders of the labels of each member that vanishes off the component. -/
def IsComponentCocycle (d : ℕ × List (List ℕ)) (Q : List (List ℕ)) (c : ℕ → ℕ → ℤ) : Prop :=
  (∀ x y, c x y ≠ 0 → InComponent d Q x y) ∧
    ∀ m ∈ d.2, ∀ a ∈ m, ∀ b ∈ m, ∀ e ∈ m, a ≤ d.1 → b ≤ d.1 → e ≤ d.1 → c a b + c b e = c a e

/-- The test of listed values of pairs for being a cocycle of the component. -/
def componentCocycleTest (d : ℕ × List (List ℕ)) (Q : List (List ℕ)) (cl : List ℤ) : Bool :=
  decide (cl.length ≤ pairBound d) &&
    (List.range (pairBound d)).all (fun k =>
      decide (cl.getD k 0 = 0) || decide (InComponent d Q k.unpair.1 k.unpair.2)) &&
    (faceWords d).all fun r => decide ((r.map fun p => signOf p.2 * cl.getD p.1 0).sum = 0)

/-- The values on the relator of three labels. -/
theorem sum_faceWord (cl : List ℤ) (a b e : ℕ) :
    ((faceWord a b e).map fun p => signOf p.2 * cl.getD p.1 0).sum =
      pairValue cl a b + pairValue cl b e - pairValue cl a e := by
  simp [faceWord, signOf, pairValue]
  ring

/-- The test is sound. -/
theorem isComponentCocycle_of_test {cl : List ℤ} (h : componentCocycleTest d Q cl = true) :
    IsComponentCocycle d Q (pairValue cl) := by
  simp only [componentCocycleTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, and_assoc] at h
  obtain ⟨hlen, hsupp, hface⟩ := h
  refine ⟨fun x y hne => ?_, fun m hm a ha b hb e he h1 h2 h3 => ?_⟩
  · rcases lt_or_ge (Nat.pair x y) (pairBound d) with hlt | hge
    · have := (hsupp _ hlt).resolve_left hne
      rwa [Nat.unpair_pair] at this
    · exact absurd (List.getD_eq_default _ _ (hlen.trans hge)) hne
  · have := hface _ (mem_faceWords.2 ⟨m, hm, a, ha, b, hb, e, he, ⟨h1, h2, h3⟩, rfl⟩)
    rw [sum_faceWord] at this
    omega

/-- The test is complete. -/
theorem exists_componentCocycleTest {c : ℕ → ℕ → ℤ} (h : IsComponentCocycle d Q c) :
    ∃ cl : List ℤ, componentCocycleTest d Q cl = true ∧ pairValue cl = c := by
  let cl := (List.range (pairBound d)).map fun k => c k.unpair.1 k.unpair.2
  have hc : pairValue cl = c := by
    funext x y
    rcases lt_or_ge (Nat.pair x y) (pairBound d) with hlt | hge
    · rw [pairValue, List.getD_eq_getElem _ _ (by simpa [cl] using hlt)]
      simp [cl]
    · rw [pairValue, List.getD_eq_default _ _ (by simpa [cl] using hge)]
      by_contra hne
      obtain ⟨hxy, -⟩ := h.1 x y (Ne.symm hne)
      exact absurd (pair_lt_pairBound hxy.1 hxy.2.1) (not_lt.2 hge)
  refine ⟨cl, ?_, hc⟩
  simp only [componentCocycleTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Bool.or_eq_true, and_assoc]
  refine ⟨by simp [cl], fun k hk => ?_, fun r hr => ?_⟩
  · refine (em _).imp id fun hne => h.1 _ _ ?_
    rw [← hc]
    simpa [pairValue] using hne
  · obtain ⟨m, hm, a, ha, b, hb, e, he, ⟨h1, h2, h3⟩, rfl⟩ := mem_faceWords.1 hr
    rw [sum_faceWord, hc, h.2 m hm a ha b hb e he h1 h2 h3, sub_self]

section Primrec

open Primrec

/-- Lying in the component is primitive recursive. -/
theorem primrecPred_inComponent {α : Type*} [Primcodable α] {d : α → ℕ × List (List ℕ)}
    {Q : α → List (List ℕ)} {f g : α → ℕ} (hd : Primrec d) (hQ : Primrec Q) (hf : Primrec f)
    (hg : Primrec g) : PrimrecPred fun x => InComponent (d x) (Q x) (f x) (g x) :=
  (primrecPred_sameMember hd hf hg).and
    (Primrec.eq.comp ((list_getD []).comp hQ hf) (const [])).not

/-- The test of components is primitive recursive. -/
theorem primrec_componentTest : Primrec fun p : (ℕ × List (List ℕ)) × ℕ × List (List ℕ) =>
    componentTest p.1 p.2.1 p.2.2 := by
  have hd : Primrec fun p : (ℕ × List (List ℕ)) × ℕ × List (List ℕ) => p.1 := fst
  have hv : Primrec fun p : (ℕ × List (List ℕ)) × ℕ × List (List ℕ) => p.2.1 := fst.comp snd
  have hQ : Primrec fun p : (ℕ × List (List ℕ)) × ℕ × List (List ℕ) => p.2.2 := snd.comp snd
  have hget : ∀ {f : ((ℕ × List (List ℕ)) × ℕ × List (List ℕ)) × ℕ → ℕ}, Primrec f →
      Primrec fun q : ((ℕ × List (List ℕ)) × ℕ × List (List ℕ)) × ℕ =>
        decide (q.1.2.2.getD (f q) [] = []) := fun hf =>
    (Primrec.eq.comp ((list_getD []).comp (hQ.comp fst) hf) (const [])).decide
  have hx : Primrec fun q : ((ℕ × List (List ℕ)) × ℕ × List (List ℕ)) × ℕ => q.2.unpair.1 :=
    fst.comp (unpair.comp snd)
  have hy : Primrec fun q : ((ℕ × List (List ℕ)) × ℕ × List (List ℕ)) × ℕ => q.2.unpair.2 :=
    snd.comp (unpair.comp snd)
  refine Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (primrecPred_sameMember hd hv hv).decide
    (Primrec.not.comp (Primrec.eq.comp ((list_getD []).comp hQ hv) (const [])).decide))
    (NormalSurfaces.Conjugacy.primrec_all_range (succ.comp (fst.comp hd)) ?_))
    (NormalSurfaces.Conjugacy.primrec_all_range (primrec_pairBound.comp hd) ?_)
  · exact (Primrec.or.comp (hget snd) (primrec_isWalk.comp ((hd.comp fst).pair
      (((hv.comp fst).pair snd).pair ((list_getD []).comp (hQ.comp fst) snd))))).to₂
  · exact (Primrec.or.comp
      (Primrec.not.comp (primrecPred_sameMember (hd.comp fst) hx hy).decide)
      (Primrec.eq.comp (hget hx) (hget hy)).decide).to₂

/-- The test of cocycles of a component is primitive recursive. -/
theorem primrec_componentCocycleTest :
    Primrec fun p : (ℕ × List (List ℕ)) × List (List ℕ) × List ℤ =>
      componentCocycleTest p.1 p.2.1 p.2.2 := by
  have hd : Primrec fun p : (ℕ × List (List ℕ)) × List (List ℕ) × List ℤ => p.1 := fst
  have hcl : Primrec fun p : (ℕ × List (List ℕ)) × List (List ℕ) × List ℤ => p.2.2 :=
    snd.comp snd
  refine Primrec.and.comp (Primrec.and.comp
    (Primrec.nat_le.comp (list_length.comp hcl) (primrec_pairBound.comp hd)).decide
    (NormalSurfaces.Conjugacy.primrec_all_range (primrec_pairBound.comp hd) ?_))
    (NormalSurfaces.Conjugacy.primrec_all_list (primrec_faceWords.comp hd) ?_)
  · exact (Primrec.or.comp
      (Primrec.eq.comp ((list_getD 0).comp (hcl.comp fst) snd) (const 0)).decide
      (primrecPred_inComponent (hd.comp fst) (fst.comp (snd.comp fst))
        (fst.comp (unpair.comp snd)) (snd.comp (unpair.comp snd))).decide).to₂
  · have hsign : Primrec signOf := Primrec.cond Primrec.id (const 1) (const (-1))
    exact (Primrec.eq.comp (primrec_intSum (list_map snd
      (NormalSurfaces.Conjugacy.primrec_int_mul.comp (hsign.comp (snd.comp snd))
        ((list_getD 0).comp (hcl.comp (fst.comp fst)) (fst.comp snd))).to₂))
      (const 0)).decide.to₂

end Primrec

end LowDimensionalTopology.ListedGroup
