import Canon.Coxeter.BraidRelation
import Canon.GroupTheory.Coxeter.Basic
import Canon.Lemmas.RootSystem.BraidRelation
import Canon.Lemmas.RootSystem.Opposition
import Canon.RootSystem.CoxeterMatrix
import Mathlib.Tactic.IntervalCases

/-!
# Matsumoto's lemma for the Weyl group of a Cartan datum

The Weyl group of a Cartan datum is taken as the reflection group of the root lattice.

* `CartanDatum.exists_cons_of_wordProd_reverse_nonpos`: exchange at a left descent.
* `CartanDatum.exists_alternatingWordFrom_append`: two left descents `a`, `b` of a reduced word
  with `a_ab a_ba < 4` give a reduced word beginning with the braid word of `a` and `b`.
* `CartanDatum.prod_map_eq_of_isReducedWord`: Matsumoto's lemma, for a datum all of whose pairs
  have `a_ab a_ba < 4`.
-/

namespace CoxeterMatrix

variable {B : Type*}

/-- An alternating word of Mathlib, read from its first letter. -/
theorem alternatingWord_eq_alternatingWordFrom (i i' : B) (m : ℕ) :
    CoxeterSystem.alternatingWord i i' m =
      alternatingWordFrom (if Even m then i else i') (if Even m then i' else i) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [CoxeterSystem.alternatingWord_succ', ih]
    by_cases h : Even m <;> simp [h, Nat.even_add_one, alternatingWordFrom]

/-- The alternating word read from its first letter has the requested length. -/
@[simp]
theorem alternatingWordFrom_length (i i' : B) (m : ℕ) :
    (alternatingWordFrom i i' m).length = m := by
  induction m generalizing i i' with
  | zero => rfl
  | succ m ih => simp [alternatingWordFrom, ih]

/-- An alternating word grows at its end by the letter of the parity of its length. -/
theorem alternatingWordFrom_succ' (i i' : B) (m : ℕ) :
    alternatingWordFrom i i' (m + 1) =
      alternatingWordFrom i i' m ++ [if Even m then i else i'] := by
  induction m generalizing i i' with
  | zero => rfl
  | succ m ih =>
    rw [show alternatingWordFrom i i' (m + 1 + 1) = i :: alternatingWordFrom i' i (m + 1) from rfl,
      ih i' i]
    by_cases h : Even m <;> simp [h, Nat.even_add_one, alternatingWordFrom]

/-- The braid relations, read from the first letters. -/
theorem BraidRelationsHold.alternatingWordFrom {M : CoxeterMatrix B} {G : Type*} [Monoid G]
    {f : B → G} (h : M.BraidRelationsHold f) (i i' : B) :
    ((CoxeterMatrix.alternatingWordFrom i i' (M i i')).map f).prod =
      ((CoxeterMatrix.alternatingWordFrom i' i (M i i')).map f).prod := by
  have h' := h i i'
  simp only [CoxeterSystem.braidWord, M.symmetric i' i, alternatingWord_eq_alternatingWordFrom]
    at h'
  by_cases he : Even (M i i')
  · simpa [he] using h'
  · simpa [he] using h'.symm

end CoxeterMatrix

namespace QuantumGroup.CartanDatum

variable {I : Type*} {C : CartanDatum I}

/-- The first letter of a reduced word is a left descent: its inverse makes the simple root of
that letter negative. -/
theorem IsReducedWord.wordProd_reverse_nonpos {a : I} {u : List I}
    (hu : C.IsReducedWord (a :: u)) :
    C.wordProd (a :: u).reverse (Finsupp.single a 1) ≤ 0 := by
  refine C.wordProd_single_nonpos (IsReducedWord.reverse C hu) a (v := u.reverse) ?_ (by simp)
  rw [List.reverse_cons, List.append_assoc, C.wordProd_append, List.cons_append,
    List.nil_append, wordProd_cons_cons_self, wordProd_nil, AddMonoidHom.comp_id]

/-- **Exchange.** A reduced word whose inverse makes `α_a` negative has the product of a reduced
word of the same length that begins with `a`. -/
theorem exists_cons_of_wordProd_reverse_nonpos {a : I} {u : List I} (hu : C.IsReducedWord u)
    (ha : C.wordProd u.reverse (Finsupp.single a 1) ≤ 0) :
    ∃ u', C.IsReducedWord (a :: u') ∧ C.wordProd (a :: u') = C.wordProd u ∧
      u'.length + 1 = u.length := by
  have h0 : ¬C.wordProd (u.take 0).reverse (Finsupp.single a 1) ≤ 0 := fun h => by
    simpa using Finsupp.le_def.mp h a
  have ht : C.wordProd (u.take u.length).reverse (Finsupp.single a 1) ≤ 0 := by
    rwa [List.take_length]
  obtain ⟨k, hk, hk1, hk2⟩ := exists_lt_not_and_succ
    (P := fun k => C.wordProd (u.take k).reverse (Finsupp.single a 1) ≤ 0) h0 ht
  have htake : (u.take (k + 1)).reverse = u[k] :: (u.take k).reverse := by
    rw [← List.take_append_getElem hk, List.reverse_append]
    rfl
  rw [htake, wordProd_cons, AddMonoidHom.comp_apply] at hk2
  have h2 := C.wordProd_single_eq_single_of_nonneg_of_nonpos _ a u[k]
    ((C.wordProd_single_nonneg_or_nonpos _ a).resolve_right hk1) hk2
  have h3 := C.wordProd_apply_reverse (u.take k) (Finsupp.single a 1)
  rw [h2] at h3
  have h4 := C.wordProd_append_singleton_eq_cons (u.take k) u[k] a h3
  have hprod : C.wordProd (a :: (u.take k ++ u.drop (k + 1))) = C.wordProd u := by
    conv_rhs => rw [← List.take_append_drop (k + 1) u, C.wordProd_append,
      ← List.take_append_getElem hk, h4]
    rw [← C.wordProd_append]
    rfl
  have hlen : (u.take k ++ u.drop (k + 1)).length + 1 = u.length := by
    simp only [List.length_append, List.length_take, List.length_drop]
    omega
  exact ⟨_, hu.of_wordProd_eq hprod (by simpa using hlen), hprod, hlen⟩

section RankTwo

variable [DecidableEq I]

/-- For `a_ab a_ba < 4` the entry of the Coxeter matrix is one of `2`, `3`, `4`, `6`. -/
theorem coxeterMatrix_cases {a b : I} (hab : a ≠ b) (hp : C.cartan a b * C.cartan b a < 4) :
    C.cartan a b * C.cartan b a = 0 ∧ C.coxeterMatrix a b = 2 ∨
      C.cartan a b * C.cartan b a = 1 ∧ C.coxeterMatrix a b = 3 ∨
      C.cartan a b * C.cartan b a = 2 ∧ C.coxeterMatrix a b = 4 ∨
      C.cartan a b * C.cartan b a = 3 ∧ C.coxeterMatrix a b = 6 := by
  have hm : C.coxeterMatrix a b = _ := Matrix.of_apply _ a b
  rw [if_neg hab] at hm
  have h0 : 0 ≤ C.cartan a b * C.cartan b a :=
    mul_nonneg_of_nonpos_of_nonpos (C.cartan_nonpos a b hab) (C.cartan_nonpos b a hab.symm)
  rcases (show C.cartan a b * C.cartan b a = 0 ∨ C.cartan a b * C.cartan b a = 1 ∨
      C.cartan a b * C.cartan b a = 2 ∨ C.cartan a b * C.cartan b a = 3 by omega) with
    h | h | h | h <;> simp [hm, h]

/-- A proper initial segment of the braid word of two indices sends the simple root of the next
letter to a non-negative combination of their two simple roots. -/
theorem exists_wordProd_alternatingWordFrom_single {a b : I} (hab : a ≠ b)
    (hp : C.cartan a b * C.cartan b a < 4) {j : ℕ} (hj : j < C.coxeterMatrix a b) :
    ∃ x y : ℤ, 0 ≤ x ∧ 0 ≤ y ∧
      C.wordProd (CoxeterMatrix.alternatingWordFrom a b j)
          (Finsupp.single (if Even j then a else b) 1) =
        Finsupp.single a x + Finsupp.single b y := by
  have hc := C.cartan_nonpos a b hab
  have hc' := C.cartan_nonpos b a hab.symm
  set c := C.cartan a b with hcd
  set c' := C.cartan b a with hcd'
  have step : ∀ (x y : ℤ), C.rootLatticeReflection a (Finsupp.single a x + Finsupp.single b y) =
      Finsupp.single a (-x - y * c) + Finsupp.single b y := fun x y => by
    rw [map_add, rootLatticeReflection_single_self, rootLatticeReflection_single,
      Finsupp.single_sub, ← hcd]
    abel
  have step' : ∀ (x y : ℤ), C.rootLatticeReflection b (Finsupp.single a x + Finsupp.single b y) =
      Finsupp.single a x + Finsupp.single b (-y - x * c') := fun x y => by
    rw [map_add, rootLatticeReflection_single_self, rootLatticeReflection_single,
      Finsupp.single_sub, ← hcd']
    abel
  have ha1 : (Finsupp.single a (1 : ℤ)) = Finsupp.single a 1 + Finsupp.single b 0 := by simp
  have hb1 : (Finsupp.single b (1 : ℤ)) = Finsupp.single a 0 + Finsupp.single b 1 := by simp
  have hj6 : j < 6 := by rcases C.coxeterMatrix_cases hab hp with h | h | h | h <;> omega
  interval_cases j <;>
    simp only [CoxeterMatrix.alternatingWordFrom, wordProd_cons, wordProd_nil,
      AddMonoidHom.comp_apply, AddMonoidHom.id_apply, Nat.even_iff, Nat.reduceMod,
      one_ne_zero, if_true, if_false] <;>
    first
      | exact ⟨1, 0, zero_le_one, le_rfl, ha1⟩
      | (rw [ha1]; simp only [step, step']; refine ⟨_, _, ?_, ?_, rfl⟩)
      | (rw [hb1]; simp only [step, step']; refine ⟨_, _, ?_, ?_, rfl⟩)
  all_goals rcases C.coxeterMatrix_cases hab hp with ⟨h, hm⟩ | ⟨h, hm⟩ | ⟨h, hm⟩ | ⟨h, hm⟩
  all_goals first
    | omega
    | (obtain ⟨h1, h2, h3⟩ := C.cartan_bounds_of_mul_eq hab (by norm_num) h
       obtain ⟨h4, -, -⟩ := C.cartan_bounds_of_mul_eq hab.symm (by norm_num)
         ((mul_comm _ _).trans h)
       rw [← hcd] at h1 h2
       rw [← hcd'] at h3 h4
       rw [← hcd, ← hcd'] at h
       interval_cases c <;> interval_cases c' <;> first | (norm_num at h; done) | norm_num)

/-- The two braid words of a pair of indices have the same product. -/
theorem wordProd_alternatingWordFrom_coxeterMatrix {a b : I} (hab : a ≠ b)
    (hp : C.cartan a b * C.cartan b a < 4) :
    C.wordProd (CoxeterMatrix.alternatingWordFrom a b (C.coxeterMatrix a b)) =
      C.wordProd (CoxeterMatrix.alternatingWordFrom b a (C.coxeterMatrix a b)) := by
  refine AddMonoidHom.ext fun μ => ?_
  rcases C.coxeterMatrix_cases hab hp with ⟨h, hm⟩ | ⟨h, hm⟩ | ⟨h, hm⟩ | ⟨h, hm⟩ <;>
    simp only [hm, CoxeterMatrix.alternatingWordFrom, wordProd_cons, wordProd_nil,
      AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
  · rcases mul_eq_zero.mp h with h0 | h0
    · exact C.rootLatticeReflection_braid_two h0 μ
    · exact (C.rootLatticeReflection_braid_two h0 μ).symm
  · exact C.rootLatticeReflection_braid_three hab h μ
  · exact C.rootLatticeReflection_braid_four hab h μ
  · exact C.rootLatticeReflection_braid_six hab h μ

/-- A reduced word with left descents `a ≠ b`, where `a_ab a_ba < 4`, has the product of a word of
the same length that begins with the braid word of `a` and `b`. -/
theorem exists_alternatingWordFrom_append {a b : I} (hab : a ≠ b)
    (hp : C.cartan a b * C.cartan b a < 4) {u : List I} (hu : C.IsReducedWord u)
    (ha : C.wordProd u.reverse (Finsupp.single a 1) ≤ 0)
    (hb : C.wordProd u.reverse (Finsupp.single b 1) ≤ 0) :
    ∃ r, C.wordProd (CoxeterMatrix.alternatingWordFrom a b (C.coxeterMatrix a b) ++ r) =
        C.wordProd u ∧ C.coxeterMatrix a b + r.length = u.length := by
  suffices ∀ j ≤ C.coxeterMatrix a b, ∃ r,
      C.wordProd (CoxeterMatrix.alternatingWordFrom a b j ++ r) = C.wordProd u ∧
        j + r.length = u.length from this _ le_rfl
  intro j
  induction j with
  | zero => exact fun _ => ⟨u, rfl, zero_add _⟩
  | succ j ih =>
    intro hj
    obtain ⟨r, hr, hlen⟩ := ih (by omega)
    have hred : C.IsReducedWord (CoxeterMatrix.alternatingWordFrom a b j ++ r) :=
      hu.of_wordProd_eq hr (by simpa using hlen)
    obtain ⟨x, y, hx, hy, hxy⟩ := C.exists_wordProd_alternatingWordFrom_single hab hp
      (show j < C.coxeterMatrix a b by omega)
    have hinv : C.wordProd r.reverse (Finsupp.single (if Even j then a else b) 1) =
        C.wordProd u.reverse (Finsupp.single a x + Finsupp.single b y) := by
      have h1 := C.wordProd_apply_reverse r (Finsupp.single (if Even j then a else b) 1)
      have h2 : C.wordProd u (C.wordProd r.reverse
          (Finsupp.single (if Even j then a else b) 1)) =
          Finsupp.single a x + Finsupp.single b y := by
        rw [← hr, C.wordProd_append, AddMonoidHom.comp_apply, h1, hxy]
      rw [← h2, C.wordProd_reverse_apply]
    have hneg : C.wordProd r.reverse (Finsupp.single (if Even j then a else b) 1) ≤ 0 := by
      rw [hinv]
      refine Finsupp.le_def.mpr fun k => ?_
      rw [wordProd_single_add_single_apply, Finsupp.zero_apply]
      have h1 := mul_nonpos_of_nonneg_of_nonpos hx (Finsupp.le_def.mp ha k)
      have h2 := mul_nonpos_of_nonneg_of_nonpos hy (Finsupp.le_def.mp hb k)
      have h3 : (0 : I →₀ ℤ) k = 0 := rfl
      omega
    obtain ⟨r', -, hr', hlen'⟩ :=
      exists_cons_of_wordProd_reverse_nonpos (IsReducedWord.of_append_right C hred) hneg
    refine ⟨r', ?_, by omega⟩
    rw [CoxeterMatrix.alternatingWordFrom_succ', List.append_assoc, List.singleton_append,
      C.wordProd_append, hr', ← C.wordProd_append, hr]

/-- **Matsumoto's lemma.** If all pairs of indices have `a_ab a_ba < 4` and `f` satisfies the
braid relations, two reduced words with the same product have the same product under `f`. -/
theorem prod_map_eq_of_isReducedWord {G : Type*} [Monoid G] {f : I → G}
    (hp : ∀ a b, a ≠ b → C.cartan a b * C.cartan b a < 4)
    (hf : C.coxeterMatrix.BraidRelationsHold f) {u v : List I} (hu : C.IsReducedWord u)
    (hv : C.IsReducedWord v) (h : C.wordProd u = C.wordProd v) :
    (u.map f).prod = (v.map f).prod := by
  induction hn : u.length using Nat.strong_induction_on generalizing u v with
  | _ n IH =>
  subst hn
  have hlen : u.length = v.length := le_antisymm (hu v h.symm) (hv u h)
  rcases u with _ | ⟨a, u'⟩
  · rw [List.eq_nil_of_length_eq_zero (l := v) (by simpa using hlen.symm)]
  obtain ⟨b, v', rfl⟩ := List.exists_cons_of_length_pos (l := v) (by simp [← hlen])
  have cancel : ∀ {c : I} {p q : List I}, C.IsReducedWord (c :: p) →
      C.wordProd (c :: q) = C.wordProd (c :: p) → q.length = p.length →
      p.length < (a :: u').length → (p.map f).prod = (q.map f).prod := by
    intro c p q hc he hl hlt
    have he' : C.wordProd q = C.wordProd p := by
      refine AddMonoidHom.ext fun μ => ?_
      have h1 := congrArg (C.rootLatticeReflection c) (DFunLike.congr_fun he μ)
      simpa only [wordProd_cons, AddMonoidHom.comp_apply,
        rootLatticeReflection_rootLatticeReflection] using h1
    have hp' : C.IsReducedWord p :=
      IsReducedWord.of_append_right C (u := [c]) (by simpa using hc)
    exact IH _ hlt hp' (hp'.of_wordProd_eq he' hl) he'.symm rfl
  rcases eq_or_ne a b with rfl | hab
  · simp only [List.map_cons, List.prod_cons]
    rw [cancel hu h.symm (by simpa using hlen.symm) (by simp)]
  obtain ⟨r, hr, hrl⟩ := exists_alternatingWordFrom_append hab (hp a b hab) hu
    hu.wordProd_reverse_nonpos (by
      have hrev : C.wordProd (a :: u').reverse = C.wordProd (b :: v').reverse :=
        AddMonoidHom.ext fun μ => C.wordProd_injective (a :: u') (by
          rw [C.wordProd_apply_reverse, h, C.wordProd_apply_reverse])
      rw [hrev]
      exact hv.wordProd_reverse_nonpos)
  obtain ⟨p, hp2⟩ : ∃ p, C.coxeterMatrix a b = p + 1 := ⟨C.coxeterMatrix a b - 1, by
    rcases C.coxeterMatrix_cases hab (hp a b hab) with h | h | h | h <;> omega⟩
  have hrel := hf.alternatingWordFrom a b
  have hprod := C.wordProd_alternatingWordFrom_coxeterMatrix hab (hp a b hab)
  simp only [hp2, CoxeterMatrix.alternatingWordFrom] at hrel hr hrl hprod
  simp only [List.length_cons] at hrl hlen
  have h1 := cancel (q := CoxeterMatrix.alternatingWordFrom b a p ++ r) hu hr
    (by simp; omega) (by simp)
  have h2 := cancel (q := CoxeterMatrix.alternatingWordFrom a b p ++ r) hv
    (by rw [← h, ← hr, ← List.cons_append, C.wordProd_append, ← hprod, ← C.wordProd_append,
      List.cons_append]) (by simp; omega) (by simp; omega)
  simp only [List.map_cons, List.prod_cons, h1, h2, List.map_append, List.prod_append]
  simp only [List.map_cons, List.prod_cons] at hrel
  rw [← mul_assoc, hrel, mul_assoc]

end RankTwo

end QuantumGroup.CartanDatum
