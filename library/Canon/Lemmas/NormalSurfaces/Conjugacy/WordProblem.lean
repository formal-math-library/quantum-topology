/-
The word problem of finitely presented groups that are residually finite.
-/
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.GetD
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.PresentedGroup

/-!
# The word problem where finite groups separate

Generators are numbered, a word is a list of signed generators and a presentation a finite list of
relators.  A word is trivial exactly when a product of conjugates of relators and their inverses
reduces to its free reduction, and this is found by search; if it is not trivial and survives in a
finite group, a table of permutations showing this is found by search as well.  So one algorithm
answers the word problem for every presentation whenever the group is residually finite.

## Main definitions

* `NormalSurfaces.Conjugacy.wordGroup`: the group of a list of relators.

## Main results

* `NormalSurfaces.Conjugacy.exists_partrec_wordProblem`: the algorithm.
-/

namespace NormalSurfaces.Conjugacy

open FreeGroup (mk reduce invRev)

/-- A word in numbered generators and their inverses. -/
abbrev GenWord : Type := List (ℕ × Bool)

/-- The relators as elements of the free group. -/
def relatorSet (R : List GenWord) : Set (FreeGroup ℕ) := {r | r ∈ R.map FreeGroup.mk}

/-- The group on numbered generators with the listed relators. -/
abbrev wordGroup (R : List GenWord) : Type := PresentedGroup (relatorSet R)

/-- The element of a word in that group. -/
def wordVal (R : List GenWord) (w : GenWord) : wordGroup R :=
  PresentedGroup.mk _ (FreeGroup.mk w)

/-- A word of the listed conjugates of relators or of their inverses. -/
def conjugatesWord (R : List GenWord) (cert : List (GenWord × ℕ × Bool)) : GenWord :=
  cert.flatMap fun q =>
    q.1 ++ (bif q.2.2 then R.getD q.2.1 [] else invRev (R.getD q.2.1 [])) ++ invRev q.1

/-- The listed conjugates show that the word is trivial. -/
def showsTrivial (R : List GenWord) (w : GenWord) (cert : List (GenWord × ℕ × Bool)) : Bool :=
  decide (reduce (conjugatesWord R cert) = reduce w)

/-- Generators acting on the numbers below a bound by tables, each with that of the inverse. -/
abbrev ActionTable : Type := ℕ × List (List ℕ × List ℕ)

/-- Where a signed generator takes a point; generators without a table fix everything. -/
def letterMap (T : ActionTable) (p : ℕ × Bool) (x : ℕ) : ℕ :=
  (bif p.2 then (T.2.getD p.1 ([], [])).1 else (T.2.getD p.1 ([], [])).2).getD x x

/-- Where a word takes a point. -/
def evalWord (T : ActionTable) (w : GenWord) (x : ℕ) : ℕ := w.foldr (letterMap T) x

/-- The tables are of bijections of the numbers below the bound and their inverses. -/
def isTable (T : ActionTable) : Bool :=
  (List.range T.2.length).all fun k => (List.range T.1).all fun x =>
    decide (letterMap T (k, true) x < T.1) && decide (letterMap T (k, false) x < T.1) &&
      decide (letterMap T (k, false) (letterMap T (k, true) x) = x) &&
      decide (letterMap T (k, true) (letterMap T (k, false) x) = x)

/-- The tables show that the word is not trivial. -/
def showsNontrivial (R : List GenWord) (w : GenWord) (T : ActionTable) : Bool :=
  isTable T && (R.all fun r => (List.range T.1).all fun x => decide (evalWord T r x = x)) &&
    !(List.range T.1).all fun x => decide (evalWord T w x = x)

variable {R : List GenWord} {w : GenWord}

/-- Conjugates of relators are trivial. -/
theorem wordVal_conjugatesWord (cert : List (GenWord × ℕ × Bool)) :
    wordVal R (conjugatesWord R cert) = 1 := by
  induction cert with
  | nil => exact map_one _
  | cons q t ih =>
    have hrel : ∀ i, PresentedGroup.mk (relatorSet R) (FreeGroup.mk (R.getD i [])) = 1 := by
      intro i
      rcases lt_or_ge i R.length with hi | hi
      · refine PresentedGroup.one_of_mem ?_
        rw [List.getD_eq_getElem _ _ hi]
        exact List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩
      · rw [List.getD_eq_default _ _ hi]
        exact map_one _
    simp only [wordVal, conjugatesWord, List.flatMap_cons, ← FreeGroup.mul_mk, map_mul,
      ← FreeGroup.inv_mk, map_inv] at ih ⊢
    rcases q with ⟨u, i, _ | _⟩ <;>
      simp only [cond_true, cond_false, ← FreeGroup.inv_mk, map_inv, hrel, ih, inv_one,
        mul_one, mul_inv_cancel]

/-- A trivial word is found so. -/
theorem exists_showsTrivial (h : wordVal R w = 1) : ∃ cert, showsTrivial R w cert = true := by
  have hmem : FreeGroup.mk w ∈ Subgroup.normalClosure (relatorSet R) :=
    PresentedGroup.mk_eq_one_iff.1 h
  suffices key : ∀ g ∈ Subgroup.normalClosure (relatorSet R),
      ∃ cert, FreeGroup.mk (conjugatesWord R cert) = g by
    obtain ⟨cert, hcert⟩ := key _ hmem
    exact ⟨cert, decide_eq_true (FreeGroup.reduce.sound hcert)⟩
  intro g hg
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, ha, hax⟩ := Group.mem_conjugatesOfSet_iff.1 hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 ha
    obtain ⟨c, hc⟩ := isConj_iff.1 hax
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    refine ⟨[(c.toWord, i, true)], ?_⟩
    simp only [conjugatesWord, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ← FreeGroup.mul_mk, cond_true, ← FreeGroup.inv_mk, FreeGroup.mk_toWord]
    rw [List.getD_eq_getElem _ _ hi, hc]
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨c, rfl⟩ := ihx
    obtain ⟨d, rfl⟩ := ihy
    exact ⟨c ++ d, by simp [conjugatesWord, List.flatMap_append]⟩
  | inv x _ ihx =>
    obtain ⟨c, rfl⟩ := ihx
    refine ⟨(c.map fun q => (q.1, q.2.1, !q.2.2)).reverse, ?_⟩
    clear *-
    induction c with
    | nil => rfl
    | cons q t ih =>
      simp only [conjugatesWord] at ih ⊢
      simp only [List.map_cons, List.reverse_cons, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, ← FreeGroup.mul_mk, ih, mul_inv_rev]
      rcases q with ⟨u, i, _ | _⟩ <;>
        simp only [cond_true, cond_false, Bool.not_true, Bool.not_false, ← FreeGroup.inv_mk,
          inv_inv, mul_assoc]

/-- A found product of conjugates shows that the word is trivial. -/
theorem eq_one_of_showsTrivial {cert} (h : showsTrivial R w cert = true) : wordVal R w = 1 := by
  rw [← wordVal_conjugatesWord (R := R) cert]
  exact congrArg (PresentedGroup.mk _) (FreeGroup.reduce.exact (of_decide_eq_true h)).symm

section tables

variable (T : ActionTable)

/-- The permutations of the tables. -/
def tablePerm (hT : isTable T = true) (k : ℕ) : Equiv.Perm (Fin T.1) :=
  have key : ∀ x : Fin T.1, letterMap T (k, true) x < T.1 ∧ letterMap T (k, false) x < T.1 ∧
      letterMap T (k, false) (letterMap T (k, true) x) = x ∧
      letterMap T (k, true) (letterMap T (k, false) x) = x := fun x => by
    rcases lt_or_ge k T.2.length with hk | hk
    · simp only [isTable, List.all_eq_true, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq] at hT
      obtain ⟨⟨⟨a, b⟩, c⟩, d⟩ := hT k hk x x.isLt
      exact ⟨a, b, c, d⟩
    · simp [letterMap, List.getElem?_eq_none hk]
  { toFun := fun x => ⟨_, (key x).1⟩
    invFun := fun x => ⟨_, (key x).2.1⟩
    left_inv := fun x => Fin.ext (key x).2.2.1
    right_inv := fun x => Fin.ext (key x).2.2.2 }

/-- A word acts through the permutations. -/
theorem lift_tablePerm (hT : isTable T = true) (u : GenWord) (x : Fin T.1) :
    (FreeGroup.lift (tablePerm T hT) (FreeGroup.mk u) x : ℕ) = evalWord T u x := by
  induction u with
  | nil => rfl
  | cons p t ih =>
    rw [show FreeGroup.mk (p :: t) = FreeGroup.mk [p] * FreeGroup.mk t from
      (FreeGroup.mul_mk (L₁ := [p]) (L₂ := t)).symm, map_mul, Equiv.Perm.mul_apply]
    rw [show evalWord T (p :: t) x = letterMap T p (evalWord T t x) from rfl, ← ih]
    obtain ⟨k, _ | _⟩ := p <;>
      simp [FreeGroup.lift_mk, tablePerm, Equiv.Perm.inv_def]

end tables

/-- Found tables show that the word is not trivial. -/
theorem ne_one_of_showsNontrivial {T} (h : showsNontrivial R w T = true) : wordVal R w ≠ 1 := by
  simp only [showsNontrivial, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true] at h
  obtain ⟨⟨hT, hR⟩, hw⟩ := h
  intro hone
  have hrels : ∀ r ∈ relatorSet R, FreeGroup.lift (tablePerm T hT) r = 1 := by
    intro r hr
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hr
    exact Equiv.ext fun x => Fin.ext ((lift_tablePerm T hT u x).trans (hR u hu x x.isLt))
  apply hw
  intro x hx
  have e := congrArg (PresentedGroup.toGroup hrels) hone
  rw [map_one] at e
  exact (lift_tablePerm T hT w ⟨x, hx⟩).symm.trans (congrArg Fin.val (DFunLike.congr_fun e ⟨x, hx⟩))

/-- A word that survives in a finite group is found so. -/
theorem exists_showsNontrivial {H : Type*} [Group H] [Finite H] (f : wordGroup R →* H)
    (h : f (wordVal R w) ≠ 1) : ∃ T, showsNontrivial R w T = true := by
  classical
  have e := (Finite.exists_equiv_fin H).choose_spec.some
  set n := (Finite.exists_equiv_fin H).choose
  let σ : ℕ → Equiv.Perm (Fin n) := fun k =>
    e.symm.trans ((Equiv.mulLeft (f (PresentedGroup.of k))).trans e)
  let m := ((w :: R).flatten.map Prod.fst).sum + 1
  let T : ActionTable := (n, (List.range m).map fun k =>
    (List.ofFn fun x => (σ k x : ℕ), List.ofFn fun x => ((σ k).symm x : ℕ)))
  have hlet : ∀ k, k < m → ∀ x : Fin n, letterMap T (k, true) x = σ k x ∧
      letterMap T (k, false) x = (σ k).symm x := by
    intro k hk x
    constructor <;> simp [letterMap, T, hk, x.isLt]
  have heval : ∀ u : GenWord, (∀ p ∈ u, p.1 < m) → ∀ x : Fin n,
      evalWord T u x = (e (f (PresentedGroup.mk _ (FreeGroup.mk u)) * e.symm x) : ℕ) := by
    intro u hu
    induction u with
    | nil => intro x; simp [evalWord, ← FreeGroup.one_eq_mk]
    | cons p t ih =>
      intro x
      have ht := ih (fun q hq => hu q (List.mem_cons_of_mem _ hq)) x
      have hp := hu p List.mem_cons_self
      rw [show FreeGroup.mk (p :: t) = FreeGroup.mk [p] * FreeGroup.mk t from
        (FreeGroup.mul_mk (L₁ := [p]) (L₂ := t)).symm]
      simp only [map_mul, mul_assoc]
      rw [evalWord] at ht ⊢
      rw [List.foldr_cons, ht]
      obtain ⟨k, _ | _⟩ := p
      · rw [(hlet k hp _).2, show FreeGroup.mk [(k, false)] = (FreeGroup.of k)⁻¹ from rfl]
        simp [σ, PresentedGroup.of]
      · rw [(hlet k hp _).1, show FreeGroup.mk [(k, true)] = FreeGroup.of k from rfl]
        simp [σ, PresentedGroup.of]
  have hm : ∀ u ∈ w :: R, ∀ p ∈ u, p.1 < m := fun u hu p hp => by
    have := List.le_sum_of_mem (List.mem_map.2 ⟨p, List.mem_flatten.2 ⟨u, hu, hp⟩, rfl⟩ :
      p.1 ∈ (w :: R).flatten.map Prod.fst)
    omega
  refine ⟨T, ?_⟩
  simp only [showsNontrivial, isTable, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, Bool.not_eq_true', ← Bool.not_eq_true]
  refine ⟨⟨fun k hk x hx => ?_, fun u hu x hx => ?_⟩, fun hall => h ?_⟩
  · have hkm : k < m := by simpa [T] using hk
    obtain ⟨a, b⟩ := hlet k hkm ⟨x, hx⟩
    obtain ⟨-, b'⟩ := hlet k hkm (σ k ⟨x, hx⟩)
    obtain ⟨a', -⟩ := hlet k hkm ((σ k).symm ⟨x, hx⟩)
    simp only at a b a' b'
    rw [a, b, b', a']
    simp [T]
  · rw [heval u (hm u (List.mem_cons_of_mem _ hu)) ⟨x, hx⟩,
      PresentedGroup.one_of_mem (show FreeGroup.mk u ∈ relatorSet R from
        List.mem_map.2 ⟨u, hu, rfl⟩), map_one, one_mul, e.apply_symm_apply]
  · have := (heval w (hm w List.mem_cons_self) (e 1)).symm.trans (hall _ (e 1).isLt)
    simpa [wordVal] using e.injective (Fin.ext this)

section computability

open Primrec

/-- The free reduction is primitive recursive. -/
theorem primrec_reduce : Primrec (reduce : GenWord → GenWord) := by
  have h : Primrec fun s : GenWord × (ℕ × Bool) × GenWord =>
      List.casesOn (motive := fun _ => GenWord) s.2.2 [s.2.1] fun hd tl =>
        bif decide (s.2.1.1 = hd.1) && decide (s.2.1.2 = !hd.2) then tl
        else s.2.1 :: hd :: tl := by
    have hx : Primrec fun q : (GenWord × (ℕ × Bool) × GenWord) × (ℕ × Bool) × GenWord =>
        q.1.2.1 := fst.comp (snd.comp fst)
    refine list_casesOn (f := fun s : GenWord × (ℕ × Bool) × GenWord => s.2.2) (snd.comp snd)
      (list_cons.comp (fst.comp snd) (const ([] : GenWord))) (h := fun s p =>
        bif decide (s.2.1.1 = p.1.1) && decide (s.2.1.2 = !p.1.2) then p.2
        else s.2.1 :: p.1 :: p.2) ?_
    exact (Primrec.cond (Primrec.and.comp (Primrec.eq.comp (fst.comp hx)
      (fst.comp (fst.comp snd))).decide (Primrec.eq.comp (snd.comp hx)
      (Primrec.not.comp (snd.comp (fst.comp snd)))).decide) (snd.comp snd)
      (list_cons.comp hx (list_cons.comp (fst.comp snd) (snd.comp snd)))).to₂
  refine (list_foldr Primrec.id (const []) h.to₂).of_eq fun L => ?_
  induction L with
  | nil => rfl
  | cons x t ih =>
    simp only [id_eq] at ih ⊢
    rw [List.foldr_cons, ih, reduce.cons]
    cases reduce t with
    | nil => rfl
    | cons hd tl => simp [Bool.and_eq_true]

/-- The inverse word is primitive recursive. -/
theorem primrec_invRev : Primrec (invRev : GenWord → GenWord) :=
  list_reverse.comp (list_map Primrec.id
    ((fst.comp snd).pair (Primrec.not.comp (snd.comp snd))).to₂)

/-- The word of conjugates is primitive recursive. -/
theorem primrec_conjugatesWord : Primrec₂ conjugatesWord := by
  have hr : Primrec fun s : (List GenWord × List (GenWord × ℕ × Bool)) × GenWord × ℕ × Bool =>
      s.1.1.getD s.2.2.1 [] :=
    (list_getD []).comp (fst.comp fst) (fst.comp (snd.comp snd))
  exact list_flatMap snd (list_append.comp (list_append.comp (fst.comp snd)
    (Primrec.cond (snd.comp (snd.comp snd)) hr (primrec_invRev.comp hr)))
    (primrec_invRev.comp (fst.comp snd))).to₂

/-- The action of a letter is primitive recursive. -/
theorem primrec_letterMap : Primrec fun s : ActionTable × (ℕ × Bool) × ℕ =>
    letterMap s.1 s.2.1 s.2.2 := by
  have hrow : Primrec fun s : ActionTable × (ℕ × Bool) × ℕ => s.1.2.getD s.2.1.1 ([], []) :=
    (list_getD ([], [])).comp (snd.comp fst) (fst.comp (fst.comp snd))
  have hl := Primrec.cond (snd.comp (fst.comp snd)) (fst.comp hrow) (snd.comp hrow)
  have hx : Primrec fun s : ActionTable × (ℕ × Bool) × ℕ => s.2.2 := snd.comp snd
  refine (option_getD.comp (list_getElem?.comp hl hx) hx).of_eq fun s => ?_
  simp [letterMap, List.getD_eq_getElem?_getD]

/-- The action of a word is primitive recursive. -/
theorem primrec_evalWord : Primrec fun s : ActionTable × GenWord × ℕ =>
    evalWord s.1 s.2.1 s.2.2 :=
  list_foldr (fst.comp snd) (snd.comp snd)
    (primrec_letterMap.comp ((fst.comp fst).pair snd)).to₂

/-- A test for all numbers below a bound is primitive recursive. -/
theorem primrec_all_range {α : Type*} [Primcodable α] {n : α → ℕ} {p : α → ℕ → Bool}
    (hn : Primrec n) (hp : Primrec₂ p) : Primrec fun a => (List.range (n a)).all (p a) :=
  (list_foldr (list_range.comp hn) (const true)
    (Primrec.and.comp (hp.comp fst (fst.comp snd)) (snd.comp snd)).to₂).of_eq fun a => by
      induction List.range (n a) with
      | nil => rfl
      | cons x t ih => simp [ih]

/-- A test for all relators is primitive recursive. -/
theorem primrec_all_list {α β : Type*} [Primcodable α] [Primcodable β] {l : α → List β}
    {p : α → β → Bool} (hl : Primrec l) (hp : Primrec₂ p) : Primrec fun a => (l a).all (p a) :=
  (list_foldr hl (const true)
    (Primrec.and.comp (hp.comp fst (fst.comp snd)) (snd.comp snd)).to₂).of_eq fun a => by
      induction l a with
      | nil => rfl
      | cons x t ih => simp [ih]

/-- The test of the tables is primitive recursive. -/
theorem primrec_isTable : Primrec isTable := by
  have hT : Primrec fun q : (ActionTable × ℕ) × ℕ => q.1.1 := fst.comp fst
  have hL : ∀ b : Bool, ∀ {g : (ActionTable × ℕ) × ℕ → ℕ}, Primrec g →
      Primrec fun q => letterMap q.1.1 (q.1.2, b) (g q) := fun b _ hg =>
    primrec_letterMap.comp (hT.pair (((snd.comp fst).pair (const b)).pair hg))
  have hlt : ∀ {g : (ActionTable × ℕ) × ℕ → ℕ}, Primrec g →
      Primrec fun q => decide (g q < q.1.1.1) := fun hg =>
    (Primrec.nat_lt.comp hg (fst.comp hT)).decide
  have hbody : Primrec fun q : (ActionTable × ℕ) × ℕ =>
      decide (letterMap q.1.1 (q.1.2, true) q.2 < q.1.1.1) &&
        decide (letterMap q.1.1 (q.1.2, false) q.2 < q.1.1.1) &&
        decide (letterMap q.1.1 (q.1.2, false) (letterMap q.1.1 (q.1.2, true) q.2) = q.2) &&
        decide (letterMap q.1.1 (q.1.2, true) (letterMap q.1.1 (q.1.2, false) q.2) = q.2) :=
    Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (hlt (hL true snd)) (hlt (hL false snd)))
      (Primrec.eq.comp (hL false (hL true snd)) snd).decide)
      (Primrec.eq.comp (hL true (hL false snd)) snd).decide
  have hinner : Primrec fun q : ActionTable × ℕ => (List.range q.1.1).all fun x =>
      decide (letterMap q.1 (q.2, true) x < q.1.1) &&
        decide (letterMap q.1 (q.2, false) x < q.1.1) &&
        decide (letterMap q.1 (q.2, false) (letterMap q.1 (q.2, true) x) = x) &&
        decide (letterMap q.1 (q.2, true) (letterMap q.1 (q.2, false) x) = x) :=
    primrec_all_range (fst.comp fst) hbody.to₂
  exact primrec_all_range (list_length.comp snd) hinner.to₂

/-- The two searched certificates, tested. -/
def verdict (q : List GenWord × GenWord) (a : List (GenWord × ℕ × Bool) × ActionTable) :
    Option Bool :=
  bif showsTrivial q.1 q.2 a.1 then some true
  else bif showsNontrivial q.1 q.2 a.2 then some false else none

/-- The test of certificates is primitive recursive. -/
theorem primrec_verdict : Primrec₂ verdict := by
  have hR : Primrec fun s : (List GenWord × GenWord) ×
      (List (GenWord × ℕ × Bool) × ActionTable) => s.1.1 := fst.comp fst
  have hw : Primrec fun s : (List GenWord × GenWord) ×
      (List (GenWord × ℕ × Bool) × ActionTable) => s.1.2 := snd.comp fst
  have hT : Primrec fun s : (List GenWord × GenWord) ×
      (List (GenWord × ℕ × Bool) × ActionTable) => s.2.2 := snd.comp snd
  have hfix : Primrec fun q : ActionTable × GenWord =>
      (List.range q.1.1).all fun x => decide (evalWord q.1 q.2 x = x) :=
    primrec_all_range (fst.comp fst)
      (Primrec.eq.comp (primrec_evalWord.comp ((fst.comp fst).pair ((snd.comp fst).pair snd)))
        snd).decide.to₂
  have hyes := (Primrec.eq.comp (primrec_reduce.comp (primrec_conjugatesWord.comp hR
    (fst.comp snd))) (primrec_reduce.comp hw)).decide
  have hall : Primrec fun s : (List GenWord × GenWord) ×
      (List (GenWord × ℕ × Bool) × ActionTable) =>
      s.1.1.all fun r => (List.range s.2.2.1).all fun x => decide (evalWord s.2.2 r x = x) :=
    primrec_all_list hR (hfix.comp ((hT.comp fst).pair snd)).to₂
  have hno : Primrec fun s : (List GenWord × GenWord) ×
      (List (GenWord × ℕ × Bool) × ActionTable) => showsNontrivial s.1.1 s.1.2 s.2.2 :=
    Primrec.and.comp (Primrec.and.comp (primrec_isTable.comp hT) hall)
      (Primrec.not.comp (hfix.comp (hT.pair hw)))
  exact (Primrec.cond hyes (const (some true))
    (Primrec.cond hno (const (some false)) (const none))).to₂

end computability

/-- **The word problem where finite groups separate**: one algorithm halts with the right answer
for every presentation of a residually finite group, and for every word that is trivial or
survives in a finite quotient. -/
theorem exists_partrec_wordProblem :
    ∃ A : List GenWord × GenWord →. Bool, Partrec A ∧ ∀ R w,
      (∀ b ∈ A (R, w), b = true ↔ wordVal R w = 1) ∧
      ((wordVal R w = 1 ∨ ∃ (H : Type) (_ : Group H) (_ : Finite H) (f : wordGroup R →* H),
        f (wordVal R w) ≠ 1) → (A (R, w)).Dom) := by
  let g : List GenWord × GenWord → ℕ → Option Bool := fun q k =>
    (Encodable.decode (α := List (GenWord × ℕ × Bool) × ActionTable) k).bind (verdict q)
  have hg : Computable₂ g :=
    (Primrec.option_bind (Primrec.decode.comp Primrec.snd)
      (primrec_verdict.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).to_comp.to₂
  refine ⟨fun q => Nat.rfindOpt (g q), Partrec.rfindOpt hg, fun R w => ⟨fun b hb => ?_, ?_⟩⟩
  · obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hb
    simp only [g, Option.mem_def, Option.bind_eq_some_iff] at hk
    obtain ⟨a, -, ha⟩ := hk
    unfold verdict at ha
    rcases h₁ : showsTrivial R w a.1 with _ | _
    · rcases h₂ : showsNontrivial R w a.2 with _ | _
      · simp [h₁, h₂] at ha
      · simp [h₁, h₂] at ha
        simp [← ha, ne_one_of_showsNontrivial h₂]
    · simp [h₁] at ha
      simp [← ha, eq_one_of_showsTrivial h₁]
  · intro h
    obtain ⟨a, b, hab⟩ : ∃ a b, verdict (R, w) a = some b := by
      rcases h with h | ⟨H, _, _, f, hf⟩
      · obtain ⟨c, hc⟩ := exists_showsTrivial h
        exact ⟨(c, (0, [])), true, by simp [verdict, hc]⟩
      · obtain ⟨T, hT⟩ := exists_showsNontrivial f hf
        rcases h₁ : showsTrivial R w [] with _ | _
        · exact ⟨([], T), false, by simp [verdict, h₁, hT]⟩
        · exact ⟨([], T), true, by simp [verdict, h₁]⟩
    refine Nat.rfindOpt_dom.2 ⟨Encodable.encode a, b, ?_⟩
    simp only [g, Encodable.encodek, Option.bind_some, hab, Option.mem_def]

end NormalSurfaces.Conjugacy
