/-
Clauses of exact obligations and memberships, with their certificates.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.Numbers
import Canon.Lemmas.LowDimensionalTopology.Presentation.IsoTest

/-!
# Demands

A demand is a list of clauses, each a list of alternatives.  An alternative asks for exact
equations and strict inequalities and for memberships of words in subgroups of listed generators
of a group of a listed presentation.  Met demands have certificates: the choice of an alternative
in each clause, words with derivations for the memberships and one root with its multiples.

## Main definitions

* `LowDimensionalTopology.Exact.Demands`, `LowDimensionalTopology.Exact.Meets`, `LowDimensionalTopology.Exact.demandTest`.

## Main results

* `LowDimensionalTopology.Exact.exists_meets_of_demandTest`, `LowDimensionalTopology.Exact.exists_demandTest`,
  `LowDimensionalTopology.Exact.primrec_demandTest`.
-/

open FreeGroup (invRev)
open NormalSurfaces.Conjugacy

namespace LowDimensionalTopology.Exact

/-- A word that should lie in the subgroup of listed generators. -/
abbrev Membership : Type := List GenWord × GenWord

/-- Obligations and memberships. -/
abbrev Alternative : Type := Obligations × List Membership

/-- A list of clauses, each a list of alternatives. -/
abbrev Demands : Type := List (List Alternative)

/-- The subgroup of the listed words. -/
def wordsSubgroup (P : Presentation) (gens : List GenWord) : Subgroup (listedGroup P) :=
  Subgroup.closure {x | ∃ g ∈ gens, listedVal P g = x}

/-- The alternative holds at the number. -/
def MeetsAlternative (θ : ℝ) (P : Presentation) (a : Alternative) : Prop :=
  Holds θ a.1 ∧ ∀ m ∈ a.2, listedVal P m.2 ∈ wordsSubgroup P m.1

/-- In every clause an alternative holds. -/
def Meets (θ : ℝ) (P : Presentation) (D : Demands) : Prop :=
  ∀ cl ∈ D, ∃ a ∈ cl, MeetsAlternative θ P a

/-- The number of a chosen alternative, with a word and a derivation for each membership. -/
abbrev Choice : Type := ℕ × List (GenWord × Derivation)

/-- The chosen alternative. -/
def chosen (cl : List Alternative) (c : Choice) : Alternative :=
  cl.getD c.1 (([], []), [])

/-- The memberships of a chosen alternative are derived. -/
def memberTest (P : Presentation) (cl : List Alternative) (c : Choice) : Bool :=
  decide (c.1 < cl.length) && (List.range (chosen cl c).2.length).all fun j =>
    isTrivialWord P
      (substitute ((chosen cl c).2.getD j ([], [])).1 (c.2.getD j ([], [])).1 ++
        invRev ((chosen cl c).2.getD j ([], [])).2) (c.2.getD j ([], [])).2

/-- All chosen obligations with some further ones. -/
def chosenObligations (O : Obligations) (D : Demands) (cs : List Choice) : Obligations :=
  (O.1 ++ (List.range D.length).flatMap fun i => (chosen (D.getD i []) (cs.getD i (0, []))).1.1,
    O.2 ++ (List.range D.length).flatMap fun i => (chosen (D.getD i []) (cs.getD i (0, []))).1.2)

/-- **The test of a certificate of demands.** -/
def demandTest (P : Presentation) (O : Obligations) (D : Demands)
    (c : List Choice × RootCert) : Bool :=
  ((List.range D.length).all fun i => memberTest P (D.getD i []) (c.1.getD i (0, []))) &&
    obligationTest (chosenObligations O D c.1) c.2

variable {θ : ℝ} {P : Presentation}

/-- A substituted word lies in the subgroup of the images. -/
theorem listedVal_substitute_mem (gens : List GenWord) (z : GenWord) :
    listedVal P (substitute gens z) ∈ wordsSubgroup P gens := by
  have hgen : ∀ k, listedVal P (gens.getD k []) ∈ wordsSubgroup P gens := fun k => by
    rcases lt_or_ge k gens.length with h | h
    · rw [List.getD_eq_getElem _ _ h]
      exact Subgroup.subset_closure ⟨_, List.getElem_mem h, rfl⟩
    · rw [List.getD_eq_default _ _ h, listedVal_nil]
      exact one_mem _
  induction z with
  | nil => exact listedVal_nil.symm ▸ one_mem _
  | cons p t ih =>
    rw [show substitute gens (p :: t) = (bif p.2 then gens.getD p.1 [] else
      invRev (gens.getD p.1 [])) ++ substitute gens t from List.flatMap_cons, listedVal_append]
    refine mul_mem ?_ ih
    obtain ⟨k, _ | _⟩ := p
    · rw [cond_false, listedVal_invRev]
      exact inv_mem (hgen k)
    · exact hgen k

/-- Members of the subgroup are substituted words. -/
theorem exists_substitute_of_mem {gens : List GenWord} {x : listedGroup P}
    (hx : x ∈ wordsSubgroup P gens) : ∃ z, listedVal P (substitute gens z) = x := by
  induction hx using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨g, hg, rfl⟩ := hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
    exact ⟨[(k, true)], by rw [listedVal_substitute_single, List.getD_eq_getElem _ _ hk]⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, rfl⟩ := hx
    obtain ⟨v, rfl⟩ := hy
    exact ⟨u ++ v, by rw [substitute, List.flatMap_append, ← substitute, ← substitute,
      listedVal_append]⟩
  | inv x _ hx =>
    obtain ⟨u, rfl⟩ := hx
    refine ⟨invRev u, ?_⟩
    rw [listedVal_substitute, listedVal_substitute, ← FreeGroup.inv_mk, map_inv]

/-- A membership test is sound. -/
theorem meets_of_memberTest {cl : List Alternative} {c : Choice}
    (h : memberTest P cl c = true) :
    chosen cl c ∈ cl ∧ ∀ m ∈ (chosen cl c).2, listedVal P m.2 ∈ wordsSubgroup P m.1 := by
  simp only [memberTest, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  refine ⟨by rw [chosen, List.getD_eq_getElem _ _ h.1]; exact List.getElem_mem h.1,
    fun m hm => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
  have := eq_one_of_isTrivialWord (h.2 j hj)
  rw [List.getD_eq_getElem _ _ hj, listedVal_append, listedVal_invRev, mul_inv_eq_one] at this
  rw [← this]
  exact listedVal_substitute_mem _ _

/-- **Certified demands are met.** -/
theorem exists_meets_of_demandTest {O : Obligations} {D : Demands} {c : List Choice × RootCert}
    (h : demandTest P O D c = true) : ∃ θ, Holds θ O ∧ Meets θ P D := by
  simp only [demandTest, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨θ, -, hθ⟩ := exists_holds_of_obligationTest h.2
  refine ⟨θ, ⟨fun x hx => hθ.1 x (List.mem_append_left _ hx),
    fun x hx => hθ.2 x (List.mem_append_left _ hx)⟩, fun cl hcl => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcl
  have hm := meets_of_memberTest (h.1 i hi)
  rw [List.getD_eq_getElem _ _ hi] at hm
  refine ⟨_, hm.1, ⟨fun x hx => hθ.1 x (List.mem_append_right _ ?_),
    fun x hx => hθ.2 x (List.mem_append_right _ ?_)⟩, hm.2⟩ <;>
  exact List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, by rwa [List.getD_eq_getElem _ _ hi]⟩

/-- A met alternative has a choice. -/
theorem exists_memberTest {cl : List Alternative} {a : Alternative} (ha : a ∈ cl)
    (hm : ∀ m ∈ a.2, listedVal P m.2 ∈ wordsSubgroup P m.1) :
    ∃ c, chosen cl c = a ∧ memberTest P cl c = true := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  have hz : ∀ j < cl[i].2.length, ∃ z : GenWord × Derivation, isTrivialWord P
      (substitute (cl[i].2.getD j ([], [])).1 z.1 ++ invRev (cl[i].2.getD j ([], [])).2) z.2 =
        true := by
    intro j hj
    rw [List.getD_eq_getElem _ _ hj]
    obtain ⟨z, hz⟩ := exists_substitute_of_mem (hm _ (List.getElem_mem hj))
    obtain ⟨d, hd⟩ := exists_isTrivialWord (P := P)
      (w := substitute cl[i].2[j].1 z ++ invRev cl[i].2[j].2) (by simp [hz])
    exact ⟨(z, d), hd⟩
  obtain ⟨zs, hzs⟩ := exists_list_certificates ([], []) hz
  have hch : chosen cl (i, zs) = cl[i] := List.getD_eq_getElem _ _ hi
  exact ⟨(i, zs), hch, by simp only [memberTest, hch, hi, decide_true, Bool.true_and]; exact hzs⟩

/-- **Demands met at an algebraic number are certified.** -/
theorem exists_demandTest {O : Obligations} {D : Demands} (hθ : IsAlgebraic ℚ θ)
    (hO : Holds θ O) (hD : Meets θ P D) : ∃ c, demandTest P O D c = true := by
  have hc : ∀ i : Fin D.length, ∃ c : Choice,
      Holds θ (chosen D[i] c).1 ∧ memberTest P D[i] c = true := fun i => by
    obtain ⟨a, ha, hh, hm⟩ := hD _ (List.getElem_mem i.2)
    obtain ⟨c, rfl, hc⟩ := exists_memberTest ha hm
    exact ⟨c, hh, hc⟩
  choose c hch hct using hc
  have hget : ∀ i (hi : i < D.length), (List.ofFn c).getD i (0, []) = c ⟨i, hi⟩ := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_ofFn]
  have hall : Holds θ (chosenObligations O D (List.ofFn c)) := by
    constructor <;> intro x hx <;> rcases List.mem_append.1 hx with hx | hx
    · exact hO.1 x hx
    · obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hx
      rw [List.getD_eq_getElem _ _ (List.mem_range.1 hi), hget i (List.mem_range.1 hi)] at hx
      exact (hch ⟨i, List.mem_range.1 hi⟩).1 x hx
    · exact hO.2 x hx
    · obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hx
      rw [List.getD_eq_getElem _ _ (List.mem_range.1 hi), hget i (List.mem_range.1 hi)] at hx
      exact (hch ⟨i, List.mem_range.1 hi⟩).2 x hx
  obtain ⟨r, hr⟩ := exists_obligationTest hθ hall
  refine ⟨(List.ofFn c, r), ?_⟩
  simp only [demandTest, hr, Bool.and_true, List.all_eq_true, List.mem_range]
  intro i hi
  rw [List.getD_eq_getElem _ _ hi, hget i hi]
  exact hct ⟨i, hi⟩

section Computability

open Primrec

-- The types of the intermediate tuples are long products.
set_option synthInstance.maxSize 2048

/-- The chosen alternative is primitive recursive. -/
theorem primrec_chosen : Primrec₂ chosen :=
  ((list_getD (([], []), [])).comp fst (fst.comp snd)).to₂

/-- The test of the memberships of a choice is primitive recursive. -/
theorem primrec_memberTest :
    Primrec fun q : (Presentation × List Alternative) × Choice => memberTest q.1.1 q.1.2 q.2 := by
  have hch : Primrec fun q : (Presentation × List Alternative) × Choice => chosen q.1.2 q.2 :=
    primrec_chosen.comp (snd.comp fst) snd
  have hm : Primrec fun z : ((Presentation × List Alternative) × Choice) × ℕ =>
      (chosen z.1.1.2 z.1.2).2.getD z.2 ([], []) :=
    (list_getD ([], [])).comp (snd.comp (hch.comp fst)) snd
  have hz : Primrec fun z : ((Presentation × List Alternative) × Choice) × ℕ =>
      z.1.2.2.getD z.2 ([], []) :=
    (list_getD ([], [])).comp (snd.comp (snd.comp fst)) snd
  have hw : Primrec fun z : ((Presentation × List Alternative) × Choice) × ℕ =>
      substitute ((chosen z.1.1.2 z.1.2).2.getD z.2 ([], [])).1 (z.1.2.2.getD z.2 ([], [])).1 ++
        invRev ((chosen z.1.1.2 z.1.2).2.getD z.2 ([], [])).2 :=
    list_append.comp (primrec_substitute.comp (fst.comp hm) (fst.comp hz))
      (primrec_invRev.comp (snd.comp hm))
  have ht : Primrec fun z : ((Presentation × List Alternative) × Choice) × ℕ =>
      isTrivialWord z.1.1.1
        (substitute ((chosen z.1.1.2 z.1.2).2.getD z.2 ([], [])).1 (z.1.2.2.getD z.2 ([], [])).1 ++
          invRev ((chosen z.1.1.2 z.1.2).2.getD z.2 ([], [])).2) (z.1.2.2.getD z.2 ([], [])).2 :=
    (primrec_isTrivialWord.comp (Primrec.pair (fst.comp (fst.comp fst))
      (Primrec.pair hw (snd.comp hz)))).of_eq fun _ => rfl
  exact Primrec.and.comp
    (Primrec.nat_lt.comp (fst.comp snd) (list_length.comp (snd.comp fst))).decide
    (primrec_all_range (list_length.comp (snd.comp hch)) ht.to₂)

/-- The chosen obligations are primitive recursive. -/
theorem primrec_chosenObligations :
    Primrec fun q : (Obligations × Demands) × List Choice =>
      chosenObligations q.1.1 q.1.2 q.2 := by
  have hc : Primrec fun z : ((Obligations × Demands) × List Choice) × ℕ =>
      (chosen (z.1.1.2.getD z.2 []) (z.1.2.getD z.2 (0, []))).1 :=
    fst.comp (primrec_chosen.comp ((list_getD []).comp (snd.comp (fst.comp fst)) snd)
      ((list_getD ((0, []) : Choice)).comp (snd.comp fst) snd))
  exact Primrec.pair
    (list_append.comp (fst.comp (fst.comp fst))
      (list_flatMap (list_range.comp (list_length.comp (snd.comp fst))) (fst.comp hc).to₂))
    (list_append.comp (snd.comp (fst.comp fst))
      (list_flatMap (list_range.comp (list_length.comp (snd.comp fst))) (snd.comp hc).to₂))

/-- **The test of demands is primitive recursive.** -/
theorem primrec_demandTest :
    Primrec fun q : (Presentation × Obligations × Demands) × (List Choice × RootCert) =>
      demandTest q.1.1 q.1.2.1 q.1.2.2 q.2 := by
  have hm : Primrec fun z : ((Presentation × Obligations × Demands) × (List Choice × RootCert)) ×
      ℕ => memberTest z.1.1.1 (z.1.1.2.2.getD z.2 []) (z.1.2.1.getD z.2 (0, [])) :=
    (primrec_memberTest.comp (Primrec.pair
      (Primrec.pair (fst.comp (fst.comp fst))
        ((list_getD []).comp (snd.comp (snd.comp (fst.comp fst))) snd))
      ((list_getD ((0, []) : Choice)).comp (fst.comp (snd.comp fst)) snd))).of_eq fun _ => rfl
  have ho : Primrec fun q : (Presentation × Obligations × Demands) × (List Choice × RootCert) =>
      chosenObligations q.1.2.1 q.1.2.2 q.2.1 :=
    (primrec_chosenObligations.comp (Primrec.pair (snd.comp fst) (fst.comp snd))).of_eq
      fun _ => rfl
  exact Primrec.and.comp
    (primrec_all_range (list_length.comp (snd.comp (snd.comp fst))) hm.to₂)
    (primrec_obligationTest.comp ho (snd.comp snd))

end Computability

end LowDimensionalTopology.Exact
