/-
The fundamental chains of regular cells in the flags of their cells.
-/
import Canon.Lemmas.Topology.RegularCells.Triangulation
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Fundamental chains of the cells

Let an integral incidence `ε` of regular cells square to zero, be supported on the boundaries and
have sum zero on every edge.  Coning gives every cell a chain of flags with that cell at the top,
and the boundary of the chain of a cell is the combination of the chains of its boundary cells.

* `Topology.RegularCells.IsIncidence`: the conditions on the incidence.
* `Topology.RegularCells.flagBoundary`: the boundary of a function on sets of vertices.
* `Topology.RegularCells.fundamentalChain`, `Topology.RegularCells.flagBoundary_fundamentalChain`.
* `Topology.RegularCells.exists_fundamentalChain_eq_unit`: some coefficient is a sign.
-/

open Metric Set

noncomputable section

namespace Topology.RegularCells

variable {n : ℕ}

/-- The sign of a vertex in a set of vertices: `-1` to the number of smaller ones. -/
def flagSign (s : Finset (Fin n)) (v : Fin n) : ℤ := (-1) ^ (s.filter (· < v)).card

/-- The boundary of an integral function on sets of vertices. -/
def flagBoundary (z : Finset (Fin n) → ℤ) (t : Finset (Fin n)) : ℤ :=
  ∑ v, if v ∈ t then 0 else flagSign (insert v t) v * z (insert v t)

/-- The boundary is linear. -/
theorem flagBoundary_sum {ι : Type*} (S : Finset ι) (a : ι → ℤ) (z : ι → Finset (Fin n) → ℤ)
    (t : Finset (Fin n)) :
    flagBoundary (fun s => ∑ i ∈ S, a i * z i s) t = ∑ i ∈ S, a i * flagBoundary (z i) t := by
  simp only [flagBoundary, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  split_ifs
  · simp
  · exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

variable {X : Type*} [TopologicalSpace X] {C : Type*} [Fintype C] [DecidableEq C]
  (R : RegularCells X C)

/-- An integral incidence of regular cells: it is supported on the boundary cells of one
dimension less, squares to zero, has sum zero on the edges and takes a sign on every cell of
positive dimension. -/
structure IsIncidence (ε : C → C → ℤ) : Prop where
  support : ∀ f c, ε f c ≠ 0 → R.dim f + 1 = R.dim c ∧ R.Below f c
  mul_self : ∀ g c, ∑ f, ε g f * ε f c = 0
  edge : ∀ c, R.dim c = 1 → ∑ f, ε f c = 0
  exists_unit : ∀ c, R.dim c ≠ 0 → ∃ f, ε f c * ε f c = 1

/-- The fundamental chain of a cell of dimension `q`: the cone on the chains of its boundary. -/
def fundamentalChain (e : C ≃ Fin n) (ε : C → C → ℤ) :
    ℕ → C → Finset (Fin n) → ℤ
  | 0, c, s => if s = {e c} ∧ R.dim c = 0 then 1 else 0
  | q + 1, c, s => if e c ∈ s ∧ ∀ v ∈ s, v ≤ e c then
      (-1) ^ (q + 1) * ∑ f, ε f c * fundamentalChain e ε q f (s.erase (e c)) else 0

variable {R} {e : C ≃ Fin n} {ε : C → C → ℤ}

omit [Fintype C] [DecidableEq C] in
/-- A cell below another has a smaller number. -/
theorem Below.lt_of_monotone (he : ∀ a b, R.dim a < R.dim b → e a < e b) {f c : C}
    (h : R.Below f c) : e f < e c :=
  he _ _ h.dim_lt

variable [T2Space X]

/-- Where a fundamental chain does not vanish there is a flag of the right size with the cell as
greatest vertex. -/
theorem of_fundamentalChain_ne_zero (hε : R.IsIncidence ε)
    (he : ∀ a b, R.dim a < R.dim b → e a < e b) :
    ∀ (q : ℕ) (c : C) (s : Finset (Fin n)), R.fundamentalChain e ε q c s ≠ 0 →
      R.dim c = q ∧ e c ∈ s ∧ (∀ v ∈ s, v ≤ e c) ∧ s.card = q + 1 ∧
        R.IsFlag (s.map e.symm.toEmbedding) ∧ ∀ v ∈ s, v ≠ e c → R.Below (e.symm v) c
  | 0, c, s, h => by
    rw [fundamentalChain] at h
    split_ifs at h with hs
    · obtain ⟨rfl, hc⟩ := hs
      refine ⟨hc, by simp, by simp, by simp, ⟨by simp, ?_⟩, by simp⟩
      simp
    · exact absurd rfl h
  | q + 1, c, s, h => by
    rw [fundamentalChain] at h
    split_ifs at h with hs
    swap; · exact absurd rfl h
    obtain ⟨hcs, hle⟩ := hs
    obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
    obtain ⟨hdim, hfc⟩ := hε.support f c (left_ne_zero_of_mul hf)
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      of_fundamentalChain_ne_zero hε he q f _ (right_ne_zero_of_mul hf)
    have hall : ∀ v ∈ s, v ≠ e c → R.Below (e.symm v) c := by
      intro v hv hne
      by_cases hvf : v = e f
      · rwa [hvf, e.symm_apply_apply]
      · exact (h6 v (Finset.mem_erase.2 ⟨hne, hv⟩) hvf).trans hfc
    refine ⟨by omega, hcs, hle, ?_, ⟨Finset.map_nonempty.2 ⟨_, hcs⟩, ?_⟩, hall⟩
    · rw [← Finset.card_erase_add_one hcs, h4]
    · intro a ha b hb hne
      simp only [Finset.mem_map_equiv, Equiv.symm_symm] at ha hb
      by_cases hac : e a = e c
      · refine Or.inr ?_
        rw [e.injective hac]
        simpa using hall _ hb fun h => hne (e.injective (hac.trans h.symm))
      by_cases hbc : e b = e c
      · refine Or.inl ?_
        rw [e.injective hbc]
        simpa using hall _ ha hac
      exact h5.2 a (by simpa [ha] using fun h => hac (congrArg e h)) b
        (by simpa [hb] using fun h => hbc (congrArg e h)) hne

/-- **The boundary of a fundamental chain.** -/
theorem flagBoundary_fundamentalChain (hε : R.IsIncidence ε)
    (he : ∀ a b, R.dim a < R.dim b → e a < e b) :
    ∀ (q : ℕ) (c : C) (t : Finset (Fin n)), t.card = q + 1 →
      flagBoundary (R.fundamentalChain e ε (q + 1) c) t =
        ∑ f, ε f c * R.fundamentalChain e ε q f t := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro c t hcard
    have hlt : ∀ f, ε f c * R.fundamentalChain e ε q f t ≠ 0 →
        ∀ v ∈ t, v < e c := fun f hf v hv =>
      ((of_fundamentalChain_ne_zero hε he q f t (right_ne_zero_of_mul hf)).2.2.1 v hv).trans_lt
        ((hε.support f c (left_ne_zero_of_mul hf)).2.lt_of_monotone he)
    by_cases hct : e c ∈ t
    · rw [Finset.sum_eq_zero (f := fun f => ε f c * R.fundamentalChain e ε q f t) fun f _ =>
        by_contra fun hf => lt_irrefl _ (hlt f hf _ hct)]
      by_cases hle : ∀ v ∈ t, v ≤ e c
      swap
      · refine Finset.sum_eq_zero fun v _ => ?_
        split_ifs
        · rfl
        · rw [fundamentalChain, if_neg fun h => hle fun w hw => h.2 w
            (Finset.mem_insert_of_mem hw), mul_zero]
      -- the terms of the vertices below the cell are those of the boundary of the lower chains
      have key : ∀ v, (if v ∈ t then 0 else
          flagSign (insert v t) v * R.fundamentalChain e ε (q + 1) c (insert v t)) =
          (-1 : ℤ) ^ (q + 1) * (if v ∈ t.erase (e c) then 0 else
            flagSign (insert v (t.erase (e c))) v *
              ∑ f, ε f c * R.fundamentalChain e ε q f (insert v (t.erase (e c)))) := by
        intro v
        have hz : e c ≤ v → ∑ f, ε f c * R.fundamentalChain e ε q f
            (insert v (t.erase (e c))) = 0 := fun hv =>
          Finset.sum_eq_zero fun f _ => by_contra fun hf => by
            have h1 := (of_fundamentalChain_ne_zero hε he q f _ (right_ne_zero_of_mul hf)).2.2.1 v
              (Finset.mem_insert_self _ _)
            exact absurd (hv.trans h1)
              (not_le.2 ((hε.support f c (left_ne_zero_of_mul hf)).2.lt_of_monotone he))
        by_cases hvt : v ∈ t
        · rw [if_pos hvt]
          by_cases hvc : v = e c
          · rw [if_neg (by simp [hvc]), hz hvc.ge, mul_zero, mul_zero]
          · rw [if_pos (Finset.mem_erase.2 ⟨hvc, hvt⟩), mul_zero]
        have hne : v ≠ e c := fun h => hvt (h ▸ hct)
        rw [if_neg hvt, if_neg fun h => hvt (Finset.mem_of_mem_erase h)]
        rcases lt_or_gt_of_ne hne with hv | hv
        · have h1 : (insert v t).erase (e c) = insert v (t.erase (e c)) :=
            Finset.erase_insert_of_ne hne
          have h2 : flagSign (insert v t) v = flagSign (insert v (t.erase (e c))) v := by
            rw [← h1, flagSign, flagSign, Finset.filter_erase, Finset.erase_eq_of_notMem]
            simp [not_lt.2 hv.le]
          rw [fundamentalChain, if_pos ⟨Finset.mem_insert_of_mem hct,
            Finset.forall_mem_insert _ _ _ |>.2 ⟨hv.le, hle⟩⟩, h1, h2]
          ring
        · rw [fundamentalChain, if_neg fun h => not_le.2 hv (h.2 v (Finset.mem_insert_self _ _)),
            hz hv.le]
          simp
      rw [flagBoundary, Finset.sum_congr rfl fun v _ => key v, ← Finset.mul_sum]
      have hb : (∑ v, if v ∈ t.erase (e c) then 0 else flagSign (insert v (t.erase (e c))) v *
          ∑ f, ε f c * R.fundamentalChain e ε q f (insert v (t.erase (e c)))) =
          ∑ f, ε f c * flagBoundary (R.fundamentalChain e ε q f) (t.erase (e c)) :=
        flagBoundary_sum _ _ _ _
      rw [hb, mul_eq_zero]
      right
      cases q with
      | zero =>
        have ht : t.erase (e c) = ∅ := by
          rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hct, hcard]
        have h1 : ∀ f, flagBoundary (R.fundamentalChain e ε 0 f) ∅ =
            if R.dim f = 0 then 1 else 0 := by
          intro f
          rw [flagBoundary, Finset.sum_eq_single (e f)]
          · simp [fundamentalChain, flagSign, Finset.filter_singleton]
          · intro v _ hv
            simp [fundamentalChain, hv]
          · simp
        by_cases hd : R.dim c = 1
        · rw [ht]
          simp only [h1]
          refine (Finset.sum_congr rfl fun f _ => ?_).trans (hε.edge c hd)
          by_cases hf : ε f c = 0
          · simp [hf]
          · rw [if_pos (by have := (hε.support f c hf).1; omega), mul_one]
        · refine Finset.sum_eq_zero fun f _ => ?_
          by_cases hf : ε f c = 0
          · simp [hf]
          · rw [ht, h1, if_neg (by have := (hε.support f c hf).1; omega), mul_zero]
      | succ q =>
        have ht : (t.erase (e c)).card = q + 1 := by
          rw [Finset.card_erase_of_mem hct, hcard]
          omega
        simp only [fun f => ih q (Nat.lt_succ_self q) f _ ht, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun g _ => ?_
        simp only [mul_left_comm (ε _ c), ← mul_assoc, ← Finset.sum_mul, hε.mul_self, zero_mul]
    · rw [flagBoundary, Finset.sum_eq_single (e c) ?_ (by simp), if_neg hct]
      · by_cases hle : ∀ v ∈ t, v < e c
        · have h1 : ∀ v ∈ insert (e c) t, v ≤ e c :=
            (Finset.forall_mem_insert _ _ _).2 ⟨le_rfl, fun v hv => (hle v hv).le⟩
          have h2 : flagSign (insert (e c) t) (e c) = (-1) ^ (q + 1) := by
            rw [flagSign, Finset.filter_insert, if_neg (lt_irrefl _), Finset.filter_true_of_mem hle,
              hcard]
          rw [fundamentalChain, if_pos ⟨Finset.mem_insert_self _ _, h1⟩, Finset.erase_insert hct,
            h2, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
        · rw [fundamentalChain, if_neg fun h => hle fun v hv =>
            lt_of_le_of_ne (h.2 v (Finset.mem_insert_of_mem hv)) fun h' => hct (h' ▸ hv), mul_zero]
          exact (Finset.sum_eq_zero fun f _ => by_contra fun hf => hle (hlt f hf)).symm
      · intro v _ hv
        split_ifs
        · rfl
        · rw [fundamentalChain, if_neg fun h => hct
            ((Finset.mem_insert.1 h.1).resolve_left (Ne.symm hv)), mul_zero]

/-- Every cell has a flag on which its fundamental chain is a sign. -/
theorem exists_fundamentalChain_eq_unit (hε : R.IsIncidence ε)
    (he : ∀ a b, R.dim a < R.dim b → e a < e b) :
    ∀ (q : ℕ) (c : C), R.dim c = q →
      ∃ s, R.fundamentalChain e ε q c s * R.fundamentalChain e ε q c s = 1
  | 0, c, hc => ⟨{e c}, by simp [fundamentalChain, hc]⟩
  | q + 1, c, hc => by
    obtain ⟨f, hf⟩ := hε.exists_unit c (by omega)
    have hf0 : ε f c ≠ 0 := fun h => by simp [h] at hf
    obtain ⟨hdim, hfc⟩ := hε.support f c hf0
    obtain ⟨s, hs⟩ := exists_fundamentalChain_eq_unit hε he q f (by omega)
    have hs0 : R.fundamentalChain e ε q f s ≠ 0 := fun h => by simp [h] at hs
    obtain ⟨-, hfs, hle, -⟩ := of_fundamentalChain_ne_zero hε he q f s hs0
    have hlt : ∀ v ∈ s, v < e c := fun v hv => (hle v hv).trans_lt (hfc.lt_of_monotone he)
    have hcs : e c ∉ s := fun h => lt_irrefl _ (hlt _ h)
    refine ⟨insert (e c) s, ?_⟩
    rw [fundamentalChain, if_pos ⟨Finset.mem_insert_self _ _, (Finset.forall_mem_insert _ _ _).2
      ⟨le_rfl, fun v hv => (hlt v hv).le⟩⟩, Finset.erase_insert hcs,
      Finset.sum_eq_single f ?_ (by simp)]
    · rw [mul_mul_mul_comm, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, mul_mul_mul_comm,
        hf, hs, one_mul]
    · intro g _ hg
      by_contra h
      obtain ⟨-, hgs, hle', -⟩ := of_fundamentalChain_ne_zero hε he q g s (right_ne_zero_of_mul h)
      exact hg (e.injective (le_antisymm (hle _ hgs) (hle' _ hfs)))

end Topology.RegularCells
