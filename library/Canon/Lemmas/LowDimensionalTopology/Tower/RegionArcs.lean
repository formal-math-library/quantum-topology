/-
Arcs of a pattern from arcs chosen in one region of each glued pair.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.CarrierBlow
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Level

/-!
# Arcs chosen region by region

Disjoint arcs pairing the points of each region become the arcs of a pattern: in one region of
each glued pair they are kept, and the other region gets them seen through the gluing.  A property
of pairs of points that is kept by the gluing passes to the arcs of the pattern.

## Main results

* `PatternedComplex.exists_arcs_of_regions`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

variable {C : PatternedComplex}

/-- Seeing a point through an involution twice gives it back. -/
theorem reversePoint_involutive {f : Perm (Fin C.size)} {hf : ∀ d, f (f d) = d}
    {count : Fin C.size → ℕ} {hc : ∀ d, count (f d) = count d} :
    Function.Involutive (reversePoint f hf hc) :=
  fun p => (reversePoint f hf hc).apply_symm_apply p

/-- **Arcs region by region.** -/
theorem exists_arcs_of_regions {count : Fin C.size → ℕ}
    (hc : ∀ d, count (C.glue d) = count d) (Good : Point count → Point count → Prop)
    (hgood : ∀ p q : Point count, C.kind p.1 = .glued → C.SameRegion p.1 q.1 → Good p q →
      Good (reversePoint C.glue C.glue_glue hc p) (reversePoint C.glue C.glue_glue hc q))
    (harcs : ∀ d, ∃ a : Point count → Point count, ∀ p, C.SameRegion d p.1 →
      C.SameRegion d (a p).1 ∧ a (a p) = p ∧ a p ≠ p ∧ Good p (a p) ∧
        ∀ q, Between p.place (a p).place q.place → Between p.place (a p).place (a q).place) :
    ∃ arc : Perm (Point count), (∀ p, arc (arc p) = p) ∧ (∀ p, arc p ≠ p) ∧
      (∀ p, C.SameRegion p.1 (arc p).1) ∧
      (∀ p q, Between p.place (arc p).place q.place →
        Between p.place (arc p).place (arc q).place) ∧
      (∀ p, arc (reversePoint C.glue C.glue_glue hc p) =
        reversePoint C.glue C.glue_glue hc (arc p)) ∧ ∀ p, Good p (arc p) := by
  classical
  choose a ha using harcs
  let rep : Fin C.size → Fin C.size := fun d =>
    (C.regionDarts d).min' ⟨d, mem_regionDarts.2 (Perm.SameCycle.refl _ _)⟩
  have hrep : ∀ d, C.SameRegion (rep d) d := fun d =>
    (mem_regionDarts.1 (Finset.min'_mem _ _)).symm
  have hrep_eq : ∀ {d e}, C.SameRegion d e → rep d = rep e := fun {d e} h => by
    have : C.regionDarts d = C.regionDarts e := Finset.ext fun x => by
      simp only [mem_regionDarts]
      exact ⟨h.symm.trans, h.trans⟩
    simp only [rep, this]
  let first : Fin C.size → Prop := fun d => C.kind d ≠ .glued ∨ rep d < rep (C.glue d)
  have hfirst : ∀ {d e}, C.SameRegion d e → (first d ↔ first e) := fun {d e} h => by
    by_cases hk : C.kind d = .glued
    · simp only [first, hrep_eq h, hrep_eq (sameRegion_glue hk h), C.kind_eq_of_sameRegion h]
    · exact iff_of_true (Or.inl hk) (Or.inl (C.kind_eq_of_sameRegion h ▸ hk))
  have hsecond : ∀ {d}, ¬ first d → C.kind d = .glued ∧ first (C.glue d) := fun {d} h => by
    obtain ⟨hk, hlt⟩ := not_or.1 h
    rw [not_not] at hk
    refine ⟨hk, Or.inr ?_⟩
    rw [C.glue_glue]
    refine lt_of_le_of_ne (not_lt.1 hlt) fun e => C.glue_not_sameCycle d hk ?_
    exact ((e ▸ hrep (C.glue d) : C.SameRegion (rep d) (C.glue d)).symm.trans (hrep d)).symm
  have hpair : ∀ {d}, C.kind d = .glued → first d → ¬ first (C.glue d) := fun {d} hk h h' => by
    rcases h with h | h
    · exact h hk
    rcases h' with h' | h'
    · exact h' ((C.kind_glue d).trans hk)
    · exact lt_asymm h (by rwa [C.glue_glue] at h')
  set g := reversePoint C.glue C.glue_glue hc with hgdef
  have hg : ∀ p, g (g p) = p := fun p => reversePoint_involutive p
  have hgfst : ∀ p, (g p).1 = C.glue p.1 := fun p => fst_reversePoint _ _ _ p
  let A : Point count → Point count := fun p =>
    if first p.1 then a (rep p.1) p else g (a (rep (C.glue p.1)) (g p))
  have hA₁ : ∀ {p}, first p.1 → A p = a (rep p.1) p := fun h => if_pos h
  have hA₂ : ∀ {p}, ¬ first p.1 → A p = g (A (g p)) := fun {p} h => by
    rw [show A p = _ from if_neg h, hA₁ (by rw [hgfst]; exact (hsecond h).2), hgfst]
  have hbase : ∀ {p}, first p.1 → C.SameRegion p.1 (A p).1 ∧ A (A p) = p ∧ A p ≠ p ∧
      Good p (A p) ∧
      ∀ q, Between p.place (A p).place q.place → Between p.place (A p).place (A q).place := by
    intro p hp
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := ha _ p (hrep p.1)
    have hs := (hrep p.1).symm.trans h₁
    rw [hA₁ hp]
    refine ⟨hs, ?_, h₃, h₄, fun q hq => ?_⟩
    · rw [hA₁ ((hfirst hs).1 hp), ← hrep_eq hs, h₂]
    · rw [hA₁ ((hfirst hq.sameRegion).1 hp),
        ← hrep_eq (show C.SameRegion p.1 q.1 from hq.sameRegion)]
      exact h₅ q hq
  have hall : ∀ p, C.SameRegion p.1 (A p).1 ∧ A (A p) = p ∧ A p ≠ p ∧ Good p (A p) ∧
      ∀ q, Between p.place (A p).place q.place → Between p.place (A p).place (A q).place := by
    intro p
    by_cases hp : first p.1
    · exact hbase hp
    obtain ⟨hk, hp'⟩ := hsecond hp
    rw [← hgfst] at hp'
    have hk' : C.kind (g p).1 = .glued := by rw [hgfst, C.kind_glue, hk]
    obtain ⟨h₁, h₂, h₃, h₄, -⟩ := hbase hp'
    set p' := g p
    set u := A p'
    have hu : first u.1 := (hfirst h₁).1 hp'
    have hAp : A p = g u := hA₂ hp
    have hs : C.SameRegion p.1 (g u).1 := by
      have := sameRegion_glue hk' h₁
      rwa [show C.glue p'.1 = p.1 by rw [hgfst, C.glue_glue], ← hgfst] at this
    rw [hAp]
    refine ⟨hs, ?_, fun e => h₃ ?_, ?_, fun q hq => ?_⟩
    · rw [hA₂ (fun e => hp ((hfirst hs).2 e)), hg, h₂, hg]
    · exact (g.injective (e.trans (hg p).symm))
    · have := hgood p' u hk' h₁ h₄
      rwa [hg] at this
    · have hqs : C.SameRegion p.1 q.1 := hq.sameRegion
      have h := between_reversePoint (hc := hc) hk hs hq
      rw [← hgdef, hg] at h
      have h' := (hbase hu).2.2.2.2 (g q) (by rw [h₂]; exact h)
      rw [h₂] at h'
      have hku : C.kind u.1 = .glued := by rw [C.kind_eq_of_sameRegion h₁, hk']
      have h'' := between_reversePoint (hc := hc) hku h₁.symm h'
      rw [← hgdef, hg] at h''
      rwa [hA₂ (fun e => hp ((hfirst hqs).2 e))]
  refine ⟨Function.Involutive.toPerm A fun p => (hall p).2.1, fun p => (hall p).2.1,
    fun p => (hall p).2.2.1, fun p => (hall p).1, fun p q => (hall p).2.2.2.2 q, fun p => ?_,
    fun p => (hall p).2.2.2.1⟩
  show A (g p) = g (A p)
  by_cases hk : C.kind p.1 = .glued
  · by_cases hp : first p.1
    · rw [hA₂ (p := g p) (by rw [hgfst]; exact hpair hk hp), hg]
    · rw [hA₂ hp, hg]
  · have hfix : ∀ {x : Point count}, C.kind x.1 ≠ .glued → g x = x := fun h =>
      reversePoint_apply_of_eq (C.glue_eq_self h)
    rw [hfix hk, hfix (C.kind_eq_of_sameRegion (hall p).1 ▸ hk)]

end NormalSurfaces.Knottedness.PatternedComplex
