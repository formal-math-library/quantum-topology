import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Noetherian rings are finite products of connected rings
-/

namespace IsNoetherianRing

variable {R : Type*} [CommRing R] [IsNoetherianRing R]

/-- An idempotent of a noetherian ring is a finite sum of orthogonal primitive idempotents. -/
theorem exists_finset_primitive {e : R} (he : e * e = e) :
    ∃ s : Finset R, ∑ x ∈ s, x = e ∧ (∀ x ∈ s, ∀ y ∈ s, x ≠ y → x * y = 0) ∧
      ∀ x ∈ s, x ≠ 0 ∧ x * x = x ∧ ∀ g, g * g = g → x * g = g → g = 0 ∨ g = x := by
  classical
  induction h : Ideal.span {1 - e} using WellFoundedGT.induction generalizing e with | _ I ih =>
  by_cases h₀ : e = 0
  · exact ⟨∅, by simp [h₀], by simp, by simp⟩
  by_cases h₁ : ∀ g, g * g = g → e * g = g → g = 0 ∨ g = e
  · exact ⟨{e}, by simp, by simp +contextual, by simpa using ⟨h₀, he, h₁⟩⟩
  push Not at h₁
  obtain ⟨g, hg, heg, hg₀, hge⟩ := h₁
  have hlt {f : R} (hef : e * f = f) (hfe : f ≠ e) : I < Ideal.span {1 - f} := by
    subst h
    refine lt_of_le_not_ge (Ideal.span_singleton_le_span_singleton.2 ⟨1 - e, by
      linear_combination (-1 : R) * hef⟩) fun h => hfe ?_
    obtain ⟨a, ha⟩ := Ideal.span_singleton_le_span_singleton.1 h
    linear_combination (-e) * ha + a * he - hef
  have hmul {s : Finset R} {f : R} (hs : ∑ x ∈ s, x = f)
      (ho : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → x * y = 0) {x : R} (hx : x ∈ s) (h : x * x = x) :
      x * f = x := by
    rw [← hs, Finset.mul_sum,
      Finset.sum_eq_single_of_mem x hx fun y hy hxy => ho x hx y hy hxy.symm, h]
  obtain ⟨s, hs, hso, hsp⟩ := ih _ (hlt heg hge) hg rfl
  obtain ⟨t, ht, hto, htp⟩ := ih _ (hlt (f := e - g) (by linear_combination he - heg)
    (by simpa using hg₀)) (by linear_combination he + hg - 2 * heg) rfl
  have hst {x y : R} (hx : x ∈ s) (hy : y ∈ t) : x * y = 0 := by
    linear_combination (-y) * hmul hs hso hx (hsp x hx).2.1 -
      x * g * hmul ht hto hy (htp y hy).2.1 + x * y * heg - x * y * hg
  refine ⟨s ∪ t, ?_, fun x hx y hy hxy => ?_, fun x hx =>
    (Finset.mem_union.1 hx).elim (hsp x) (htp x)⟩
  · rw [Finset.sum_union (Finset.disjoint_left.2 fun x hx hy => (hsp x hx).1
      ((hsp x hx).2.1.symm.trans (hst hx hy))), hs, ht, add_sub_cancel]
  · obtain hx | hx := Finset.mem_union.1 hx <;> obtain hy | hy := Finset.mem_union.1 hy
    · exact hso x hx y hy hxy
    · exact hst hx hy
    · exact (mul_comm x y).trans (hst hy hx)
    · exact hto x hx y hy hxy

variable (R) in
/-- **A noetherian ring is a finite product of connected rings.** -/
theorem exists_completeOrthogonalIdempotents : ∃ (n : ℕ) (e : Fin n → R),
    CompleteOrthogonalIdempotents e ∧
      ∀ i, e i ≠ 0 ∧ ∀ g, g * g = g → e i * g = g → g = 0 ∨ g = e i := by
  obtain ⟨s, hs, ho, hp⟩ := exists_finset_primitive (one_mul (1 : R))
  let σ := s.equivFin.symm
  refine ⟨_, fun i => σ i, ⟨⟨fun i => (hp _ (σ i).2).2.1, fun i j hij => ?_⟩, ?_⟩,
    fun i => ⟨(hp _ (σ i).2).1, (hp _ (σ i).2).2.2⟩⟩
  · exact ho _ (σ i).2 _ (σ j).2 fun h => hij (σ.injective (Subtype.ext h))
  · rw [Equiv.sum_comp σ fun x => (x : R), Finset.sum_coe_sort s fun x => x, hs]

end IsNoetherianRing
