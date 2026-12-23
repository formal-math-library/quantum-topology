/-
An elementary ribbon graph with one ribbon on each base of its coupon is a coupon between two
ribbons.
-/
import Canon.RibbonGraph.ElementaryGraph
import Canon.Lemmas.RibbonGraph.EvalLaws.SingleCoupon

/-!
# Elementary ribbon graphs with one ribbon on each base

An elementary ribbon graph (`RibbonGraphB.Diagram.IsElementaryGraph`) whose coupon has exactly
one ribbon on each base consists of the coupon and of these two ribbons: the lower one goes up
from the bottom face of the cube to the bottom base of the coupon, the upper one from the top
base of the coupon to the top face (`RibbonGraphB.Diagram.IsElementaryGraph.two_ribbons`). The
two ribbons are distinct, since a base of a ribbon that is attached to a coupon lies strictly
between the faces of the cube (`RibbonGraphB.Diagram.strand_mem_Ioo_of_mem_legs`).
-/

open CategoryTheory MonoidalCategory Set

universe v u

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

namespace Diagram

/-- A base of a ribbon that is attached to a coupon lies strictly between the bottom and the top
face of the cube. -/
theorem strand_mem_Ioo_of_mem_legs {D : Diagram A B} {c : Fin D.graph.coupons} {top : Bool}
    {b : Fin D.graph.ribbons × Bool} (hb : b ∈ D.graph.legs c top) :
    (D.strand b.1 (level b.2)).2.2 ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨i, hi⟩ := List.get_of_mem hb
  let ℓ : D.graph.Leg := ⟨c, top, i⟩
  have h1 : D.graph.legEnd ℓ = b := hi
  have h2 := D.strand_legEnd ℓ
  rw [h1] at h2
  rw [h2]
  exact (D.plaque_mem_openCube c _ (D.legBase_mem_unitSquare ℓ)).2

/-- An elementary ribbon graph whose coupon has one ribbon on each base consists of these two
ribbons: the lower one starts on the bottom face and the upper one ends on the top face, and
all of it lies in one plane, framed by the first coordinate direction. -/
theorem IsElementaryGraph.two_ribbons {D : Diagram A B} {c : Fin D.graph.coupons}
    (h : D.IsElementaryGraph c) {r r' : Fin D.graph.ribbons}
    (hb : D.graph.legs c false = [(r, true)]) (ht : D.graph.legs c true = [(r', false)]) :
    D.graph.ribbons = 2 ∧ D.graph.coupons = 1 ∧ (D.strand r 0).2.2 = 0 ∧
      (D.strand r' 1).2.2 = 1 ∧
      ∃ x₀ : ℝ, (∀ ρ, ∀ s ∈ Icc (0 : ℝ) 1,
          (D.strand ρ s).1 = x₀ ∧ D.framing ρ s = (1, 0, 0)) ∧
        ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (D.plaque c q).1 = x₀ := by
  obtain ⟨h1, h2, x₀, h3, h4⟩ := h
  have hcov : ∀ ρ : Fin D.graph.ribbons, ρ = r ∨ ρ = r' := by
    intro ρ
    obtain ⟨e, top, hm, -⟩ := h2 ρ
    cases top
    · rw [hb] at hm
      exact Or.inl (congrArg Prod.fst (List.mem_singleton.1 hm))
    · rw [ht] at hm
      exact Or.inr (congrArg Prod.fst (List.mem_singleton.1 hm))
  have hne : r ≠ r' := by
    rintro rfl
    obtain ⟨e, top, hm, hh⟩ := h2 r
    have hbm : ((r, true) : Fin D.graph.ribbons × Bool) ∈ D.graph.legs c false := by
      rw [hb]
      exact List.mem_singleton_self _
    have htm : ((r, false) : Fin D.graph.ribbons × Bool) ∈ D.graph.legs c true := by
      rw [ht]
      exact List.mem_singleton_self _
    have h5 := strand_mem_Ioo_of_mem_legs htm
    have h6 := strand_mem_Ioo_of_mem_legs hbm
    cases top
    · rw [hb] at hm
      obtain rfl : e = true := congrArg Prod.snd (List.mem_singleton.1 hm)
      simp only [level, Bool.not_true, Bool.false_eq_true, if_false] at hh h5
      exact absurd h5.1 (by rw [hh]; exact lt_irrefl _)
    · rw [ht] at hm
      obtain rfl : e = false := congrArg Prod.snd (List.mem_singleton.1 hm)
      simp only [level, Bool.not_false, if_true] at hh h6
      exact absurd h6.2 (by rw [hh]; exact lt_irrefl _)
  have hcard : D.graph.ribbons = 2 := by
    have h7 : (Finset.univ : Finset (Fin D.graph.ribbons)) = {r, r'} := by
      ext ρ
      simpa using hcov ρ
    have h8 := Finset.card_univ (α := Fin D.graph.ribbons)
    rw [h7, Finset.card_pair hne, Fintype.card_fin] at h8
    exact h8.symm
  have hr0 : (D.strand r 0).2.2 = 0 := by
    obtain ⟨e, top, hm, hh⟩ := h2 r
    cases top
    · rw [hb] at hm
      obtain rfl : e = true := congrArg Prod.snd (List.mem_singleton.1 hm)
      simpa [level] using hh
    · rw [ht] at hm
      exact absurd (congrArg Prod.fst (List.mem_singleton.1 hm)) hne
  have hr1 : (D.strand r' 1).2.2 = 1 := by
    obtain ⟨e, top, hm, hh⟩ := h2 r'
    cases top
    · rw [hb] at hm
      exact absurd (congrArg Prod.fst (List.mem_singleton.1 hm)).symm hne
    · rw [ht] at hm
      obtain rfl : e = false := congrArg Prod.snd (List.mem_singleton.1 hm)
      simpa [level] using hh
  refine ⟨hcard, h1, hr0, hr1, x₀, fun ρ s hs => ?_, h4⟩
  obtain ⟨y, hy⟩ := h3 ρ
  exact ⟨(hy s hs).1, (hy s hs).2.2⟩

end Diagram

end RibbonGraphB
