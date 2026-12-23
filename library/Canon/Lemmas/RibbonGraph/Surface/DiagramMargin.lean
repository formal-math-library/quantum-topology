/-
The margins of a ribbon diagram over the square at the faces of the cube.
-/
import Canon.Lemmas.RibbonGraph.HeightMaps
import Canon.Lemmas.RibbonGraph.Surface.CubeBoundary

/-!
# The margins of a diagram

A ribbon diagram over the square keeps away from the sides of the cube, and near the bottom and
the top it consists of vertical segments over its two boundaries alone.

## Main statements

* `RibbonGraphB.Diagram.exists_collar_margin`: the margins.
-/

open CategoryTheory MonoidalCategory Set

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The margins of a diagram: for some `η`, its ribbons have their first two coordinates in
`[η, 1 - η]`, at distance at most `η` from a face they are the vertical segments over the
boundary there and all of these, and the coupons keep further than `η` from all the faces. -/
theorem exists_collar_margin (E : Diagram A B) :
    ∃ η, 0 < η ∧
      (∀ z ∈ E.figure.1, z.1.1 ∈ Icc η (1 - η) ∧ z.1.2.1 ∈ Icc η (1 - η) ∧
        z.1.2.2 ∈ Icc (0 : ℝ) 1) ∧
      (∀ top, ∀ z ∈ E.figure.1, |z.1.2.2 - level top| ≤ η →
        z ∈ (if top then B else A).cylinder.1) ∧
      (∀ top, ∀ z ∈ (if top then B else A).cylinder.1,
        |z.1.2.2 - level top| ≤ η → z ∈ E.figure.1) ∧
      ∀ c, ∀ q ∈ unitSquare, (E.plaque c q).1 ∈ Ioo η (1 - η) ∧
        (E.plaque c q).2.1 ∈ Ioo η (1 - η) ∧ (E.plaque c q).2.2 ∈ Ioo η (1 - η) := by
  obtain ⟨δ, hδ, -, h1, h2, h3⟩ := E.exists_collar_abs
  -- the first two coordinates stay in a compact part of the open square
  have hc : Continuous fun p : ℝ × ℝ × ℝ => (p.1, p.2.1) :=
    continuous_fst.prodMk continuous_snd.fst
  obtain ⟨ε, hε, hεK⟩ := (E.isCompact_support.image hc).exists_thickening_subset_open
    (isOpen_Ioo.prod isOpen_Ioo : IsOpen openSquare) (by
      rintro _ ⟨x, hx, rfl⟩
      exact (E.mem_openSquare_and_mem_Icc_of_mem_support hx).1)
  set η := min (δ / 2) (ε / 2) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by linarith)
  have hηδ : η < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hηε : η < ε := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hbox : ∀ x ∈ E.support, x.1 ∈ Ioo η (1 - η) ∧ x.2.1 ∈ Ioo η (1 - η) := by
    intro x hx
    have hm : ∀ d : ℝ × ℝ, dist d (x.1, x.2.1) < ε → d ∈ openSquare := fun d hd =>
      hεK (Metric.mem_thickening_iff.2 ⟨_, ⟨x, hx, rfl⟩, hd⟩)
    obtain ⟨⟨a1, -⟩, a3, -⟩ := hm (x.1 - η, x.2.1 - η) (by
      simp [Prod.dist_eq, abs_of_pos hη0]
      linarith)
    obtain ⟨⟨-, b2⟩, -, b4⟩ := hm (x.1 + η, x.2.1 + η) (by
      simp [Prod.dist_eq, abs_of_pos hη0]
      linarith)
    simp only at a1 a3 b2 b4
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine ⟨η, hη0, fun z hz => ?_, fun top z hz h => h1 top z hz (h.trans hηδ.le),
    fun top z hz h => h2 top z hz (h.trans hηδ.le), fun c q hq => ?_⟩
  · obtain ⟨r, s, hs, a, -, b, -, c, rfl⟩ := hz
    have hm : E.strand r s ∈ E.support := Or.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩)
    exact ⟨Ioo_subset_Icc_self (hbox _ hm).1, Ioo_subset_Icc_self (hbox _ hm).2,
      (E.mem_openSquare_and_mem_Icc_of_mem_support hm).2⟩
  · have hm : E.plaque c q ∈ E.support := Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩)
    have h := h3 _ ⟨c, rfl⟩ ⟨q, hq⟩
    exact ⟨(hbox _ hm).1, (hbox _ hm).2, hηδ.trans h.1, lt_trans h.2 (by linarith)⟩

end RibbonGraphB.Diagram

end
