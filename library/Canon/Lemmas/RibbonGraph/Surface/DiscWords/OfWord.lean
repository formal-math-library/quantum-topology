/-
From an expression with the tangle of a diagram to a drawn expression isomorphic to the diagram.
-/
import Canon.Lemmas.RibbonGraph.Surface.DiscWords.OfClass
import Canon.Lemmas.RibbonGraph.Surface.DiscWords.Recoloured

/-!
# From a word of the tangle to the diagram

Let a diagram without coupons between the boundaries of two rows have the same tangle, up to
isotopy with free ends, as the drawing of an expression without coupons between the two rows with
other colours. Then it is isomorphic to the drawing of the expression with the colours that the
diagram induces.

* `RibbonGraphB.Diagram.exists_isomorphic_drawn_of_word`: the statement.
-/

open CategoryTheory MonoidalCategory Set RibbonDiagramB

universe v u

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The colour at the end of a diagram over a point of its boundary is the colour of the point. -/
theorem colour_eq_of_mem_boundary {A B : Boundary C} (D : Diagram A B) {κ : ℝ × ℝ × ℝ → C}
    (hκ : ∀ z ∈ D.figure.1, z.2.2.2 = κ z.1) (top : Bool)
    {a : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (ha : a ∈ (if top then B else A).pts) :
    κ (a.1.1, a.1.2, level top) = a.2.2.1 := by
  obtain ⟨b, hb, hs⟩ := D.boundary_covered top a ha
  obtain ⟨top', a', ha', hcol, -, hv, -⟩ := D.free_end b hb
  have h1 := hv.symm.trans hs
  obtain rfl : top' = top := level_injective (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h1)
  obtain rfl : a' = a := (if top' then B else A).position_injective a' ha' a ha
    (Prod.ext (congrArg (fun p : ℝ × ℝ × ℝ => p.1) h1) (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h1))
  have hk : D.colouring.ribbon b.1 = κ (D.strand b.1 (level b.2)) :=
    hκ _ ⟨b.1, level b.2, level_mem_Icc _, 1, one_pos, 1, one_pos, 0, rfl⟩
  rw [← hcol, hk, hs]

/-- **From a word to the diagram.** A diagram without coupons whose tangle is isotopic with free
ends to a tangle of the drawing of an expression without coupons between its rows with the
colours `k₀` and `k₁` is isomorphic to the drawing of an expression without coupons. -/
theorem exists_isomorphic_drawn_of_word {X Y : FreeMonoidalCategory (C × Bool)}
    (T : Diagram (boundary X) (boundary Y)) (h0 : T.graph.coupons = 0)
    (hX : (boundary X).IsCentred) (hY : (boundary Y).IsCentred) {k₀ k₁ : ℝ × ℝ → C}
    {W : RibbonDiagramB C (recolourRow k₀ X) (recolourRow k₁ Y)} (hW : W.IsTangle)
    {E : Diagram (boundary (recolourRow k₀ X)) (boundary (recolourRow k₁ Y))}
    (hE : E.figure = W.figure) (h0' : E.graph.coupons = 0) {n c : ℕ} {S S' : FramedTangleB n c}
    (hS : T.IsTangle S) (hS' : E.IsTangle S') (h : S.FreeEndIsotopic S') :
    ∃ D : RibbonDiagramB C X Y, D.IsTangle ∧
      ∃ E' : Diagram (boundary X) (boundary Y), E'.figure = D.figure ∧ T.Isomorphic E' := by
  obtain ⟨E₁, hiso, himg⟩ := T.exists_isomorphic_of_freeEndIsotopic E h0 h0' hX hY (fun top => by
    cases top <;> simp [boundary_pts_recolourRow, image_image]) hS hS' h
  have h₁ : E₁.graph.coupons = 0 := (coupons_eq_zero_iff_of_isomorphic hiso).1 h0
  obtain ⟨κ, hκ, hκc⟩ := E₁.exists_colourAt
  rw [hE] at himg
  have hfst : Prod.fst '' E₁.figure.1 = Prod.fst '' W.figure.1 := by
    have := congrArg (Prod.fst '' ·) himg
    simpa only [image_image] using this
  obtain ⟨D, hD, hDfig⟩ := IsTangle.exists_recolour hW κ (hfst ▸ hκc)
  have hfig : E₁.figure = W.figure.recolour κ := by
    refine Prod.ext ?_ ?_
    · ext z
      constructor
      · intro hz
        obtain ⟨z', hz', e⟩ := himg ▸ mem_image_of_mem _ hz
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2, e3⟩ := e
        exact ⟨z', hz', Prod.ext e1 (Prod.ext e2 (Prod.ext e3 (by simp only [e1, hκ z hz])))⟩
      · rintro ⟨z', hz', rfl⟩
        obtain ⟨z, hz, e⟩ := himg.symm ▸ mem_image_of_mem _ hz'
        simp only [Prod.mk.injEq] at e
        obtain ⟨e1, e2, e3⟩ := e
        obtain rfl : z = (z'.1, z'.2.1, z'.2.2.1, κ z'.1) :=
          Prod.ext e1 (Prod.ext e2 (Prod.ext e3 (by rw [hκ z hz, e1])))
        exact hz
    · show E₁.figure.2 = W.figure.2
      rw [← hE, (coupons_eq_zero_iff_figure E₁).1 h₁, (coupons_eq_zero_iff_figure E).1 h0']
  rw [← hfig] at hDfig
  have e0 : recolourRow (fun p => κ (p.1, p.2, level false)) (recolourRow k₀ X) = X := by
    rw [recolourRow_recolourRow]
    exact recolourRow_eq_self X fun a ha => E₁.colour_eq_of_mem_boundary hκ false ha
  have e1 : recolourRow (fun p => κ (p.1, p.2, level true)) (recolourRow k₁ Y) = Y := by
    rw [recolourRow_recolourRow]
    exact recolourRow_eq_self Y fun a ha => E₁.colour_eq_of_mem_boundary hκ true ha
  revert D
  rw [e0, e1]
  exact fun D hD hDfig => ⟨D, hD, E₁, hDfig.symm, hiso⟩

end RibbonGraphB.Diagram

end
