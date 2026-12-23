/-
Two circles side by side in algebras of foam homology.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.VerticalUnion
import Canon.Lemmas.FoamCategories.Lasagna.MovedCircle
import Canon.Lemmas.Lasagna.TwoHandle.KhR.Foam
import Canon.Lemmas.FurtherNotions.FoamAlgebra.StraightSplit
import Canon.Lemmas.FurtherProofs.SplitProduct.Drawings.Union
import Canon.Models.FurtherNotions.FoamAlgebra.SplitUnionDiagram

/-!
# Two circles side by side

In an algebra of foam homology over a field the modules of a drawn circle have total rank `N`, and
those of a split union the product of the ranks of its parts.  Two round circles, one on each side
of the plane `x₀ = 0`, have a split union.

## Main results

* `FurtherNotions.FoamAlgebra.exists_isSplitUnion_circles`: the split union of two circles.
* `FurtherNotions.FoamAlgebra.finrank_space_of_isPlainCircle`: the rank of a circle.
* `FurtherNotions.FoamAlgebra.finrank_space_of_isSplitUnion`: the rank of a split union.
-/

open GlFoam FoamCat Lasagna
open scoped DirectSum

noncomputable section

namespace FurtherNotions.FoamAlgebra

/-- **Two circles side by side** have a split union. -/
theorem exists_isSplitUnion_circles :
    ∃ Z, IsSplitUnion (MovedCircle.drawn (-5)) (MovedCircle.drawn 5) Z := by
  have hneg : ∀ x ∈ (MovedCircle.drawn (-5)).link.carrier, x 0 < 0 := fun x hx => by
    linarith [(abs_le.1 (MovedCircle.abs_sub_le (-5) hx)).2]
  have hpos : ∀ x ∈ (MovedCircle.drawn 5).link.carrier, 0 < x 0 := fun x hx => by
    linarith [(abs_le.1 (MovedCircle.abs_sub_le 5 hx)).1]
  obtain ⟨a, ha⟩ := FurtherProofs.SplitProduct.exists_isBeside (X := MovedCircle.drawn (-5))
    (Y := MovedCircle.drawn 5) ⟨0, .inl ⟨hneg, hpos⟩⟩ (fun i j s t h =>
      lt_asymm (hneg _ (Knot.Link.mem_carrier.2 ⟨i, s, rfl⟩))
        (h ▸ hpos _ (Knot.Link.mem_carrier.2 ⟨j, t, rfl⟩)))
    (fun (e : Fin 4) => by
      show (DrawnCurves.corner e + ((-5 : ℝ), (0 : ℝ))).1 < 0
      fin_cases e <;> norm_num [DrawnCurves.corner])
    fun (e : Fin 4) => by
      show 0 < (DrawnCurves.corner e + ((5 : ℝ), (0 : ℝ))).1
      fin_cases e <;> norm_num [DrawnCurves.corner]
  exact ⟨_, hneg, hpos, ha.carrier_eq, ha.sideBySide, ha.chart_left, ha.chart_right⟩

variable {N : ℕ} {k : Type} [Field k] {A : Theory.{0} k N}

/-- A circle without crossings has modules of total rank `N`. -/
theorem finrank_space_of_isPlainCircle (hA : IsFoamKhRAlgebra A) {X : DrawnLink}
    (h : IsPlainCircle X.diagram) {K : SphereLink} (hK : IsVerticalLink K X.link) :
    Module.finrank k (⨁ p, A.space K p) = N := by
  classical
  obtain ⟨e, -⟩ := hA
  let f : Fin N → ℤ × ℤ := fun i => (0, 2 * (i : ℤ) + 1 - N)
  have hf : Function.Injective f := fun i j h => Fin.ext (by simpa [f] using h)
  have he : ∀ p, Nonempty (A.space K p ≃ₗ[k] KhR.part N k X.diagram p) := fun p => by
    have e₁ := e X K hK p
    rw [framedDegree_of_crossingless X h.numCrossings] at e₁
    exact ⟨e₁⟩
  have hb : ∀ p, Nonempty (Module.Basis {i // f i = p} k (A.space K p)) := fun p => by
    obtain ⟨e⟩ := he p
    by_cases hp : ∃ i, f i = p
    · obtain ⟨i, rfl⟩ := hp
      let : Unique {j // f j = f i} := ⟨⟨⟨i, rfl⟩⟩, fun j => Subtype.ext (hf j.2)⟩
      exact ⟨Module.basisUnique _ (e.finrank_eq.trans (h.finrank_part k i.2))⟩
    · have : IsEmpty {i // f i = p} := ⟨fun i => hp ⟨i, i.2⟩⟩
      have := h.subsingleton_part (N := N) k (p := p) fun h1 i hi h2 =>
        hp ⟨⟨i, hi⟩, Prod.ext h1.symm h2.symm⟩
      have := e.toEquiv.subsingleton
      exact ⟨Module.Basis.empty _⟩
  refine (Module.finrank_eq_card_basis ((DFinsupp.basis fun p => (hb p).some).reindex
    (Equiv.sigmaFiberEquiv f))).trans (Fintype.card_fin N)

/-- **The modules of a split union** have the product of the ranks of its parts. -/
theorem finrank_space_of_isSplitUnion (hA : IsFoamKhRAlgebra A) {X Y Z : DrawnLink}
    (hU : IsSplitUnion X Y Z) {K K' T : SphereLink} (hX : IsVerticalLink K X.link)
    (hY : IsVerticalLink K' Y.link) (hZ : IsVerticalLink T Z.link) :
    Module.finrank k (⨁ p, A.space T p) =
      Module.finrank k (⨁ p, A.space K p) * Module.finrank k (⨁ p, A.space K' p) := by
  obtain ⟨e, h₁, h₂, h₃⟩ := hA
  let L : Bool → SphereLink := fun b => if b then K' else K
  obtain ⟨E, hE⟩ := exists_isStraightSplit_of_isSplitUnion (L := L) hU hX hY hZ
  obtain ⟨M, hM, -⟩ := exists_bijective_of_isStraightSplit (L := L) ⟨h₁, h₂, h₃⟩ hX hY hZ hU hE
  exact (LinearEquiv.ofBijective _ hM).finrank_eq.symm.trans Module.finrank_tensorProduct

end FurtherNotions.FoamAlgebra

end
