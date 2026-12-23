import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DModule.PureDimension
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.DeRham.FormsSheaf
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.LocalFrame.AdaptedConnection

/-!
# Forms and the dimension of a smooth scheme

A scheme smooth of relative dimension `d` over a field of characteristic zero has dimension at most
`d`, and its forms of degree above `d` vanish.

## Main results

* `ClassicalLanglands.topologicalKrullDim_le_of_smoothOfRelativeDimension`.
* `ClassicalLanglands.relativeForm_eq_zero_of_lt`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands

open SatakeTheory.RankOne _root_.ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (d : ℕ)
  [SmoothOfRelativeDimension d X.hom] [Smooth X.hom]

attribute [local instance] sectionsAlgebra

omit [CharZero k] in
/-- Every point has a chart with `d` coordinates. -/
theorem exists_coordinateChart_of_relativeDimension {U : X.left.Opens} {x : X.left} (hx : x ∈ U) :
    ∃ V : X.left.Opens, V ≤ U ∧ x ∈ V ∧ IsAffineOpen V ∧
      Nonempty (CoordinateSystem k Γ(X.left, V) (Fin d)) := by
  obtain ⟨m, V, hVU, hxV, hV, hc⟩ := exists_coordinateChart (X := X) hx
  obtain rfl : m = d := dimensionLocus_unique (hVU hxV).2
    ((dimensionLocus_eq_top_of_smoothOfRelativeDimension (X := X) d).ge (Opens.mem_top x))
  exact ⟨V, hVU.trans inf_le_left, hxV, hV, hc⟩

/-- A scheme smooth of relative dimension `d` over a field has dimension at most `d`. -/
theorem topologicalKrullDim_le_of_smoothOfRelativeDimension :
    topologicalKrullDim X.left ≤ d := by
  choose V _ hxV hV c using fun x : X.left =>
    exists_coordinateChart_of_relativeDimension X d (U := ⊤) (x := x) trivial
  refine topologicalKrullDim_le_of_isOpenEmbedding_cover (fun x => (hV x).fromSpec.base)
    (fun x => (hV x).fromSpec.isOpenEmbedding)
    (fun x => ⟨x, by rw [(hV x).range_fromSpec]; exact hxV x⟩) fun x => ?_
  have : Algebra.Smooth k Γ(X.left, V x) := smooth_sections (k := k) (hV x)
  exact (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans_le (c x).some.ringKrullDim_le

variable {X d}

/-- Forms of degree above the dimension vanish. -/
theorem relativeForm_eq_zero_of_lt {i : ℕ} (hi : d < i) {N : X.left.Modules} {W : X.left.Opens}
    (η : RelativeForm (𝟙 X) N i W) : η = 0 := by
  choose V hVW hxV hV c using fun x : W =>
    exists_coordinateChart_of_relativeDimension X d (U := W) x.2
  have h : ∀ x : W, RelativeForm.restrict (hVW x) η = 0 := fun x => by
    have : IsEmpty (Set.powersetCard (Fin d) i) :=
      ⟨fun s => (Nat.not_le.2 hi) (s.2.symm.le.trans
        ((Finset.card_le_univ s.1).trans (Fintype.card_fin d).le))⟩
    exact (RelativeForm.chartEquiv (hV x) (c x).some le_rfl).injective (Subsingleton.elim _ _)
  refine RelativeForm.ext fun D v => ?_
  refine TopCat.Sheaf.eq_of_locally_eq'
    (⟨N.val.presheaf, N.isSheaf⟩ : TopCat.Sheaf Ab.{u} X.left.toTopCat)
    (fun x : W => D.dom ⊓ V x) D.dom (fun x => homOfLE inf_le_left)
    (fun y hy => Opens.mem_iSup.2 ⟨⟨y, D.le hy⟩, hy, hxV _⟩) _ _ fun x => ?_
  have e := (η.res_eval D (.mk D.base (D.dom ⊓ V x) (inf_le_left.trans D.le)
    (inf_le_left.trans D.le_preimage)) le_rfl inf_le_left v).trans
      (congrArg (fun ω : RelativeForm (𝟙 X) N i (V x) =>
        ω.eval (.mk D.base (D.dom ⊓ V x) inf_le_right (inf_le_left.trans D.le_preimage))
          fun j => restrictVectorField le_rfl (v j)) (h x))
  exact e.trans (map_zero _).symm

end SatakeTheory.RankOne.ClassicalLanglands

end
