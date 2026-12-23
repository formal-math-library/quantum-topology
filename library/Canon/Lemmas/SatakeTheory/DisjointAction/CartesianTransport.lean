import Canon.Lemmas.InfinityCat.AdjunctionTransport
import Canon.Lemmas.InfinityCat.CartesianOfReflective
import Canon.Lemmas.InfinityCat.HoEquivalence

/-!
# CoCartesian edges along which transport is an equivalence are Cartesian

## Main result

* `SatakeTheory.isCartesianEdge_of_isEquivalence`
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat

namespace SatakeTheory

variable {X S : SSet.{u}} {p : X ⟶ S}

/-- **A coCartesian edge along which transport is an equivalence is Cartesian.** -/
theorem isCartesianEdge_of_isEquivalence [Quasicategory S] (hp : IsCoCartesianFibration p)
    {s t : S _⦋0⦌} {f : Edge s t} {T : (fibre p s : SSet.{u}) ⟶ fibre p t}
    (hT : IsAssociatedFunctor p f T) (h : IsEquivalence T) {ε : X _⦋1⦌}
    (hε : IsCoCartesianEdge p ε) (hεp : p.app _ ε = f.edge) : SSet.IsCartesianEdge p ε := by
  let C : SSet.QCat.{u} := ⟨_, h.1⟩
  let D : SSet.QCat.{u} := ⟨_, h.2.1⟩
  let T' : C ⟶ D := ObjectProperty.homMk T
  obtain ⟨R, ha, -⟩ := exists_adjoints_of_isEquivalence (Φ := T') h
  obtain ⟨a⟩ := (Adjunction.nonempty_iff_bicategory T' R).2 ha
  have hF : (HoCat.functor T').IsEquivalence := isEquivalence_hoFunctor_map h
  have := a.homotopyCategoryAdjunction.isEquivalence_right_of_isEquivalence_left
  have hs : X.δ 1 ε ∈ (fibre p s).obj _ := (vertex_mem_fibre_iff _ _ _).2
    ((δ_naturality_apply p 1 ε).trans ((congrArg (S.δ 1) hεp).trans f.src_eq))
  exact isCartesianEdge_of_isCoCartesianEdge_of_iso hp f h.1 h.2.1 hT a hεp hε
    (a := ⟨_, hs⟩) rfl ((asIso a.homotopyCategoryAdjunction.unit).app _)

end SatakeTheory
