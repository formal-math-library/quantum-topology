import Canon.Lemmas.Links3.Proofs.SimplicialComplex.WeakRealisation
import Canon.Published3.SimplicialComplex.CharacteristicMap

/-!
# Closed simplices and finite subcomplexes in a realisation

A proof on Artin groups maps the closed simplices and the polyhedra of finite subcomplexes into the
realisation of a complex with the weak topology. On the official realisation these are the
characteristic maps and the inclusion of the realisation of a subcomplex.

## Main results

* `Published3.Links.ClosedSimplices.homeomorph_simplexMap`
* `Published3.Links.ClosedSimplices.homeomorph_realizationInclusion`
-/

open GarsideBaxter.Polyhedron Published3.Links.WeakRealisation

namespace Published3.Links.ClosedSimplices

variable {V : Type*} {L K : AbstractSimplicialComplex V}

open Classical in
/-- The weights of total one on the vertices of a simplex are the points of the standard simplex on
these vertices. -/
noncomputable def simplexEquiv (σ : Finset V) : simplex σ ≃ stdSimplex ℝ σ where
  toFun z := ⟨fun v => z.1 v, fun v => z.2.1 v, (Finset.sum_coe_sort σ _).trans z.2.2.2⟩
  invFun x := ⟨fun v => if h : v ∈ σ then x.1 ⟨v, h⟩ else 0, fun v => by
    dsimp only
    split_ifs
    exacts [x.2.1 _, le_rfl], fun v hv => dif_neg hv, by
      rw [← Finset.sum_coe_sort]
      simpa using x.2.2⟩
  left_inv z := Subtype.ext (funext fun v => by
    by_cases h : v ∈ σ
    · exact dif_pos h
    · exact (dif_neg h).trans (z.2.2.1 v h).symm)
  right_inv x := Subtype.ext (funext fun v => dif_pos v.2)

/-- **Closed simplices.** The map of the closed simplex of a face into the realisation is its
characteristic map. -/
theorem homeomorph_simplexMap (σ : K.faces) (z : simplex σ.1) :
    homeomorph K (simplexMap K σ (simplexEquiv σ.1 z)) = ofSimplex σ.2 z :=
  ofSum_restrict K σ.2 z

/-- **Subcomplexes.** The map of the polyhedron of a finite subcomplex into the realisation is the
inclusion of the realisation of the subcomplex. -/
theorem homeomorph_realizationInclusion (h : L ≤ K) (hL : L.faces.Finite) (x : L.realization) :
    homeomorph K (realizationInclusion h x) =
      ofCarrier hL h ⟨(homeomorph L x).weight, (homeomorph L x).mem⟩ := by
  induction x using Quot.ind
  rfl

/-- A finite subcomplex `S` that need not contain all vertices lies in a subcomplex `L` that does,
and the inclusion of the realisation of `L` is the map of the polyhedron of `S` on that part. -/
theorem homeomorph_realizationInclusion_symm {S : PreAbstractSimplicialComplex V}
    (hS : S.faces.Finite) (hSL : S ≤ L.toPreAbstractSimplicialComplex) (h : L ≤ K)
    (z : carrier S) :
    homeomorph K (realizationInclusion h ((homeomorph L).symm (ofCarrier hS hSL z))) =
      ofCarrier hS (hSL.trans h) z := by
  have hw : ∀ x : L.realization,
      (homeomorph K (realizationInclusion h x)).weight = (homeomorph L x).weight := fun x => by
    induction x using Quot.ind
    rfl
  exact Realization.ext ((hw _).trans (congrArg _ ((homeomorph L).apply_symm_apply _)))

end Published3.Links.ClosedSimplices
