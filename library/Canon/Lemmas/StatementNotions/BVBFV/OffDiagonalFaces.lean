/-
The hidden faces see the propagator off the diagonal only.
-/
import Canon.Lemmas.StatementNotions.BVBFV.LocalisedLimit
import Canon.Lemmas.StatementNotions.BVBFV.SmoothHiddenFaces

/-!
# The hidden faces see the propagator off the diagonal only

The points of a collapse in the interior are distinct at small positive scales, so the contributions
of the hidden faces depend on the propagator at pairs of distinct points only.

## Main results

* `StatementNotions.BVBFV.hiddenFacesVanish_congr_offDiagonal`
-/

open Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology
open BVBFV QuantisationTheory.BVBFV QuantisationTheory.BVBFV.Union

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

variable {n j : ℕ} {P : PolarisedManifold n} {ι : Type} {V : Interaction n P.M ι}
  {G : GaugeData n P.M P.N}

/-- The points of a collapse in the interior are distinct at small scales. -/
theorem eventually_injective_interiorPoints {p : P.M} (hp : (𝓡∂ (n + 1)).IsInteriorPoint p) {ε : ℝ}
    {u : ConfigurationVector n j 1} (hu : u ∈ interiorDomain ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Injective (interiorPoints p ε t (0, u)) := by
  have h : ∀ v w, ∀ᶠ t in 𝓝[>] (0 : ℝ), v ≠ w →
      interiorPoints p ε t (0, u) v ≠ interiorPoints p ε t (0, u) w := fun v w => by
    by_cases hvw : v = w
    · exact Eventually.of_forall fun _ h => absurd hvw h
    · exact (eventually_interiorPoints_ne hp (hu.ne hvw)).mono fun _ h _ => h
  filter_upwards [eventually_all.2 fun v => eventually_all.2 (h v)] with t ht v w hvw
  exact of_not_not fun h => ht v w h hvw

section Factors

variable {τ : Fin (j + 2) → V.Monomial}
  {Q : HalfEdge V G τ ([] : List (G.variables ι).Point) →
    Option (HalfEdge V G τ ([] : List (G.variables ι).Point))}
  {η : P.PairForm n} (hη : ∀ z : P.M × P.M, z.1 ≠ z.2 → η z = G.eta z)
  (χ : (r : G.Res) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (G.deg r)]→L[ℝ] ℝ)
  (χ' : (r : G.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - G.deg r)]→L[ℝ] ℝ)

include hη in
/-- The internal factors at distinct points. -/
theorem internalFactors_congr_offDiagonal (hQ : IsJoining V G τ [] Q) {x : Fin (j + 2) → P.M}
    (hx : Injective x) :
    internalFactors V (G.withForms η χ χ') τ [] Q x (fun b => b.elim0) =
      internalFactors V G τ [] Q x fun b => b.elim0 := by
  refine congrArg₂ (· ++ ·) rfl (List.filterMap_congr (l := insertionList V G τ [])
    fun (h : HalfEdge V G τ []) _ => ?_)
  rw [field_withForms η χ χ' h]
  rcases hh : Q h with _ | h' <;> rcases h.field with i | i
  · rfl
  · rfl
  swap
  · rfl
  rcases h with g | g
  swap
  · exact g.1.elim0
  rcases h' with g' | g'
  swap
  · exact g'.1.elim0
  have e := hη (x g.1, x g'.1) fun he => (hQ _ _ hh).2.2 g g' rfl rfl (hx he)
  let L : Fin (j + 2) → ConfigurationVector n (j + 2)
      (boundaryCount G ([] : List (G.variables ι).Point)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    fun a => (ContinuousLinearMap.proj a).comp (ContinuousLinearMap.fst ℝ _ _)
  exact congrArg (fun f : (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
    [⋀^Fin n]→L[ℝ] ℝ => some ((⟨n, f.compContinuousLinearMap ((L g.1).prod (L g'.1))⟩, none) :
      Factor n (j + 2) (boundaryCount G ([] : List (G.variables ι).Point))
        ([] : List (G.variables ι).Point).length)) e

include hη in
/-- The fibre integral of a joining. -/
theorem hiddenFaceIntegral_congr_offDiagonal (hQ : IsJoining V G τ [] Q) {p : P.M}
    (hp : (𝓡∂ (n + 1)).IsInteriorPoint p) {q : ℕ} (v : Fin q → EuclideanSpace ℝ (Fin (n + 1))) :
    hiddenFaceIntegral V (G.withForms η χ χ') τ Q p v = hiddenFaceIntegral V G τ Q p v := by
  have h : ∀ ε : ℝ, ∫ u in interiorDomain ε, limUnder (𝓝[>] 0) (fun t =>
      hiddenFaceIntegrand V (G.withForms η χ χ') τ Q p ε v t u) = ∫ u in interiorDomain ε,
        limUnder (𝓝[>] 0) fun t => hiddenFaceIntegrand V G τ Q p ε v t u := fun ε =>
    setIntegral_congr_fun (isOpen_interiorSliceDomain ε).measurableSet fun u hu => by
      refine congrArg lim (Filter.map_congr ?_)
      filter_upwards [eventually_injective_interiorPoints hp hu] with t ht
      exact congrArg (fun fs : List (Factor n (j + 2)
          (boundaryCount G ([] : List (G.variables ι).Point))
          ([] : List (G.variables ι).Point).length) => wedgeValue (fs.map fun f =>
            (⟨f.1.1, f.1.2.compContinuousLinearMap (interiorPointsDeriv p ε t u)⟩ :
              HomForm (InteriorSpace n j)))
          (Fin.append (fun i => ((v i, 0) : InteriorSpace n j)) fun i => (0, interiorFrame n j i)))
        (internalFactors_congr_offDiagonal hη χ χ' hQ ht)
  exact congrArg₂ (· - ·) (h 1) (h (-1))

end Factors

/-- **The hidden faces see the propagator off the diagonal only.** -/
theorem hiddenFacesVanish_congr_offDiagonal [Fintype ι] [DecidableEq ι] {η : P.PairForm n}
    (hη : ∀ z : P.M × P.M, z.1 ≠ z.2 → η z = G.eta z)
    (χ : (r : G.Res) → (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (G.deg r)]→L[ℝ] ℝ)
    (χ' : (r : G.Res) → (x : P.M) →
      TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - G.deg r)]→L[ℝ] ℝ)
    (h : HiddenFacesVanish V G) : HiddenFacesVanish V (G.withForms η χ χ') := by
  classical
  intro j w p hp q v
  refine Eq.trans (Finset.sum_congr rfl fun τ _ => ?_) (h j w p hp q v)
  let E : (HalfEdge V (G.withForms η χ χ') τ [] → Option (HalfEdge V (G.withForms η χ χ') τ [])) ≃
      (HalfEdge V G τ [] → Option (HalfEdge V G τ [])) :=
    ⟨fun Q => Q, fun Q => Q, fun _ => rfl, fun _ => rfl⟩
  refine Finset.sum_equiv E (fun Q => ?_) fun Q hQ => ?_
  · rw [Finset.mem_filter, Finset.mem_filter]
    exact and_congr (iff_of_true (Finset.mem_univ _) (Finset.mem_univ _))
      (and_congr (isJoining_withForms η χ χ' Q) Iff.rfl)
  have hQ' : IsJoining V G τ [] (E Q) :=
    (isJoining_withForms η χ χ' Q).1 (Finset.mem_filter.1 hQ).2.1
  let E' : ({h : HalfEdge V (G.withForms η χ χ') τ [] // Q h = none} → Fin w.length) ≃
      ({h : HalfEdge V G τ [] // E Q h = none} → Fin w.length) :=
    ⟨fun Q => Q, fun Q => Q, fun _ => rfl, fun _ => rfl⟩
  refine Fintype.sum_equiv E' _ _ fun σ => ?_
  refine if_congr (and_congr Iff.rfl (forall_congr' fun h => Eq.congr rfl
    (field_withForms η χ χ' h.1))) ?_ rfl
  have hkey : ∀ key : HalfEdge V G τ [] → ℕ,
      actionOrder V (G.withForms η χ χ') τ [] (collapsedRank V (G.withForms η χ χ') τ [] Q key) =
        actionOrder V G τ [] (collapsedRank V G τ [] (E Q) key) := fun key =>
    (actionOrder_withForms η χ χ' _).trans (congrArg (actionOrder V G τ [])
      (funext fun h => collapsedRank_withForms η χ χ' Q key h))
  exact congrArg₂ (fun (L : List (ℤ × ℕ)) (I : ℝ) =>
    hbarMonomial (((-1) ^ (n + 1) * Complex.I) ^ internalEdgeCount V G τ [] (E Q) *
      (((sortingSign L : ℤˣ) : ℤ) : ℂ) * (I : ℂ)) (internalEdgeCount V G τ [] (E Q))) (hkey _)
    (hiddenFaceIntegral_congr_offDiagonal hη χ χ' hQ' hp v)

end StatementNotions.BVBFV
