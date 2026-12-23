/-
The end of a manifold off a closed subset, with a map to the circle that is constant along it.
-/
import Canon.Lemmas.Covering.CircleMapDegree
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Lemmas.TopologicalFour.SolvableAlgebraic.InteriorEnd
import Mathlib.Topology.TietzeExtension

/-!
# The end and a map to the circle off a closed subset

Let `P` be a compact manifold with boundary `V`, and `S` a closed subset off the boundary.  A map of
`V` to the circle whose degree extends to the complement of `S` extends over the interior of `P`
off `S`, and on a collar it can be taken to be constant along the lines of the collar.

## Main results

* `MixedLemmas.HalfSolvable.exists_end_circleMap_compl`
-/

open AlgebraicTopology SingularHomology Set Topology TopManifold
open scoped unitInterval

noncomputable section

namespace MixedLemmas.HalfSolvable

/-- **The end and the circle map off a closed subset.**  The interior of `P` has an end modelled on
the boundary and off `S`, and a map `p` of the boundary to the circle, whose degree is that of `δ`,
extends off `S` by a map of degree `δ` that is constant along the end. -/
theorem exists_end_circleMap_compl {n : ℕ} [NeZero n] {V P : Type} [TopologicalSpace V]
    [TopologicalSpace P] [CompactSpace P] [PathConnectedSpace V] [LocallyPathConnectedSpace V]
    (hP : IsTopologicalManifold n P) {i : C(V, P)} (hi : IsEmbedding i)
    (hir : range i = boundary n P) {S : Set P} (hS : IsClosed S) (hSb : Disjoint S (boundary n P))
    [PathConnectedSpace ↥Sᶜ] (p : C(V, Circle)) {δ : integralH1 ↥Sᶜ →+ ℤ} {iS : C(V, ↥Sᶜ)}
    (hiS : ∀ v, (iS v : P) = i v)
    (hδ : ∀ c, δ (integralH1.map iS c) =
      Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ) (integralH1.map p c))
    {j : C(↥(boundary n P ∪ S)ᶜ, ↥(manifoldInterior n P))} (hj : ∀ x, (j x : P) = x)
    {j' : C(↥(boundary n P ∪ S)ᶜ, ↥Sᶜ)} (hj' : ∀ x, (j' x : P) = x) :
    ∃ (β : C(ℝ × V, ↥(boundary n P ∪ S)ᶜ)) (f : C(↥(boundary n P ∪ S)ᶜ, Circle)),
      IsOpenEmbedding (j ∘ β) ∧ (∀ a : ℝ, IsClosed (j ∘ β '' (Iic a ×ˢ univ))) ∧
      (∀ a : ℝ, IsCompact (j ∘ β '' (Iio a ×ˢ univ))ᶜ) ∧ (∀ s v, f (β (s, v)) = p v) ∧
      ∀ c, Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ) (integralH1.map f c) =
        δ (integralH1.map j' c) := by
  have := hP.t2Space
  have := hP.secondCountableTopology
  have hSm : IsTopologicalManifold n ↥Sᶜ := hP.of_isOpen hS.isOpen_compl
  have := hSm.locallyPathConnectedSpace
  have : LocallyCompactSpace ↥Sᶜ := hS.isOpen_compl.locallyCompactSpace
  obtain ⟨F, hF⟩ := Bruschlinsky.exists_circleHomologyOneEquiv_map_eq
    hSm.semilocallySimplyConnected δ
  -- the logarithm on the boundary, extended
  obtain ⟨g, hg⟩ : Bruschlinsky.IsNull (F.comp iS / p) :=
    Bruschlinsky.isNull_div_of_map_eq (LinearMap.ext fun c =>
      (Hurewicz.circleHomologyOneEquiv (coeffEquiv.{0} ℤ)).injective (by
        rw [integralH1.map_comp_apply, hF, hδ]))
  have hib : IsClosed (range i) := hir ▸
    isClosed_boundary_of_forall_exists_chart fun x => hP.exists_halfSpace_chart x
  have hiSc : IsClosedEmbedding iS := by
    refine ⟨IsEmbedding.of_comp iS.continuous continuous_subtype_val ?_, ?_⟩
    · rw [show Subtype.val ∘ iS = i from funext hiS]
      exact hi
    · have h : range iS = Subtype.val ⁻¹' range i := by
        ext x
        exact ⟨fun ⟨v, hv⟩ => ⟨v, (hiS v).symm.trans (congrArg _ hv)⟩,
          fun ⟨v, hv⟩ => ⟨v, Subtype.ext ((hiS v).trans hv)⟩⟩
      rw [h]
      exact hib.preimage continuous_subtype_val
  obtain ⟨g', rfl⟩ := ContinuousMap.exists_extension hiSc g
  -- the end, with the map onto the boundary
  obtain ⟨β, r, C, hβ, hβc, hβk, hr, -, -, hCS, -, hβC, R, hR0, hR1, hRS⟩ :=
    TopologicalFour.SolvableAlgebraic.exists_interiorEnd hP i hi hir hS.isCompact hSb
  let β' : C(ℝ × V, ↥(boundary n P ∪ S)ᶜ) :=
    ⟨fun q => ⟨β q, fun h => h.elim (β q).2 fun h => disjoint_left.1 hCS (hβC q) h⟩, by fun_prop⟩
  have hjβ : j ∘ β' = β := funext fun q => Subtype.ext (hj _)
  let R' : C(↥(boundary n P ∪ S)ᶜ × I, ↥Sᶜ) :=
    ⟨fun q => ⟨R (q.1, q.2), fun h => q.1.2 (Or.inr (hRS _ _ h))⟩, by fun_prop⟩
  let r' : C(↥(boundary n P ∪ S)ᶜ, ↥Sᶜ) := ⟨fun x => R' (x, 0), by fun_prop⟩
  have hrj : r'.Homotopic j' := ⟨⟨⟨fun q => R' (q.2, q.1), by fun_prop⟩, fun x => rfl, fun x =>
    Subtype.ext ((hR1 _).trans (hj' x).symm)⟩⟩
  have hr' : ∀ s v, r' (β' (s, v)) = iS v := fun s v =>
    Subtype.ext (((hR0 _).trans (hr (s, v))).trans (hiS v).symm)
  refine ⟨β', (F / Circle.exp.comp g').comp r', hjβ ▸ hβ, fun a => hjβ ▸ hβc a,
    fun a => hjβ ▸ hβk a, fun s v => ?_, fun c => ?_⟩
  · show F (r' (β' (s, v))) / Circle.exp (g' (r' (β' (s, v)))) = p v
    rw [hr', div_eq_iff_eq_mul]
    exact (div_eq_iff_eq_mul.1 (hg v)).trans (mul_comm _ _)
  · have hh : (F / Circle.exp.comp g').Homotopic F :=
      ⟨⟨⟨fun q => F q.2 / Circle.exp ((1 - (q.1 : ℝ)) * g' q.2), by fun_prop⟩,
        fun x => by simp, fun x => by simp⟩⟩
    rw [integralH1.map_comp_apply, integralH1.map_eq_of_homotopic hh,
      integralH1.map_eq_of_homotopic hrj, hF]

end MixedLemmas.HalfSolvable
