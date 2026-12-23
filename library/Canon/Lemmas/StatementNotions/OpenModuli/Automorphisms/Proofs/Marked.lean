/-
Complex structures modulo isotopy on a surface with ends.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.StatementNotions.OpenModuli.Automorphisms.Proofs.Isotopic
import Canon.Lemmas.StatementNotions.OpenModuli.Automorphisms.Proofs.IsotopyExtensions
import Canon.Lemmas.StatementNotions.OpenModuli.MarkedStructures

/-!
# Complex structures modulo isotopy on a surface with ends

On a surface with ends at its boundary, the complex structures that are fixed on the ends, modulo
diffeomorphisms isotopic to the identity relative to the ends, are a trivially fibrant simplicial
set.

## Main results

* `StatementNotions.OpenModuli.IsEnds.trivialFibrations_markedStructures`.
-/

open Set Function Topology Manifold TopologicalSpace Metric Filter
open CategoryTheory CartesianMonoidalCategory
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

variable {S : Type} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {ι : Type} {o : Manifold.Orientation (𝓡∂ 2) S}
  {e : ι → EuclideanHalfSpace 2 → S} {r R : ℝ}

omit [T2Space S] in
/-- The parts of the ends near infinity are open. -/
theorem IsEnds.isOpen (h : IsEnds R o e) (hr : r ≤ R) :
    IsOpen (⋃ i, e i '' {z | 1 < ‖z.1‖ ∧ ‖z.1‖ < r}) := by
  refine isOpen_iUnion fun i => isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [← (h.isLocalDiffeomorphAt i z hz.1 (hz.2.trans_le hr)).map_nhds_eq']
  exact image_mem_map (((isOpen_lt continuous_const continuous_subtype_val.norm).inter
    (isOpen_lt continuous_subtype_val.norm continuous_const)).mem_nhds hz)

/-- Automorphisms isotopic to the identity relative to the ends are the identity. The set `D` is a
union of components where the isotopies do not move. -/
theorem IsEnds.eq_one_of_mem_isotopyGroup (h : IsEnds R o e) (hr : 1 < r) (hr' : r < R)
    (hb : ∀ x : S, (connectedComponent x ∩ (𝓡∂ 2).boundary S).Nonempty) {D : Set S}
    (hD : IsClopen D)
    (hx : ∀ x ∉ D, (∃ i z, 1 < ‖z.1‖ ∧ ‖z.1‖ < r ∧ e i z ∈ connectedComponent x) ∨
      IsEmpty (connectedComponent x ≃ₜ closedBall (0 : ℂ) 1) ∧
        IsEmpty (connectedComponent x ≃ₜ Circle × I))
    {J : ∀ x : S, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
    (hJ : IsComplexFamily (n := 0) fun _ => J) {φ : Equiv.Perm S}
    (hφ : φ ∈ isotopyGroup (𝓡∂ 2) ((⋃ i, e i '' {z | 1 < ‖z.1‖ ∧ ‖z.1‖ < r}) ∪ D))
    (hφJ : ∀ x v, mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x (J x v) = J (φ x) (mfderiv (𝓡∂ 2) (𝓡∂ 2) φ x v)) :
    φ = 1 := by
  have b : ExtendedSimplex 0 := ⟨fun _ => 1, by simp⟩
  refine StatementNotions.OpenModuli.eq_one_of_mem_isotopyGroup o hb ((h.isOpen hr'.le).union hD.2)
    (fun x => ?_) (hJ.comp_self b)
    (hJ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id) (f := fun x => (b, x))) hφ hφJ
  by_cases hxD : x ∈ D
  · exact .inl ⟨x, mem_connectedComponent, .inr hxD⟩
  by_cases he : ∃ i z, 1 < ‖z.1‖ ∧ ‖z.1‖ < r ∧ e i z ∈ connectedComponent x
  · obtain ⟨i, z, h1, h2, h3⟩ := he
    exact .inl ⟨_, h3, .inl (mem_iUnion.2 ⟨i, z, ⟨h1, h2⟩, rfl⟩)⟩
  · refine .inr ⟨(h.isCompact r hr hr').of_isClosed_subset isClosed_connectedComponent
      fun y hy hy' => he ?_, (hx x hxD).resolve_left he⟩
    obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hy'
    exact ⟨i, z, hz.1, hz.2, hy⟩

/-- **Complex structures modulo isotopy** on a surface with ends are trivially fibrant. The set `D`
is a union of components where the structure does not matter. -/
theorem IsEnds.trivialFibrations_markedStructures [Finite ι] (h : IsEnds R o e) (hr : 1 < r)
    (hr' : r < R) (hb : ∀ x : S, (connectedComponent x ∩ (𝓡∂ 2).boundary S).Nonempty) {D : Set S}
    (hD : IsClopen D) (heD : ∀ i z, 1 < ‖z.1‖ → ‖z.1‖ ≤ r → e i z ∉ D)
    (hx : ∀ x ∉ D, (∃ i z, 1 < ‖z.1‖ ∧ ‖z.1‖ < r ∧ e i z ∈ connectedComponent x) ∨
      IsEmpty (connectedComponent x ≃ₜ closedBall (0 : ℂ) 1) ∧
        IsEmpty (connectedComponent x ≃ₜ Circle × I))
    {J₀ : ∀ x : S, TangentSpace (𝓡∂ 2) x →L[ℝ] TangentSpace (𝓡∂ 2) x}
    (hJ₀ : IsComplexFamily (n := 0) fun _ => J₀) :
    SSet.trivialFibrations (toUnit (markedStructures J₀
      ((⋃ i, e i '' {z | 1 < ‖z.1‖ ∧ ‖z.1‖ < r}) ∪ D))) :=
  trivialFibrations_toUnit_markedStructures hJ₀ ((h.isOpen hr'.le).union hD.2)
    (fun _ hφ _ hJ hφJ => h.eq_one_of_mem_isotopyGroup hr hr' hb hD hx hJ.isComplexFamily hφ hφJ)
    (trivialFibrations_toUnit_isotopyClass (hasExtensions_of_isEnds h hr hr' hb hD heD hx))

end StatementNotions.OpenModuli
