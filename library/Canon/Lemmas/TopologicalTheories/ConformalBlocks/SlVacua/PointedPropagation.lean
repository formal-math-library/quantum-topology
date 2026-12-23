/-
Propagation of vacua on the pointed curves of a marked surface.
-/
import Canon.TopologicalTheories.ConformalBlocks.Vacua
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Components.Inserting

/-!
# Propagation of vacua on pointed curves

A pointed curve with more further points has the same vacua as one with fewer, by inserting
highest vectors at the new points; the surface may be disconnected, and may have components
without marked points, as each component keeps one of the points.

## Main results

* `FarTopology.ConformalBlocks.exists_vacua_equiv_isPropagation`: propagation is bijective.
* `FarTopology.ConformalBlocks.IsPropagation.eq_left`: the form for fewer points is determined.
* `FarTopology.ConformalBlocks.IsPropagation.eq_right`: so is the vacuum for more points.
-/

open Set Filter Function Topology
open scoped Manifold ContDiff TensorProduct

noncomputable section

attribute [local instance 1100] HahnSeries.instAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace FarTopology.ConformalBlocks

open BordismB CFT CFT.Propagation LieAlgebra QuantumGroup

variable {N : ℕ} (hN : 2 ≤ N) {K : ℕ}

/-- Forms at points of one pointed surface as forms at some of the points of another. -/
theorem exists_dualAnnihilator_equiv_of_holomorphic {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X] [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [RiemannSurface Y] {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (P : InsertionData X ι') (Q : InsertionData Y ι) (f : ι ↪ ι') (h : Y ≃ₜ X)
    (hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hpt : ∀ i, h (Q.point i) = P.point (f i))
    (hco : ∀ i, (fun y => P.coord (f i) (h y)) =ᶠ[𝓝 (Q.point i)] Q.coord i)
    (hcov : ∀ k, ∃ i, P.point (f i) ∈ connectedComponent (P.point k))
    (lab : ι' → Weight N K) (lab₀ : ι → Weight N K) (hlab : lab₀ = fun i => lab (f i))
    (h0 : ∀ k ∉ range f, (lab k).1 = 0) :
    ∃ e : (conformalRelations P fun k => slRep hN (lab k)).dualAnnihilator ≃ₗ[ℂ]
        (conformalRelations Q fun i => slRep hN (lab₀ i)).dualAnnihilator,
      ∀ ψ (u : ∀ i, slModule hN (lab₀ i)) (u' : ∀ k, slModule hN (lab k)),
        (∀ i, HEq (u' (f i)) (u i)) → (∀ k ∉ range f, u' k = slHighestVector hN (lab k)) →
          (e ψ).1 (PiTensorProduct.tprod ℂ u) = ψ.1 (PiTensorProduct.tprod ℂ u') := by
  subst hlab
  obtain ⟨e, he⟩ := exists_dualAnnihilator_equiv_insert hN P f lab h0 hcov
  have hrel : conformalRelations (pullPoints P f) (fun i => slRep hN (lab (f i))) =
      conformalRelations Q fun i => slRep hN (lab (f i)) := by
    rw [conformalRelations_eq_tupleRelations, conformalRelations_eq_tupleRelations,
      expansions_eq_of_holomorphic (pullPoints P f) Q h hd hpt hco]
  rw [← hrel]
  exact ⟨e, fun ψ u u' hu hnew => he ψ u u' (fun i => eq_of_heq (hu i)) hnew⟩

variable {S : MarkedSurface} {m m' : ℕ} {j : Fin m ↪ Fin m'} {l : S.points → Weight N K}

/-- **Propagation of vacua.**  For an extension of pointed curves, inserting highest vectors at
the new points identifies the vacua with more points with those with fewer. -/
theorem exists_vacua_equiv_isPropagation {c : PointedCurve S m} {c' : PointedCurve S m'}
    (h : IsExtension j c c') :
    ∃ e : vacua hN c' l ≃ₗ[ℂ] vacua hN c l,
      ∀ Φ', IsPropagation hN j l (e Φ').1 Φ'.1 := by
  unfold vacua
  let := Classical.decEq (PointIndex S m)
  let := Classical.decEq (PointIndex S m')
  let hX : c.complexStructure.Curve ≃ₜ c'.complexStructure.Curve := Homeomorph.refl
      S.surface.carrier
  let f : PointIndex S m ↪ PointIndex S m' :=
    (Embedding.refl S.points).sumMap j
  have hcov : ∀ k, ∃ i, c'.insertion.point (f i) ∈ connectedComponent (c'.insertion.point k) := by
    intro k
    obtain ⟨i, hi⟩ := c.exists_point_mem (c'.insertion.point k)
    refine ⟨i, ?_⟩
    have hi' : c'.insertion.point (f i) = c.insertion.point i := (h.2 i).1
    rw [hi']
    exact hi
  have h0 : ∀ k ∉ range f, (pointWeight hN l k).1 = 0 := by
    rintro (p | k) hk
    · exact absurd ⟨Sum.inl p, rfl⟩ hk
    · rfl
  obtain ⟨e, he⟩ := exists_dualAnnihilator_equiv_of_holomorphic hN c'.insertion c.insertion f hX h.1
    (fun i => (h.2 i).1.symm) (fun i => (h.2 i).2) hcov (pointWeight hN l) (pointWeight hN l)
    (funext fun i => by cases i <;> rfl) h0
  refine ⟨e, fun Φ' u u' hp hj hnew => (he Φ' u u' ?_ ?_).symm⟩
  · rintro (p | k)
    · exact heq_of_eq (hp p)
    · exact heq_of_eq (hj k)
  · rintro (p | k) hk
    · exact absurd ⟨Sum.inl p, rfl⟩ hk
    · exact hnew k fun ⟨i, hi⟩ => hk ⟨Sum.inr i, congrArg Sum.inr hi⟩

variable {hN}

/-- The form for fewer points is determined by that for more. -/
theorem IsPropagation.eq_left {Φ₁ Φ₂ : Module.Dual ℂ (StateSpace hN l m)}
    {Φ' : Module.Dual ℂ (StateSpace hN l m')} (h₁ : IsPropagation hN j l Φ₁ Φ')
    (h₂ : IsPropagation hN j l Φ₂ Φ') : Φ₁ = Φ₂ := by
  classical
  refine PiTensorProduct.ext <| MultilinearMap.ext fun u => ?_
  let u' : ∀ i : PointIndex S m', slModule hN (pointWeight hN l i)
    | .inl p => u (.inl p)
    | .inr k => if hk : ∃ i, j i = k then u (.inr hk.choose) else slHighestVector hN (zeroWeight hN)
  have hj : ∀ k, u' (.inr (j k)) = u (.inr k) := fun k => by
    have hk : ∃ i, j i = j k := ⟨k, rfl⟩
    refine (dif_pos hk).trans ?_
    rw [j.injective hk.choose_spec]
  have hnew : ∀ k ∉ range j, u' (.inr k) = slHighestVector hN (zeroWeight hN) :=
    fun k hk => dif_neg hk
  exact (h₁ u u' (fun _ => rfl) hj hnew).symm.trans (h₂ u u' (fun _ => rfl) hj hnew)

/-- A vacuum for more points is determined by the form for fewer. -/
theorem IsPropagation.eq_right {c : PointedCurve S m} {c' : PointedCurve S m'}
    (h : IsExtension j c c') {Φ : Module.Dual ℂ (StateSpace hN l m)}
    {Φ₁ Φ₂ : Module.Dual ℂ (StateSpace hN l m')} (hΦ₁ : Φ₁ ∈ vacua hN c' l)
    (hΦ₂ : Φ₂ ∈ vacua hN c' l) (h₁ : IsPropagation hN j l Φ Φ₁)
    (h₂ : IsPropagation hN j l Φ Φ₂) : Φ₁ = Φ₂ := by
  obtain ⟨e, he⟩ := exists_vacua_equiv_isPropagation hN h (l := l)
  have h' : e ⟨Φ₁, hΦ₁⟩ = e ⟨Φ₂, hΦ₂⟩ :=
    Subtype.ext (((he ⟨Φ₁, hΦ₁⟩).eq_left h₁).trans ((he ⟨Φ₂, hΦ₂⟩).eq_left h₂).symm)
  exact congrArg Subtype.val (e.injective h')

end FarTopology.ConformalBlocks

end
