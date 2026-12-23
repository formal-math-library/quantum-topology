import Canon.Other.Proofs.Lemmas.Manifold.Punctured.Connected
import Canon.Other.Proofs.Skein.Curves
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Curves separate planar surfaces

A surface with an open embedding into the two-sphere that omits finitely many points is
disconnected by each of its simple closed curves.

## Main results

* `not_isConnected_compl_range_of_planar`: an embedded circle separates such a surface;
* `SimpleClosedCurve.not_isConnected_compl_range_of_planar`: so does a simple closed curve.
-/

noncomputable section

open Set Function Real
open scoped Topology Manifold ContDiff

namespace Canon

/-- An embedded circle disconnects a space embedded in the two-sphere with finitely many points
left out. -/
theorem not_isConnected_compl_range_of_planar {X : Type*} [TopologicalSpace X]
    {e : X → UnitSphere 2} (he : Topology.IsEmbedding e) (hfin : (range e)ᶜ.Finite)
    {f : Circle → X} (hf : Continuous f) (hi : Injective f) : ¬ IsConnected (range f)ᶜ := by
  intro h
  obtain ⟨x, hx⟩ := h.nonempty
  have hn : e x ∉ range (e ∘ f) := fun ⟨z, hz⟩ => hx ⟨z, he.injective hz⟩
  refine not_isPreconnected_compl_circle_sphere (he.continuous.comp hf) (he.injective.comp hi) hn ?_
  have himg : e '' (range f)ᶜ = (range (e ∘ f))ᶜ \ (range e)ᶜ := by
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨fun ⟨z, hz⟩ => ha ⟨z, he.injective hz⟩, fun h => h ⟨a, rfl⟩⟩
    · rintro ⟨h1, h2⟩
      obtain ⟨a, rfl⟩ := not_not.1 h2
      exact ⟨a, fun ⟨z, hz⟩ => h1 ⟨z, congrArg e hz⟩, rfl⟩
  refine (h.isPreconnected.image e he.continuous.continuousOn).subset_closure
    (himg ▸ sdiff_subset) ?_
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace (UnitSphere 2) := isConnected_iff_connectedSpace.1
    (isConnected_sphere (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num)
      0 zero_le_one)
  have : Nontrivial (UnitSphere 2) := ⟨⟨e (f 1), e x, fun h => hn ⟨1, h⟩⟩⟩
  rw [himg]
  exact (Dense.sdiff_finite dense_univ hfin).open_subset_closure_inter
    (isCompact_range (he.continuous.comp hf)).isClosed.isOpen_compl |>.trans
      (closure_mono fun y hy => ⟨hy.1, hy.2.2⟩)

namespace SimpleClosedCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- A simple closed curve is the image of an embedded circle. -/
theorem exists_circleMap (γ : SimpleClosedCurve I F) :
    ∃ f : Circle → F, Continuous f ∧ Injective f ∧ Set.range f = γ.range := by
  let h := AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))
  refine ⟨γ.periodic.lift ∘ h.symm, ?_, ?_, ?_⟩
  · have hc : Continuous (γ.periodic.lift : AddCircle (1 : ℝ) → F) :=
      continuous_coinduced_dom.2 γ.contMDiff_toFun.continuous
    exact hc.comp h.symm.continuous
  · refine Injective.comp (fun a b hab => ?_) h.symm.injective
    induction a using QuotientAddGroup.induction_on with
    | _ s =>
      induction b using QuotientAddGroup.induction_on with
      | _ t =>
        obtain ⟨n, hn⟩ := γ.injective_mod s t hab
        exact QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨n, by simp [hn]⟩)
  · rw [Set.range_comp, h.symm.surjective.range_eq, image_univ]
    refine Subset.antisymm ?_ fun _ ⟨t, ht⟩ => ⟨(t : AddCircle (1 : ℝ)), ht⟩
    rintro _ ⟨a, rfl⟩
    induction a using QuotientAddGroup.induction_on with
    | _ s => exact ⟨s, rfl⟩

/-- A simple closed curve separates a surface embedded in the two-sphere with finitely many
points left out. -/
theorem not_isConnected_compl_range_of_planar (γ : SimpleClosedCurve I F)
    {e : F → UnitSphere 2} (he : Topology.IsEmbedding e) (hfin : (Set.range e)ᶜ.Finite) :
    ¬ IsConnected γ.rangeᶜ := by
  obtain ⟨f, hf, hi, hr⟩ := γ.exists_circleMap
  rw [← hr]
  exact Canon.not_isConnected_compl_range_of_planar he hfin hf hi

end SimpleClosedCurve

end Canon
