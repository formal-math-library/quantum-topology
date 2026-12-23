/-
The marked action of the mapping class group is onto the stabiliser of the surface relator.
-/
import Canon.Bridge.Proofs.Surface.StandardModelType
import Canon.Lemmas.FundamentalGroup.HandleUnion
import Canon.Lemmas.GroupTheory.SurfaceWordAutomorphisms
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.BoundaryMarking
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.CappedRealisation
import Canon.Lemmas.StableMappingClass.Bridge.Proofs.CappedSmoothing
import Canon.Lemmas.StableMappingClass.Closing.Proofs.RelatorCentraliser

/-!
# Realisation of the stabiliser of the surface relator

On a surface of genus `g` with one boundary circle every automorphism of the fundamental group at
a boundary point which fixes the class of the boundary circle is the action of a diffeomorphism
which is the identity near the boundary.  So in a marking the mapping class group acts through the
whole stabiliser of the surface relator.

Route: the automorphism is induced by a homeomorphism of the capped surface fixed on the disc;
smoothed, it acts as the automorphism followed by a conjugation fixing the boundary class, so by
a power of that class, and a boundary twist removes it.

## Main results

* `StableMappingClass.exists_zpow_circleLoop_of_range_subset`.
* `StableMappingClass.exists_nearFixing_boundaryAction_eq`.
* `StableMappingClass.exists_nearFixing_markedAction_eq`.
* `StableMappingClass.range_markedAction`.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff
open FundamentalGroup
open Surface (surfaceRelator)
open Surface.Johnson (wordStabilizer)

noncomputable section

namespace StableMappingClass

/-- A loop running in a simple closed curve is a power of it. -/
theorem exists_zpow_circleLoop_of_range_subset {X : Type*} [TopologicalSpace X] [T2Space X]
    {c : C(Circle, X)} (hc : Injective c) {x : X} (hx : c 1 = x) (q : Path x x)
    (hq : ∀ t, q t ∈ range c) :
    ∃ m : ℤ, fromPath (Path.Homotopic.Quotient.mk q) =
      fromPath (Path.Homotopic.Quotient.mk ((circleLoop c).cast hx.symm hx.symm)) ^ m := by
  subst hx
  let e : Circle ≃ₜ range c := (c.continuous.isClosedEmbedding hc).isEmbedding.toHomeomorph
  have he : ∀ y : range c, c (e.symm y) = y := fun y =>
    congrArg Subtype.val (e.apply_symm_apply y)
  let q' : Path (1 : Circle) 1 :=
    { toFun := fun t => e.symm ⟨q t, hq t⟩
      continuous_toFun := e.symm.continuous.comp (q.continuous.subtype_mk hq)
      source' := hc (by rw [he]; exact q.source)
      target' := hc (by rw [he]; exact q.target) }
  have hqq : fromPath (Path.Homotopic.Quotient.mk q) =
      FundamentalGroup.map c 1 (fromPath (Path.Homotopic.Quotient.mk q')) :=
    congrArg fromPath (congrArg Path.Homotopic.Quotient.mk
      (Path.ext (funext fun t => (he ⟨q t, hq t⟩).symm)))
  obtain ⟨m, hm⟩ := exists_eq_circleClass_zpow (fromPath (Path.Homotopic.Quotient.mk q'))
  exact ⟨m, hqq.trans ((congrArg (FundamentalGroup.map c 1) hm).trans (map_zpow _ _ m))⟩

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {g : ℕ} {o : Manifold.Orientation (𝓡∂ 2) S}

/-- An automorphism which fixes the class of the boundary circle of a capped surface is the action
of a diffeomorphism which is the identity near the boundary. -/
theorem exists_nearFixing_boundaryAction_eq [CompactSpace S] (hS : Surface.IsOfType S g 1 0)
    (hg : 1 ≤ g) (κ : QuantumRep.Capping S (Canon.HandlebodyProfile.Surface g) 1)
    (hκ : o.Preserves (QuantumRep.closedModelOrientation g) κ.map) (c : C(Circle, S))
    (hc : ∀ z, κ.map (c z) = κ.disc 0 (Surface.circlePlane z)) (hci : Injective c)
    (hcb : ∀ z, c z ∈ (𝓡∂ 2).boundary S) (α : MulAut (FundamentalGroup S (c 1)))
    (hα : α (circleClass c) = circleClass c) :
    ∃ f : nearFixing o,
      boundaryAction (o := o) (hcb 1) (QuotientGroup.mk ⟨f, nearFixing_le f.2⟩) = α := by
  have hT := isOfType_closedModel g
  have := hT.compactSpace
  have := hT.connectedSpace
  have := hT.t2Space
  obtain ⟨H, h, hx, hHd, hh, hhα⟩ := exists_homeomorph_capped_realisation hT κ c hc α hα
  obtain ⟨f, δ, hf⟩ := exists_nearFixing_mapOfEq_eq_conj κ hκ H hHd h hh (hcb 1) hx
  simp only [hhα] at hf
  -- the conjugation fixes the boundary class
  have hcomm : Commute δ (circleClass c) := by
    have h1 : boundaryAction (o := o) (hcb 1) (QuotientGroup.mk ⟨f, nearFixing_le f.2⟩)
        (circleClass c) = circleClass c :=
      boundaryAction_apply_fromPath (hcb 1) _ (γ := circleLoop c) fun t => hcb _
    rw [hf, hα] at h1
    exact mul_inv_eq_iff_eq_mul.1 h1
  obtain ⟨μ, hμ⟩ := exists_marking_circleClass hS c hci hcb
  have hcomm' := hcomm.map μ
  rw [hμ] at hcomm'
  obtain ⟨n, hn⟩ := Closing.exists_zpow_eq_of_commute_surfaceRelator (by omega) hcomm'
  have hδ : δ = circleClass c ^ n := μ.injective (by rw [map_zpow, hμ, hn])
  -- a twist removes it
  obtain ⟨τ, -, hτ⟩ := exists_boundaryTwist κ hκ c hc (hcb 1) (-n)
  refine ⟨τ * f, MulEquiv.ext fun a => ?_⟩
  have hmul : (QuotientGroup.mk ⟨(τ * f : nearFixing o), nearFixing_le (τ * f).2⟩ :
      Surface.Mod o (∅ : Set S)) =
      QuotientGroup.mk ⟨τ, nearFixing_le τ.2⟩ * QuotientGroup.mk ⟨f, nearFixing_le f.2⟩ := rfl
  rw [hmul, map_mul, MulAut.mul_apply, hτ, hf, hδ]
  group

/-- An element of the stabiliser of the relator is the marked action of a diffeomorphism which is
the identity near the boundary. -/
theorem exists_nearFixing_markedAction_eq (hS : Surface.IsOfType S g 1 0) (hg : 1 ≤ g) {x₀ : S}
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) (μ : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
    (c : C(Circle, S)) (hc : c 1 = x₀) (hci : Injective c)
    (hrange : range c = (𝓡∂ 2).boundary S) {ε : ℤˣ}
    (hμ : μ (fromPath (Path.Homotopic.Quotient.mk ((circleLoop c).cast hc.symm hc.symm))) =
      surfaceRelator g ^ (ε : ℤ))
    {α : MulAut (FreeGroup (Fin g ⊕ Fin g))} (hα : α ∈ wordStabilizer g) :
    ∃ f : nearFixing o,
      markedAction (o := o) hx₀ μ (QuotientGroup.mk ⟨f, nearFixing_le f.2⟩) = α := by
  have := hS.t2Space
  have := hS.compactSpace
  obtain ⟨κ, hκ, hκx⟩ := exists_basedCapping o hS hx₀
  obtain ⟨c', hci', hcr', hc'⟩ := exists_boundaryCircle κ
  have hcb' : ∀ z, c' z ∈ (𝓡∂ 2).boundary S := fun z => hcr' ▸ mem_range_self z
  obtain rfl : c' 1 = x₀ := κ.injective_map ((hc' 1).trans hκx)
  obtain ⟨m, hm⟩ := exists_zpow_circleLoop_of_range_subset hci hc (circleLoop c')
    fun t => hrange ▸ hcb' _
  have hαR : α (surfaceRelator g) = surfaceRelator g := MulAction.mem_stabilizer_iff.1 hα
  obtain ⟨f, hf⟩ := exists_nearFixing_boundaryAction_eq (o := o) hS hg κ hκ c' hc' hci' hcb'
    (MulAut.congr μ.symm α) (by
      change μ.symm (α (μ (circleClass c'))) = circleClass c'
      rw [μ.symm_apply_eq, show circleClass c' = _ from hm, map_zpow, hμ, map_zpow, map_zpow, hαR])
  refine ⟨f, MulEquiv.ext fun a => ?_⟩
  show μ (boundaryAction (o := o) hx₀ _ (μ.symm a)) = α a
  rw [hf]
  show μ (μ.symm (α (μ (μ.symm a)))) = α a
  rw [μ.apply_symm_apply, μ.apply_symm_apply]

/-- **The image of the marked action.**  In a marking which takes the boundary circle to the
relator or its inverse the mapping class group acts through the whole stabiliser of the
relator. -/
theorem range_markedAction (hS : Surface.IsOfType S g 1 0) (hg : 1 ≤ g) {x₀ : S}
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary S) (μ : FundamentalGroup S x₀ ≃* FreeGroup (Fin g ⊕ Fin g))
    (c : C(Circle, S)) (hc : c 1 = x₀) (hci : Injective c)
    (hrange : range c = (𝓡∂ 2).boundary S) {ε : ℤˣ}
    (hμ : μ (fromPath (Path.Homotopic.Quotient.mk ((circleLoop c).cast hc.symm hc.symm))) =
      surfaceRelator g ^ (ε : ℤ)) :
    (markedAction (o := o) hx₀ μ).range = wordStabilizer g := by
  refine le_antisymm ?_ fun α hα => ?_
  · rintro _ ⟨φ, rfl⟩
    have hfix := congrArg μ (boundaryAction_apply_fromPath (o := o) hx₀ φ
      (γ := (circleLoop c).cast hc.symm hc.symm) fun t => hrange.subset (mem_range_self _))
    have h : markedAction (o := o) hx₀ μ φ (surfaceRelator g ^ (ε : ℤ)) =
        surfaceRelator g ^ (ε : ℤ) := by
      rw [← hμ]
      show μ (boundaryAction (o := o) hx₀ φ (μ.symm (μ _))) = _
      rw [μ.symm_apply_apply]
      exact hfix
    rw [map_zpow] at h
    rw [MulAction.mem_stabilizer_iff, MulAut.smul_def]
    rcases Int.units_eq_one_or ε with rfl | rfl
    · simpa using h
    · simpa using h
  · obtain ⟨f, hf⟩ := exists_nearFixing_markedAction_eq (o := o) hS hg hx₀ μ c hc hci hrange hμ hα
    exact ⟨_, hf⟩

end StableMappingClass
