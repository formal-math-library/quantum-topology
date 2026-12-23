/-
Link diagrams without crossings and smooth multicurves.
-/
import Canon.Lemmas.Surface.SmoothMulticurve
import Canon.Lemmas.SurfaceDiagram.Bracket
import Canon.Lemmas.SurfaceDiagram.SmoothDisc
import Canon.Lemmas.SurfaceDiagram.LocalModels
import Canon.Lemmas.Diagram.MarkedImage

/-!
# Link diagrams without crossings and smooth multicurves

The underlying subset of a link diagram without crossings on a surface is a disjoint union of
circles.  This file compares such diagrams with the smooth multicurves of the surface: a diagram
without crossings none of whose components is a trivial loop is a smooth multicurve, every smooth
multicurve is the underlying subset of such a diagram; two such diagrams are isotopic exactly
when their underlying subsets are smoothly isotopic (`Surface.isotopic_iff_smoothIsotopic`).  Here
a component is a trivial loop when it bounds a smooth disc or is not a smooth simple closed
curve.

As a consequence the module of link diagrams, in which the trivial loops are removed, has a basis
indexed by the isotopy classes of smooth multicurves.

## Main definitions

* `Skein.SurfaceDiagram.IsTrivialLoop`: the subset bounds a smooth disc or is not a smooth simple
  closed curve.

## Main results

* `Skein.SurfaceDiagram.isSmoothMulticurve_carrier`,
  `Skein.SurfaceDiagram.isMulticurveOf_of_isSmoothMulticurve`,
  `Skein.SurfaceDiagram.exists_carrier_eq_of_isSmoothMulticurve`: diagrams without crossings and
  without trivial loops are the smooth multicurves.
* `Skein.exists_basis_loopSkein_smoothMulticurveClass`: the basis of the module of link diagrams
  indexed by the isotopy classes of smooth multicurves.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein

open Surface

variable {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

namespace SurfaceDiagram

/-- The trivial loops of the module of link diagrams which computes the skein module of an
`I`-bundle: the subsets which bound a smooth disc, together with the subsets which are not smooth
simple closed curves.  A component of a link diagram is only a topological circle; with this
choice the diagrams without crossings and without trivial loops are the smooth multicurves. -/
def IsTrivialLoop (C : Set F) : Prop :=
  BoundsSmoothDisk C ∨ ¬ IsSmoothSimpleClosedCurve C

/-- The property that singles out the trivial loops is invariant under isotopy. -/
theorem isotopyInvariant_isTrivialLoop : IsotopyInvariant (F := F) IsTrivialLoop := by
  intro Φ h1 C
  have hφ : (timeMap Φ.toHomeomorph h1 1 : F → F) = timeDiffeo Φ h1 1 := rfl
  unfold IsTrivialLoop
  rw [hφ, boundsSmoothDisk_image_iff, isSmoothSimpleClosedCurve_image_iff]

/-- A link diagram without crossings none of whose components is a trivial loop is,
as a subset, a smooth multicurve. -/
theorem isSmoothMulticurve_carrier {D : SurfaceDiagram (∅ : Set F)}
    (hD : IsMulticurveOf IsTrivialLoop D) : IsSmoothMulticurve D.carrier := by
  classical
  have hfin := finite_components D.isCompact_carrier (exists_isCrossingAt_of_local_model D)
  set S : Set (Set F) := {C | ∃ p ∈ D.carrier, C = connectedComponentIn D.carrier p} with hS
  set f := hfin.toFinset.equivFin with hf
  have hmem : ∀ i, (f.symm i : Set F) ∈ S := fun i => hfin.mem_toFinset.1 (f.symm i).2
  refine ⟨hfin.toFinset.card, fun i => (f.symm i : Set F), fun i => ?_, ?_, ?_⟩
  · obtain ⟨p, hp, hpC⟩ := hmem i
    have h := hD.2 p hp
    rw [← hpC] at h
    exact ⟨not_not.1 fun h' => h (Or.inr h'), fun h' => h (Or.inl h')⟩
  · intro i j hij
    obtain ⟨p, hp, hpC⟩ := hmem i
    obtain ⟨q, hq, hqC⟩ := hmem j
    refine Set.disjoint_left.2 fun x hxi hxj => hij ?_
    have hxi' : x ∈ connectedComponentIn D.carrier p := hpC ▸ hxi
    have hxj' : x ∈ connectedComponentIn D.carrier q := hqC ▸ hxj
    have h1 : (f.symm i : Set F) = (f.symm j : Set F) := by
      rw [hpC, hqC, connectedComponentIn_eq hxi', connectedComponentIn_eq hxj']
    exact f.symm.injective (Subtype.ext h1)
  · apply Set.Subset.antisymm
    · intro x hx
      have hxS : connectedComponentIn D.carrier x ∈ S := ⟨x, hx, rfl⟩
      refine Set.mem_iUnion.2 ⟨f ⟨_, hfin.mem_toFinset.2 hxS⟩, ?_⟩
      rw [Equiv.symm_apply_apply]
      exact mem_connectedComponentIn hx
    · refine Set.iUnion_subset fun i => ?_
      obtain ⟨p, -, hpC⟩ := hmem i
      rw [hpC]
      exact connectedComponentIn_subset _ _

/-- A link diagram without crossings whose underlying subset is a smooth multicurve
has no trivial loops among its components. -/
theorem isMulticurveOf_of_isSmoothMulticurve {D : SurfaceDiagram (∅ : Set F)}
    (h0 : D.crossings = ∅) (hD : IsSmoothMulticurve D.carrier) :
    IsMulticurveOf IsTrivialLoop D := by
  classical
  obtain ⟨n, c, hc, hdis, hDc⟩ := hD
  refine ⟨h0, fun p hp => ?_⟩
  rw [hDc] at hp ⊢
  obtain ⟨i, hpi⟩ := Set.mem_iUnion.1 hp
  have hU : (⋃ j, c j) = c i ∪ ⋃ j ∈ ({i}ᶜ : Set (Fin n)), c j := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_compl_iff, Set.mem_singleton_iff,
      exists_prop]
    constructor
    · rintro ⟨j, hj⟩
      by_cases hji : j = i
      · exact Or.inl (hji ▸ hj)
      · exact Or.inr ⟨j, hji, hj⟩
    · rintro (h | ⟨j, -, hj⟩)
      exacts [⟨i, h⟩, ⟨j, hj⟩]
  have hcomp : connectedComponentIn (⋃ j, c j) p = c i := by
    rw [hU]
    refine connectedComponentIn_union_left (hc i).1.isPreconnected (hc i).1.isCompact.isClosed
      ?_ ?_ hpi
    · exact (Set.toFinite _).isClosed_biUnion fun j _ => (hc j).1.isCompact.isClosed
    · refine Set.disjoint_left.2 fun x hxi hx => ?_
      obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.1 hx
      exact Set.disjoint_left.1 (hdis (Ne.symm hj)) hxi hxj
  rw [hcomp]
  rintro (h | h)
  · exact (hc i).2 h
  · exact h (hc i).1

open Set in
/-- Every smooth multicurve is the underlying subset of a link diagram without crossings: its
components, parametrised over the circle `ℝ / 2π`, form a marked diagram without vertices. -/
theorem exists_carrier_eq_of_isSmoothMulticurve {C : Set F} (hC : IsSmoothMulticurve C) :
    ∃ D : SurfaceDiagram (∅ : Set F), D.carrier = C ∧ D.crossings = ∅ := by
  obtain ⟨n, c, hc, hdisj, rfl⟩ := hC
  choose γ hγsm hγper hγimm hγinj hγint hγrange using fun i => (hc i).1
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  -- two parameter points with the same image are the same point of the same circle
  have hkey : ∀ i j s t, γ i (s / (2 * Real.pi)) = γ j (t / (2 * Real.pi)) →
      Diagram.SameParam i j s t := by
    intro i j s t h
    have hij : i = j := by
      by_contra hne
      have h1 : γ i (s / (2 * Real.pi)) ∈ c i := by
        rw [← hγrange i]
        exact mem_range_self _
      have h2 : γ i (s / (2 * Real.pi)) ∈ c j := by
        rw [h, ← hγrange j]
        exact mem_range_self _
      exact Set.disjoint_left.1 (hdisj hne) h1 h2
    subst hij
    obtain ⟨k, hk⟩ := hγinj i _ _ h
    refine ⟨rfl, -k, ?_⟩
    push_cast
    field_simp at hk
    linarith
  let D : Diagram.MarkedDiagram (𝓡∂ 2) F n :=
    { toFun := fun i t => γ i (t / (2 * Real.pi))
      finrank_eq_two' := by simp
      contMDiff' := fun i =>
        (hγsm i).comp (contDiff_id.div_const (2 * Real.pi)).contMDiff
      periodic' := fun i t => by
        show γ i ((t + 2 * Real.pi) / (2 * Real.pi)) = γ i (t / (2 * Real.pi))
        rw [add_div, div_self hpi.ne', hγper]
      interior' := fun i t => hγint i _
      mfderiv_ne_zero' := fun i t h0 => by
        have hφ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t / (2 * Real.pi)) t
            ((2 * Real.pi)⁻¹ • ContinuousLinearMap.id ℝ ℝ) := by
          have h : HasFDerivAt (fun t : ℝ => t / (2 * Real.pi))
              ((2 * Real.pi)⁻¹ • ContinuousLinearMap.id ℝ ℝ) t := by
            have h' := ((2 * Real.pi)⁻¹ • ContinuousLinearMap.id ℝ ℝ).hasFDerivAt (x := t)
            have he : (fun t : ℝ => t / (2 * Real.pi)) =
                ⇑((2 * Real.pi)⁻¹ • ContinuousLinearMap.id ℝ ℝ) := by
              funext u
              simp only [FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_apply,
                id_eq, smul_eq_mul]
              rw [div_eq_inv_mul]
            rw [he]
            exact h'
          exact h.hasMFDerivAt
        have hγd : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ i) (t / (2 * Real.pi))
            (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ i) (t / (2 * Real.pi))) :=
          ((hγsm i).mdifferentiableAt (by simp)).hasMFDerivAt
        have hcomp := (hγd.comp t hφ).mfderiv
        have h1 := DFunLike.congr_fun (hcomp.symm.trans h0) (2 * Real.pi : ℝ)
        have h3 : ((2 * Real.pi)⁻¹ • ContinuousLinearMap.id ℝ ℝ) (2 * Real.pi : ℝ) = (1 : ℝ) := by
          simp only [FunLike.coe_smul, ContinuousLinearMap.coe_id', Pi.smul_apply,
            id_eq, smul_eq_mul]
          exact inv_mul_cancel₀ hpi.ne'
        have h2 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ i) (t / (2 * Real.pi)) (1 : ℝ) = 0 := by
          rw [← h3]
          exact h1
        exact one_ne_zero (α := ℝ) (hγimm i (t / (2 * Real.pi)) (h2.trans (map_zero _).symm))
      transversal' := fun i j s t h hne => absurd (hkey i j s t h) hne
      no_triple' := fun i j k s t u h _ => Or.inl (hkey i j s t h)
      IsAhead := fun _ _ => False
      isAhead_periodic' := fun _ _ => Iff.rfl
      isAhead_crossing' := fun _ _ h => h.elim }
  obtain ⟨S, hS1, hS2, -⟩ := D.exists_surfaceDiagram (∅ : Set F)
  refine ⟨S, ?_, ?_⟩
  · rw [hS1]
    refine iUnion_congr fun i => ?_
    rw [← hγrange i]
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t / (2 * Real.pi), rfl⟩
    · rintro ⟨t, rfl⟩
      refine ⟨t * (2 * Real.pi), ?_⟩
      show γ i (t * (2 * Real.pi) / (2 * Real.pi)) = γ i t
      rw [mul_div_cancel_right₀ _ hpi.ne']
  · rw [hS2]
    ext x
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨i, j, s, t, h1, h2, hne⟩
    exact hne (hkey i j s t (h1.trans h2.symm))

end SurfaceDiagram

open SurfaceDiagram

/-- **The multicurve basis of the diagram module.**  The isotopy classes of smooth
multicurves index a basis of the diagram module of the surface with the trivial loops
`IsTrivialLoop`; the basis vector of a class is the class of any diagram without crossings on a
multicurve of the class. -/
theorem exists_basis_loopSkein_smoothMulticurveClass (R : Type*) [CommRing R]
    (A : Rˣ) :
    ∃ b₀ : Module.Basis (SmoothMulticurveClass F) R (LoopSkein IsTrivialLoop R A (∅ : Set F)),
      ∀ (D : SurfaceDiagram (∅ : Set F)) (hC : IsSmoothMulticurve D.carrier), D.crossings = ∅ →
        b₀ (SmoothMulticurveClass.mk D.carrier hC) = LoopSkein.mk IsTrivialLoop R A D := by
  obtain ⟨b, hb⟩ := exists_basis_loopSkein (R := R) (A := A) (B := (∅ : Set F))
    (Set.empty_subset _) isotopyInvariant_isTrivialLoop
    (fun D hD => SmoothMulticurveClass.mk D.carrier (isSmoothMulticurve_carrier hD))
    (fun D D' hD hD' => by
      rw [isotopic_iff_smoothIsotopic hD.1 hD'.1]
      exact SmoothMulticurveClass.mk_eq_mk_iff _ _)
    (fun c => by
      obtain ⟨⟨C, hC⟩, rfl⟩ := Quot.exists_rep c
      obtain ⟨D, hDC, h0⟩ := exists_carrier_eq_of_isSmoothMulticurve hC
      subst hDC
      exact ⟨D, isMulticurveOf_of_isSmoothMulticurve h0 hC, rfl⟩)
  exact ⟨b, fun D hC h0 => hb D (isMulticurveOf_of_isSmoothMulticurve h0 hC)⟩

end Skein
