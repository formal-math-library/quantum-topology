/-
Compactness of the moduli space from limits of smooth curves.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.Topology
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Connected
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Criterion
import Canon.Lemmas.StableMappingClass.Moduli.Compact.PuncturedCover

/-!
# Compactness from limits of smooth curves

The space of stable curves is compact when it is regular, smooth curves are dense, every
ultrafilter of smooth curves has a nodal limit in the sense of almost conformal maps, such limits
can be made stable, and curves nearly within a stable curve converge to it.  Each ingredient is
a separate result; here they are put together.

## Main results

* `StableMappingClass.Moduli.exists_nhds_of_limit`: an ultrafilter of smooth curves converges.
* `StableMappingClass.Moduli.compactSpace_of_limits`: compactness.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ}

/-- An ultrafilter of smooth curves with a nodal limit converges in the moduli space, if nodal
limits can be made stable and curves nearly within a stable curve converge to it. -/
theorem exists_nhds_of_limit (l : Ultrafilter (StableNodalCurve g n))
    (hsmooth : ∀ᶠ D : StableNodalCurve g n in l, D.nodes = 0) (C : NodalCurve n)
    {z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ}
    (hz : IsCoordinateSystem (Sum.elim C.branch C.mark) z)
    (hgenus : (∑ᶠ K : ConnectedComponents C.carrier,
      Surface.genus {x // ConnectedComponents.mk x = K}) + C.nodes + 1 =
        g + Nat.card (ConnectedComponents C.carrier))
    (hlim : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ D : StableNodalCurve g n in l,
      ∃ h : C.carrier → D.carrier,
      IsNearlyWithinBy z r ε D h ∧
        ∀ s, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h ((z s).symm '' ring r (1 / 2)))
    (hstable : ∀ (C : NodalCurve n), ConnectedSpace C.Glued →
      (∑ᶠ K : ConnectedComponents C.carrier,
        Surface.genus {x // ConnectedComponents.mk x = K}) + C.nodes + 1 =
          g + Nat.card (ConnectedComponents C.carrier) →
      ∀ z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ,
        IsCoordinateSystem (Sum.elim C.branch C.mark) z →
      ∀ l : Filter (StableNodalCurve g n),
        (∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ D : StableNodalCurve g n in l,
          ∃ h : C.carrier → D.carrier, IsNearlyWithinBy z r ε D h ∧
            ∀ s, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h ((z s).symm '' ring r (1 / 2))) →
      ∃ (C' : StableNodalCurve g n)
        (z' : (Fin C'.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C'.carrier ℂ),
        IsCoordinateSystem (Sum.elim (toNodalCurve C').branch C'.mark) z' ∧
          ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ D in l, IsNearlyWithin z' r ε D)
    (hopen : ∀ (C : StableNodalCurve g n)
      (z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ),
      IsCoordinateSystem (Sum.elim (toNodalCurve C).branch C.mark) z →
      ∀ l : Filter (StableNodalCurve g n),
        (∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ D in l, IsNearlyWithin z r ε D) →
        Tendsto StableNodalCurve.Moduli.mk l (𝓝 (StableNodalCurve.Moduli.mk C))) :
    ∃ x, Tendsto StableNodalCurve.Moduli.mk (l : Filter (StableNodalCurve g n)) (𝓝 x) := by
  obtain ⟨D, hD, h, hh, -⟩ :=
    (hsmooth.and (hlim 1 (right_mem_Ioc.2 one_pos) 1 one_pos)).exists
  have := connectedSpace_glued_of_isNearlyWithin C hz le_rfl hD ⟨h, hh⟩
  obtain ⟨C', z', hz', hlim'⟩ := hstable C this hgenus z hz l hlim
  exact ⟨_, hopen C' z' hz' l hlim'⟩

/-- **Compactness.**  The space of stable curves is compact if it is regular, smooth curves are
dense, every ultrafilter of smooth curves has a nodal limit, nodal limits can be made stable,
and curves nearly within a stable curve converge to it. -/
theorem compactSpace_of_limits [RegularSpace (StableNodalCurve.Moduli g n)]
    (hdense : Dense {x | ∃ C : StableNodalCurve g n,
      C.nodes = 0 ∧ StableNodalCurve.Moduli.mk C = x})
    (hlimit : ∀ l : Ultrafilter (StableNodalCurve g n), (∀ᶠ D : StableNodalCurve g n in l,
      D.nodes = 0) →
      ∃ (C : NodalCurve n)
        (z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ),
        IsCoordinateSystem (Sum.elim C.branch C.mark) z ∧
        (∑ᶠ K : ConnectedComponents C.carrier,
          Surface.genus {x // ConnectedComponents.mk x = K}) + C.nodes + 1 =
            g + Nat.card (ConnectedComponents C.carrier) ∧
        ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ D : StableNodalCurve g n in l,
          ∃ h : C.carrier → D.carrier, IsNearlyWithinBy z r ε D h ∧
            ∀ s, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h ((z s).symm '' ring r (1 / 2)))
    (hstable : ∀ (C : NodalCurve n), ConnectedSpace C.Glued →
      (∑ᶠ K : ConnectedComponents C.carrier,
        Surface.genus {x // ConnectedComponents.mk x = K}) + C.nodes + 1 =
          g + Nat.card (ConnectedComponents C.carrier) →
      ∀ z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ,
        IsCoordinateSystem (Sum.elim C.branch C.mark) z →
      ∀ l : Filter (StableNodalCurve g n),
        (∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ D : StableNodalCurve g n in l,
          ∃ h : C.carrier → D.carrier, IsNearlyWithinBy z r ε D h ∧
            ∀ s, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) h ((z s).symm '' ring r (1 / 2))) →
      ∃ (C' : StableNodalCurve g n)
        (z' : (Fin C'.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C'.carrier ℂ),
        IsCoordinateSystem (Sum.elim (toNodalCurve C').branch C'.mark) z' ∧
          ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ D in l, IsNearlyWithin z' r ε D)
    (hopen : ∀ (C : StableNodalCurve g n)
      (z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ),
      IsCoordinateSystem (Sum.elim (toNodalCurve C).branch C.mark) z →
      ∀ l : Filter (StableNodalCurve g n),
        (∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ D in l, IsNearlyWithin z r ε D) →
        Tendsto StableNodalCurve.Moduli.mk l (𝓝 (StableNodalCurve.Moduli.mk C))) :
    CompactSpace (StableNodalCurve.Moduli g n) := by
  classical
  refine compactSpace_of_dense hdense fun V hV => ?_
  -- a smooth representative of each class that has one
  let rep : StableNodalCurve.Moduli g n → StableNodalCurve g n := fun x =>
    if h : ∃ C : StableNodalCurve g n, C.nodes = 0 ∧ StableNodalCurve.Moduli.mk C = x then
      h.choose else Quot.out x
  have hrep : ∀ x, StableNodalCurve.Moduli.mk (rep x) = x := fun x => by
    by_cases h : ∃ C : StableNodalCurve g n, C.nodes = 0 ∧ StableNodalCurve.Moduli.mk C = x
    · simp only [rep, dif_pos h]
      exact h.choose_spec.2
    · simp only [rep, dif_neg h]
      exact Quot.out_eq x
  have hsmooth : ∀ᶠ D : StableNodalCurve g n in V.map rep, D.nodes = 0 := by
    refine mem_map.2 (mem_of_superset hV fun x hx => ?_)
    simp only [mem_preimage, mem_ofPred_eq, rep, dif_pos hx.out]
    exact hx.out.choose_spec.1
  obtain ⟨C, z, hz, hgenus, hlim⟩ := hlimit (V.map rep) hsmooth
  obtain ⟨x, hx⟩ := exists_nhds_of_limit _ hsmooth C hz hgenus hlim hstable hopen
  refine ⟨x, le_trans (le_of_eq ?_) hx⟩
  rw [Ultrafilter.coe_map, Filter.map_map]
  exact (congrArg (fun f => Filter.map f (V : Filter _)) (funext hrep)).trans Filter.map_id |>.symm

end StableMappingClass.Moduli
