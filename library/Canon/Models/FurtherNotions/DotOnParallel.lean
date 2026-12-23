/-
A bare annulus born along a component, with a dot on an old parallel.
-/
import Canon.Lemmas.FloerLinks.CabledHomology.ColouringAnnuli
import Canon.Models.StatementNotions.Shapes.AnnulusDots

/-!
# A dot on an old parallel

An annulus is born along a component of a cable.  Instead of the annulus, one of the old parallels
may carry the dot.  In a colouring of this surface the dot has the colour of that parallel.

## Main results

* `Supplements.exists_dotOnParallel`: the surface and its colourings.
* `Supplements.exists_maps`: a surface with a labelled ball acts by maps of every bidegree.
-/

open scoped Manifold DirectSum
open Lasagna Lasagna.Shape Metric Set StatementNotions FloerLinks.ColouringTheory

namespace Supplements

/-- **A bare annulus with a dot on an old parallel**: in every colouring the dot has the colour of
the parallel. -/
theorem exists_dotOnParallel {m : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} (T : Knot.Tube L)
    {k : (Fin m → ℕ) × (Fin m → ℕ)} (i : Fin m) (a : Strand k) :
    ∃ E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => cable T k)
        (cable T (addPair k i)),
      (E.ball none).toFun '' flatDisc ⊆ sheet T (fun (a : Strand k) _ => a.point) a ∧
        ∀ {C : Type} (f : LocallyConstant E.surface.carrier C), inp E none f =
          LocallyConstant.const _ (colours T (out E f) (Strand.old i a)) := by
  obtain ⟨D, hb, hS⟩ := exists_roundLayer T k i
  have hc := hS.carrier_eq.trans (carrier_roundShape T k i)
  obtain ⟨hAc, -, hdisj⟩ := bornAnnulus_spec T k i
  obtain ⟨hA, hmem⟩ := isPreconnected_sheet T a
  have hp := hmem 0 (3 / 4) ⟨by norm_num, by norm_num⟩
  have hn : ‖(3 / 4 : ℝ) • (T a.1 (0, a.point) : EuclideanSpace ℝ (Fin 4))‖ = 3 / 4 := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (by norm_num)]
  -- the rest of the surface is closed
  have hrest : IsClosed (bornAnnulus T k i ∪
      ⋃ b : {b : Strand k // b ≠ a}, sheet T (fun (a : Strand k) _ => a.point) b) :=
    hAc.union (isClosed_iUnion_of_finite fun b => isClosed_sheet T continuous_const)
  obtain ⟨E, hE, hO, -, -⟩ := D.exists_isDottedOn (hc.superset (.inl ⟨a, hp⟩))
    (fun h => by
      rw [D.boundary_eq'] at h
      rcases h with ⟨p, -, e⟩ | h
      · rw [← e, show ‖Ball.standard.sphereMap p‖ = 1 from norm_eq_of_mem_sphere p] at hn
        norm_num at hn
      · obtain ⟨⟨⟩, p, -, e⟩ := mem_iUnion.1 h
        rw [← e, show (D.ball ()).sphereMap p = _ from hb p (sphere_subset_closedBall p.2),
          norm_smul, norm_eq_of_mem_sphere] at hn
        norm_num at hn)
    hrest.isOpen_compl fun h => h.elim (Set.disjoint_left.1 (hdisj a) hp) fun h => by
      obtain ⟨b, h⟩ := mem_iUnion.1 h
      exact b.2 (sheet_unique T (fun a b _ _ hi he => Strand.point_injective hi he) h hp)
  have hS' : (E.ball none).toFun '' closedBall 0 1 ∩ D.surface.carrier ⊆
      sheet T (fun (a : Strand k) _ => a.point) a := fun x hx => by
    rcases hc.subset hx.2 with ⟨b, h⟩ | h
    · by_cases hba : b = a
      · exact hba ▸ h
      · exact absurd (Or.inr (mem_iUnion.2 ⟨⟨b, hba⟩, h⟩)) (hO hx.1)
    · exact absurd (Or.inl h) (hO hx.1)
  have hpre : IsPreconnected (Subtype.val ⁻¹' sheet T (fun (a : Strand k) _ => a.point) a :
      Set E.surface.carrier) := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_comm]
    exact isPreconnected_inter_carrier E none isPreconnected_roundUnknot.1
      isPreconnected_roundUnknot.2 hA (isClosed_sheet T continuous_const)
      (fun x hx => hc.superset (.inl ⟨a, hx⟩)) hS' hE.carrier
  refine ⟨E, fun x hx => hS' (hE.inter.superset hx), fun f => LocallyConstant.ext fun p =>
    f.isLocallyConstant.apply_eq_of_isPreconnected hpre (x := ⟨_, mapsTo_inp E none p.2⟩)
      (y := ⟨(strandCurve T (Strand.old i a) 0 : EuclideanSpace ℝ (Fin 4)),
        mapsTo_out E (strandCurve_mem T _ 0)⟩) ?_ ?_⟩
  · have h := (E.inter_image' none).superset ⟨p, p.2, rfl⟩
    exact hS' ⟨h.2, (hE.carrier.subset h.1).1⟩
  · have h := hmem ((Strand.old i a).direction * 0) 1 ⟨by norm_num, le_rfl⟩
    rwa [one_smul, ← Strand.point_old (i := i) a] at h

universe v w

attribute [local instance] optionOrder

/-- **A surface with a labelled ball acts by maps**, one for every bidegree. -/
theorem exists_maps {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N) {K K' : SphereLink}
    (E : Diagram (fun b : Option Unit => b.elim roundUnknot fun _ => K) K') {p : ℤ × ℤ}
    (x : A.space roundUnknot p) {s : ℤ × ℤ → ℤ × ℤ}
    (hs : ∀ d, (E.surface.degree N fun b : Option Unit => b.elim p fun _ => d) = s d) :
    ∃ φ : ∀ d, A.space K d →ₗ[R] A.space K' (s d), ∀ d (v : A.space K d),
      DirectSum.of (fun q => A.space K' q)
          (E.surface.degree N fun b : Option Unit => b.elim p fun _ => d)
          (A.evaluate E (fun b : Option Unit => b.elim p fun _ => d) fun b => match b with
            | none => x
            | some () => v) =
        DirectSum.of (fun q => A.space K' q) (s d) (φ d v) := by
  obtain rfl := funext hs
  refine ⟨fun d => (A.evaluate E fun b : Option Unit => b.elim p fun _ => d).toLinearMap
    (fun b => match b with
      | none => x
      | some () => 0) (some ()), fun d v => congrArg _ (congrArg (A.evaluate E _) ?_)⟩
  funext b
  rcases b with _ | _
  · exact Eq.symm (Function.update_of_ne (Option.some_ne_none ()).symm _ _)
  · exact Eq.symm (Function.update_self _ _ _)

end Supplements
