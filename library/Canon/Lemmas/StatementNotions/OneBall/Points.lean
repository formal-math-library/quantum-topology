/-
The free modules on the points of intervals.
-/
import Canon.Lemmas.StatementNotions.ChainPairing.DegreeZero
import Canon.Lemmas.StatementNotions.OneBall.Maps

/-!
# The free modules on the points of intervals

Homeomorphisms of the unit interval act on the free module on its points by maps that are not
homotopic.

## Main definitions

* `PLBlob.OneBall.points K`: the free modules on the points of intervals, in degree zero.

## Main results

* `PLBlob.OneBall.exists_isEmpty_homotopy_points`: a homeomorphism that acts by a map not homotopic
  to the identity.
-/

open CategoryTheory Set StatementNotions.ChainPairing

universe w

noncomputable section

namespace PLBlob.OneBall

variable (K : Type w) [CommRing K]

/-- The free module on the points of an interval, in degree zero. -/
def points : OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ :=
  { obj J := ModuleCat.of K (J.carrier →₀ K)
    map f := ModuleCat.ofHom (Finsupp.lmapDomain K K f.1)
    map_id _ := ModuleCat.hom_ext (Finsupp.lmapDomain_id K K)
    map_comp f g := ModuleCat.hom_ext (Finsupp.lmapDomain_comp K K f.1 g.1) } ⋙
  ChainComplex.single₀ _

/-- There is a homeomorphism of the unit interval whose action on its points is not homotopic to the
identity. -/
theorem exists_isEmpty_homotopy_points [Nontrivial K] :
    ∃ f : OneBall.unit ⟶ .unit, IsEmpty (Homotopy ((points K).map f) (𝟙 _)) := by
  obtain ⟨f, hf⟩ := OneBall.exists_map_half
  refine ⟨f, ⟨fun h => ?_⟩⟩
  have h0 := eq_of_homotopy (fun _ => HomologicalComplex.isZero_single_obj_X _ _ _ _) h
  let x : OneBall.unit.carrier := ⟨1 / 2, one_half_pos.le, one_half_lt_one.le⟩
  have h1 : Finsupp.lmapDomain K K f.1 (.single x 1) = .single x 1 :=
    congr((HomologicalComplex.Hom.f $h0 0).hom (Finsupp.single x (1 : K)))
  rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.single_left_inj one_ne_zero] at h1
  have := (hf x rfl).symm.trans (congrArg Subtype.val h1)
  norm_num [x] at this

end PLBlob.OneBall

end
