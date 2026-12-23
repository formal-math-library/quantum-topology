/-
Formal suspensions of wedges of Moore spaces have no nonzero second Steenrod square.
-/
import Canon.Lemmas.Topology.CWComplex.WellPointed
import Canon.Lemmas.Topology.MooreSpaceSquare
import Canon.Lemmas.Topology.StableSteenrodInvariance
import Canon.Lemmas.Topology.WedgeWellPointed

/-!
# The second Steenrod square obstructs being a wedge of Moore spectra

Moore spaces are well-pointed at all their points, as CW complexes are, and the square `Sq²` of
a Moore space relative to a point is zero.  So a wedge of Moore spaces is well-pointed and its
`Sq²` is zero: it is zero on every summand and the restrictions to the summands detect classes.
By stable homotopy invariance a formal suspension of a well-pointed space with a nonzero `Sq²`
is not stably equivalent to a formal suspension of a wedge of Moore spaces.

## Main results

* `Topology.IsMooreSpace.isWellPointed`.
* `Topology.FormalSuspension.sq_two_eq_zero_of_stablyEquivalent_mooreWedge`.
-/

open CategoryTheory Limits AlgebraicTopology

namespace Topology

/-- A pointed Moore space is well-pointed, whatever the base point. -/
theorem IsMooreSpace.isWellPointed {G : Type*} [AddCommGroup G] {n : ℕ} {X : PointedTopCat.{0}}
    (h : IsMooreSpace G n X.right) : X.IsWellPointed := by
  obtain ⟨-, hT2, ⟨hcw⟩, -⟩ := h
  exact ⟨isClosed_singleton, CWComplex.exists_deformation_to_point X.pt⟩

variable {ι : Type} {M : ι → PointedTopCat.{0}}

/-- The square `Sq²` of a wedge of Moore spaces relative to its base point is zero. -/
theorem steenrodSq_two_iWedge_eq_zero
    (hM : ∀ a, ∃ (G : Type) (_ : AddCommGroup G) (n : ℕ), IsMooreSpace G n (M a).right)
    {l m : ℕ} (hlm : l + 2 = m)
    (c : relativeCohomology (ZMod 2) (PointedTopCat.iWedge M).right (ZMod 2)
      {(PointedTopCat.iWedge M).pt} l) :
    steenrodSq 2 {(PointedTopCat.iWedge M).pt} hlm c = 0 := by
  refine PointedTopCat.eq_zero_of_forall_pointedMap_ι_eq_zero (ZMod 2) (ZMod 2)
    (fun a => ?_) fun a => ?_
  · obtain ⟨G, _, n, hn⟩ := hM a
    exact hn.isWellPointed
  · obtain ⟨G, _, n, hn⟩ := hM a
    rw [relativeCohomology.pointedMap, map_steenrodSq, hn.steenrodSq_two_eq_zero,
      LinearMap.zero_apply]

namespace FormalSuspension

/-- If the Steenrod square `Sqᵏ` of a pointed space vanishes on all its classes, so do the
squares `Sqᵏ` of its formal suspensions. -/
theorem sq_eq_zero_of_forall_steenrodSq (k : ℕ) {E : FormalSuspension.{0}}
    (h : ∀ {l m : ℕ} (hlm : l + k = m) (c : relativeCohomology (ZMod 2) E.space.right (ZMod 2)
      {E.space.pt} l), steenrodSq k {E.space.pt} hlm c = 0) (i : ℤ) : sq k E i = 0 := by
  refine LinearMap.ext fun c => funext fun m => ?_
  by_cases hm : k ≤ m.1
  · rw [sq_apply_of_eq k E i c m (Nat.sub_add_cancel hm), h]
    rfl
  · rw [sq_apply_of_lt k E i c m (by omega)]
    rfl

/-- **`Sq²` vanishes on wedges of Moore spectra.**  If a formal suspension of a well-pointed
space is stably homotopy equivalent to a formal suspension of a wedge of Moore spaces, its
second Steenrod squares are zero. -/
theorem sq_two_eq_zero_of_stablyEquivalent_mooreWedge {E : FormalSuspension.{0}}
    (hE : E.space.IsWellPointed) {c : Cofan M} (hc : IsColimit c) {d : ℤ}
    (hM : ∀ a, ∃ (G : Type) (_ : AddCommGroup G) (n : ℕ), IsMooreSpace G n (M a).right)
    (h : E.StablyEquivalent ⟨c.pt, d⟩) (i : ℤ) : sq 2 E i = 0 := by
  have hwp : (PointedTopCat.iWedge M).IsWellPointed :=
    PointedTopCat.IsWellPointed.iWedge fun a => by
      obtain ⟨G, _, n, hn⟩ := hM a
      exact hn.isWellPointed
  let φ := hc.coconePointUniqueUpToIso (PointedTopCat.iWedgeIsColimit M)
  let e : c.pt.right ≃ₜ (PointedTopCat.iWedge M).right :=
    TopCat.homeoOfIso ((Under.forget _).mapIso φ)
  have he : e c.pt.pt = (PointedTopCat.iWedge M).pt :=
    ConcreteCategory.congr_hom (Under.w φ.hom) PUnit.unit
  have hcont : ∀ {Z : PointedTopCat.{0}} (g : C(Z.right, Z.right)), (∀ z, g z = z) →
      ContinuousMap.BasedHomotopic g (ContinuousMap.id _) Z.pt Z.pt := fun g hg =>
    ContinuousMap.homotopicOfPairs_of_map ⟨fun p => p.2, continuous_snd⟩
      (fun x => (hg x).symm) (fun _ => rfl) fun _ _ hx => hx
  have he' : e.symm (PointedTopCat.iWedge M).pt = c.pt.pt := by rw [← he, e.symm_apply_apply]
  let g : ContinuousMap.BasedHomotopyEquiv c.pt.pt (PointedTopCat.iWedge M).pt :=
    ⟨⟨⟨e, e.continuous⟩, he⟩, ⟨⟨e.symm, e.symm.continuous⟩, he'⟩,
      hcont _ e.symm_apply_apply, hcont _ e.apply_symm_apply⟩
  have heq : E.StablyEquivalent ⟨PointedTopCat.iWedge M, d⟩ :=
    h.trans (stablyEquivalent_of_basedHomotopyEquiv (E := ⟨c.pt, d⟩)
      (F := ⟨PointedTopCat.iWedge M, d⟩) rfl ⟨g⟩)
  obtain ⟨f, hf⟩ := StablyEquivalent.exists_linearEquiv_sq hE hwp heq
  refine LinearMap.ext fun x => (f (i + (2 : ℕ))).injective ?_
  have hz : sq 2 (⟨PointedTopCat.iWedge M, d⟩ : FormalSuspension.{0}) i = 0 := by
    refine sq_eq_zero_of_forall_steenrodSq 2 (E := ⟨PointedTopCat.iWedge M, d⟩) ?_ i
    intro l m hlm y
    exact steenrodSq_two_iWedge_eq_zero (M := M) hM hlm y
  refine (hf 2 i x).trans ?_
  rw [hz, LinearMap.zero_apply]
  exact (map_zero _).symm

end FormalSuspension

end Topology
