/-
Circles with marked points.
-/
import Canon.Bordism.Circle
import Canon.Lemmas.Bordism.Circles

/-!
# Circles with marked points

A closed oriented 1-manifold is a disjoint union of circles.  If every component has one marked
point, it is a union of round circles that are numbered by the marked points and start at them.
-/

open BordismB Function Set

namespace Supplements.Tubes

/-- The components of a disjoint union of circles are the circles. -/
theorem component_eq_iff {ι X : Type*} [TopologicalSpace ι] [DiscreteTopology ι]
    [TopologicalSpace X] (e : ι × Circle ≃ₜ X) {y y' : X} :
    ConnectedComponents.mk y = .mk y' ↔ (e.symm y).1 = (e.symm y').1 := by
  rw [ConnectedComponents.coe_eq_coe']
  constructor
  · intro h
    exact (isPreconnected_connectedComponent (x := y')).constant
      (f := fun x => (e.symm x).1) (continuous_fst.comp e.symm.continuous).continuousOn h
        mem_connectedComponent
  · intro h
    have hc : IsPreconnected (range fun z : Circle => e ((e.symm y').1, z)) :=
      isPreconnected_range (e.continuous.comp (continuous_const.prodMk continuous_id))
    refine hc.subset_connectedComponent ⟨(e.symm y').2, ?_⟩ ⟨(e.symm y).2, ?_⟩
    · simp
    · rw [← h]
      simp

/-- A closed oriented 1-manifold is a disjoint union of circles. -/
theorem exists_homeomorph_circles (N : ClosedOrientedManifold 1) :
    ∃ (κ : Type) (_ : TopologicalSpace κ) (_ : DiscreteTopology κ),
      Nonempty (κ × Circle ≃ₜ N.carrier) := by
  have : ConnectedSpace circle.carrier := inferInstanceAs (ConnectedSpace Circle)
  refine ClosedOrientedManifold.induction_on_circles
    (P := fun N => ∃ (κ : Type) (_ : TopologicalSpace κ) (_ : DiscreteTopology κ),
      Nonempty (κ × Circle ≃ₜ N.carrier)) circle
    (fun M N φ _ ⟨κ, hκ, hd, ⟨e⟩⟩ => ⟨κ, hκ, hd, ⟨e.trans φ.toHomeomorph⟩⟩)
    ⟨Empty, ⊥, ⟨rfl⟩, ⟨?_⟩⟩ (fun N ⟨κ, hκ, hd, ⟨e⟩⟩ => ⟨Unit ⊕ κ, inferInstance, inferInstance,
      ⟨Homeomorph.sumProdDistrib.trans ((Homeomorph.punitProd Circle).sumCongr e)⟩⟩) N
  have : IsEmpty (ClosedOrientedManifold.empty 1).carrier := inferInstance
  exact Homeomorph.empty

/-- A closed oriented 1-manifold with one marked point on every component is a disjoint union of
circles that start at the marked points. -/
theorem exists_circles {N : ClosedOrientedManifold 1} {ι : Type*} [TopologicalSpace ι]
    [DiscreteTopology ι] {p : ι → N.carrier}
    (hp : Bijective fun j => ConnectedComponents.mk (p j)) :
    ∃ e : ι × Circle ≃ₜ N.carrier, ∀ j, e (j, 1) = p j := by
  obtain ⟨κ, _, _, ⟨e⟩⟩ := exists_homeomorph_circles N
  have hσ : Bijective fun j => (e.symm (p j)).1 := by
    constructor
    · intro i j h
      exact hp.1 ((component_eq_iff e).2 h)
    · intro k
      obtain ⟨j, hj⟩ := hp.2 (.mk (e (k, 1)))
      refine ⟨j, ((component_eq_iff e).1 hj).trans ?_⟩
      simp
  let σ : ι ≃ₜ κ := (Equiv.ofBijective _ hσ).toHomeomorphOfDiscrete
  let u : ι → Circle := fun j => (e.symm (p j)).2
  have hu : Continuous u := continuous_of_discreteTopology
  let r : ι × Circle ≃ₜ κ × Circle :=
    { toFun := fun x => (σ x.1, x.2 * u x.1)
      invFun := fun x => (σ.symm x.1, x.2 * (u (σ.symm x.1))⁻¹)
      left_inv := fun x => by simp
      right_inv := fun x => by simp
      continuous_toFun := (σ.continuous.comp continuous_fst).prodMk
        (continuous_snd.mul (hu.comp continuous_fst))
      continuous_invFun := (σ.symm.continuous.comp continuous_fst).prodMk
        (continuous_snd.mul (hu.comp (σ.symm.continuous.comp continuous_fst)).inv) }
  refine ⟨r.trans e, fun j => ?_⟩
  show e ((e.symm (p j)).1, 1 * (e.symm (p j)).2) = p j
  rw [one_mul]
  exact e.apply_symm_apply _

end Supplements.Tubes
