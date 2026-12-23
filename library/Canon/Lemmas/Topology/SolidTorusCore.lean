/-
Loops that run once round a solid torus.
-/
import Canon.Lemmas.Topology.AnnulusCore

/-!
# Loops that run once round a solid torus

A solid torus is the product of a contractible space, the disc, and the circle.  A loop in it runs
once round the circle, in one direction or the other, if some continuous map to the circle has
degree one along the loop.

## Main results

* `Circle.homotopic_core_or_of_degree_eq_one`: such a loop is homotopic to the core, run in one of
  the two directions.
-/

namespace Circle

/-- **A loop in a solid torus along which some map to the circle has degree one** is homotopic to
the core, run in one of the two directions. -/
theorem homotopic_core_or_of_degree_eq_one {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ContractibleSpace Y] (e : X ≃ₜ Y × Circle) (y : Y) {γ : C(Circle, X)} {u : C(X, Circle)}
    (h : degree (u.comp γ) = 1) :
    γ.Homotopic ⟨fun z => e.symm (y, z), by fun_prop⟩ ∨
      γ.Homotopic ⟨fun z => e.symm (y, z⁻¹), by fun_prop⟩ := by
  let p : C(X, Circle) := ⟨fun x => (e x).2, by fun_prop⟩
  let core : C(Circle, X) := ⟨fun z => e.symm (y, z), by fun_prop⟩
  have hcore : γ.Homotopic (core.comp (p.comp γ)) := by
    obtain ⟨y', hy'⟩ := id_nullhomotopic Y
    have hy : (ContinuousMap.id Y).Homotopic (.const Y y) :=
      hy'.trans ⟨(PathConnectedSpace.somePath y' y).toHomotopyConst⟩
    have := (ContinuousMap.Homotopic.refl (⟨e.symm, e.symm.continuous⟩ : C(Y × Circle, X))).comp
      ((hy.comp (.refl (⟨fun z => (e (γ z)).1, by fun_prop⟩ : C(Circle, Y)))).prodMk
        (.refl (p.comp γ)))
    refine (congrArg (fun f : C(Circle, X) => f.Homotopic (core.comp (p.comp γ))) ?_).mp this
    ext z
    exact e.symm_apply_apply (γ z)
  have hdeg : degree (u.comp core) * degree (p.comp γ) = 1 := by
    rw [← degree_comp, ← h]
    exact (degree_eq_of_homotopic ((ContinuousMap.Homotopic.refl u).comp hcore)).symm
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdeg with ⟨-, h1⟩ | ⟨-, h1⟩
  · exact .inl (hcore.trans ((ContinuousMap.Homotopic.refl core).comp
      (homotopic_of_degree_eq (h1.trans degree_id.symm))))
  · refine .inr (hcore.trans ?_)
    have := (ContinuousMap.Homotopic.refl core).comp
      (homotopic_of_degree_eq (h1.trans (degree_zpow (-1)).symm))
    simpa only [ContinuousMap.comp, core, Function.comp_def, ContinuousMap.coe_mk, zpow_neg_one]
      using this

end Circle
