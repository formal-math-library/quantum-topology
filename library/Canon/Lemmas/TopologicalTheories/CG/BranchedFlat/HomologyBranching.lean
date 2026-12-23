/-
Loops that carry the homology move points to their translates.
-/
import Canon.Lemmas.CassonGordon.SliceCover.HomologyLoop
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.MonodromyCyclic

/-!
# Subspaces that carry the first homology

In a connected covering with a transitive deck transformation, a path connected space mapped to
the base onto the first homology has over it a point joined to its translate.

## Main results

* `FarTopology.CG.exists_joinedIn_of_surjective_homology`.
-/

open Set Topology CategoryTheory AlgebraicTopology CassonGordon

noncomputable section

namespace FarTopology.CG

/-- **Loops that carry the homology.** -/
theorem exists_joinedIn_of_surjective_homology {B W E : Type} [TopologicalSpace B]
    [TopologicalSpace W] [PathConnectedSpace W] [TopologicalSpace E] [PathConnectedSpace E]
    {p : E → B} (hp : IsCoveringMap p) (hsurj : Function.Surjective p) {T : E ≃ₜ E}
    (hT : ∀ a, p (T a) = p a) (htrans : ∀ a b, p a = p b → ∃ k : ℤ, (T ^ k) a = b) (g : C(W, B))
    (hg : Function.Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).map (TopCat.ofHom g)).hom) :
    ∃ a, JoinedIn (p ⁻¹' range g) a (T a) := by
  have : PathConnectedSpace B := hsurj.pathConnectedSpace hp.continuous
  obtain ⟨w₀⟩ := (inferInstance : Nonempty W)
  obtain ⟨a, ha⟩ := hsurj (g w₀)
  let e₀ : p ⁻¹' {g w₀} := ⟨a, ha⟩
  -- the monodromy is commutative
  let φ := hp.monodromyPerm (g w₀)
  let instC : CommGroup ↥φ.range := monodromyCommGroup hp hT htrans (g w₀)
  -- a loop moving `a` to its translate, pushed into `W`
  let γ₀ : Path a (T a) := PathConnectedSpace.somePath a (T a)
  let ω : Path (g w₀) (g w₀) := (γ₀.map hp.continuous).cast ha.symm ((hT a).trans ha).symm
  have hω : (φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ω)) e₀ : E) = T a :=
    (hp.monodromy_mk_eq_of_lift ω e₀ γ₀.continuous (fun _ => rfl) γ₀.source).trans γ₀.target
  obtain ⟨c, hc⟩ := hg (intLoopClass (g w₀)
    (Additive.ofMul (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ω))))
  obtain ⟨d, rfl⟩ := intLoopClass_surjective w₀ c
  rw [Hurewicz.loopClass_map] at hc
  induction d using Additive.rec with | ofMul d => ?_
  induction d using Path.Homotopic.Quotient.ind with | mk d => ?_
  have heq := congrArg (fun σ : ↥φ.range => ((σ : Equiv.Perm (p ⁻¹' {g w₀})) e₀ : E))
    (monoidHom_apply_eq_of_loopClass_eq φ.rangeRestrict hc)
  have h0 : ((d.map g.continuous : Path _ _) : C(unitInterval, B)) 0 = p a := by
    simpa using ha.symm
  refine ⟨a, ⟨⟨hp.liftPath _ a h0, hp.liftPath_zero _ _ _, heq.trans hω⟩, fun t => ?_⟩⟩
  exact ⟨d t, (congrFun (hp.liftPath_lifts _ a h0) t).symm⟩

end FarTopology.CG
