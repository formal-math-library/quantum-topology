/-
Coverings of a space with irreducible universal covering are irreducible.
-/
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.Manifold3.EquivariantSphere.Descent

/-!
# Irreducibility of coverings from the universal covering

Let `p : E → M` be a covering by a simply connected space which is irreducible.  Every connected
covering `q : N → M` is covered by `E`, regularly as `E` is simply connected, so by descent it is
irreducible.  So irreducibility of all coverings of a manifold is the irreducibility of its
universal covering.

## Main results

* `Manifold3.exists_covering_over`: the lift `E → N` is a covering.
* `Manifold3.isIrreducible_covering_of_simplyConnected`
-/

open Topology

namespace Manifold3

variable {E M N E' : Type*} [TopologicalSpace E] [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace E'] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  [SimplyConnectedSpace E'] [LocallyPathConnectedSpace E']
  {p : E → M} {q : N → M} {r : E' → N}

/-- A simply connected covering space covers every covering space with a simply connected
covering of its own. -/
theorem exists_covering_over (hp : IsCoveringMap p) (hps : Function.Surjective p)
    (hq : IsCoveringMap q) (hr : IsCoveringMap r) (hrs : Function.Surjective r) :
    ∃ f : E → N, IsCoveringMap f ∧ Function.Surjective f ∧ q ∘ f = p := by
  obtain ⟨e₀'⟩ : Nonempty E' := inferInstance
  obtain ⟨e₀, he₀⟩ := hps (q (r e₀'))
  obtain ⟨f, ⟨hf0, hf⟩, -⟩ :=
    hq.existsUnique_continuousMap_lifts ⟨p, hp.continuous⟩ e₀ (r e₀') he₀.symm
  obtain ⟨g, ⟨hg0, hg⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨q ∘ r, hq.continuous.comp hr.continuous⟩ e₀' e₀ he₀
  obtain ⟨φ, ⟨hφ0, hφ⟩, -⟩ := hr.existsUnique_continuousMap_lifts f e₀ e₀' hf0.symm
  have hgp : ∀ e, p (g e) = q (r e) := congrFun hg
  have hφf : ∀ e, r (φ e) = f e := congrFun hφ
  have hfq : ∀ e, q (f e) = p e := congrFun hf
  have hgφ : ∀ e, g (φ e) = e := congrFun (hp.eq_of_comp_eq (g.continuous.comp φ.continuous)
    continuous_id (funext fun e => (hgp _).trans ((congrArg q (hφf e)).trans (hfq e))) e₀
    ((congrArg g hφ0).trans hg0))
  have hfg : ∀ e, f (g e) = r e := congrFun (hq.eq_of_comp_eq (f.continuous.comp g.continuous)
    hr.continuous (funext fun e => (hfq _).trans (hgp e)) e₀' ((congrArg f hg0).trans hf0))
  have hφg : ∀ e, φ (g e) = e := congrFun (hr.eq_of_comp_eq (φ.continuous.comp g.continuous)
    continuous_id (funext fun e => (hφf _).trans (hfg e)) e₀' ((congrArg φ hg0).trans hφ0))
  let h : E ≃ₜ E' :=
    { toFun := φ, invFun := g, left_inv := hgφ, right_inv := hφg,
      continuous_toFun := φ.continuous, continuous_invFun := g.continuous }
  have hfh : r ∘ h = f := funext hφf
  exact ⟨f, hfh ▸ hr.comp_homeomorph h, hfh ▸ hrs.comp h.surjective, hf⟩

/-- A Hausdorff covering space is irreducible as soon as the universal covering space is. -/
theorem isIrreducible_covering_of_simplyConnected [T2Space E] [T2Space N]
    (hp : IsCoveringMap p) (hps : Function.Surjective p) (hE : IsIrreducible E)
    (hq : IsCoveringMap q) (hr : IsCoveringMap r) (hrs : Function.Surjective r) :
    IsIrreducible N := by
  obtain ⟨f, hf, hfs, -⟩ := exists_covering_over hp hps hq hr hrs
  refine isIrreducible_of_regular_covering hf hfs (fun a b hab => ?_) hE
  exact hf.exists_homeomorph_of_simplyConnected hf a b hab

end Manifold3
