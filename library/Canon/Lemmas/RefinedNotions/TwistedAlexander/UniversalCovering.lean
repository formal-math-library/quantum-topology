/-
The action of the loops of a space on its universal coverings.
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Core
import Canon.Lemmas.Covering.SimplyConnectedCover
import Mathlib.Topology.Covering.Quotient

/-!
# The fundamental group acts on every universal covering

Let `p : E → N` be a covering map from a simply connected, locally path-connected space onto `N`.
The group of loops at `p e₀`, in which the product `γ δ` is `γ` followed by `δ`, acts on the left on
`E` by deck transformations, and `N` is the quotient.  Twisted homology and twisted Alexander
polynomials are defined with this action.

* `RefinedNotions.exists_mulAction_concat_of_isCoveringMap`: the action exists, and a loop `γ` carries
  `e₀` to the end point of the lift of `γ` from `e₀`.
-/

open Topology

namespace RefinedNotions

/-- **The loops act on every universal covering.**  Let `p : E → N` be a covering map from a simply
connected, locally path-connected space onto `N`.  The group of loops at `p e₀`, in which the
product `γ δ` is `γ` followed by `δ`, acts on the left on `E` by deck transformations, `N` is the
quotient of this action, and a loop `γ` carries `e₀` to the end point of the lift of `γ` from
`e₀`. -/
theorem exists_mulAction_concat_of_isCoveringMap {E N : Type*} [TopologicalSpace E]
    [TopologicalSpace N] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] {p : E → N}
    (hp : IsCoveringMap p) (hs : Function.Surjective p) (e₀ : E) :
    ∃ (_ : MulAction (FundamentalGroup.Concat N (p e₀)) E)
      (hq : IsQuotientCoveringMap p (FundamentalGroup.Concat N (p e₀))),
      ∀ γ : FundamentalGroup N (p e₀), MulOpposite.op γ • e₀ =
        (hq.isCoveringMap.monodromy (FundamentalGroup.toPath γ) ⟨e₀, rfl⟩ : E) := by
  obtain ⟨D, Φ, hD, hΦ⟩ := hp.exists_deck_mulEquiv_fundamentalGroup e₀
  let act : MulAction (FundamentalGroup.Concat N (p e₀)) E :=
    { smul := fun g e => (Φ.symm g).1 e
      one_smul := fun e => by
        change (Φ.symm 1).1 e = e
        rw [map_one]
        rfl
      mul_smul := fun g h e => by
        change (Φ.symm (g * h)).1 e = (Φ.symm g).1 ((Φ.symm h).1 e)
        rw [map_mul]
        rfl }
  have hsmul : ∀ (g : FundamentalGroup.Concat N (p e₀)) (e : E), g • e = (Φ.symm g).1 e :=
    fun _ _ => rfl
  have hpd : ∀ (φ : D) (e : E), p (φ.1 e) = p e := fun φ e => congrFun ((hD φ.1).1 φ.2) e
  have heq : ∀ (φ ψ : D) (e : E), φ.1 e = ψ.1 e → φ = ψ := fun φ ψ e h =>
    Subtype.ext (Homeomorph.ext fun a => congrFun (hp.eq_of_comp_eq φ.1.continuous ψ.1.continuous
      (((hD φ.1).1 φ.2).trans ((hD ψ.1).1 ψ.2).symm) e h) a)
  have hq : IsQuotientCoveringMap p (FundamentalGroup.Concat N (p e₀)) := by
    refine (isQuotientCoveringMap_iff_isCoveringMap_and _ _).mpr
      ⟨hp, hs, ⟨fun g => (Φ.symm g).1.continuous⟩, ⟨fun g h e hgh => ?_⟩, fun {e₁ e₂} => ?_⟩
    · exact Φ.symm.injective (heq _ _ e hgh)
    · constructor
      · intro h
        obtain ⟨φ, hφ, hφe⟩ := hp.exists_homeomorph_of_simplyConnected hp e₂ e₁ h.symm
        refine ⟨Φ ⟨φ, (hD φ).2 hφ⟩, ?_⟩
        change (Φ.symm (Φ ⟨φ, (hD φ).2 hφ⟩)).1 e₂ = e₁
        rw [Φ.symm_apply_apply]
        exact hφe
      · rintro ⟨g, rfl⟩
        exact hpd (Φ.symm g) e₂
  refine ⟨act, hq, fun γ => ?_⟩
  let φ : D := Φ.symm (MulOpposite.op γ)
  let c : Path e₀ (φ.1 e₀) := PathConnectedSpace.somePath _ _
  let ℓ : Path (p e₀) (p e₀) := (c.map hp.continuous).cast rfl (hpd φ e₀).symm
  have h1 : γ = FundamentalGroup.fromPath ⟦ℓ⟧ := by
    rw [← hΦ φ c ℓ fun t => rfl]
    exact congrArg MulOpposite.unop (Φ.apply_symm_apply (MulOpposite.op γ)).symm
  have h2 : FundamentalGroup.toPath γ = ⟦ℓ⟧ := congrArg FundamentalGroup.toPath h1
  rw [h2]
  exact (hp.monodromy_mk_eq_of_forall_eq ⟨e₀, rfl⟩ c ℓ fun t => rfl).symm

end RefinedNotions
