import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# The monodromy character of an infinite cyclic covering on a loop with a given lift

Let `p : E → X` be the quotient by an action of the group of integers and `e` a point of `E`.
The monodromy character `Hurewicz.monodromyInt` of the fundamental group of `X` at `p e` is
defined through Mathlib's monodromy homomorphism.  This file states its value on loops in terms
of paths of `E`: a loop at `p e` that is the image of a path from `e` to `k +ᵥ e` is sent to
`k` (`Hurewicz.monodromyInt_fromPath_of_lift`).
-/

namespace Hurewicz

variable {X E : Type} [TopologicalSpace X] [TopologicalSpace E] [AddAction ℤ E] {p : E → X}
  (hp : IsAddQuotientCoveringMap p ℤ)

/-- The monodromy character on a loop with a given lift: a loop `γ` at `p e` that is the image
of a path `c` of `E` from `e` to `k +ᵥ e` is sent to `k`. -/
theorem monodromyInt_fromPath_of_lift (e : E) (γ : Path (p e) (p e)) (k : ℤ)
    (c : Path e (k +ᵥ e)) (hc : ∀ t, p (c t) = γ t) :
    monodromyInt hp e (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd k := by
  have hk : p (k +ᵥ e) = p e := hp.apply_eq_iff_mem_orbit.2 ⟨k, rfl⟩
  obtain rfl : γ = (c.map hp.continuous).cast rfl hk.symm := Path.ext (funext fun t => (hc t).symm)
  rw [monodromyInt_eq_iff, hp.fundamentalGroupToMulOpposite_apply_eq_Iff]
  let e' : p ⁻¹' {p e} := ⟨k +ᵥ e, hk⟩
  change (e' : E) = _
  rw [← hp.isCoveringMap.monodromy_eq_of_map_eq (ex := ⟨e, rfl⟩) (ey := e')
    (γ := Path.Homotopic.Quotient.mk ((c.map hp.continuous).cast rfl hk.symm))
    (Γ := Path.Homotopic.Quotient.mk c) rfl]

end Hurewicz
