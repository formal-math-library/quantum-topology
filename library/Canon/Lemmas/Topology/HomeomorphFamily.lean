/-
The composite of finitely many continuous families of homeomorphisms.
-/
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.UnitInterval

/-!
# Composing finitely many isotopies

Finitely many jointly continuous families `Φ i t`, `0 ≤ t ≤ 1`, of homeomorphisms of a space,
each starting at the identity, have a composite family with the same properties.  A point that
no `Φ i t` moves is not moved by the composite at time `t`, and a point that only `Φ i 1` moves,
to a point that the others do not move, is moved by the composite at time `1` as by `Φ i 1`.

* `Homeomorph.exists_family_comp`: the composite family.
-/

/-- Let `Φ i`, `i < N`, be jointly continuous families of homeomorphisms of `X` over the unit
interval with `Φ i 0` the identity.  Then there is such a family `Ψ` with: `Ψ t x = x` if every
`Φ i t` fixes `x`; and `Ψ 1 x = Φ i 1 x` if every `Φ j 1`, `j ≠ i`, fixes both `x` and
`Φ i 1 x`. -/
theorem Homeomorph.exists_family_comp {X : Type*} [TopologicalSpace X] (N : ℕ)
    (Φ : Fin N → unitInterval → X ≃ₜ X)
    (hc : ∀ i, Continuous fun q : unitInterval × X => Φ i q.1 q.2)
    (h0 : ∀ i, Φ i 0 = Homeomorph.refl X) :
    ∃ Ψ : unitInterval → X ≃ₜ X, Continuous (fun q : unitInterval × X => Ψ q.1 q.2) ∧
      Ψ 0 = Homeomorph.refl X ∧ (∀ t x, (∀ i, Φ i t x = x) → Ψ t x = x) ∧
      ∀ (i : Fin N) (x : X), (∀ j, j ≠ i → Φ j 1 x = x) →
        (∀ j, j ≠ i → Φ j 1 (Φ i 1 x) = Φ i 1 x) → Ψ 1 x = Φ i 1 x := by
  induction N with
  | zero =>
    exact ⟨fun _ => Homeomorph.refl X, continuous_snd, rfl, fun _ _ _ => rfl,
      fun i => i.elim0⟩
  | succ N ih =>
    obtain ⟨Ψ, hΨc, hΨ0, hΨfix, hΨone⟩ :=
      ih (fun i => Φ i.castSucc) (fun i => hc i.castSucc) (fun i => h0 i.castSucc)
    refine ⟨fun t => (Ψ t).trans (Φ (Fin.last N) t), ?_, ?_, fun t x hx => ?_,
      fun i x hx hx' => ?_⟩
    · exact (hc (Fin.last N)).comp (continuous_fst.prodMk hΨc)
    · ext x
      simp [hΨ0, h0]
    · show Φ (Fin.last N) t (Ψ t x) = x
      rw [hΨfix t x fun i => hx i.castSucc]
      exact hx (Fin.last N)
    · show Φ (Fin.last N) 1 (Ψ 1 x) = Φ i 1 x
      induction i using Fin.lastCases with
      | last =>
        rw [hΨfix 1 x fun j => hx j.castSucc (Fin.castSucc_lt_last j).ne]
      | cast i =>
        have hne : ∀ j : Fin N, j ≠ i → j.castSucc ≠ i.castSucc := fun j hj h =>
          hj (Fin.castSucc_injective N h)
        rw [hΨone i x (fun j hj => hx j.castSucc (hne j hj))
          (fun j hj => hx' j.castSucc (hne j hj))]
        exact hx' (Fin.last N) (Fin.castSucc_lt_last i).ne'
