/-
Isomorphisms of vertical vertices at the circles with a mirror.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Vertical.Basic
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.MarkedEnd
import Canon.Lemmas.LowDimensionalTopology.Mirror.Centraliser

/-!
# The ends at mirror circles

The torus end at a circle with a mirror is the even centraliser of that mirror.  When a boundary
circle and the fibre are independent, an isomorphism of vertical groups that keeps the parities
carries the mirror to a conjugate of the mirror of such a circle and the end to the conjugate
end.

## Main results

* `LowDimensionalTopology.Fibred.exists_mirrorCircle`.
-/

open LowDimensionalTopology.SeifertBordered LowDimensionalTopology.GraphSystems

namespace LowDimensionalTopology.Fibred

variable {ε ε' : Bool} {g g' r r' n n' : ℕ} {α : Fin r → ℕ} {α' : Fin r' → ℕ} {β : Fin r → ℤ}
  {β' : Fin r' → ℤ} {full : Fin n → Bool} {full' : Fin n' → Bool} {len : Fin n → ℕ}
  {len' : Fin n' → ℕ}

/-- The torus end of a circle is the boundary subgroup. -/
theorem range_verticalTorusEnd (j : Fin n) :
    (verticalTorusEnd j : TorusEnd →* VerticalGroup ε g α β full len).range =
      (peripheralSubgroup j).map vIncl := by
  rw [verticalTorusEnd, MonoidHom.range_comp]
  congr 1
  ext x
  rw [mem_peripheralSubgroup]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨_, _, rfl⟩
  · rintro ⟨p, q, rfl⟩
    exact ⟨Multiplicative.ofAdd ![p, q], by simp [periphHom]⟩

/-- The torus end is injective when the circle and the fibre are independent. -/
theorem injective_verticalTorusEnd {j : Fin n}
    (hind : ∀ p q : ℤ,
      (periph j : BorderedGroup ε g n α β) ^ p * fibre ^ q = 1 → p = 0 ∧ q = 0) :
    Function.Injective (verticalTorusEnd j : TorusEnd →* VerticalGroup ε g α β full len) := by
  refine (injective_iff_map_eq_one _).2 fun v hv => ?_
  have h1 : periphHom j v = (1 : BorderedGroup ε g n α β) :=
    MirrorGroup.injective_incl _ (hv.trans (map_one _).symm)
  obtain ⟨h0, h1⟩ := hind _ _ h1
  refine Multiplicative.toAdd.injective (funext fun i => ?_)
  fin_cases i
  · exact h0
  · exact h1

/-- **A mirror circle goes to a mirror circle.** -/
theorem exists_mirrorCircle (hG : ∀ x : BorderedGroup ε g n α β, IsOfFinOrder x → x = 1)
    (hG' : ∀ x : BorderedGroup ε' g' n' α' β', IsOfFinOrder x → x = 1)
    (Ψ : VerticalGroup ε g α β full len ≃* VerticalGroup ε' g' α' β' full' len')
    (hp : ∀ x, MirrorGroup.parity _ (Ψ x) = MirrorGroup.parity _ x) {j : Fin n}
    (hj : full j = true)
    (hind : ∀ p q : ℤ,
      (periph j : BorderedGroup ε g n α β) ^ p * fibre ^ q = 1 → p = 0 ∧ q = 0) (i : Fin (len j)) :
    ∃ (j' : Fin n') (i' : Fin (len' j')) (d : VerticalGroup ε' g' α' β' full' len'),
      full' j' = true ∧ Ψ (vMirror ⟨j, i⟩) = d * vMirror ⟨j', i'⟩ * d⁻¹ ∧
      ∀ z, z ∈ (verticalTorusEnd j : TorusEnd →* VerticalGroup ε g α β full len).range.map
          Ψ.toMonoidHom ↔
        d⁻¹ * z * d ∈
          (verticalTorusEnd j' : TorusEnd →* VerticalGroup ε' g' α' β' full' len').range := by
  obtain ⟨φ, σ, d, -, hd, hH⟩ := MirrorGroup.exists_mulEquiv_base hG hG' Ψ
  rcases hs : σ ⟨j, i⟩ with ⟨j', i'⟩
  have hfull : full' j' = true := by
    by_contra hne
    -- the circle and the fibre would have powers in one cyclic group
    have hsub : reflectionSubgroup ε' g' α' β' full' len' ⟨j', i'⟩ = Subgroup.zpowers fibre := by
      simp [reflectionSubgroup, hne]
    have hmem : ∀ x ∈ peripheralSubgroup j, ∃ m : ℤ,
        (MirrorGroup.toBase _ (d ⟨j, i⟩))⁻¹ * φ x * MirrorGroup.toBase _ (d ⟨j, i⟩) =
          fibre ^ m := fun x hx => by
      have h := (hH ⟨j, i⟩ x).1 (by simpa [reflectionSubgroup, hj] using hx)
      rw [hs, hsub] at h
      exact (Subgroup.mem_zpowers_iff.1 h).imp fun _ h => h.symm
    obtain ⟨m₁, h₁⟩ := hmem _ (periph_mem_peripheralSubgroup j)
    obtain ⟨m₂, h₂⟩ := hmem fibre (Subgroup.subset_closure (Or.inr rfl))
    set δ := MirrorGroup.toBase _ (d ⟨j, i⟩)
    have e1 : φ (periph j) = δ * fibre ^ m₁ * δ⁻¹ := by rw [← h₁]; group
    have e2 : φ fibre = δ * fibre ^ m₂ * δ⁻¹ := by rw [← h₂]; group
    obtain ⟨h3, h4⟩ := hind m₂ (-m₁) (φ.injective (by
      rw [map_mul, map_zpow, map_zpow, map_one, e1, e2, conj_zpow, conj_zpow]
      group))
    rw [h3, zpow_zero, mul_one, mul_inv_cancel, ← map_one φ] at e2
    have h5 := hind 0 1 (by rw [φ.injective e2]; simp)
    omega
  refine ⟨j', i', d ⟨j, i⟩, hfull, by rw [hd, hs], fun z => ?_⟩
  have h := MirrorGroup.mem_map_incl_iff Ψ hp ((hd ⟨j, i⟩).trans (by rw [hs])) z
  rwa [show reflectionSubgroup ε g α β full len ⟨j, i⟩ = peripheralSubgroup j by
      simp [reflectionSubgroup, hj],
    show reflectionSubgroup ε' g' α' β' full' len' ⟨j', i'⟩ = peripheralSubgroup j' by
      simp [reflectionSubgroup, hfull],
    ← range_verticalTorusEnd, ← range_verticalTorusEnd] at h

end LowDimensionalTopology.Fibred
