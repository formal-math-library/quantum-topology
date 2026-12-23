import Canon.Bordism.Glue
import Canon.WRT.TQFT

/-!
# Extended bordisms without points

An extended bordism without points has the one value `κ ^ n` for its weight `n`, and a gluing of
two of them has no points.

## Main results

* `WRT.isExtendedValue_iff_eq_kappa_zpow`
* `BordismB.ExtendedBordismB.isEmpty_carrier_of_isGluing`
* `BordismB.ExtendedBordismB.exists_glued`
-/

open scoped Manifold ContDiff

noncomputable section

namespace WRT

open BordismB

/-- An extended bordism without points has the value `κ ^ n` for its weight `n` and no other. -/
theorem isExtendedValue_iff_eq_kappa_zpow {p : ℕ} {A : ℂˣ} {E E' : ExtendedSurface}
    (X : ExtendedBordismB E E') [IsEmpty X.toBordismB.carrier]
    (L : Skein.FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier) (z : ℂ) :
    IsExtendedValue p A X L z ↔ z = kappa p A ^ X.weight := by
  constructor
  · rintro ⟨-, -, n, U, v, hconn, -, -, -, rfl⟩
    have hn : IsEmpty (Fin n) := ⟨fun i => by
      obtain ⟨x, -⟩ := (hconn i).nonempty
      exact isEmptyElim x⟩
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  · rintro rfl
    refine ⟨Function.isEmpty X.toBordismB.inEnd, Function.isEmpty X.toBordismB.outEnd,
      0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_,
      fun i => i.elim0, ?_⟩
    · exact Set.eq_univ_of_forall fun x => isEmptyElim x
    · rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]

end WRT

namespace BordismB.ExtendedBordismB

/-- A gluing of two extended bordisms without points has no points. -/
theorem isEmpty_carrier_of_isGluing {M N P : ExtendedSurface} {W₁ : ExtendedBordismB M N}
    {W₂ : ExtendedBordismB N P} {X : ExtendedBordismB M P}
    {j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier}
    {j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier}
    [IsEmpty W₁.toBordismB.carrier] [IsEmpty W₂.toBordismB.carrier]
    (h : W₁.IsGluing W₂ X j₁ j₂) : IsEmpty X.toBordismB.carrier := by
  refine ⟨fun x => ?_⟩
  have hx : x ∈ Set.range j₁ ∪ Set.range j₂ := h.1.range_union ▸ Set.mem_univ x
  rcases hx with ⟨w, -⟩ | ⟨w, -⟩
  · exact isEmptyElim w
  · exact isEmptyElim w

/-- Two extended bordisms have a gluing. -/
theorem exists_glued {M N P : ExtendedSurface} (W₁ : ExtendedBordismB M N)
    (W₂ : ExtendedBordismB N P) : ∃ (X : ExtendedBordismB M P)
      (j₁ : W₁.toBordismB.carrier → X.toBordismB.carrier)
      (j₂ : W₂.toBordismB.carrier → X.toBordismB.carrier), W₁.IsGluing W₂ X j₁ j₂ := by
  obtain ⟨β, hβ, -⟩ := N.isLagrangian
  obtain ⟨X₀, j₁, j₂, h⟩ := BordismB.exists_isGluing W₁.toBordismB W₂.toBordismB
  exact ⟨⟨X₀, W₁.weight + W₂.weight -
    β.maslovIndexB (W₁.toBordismB.pushLagrangian M.lagrangian) N.lagrangian
      (W₂.toBordismB.pullLagrangian P.lagrangian)⟩, j₁, j₂, h, β, hβ, rfl⟩

end BordismB.ExtendedBordismB
