import Canon.Lemmas.SatakeTheory.VacuumChart.TwistedFamily

/-!
# Maps out of a family twisted by exponentials

## Main result

* `SatakeTheory.CoarseFunctor.exists_hom_of_twist`: where the parameters vanish, maps out of the
  twisted family are maps out of the family.
-/

noncomputable section

open TensorProduct
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] {C : TwoChartCurve k}

/-- **Maps out of a twisted family** to a family where the parameters vanish are maps out of the
family. -/
theorem exists_hom_of_twist {R S : Type u} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    {ψ : R →ₐ[k] S} {T : TwoChartTorsor H C R} {E : TwoChartTorsor H C S}
    {L : List (R × nilpotentDerivations T.P)} (hL : ∀ p ∈ L, ψ p.1 = 0)
    (g : TwoChartTorsor.Hom ψ (T.twist (paramWord L)) E) :
    ∃ q : TwoChartTorsor.Hom ψ T E, q.map₀ = g.map₀ ∧ q.map₁ = g.map₁ ∧ q.map = g.map := by
  let q : HopfAlgebra.AffineTorsor.Hom (Algebra.TensorProduct.map ψ (AlgHom.id k C.A)) T.P E.P :=
    g.homOverlap
  have h (a : T.P) : q.toAlgHom ((paramWord L).toAlgHom a) = q.toAlgHom a :=
    (apply_expWord (fun p hp ↦ by
      obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
      rw [Algebra.TensorProduct.map_tmul, hL p' hp', zero_tmul]) (.zero _) a).1
  exact ⟨{ g with comm₁ := AlgHom.ext fun a ↦ (h _).symm.trans (DFunLike.congr_fun g.comm₁ a) },
    rfl, rfl, rfl⟩

end SatakeTheory.CoarseFunctor
