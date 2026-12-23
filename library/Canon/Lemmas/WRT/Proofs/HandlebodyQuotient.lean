import Canon.Lemmas.WRT.PointStateSpace.Empty
import Canon.WRT.IntegralLattice
import Canon.WRT.TQFT.Proofs

/-!
# The state space of a surface as a quotient of the skeins of a handlebody

* `WRT.PointStateSpace.exists_surjective_isSkeinVectorMap_iff_eq`: the skein module of a handlebody
  maps onto the space `V_p` of its boundary, a link to its vector, in exactly one way.
-/

open scoped Manifold ContDiff
open BordismB

noncomputable section

namespace WRT.PointStateSpace

/-- **The state space is a quotient of the skein module of a handlebody.** For a handlebody with
boundary `S` there is exactly one linear map that sends its skeins to their vectors, and it is onto
`V_p(S)`.

Route: `WRT.exists_tqft_proved`. -/
theorem exists_surjective_isSkeinVectorMap_iff_eq {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ}
    (hA : orderOf A = 2 * p) {g : ℕ} {S E : ExtendedSurface} [IsEmpty E.surface.carrier]
    (H : ExtendedBordismB E S) (hH : Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody g)) :
    ∃ Φ : Skein.SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ]
      PointStateSpace p A (BandedPoints.empty S),
      (∀ Ψ, IsSkeinVectorMap H Ψ ↔ Ψ = Φ) ∧ Function.Surjective Φ := by
  obtain ⟨-, -, -, hquot, -⟩ := exists_tqft_proved p hp A hA
  obtain ⟨f, hf, hfL⟩ := hquot S E H g hH
  obtain ⟨e, he⟩ := exists_linearEquiv_stateSpace (S := S) p A
  have h (L) := (congrArg e (hfL L)).trans (he E ‹_› H L)
  refine ⟨e.toLinearMap.comp f, fun Ψ => ⟨fun hΨ => Skein.SkeinModule.hom_ext _ ℂ A fun L =>
    (hΨ.2 L ((isTangle_empty_outCollar_iff H L).2 ⟨L, rfl⟩)).trans (h L).symm, ?_⟩,
    e.surjective.comp hf⟩
  rintro rfl
  exact ⟨rfl, fun L _ => h L⟩

end WRT.PointStateSpace
