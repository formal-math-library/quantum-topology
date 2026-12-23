import Canon.Other.Proofs.FiniteType.HomologySphere.Filtration
import Canon.Other.Proofs.FiniteType.LMO.Invariant
import Canon.Other.Proofs.Lemmas.FiniteType.BaseChange.Injective
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.KirbyInvariance
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.OmegaRationality

/-!
# The LMO invariant as a function of homeomorphism classes

The parts of `Ω_n` are rational and, by Kirby's theorem, do not depend on the presentation once
band slides keep `[ι_n Ž]`. So every homology sphere that has a presentation then has exactly one
LMO invariant, shared by the spheres homeomorphic to it.

## Main results

* `Canon.ClosedOrientedManifold.exists_isLMOInvariant`
* `Canon.ClosedOrientedManifold.IsLMOInvariant.eq_of_areOrientedHomeomorphic`
* `Canon.FiniteType.LMO.exists_forall_isLMOInvariant`
-/

noncomputable section

namespace Canon

open FiniteType

namespace ClosedOrientedManifold

/-- A manifold presented by a framed link has an LMO invariant. -/
theorem exists_isLMOInvariant {M : ClosedOrientedManifold 3} {L : SpatialFramedLink}
    (hL : L.IsSurgeryPresentation M.orientation) : ∃ z, M.IsLMOInvariant z := by
  choose x hx using fun n => LMO.exists_isOmega n L
  choose z hz using fun n => (hx n).exists_mapCoeff_eq_component n
  exact ⟨fun n => if n = 0 then 1 else z n, if_pos rfl, L, hL, fun n hn =>
    ⟨x n, hx n, by simpa [show n ≠ 0 by omega] using hz n⟩⟩

/-- Granted invariance under band slides, homeomorphic manifolds have
one LMO invariant. -/
theorem IsLMOInvariant.eq_of_areOrientedHomeomorphic
    (hslide : ∀ n, 1 ≤ n → ∀ A B : SpatialFramedLink, A.IsBandSlide B →
      ∀ w, LMO.IsIotaValue n A w → LMO.IsIotaValue n B w)
    {M M' : ClosedOrientedManifold 3} (hM : AreOrientedHomeomorphic M.orientation M'.orientation)
    {z z' : ℕ → TrivalentSpace ℚ} (hz : M.IsLMOInvariant z) (hz' : M'.IsLMOInvariant z') :
    z = z' := by
  obtain ⟨h0, L, hL, h⟩ := hz
  obtain ⟨h0', L', hL', h'⟩ := hz'
  funext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [h0, h0']
  · obtain ⟨x, hx, e⟩ := h n hn
    obtain ⟨x', hx', e'⟩ := h' n hn
    refine JacobiModule.mapCoeff_injective (algebraMap ℚ ℂ) ?_
    rw [e, e', LMO.omega_eq_of_areOrientedHomeomorphic (hslide n hn) hL hL' hM hx hx']

end ClosedOrientedManifold

/-- Granted surgery presentations and invariance under band slides, the LMO
invariant is a function of the homeomorphism classes of homology spheres. -/
theorem FiniteType.LMO.exists_forall_isLMOInvariant
    (hslide : ∀ n, 1 ≤ n → ∀ A B : SpatialFramedLink, A.IsBandSlide B →
      ∀ w, LMO.IsIotaValue n A w → LMO.IsIotaValue n B w)
    (hpres : ∀ M : OrientedHomologySphere,
      ∃ L : SpatialFramedLink, L.IsSurgeryPresentation M.orientation) :
    ∃ Z : HomologySphereClass → ℕ → TrivalentSpace ℚ,
      ∀ M : OrientedHomologySphere, M.IsLMOInvariant (Z (Quot.mk _ M)) := by
  choose z hz using fun M : OrientedHomologySphere =>
    let ⟨_, hL⟩ := hpres M
    ClosedOrientedManifold.exists_isLMOInvariant (M := M.toClosedOrientedManifold) hL
  exact ⟨Quot.lift z fun M N h =>
    (hz M).eq_of_areOrientedHomeomorphic hslide h (hz N), hz⟩

end Canon

end
