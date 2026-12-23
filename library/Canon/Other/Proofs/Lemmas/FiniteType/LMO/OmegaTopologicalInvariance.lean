import Canon.Other.Proofs.Lemmas.FiniteType.LMO.KirbyInvariance
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.SlideValue

/-!
# `Ω_n` depends only on the surgered manifold

Every framed link has a value `Ω_n`, and, since band slides keep `[ι_n Ž]`, Kirby's theorem makes
this value an invariant of the surgered manifold.

## Main results

* `Canon.FiniteType.LMO.omega_topological_invariant`
-/

noncomputable section

open scoped Manifold

namespace Canon.FiniteType.LMO

/-- By Kirby's theorem, `Ω_n` is defined on all framed links and depends only on the
surgered manifold. -/
theorem omega_topological_invariant (n : ℕ) :
    (∀ L : SpatialFramedLink, ∃ x, IsOmega n L x) ∧
      ∀ (L L' : SpatialFramedLink) (M M' : ClosedOrientedManifold 3),
        L.IsSurgeryPresentation M.orientation → L'.IsSurgeryPresentation M'.orientation →
          AreOrientedHomeomorphic M.orientation M'.orientation →
            ∀ x x', IsOmega n L x → IsOmega n L' x' → x = x' :=
  ⟨exists_isOmega n, fun _ _ _ _ hL hL' hM _ _ hx hx' =>
    omega_eq_of_areOrientedHomeomorphic (fun _ _ h _ hw => hw.of_isBandSlide h)
      hL hL' hM hx hx'⟩

end Canon.FiniteType.LMO

end
