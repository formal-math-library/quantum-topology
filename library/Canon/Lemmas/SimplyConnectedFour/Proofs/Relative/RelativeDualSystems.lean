/-
Dual surgeries of two fillings, read in the double.
-/
import Canon.Lemmas.SimplyConnectedFour.Proofs.Relative.RelativeSystems

/-!
# Dual surgeries of two fillings, read in the double

Two simply connected fillings of an integral homology sphere with isometric forms have surgeries
to one filling, the classes of the spheres pairing to the identity matrix in its double.

## Main results

* `SimplyConnectedFour.exists_relativeDualSystems`: the surgeries.
-/

open Set Function Canon
open Manifold (IsHomologyIntersectionForm)
open BordismB (glue)
open HandleCalculus.Wall
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour

private abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {B : BordismB.ClosedOrientedManifold 3}

/-- **Dual surgeries of two fillings.**  Simply connected fillings of an integral homology sphere
with isometric forms are carried by surgeries to one filling, with dual spheres in its double. -/
theorem exists_relativeDualSystems
    {W W' : BordismB (BordismB.ClosedOrientedManifold.empty 3) B}
    [SimplyConnectedSpace W.carrier] [SimplyConnectedSpace W'.carrier]
    (hB : Manifold3.IsIntegralHomologySphere (𝓡 3) B.carrier)
    {P : LinearMap.BilinForm ℤ (H₂ W.carrier)} (hP : IsHomologyIntersectionForm W.orientation P)
    {Q : LinearMap.BilinForm ℤ (H₂ W'.carrier)} (hQ : IsHomologyIntersectionForm W'.orientation Q)
    (g : H₂ W.carrier ≃ₗ[ℤ] H₂ W'.carrier) (hg : ∀ x y, Q (g x) (g y) = P x y) :
    ∃ (n : ℕ) (M : BordismB (BordismB.ClosedOrientedManifold.empty 3) B)
      (U : Fin n → CircleModel → W.carrier) (G : Fin n → SphereModel → M.carrier)
      (K : W.carrier → M.carrier) (U' : Fin n → CircleModel → W'.carrier)
      (G' : Fin n → SphereModel → M.carrier) (K' : W'.carrier → M.carrier)
      (h : IsSurgerySystem W M U G K) (h' : IsSurgerySystem W' M U' G' K'),
      ∀ R : LinearMap.BilinForm ℤ (H₂ (BordismB.glue M M.reverse).carrier),
        IsHomologyIntersectionForm (BordismB.glue M M.reverse).orientation R →
        ∀ γ : H₂ S2, (∀ y, ∃ k : ℤ, y = k • γ) →
        ∀ i j, R (push₂ (inlMap M M.reverse) (coreClass γ (h.sphereTube i)))
          (push₂ (inlMap M M.reverse) (coreClass γ (h'.sphereTube j))) =
            if i = j then 1 else 0 := by
  have : ConnectedSpace B.carrier := hB.2.2.2.2.1
  obtain ⟨n, M, hM, U, G, K, U', G', K', h, h', hd⟩ :=
    exists_relativeSystems hB hP hQ g hg
  have : SimplyConnectedSpace M.reverse.carrier := hM
  exact ⟨n, M, U, G, K, U', G', K', h, h', fun R hR γ hγ => hd M.reverse R hR γ hγ⟩

end SimplyConnectedFour
