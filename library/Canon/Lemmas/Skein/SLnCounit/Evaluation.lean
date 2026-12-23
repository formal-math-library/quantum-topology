/-
The linear functional on the stated skein of the half-plane.
-/
import Canon.Lemmas.Skein.SLnCounit.WebRow
import Canon.Lemmas.Skein.SLnSkein.LinearDescent

/-!
# The functional of the half-plane

The value of webs descends to a linear functional on the stated skein of the half-plane once it
kills the relators; it has the value one at one, its rows are morphisms, and at a web it is the
entry of the value of a resolved drawing.

## Main results

* `Skein.SLnCounit.exists_linearMap_eq_webVal`: the descent.
* `Skein.SLnCounit.exists_resolved_eq_webVal`: the value of a web as that of a resolved drawing.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace Skein.SLnCounit

open SLnSkein

variable {R : Type u} [CommRing R] {n : ℕ} [NeZero n] (v : Rˣ)

/-- **The value descends to a linear functional with the value one at one**, when it kills the
relators. -/
theorem exists_linearMap_eq_webVal (hn : 2 ≤ n)
    (hint : ∀ c ∈ FramedWeb.interiorRelators n halfPlaneOrientation (v ^ 2),
      (c.sum fun W r => r * webVal v W) = 0)
    (hwall : ∀ c ∈ FramedWeb.wallRelators n halfPlaneOrientation v,
      (c.sum fun W r => r * webVal v W) = 0) :
    ∃ ε : StatedSLnSkein n halfPlaneOrientation R v →ₗ[R] R,
      (∀ W, ε (StatedSLnSkein.mk halfPlaneOrientation R v W) = webVal v W) ∧ ε 1 = 1 := by
  obtain ⟨ε, hε⟩ := StatedSLnSkein.exists_linearMap_of_invariant (o := halfPlaneOrientation)
    (v := v) (webVal v) (fun _ _ h => webVal_eq_of_isotopic v hn h)
    fun c hc => hc.elim (hint c) (hwall c)
  refine ⟨ε, hε, ?_⟩
  have h1 : StatedSLnSkein.mk halfPlaneOrientation R v
      (∅ : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n) = 1 :=
    (RingQuot.mkAlgHom_rel R (.inr (.inr (.inl ⟨rfl, rfl⟩)))).trans (map_one _)
  rw [← h1, hε, webVal_empty]

/-- **The value of a web is an entry of the value of a resolved drawing.** -/
theorem exists_resolved_eq_webVal (W : FramedWeb (𝓡∂ 2) (EuclideanHalfSpace 2) n) :
    ∃ (N : Net n) (γ : Reading N) (σ : Fin N.ends → Fin n) (D : Drawing N) (C : Choice N) (η : ℝ)
      (T : Diagram (∅ : Boundary (VectorCat R n v)) (topBoundary v N)),
      γ.Presents σ W ∧ T.shape = resolvedShape v D C η ∧
        webVal v W = entry (T.presentedVal (VectorCat.isRibbon_twist v) Boundary.isCentred_empty
          (isCentred_topBoundary v N)) [] (List.ofFn σ) := by
  obtain ⟨N, γ, σ, hγ, h⟩ := exists_presents W
  obtain ⟨D, C, η, T, hT, hval⟩ := exists_resolved_eq_readingVal v hγ
  exact ⟨N, γ, σ, D, C, η, T, h, hT, by rw [webVal_eq v h, hval]⟩

end Skein.SLnCounit

end
