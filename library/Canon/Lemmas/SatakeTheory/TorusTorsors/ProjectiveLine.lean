import Canon.LanglandsStatement.RhoTorsor
import Canon.Lemmas.LanglandsStatement.RhoTorsor.GLTwo
import Canon.Lemmas.LanglandsStatement.RhoTorsor.TrivialTorsor
import Canon.Lemmas.SatakeTheory.TorusTorsors.SquareRoot

/-!
# The torus bundle `ρ(ω)` on the projective line

No square root of the canonical bundle of the projective line is trivial. So the push-out of a
square root along the sum of the positive coroots of `GL₂` is not trivial.

## Main results

* `LanglandsStatement.not_isRhoTorsor_trivial_projectiveLine`
-/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace LanglandsStatement

open HopfAlgebra.GLTwoBorelTorus (glTwo)

/-- On the projective line the push-out of a square root of the canonical bundle along the sum of
the positive coroots of `GL₂` is not the trivial torsor. -/
theorem not_isRhoTorsor_trivial_projectiveLine {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {θ : (projectiveLine k).left.Modules}
    (e : tensorObj θ θ ≅ Scheme.canonicalBundle (projectiveLine k).hom) :
    ¬ IsRhoTorsor (glTwo k) θ
      (SchemeTorsor.trivial (SplitTorus.scheme k (ℤ × ℤ)) (projectiveLine k)) := fun h => by
  obtain ⟨a⟩ := h (1, 0)
  obtain ⟨b⟩ := SplitTorus.nonempty_trivial_line_iso (projectiveLine k) ((1, 0) : ℤ × ℤ)
  have h1 : (∑ᶠ l ∈ (glTwo k).positiveCoroots, l (1, 0)) = ((1 : ℕ) : ℤ) := by
    rw [HopfAlgebra.GLTwoBorelTorus.positiveCoroots_eq, finsum_mem_singleton]
    rfl
  rw [h1] at a
  exact (projectiveLine.isEmpty_squareRoot_iso k e).false
    ((tensorUnitIso θ).symm ≪≫ a.symm ≪≫ b)

end LanglandsStatement

end
