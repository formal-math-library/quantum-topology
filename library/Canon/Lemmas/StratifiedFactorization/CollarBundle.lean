/-
Collar-gluings are bundles over the open interval.
-/
import Canon.AlgebraicTopology.FactorizationHomology.ConicalExcision
import Canon.Lemmas.Checks.IntervalBundle

/-!
# Collar-gluings are bundles over the open interval

The definition of a collar-gluing asks for a trivialisation over `(-1, 1)`, the source for a fibre
bundle of singular manifolds.  The two agree, as every such bundle over an interval is trivial.

## Main results

* `BManifold.isCollarGluing_iff_isFibreBundle`
-/

open InfinityCat Set Simplicial Topology

noncomputable section

namespace BManifold

variable {B : CategoryOfBasics} {P : ∀ (X : Type) [TopologicalSpace X], Prop}
  (M : (underlying (mfldTensor.proj B P) : SSet.{1}) _⦋0⦌)

/-- **A collar-gluing is a fibre bundle of singular manifolds over the open interval.**  The
continuous function `f` on the manifold `M` is a collar-gluing exactly when it takes values in
`[-1, 1]` and is locally trivial over `(-1, 1)`: around every `s` in `(-1, 1)` there is an open
interval `(a, b)` over which `M` is, by `φ`, the product of a singular manifold `X₀` with the
interval, the line being `(a, b)` by the diffeomorphism `ψ`. -/
theorem isCollarGluing_iff_isFibreBundle (f : C(Points M, ℝ)) :
    IsCollarGluing M f ↔ (∀ p, f p ∈ Icc (-1 : ℝ) 1) ∧
      ∀ s ∈ Ioo (-1 : ℝ) 1, ∃ a b : ℝ, s ∈ Ioo a b ∧ Ioo a b ⊆ Ioo (-1) 1 ∧
        ∃ (j : Fin (familyOf M.1).card) (X₀ : ConicallySmoothStratifiedSpace)
          (φ : ℝ × X₀.carrier → ((familyOf M.1).mem j).space.carrier) (ψ : ℝ ≃o Ioo a b),
          IsOpenCylinderEmbedding φ ∧
            range (fun z => (⟨j, φ z⟩ : Points M)) = f ⁻¹' Ioo a b ∧
            (∀ t x, f ⟨j, φ (t, x)⟩ = ψ t) ∧
            ContDiff ℝ (⊤ : ℕ∞) (fun t => (ψ t : ℝ)) ∧ ∀ t, 0 < deriv (fun t => (ψ t : ℝ)) t := by
  let := uniqueMember M
  refine (Checks.IntervalBundle.isTrivialOverInterval_iff_isBundleOver _ f).trans
    (and_congr_right fun _ => forall₂_congr fun s _ => exists₂_congr fun a b =>
      and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩)
  · rintro ⟨X₀, φ, ψ, hφ, hψ, hd, hr, hl⟩
    refine ⟨default, X₀, φ, ψ, hφ, ?_, hl, hψ, hd⟩
    ext ⟨i, x⟩
    obtain rfl := Unique.eq_default i
    exact Iff.trans ⟨fun ⟨z, hz⟩ => ⟨z, eq_of_heq (Sigma.mk.inj hz).2⟩,
      fun ⟨z, hz⟩ => ⟨z, congrArg (Sigma.mk _) hz⟩⟩ (Set.ext_iff.1 hr x)
  · rintro ⟨j, X₀, φ, ψ, hφ, hr, hl, hψ, hd⟩
    obtain rfl := Unique.eq_default j
    refine ⟨X₀, φ, ψ, hφ, hψ, hd, ?_, hl⟩
    ext x
    exact Iff.trans ⟨fun ⟨z, hz⟩ => ⟨z, congrArg (Sigma.mk _) hz⟩,
      fun ⟨z, hz⟩ => ⟨z, eq_of_heq (Sigma.mk.inj hz).2⟩⟩ (Set.ext_iff.1 hr ⟨default, x⟩)

end BManifold
