import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Presentation
import Canon.Lemmas.LanglandsSpectral.HK.BundleSectionsBaseChange
import Canon.Lemmas.LanglandsStatement.Whittaker.RhoTorsorExists
import Canon.Lemmas.MainEquivalence.CurveClasses.ConstantDegree
import Canon.Lemmas.StatementNotions.AmpleLineBundle.NonvanishingLocus

/-!
# The degrees of the torus bundle `ρ(ω)`

The torus bundle `ρ(ω)` on a curve is the push-out of a line of degree `g` along the sum `2ρ` of the
positive coroots.  So the degree of its line for a character `χ` is `g ⟨χ, 2ρ⟩`, also on the fibres
of a constant family.

## Main results

* `LanglandsStatement.exists_mk_integralPower_eq`: the class of a power is the power of the class.
* `LanglandsStatement.IsRhoTorsor.hasFibreDegree`: the degrees of `ρ(ω)`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands HopfAlgebra BunUnipotent.Cospan

namespace LanglandsStatement

/-- The class of a power is the power of the class. -/
theorem exists_mk_integralPower_eq {Y : Scheme.{u}} {M : Y.Modules} (hM : M.IsInvertible) (n : ℤ) :
    ∃ h, Scheme.LineClass.mk (integralPower M n) h = Scheme.LineClass.mk M hM ^ n := by
  obtain n | n := n
  · obtain ⟨h, e⟩ := StatementNotions.exists_mk_tensorPower_eq hM n
    exact ⟨h, e.trans (zpow_natCast _ n).symm⟩
  · obtain ⟨h, e⟩ := StatementNotions.exists_mk_tensorPower_eq hM.dual (n + 1)
    exact ⟨h, by rw [zpow_negSucc, ← inv_pow, Scheme.LineClass.inv_mk]; exact e⟩

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {P : BorelTorus k H Λ}
  {θ : X.left.Modules} {F : SchemeTorsor P.torusGroup X}

/-- **The degrees of the bundle `ρ(ω)`** in a constant family. -/
theorem IsRhoTorsor.hasFibreDegree (hF : IsRhoTorsor P θ F) {g : ℤ}
    (hθ : θ.HasLineDegree X.hom g) (A : CommAlgCat.{u} k) (χ : Λ) :
    HasFibreDegree ((F.pullback (fst X (affineBase A))).associatedBundle (FDComod.character k χ))
      ((g • ∑ᶠ l ∈ P.positiveCoroots, (l : Λ →+ ℤ)) χ) := by
  obtain ⟨-, -, hL, -⟩ := id hθ
  obtain ⟨i⟩ := hF χ
  obtain ⟨hn, e⟩ := exists_mk_integralPower_eq hL (∑ᶠ l ∈ P.positiveCoroots, l χ)
  have h : Autoduality.IsDegreeClass (Scheme.LineClass.along (fst X (affineBase A))
    (Scheme.LineClass.mk θ hL)) g := ⟨_, hL.pullback _, rfl, hθ.hasFibreDegree _⟩
  have h₁ := (h.zpow (∑ᶠ l ∈ P.positiveCoroots, l χ)).hasFibreDegree (hL := hn.pullback _)
    ((congrArg (Scheme.LineClass.along _) e).trans (map_zpow _ _ _))
  let m := SchemeTorsor.MapOver.ofPullback F (fst X (affineBase A))
  have := LanglandsSpectral.isIso_pullbackComparison m (FDComod.character k χ)
  have h₂ := h₁.of_iso ((Scheme.Modules.pullback (fst X (affineBase A)).left).mapIso i.symm ≪≫
    asIso (LanglandsSpectral.pullbackComparison m (FDComod.character k χ)))
  rwa [AddMonoidHom.smul_apply, smul_eq_mul, mul_comm, ← AddMonoidHom.eval_apply_apply,
    (AddMonoidHom.eval χ).map_finsum_mem (fun l => l) (finite_positiveCoroots P)]

end LanglandsStatement

end
