import Canon.Other.Proofs.Lemmas.Manifold.Graph.Meridians
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MeridianLiftRelations
import Canon.Other.Proofs.Lemmas.Topology.GluedCohomology
import Canon.Other.Proofs.QuantumInvariant.CGP.PhaseCharacter

/-!
# The phase character of a class on the exterior of a surgery

A complex over the complement of a link, mapped to the surgery by a map homotopic to the exterior
map, sees the phase character of a class as the character with the values `exp (π i a)` on the
meridians, for any lifts `a` of the values of the class there.

## Main results

* `Canon.SpatialFramedLink.IsMeridianLift.phaseCharacter_eq_exp`
-/

noncomputable section

open Set Topology Complex
open scoped Manifold ContDiff

namespace Canon.SpatialFramedLink

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : ManifoldOrientation (𝓡 3) M} {F : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M} {X : Type} [TopologicalSpace X]

/-- The phase character of a class takes a loop to `exp (2 u i)` to the powers of its linking
numbers, `u i` half `π i` times the lift at the meridian `i`. -/
theorem IsMeridianLift.phaseCharacter_eq_exp
    {c : singularHomology 1 M →+ ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)}
    {a : Fin F.numComponents → ℂ} (ha : F.IsMeridianLift ψ c a)
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (g : F.toLink.IsSurgeryGluing o τ ψ σ) {ι : C(X, M)} {j : C(X, ↥(F.toLink.sphereImage)ᶜ)}
    (hι : ι.Homotopic (g.exteriorMap.comp j)) (x : X) (γ : FundamentalGroup X x) :
    ((phaseCharacter (c.comp (hurewiczHom (ι x)))).comp
        (MonoidAlgebra.mapDomainRingHom ℤ (Abelianization.map (FundamentalGroup.map ι x))))
      (MonoidAlgebra.of ℤ _ (Abelianization.of γ)) =
      exp (2 * ∑ i, ((F.toLink.angleHom (j x) (FundamentalGroup.map j x γ)).toAdd i : ℂ) *
        (Real.pi * I * a i / 2)) := by
  have hclass : c.comp (hurewiczHom (ι x)) (Additive.ofMul
      (Abelianization.map (FundamentalGroup.map ι x) (Abelianization.of γ))) =
        QuotientAddGroup.mk (∑ i,
          ((F.toLink.angleHom (j x) (FundamentalGroup.map j x γ)).toAdd i : ℂ) * a i) := by
    obtain ⟨p, rfl⟩ : ∃ p, FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) = γ :=
      (Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath γ)).imp fun p hp =>
        congrArg FundamentalGroup.fromPath hp
    show c (hurewiczHom (ι x) (abelianizedClass (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (p.map ι.continuous))))) = _
    rw [← singularHomologyMap_hurewiczHom_loop ι p,
      Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic hι,
      singularHomologyMap_hurewiczHom_loop (g.exteriorMap.comp j) p]
    refine (ha.apply_exteriorMap hτ g (j x)
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.map j.continuous)))).trans ?_
    rw [QuotientAddGroup.mk_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
    rfl
  show phaseCharacter _ (MonoidAlgebra.mapDomain _ (MonoidAlgebra.single _ 1)) = _
  rw [MonoidAlgebra.mapDomain_single]
  simp only [phaseCharacter, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MonoidAlgebra.lift_single,
    one_smul]
  show ((Additive.toMul (phase (c.comp (hurewiczHom (ι x)) (Additive.ofMul _))) : ℂˣ) : ℂ) = _
  rw [hclass]
  show exp (Real.pi * I * _) = _
  rw [Finset.mul_sum, Finset.mul_sum]
  exact congrArg exp (Finset.sum_congr rfl fun i _ => by ring)

end Canon.SpatialFramedLink

end
