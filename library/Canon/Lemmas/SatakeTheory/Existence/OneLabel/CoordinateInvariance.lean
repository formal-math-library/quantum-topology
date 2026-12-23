import Canon.LanglandsStatement.Satake.ConvolutionStructure
import Canon.Lemmas.LanglandsStatement.Satake.SystemBiproducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.CoordinateTranslation
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.JetPoints

/-!
# Satake modules are invariant under changes of coordinate

The jets of changes of coordinate and arcs act on the lattice ambient, and `IC_m` is invariant under
them; so is every finite sum of such modules.

## Main results

* `LanglandsStatement.MatrixRealisation.IsIntersectionCohomology.isInvariantAlong_discJetAction`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry SatakeTheory.OneLabel

namespace LanglandsStatement.MatrixRealisation

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H) {N : ℕ} {m : X →+ ℤ}

include hG

/-- **`IC_m` is invariant under changes of coordinate and arcs.** -/
theorem IsIntersectionCohomology.isInvariantAlong_discJetAction {K : Type u} [CommRing K]
    [Algebra k K] [Algebra.Smooth k K] [IsDomain K] (ε : K →ₐ[k] k) (g : DiscJet k H K (2 * N))
    {M : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    (hm : P.IsDominant m) (hM : ρ.IsIntersectionCohomology P N m M) :
    IsInvariantAlong (ρ.discJetAction N g) (ρ.ambientProjection N K) M := by
  have : Algebra.Smooth k H := hG.1
  refine IsIntersectionCohomology.isInvariantAlong_familyAction hG P ρ ε
    (preimage_familyAction_schubertCell P ρ fun φ z hz => ?_) hm hM
  have h := discJetTranslation_mem_schubertCell_iff hG P ρ hm (DiscJet.map φ g) hz
  simp only [discJetTranslation, discJetMatrix_map] at h
  exact h

attribute [local instance] smooth_latticeAmbient

/-- From some level on the members of a finite sum of objects `IC_m` are invariant under changes of
coordinate and arcs. -/
theorem exists_isInvariantAlong_discJetAction {A : ρ.SatakeCategory P}
    (hA : ρ.IsSumOfIntersectionCohomology P A) :
    ∃ a, ∀ n, a ≤ n → ∀ (K : CommAlgCat.{u} k) [Algebra.Smooth k K] [IsDomain K] (_ : K →ₐ[k] k)
      (g : DiscJet k H K (2 * n)),
        IsInvariantAlong (ρ.discJetAction n g) (ρ.ambientProjection n K)
          (StableSystem.obj A.obj n) := by
  let S := StableSystemCat k fun n => pushforwardDModule (ρ.ambientInclusion n k)
  let Q : ObjectProperty S := fun B => ∃ a, ∀ n, a ≤ n → ∀ (K : CommAlgCat.{u} k)
    [Algebra.Smooth k K] [IsDomain K] (_ : K →ₐ[k] k) (g : DiscJet k H K (2 * n)),
      IsInvariantAlong (ρ.discJetAction n g) (ρ.ambientProjection n K) (StableSystem.obj B n)
  have : Limits.HasFiniteBiproducts S := StableSystemCat.hasFiniteBiproducts
  have : Q.IsClosedUnderIsomorphisms := ⟨fun e ⟨a, ha⟩ => by
    obtain ⟨b, hb⟩ := StableSystemCat.exists_iso_of_iso e
    exact ⟨max a b, fun n hn K _ _ ε g => (ha n ((le_max_left _ _).trans hn) K ε g).of_iso
      (hb n ((le_max_right _ _).trans hn)).some⟩⟩
  have : Q.ContainsZero := ⟨_, StableSystemCat.isZero_zeroSystem (R := k), 0, fun n _ _ _ _ _ _ =>
    isInvariantAlong_of_zero _ _ (Limits.isZero_zero _)⟩
  have : Q.IsClosedUnderBinaryProducts := .mk' fun M hM => by
    obtain ⟨F, hF⟩ := hM
    obtain ⟨a, ha⟩ := hF ⟨.left⟩
    obtain ⟨b, hb⟩ := hF ⟨.right⟩
    have h : Q (StableSystemCat.biprodBicone (F.obj ⟨.left⟩) (F.obj ⟨.right⟩)).pt :=
      ⟨max a b, fun n hn K _ _ ε g => (ha n ((le_max_left _ _).trans hn) K ε g).biprod
        (hb n ((le_max_right _ _).trans hn) K ε g)⟩
    exact Q.prop_of_iso ((StableSystemCat.isBilimitBiprodBicone _ _).isLimit.conePointUniqueUpToIso
      (Limits.limit.isLimit _) ≪≫
        (Limits.HasLimit.isoOfNatIso (Limits.diagramIsoPair F)).symm) h
  have : Q.IsClosedUnderFiniteProducts := .mk'
  obtain ⟨r, l, B, hB, b, rfl, ⟨hb⟩⟩ := hA
  let ι := (ρ.IsSatakeSystem P).ι
  exact Q.prop_of_isLimit_fan (Limits.isBilimitOfPreserves ι hb).isLimit fun i => by
    obtain ⟨a, ha⟩ := (hB i).2
    exact ⟨a, fun n hn K _ _ ε g => IsIntersectionCohomology.isInvariantAlong_discJetAction hG P ρ
      ε g (hB i).1 (ha n hn)⟩

end LanglandsStatement.MatrixRealisation

end
