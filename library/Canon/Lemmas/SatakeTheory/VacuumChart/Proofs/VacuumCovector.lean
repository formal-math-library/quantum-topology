import Canon.Lemmas.SatakeTheory.HiggsCovectors.Proofs.Crystals
import Canon.Lemmas.SatakeTheory.VacuumChart.SliceValues

/-!
# Vacuum covectors on the vacuum chart

A chart around an affine space that maps to the bundles with a fixed torus bundle sees the covectors
that are the differential of a function of these bundles: if the function is linear on the affine
space, then the values on the coordinates of positive weight are its coefficients.

## Main result

* `SatakeTheory.MainEquivalence.exists_isCharacteristic_of_isDifferentialAlong`: the covectors of a
  crystal.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement ClassicalLanglands
open DerivedGeometry DerivedGeometry.ClassicalPrestack TensorProduct BunUnipotent
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {P : Pinning k H Λ} {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {F : SchemeTorsor P.toBorelTorus.torusGroup X}
  {L : StackLine (bunStack X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))}
  {V : ModuleCat.{u} k} [Module.Invertible k V]
  (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P.toBorelTorus X F) V).tensor
    (StackLine.constant (bunUnipotentStack P.toBorelTorus X F) V))
      (L.pullback (bunUnipotentToBunGroup P.toBorelTorus X F)))
  {n m : ℕ} {a₀ : BunUnipotentPoint P.toBorelTorus X F}
  (S : SliceChart (squareRootGerbe L)
    ((rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i).obj a₀) n)
  (ha₀ : ∀ a : BunUnipotentPoint P.toBorelTorus X F, ∃ (b : BunUnipotentPoint P.toBorelTorus X F)
    (m₁ : a ⟶ b) (m₀ : a₀ ⟶ b) (x : Fin m → b.borel.algebra), IsFreeExtension m₁.borel.map x ∧
      ∀ {y : BunUnipotentPoint P.toBorelTorus X F} (f₁ : a ⟶ y) (f₀ : a₀ ⟶ y),
        ∃! t : b ⟶ y, m₁ ≫ t = f₁ ∧ m₀ ≫ t = f₀)
  {ψ : (bunUnipotentStack P.toBorelTorus X F).toBasedCategory ⥤ᵇ (affineLine k).toBasedCategory}
  {c : Fin n → k} (hψ : lineValue ψ a₀ =
    ∑ j, c j • ((squareRootGerbe L).p.map S.slice).hom (S.coordinates.coord j))
  {N : StableHomotopy (isStableCategory_qcoh (squareRootGerbe L).deRham)} {K : Type u} [Field K]
  [Algebra k K] {α : K →ₐ[k] End N}

include ha₀ hψ

/-- **A vacuum covector of a crystal** gives one on the vacuum chart. -/
theorem exists_isCharacteristic_of_isDifferentialAlong {z : (squareRootGerbe L).obj}
    {ζ : Covector z} (hζ : IsCovectorOf α ζ)
    (h : ζ.IsDifferentialAlong (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i) ψ) :
    haveI := S.smooth
    ∃ (r : ℤ) (E : Type u) (_ : Field E) (q : K ⊗[k] (squareRootGerbe L).p.obj S.point →+* E)
      (η : Fin n → E), S.coordinates.IsCharacteristic (chartAction α S.coordinates r) q η ∧
        ∀ l, if 0 < S.weight l then η l = q (algebraMap k _ (c l)) else
          q (1 ⊗ₜ S.coordinates.coord l) = 0 := by
  obtain ⟨hz, -, χ, hχ⟩ := hζ
  obtain ⟨b, m', -, hb⟩ := h
  obtain ⟨b', m₁, m₀, x, hx, -⟩ := ha₀ b
  -- a map from the affine space
  obtain ⟨e, ⟨he, -⟩, -⟩ := hx b.borel.algebra (𝟙 _) 0
  obtain ⟨t, -, ht⟩ := (bunUnipotentStack P.toBorelTorus X F).exists_factor m₁ (𝟙 b) e he.symm
  let g := (rootSection (bunUnipotentToBunGroup P.toBorelTorus X F) i).map (m₀ ≫ t) ≫ m'
  have := S.smooth
  have := hz.isDomain
  obtain ⟨_, r, h1⟩ := (isCharacteristic_iff (hasFibreProducts_squareRootGerbe_bunStack L) hz
    S.hasInfinitesimalLifting S.coordinates (S.slice ≫ g)).1 hχ
  refine ⟨r, _, hz.toField, _, _, h1, fun l => ?_⟩
  split_ifs with hl
  · exact (S.coordinates_eq g (fun D => (hb _ D).trans (congrArg D.1 hψ)) hl).trans
      (AlgHom.commutes (Algebra.TensorProduct.productMap χ _) (c l)).symm
  · refine (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).trans ?_
    rw [map_one, one_mul]
    exact S.map_coord_eq_zero g (not_lt.1 hl)

end SatakeTheory.MainEquivalence

end
