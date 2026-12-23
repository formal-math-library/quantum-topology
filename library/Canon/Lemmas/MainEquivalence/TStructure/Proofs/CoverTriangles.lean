import Canon.Lemmas.MainEquivalence.Crystals.Proofs.OpenCover
import Canon.Lemmas.MainEquivalence.TStructure.LiftedTriangles
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.UniversalCovers

/-!
# Triangles of crystals on covers of loci

Crystals supported in a locus are in a distinguished triangle, the first one after a shift, if their
pullbacks to a cover of the locus are.

## Main results

* `SatakeTheory.IsLocusCover.exists_distTriang`
-/

universe u

open CategoryTheory Limits DerivedGeometry Pretriangulated
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory

open OneLabel MainEquivalence

/-- Pullback of crystals is exact. -/
theorem MainEquivalence.exists_isTriangulated_pullbackCrystals {k : Type u} [Field k] [CharZero k]
    {X Y : ClassicalPrestack k} (F : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    ∃ _ : (pullbackCrystals F).CommShift ℤ, (pullbackCrystals F).IsTriangulated :=
  FurtherTheory.StableHomotopy.exists_isTriangulated_map.{u, u + 1}
    (Prestack.preservesSmallColimits_underlyingPullback_field _)

variable {k : Type u} [Field k] [CharZero k] {S P Q : ClassicalPrestack k}
  {Φ : S.toBasedCategory ⥤ᵇ P.toBasedCategory} {Ψ : S.toBasedCategory ⥤ᵇ Q.toBasedCategory}
  {O : ObjectProperty P.obj}

/-- A supported crystal is zero if its pullback to a cover is the pullback of a zero one. -/
theorem IsLocusCover.isZero_of_iso (h : IsLocusCover Φ {x | O x})
    {M : StableHomotopy (isStableCategory_qcoh P.deRham)} (hM : ZeroOver {x | O x} M)
    {N : StableHomotopy (isStableCategory_qcoh Q.deRham)}
    (e : Nonempty ((pullbackCrystals Φ).obj M ≅ (pullbackCrystals Ψ).obj N)) (hN : IsZero N) :
    IsZero M := by
  obtain ⟨_, _⟩ := exists_isTriangulated_pullbackCrystals Φ
  obtain ⟨_, _⟩ := exists_isTriangulated_pullbackCrystals Ψ
  exact (IsZero.iff_id_eq_zero M).2 ((h.bijective_crystalPullback_map hM M).1
    ((((pullbackCrystals Ψ).map_isZero hN).of_iso e.some).eq_of_src
      ((pullbackCrystals Φ).map (𝟙 M)) ((pullbackCrystals Φ).map 0)))

/-- **Triangles of supported crystals are seen on covers of the locus.** -/
theorem IsLocusCover.exists_distTriang (h : IsLocusCover Φ {x | O x})
    (hO : ∀ {a b : P.obj}, (a ⟶ b) → O a → O b)
    {A B D : StableHomotopy (isStableCategory_qcoh P.deRham)} (hA : ZeroOver {x | O x} A)
    (hB : ZeroOver {x | O x} B) (hD : ZeroOver {x | O x} D)
    {A' B' D' : StableHomotopy (isStableCategory_qcoh Q.deRham)}
    (a : Nonempty ((pullbackCrystals Φ).obj A ≅ (pullbackCrystals Ψ).obj A'))
    (b : Nonempty ((pullbackCrystals Φ).obj B ≅ (pullbackCrystals Ψ).obj B'))
    (d : Nonempty ((pullbackCrystals Φ).obj D ≅ (pullbackCrystals Ψ).obj D')) {n : ℤ}
    (hT : ∃ (f : A'⟦n⟧ ⟶ B') (g : B' ⟶ D') (h : _), Triangle.mk f g h ∈ distTriang _) :
    ∃ (f : A⟦n⟧ ⟶ B) (g : B ⟶ D) (h : _), Triangle.mk f g h ∈ distTriang _ := by
  obtain ⟨_, _⟩ := exists_isTriangulated_pullbackCrystals Φ
  obtain ⟨_, _⟩ := exists_isTriangulated_pullbackCrystals Ψ
  obtain ⟨_, _⟩ := exists_isTriangulated_pullbackCrystals (ClassicalPrestack.restrictPointsι P O hO)
  exact exists_distTriang_of_map_iso (pullbackCrystals Φ) (restrictCrystals O hO)
    (pullbackCrystals Ψ) (fun Y hX => h.bijective_crystalPullback_map
      ((isZero_restrictCrystals_iff hO).1 hX) Y) ((isZero_restrictCrystals_iff hO).2 hA)
        ((isZero_restrictCrystals_iff hO).2 hB) ((isZero_restrictCrystals_iff hO).2 hD) a.some
          b.some d.some hT

end SatakeTheory
