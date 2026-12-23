import Canon.Lemmas.MainEquivalence.HeckeAtPoints.Proofs.RepresentationSums
import Canon.Lemmas.MainEquivalence.HighestParts.Proofs.ExteriorSums
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.ExteriorClasses

/-!
# Sheaves of representations of a power as sums

The power `(pt/G)ⁿ⁺¹` of the classifying stack of a connected reductive group is a classifying stack
of `Gⁿ⁺¹`.  A sheaf of a representation there is a finite sum of exterior products of sheaves of
irreducible representations of `G`.

## Main results

* `MainEquivalence.exists_exteriorSum`
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial SSet MonoidalCategory InfinityCat DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsTheory SatakeTheory SatakeTheory.RepValue
  LanglandsSpectral.LineBundleMaps
open DerivedGeometry.ClassicalPrestack (animatedPointsMap classifyingHom)

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {W : Prestack k}
  {η : classifyingPoints k H ⟶ W.obj}

/-- **The sheaf of a representation of a power is a finite sum** of exterior products of sheaves of
irreducible representations of the group. -/
theorem exists_exteriorSum (hH : HopfAlgebra.IsReductive k H) (hη : IsClassifyingStack k H η)
    {n : ℕ} {V : PowerRepresentation k H (n + 1)}
    {E : (QCoh (prestackPower W (n + 1)) : SSet.{u + 1}) _⦋0⦌}
    (hE : IsRepresentationSheaf (powerClassifyingMap η (n + 1)) V E) :
    ∃ (m : ℕ) (x : Fin m → (QCoh (prestackPower W (n + 1)) : SSet.{u + 1}) _⦋0⦌)
      (r : ∀ j, Retract (hoObj (x j)) (hoObj E)),
      Nonempty (IsColimit (Cofan.mk (hoObj E) fun j => (r j).i)) ∧
      ∀ j, ∃ (U : Fin (n + 1) → FDComod.{u, u} k H) (c : Fin (n + 1) → SheafClasses W),
        (∀ i, Simple (U i)) ∧ (∀ i, IsRepresentationClass η (degreeZero (U i)) (c i)) ∧
        sheafClass (x j) =
          ∏ i, pullbackClass (ObjectProperty.homMk (powerEval W (n + 1) i)) (c i) := by
  obtain ⟨K, _, _, e, hK⟩ := exists_isClassifyingStack_power hη (n + 1)
  obtain ⟨p, hp⟩ := exists_powerProjections e
  obtain ⟨hf, hM⟩ := exists_sum_exterior hH e hp
  obtain ⟨Ψ, hΨ, hΨ'⟩ := SatakeTheory.MainEquivalence.exists_representationSheaves hK
  obtain ⟨M, φ, hφ⟩ := exists_powerComodule e V
  obtain ⟨m, S, b, U, ⟨hb⟩, ⟨i⟩, hU, hS⟩ := hM M
  obtain ⟨c, hc, -⟩ := exists_representationClass hη
  obtain ⟨χ, hχ, hmul⟩ := exists_representationClass hK
  have hΨχ N : sheafClass (Ψ.obj N).as.as = χ N := by
    obtain ⟨y, hy⟩ := exists_sheafClass_eq (χ N)
    exact (sheafClass_eq_iff.2 (hΨ' N y (hy ▸ hχ N))).trans hy
  obtain ⟨iE⟩ : Nonempty (Ψ.obj M ≅ hoObj E) := by
    obtain ⟨s, x, hs, hx, hx'⟩ := hχ M
    refine hΨ' M E ((?_ : χ M = sheafClass E) ▸ hχ M)
    exact hx.symm.trans (sheafClass_eq_of_sectionMap
      (areNaturallyEquivalentOver_sectionMap_of_isRepresentationSheaf hη
        (isRepresentationSheaf_of_comodule e hs φ hφ hx') hE))
  have h₁ : IsColimit (Cofan.mk M fun j => b.ι j ≫ i.hom) :=
    hb.isColimit.ofIsoColimit (Cofan.ext i fun _ => rfl)
  let r j : Retract (S j) M :=
    { i := b.ι j ≫ i.hom
      r := i.inv ≫ b.π j
      retract := by rw [Category.assoc, i.hom_inv_id_assoc, bicone_ι_π_self] }
  refine ⟨m, fun j => (Ψ.obj (S j)).as.as, fun j => ((r j).map Ψ).trans (.ofIso iE),
    ⟨(isColimitCofanMkObjOfIsColimit Ψ _ _ h₁).ofIsoColimit (Cofan.ext iE fun _ => rfl)⟩,
    fun j => ⟨U j, fun i => c (U j i), hU j, fun i => hc _, ?_⟩⟩
  have hiso {N N' : FDComod.{u, u} k K} (a : N ≅ N') : χ N = χ N' := by
    rw [← hΨχ, ← hΨχ]
    exact sheafClass_eq_iff.2 ⟨Ψ.mapIso a⟩
  obtain ⟨a⟩ := hS j
  refine ((hΨχ _).trans (hiso a)).trans ((map_foldr_ofFn hiso hmul _).trans
    (Finset.prod_congr rfl fun i _ => ?_))
  exact IsRepresentationClass.unique hK (hχ _)
    ((hc (U j i)).pullbackClass (isInducedClassifyingMap_powerEval η e hp i))

end MainEquivalence

end
