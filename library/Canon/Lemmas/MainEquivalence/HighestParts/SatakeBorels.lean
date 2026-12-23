import Canon.Lemmas.LanglandsTheory.CartanPosition.Position
import Canon.Lemmas.LanglandsStatement.DualClassifyingStack
import Canon.Lemmas.LanglandsStatement.GrassmannianGerbe.Fibre
import Canon.Lemmas.MainEquivalence.HighestParts.WeylWeights

/-!
# Satake functors and Borel subgroups

A Satake functor for dual pinnings of a group and its dual group is one for all other dual pinnings
with the same tori.

## Main result

* `SatakeTheory.MainEquivalence.isSatakeMap_of_isDual`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement LanglandsTheory DerivedGeometry
  InfinityCat ClassicalLanglands Simplicial

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H A : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing A] [HopfAlgebra k A]
  [ConnectedSpace (PrimeSpectrum A)] (hH : HopfAlgebra.IsReductive k H)
  (hA : HopfAlgebra.IsReductive k A) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P Q : Pinning k H Λ} {Pd Qd : Pinning k A (Module.Dual ℤ Λ)}
  (hP : P.IsDual Pd) (hQ : Q.IsDual Qd) (ht : Q.torus = P.torus) (htd : Qd.torus = Pd.torus)

include hH hA hP hQ ht htd

/-- **Satake functors do not depend on the Borel subgroups.** -/
theorem isSatakeMap_of_isDual [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {BG : Prestack k} {η : classifyingPoints k A ⟶ BG.obj}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S) :
    IsSatakeMap Q.toBorelTorus Qd.toBorelTorus η S := by
  obtain ⟨w, hw, hdom, hle, hwt⟩ := exists_weylEquiv hH hA hP hQ ht htd
  have hpos (B : RootedGrassmannianPoint k H X 0) (l : Λ →+ ℤ) :
      B.HasPosition Q.toBorelTorus l ↔ B.HasPosition P.toBorelTorus (w l) := by
    have h₁ : B.HasPosition Q.toBorelTorus l ↔ B.HasPosition P.toBorelTorus l := by
      have (R : CommAlgCat.{u} k) (v : (R : Type u)ˣ) :
          GrassmannianPoint.cocharacterPoint Q.toBorelTorus l v =
            GrassmannianPoint.cocharacterPoint P.toBorelTorus l v := by
        rw [GrassmannianPoint.cocharacterPoint, BorelTorus.cocharacterHom, ht]
        rfl
      simp only [RootedGrassmannianPoint.HasPosition, GrassmannianPoint.HasPosition, this]
    refine h₁.trans ?_
    by_cases hB : Function.Bijective (algebraMap k B.point.chain.algebra)
    · obtain ⟨g, hg⟩ := exists_loop_hasPosition_iff P.toBorelTorus B hB
      obtain ⟨a, ha⟩ := hw l
      rw [hg, hg, ha]
      refine ⟨fun ⟨c, d, h⟩ => ⟨c * a⁻¹, a * d, ?_⟩, fun ⟨c, d, h⟩ => ⟨c * a, a⁻¹ * d, ?_⟩⟩
      · rw [h]
        simp only [map_mul, map_inv]
        group
      · rw [h]
        simp only [map_mul, map_inv]
        group
    · have h₂ {l : Λ →+ ℤ} (h : B.HasPosition P.toBorelTorus l) : False := by
        obtain ⟨e, -⟩ := h
        refine hB ?_
        have := (CommAlgCat.algEquivOfIso e).symm.bijective
        exact (congrArg Function.Bijective (funext fun c =>
          (CommAlgCat.algEquivOfIso e).symm.commutes c)).mp this
      exact iff_of_false h₂ h₂
  have horb (x : testScheme (CommAlgCat.of k k) ⟶ X) (l : Λ →+ ℤ) :
      pointsOver x (orbitPoints Q.toBorelTorus x l) =
        pointsOver x (orbitPoints P.toBorelTorus x (w l)) := by
    ext B
    rw [mem_pointsOver_orbitPoints, mem_pointsOver_orbitPoints, hdom, hpos]
  have hcl (x : testScheme (CommAlgCat.of k k) ⟶ X) (l : Λ →+ ℤ) :
      pointsOver x (orbitClosurePoints Q.toBorelTorus x l) =
        pointsOver x (orbitClosurePoints P.toBorelTorus x (w l)) := by
    ext B
    rw [mem_pointsOver_orbitClosurePoints, mem_pointsOver_orbitClosurePoints, hdom]
    refine and_congr_right fun _ => Iff.trans (exists_congr fun μ => ?_) w.surjective.exists.symm
    rw [hle, horb]
  obtain ⟨h₁, h₂, h₃, h₄, h₅, ⟨-, -, -, hη⟩, h₆⟩ := hS
  refine ⟨h₁, h₂, h₃, fun V μ F hV hμ hF hM x => ?_, fun V F hV hV' hF hM x => ?_,
    hQ.isDualClassifyingStack hH hA hη, h₆⟩
  · obtain ⟨h, h', h'', h'''⟩ := h₄ V _ F hV (hwt V μ.toAddMonoidHom hμ) hF hM x
    refine ⟨(hdom _).1 h, h', ?_, ?_⟩
    · rw [hcl]
      exact h''
    · rw [pointsOver_sdiff, hcl, horb, ← pointsOver_sdiff]
      exact h'''
  · obtain ⟨B, hB, h⟩ := h₅ V F hV hV' hF hM x
    refine ⟨B, ?_, h⟩
    rw [horb, map_zero]
    exact hB

end SatakeTheory.MainEquivalence

end
