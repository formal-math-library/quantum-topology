import Canon.Lemmas.SatakeTheory.HeckeKernel.Proofs.ActionGerbe
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ChainEnds
import Canon.Lemmas.SatakeTheory.Tori.OneLabel.Proofs.ShiftedChains

/-!
# Chains through the points of the curve

Let one label act on bundles of a torus with a trivialised line.  Smooth locally there are chains
through every tuple of points of the curve for which the degrees of the last bundle differ from
those of the first as given.

## Main results

* `SatakeTheory.Tori.exists_chain_of_points`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  DerivedGeometry LanglandsTheory LanglandsTheory.Hecke LanglandsSpectral SSet
open LanglandsStatement.HeckeActionOperad SatakeTheory.ModuleFibre SatakeTheory.HeckeKernel

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {r : ℕ}
  {L : StackLine (bunStack X (hopfGroup k H))}
  (t : StackLine.Iso (StackLine.trivial (bunStack X (hopfGroup k H))) L)
  (f : H ≃ₐc[k] AddMonoidAlgebra k (Fin r → ℤ)) (l : Fin r → ℤ) {s : ℕ} (e : Fin 1 → Fin s)

include t f in
/-- **Smooth locally there are chains through every tuple of points of the curve** that shift the
degrees. -/
theorem exists_chain_of_points {A : CommAlgCat.{u} k} (x : Fin s → (testScheme A ⟶ X))
    (p : PrimeSpectrum A) :
    ∃ (a : (curveFibre X (hopfGroup k H) (mapOperation (colourAction.{u + 1} 0 e))).obj)
      (g : A ⟶ a.1.algebra), (∀ i, a.1.points (labelAt a i) = testHom g ≫ x i) ∧
        (∃ d, HasDegrees (coordinate f) d ((cutFunctor (GlobalCut.start _)).obj a) ∧
          HasDegrees (coordinate f) (d + l) ((cutFunctor (finish _)).obj a)) ∧
        g.hom.toRingHom.Smooth ∧ p ∈ Set.range (PrimeSpectrum.comap g.hom.toRingHom) := by
  have := flat_hopfGroup k H
  have := locallyOfFinitePresentation_hopfGroup k H
  let P₀ : BunPoint X (hopfGroup k H) := ⟨A, SchemeTorsor.trivial _ _⟩
  obtain ⟨Q, m, ⟨d, hd⟩, hm, q, rfl⟩ := holdsSmoothLocally_hasDegrees (coordinate f) P₀ p
  let y : ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin s)))).obj :=
    ⟨sqrtSectionPoint t Q, ⟨Q.algebra, fun i => testHom (BunPoint.Hom.map m) ≫ x i.down⟩,
      Iso.refl _, IsHomLift.map (ClassicalPrestack.base k).p (𝟙 _)⟩
  obtain ⟨b, ⟨i⟩, hb⟩ := (exists_chain_ends f t ⟨0⟩ (isStep_colourAction e) (y := y) hd (d + l)).1
  let α : Q.algebra ≅ b.1.chain.algebra :=
    ((squareRootGerbe L).prod (pointsStack X (ULift.{u} (Fin s)))).p.mapIso i
  have hα : i.hom.snd.1 = α.hom :=
    (Category.id_comp _).symm.trans (i.hom.w.symm.trans (Category.comp_id _))
  have key : ∀ (β : Q.algebra ⟶ b.1.chain.algebra) (_ : β = α.hom) (j : Fin s),
      testHom β ≫ testHom (BunPoint.Hom.map m) ≫ x j =
        testHom (BunPoint.Hom.map m ≫ α.hom) ≫ x j := by
    rintro _ rfl j
    rw [PuncturedDiscData.testHom_comp, Category.assoc]
  refine ⟨(forgetCurveRoots L _).obj b, BunPoint.Hom.map m ≫ α.hom, fun j =>
    (congrFun i.hom.snd.2 ⟨j⟩).symm.trans (key _ hα j), ⟨d, hd.of_hom i.hom.fst.point, hb⟩, ?_, ?_⟩
  · exact hm.comp (RingHom.Smooth.of_bijective (CommAlgCat.algEquivOfIso α).bijective)
  · refine ⟨PrimeSpectrum.comap α.inv.hom.toRingHom q, ?_⟩
    have h : (BunPoint.Hom.map m ≫ α.hom) ≫ α.inv = BunPoint.Hom.map m := by
      rw [Category.assoc, α.hom_inv_id, Category.comp_id]
    exact congrArg (fun φ : A ⟶ Q.algebra => PrimeSpectrum.comap φ.hom.toRingHom q) h

end SatakeTheory.Tori
