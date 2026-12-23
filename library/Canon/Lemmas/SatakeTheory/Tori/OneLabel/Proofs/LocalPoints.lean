import Canon.Lemmas.LanglandsTheory.ChartDetect.SectionCover
import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.FrameDetection
import Canon.Lemmas.LanglandsSpectral.HK.DiscStages

/-!
# Rational points of the local Hecke space have trivialisations

Over an algebraically closed field the first bundle of a chain on a disc has a trivialisation.  So
every rational point of the local Hecke space of a colour with one label is the image of a point of
the Grassmannian.

## Main results

* `SatakeTheory.Tori.exists_disc_section`: torsors on discs have sections.
* `SatakeTheory.Tori.exists_grassmannianParts_eq`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits SSet InfinityCat DerivedGeometry
open ClassicalLanglands LanglandsStatement LanglandsTheory

namespace SatakeTheory.Tori

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Torsors on the disc around a rational point have sections.** -/
theorem exists_disc_section (D : PuncturedDiscData X) (hD : D.punctured = ∅)
    (e : k ≃ₐ[k] D.algebra)
    (P : SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj D))) :
    ∃ s : testScheme (PuncturedDiscData.functionsFunctor.obj D) ⟶ P.tot, s ≫ P.proj = 𝟙 _ := by
  have : IsDomain D.algebra := e.symm.toMulEquiv.isDomain _
  have : Algebra.FiniteType k D.algebra := Algebra.FiniteType.equiv inferInstance e
  obtain ⟨A, _, _, _, _, i, -, -, hs⟩ := exists_section_after_cover D hD P
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  obtain ⟨z, -⟩ := exists_algHom_ker_eq (k := k) m
  obtain ⟨s, hs⟩ := hs D (𝟙 D) hD (e.toAlgHom.comp z) (AlgHom.ext fun a => by
    rw [← e.apply_symm_apply a, show e (e.symm a) = algebraMap k _ _ from e.commutes _]
    exact (AlgHom.commutes _ _).trans (AlgHom.commutes _ _).symm)
  exact ⟨s, hs.trans (by rw [CategoryTheory.Functor.map_id, PuncturedDiscData.testHom_id])⟩

/-- **Rational points of the local Hecke space come from the Grassmannian.** -/
theorem exists_grassmannianParts_eq [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) (w : (colourSpace k H X 0) _⦋0⦌)
    (e : k ≃ₐ[k] (colourSpaceChain w).chain.algebra) :
    ∃ y : (Prestack.dgPoints (ClassicalPrestack.deRham (grassmannianGerbe k H X 0)) :
      SSet.{u + 1}) _⦋0⦌, (grassmannianParts k H X 0).app _ y = w := by
  have hb := colourSpaceChain_base w
  have ho : (colourSpaceChain w).chain.operation =
      FactorisationOperation.identity (FactorisationColour.whole 0 true) := congrArg Prod.fst hb
  have hh : (FactorisationOperation.colour (colourSpaceChain w).chain.operation).isHecke = true :=
    ho ▸ rfl
  obtain ⟨s, hs⟩ := exists_disc_section ((colourSpaceChain w).chain.discOn Set.univ)
    (LanglandsSpectral.discOn_punctured _) e
    ((colourSpaceChain w).chain.torsor ((ChainPoint.startNode hh).around Set.univ))
  let G : RootedGrassmannianPoint k H X 0 := ⟨colourSpaceChain w, ho, s, hs⟩
  obtain ⟨y, hy₁, hy₂⟩ := InfinityCat.exists_app_of_isPullback (Δ := op ⦋0⦌)
    (ClassicalPrestack.isPullback_classicalPoints (grassmannianGerbe k H X 0))
    (ComposableArrows.mk₀ ⟨G, Grassmannian.hasBaseChanges_point hH G⟩ :
      (nerve (grassmannianGerbe k H X 0).obj) _⦋0⦌)
    (algebrasOf ((colourSpacePoints k H X 0).app _ w))
    (ComposableArrows.ext₀ (congrArg Prod.snd hb))
  refine ⟨y, colourSpace_ext ((grassmannianParts_chains y).trans (ComposableArrows.ext₀ ?_))
    ((grassmannianParts_algebra y).trans hy₂)⟩
  exact congrArg (fun c : ComposableArrows (grassmannianGerbe k H X 0).obj 0 => (c.obj 0).obj.point)
    hy₁

end SatakeTheory.Tori

end
