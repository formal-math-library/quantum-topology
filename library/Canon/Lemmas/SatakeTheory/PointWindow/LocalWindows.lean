import Canon.Lemmas.SatakeTheory.PointWindow.FibrePoints
import Canon.Lemmas.SatakeTheory.PointWindow.FibreWindow
import Canon.Lemmas.SatakeTheory.PointWindow.LiftedPoints

/-!
# The window of a level is smooth locally onto the part of the level

For a connected reductive group over an algebraically closed field a point of the part of level `N`
of the lattice ambient with values in a reduced algebra is smooth locally that of a point of level
`N` of the fibre of the Grassmannian with roots at a rational point.

## Main results

* `SatakeTheory.OneLabel.exists_hom_fibreWindow`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement HopfAlgebra
open DerivedGeometry Opposite
open SatakeTheory.PointFibre (ratPoint pointClass)

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [Algebra.FinitePresentation k H]
  (hH : IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : BorelTorus k H Λ) {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : testScheme (CommAlgCat.of k k) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))} (ht : IsUniformizerAt (ratPoint x) t)
  {ρ : MatrixRealisation k H} {N : ℕ}

include hH P

/-- **Points of the part of a level come from the fibre smooth locally.** -/
theorem exists_hom_fibreWindow (a : (ClassicalPrestack.ofFunctor
      ((Scheme.schemePoints (.of k)).obj (ρ.latticeAmbient N k))).obj)
    (hR : _root_.IsReduced a.1)
    (hT : Set.range (show (algSpec (.of k)).obj (op a.1) ⟶ ρ.latticeAmbient N k from a.2).left ⊆
      closure (ρ.levelPoints N Set.univ)) (p : PrimeSpectrum a.1) :
    ∃ (b : (levelFibre ht ρ N).obj) (m : a ⟶ (fibreWindow ht ρ N).obj b),
      m.1.hom.toRingHom.Smooth ∧ p ∈ Set.range (PrimeSpectrum.comap m.1.hom.toRingHom) := by
  let s : (algSpec (.of k)).obj (op a.1) ⟶ ρ.latticeAmbient N k := a.2
  obtain ⟨f, hf, g, hg, e⟩ := exists_loop_of_point hH P (Over.w s) hT p
  let S := CommAlgCat.of k (Localization.Away f)
  let i : a.1 ⟶ S := CommAlgCat.ofHom (IsScalarTower.toAlgHom k a.1 (Localization.Away f))
  obtain ⟨q, rfl⟩ : p ∈ Set.range (PrimeSpectrum.comap (algebraMap a.1 (Localization.Away f))) := by
    rw [PrimeSpectrum.localization_away_comap_range _ f]
    exact hf
  obtain ⟨b, φ, hφ, ⟨r, rfl⟩, hb⟩ := exists_fibrePoint_of_loop hH ht (R := S) g q
  have hc : IsLoopClass ρ N (loopTorsorClass k H S g) := ⟨g, hg, rfl⟩
  have hw : (algSpec (.of k)).map i.op ≫ s = classWindow hc :=
    Over.OverMorphism.ext (e.symm.trans (classWindow_left hc hg rfl).symm)
  have hb' : (fibreClass ht).level ρ N b := (congrArg (IsLoopClass ρ N) hb).mpr (hc.map φ)
  have h : (algSpec (.of k)).map (i ≫ φ).op ≫ s = classWindow hb' := by
    rw [op_comp, Functor.map_comp, Category.assoc, hw, map_classWindow]
    exact (classWindow_eq_iff _ _).2 hb.symm
  refine ⟨⟨b, hb'⟩, ⟨i ≫ φ, h⟩, ?_, r, rfl⟩
  exact (RingHom.smooth_algebraMap.2
    (inferInstanceAs (Algebra.Smooth a.1 (Localization.Away f)))).comp hφ

end SatakeTheory.OneLabel

end
