import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartModule
import Canon.Lemmas.MainEquivalence.Scaling.EulerEigenvectors

/-!
# Euler eigenvectors of crystals on scaled charts

Let a point of a prestack have a smooth algebra with weighted coordinates. If scaling them by a new
parameter does not change the point, the modules of all crystals at this point are spanned by
eigenvectors of the Euler operator.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.iSup_eigenspace_eulerEnd_chartModule`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry LaurentPolynomial
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k}

/-- The modules of a crystal on two charts with a smooth map between them are inverse images. -/
theorem isInverseImage_chartModule {w b : X.obj} [Algebra.Smooth k (X.p.obj w)]
    [Algebra.Smooth k (X.p.obj b)] (g : w ⟶ b) (hg : (X.p.map g).hom.toRingHom.Smooth)
    (F : StableHomotopy (isStableCategory_qcoh X.deRham)) :
    SmoothCrystals.IsInverseImage (X.p.map g).hom ((chartModule w).obj F)
      ((chartModule b).obj F) := by
  obtain ⟨i⟩ := nonempty_chartModule_iso g hg
  exact ⟨i.app F⟩

/-- **The modules of crystals on scaled charts are spanned by Euler eigenvectors.** -/
theorem iSup_eigenspace_eulerEnd_chartModule {w b : X.obj} [Algebra.Smooth k (X.p.obj w)]
    {i s : w ⟶ b} (e : (X.p.obj w)[T;T⁻¹] ≃ₐ[k] X.p.obj b) (hi : ∀ r, (X.p.map i).hom r = e (C r))
    {a : X.p.obj w →ₐ[k] (X.p.obj w)[T;T⁻¹]} (hs : ∀ r, (X.p.map s).hom r = e (a r))
    (ha : ∀ r, eval₂ (.id _) 1 (a r) = r) {d : ℕ} {c : CoordinateSystem k (X.p.obj w) (Fin d)}
    {A : Type*} [CommRing A] [Algebra A (X.p.obj w)]
    [Algebra A (differentialOperators k (X.p.obj w))]
    (W : c.differentialFrame.WeightedCoordinates A) {n : ℤ} (hn : n ≠ 0)
    (hW : ∀ j, a (W.coord j) = .single (n * W.weight j) (W.coord j))
    (F : StableHomotopy (isStableCategory_qcoh X.deRham)) [Module ℚ ((chartModule w).obj F)] :
    ⨆ μ, (W.eulerEnd ((chartModule w).obj F)).eigenspace μ = ⊤ := by
  have := CoordinateSystem.smooth_laurentPolynomial (X.p.obj w)
  have : Algebra.Smooth k (X.p.obj w)[T;T⁻¹] := .comp k (X.p.obj w) _
  have : Algebra.Smooth k (X.p.obj b) := .of_equiv e
  have hs' (j : Fin d) : (X.p.map s).hom (W.coord j) =
      e (.single (n * W.weight j) (W.coord j)) := (hs _).trans (congrArg e (hW j))
  exact SmoothCrystals.iSup_eigenspace_eulerEnd_eq_top W e hi hn hs'
    (ρ := (eval₂ (.id _) 1).comp e.symm.toRingHom) (fun r => by
      rw [hs]
      exact (congrArg _ (e.symm_apply_apply (a r))).trans (ha r))
    (isInverseImage_chartModule i (c.smooth_of_scaling W.der_coord e (m := 0) fun j => hi _) F)
    (isInverseImage_chartModule s (c.smooth_of_scaling W.der_coord e hs') F)

end SatakeTheory.CoarseFunctor.Joint

end
