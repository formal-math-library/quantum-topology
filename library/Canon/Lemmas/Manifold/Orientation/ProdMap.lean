/-
Product orientations and maps: products of maps, zero-dimensional factors, maps of the real line.
-/
import Canon.Lemmas.LinearAlgebra.Orientation.Prod
import Canon.Lemmas.LinearAlgebra.Orientation.Congr
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Product orientations and maps, pointwise

* Products of maps.  The pointwise form of `Manifold.Orientation.Preserves.prodMap`: a product
  of two maps preserves the product orientations at a point where both factors preserve
  orientation.  Conversely, if the product and one factor preserve orientation at a point, so
  does the other factor, provided its differential is bijective there.
* Zero-dimensional factors.  A space `E` with a single element has two orientations, the signs
  `+` and `-`; the sign `+` is the orientation of its (empty) basis.  Multiplying an orientation
  of `F` by the sign `+` on the left gives back the orientation of `F` under the identification
  `E × F ≃ F`.  Hence, if `D` is a manifold of dimension zero carrying the sign `+` at a point
  `d`, the projection `D × N → N` preserves orientation at the points `(d, y)`.
* Maps of the real line.  A function on the real line with positive derivative at a point
  preserves there every orientation of the line, and a function with negative derivative
  reverses it.  The line is the manifold `ℝ` with the model `𝓘(ℝ, ℝ)`, with a constant
  orientation `Manifold.Orientation.ofModel`.
-/

open scoped Manifold Topology
open Module

noncomputable section

namespace Orientation

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {E F : Type*} [AddCommGroup E] [Module R E] [Unique E]
  [AddCommGroup F] [Module R F] [FiniteDimensional R F]

/-- A one-element first factor, oriented by its empty basis, is neutral for the product of
orientations: under the identification `E × F ≃ F` the product orientation becomes the
orientation of `F`. -/
theorem congr_uniqueProd_prod (oF : Orientation R F (Fin (finrank R F))) :
    Orientation.congr (LinearEquiv.uniqueProd (R := R) (M := F) (M₂ := E))
      (Orientation.prod (finBasis R E).orientation oF) = oF := by
  have h0 : finrank R E = 0 := finrank_zero_of_subsingleton
  have key : ∀ c : Basis (Fin (finrank R F)) R F,
      Orientation.congr (LinearEquiv.uniqueProd (R := R) (M := F) (M₂ := E))
        (Orientation.prod (finBasis R E).orientation c.orientation) = c.orientation := by
    intro c
    rw [prod_basis_orientation, congr_basis_orientation]
    congr 1
    apply Basis.eq_of_apply_eq
    intro i
    rw [Basis.reindex_apply, Basis.map_apply, Basis.reindex_apply]
    have h : (finSumFinrankEquiv R E F).symm
        ((finCongr (LinearEquiv.uniqueProd (R := R) (M := F) (M₂ := E)).finrank_eq).symm i) =
          Sum.inr i := by
      rw [Equiv.symm_apply_eq]
      apply Fin.ext
      simp [finSumFinrankEquiv, h0]
    rw [h]
    simp
  rcases (finBasis R F).orientation_eq_or_eq_neg oF with rfl | rfl
  · exact key _
  · rw [prod_neg_right, congr_neg, key]

end Orientation

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners ℝ F' G'}
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace G' N'] [IsManifold J' 1 N']

namespace Orientation

/-- A product of two maps preserves the product orientations at a point where each factor is
differentiable and preserves orientation. -/
theorem PreservesAt.prodMap {o₁ : Orientation I M} {o₁' : Orientation I' M'}
    {o₂ : Orientation J N} {o₂' : Orientation J' N'} {f : M → M'} {g : N → N'} {p : M × N}
    (hf : o₁.PreservesAt o₁' f p.1) (hg : o₂.PreservesAt o₂' g p.2)
    (hfd : MDifferentiableAt I I' f p.1) (hgd : MDifferentiableAt J J' g p.2) :
    (o₁.prod o₂).PreservesAt (o₁'.prod o₂') (Prod.map f g) p := by
  obtain ⟨A, hA, hAo⟩ := hf
  obtain ⟨B, hB, hBo⟩ := hg
  refine ⟨(show E ≃ₗ[ℝ] E' from A).prodCongr (show F ≃ₗ[ℝ] F' from B), fun v => ?_, ?_⟩
  · rw [mfderiv_prodMap hfd hgd]
    exact Prod.ext (hA v.1) (hB v.2)
  · have key := _root_.Orientation.congr_prodCongr_prod (R := ℝ) (show E ≃ₗ[ℝ] E' from A)
      (show F ≃ₗ[ℝ] F' from B)
      (show _root_.Orientation ℝ E (Fin (finrank ℝ E)) from o₁.toFun p.1)
      (show _root_.Orientation ℝ F (Fin (finrank ℝ F)) from o₂.toFun p.2)
    refine key.trans ?_
    exact congrArg₂ (_root_.Orientation.prod (R := ℝ) (E := E') (F := F')) hAo hBo

/-- If a product of two maps preserves the product orientations at a point, the second factor
preserves orientation there, and the differential of the first factor is bijective, then the
first factor preserves orientation at the point. -/
theorem PreservesAt.fst_of_prodMap {o₁ : Orientation I M} {o₁' : Orientation I' M'}
    {o₂ : Orientation J N} {o₂' : Orientation J' N'} {f : M → M'} {g : N → N'} {p : M × N}
    (h : (o₁.prod o₂).PreservesAt (o₁'.prod o₂') (Prod.map f g) p)
    (hg : o₂.PreservesAt o₂' g p.2) (hbij : Function.Bijective (mfderiv I I' f p.1))
    (hfd : MDifferentiableAt I I' f p.1) (hgd : MDifferentiableAt J J' g p.2) :
    o₁.PreservesAt o₁' f p.1 := by
  rcases Orientation.preservesAt_or_neg o₁ o₁' hbij with hf | hf
  · exact hf
  · have h' : (o₁.prod o₂).PreservesAt ((-o₁').prod o₂') (Prod.map f g) p :=
      PreservesAt.prodMap hf hg hfd hgd
    rw [neg_prod] at h'
    exact absurd h' h.not_neg

end Orientation

end Manifold

namespace Manifold

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [Unique E₀]
  {H₀ : Type*} [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  {D : Type*} [TopologicalSpace D] [ChartedSpace H₀ D] [IsManifold I₀ 1 D]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [IsManifold J 1 N]

/-- At a point whose first coordinate carries the sign `+` (the orientation of the empty basis),
the projection `D × N → N` from a product with a manifold `D` of dimension zero preserves
orientation. -/
theorem Orientation.preservesAt_snd_of_unique (o₀ : Orientation I₀ D) (o : Orientation J N)
    (p : D × N) (h : o₀.toFun p.1 = (finBasis ℝ E₀).orientation) :
    (o₀.prod o).PreservesAt o Prod.snd p := by
  refine ⟨LinearEquiv.uniqueProd (R := ℝ) (M := F) (M₂ := E₀), fun v => ?_, ?_⟩
  · rw [mfderiv_snd]
    rfl
  · have key := _root_.Orientation.congr_uniqueProd_prod (R := ℝ) (E := E₀) (F := F)
      (show _root_.Orientation ℝ F (Fin (finrank ℝ F)) from o.toFun p.2)
    rw [← h] at key
    exact key

end Manifold

namespace Manifold

/-- Multiplication by a positive number carries every orientation of the real line to
itself. -/
theorem carriesOrientation_smul_id_of_pos {u : ℝ} (hu : 0 < u)
    (w : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    CarriesOrientation w w (u • ContinuousLinearMap.id ℝ ℝ) := by
  refine ⟨LinearEquiv.smulOfNeZero ℝ ℝ u hu.ne', fun v => by simp, ?_⟩
  rw [Orientation.reindex_finCongr_self]
  refine (_root_.Orientation.map_eq_iff_det_pos _ _ (Fintype.card_fin _)).2 ?_
  have h : ((LinearEquiv.smulOfNeZero ℝ ℝ u hu.ne' : ℝ ≃ₗ[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) =
      u • LinearMap.id := by
    ext
    simp
  rw [h, LinearMap.det_smul]
  simpa using hu

/-- Multiplication by a negative number carries every orientation of the real line to its
opposite. -/
theorem carriesOrientation_smul_id_of_neg {u : ℝ} (hu : u < 0)
    (w : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    CarriesOrientation w (-w) (u • ContinuousLinearMap.id ℝ ℝ) := by
  refine ⟨LinearEquiv.smulOfNeZero ℝ ℝ u hu.ne, fun v => by simp, ?_⟩
  rw [Orientation.reindex_finCongr_self]
  refine (_root_.Orientation.map_eq_neg_iff_det_neg _ _ (Fintype.card_fin _)).2 ?_
  have h : ((LinearEquiv.smulOfNeZero ℝ ℝ u hu.ne : ℝ ≃ₗ[ℝ] ℝ) : ℝ →ₗ[ℝ] ℝ) =
      u • LinearMap.id := by
    ext
    simp
  rw [h, LinearMap.det_smul]
  simpa using hu

/-- The differential of a function on the real line with derivative `u` at `t` is the
multiplication by `u`. -/
theorem mfderiv_eq_smul_id_of_hasDerivAt {g : ℝ → ℝ} {u t : ℝ} (hg : HasDerivAt g u t) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t = u • ContinuousLinearMap.id ℝ ℝ := by
  rw [mfderiv_eq_fderiv, hg.hasFDerivAt.fderiv]
  ext
  simp

/-- A function on the real line with positive derivative at `t` preserves at `t` every
orientation of the line. -/
theorem Orientation.preservesAt_ofModel_of_hasDerivAt_pos {g : ℝ → ℝ} {u t : ℝ}
    (hg : HasDerivAt g u t) (hu : 0 < u) (o : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    (Orientation.ofModel 𝓘(ℝ, ℝ) o).PreservesAt (Orientation.ofModel 𝓘(ℝ, ℝ) o) g t := by
  have key : CarriesOrientation (E := ℝ) (E' := ℝ) o o (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t) := by
    rw [mfderiv_eq_smul_id_of_hasDerivAt hg]
    exact carriesOrientation_smul_id_of_pos hu o
  exact key

/-- A function on the real line with negative derivative at `t` reverses at `t` every
orientation of the line. -/
theorem Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg {g : ℝ → ℝ} {u t : ℝ}
    (hg : HasDerivAt g u t) (hu : u < 0) (o : _root_.Orientation ℝ ℝ (Fin (finrank ℝ ℝ))) :
    (Orientation.ofModel 𝓘(ℝ, ℝ) o).PreservesAt (-Orientation.ofModel 𝓘(ℝ, ℝ) o) g t := by
  have key : CarriesOrientation (E := ℝ) (E' := ℝ) o (-o) (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g t) := by
    rw [mfderiv_eq_smul_id_of_hasDerivAt hg]
    exact carriesOrientation_smul_id_of_neg hu o
  exact key

end Manifold
