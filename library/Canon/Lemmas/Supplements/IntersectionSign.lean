/-
The sign of a common point of two surfaces in a four-manifold, from a determinant.
-/
import Canon.Lemmas.LinearAlgebra.Orientation.ProdBasis
import Canon.Lemmas.Manifold.Intersection
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.Complex.Basic

/-!
# Signs of common points by determinants

The sign of a common point of two maps of one oriented manifold does not depend on the orientation
of that manifold, and it is the sign of a determinant.  For two surfaces that are linear in
oriented coordinates of a four-manifold it is the determinant of the two linear maps.

## Main results

* `Supplements.intersectionSign_eq_neg_one_of_basis`
* `Supplements.intersectionSign_eq_neg_one_of_det_neg`
-/

open Module Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Supplements

/-- The product of an orientation of a plane with itself is the orientation of any basis followed
by itself. -/
theorem prod_self_eq_basis_orientation {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} (hn : finrank ℝ E = n) (e : Basis (Fin n) ℝ E)
    (y : _root_.Orientation ℝ E (Fin (finrank ℝ E))) (h : n + n = finrank ℝ (E × E)) :
    _root_.Orientation.prod y y =
      (((e.prod e).reindex finSumFinEquiv).reindex (finCongr h)).orientation := by
  rcases (e.reindex (finCongr hn.symm)).orientation_eq_or_eq_neg y with rfl | rfl
  · exact _root_.Orientation.prod_reindex_orientation hn hn e e h
  · rw [_root_.Orientation.prod_neg_neg]
    exact _root_.Orientation.prod_reindex_orientation hn hn e e h

section Sign

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA 1 A]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN 1 N]

/-- A common point of two surfaces is negative if the determinant of the differentials on bases
with the given orientations is negative. -/
theorem intersectionSign_eq_neg_one_of_basis {n : ℕ} (hn : finrank ℝ EA = n)
    (hm : finrank ℝ EN = n + n) (o : Manifold.Orientation IA A) (oN : Manifold.Orientation IN N)
    {f g : A → N} {x : A} (hfg : f x = g x) (e : Basis (Fin n) ℝ EA)
    (b : Basis (Fin (n + n)) ℝ EN)
    (hb : (show _root_.Orientation ℝ EN (Fin (finrank ℝ EN)) from oN.toFun (f x)) =
      (b.reindex (finCongr hm.symm)).orientation)
    (hdet : b.det (fun i => Manifold.sumDeriv IA IA IN f g x x
      ((e.prod e).reindex finSumFinEquiv i)) < 0) :
    Manifold.intersectionSign o o oN f g x x = -1 := by
  have h2 : finrank ℝ (EA × EA) = n + n := by rw [finrank_prod, hn]
  have hbij : Function.Bijective (Manifold.sumDeriv IA IA IN f g x x) := by
    rw [show Manifold.sumDeriv IA IA IN f g x x =
      Manifold.linearEquivOfDetNeZero ((e.prod e).reindex finSumFinEquiv) b _ hdet.ne from
      LinearMap.ext fun v => (Manifold.linearEquivOfDetNeZero_apply _ b _ hdet.ne v).symm]
    exact LinearEquiv.bijective _
  unfold Manifold.intersectionSign
  rw [dif_pos ⟨hfg, hbij⟩, if_neg]
  intro h
  rw [hb, prod_self_eq_basis_orientation hn e _ h2.symm] at h
  exact hdet.not_gt ((Manifold.reindex_map_orientation_eq_iff h2 hm _ _ b _).1 h)

end Sign

section Coordinates

variable {A W : Type*} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A]
  [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  {Φ : EuclideanSpace ℝ (Fin 4) → W} {P : A → ℂ} {x : A}

/-- The differential of a surface that is linear in coordinates. -/
theorem mfderiv_of_eventuallyEq_linear (hP : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) P x) (hx : P x = 0)
    (hΦ : MDifferentiableAt (𝓡 4) (𝓡∂ 4) Φ 0) {k : A → W} {B : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hk : k =ᶠ[𝓝 x] fun a => Φ (B (P a))) (v : EuclideanSpace ℝ (Fin 2)) :
    (show EuclideanSpace ℝ (Fin 4) from mfderiv (𝓡 2) (𝓡∂ 4) k x v) =
      mfderiv (𝓡 4) (𝓡∂ 4) Φ 0 (B (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) P x v)) := by
  have h1 : HasMFDerivAt (𝓡 2) (𝓡 4) (fun a => B (P a)) x
      (B.comp (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) P x)) :=
    (B.hasMFDerivAt (x := P x)).comp x hP.hasMFDerivAt
  have h2 : HasMFDerivAt (𝓡 4) (𝓡∂ 4) Φ (B (P x)) (mfderiv (𝓡 4) (𝓡∂ 4) Φ (B (P x))) := by
    refine MDifferentiableAt.hasMFDerivAt ?_
    rw [hx, map_zero]
    exact hΦ
  rw [((h2.comp x h1).congr_of_eventuallyEq hk).mfderiv]
  show mfderiv (𝓡 4) (𝓡∂ 4) Φ (B (P x)) (B (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) P x v)) = _
  rw [hx, map_zero]

variable [IsManifold (𝓡 2) 1 A] [IsManifold (𝓡∂ 4) 1 W]

/-- **The sign of a common point in coordinates.**  Two surfaces that are linear in oriented
coordinates of a four-manifold meet negatively if the determinant of the two linear maps is
negative. -/
theorem intersectionSign_eq_neg_one_of_det_neg
    (o : Manifold.Orientation (𝓡 2) A) (oW : Manifold.Orientation (𝓡∂ 4) W)
    {B₀ B₁ : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (hP : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) P x)
    (hP' : Function.Bijective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) P x)) (hx : P x = 0)
    (hΦ : MDifferentiableAt (𝓡 4) (𝓡∂ 4) Φ 0)
    (hΦo : (Manifold.Orientation.euclidean 4).PreservesAt oW Φ 0)
    (hdet : (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.det
      ![B₀ 1, B₀ Complex.I, B₁ 1, B₁ Complex.I] < 0)
    {f g : A → W} (hf : f =ᶠ[𝓝 x] fun a => Φ (B₀ (P a)))
    (hg : g =ᶠ[𝓝 x] fun a => Φ (B₁ (P a))) :
    Manifold.intersectionSign o o oW f g x x = -1 := by
  have hval : ∀ {k : A → W} {B : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)},
      (k =ᶠ[𝓝 x] fun a => Φ (B (P a))) → k x = Φ 0 := fun {k B} hk =>
    hk.self_of_nhds.trans (by simp only [hx, map_zero])
  obtain ⟨D, hD, hDo⟩ := hΦo
  -- the bases of the two planes and of four-space
  let Q : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] ℂ := LinearEquiv.ofBijective
    (show EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ from (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) P x).toLinearMap) hP'
  let e : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) := Complex.basisOneI.map Q.symm
  let D' : EuclideanSpace ℝ (Fin 4) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 4) := D
  have hL : ∀ u v, Manifold.sumDeriv (𝓡 2) (𝓡 2) (𝓡∂ 4) f g x x (u, v) =
      D' (B₀ (Q u) + B₁ (Q v)) := fun u v => by
    rw [map_add]
    exact congrArg₂ (· + ·)
      ((mfderiv_of_eventuallyEq_linear hP hx hΦ hf u).trans (hD _).symm)
      ((mfderiv_of_eventuallyEq_linear hP hx hΦ hg v).trans (hD _).symm)
  have hQ : ∀ i, Q (e i) = Complex.basisOneI i := fun i => by
    rw [Basis.map_apply, LinearEquiv.apply_symm_apply]
  refine intersectionSign_eq_neg_one_of_basis finrank_euclideanSpace_fin finrank_euclideanSpace_fin
    o oW ((hval hf).trans (hval hg).symm) e ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map D')
    ?_ ?_
  · have h4 : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
    have h1 := (Manifold.reindex_map_orientation_eq_iff h4 h4 D'.finrank_eq
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map D') D').2 (by
        rw [Basis.det_map]
        simp only [LinearEquiv.symm_apply_apply, Function.comp_def]
        rw [show (fun i => (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis i) =
          (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis from rfl, Basis.det_self]
        exact one_pos)
    rw [Basis.orientation_reindex] at h1
    refine Eq.trans ?_ h1
    rw [hval hf]
    exact hDo.symm
  · rw [Basis.det_map]
    refine lt_of_eq_of_lt (congrArg _ (funext fun i => ?_)) hdet
    rw [Function.comp_apply, LinearEquiv.symm_apply_eq]
    obtain ⟨j | j, rfl⟩ := (finSumFinEquiv (m := 2) (n := 2)).surjective i
    · rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.prod_apply, Sum.elim_inl,
        Function.comp_apply, LinearMap.inl_apply, hL, map_zero, map_zero, add_zero, hQ]
      fin_cases j <;> simp <;> rfl
    · rw [Basis.reindex_apply, Equiv.symm_apply_apply, Basis.prod_apply, Sum.elim_inr,
        Function.comp_apply, LinearMap.inr_apply, hL, map_zero, map_zero, zero_add, hQ]
      fin_cases j <;> simp <;> rfl

end Coordinates

end Supplements
