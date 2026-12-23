/-
Connections pulled back to the coordinates of a solid torus, and their curvature.
-/
import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.InstantonFloer.Closed.HolonomyFrameBounds
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.FrameForm
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.LayerCurvature.Basic
import Canon.Lemmas.Manifold.AlgebraConnection.Curvature

/-!
# Pulled back connections

A connection in a frame pulls back along a smooth map from a normed space to a one-form there,
whose curvature is the sum of `*F_A` against the minors of the differential.  For the coordinates
of time and disc the three minors determine `*F_A` where the differential is invertible.

## Main definitions

* `FarTopology.InstantonClosed.Casson.layerPullback`, `layerCurvature`: the form, its curvature.

## Main results

* `FarTopology.InstantonClosed.Casson.layerCurvature_eq`: the curvature against the minors.
* `FarTopology.InstantonClosed.Casson.eq_zero_of_minors`: the minors determine a triple.
-/

noncomputable section

open InstantonFloer.Closed Module
open scoped Manifold ContDiff Quaternion

namespace FarTopology.InstantonClosed.Casson

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- The value of the form on the image of a vector. -/
def layerPullback (φ : P → M) (A : Form M) (t v : P) : ℍ[ℝ] :=
  ∑ a, layerCoeff e φ t v a • A a (φ t)

/-- The curvature of the pulled back connection on two vectors. -/
def layerCurvature (φ : P → M) (A : Form M) (t v w : P) : ℍ[ℝ] :=
  fderiv ℝ (fun t' => layerPullback e φ A t' w) t v -
    fderiv ℝ (fun t' => layerPullback e φ A t' v) t w +
    ⁅layerPullback e φ A t v, layerPullback e φ A t w⁆

/-- The minor of two vectors at the index `a`. -/
def layerMinor (φ : P → M) (t v w : P) (a : Fin 3) : ℝ :=
  layerCoeff e φ t v (a + 1) * layerCoeff e φ t w (a + 2) -
    layerCoeff e φ t v (a + 2) * layerCoeff e φ t w (a + 1)

variable {e} {φ : P → M} {A : Form M}

/-- The pull-back of a connection is smooth. -/
theorem contDiff_layerPullback [FiniteDimensional ℝ P] (hφ : ContMDiff 𝓘(ℝ, P) (𝓡 3) ∞ φ)
    (hA : IsConnection A) (v : P) : ContDiff ℝ ∞ fun t => layerPullback e φ A t v :=
  ContDiff.sum fun a _ =>
    (contDiff_layerCoeff hφ v a).smul (contMDiff_iff_contDiff.1 ((hA a).1.comp hφ))

/-- The pull-back of a connection is imaginary. -/
theorem re_layerPullback (hA : IsConnection A) (t v : P) : (layerPullback e φ A t v).re = 0 := by
  simp [layerPullback, Fin.sum_univ_three, (hA _).2]

/-- The pull-back is linear in the vector. -/
theorem layerPullback_add_smul (t v w : P) (r : ℝ) :
    layerPullback e φ A t (v + r • w) =
      layerPullback e φ A t v + r • layerPullback e φ A t w := by
  simp only [layerPullback, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  let L : P →ₗ[ℝ] ℝ :=
    (show EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ from e.isFrame.coeff a (φ t)).comp
      (show P →L[ℝ] EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, P) (𝓡 3) φ t).toLinearMap
  change L (v + r • w) • _ = L v • _ + r • L w • _
  rw [map_add, map_smul, add_smul, smul_eq_mul, mul_smul]

/-- An alternating form of two arguments against the minors of the frame. -/
theorem twoForm_eq_sum_minor {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : M}
    (F : TangentSpace (𝓡 3) x [⋀^Fin 2]→L[ℝ] V) (p q : TangentSpace (𝓡 3) x) :
    F ![p, q] = ∑ a : Fin 3, (e.isFrame.coeff (a + 1) x p * e.isFrame.coeff (a + 2) x q -
      e.isFrame.coeff (a + 2) x p * e.isFrame.coeff (a + 1) x q) •
        F ![e.toFun (a + 1) x, e.toFun (a + 2) x] := by
  have hexp : ∀ z : TangentSpace (𝓡 3) x, z = ∑ i, e.isFrame.coeff i x z • e.toFun i x := fun z =>
    (Module.Basis.sum_repr (e.isFrame.toBasisAt (Set.mem_univ x)) z).symm.trans
      (Finset.sum_congr rfl fun i _ => by
        rw [e.isFrame.toBasisAt_coe]
        exact congrArg (· • e.toFun i x)
          (e.isFrame.coeff_apply_of_mem (Set.mem_univ x) (fun _ => z) i).symm)
  have hsum : ∀ c d : Fin 3 → ℝ, F ![∑ i, c i • e.toFun i x, ∑ i, d i • e.toFun i x] =
      ∑ i, ∑ j, (c i * d j) • F ![e.toFun i x, e.toFun j x] := fun c d => by
    have h := F.toAlternatingMap.toMultilinearMap.map_sum
      (g := fun k i => (![c, d] k i) • e.toFun i x)
    have h' : F ![∑ i, c i • e.toFun i x, ∑ i, d i • e.toFun i x] =
        ∑ r : Fin 2 → Fin 3, F fun k => (![c, d] k (r k)) • e.toFun (r k) x := by
      refine Eq.trans (congrArg F ?_) h
      funext k
      fin_cases k <;> rfl
    rw [h', ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (finTwoArrowEquiv (Fin 3)) _ _ fun r => ?_
    refine (F.toAlternatingMap.toMultilinearMap.map_smul_univ (fun k => ![c, d] k (r k))
      fun k => e.toFun (r k) x).trans ?_
    rw [Fin.prod_univ_two]
    refine congrArg (_ • ·) (congrArg F ?_)
    funext k
    fin_cases k <;> rfl
  have hswap : ∀ i j, F ![e.toFun j x, e.toFun i x] = -F ![e.toFun i x, e.toFun j x] := fun i j => by
    have h1 := F.toAlternatingMap.map_swap ![e.toFun i x, e.toFun j x] (i := (0 : Fin 2)) (j := 1)
      (by decide)
    have e1 : (![e.toFun i x, e.toFun j x] ∘ Equiv.swap (0 : Fin 2) 1) =
        ![e.toFun j x, e.toFun i x] := by
      funext k
      fin_cases k <;> simp
    rw [e1] at h1
    exact h1
  have hdiag : ∀ i, F ![e.toFun i x, e.toFun i x] = 0 := fun i =>
    F.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
  conv_lhs => rw [hexp p, hexp q]
  rw [hsum]
  simp only [Fin.sum_univ_three, hdiag, hswap 0 1, hswap 1 2, hswap 2 0, smul_zero]
  simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl, sub_smul, smul_neg]
  module

/-- The bracket of two values of the pull-back against the minors. -/
theorem lie_layerPullback (t v w : P) :
    ⁅layerPullback e φ A t v, layerPullback e φ A t w⁆ =
      ∑ a : Fin 3, layerMinor e φ t v w a • ⁅A (a + 1) (φ t), A (a + 2) (φ t)⁆ := by
  simp only [layerPullback, layerMinor, Fin.sum_univ_three, Ring.lie_def, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm,
    show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  module

/-- **The curvature in coordinates**: `*F_A` against the minors of the differential. -/
theorem layerCurvature_eq [FiniteDimensional ℝ P] (hφ : ContMDiff 𝓘(ℝ, P) (𝓡 3) ∞ φ)
    (hA : IsConnection A) (t v w : P) :
    layerCurvature e φ A t v w =
      ∑ a : Fin 3, layerMinor e φ t v w a • starCurvature e A a (φ t) := by
  set η := Manifold.ofFrame e.isFrame A with hη
  have hηs : Manifold.IsSmoothForm (𝓡 3) η :=
    Manifold.isSmoothForm_ofFrame e.isFrame fun a => (hA a).1
  set β : P → P [⋀^Fin 1]→L[ℝ] ℍ[ℝ] := Manifold.pullback 𝓘(ℝ, P) (𝓡 3) φ η with hβ
  have hβa : ∀ t' u, β t' ![u] = layerPullback e φ A t' u := fun t' u => rfl
  have hβs : ContDiff ℝ ∞ β :=
    (Manifold.isSmoothForm_self_iff β).1 (hηs.pullback hφ)
  have hd : DifferentiableAt ℝ β t := (hβs.differentiable (by simp)) t
  have hder : ∀ u z, fderiv ℝ (fun t' => layerPullback e φ A t' u) t z =
      fderiv ℝ β t z ![u] := fun u z => by
    simp only [← hβa]
    exact fderiv_continuousAlternatingMap_apply_const_apply hd ![u] z
  have h2 : _root_.extDeriv β t ![v, w] =
      fderiv ℝ β t v ![w] - fderiv ℝ β t w ![v] := by
    rw [← extDerivWithin_univ, ← fderivWithin_univ]
    exact Manifold.extDerivWithin_apply_two hd.differentiableWithinAt uniqueDiffWithinAt_univ v w
  have hnat : _root_.extDeriv β t ![v, w] = Manifold.extDeriv (𝓡 3) η (φ t)
      ![mfderiv 𝓘(ℝ, P) (𝓡 3) φ t v, mfderiv 𝓘(ℝ, P) (𝓡 3) φ t w] := by
    rw [← Manifold.extDeriv_self, hβ, Manifold.extDeriv_pullback hηs hφ]
    refine congrArg (Manifold.extDeriv (𝓡 3) η (φ t)) ?_
    funext k
    fin_cases k <;> rfl
  rw [layerCurvature, hder, hder, ← h2, hnat, twoForm_eq_sum_minor (e := e), lie_layerPullback,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hη, Manifold.extDeriv_ofFrame_apply e.isFrame (fun k => (hA k).1)]
  exact (smul_add (layerMinor e φ t v w a) _ _).symm

/-- A triple whose sums against the minors of the coordinate vectors vanish is zero where the
Jacobian is not. -/
theorem eq_zero_of_minors {φ : ℝ × EuclideanSpace ℝ (Fin 2) → M}
    {t : ℝ × EuclideanSpace ℝ (Fin 2)} (hJ : layerJacobian e φ t ≠ 0) {G : Fin 3 → ℍ[ℝ]}
    (h01 : ∑ a : Fin 3, layerMinor e φ t (layerVec 0) (layerVec 1) a • G a = 0)
    (h02 : ∑ a : Fin 3, layerMinor e φ t (layerVec 0) (layerVec 2) a • G a = 0)
    (h12 : ∑ a : Fin 3, layerMinor e φ t (layerVec 1) (layerVec 2) a • G a = 0) (a : Fin 3) :
    G a = 0 := by
  refine (smul_eq_zero.1 ?_).resolve_left hJ
  calc layerJacobian e φ t • G a
      = layerCoeff e φ t (layerVec 0) a •
            (∑ b : Fin 3, layerMinor e φ t (layerVec 1) (layerVec 2) b • G b) -
          layerCoeff e φ t (layerVec 1) a •
            (∑ b : Fin 3, layerMinor e φ t (layerVec 0) (layerVec 2) b • G b) +
          layerCoeff e φ t (layerVec 2) a •
            (∑ b : Fin 3, layerMinor e φ t (layerVec 0) (layerVec 1) b • G b) := by
        simp only [layerJacobian, layerMinor, Fin.sum_univ_three, Matrix.det_fin_three,
          Matrix.of_apply,
          show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
          show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
          show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
        fin_cases a <;> (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; module)
    _ = 0 := by rw [h01, h02, h12, smul_zero, smul_zero, smul_zero, sub_zero, add_zero]

end FarTopology.InstantonClosed.Casson

end
