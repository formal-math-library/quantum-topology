import Canon.Lemmas.StatementNotions.CentreHigher.ClosedImage
import Canon.Lemmas.StatementNotions.CentreHigher.MatrixAverage

/-!
# Conjugates of a basis of matrices

Matrices in the closure of the simultaneous conjugates of a basis of a space of matrices, under a
connected affine group of matrices that keeps the space, are again such conjugates, once they are
linearly independent members of the space.

## Main results

* `StatementNotions.CentreHigher.exists_conj_basis`
-/

noncomputable section

open AffineGroup ShortProofs.GoodLocus

namespace StatementNotions.CentreHigher

variable {k H R ι κ : Type*} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  [Fintype ι]

/-- The conjugate of a constant matrix. -/
def conjMatrix (m : Matrix ι ι H) (a : Matrix ι ι k) : Matrix ι ι H :=
  m * a.map (algebraMap k H) * m.map (HopfAlgebra.antipode k)

theorem map_conjMatrix (m : Matrix ι ι H) (a : Matrix ι ι k) (x : Points k H k) :
    (conjMatrix m a).map x.hom = m.map x.hom * a * m.map x⁻¹.hom := by
  have h : (a.map (algebraMap k H)).map x.hom = a := by
    ext i j
    simp
  have h' : (m.map (HopfAlgebra.antipode k)).map x.hom = m.map x⁻¹.hom := by
    ext i j
    simp
  rw [conjMatrix, Matrix.map_mul, Matrix.map_mul, h, h']

variable [DecidableEq ι]

/-- The coordinates of matrices over an algebra. -/
def coordMatrix (c : Matrix ι ι k →ₗ[k] κ → k) (u : κ → Matrix ι ι R) : Matrix κ κ R :=
  Matrix.of fun i j => extendForm (LinearMap.proj i ∘ₗ c) (u j)

theorem map_coordMatrix (c : Matrix ι ι k →ₗ[k] κ → k) (u : κ → Matrix ι ι R) (τ : R →ₐ[k] k) :
    (coordMatrix c u).map τ = Matrix.of fun i j => c ((u j).map τ) i := by
  ext i j
  exact apply_extendForm (LinearMap.proj i ∘ₗ c) (u j) τ.toLinearMap

variable [IsAlgClosed k] [IsDomain H] [Algebra.FiniteType k H] [Fintype κ] {m : Matrix ι ι H}
  (hm : ∀ x y : Points k H k, m.map (x * y).hom = m.map x.hom * m.map y.hom)
  (hm1 : m.map (1 : Points k H k).hom = 1) {A : Submodule k (Matrix ι ι k)} (b : Module.Basis κ k A)
  (hA : ∀ x : Points k H k, ∀ u ∈ A, m.map x.hom * u * m.map x⁻¹.hom ∈ A)
  {τ : Points k H k → R →ₐ[k] k} {σ : R →ₐ[k] k} (hσ : ∀ f, (∀ x, τ x f = 0) → σ f = 0)
  {u : κ → Matrix ι ι R}
  (hu : ∀ x j, (u j).map (τ x) = m.map x.hom * (b j).1 * m.map x⁻¹.hom)
  (hu' : ∀ j, (u j).map σ ∈ A) (hi : LinearIndependent k fun j => (u j).map σ)

include hm hm1 hA hσ hu hu' hi

/-- **Conjugates of a basis of matrices** are closed. -/
theorem exists_conj_basis :
    ∃ x : Points k H k, ∀ j, (u j).map σ = m.map x.hom * (b j).1 * m.map x⁻¹.hom := by
  classical
  obtain ⟨c, hc⟩ := LinearMap.exists_extend (p := A) b.equivFun.toLinearMap
  have hcb (u : A) : c u.1 = b.equivFun u := LinearMap.congr_fun hc u
  have hcA {u : Matrix ι ι k} (hu : u ∈ A) : ∑ i, c u i • (b i).1 = u := by
    have h1 := congrArg A.subtype (b.sum_equivFun ⟨u, hu⟩)
    rw [map_sum, ← hcb] at h1
    exact h1
  have hN (x : Points k H k) : (coordMatrix c fun j => conjMatrix m (b j).1).map x.hom =
      Matrix.of fun i j => c (m.map x.hom * (b j).1 * m.map x⁻¹.hom) i := by
    simp only [map_coordMatrix, map_conjMatrix]
  have hmul (x y : Points k H k) : (coordMatrix c fun j => conjMatrix m (b j).1).map (x * y).hom =
      (coordMatrix c fun j => conjMatrix m (b j).1).map x.hom *
        (coordMatrix c fun j => conjMatrix m (b j).1).map y.hom := by
    rw [hN, hN, hN]
    ext i j
    have e := congrArg (fun w => c (m.map x.hom * w * m.map x⁻¹.hom) i) (hcA (hA y _ (b j).2))
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, map_sum, map_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
    simp only [Matrix.mul_apply, Matrix.of_apply, mul_comm (c (m.map x.hom * _ * _) i)]
    rw [e, mul_inv_rev, hm, hm]
    simp only [mul_assoc]
  have hone : (coordMatrix c fun j => conjMatrix m (b j).1).map (1 : Points k H k).hom = 1 := by
    rw [hN]
    ext i j
    rw [Matrix.of_apply, inv_one, hm1, one_mul, mul_one, hcb, b.equivFun_self, Matrix.one_apply]
    simp only [eq_comm]
  have hT : IsUnit ((coordMatrix c u).map σ) := by
    rw [← Matrix.linearIndependent_cols_iff_isUnit, map_coordMatrix]
    have h1 : LinearIndependent k fun j => (⟨(u j).map σ, hu' j⟩ : A) :=
      LinearIndependent.of_comp A.subtype hi
    have h2 := h1.map' b.equivFun.toLinearMap b.equivFun.ker
    have h3 : (Matrix.of fun i j => c ((u j).map σ) i).col =
        b.equivFun.toLinearMap ∘ fun j => (⟨(u j).map σ, hu' j⟩ : A) :=
      funext fun j => hcb ⟨(u j).map σ, hu' j⟩
    rw [h3]
    exact h2
  obtain ⟨x, hx⟩ := exists_map_eq hmul hone hT fun P hP => by
    rw [← valueAt_comp]
    refine hσ _ fun x => ?_
    have e : (coordMatrix c u).map (τ x) =
        (coordMatrix c fun j => conjMatrix m (b j).1).map x.hom := by
      simp only [hN, map_coordMatrix, hu]
    change (τ x).comp (valueAt (coordMatrix c u)) P = 0
    rw [valueAt_comp, e]
    exact valueAt_eq_zero_iff.1 hP x
  refine ⟨x, fun j => ?_⟩
  rw [hN, map_coordMatrix] at hx
  rw [← hcA (hu' j), ← hcA (hA x _ (b j).2)]
  exact Finset.sum_congr rfl fun i _ => congrArg (· • _) (congrFun (congrFun hx i) j).symm

end StatementNotions.CentreHigher
