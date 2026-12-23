/-
Smooth orthonormal fields near a point, and contractions over orthonormal families.
-/
import Canon.Lemmas.Riemannian.FrameContraction
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Orthonormal fields

Near every point of a Riemannian manifold there are smooth orthonormal fields, and a bilinear
expression summed over an orthonormal family of full size does not depend on the family.

## Main results

* `Riemannian.exists_orthonormal_fields`, `Riemannian.exists_orthonormal_family`.
* `Riemannian.sum_apply₂_eq_of_orthonormal`, `Riemannian.sum_smul_eq_self_of_orthonormal`.
-/

open Bundle Module
open scoped Manifold ContDiff

noncomputable section

namespace Riemannian

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- Every point has a neighbourhood with smooth orthonormal fields. -/
theorem exists_orthonormal_fields (x : M) :
    ∃ (O : Set M) (e : Fin n → Π y : M, TangentSpace (𝓡 n) y), IsOpen O ∧ x ∈ O ∧
      (∀ a, ContMDiffOn (𝓡 n) (𝓡 n).tangent ∞
        (fun y => (⟨y, e a y⟩ : TangentBundle (𝓡 n) M)) O) ∧
      ∀ y ∈ O, ∀ a b, g.inner y (e a y) (e b y) = if a = b then 1 else 0 := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have : IsContMDiffRiemannianBundle (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩
  let τ := trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _) x
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  obtain ⟨hf, hon⟩ := IsLocalFrameOn.gramSchmidtNormed (F := EuclideanSpace ℝ (Fin n))
    (V := fun x : M => TangentSpace (𝓡 n) x)
    (by exact τ.isLocalFrameOn_localFrame_baseSet (𝓡 n) ∞ b)
  exact ⟨τ.baseSet, _, τ.open_baseSet,
    mem_baseSet_trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡 n) : M → Type _) x,
    hf.contMDiffOn, fun y hy a b => orthonormal_iff_ite.1 (hon y hy) a b⟩

/-- Every tangent space has an orthonormal family of full size. -/
theorem exists_orthonormal_family (x : M) :
    ∃ f : Fin n → TangentSpace (𝓡 n) x,
      ∀ a b, g.inner x (f a) (f b) = if a = b then 1 else 0 := by
  obtain ⟨O, e, -, hx, -, he⟩ := exists_orthonormal_fields g x
  exact ⟨fun a => e a x, he x hx⟩

variable {g} {x : M} {f : Fin n → TangentSpace (𝓡 n) x}

/-- A bilinear expression summed over an orthonormal family does not depend on the family. -/
theorem sum_apply₂_eq_of_orthonormal {W : Type*} [AddCommGroup W] [Module ℝ W]
    (hf : ∀ a b, g.inner x (f a) (f b) = if a = b then 1 else 0)
    {f' : Fin n → TangentSpace (𝓡 n) x}
    (hf' : ∀ a b, g.inner x (f' a) (f' b) = if a = b then 1 else 0)
    (B : TangentSpace (𝓡 n) x →ₗ[ℝ] TangentSpace (𝓡 n) x →ₗ[ℝ] W) :
    ∑ a, B (f a) (f a) = ∑ a, B (f' a) (f' a) := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  have hn : finrank ℝ (TangentSpace (𝓡 n) x) = n := finrank_euclideanSpace_fin
  have key : ∀ e : Fin n → TangentSpace (𝓡 n) x,
      (∀ a b, g.inner x (e a) (e b) = if a = b then 1 else 0) →
        ∃ E : OrthonormalBasis (Fin n) ℝ (TangentSpace (𝓡 n) x), ⇑E = e := fun e he => by
    have h : Orthonormal ℝ e := orthonormal_iff_ite.2 he
    exact ⟨OrthonormalBasis.mk h
      (le_of_eq (h.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [hn])).symm),
      OrthonormalBasis.coe_mk _ _⟩
  obtain ⟨E, rfl⟩ := key f hf
  obtain ⟨E', rfl⟩ := key f' hf'
  exact InnerProductSpace.sum_apply₂_orthonormalBasis_eq B E E'

/-- A vector is the sum of its components along an orthonormal family. -/
theorem sum_smul_eq_self_of_orthonormal
    (hf : ∀ a b, g.inner x (f a) (f b) = if a = b then 1 else 0) (v : TangentSpace (𝓡 n) x) :
    ∑ a, g.inner x (f a) v • f a = v := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  have hn : finrank ℝ (TangentSpace (𝓡 n) x) = n := finrank_euclideanSpace_fin
  have h : Orthonormal ℝ f := orthonormal_iff_ite.2 hf
  have := (OrthonormalBasis.mk h
    (le_of_eq (h.linearIndependent.span_eq_top_of_card_eq_finrank' (by simp [hn])).symm)).sum_repr' v
  simp only [OrthonormalBasis.coe_mk] at this
  exact this

end Riemannian
