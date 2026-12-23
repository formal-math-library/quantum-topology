/-
Framings and diffeomorphisms.
-/
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Canon.Manifold.TangentFraming

/-!
# Framings carried by diffeomorphisms

A diffeomorphism `Φ : M → M'` carries a framing `F` of `M` to the framing of `M'` whose
isomorphism at `Φ p` is the differential of `Φ` at `p` after `F p`.

## Main definitions and results

* `Manifold.mapFraming Φ hk F`: the family of linear isomorphisms carried by `Φ`.
* `Manifold.isTangentFraming_mapFraming`: it is a framing when `F` is.
* `Manifold.mfderiv_symm_mfderiv`: the differential of the inverse of a diffeomorphism is the
  inverse of its differential.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {n : ℕ} {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H'}
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M'] [ChartedSpace H' M'] {k : WithTop ℕ∞}

/-- The differential of the inverse of a diffeomorphism undoes the differential of the
diffeomorphism. -/
theorem mfderiv_symm_mfderiv (Φ : M ≃ₘ^k⟮I, I'⟯ M') (hk : k ≠ 0) (p : M) (q : M') (hq : Φ p = q)
    (w : TangentSpace I p) : mfderiv I' I Φ.symm q (mfderiv I I' Φ p w) = w := by
  subst hq
  have h1 : MDifferentiableAt I' I Φ.symm (Φ p) := Φ.symm.mdifferentiable hk (Φ p)
  have h2 : MDifferentiableAt I I' Φ p := Φ.mdifferentiable hk p
  have h3 := mfderiv_comp p h1 h2
  have h4 : (Φ.symm ∘ Φ : M → M) = id := funext Φ.symm_apply_apply
  rw [h4, mfderiv_id] at h3
  exact (congrArg (fun L : TangentSpace I p →L[ℝ] TangentSpace I p => L w) h3).symm

/-- The family of linear isomorphisms carried by a diffeomorphism `Φ` from a family `F`: at a
point `q` of the target it is `F (Φ.symm q)` followed by the inverse of the differential of
`Φ.symm` at `q`, which is the differential of `Φ` at `Φ.symm q`. -/
def mapFraming (Φ : M ≃ₘ^k⟮I, I'⟯ M') (hk : k ≠ 0)
    (F : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p) (q : M') :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I' q :=
  (F (Φ.symm q)).trans (Φ.symm.mfderivToContinuousLinearEquiv hk q).symm.toLinearEquiv

/-- The inverse of the isomorphism that the diffeomorphism `Φ` carries to a point `q` is the
differential of `Φ.symm` at `q` followed by the inverse of `F (Φ.symm q)`. -/
theorem mapFraming_symm_apply (Φ : M ≃ₘ^k⟮I, I'⟯ M') (hk : k ≠ 0)
    (F : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p) (q : M')
    (w : TangentSpace I' q) :
    (mapFraming Φ hk F q).symm w = (F (Φ.symm q)).symm (mfderiv I' I Φ.symm q w) :=
  rfl

/-- At the image of a point `p` the carried family is the differential of the diffeomorphism
at `p` after the family at `p`. -/
theorem mapFraming_apply (Φ : M ≃ₘ^k⟮I, I'⟯ M') (hk : k ≠ 0)
    (F : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p) (p : M)
    (v : EuclideanSpace ℝ (Fin n)) :
    mapFraming Φ hk F (Φ p) v = mfderiv I I' Φ p (F p v) := by
  apply (Φ.symm.mfderivToContinuousLinearEquiv hk (Φ p)).injective
  have h1 : (Φ.symm.mfderivToContinuousLinearEquiv hk (Φ p)) (mapFraming Φ hk F (Φ p) v) =
      F (Φ.symm (Φ p)) v :=
    (Φ.symm.mfderivToContinuousLinearEquiv hk (Φ p)).apply_symm_apply _
  have h2 : (Φ.symm.mfderivToContinuousLinearEquiv hk (Φ p)) (mfderiv I I' Φ p (F p v)) =
      F p v :=
    mfderiv_symm_mfderiv Φ hk p (Φ p) rfl (F p v)
  have h3 : ∀ p' : M, p' = p → (F p' v : EuclideanSpace ℝ (Fin n)) = F p v := by
    rintro _ rfl
    rfl
  exact h1.trans ((h3 _ (Φ.symm_apply_apply p)).trans h2.symm)

variable [IsManifold I 1 M] [IsManifold I' 1 M']

/-- The family of linear isomorphisms carried by a diffeomorphism from a framing is a
framing. -/
theorem isTangentFraming_mapFraming (Φ : M ≃ₘ^k⟮I, I'⟯ M') (hk : 1 ≤ k)
    {F : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p} (hF : IsTangentFraming F) :
    IsTangentFraming (mapFraming Φ (ne_of_gt (lt_of_lt_of_le zero_lt_one hk)) F) := by
  have hk0 : k ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hk)
  constructor
  · have h1 : Continuous (tangentMap I I' Φ) := Φ.contMDiff.continuous_tangentMap hk
    have h2 : ∀ (v : EuclideanSpace ℝ (Fin n)) (p p' : M), p' = p →
        (⟨Φ p, mfderiv I I' Φ p (F p v)⟩ : TangentBundle I' M') =
          tangentMap I I' Φ ⟨p', F p' v⟩ := by
      rintro v p _ rfl
      rfl
    have h3 : (fun q : M' × EuclideanSpace ℝ (Fin n) =>
        (⟨q.1, mapFraming Φ hk0 F q.1 q.2⟩ : TangentBundle I' M')) =
        tangentMap I I' Φ ∘ (fun q : M × EuclideanSpace ℝ (Fin n) =>
          (⟨q.1, F q.1 q.2⟩ : TangentBundle I M)) ∘ Prod.map Φ.symm id := by
      funext ⟨q, v⟩
      obtain ⟨p, rfl⟩ := Φ.surjective q
      change (⟨Φ p, mapFraming Φ hk0 F (Φ p) v⟩ : TangentBundle I' M') = _
      rw [mapFraming_apply]
      exact h2 v p _ (Φ.symm_apply_apply p)
    rw [h3]
    exact h1.comp (hF.1.comp (Φ.symm.continuous.prodMap continuous_id))
  · have h1 : Continuous (tangentMap I' I Φ.symm) := Φ.symm.contMDiff.continuous_tangentMap hk
    have h3 : (fun x : TangentBundle I' M' => (x.proj, (mapFraming Φ hk0 F x.proj).symm x.2)) =
        Prod.map Φ id ∘ (fun x : TangentBundle I M => (x.proj, (F x.proj).symm x.2)) ∘
          tangentMap I' I Φ.symm := by
      funext x
      exact Prod.ext (Φ.apply_symm_apply x.proj).symm rfl
    rw [h3]
    exact (Φ.continuous.prodMap continuous_id).comp (hF.2.comp h1)

end Manifold
