/-
The Pontryagin number of a framing carried by a diffeomorphism.
-/
import Canon.Manifold.FramingNumber
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.FramingDiffeomorph
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.OrientationPreserves
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Pontryagin numbers and orientation-preserving diffeomorphisms

An orientation-preserving diffeomorphism carries a framing to a framing with the same Pontryagin
number: the same four-manifold bounds both manifolds.

## Main statement

* `Manifold.IsFramingNumber.mapFraming`.
-/

open Set Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {o₀ : Orientation (𝓡 3) N} {o : Orientation (𝓡 3) M}
  {Φ : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M}
  {τ : (p : N) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- The framing carried by an orientation-preserving diffeomorphism from a framing is a
framing. -/
theorem IsFraming.mapFraming (hΦ : o₀.Preserves o Φ) (hτ : IsFraming o₀ τ) :
    IsFraming o (Manifold.mapFraming Φ (by simp) τ) := by
  constructor
  · have h1 : Continuous (tangentMap (𝓡 3) (𝓡 3) Φ) :=
      Φ.contMDiff.continuous_tangentMap (by simp)
    have h2 : ∀ (v : EuclideanSpace ℝ (Fin 3)) (p p' : N), p' = p →
        (⟨Φ p, mfderiv (𝓡 3) (𝓡 3) Φ p (τ p v)⟩ : TangentBundle (𝓡 3) M) =
          tangentMap (𝓡 3) (𝓡 3) Φ ⟨p', τ p' v⟩ := by
      rintro v p _ rfl
      rfl
    have h3 : (fun q : M × EuclideanSpace ℝ (Fin 3) =>
        (⟨q.1, Manifold.mapFraming Φ (by simp) τ q.1 q.2⟩ : TangentBundle (𝓡 3) M)) =
        tangentMap (𝓡 3) (𝓡 3) Φ ∘ (fun q : N × EuclideanSpace ℝ (Fin 3) =>
          (⟨q.1, τ q.1 q.2⟩ : TangentBundle (𝓡 3) N)) ∘ Prod.map Φ.symm id := by
      funext ⟨q, v⟩
      obtain ⟨p, rfl⟩ : ∃ p, Φ p = q := ⟨Φ.symm q, Φ.apply_symm_apply q⟩
      change (⟨Φ p, Manifold.mapFraming Φ (by simp) τ (Φ p) v⟩ : TangentBundle (𝓡 3) M) = _
      rw [mapFraming_apply]
      exact h2 v p _ (Φ.symm_apply_apply p)
    rw [h3]
    exact h1.comp (hτ.1.comp (Φ.symm.continuous.prodMap continuous_id))
  · intro q
    obtain ⟨p, rfl⟩ : ∃ p, Φ p = q := ⟨Φ.symm q, Φ.apply_symm_apply q⟩
    rw [Orientation.preserves_iff] at hΦ
    obtain ⟨A, hA, hAo⟩ := hΦ p
    have e : Manifold.mapFraming Φ (by simp) τ (Φ p) = (τ p).trans A := by
      ext1 v
      rw [mapFraming_apply, LinearEquiv.trans_apply, hA]
    rw [e]
    exact (Orientation.map_trans_apply _ _ _).trans
      ((congrArg (_root_.Orientation.map _ A) (hτ.2 p)).trans hAo)

/-- A diffeomorphism carries a smooth frame to a smooth frame. -/
theorem isLocalFrameOn_mapFraming
    (hτ : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i p => τ p (EuclideanSpace.single i 1)) univ) :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i q => Manifold.mapFraming Φ (by simp) τ q (EuclideanSpace.single i 1)) univ := by
  have hb : LinearIndependent ℝ
        (fun i : Fin 3 => (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 3))) ∧
      ⊤ ≤ Submodule.span ℝ
        (range fun i : Fin 3 => (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 3))) := by
    rw [show (fun i : Fin 3 => (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 3))) =
      ⇑(EuclideanSpace.basisFun (Fin 3) ℝ).toBasis from
        funext fun i => ((congrFun (OrthonormalBasis.coe_toBasis _) i).trans
          (EuclideanSpace.basisFun_apply (Fin 3) ℝ i)).symm]
    exact ⟨Basis.linearIndependent _, (Basis.span_eq _).ge⟩
  refine ⟨fun {q} _ => hb.1.map' (Manifold.mapFraming Φ (by simp) τ q).toLinearMap
    (LinearEquiv.ker _), fun {q} _ => ?_, fun i => ?_⟩
  · have := hb.2
    rw [top_le_iff] at this ⊢
    rw [show (range fun i => Manifold.mapFraming Φ (by simp) τ q (EuclideanSpace.single i 1)) =
      (Manifold.mapFraming Φ (by simp) τ q).toLinearMap '' range
        (fun i => (EuclideanSpace.single i 1 : EuclideanSpace ℝ (Fin 3))) from
      (range_comp _ _), Submodule.span_image, this, Submodule.map_top, LinearEquiv.range]
  · have h2 : ∀ (p p' : N), p' = p →
        (⟨Φ p, mfderiv (𝓡 3) (𝓡 3) Φ p (τ p (EuclideanSpace.single i 1))⟩ :
            TangentBundle (𝓡 3) M) =
          tangentMap (𝓡 3) (𝓡 3) Φ ⟨p', τ p' (EuclideanSpace.single i 1)⟩ := by
      rintro p _ rfl
      rfl
    have h3 : (fun q : M => (⟨q, Manifold.mapFraming Φ (by simp) τ q
          (EuclideanSpace.single i 1)⟩ : TangentBundle (𝓡 3) M)) =
        tangentMap (𝓡 3) (𝓡 3) Φ ∘ (fun p : N =>
          (⟨p, τ p (EuclideanSpace.single i 1)⟩ : TangentBundle (𝓡 3) N)) ∘ Φ.symm := by
      funext q
      obtain ⟨p, rfl⟩ : ∃ p, Φ p = q := ⟨Φ.symm q, Φ.apply_symm_apply q⟩
      rw [mapFraming_apply]
      exact h2 p _ (Φ.symm_apply_apply p)
    show ContMDiffOn (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞ (fun q : M =>
      (⟨q, Manifold.mapFraming Φ (by simp) τ q (EuclideanSpace.single i 1)⟩ :
        TangentBundle (𝓡 3) M)) univ
    rw [h3, contMDiffOn_univ]
    exact (Φ.contMDiff.contMDiff_tangentMap (by simp)).comp
      ((contMDiffOn_univ.1 (hτ.contMDiffOn i)).comp Φ.symm.contMDiff)

/-- The bounding manifold of `N`, its collar read through an orientation-preserving
diffeomorphism, bounds `M`. -/
def boundingAlong (W : BordismB.Bounding (𝓡 3) N o₀) (hΦ : o₀.Preserves o Φ) :
    BordismB.Bounding (𝓡 3) M o where
  carrier := W.carrier
  orientation := W.orientation
  collar := W.collar ∘ Prod.map id Φ.symm
  isLocalDiffeomorph_collar := fun p =>
    IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorph.prodMap
      (Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph
      Φ.symm.isLocalDiffeomorph p) (W.isLocalDiffeomorph_collar _)
  injective_collar := W.injective_collar.comp (Function.injective_id.prodMap Φ.symm.injective)
  reverses_collar := by
    have hid : (BordismB.halfLine).Preserves BordismB.halfLine id := Orientation.Preserves.id _
    have hsymm : o.Preserves o₀ Φ.symm := hΦ.of_inverse Φ.apply_symm_apply
      (Φ.mdifferentiable (by simp)) (Φ.symm.mdifferentiable (by simp))
    exact Orientation.Preserves.comp W.reverses_collar
      (Orientation.Preserves.prodMap hid hsymm mdifferentiable_id
        (Φ.symm.mdifferentiable (by simp)))
      (W.isLocalDiffeomorph_collar.contMDiff.mdifferentiable (by simp))
      (mdifferentiable_id.prodMap (Φ.symm.mdifferentiable (by simp)))
  boundary_eq := by
    rw [W.boundary_eq, image_comp]
    congr 1
    ext ⟨t, p⟩
    constructor
    · intro h
      exact ⟨(t, Φ p), h, by simp⟩
    · rintro ⟨⟨t', q⟩, h, e⟩
      obtain ⟨rfl, -⟩ := Prod.mk.inj e
      exact h

variable [T2Space N] [T2Space M]

/-- **The Pontryagin number is natural.** An orientation-preserving diffeomorphism carries a
framing with Pontryagin number `q` to a framing with Pontryagin number `q`. -/
theorem IsFramingNumber.mapFraming {q : ℝ} (hΦ : o₀.Preserves o Φ)
    (hq : IsFramingNumber o₀ τ q) : IsFramingNumber o (Manifold.mapFraming Φ (by simp) τ) q := by
  obtain ⟨hF, hfr, W, s, cov, hs, hsm, ⟨ε, hε, hpar⟩, hint⟩ := hq
  refine ⟨hF.mapFraming hΦ, isLocalFrameOn_mapFraming hfr, boundingAlong W hΦ, s, cov, hs, hsm,
    ⟨ε, hε, fun i σ hσ p hp => ?_⟩, hint⟩
  have hd : ∀ (t : EuclideanHalfSpace 1) (x : N),
      mfderiv ((𝓡∂ 1).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3)) (W.collar ∘ Prod.map id Φ.symm) (t, Φ x)
        (collarFrame (Manifold.mapFraming Φ (by simp) τ) (t, Φ x) i) =
      mfderiv ((𝓡∂ 1).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3)) W.collar (t, x)
        (collarFrame τ (t, x) i) := by
    intro t x
    rw [mfderiv_comp _ ((W.isLocalDiffeomorph_collar _).contMDiffAt.mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMap (Φ.symm.mdifferentiable (by simp) (Φ x))),
      mfderiv_prodMap mdifferentiableAt_id (Φ.symm.mdifferentiable (by simp) (Φ x)), mfderiv_id]
    have hc : ∀ x' : N, x' = x → ∀ v : BoundingModel,
        (show BoundingModel from
          mfderiv ((𝓡∂ 1).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3)) W.collar (t, x') v) =
        mfderiv ((𝓡∂ 1).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3)) W.collar (t, x) v := by
      rintro _ rfl v
      rfl
    refine (hc _ (Φ.symm_apply_apply x) _).trans
      (congrArg (mfderiv ((𝓡∂ 1).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3)) W.collar (t, x)) ?_)
    induction i using Fin.cases with
    | zero => exact Prod.ext rfl (map_zero (mfderiv (𝓡 3) (𝓡 3) Φ.symm (Φ x)))
    | succ k =>
      refine Prod.ext rfl ?_
      show mfderiv (𝓡 3) (𝓡 3) Φ.symm (Φ x) (Manifold.mapFraming Φ (by simp) τ (Φ x) _) = _
      rw [mapFraming_apply]
      exact mfderiv_symm_mfderiv Φ (by simp) x _ rfl _
  have hσ' : ∀ p : EuclideanHalfSpace 1 × N, p.1.1 0 < ε →
      σ (W.collar p) =
        mfderiv ((𝓡∂ 1).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3)) W.collar p (collarFrame τ p i) := by
    rintro ⟨t, x⟩ ht
    have hc : ∀ x' : N, x' = x →
        (show BoundingModel from σ (W.collar (t, x'))) = σ (W.collar (t, x)) := by
      rintro _ rfl
      rfl
    exact (hc _ (Φ.symm_apply_apply x)).symm.trans ((hσ (t, Φ x) ht).trans (hd t x))
  obtain ⟨t, y⟩ := p
  exact hpar i σ hσ' (t, Φ.symm y) hp

end Manifold
