/-
The band over a boundary loop, lifted to a positive plane.
-/
import Canon.Lemmas.Sutured.Proofs.TraceClass.Annulus
import Canon.Lemmas.Sutured.Proofs.TraceClass.BoundaryLoop
import Canon.Lemmas.Sutured.Proofs.TraceClass.Planes

/-!
# The band over a boundary loop

The fibres of the product neighbourhood over a boundary loop of the surface make a band in the
boundary of the 3-manifold.  Lifted to a positive plane it is a positive band in the torus of two
angles.

## Main results

* `Sutured.TraceClass.isBand_of_lift`: the lifted band.
-/

open Set Function Filter Topology FloerAnalysis FloerAnalysis.Isotopy HeegaardFloer
open scoped Manifold ContDiff Real

noncomputable section

namespace Sutured.TraceClass

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

section Lift

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {c : S × ℝ → M}
  {b : Circle → S} {p : ℂ → M} {k : ℝ × ℝ → ℂ}

omit [CompactSpace M] [T2Space M] in
theorem isPositiveFrame_smul {q : M} {ν x y : TangentSpace (𝓡∂ 3) q} {r : ℝ} (hr : 0 < r)
    (h : IsPositiveFrame o q ![ν, x, y]) : IsPositiveFrame o q ![ν, x, r • y] := by
  rw [isPositiveFrame_iff_det] at h ⊢
  have e : frameDet ![ν, x, r • y] = r * frameDet ![ν, x, y] := by
    have key : ∀ u v w : E3, spaceDet ![u, v, r • w] = r * spaceDet ![u, v, w] := fun u v w => by
      simp [spaceDet, Module.Basis.det_apply, Matrix.det_fin_three, Module.Basis.toMatrix_apply]
      ring
    exact key ν x y
  rw [e, mul_left_comm]
  exact mul_pos hr h

/-- The lift of the band over a boundary loop to a positive plane is a positive band. -/
theorem isBand_of_lift (hc : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ c) (hcj : Injective c)
    (hci : ∀ p, Injective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) c p))
    (hcb : ∀ x ∈ (𝓡∂ 2).boundary S, ∀ t, c (x, t) ∈ (𝓡∂ 3).boundary M)
    (hb : IsBoundaryLoop o c b) (hp : IsPositivePlane o p) (hkc : Continuous k)
    (hk : ∀ u, p (k u) = c (b (Circle.exp u.1), Real.sin u.2))
    (hpr : ∀ u v, AngleTorus.proj (k u) = AngleTorus.proj (k v) ↔ p (k u) = p (k v)) :
    ContDiff ℝ ∞ k ∧ IsBand (AngleTorus.proj ∘ k) ∧ IsPositiveAt (AngleTorus.proj ∘ k) 0 ∧
      ∀ u : ℝ × ℝ, |u.2| < 1 → Bijective (fderiv ℝ k u) := by
  have hβ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (b ∘ Circle.exp) := hb.contMDiff.comp contMDiff_circleExp
  have hs := contMDiff_band hc hβ
  have hσ : ContDiff ℝ ∞ fun u : ℝ × ℝ => (u.1, Real.sin u.2) :=
    contDiff_fst.prodMk (Real.contDiff_sin.comp contDiff_snd)
  have hg := hs.comp hσ.contMDiff
  obtain ⟨hks, hpos⟩ := hp.lift hg hkc hk
  have hpos' : ∀ u : ℝ × ℝ, |u.2| < 1 → 0 < signedArea (fderiv ℝ k u (1, 0))
      (fderiv ℝ k u (0, 1)) := fun u hu => hpos u fun ν hν => by
    have h1 := isPositiveFrame_smul (Real.cos_pos_of_mem_Ioo (x := u.2)
      (by rw [abs_lt] at hu; constructor <;> linarith [Real.pi_gt_three]))
      (hb.positive_band hc hci hcb (u.1, Real.sin u.2) ν hν)
    have hd : HasFDerivAt (fun u : ℝ × ℝ => (u.1, Real.sin u.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (Real.cos u.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) u :=
      hasFDerivAt_fst.prodMk ((Real.hasDerivAt_sin u.2).comp_hasFDerivAt u hasFDerivAt_snd)
    have h2 := ((hs (u.1, Real.sin u.2)).mdifferentiableAt (by simp)).hasMFDerivAt.comp u
      hd.hasMFDerivAt
    rw [h2.mfderiv]
    have e1 : ∀ D : ℝ × ℝ →L[ℝ] E3, D (1, Real.cos u.2 • (0 : ℝ)) = D (1, 0) := fun D => by simp
    have e2 : ∀ D : ℝ × ℝ →L[ℝ] E3, D (0, Real.cos u.2 • (1 : ℝ)) = Real.cos u.2 • D (0, 1) :=
      fun D => by rw [← map_smul, Prod.smul_mk, smul_zero]
    exact (congrArg₂ (fun a e : E3 => IsPositiveFrame o (c (b (Circle.exp u.1), Real.sin u.2))
      ![(ν : E3), a, e]) (e1 _) (e2 _)).mpr h1
  have key := isBand_proj hks (fun s t => (hpr _ _).2 (by rw [hk, hk, Circle.exp_add_two_pi]))
    (fun u v hu hv h => ?_) hpos'
  · exact ⟨hks, key.1, key.2, fun u hu => bijective_of_signedArea_pos (hpos' u hu)⟩
  · rw [hpr, hk, hk] at h
    have h1 := hcj h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (hb.injective (congrArg Prod.fst h1))
    rw [abs_lt] at hu hv
    exact ⟨Real.injOn_sin ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
      ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩ (congrArg Prod.snd h1),
      m, by linarith⟩

end Lift

end Sutured.TraceClass
