/-
The lines of a field of the plug at points where it is a product.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Collar
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Coordinates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Handle

/-!
# Lines through a product

Where a field of the plug is the product of the Heegaard surface and an interval, the lines through
the pages have length one, and the quarter turn about them is the complex structure of the surface.

## Main results

* `SeibergWitten.HeegaardPlug.ExactField.IsProductAt.isLineMap`: these lines are coordinates along
  the field.
* `SeibergWitten.HeegaardPlug.PlugField.im_conj_mul_pos`: the coordinates near a curve are positive
  for the complex structure of the surface.
-/

open Complex Filter Manifold Matrix Set Topology
open SeibergWitten.VortexSurface
open scoped ComplexConjugate ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {C : Set S} {σ w δ : ℝ}
  {P : ℂ → S}

/-- Coordinates along the field depend only on the map near the point. -/
theorem ExactField.IsLineMap.congr_of_eventuallyEq {F : ExactField o} {τ : ℝ} {ν : ℂ}
    {n n' : ℂ × ℝ → M} {p : ℂ × ℝ} (h : F.IsLineMap τ ν n p) (hn : n' =ᶠ[𝓝 p] n) :
    F.IsLineMap τ ν n' p := by
  have h1 : n' p = n p := hn.self_of_nhds
  let D (n : ℂ × ℝ → M) : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) n p
  have h2 : D n' = D n := hn.mfderiv_eq
  refine ⟨h.contMDiffAt.congr_of_eventuallyEq hn, h1.symm ▸ h.dotProduct_self, ?_, ?_, ?_⟩
  · change D n' (0, 1) = (τ • F.vector (F.field (n' p)) (n' p) : EuclideanSpace ℝ (Fin 3))
    rw [h1, h2]
    exact h.mfderiv_apply
  · change leftMul F.isFrame F.field (n' p) (0, D n' (1, 0)) = (0, D n' (ν, 0))
    rw [h1, h2]
    exact h.leftMul_apply
  · change extDeriv (𝓡 3) F.form (n' p) ![D n' (1, 0), D n' (I, 0)] = 1
    rw [h1, h2]
    exact h.extDeriv_apply

/-- **The lines of a product** run along the field, and the quarter turn is the complex structure of
the surface. -/
theorem ExactField.IsProductAt.isLineMap {N : ExactField o} {k : S → ℝ} {f : S × ℝ → M}
    {z ν : ℂ} {t₀ t : ℝ} (hN : N.IsProductAt k f (P z, t₀ - σ * t))
    (hP : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P z)
    (hf : ContMDiffAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f (P z, t₀ - σ * t))
    (hE :
      let v (u : ℂ) : TangentSpace (𝓡 3) (f (P z, t₀ - σ * t)) :=
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) f (P z, t₀ - σ * t)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z u, (0 : ℝ))
      extDeriv (𝓡 3) N.form (f (P z, t₀ - σ * t)) ![v 1, v I] = 1)
    (h1 : N.field (f (P z, t₀ - σ * t)) ⬝ᵥ N.field (f (P z, t₀ - σ * t)) = 1)
    (h0 : ∀ᶠ y in 𝓝 z, k (P y) = 0) (hν : (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z ν) =
      I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z (1 : ℂ))) {n : ℂ × ℝ → M}
    (hn : ∀ᶠ p in 𝓝 (z, t), n p = f (P p.1, t₀ - σ * p.2)) :
    N.IsLineMap (-σ) ν n (z, t) := by
  let m (p : ℂ × ℝ) : S × ℝ := (P p.1, t₀ - σ * p.2)
  have h3 : ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞ m (z, t) :=
    (hP.comp (z, t) contDiff_fst.contMDiff.contMDiffAt).prodMk
      (contDiff_const.sub (contDiff_const.mul contDiff_snd)).contMDiff.contMDiffAt
  let A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z
  let B : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) f (P z, t₀ - σ * t)
  have h4 : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) m (z, t)
      ((A.comp (.fst ℝ ℂ ℝ)).prod (-(σ • .snd ℝ ℂ ℝ))) :=
    ((hP.mdifferentiableAt (by simp)).hasMFDerivAt.comp (z, t)
      (ContinuousLinearMap.fst ℝ ℂ ℝ).hasFDerivAt.hasMFDerivAt).prodMk
        (((ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.const_mul σ).const_sub t₀).hasMFDerivAt
  have h5 (v : ℂ × ℝ) : (show EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (f ∘ m) (z, t) v) = B (A v.1, -(σ * v.2)) :=
    DFunLike.congr_fun (HasMFDerivAt.comp (z, t) (hf.mdifferentiableAt (by simp)).hasMFDerivAt
      h4).mfderiv v
  have h6 (v : ℂ) : (show EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (f ∘ m) (z, t) (v, (0 : ℝ))) = B (A v, 0) :=
    (h5 _).trans (by simp)
  refine ExactField.IsLineMap.congr_of_eventuallyEq (n := f ∘ m)
    ⟨ContMDiffAt.comp (z, t) hf h3, h1, (h5 _).trans ?_, ?_,
      (congrArg₂ (fun u v => extDeriv (𝓡 3) N.form (f (m (z, t))) ![u, v]) (h6 1)
        (h6 I)).trans hE⟩ hn
  · have h7 : (A 0, -(σ * 1)) = -σ • ((0, 1) : ℂ × ℝ) := by simp
    exact (congrArg B h7).trans ((map_smul B _ _).trans (congrArg (-σ • ·) hN.mfderiv_apply))
  · have h7 := hN.leftMul_apply (A 1)
    have h8 (v : ℂ) : (show ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) k (P z) (A v)) = 0 := by
      have h8 := (HasMFDerivAt.comp z (hN.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
        (hP.mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
      refine (DFunLike.congr_fun h8 v).symm.trans ?_
      exact DFunLike.congr_fun ((EventuallyEq.mfderiv_eq h0).trans mfderiv_const) v
    rw [show I * A 1 = A ν from hν.symm] at h7
    simp only [h8, neg_zero] at h7
    exact (congrArg (fun u => leftMul N.isFrame N.field (f (m (z, t)))
      ((0, u) : ℝ × EuclideanSpace ℝ (Fin 3))) (h6 1)).trans (h7.trans
        (congrArg (Prod.mk 0) (h6 ν).symm))

/-- The lines through the pages, where the field is a product. -/
theorem PlugField.isLineMap_page (F : PlugField o ι a b c thin T L) (hP : IsCollar C w δ P)
    {z ν : ℂ} {t₀ t : ℝ} (hz : |z.im| < δ) (hs : (P z, t₀ - σ * t) ∈ F.page.source)
    (hE :
      let v (u : ℂ) : TangentSpace (𝓡 3) (F.page (P z, t₀ - σ * t)) :=
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (P z, t₀ - σ * t)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z u, (0 : ℝ))
      extDeriv (𝓡 3) F.form (F.page (P z, t₀ - σ * t)) ![v 1, v I] = 1)
    (hF : F.IsProductAt F.height F.page (P z, t₀ - σ * t))
    (hh : F.page (P z, t₀ - σ * t) ∉ F.handles) (h0 : ∀ᶠ p in 𝓝 (P z), F.height p = 0)
    (hν : (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z ν) =
      I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z (1 : ℂ))) {n : ℂ × ℝ → M}
    (hn : ∀ᶠ p in 𝓝 (z, t), n p = F.page (P p.1, t₀ - σ * p.2)) :
    F.IsLineMap (-σ) ν n (z, t) :=
  have h1 := hP.contMDiffOn.contMDiffAt ((isOpen_lt (by fun_prop) continuous_const).mem_nhds hz)
  hF.isLineMap h1 (F.isSmoothChart_page.contMDiffOn.contMDiffAt (F.page.open_source.mem_nhds hs)) hE
    (F.dotProduct_self _ hh) (h1.continuousAt.eventually h0) hν hn

/-- **Collars are positive** for the complex structure of the surface. -/
theorem PlugField.im_conj_mul_pos (F : PlugField o ι a b c thin T L) {z : ℂ} {t : ℝ}
    (hE :
      let v (u : ℂ) : TangentSpace (𝓡 3) (F.page (P z, t)) :=
        mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (P z, t)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z u, (0 : ℝ))
      extDeriv (𝓡 3) F.form (F.page (P z, t)) ![v 1, v I] = 1)
    (hF : F.IsProductAt F.height F.page (P z, t)) (h0 : ∀ᶠ p in 𝓝 (P z), F.height p = 0) :
    0 < (conj (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z (1 : ℂ)) *
      (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z I)).im := by
  let A : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z
  let B : ℂ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (P z, t)
  let x := F.page (P z, t)
  let f := F.field x
  let u : Fin 3 → ℝ := F.coord x (B (1, 0))
  have h1 := hF.leftMul_apply 1
  have h2 (v : ℂ) : (show ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) F.height (P z) v) = 0 :=
    DFunLike.congr_fun (Filter.EventuallyEq.mfderiv_eq h0 |>.trans mfderiv_const) v
  simp only [h2, neg_zero, mul_one] at h1
  have h3 := congrArg Prod.snd ((F.leftMul_eq x (0, B (1, 0))).symm.trans h1)
  have h4 (w : ℂ) : B (w, 0) = F.vector (w.re • u + w.im • (f ⨯₃ u)) x := by
    have h5 : ((w, 0) : ℂ × ℝ) = w.re • (1, 0) + w.im • (I, 0) := by
      ext <;> simp
    have h6 : B (1, 0) = F.vector u x := (F.vector_coord x _).symm
    have h7 : B (I, 0) = F.vector (f ⨯₃ u) x := by
      refine h3.symm.trans (congrArg (fun a => F.vector a x) ?_)
      exact (congrArg (· + _) (zero_smul ℝ _)).trans (zero_add _)
    rw [h5, map_add, map_smul, map_smul, h6, h7, ← F.coord_symm_apply, ← F.coord_symm_apply,
      ← F.coord_symm_apply, map_add, map_smul, map_smul]
    rfl
  have h5 : (conj (A 1) * A I).im * (f ⬝ᵥ (u ⨯₃ (f ⨯₃ u))) = 1 := by
    refine Eq.trans ?_ ((F.extDeriv_apply x _ _).symm.trans ((congrArg₂
      (fun v w => extDeriv (𝓡 3) F.form x ![v, w]) (h4 (A 1)).symm (h4 (A I)).symm).trans hE))
    have h6 : (f ⨯₃ u) ⨯₃ u = -(u ⨯₃ (f ⨯₃ u)) := (cross_anticomm _ _).symm
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self, h6,
      dotProduct_add, dotProduct_smul, dotProduct_neg, dotProduct_zero, smul_eq_mul, mul_im,
      conj_re, conj_im, f]
    ring
  have h6 : 0 ≤ f ⬝ᵥ (u ⨯₃ (f ⨯₃ u)) := by
    rw [triple_product_permutation, triple_product_permutation]
    exact dotProduct_self_star_nonneg (f ⨯₃ u)
  change 0 < (conj (A 1) * A I).im
  by_contra h7
  exact absurd (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h7) h6) (by rw [h5]; simp)

end SeibergWitten.HeegaardPlug
