/-
Parametrisations and normal frames of regular zero sets of codimension two.
-/
import Canon.Lemmas.Manifold.ConeAnglePiMetric.Tube.ZeroSet
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Parametrisations and normal frames

A regular zero set of codimension two is near each of its points the graph of a smooth map over
its tangent space, and it has there a smooth orthonormal frame of the normal space, got by
orthogonal projection from a frame at the point.

## Main results

* `Manifold.ConeTube.IsRegularZeroSet.exists_parametrisation`
* `Manifold.ConeTube.exists_normalFrame`
-/

open Metric Filter Set Module Function
open scoped ContDiff Topology InnerProductSpace InnerProduct

noncomputable section

namespace Manifold.ConeTube

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {S : Set E} {p : E} {k : ℕ}

/-- Near a point of a regular zero set of codimension two the set is the image of a smooth map of
`ℝᵏ`, inverted by a linear map. -/
theorem IsRegularZeroSet.exists_parametrisation (hS : IsRegularZeroSet S)
    (hk : finrank ℝ E = k + 2) (hp : p ∈ S) :
    ∃ (W : Set (EuclideanSpace ℝ (Fin k))) (σ : EuclideanSpace ℝ (Fin k) → E)
      (L : E →L[ℝ] EuclideanSpace ℝ (Fin k)) (U : Set E),
      IsOpen W ∧ 0 ∈ W ∧ σ 0 = p ∧ ContDiffOn ℝ ∞ σ W ∧ IsOpen U ∧ p ∈ U ∧
      (∀ q ∈ W, σ q ∈ U ∩ S ∧ L (σ q - p) = q) ∧
      ∀ x ∈ U ∩ S, L (x - p) ∈ W ∧ σ (L (x - p)) = x := by
  obtain ⟨U, F, hU, hpU, hF, hz, hs⟩ := hS p hp
  set A := fderiv ℝ F p
  set K := LinearMap.ker A.toLinearMap
  have hK : finrank ℝ K = k := by
    have h := A.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hs, finrank_top, Complex.finrank_real_complex, hk] at h
    show finrank ℝ (LinearMap.ker A.toLinearMap) = k
    omega
  let b := (stdOrthonormalBasis ℝ K).reindex (finCongr hK)
  let L : E →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    (b.repr.toContinuousLinearEquiv : K →L[ℝ] EuclideanSpace ℝ (Fin k)).comp
      K.orthogonalProjectionOnto
  have hD : Injective (L.prod A) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hv
    have h1 : K.orthogonalProjectionOnto v = 0 :=
      b.repr.toContinuousLinearEquiv.map_eq_zero_iff.1 hv.1
    have h2 := K.orthogonalProjectionOnto_mem_subspace_eq_self ⟨v, hv.2⟩
    rw [h1] at h2
    simpa using congrArg Subtype.val h2.symm
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin k) × ℂ :=
    (LinearEquiv.ofBijective (L.prod A).toLinearMap ⟨hD,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (L.prod A).toLinearMap) (by simp [hk, Complex.finrank_real_complex])).1 hD⟩
      ).toContinuousLinearEquiv
  let Φ : E → EuclideanSpace ℝ (Fin k) × ℂ := fun x => (L (x - p), F x)
  have hΦ : ContDiffOn ℝ ∞ Φ U :=
    (L.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn.prodMk hF
  have hΦp : HasFDerivAt Φ (e : E →L[ℝ] _) p :=
    ((L.hasFDerivAt).comp p ((hasFDerivAt_id p).sub_const p)).prodMk
      ((hF.contDiffAt (hU.mem_nhds hpU)).differentiableAt (by simp)).hasFDerivAt
  let h := (hΦ.contDiffAt (hU.mem_nhds hpU)).toOpenPartialHomeomorph Φ hΦp (by simp)
  set s := h.source ∩ (U ∩ fderiv ℝ Φ ⁻¹'
    range ((↑) : (E ≃L[ℝ] EuclideanSpace ℝ (Fin k) × ℂ) → E →L[ℝ] EuclideanSpace ℝ (Fin k) × ℂ))
  have hso : IsOpen s := h.open_source.inter
    ((hΦ.continuousOn_fderiv_of_isOpen hU (by simp)).isOpen_inter_preimage hU
      ContinuousLinearEquiv.isOpen)
  have hps : p ∈ s := ⟨(hΦ.contDiffAt (hU.mem_nhds hpU)).mem_toOpenPartialHomeomorph_source hΦp
    (by simp), hpU, e, hΦp.fderiv.symm⟩
  have hsymm : ∀ x ∈ s, h.symm (Φ x) = x := fun x hx => h.left_inv hx.1
  have himage : IsOpen (Φ '' s) := h.isOpen_image_of_subset_source hso inter_subset_left
  have hsmooth : ContDiffOn ℝ ∞ h.symm (Φ '' s) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨e', he'⟩ := hx.2.2
    have hxΦ := (hΦ.contDiffAt (hU.mem_nhds hx.2.1))
    exact (h.contDiffAt_symm (h.map_source hx.1) (f₀' := e') (by
      rw [h.left_inv hx.1, he']
      exact (hxΦ.differentiableAt (by simp)).hasFDerivAt)
      (by rw [h.left_inv hx.1]; exact hxΦ)).contDiffWithinAt
  refine ⟨(fun q => (q, (0 : ℂ))) ⁻¹' (Φ '' s), fun q => h.symm (q, 0), L, s,
    himage.preimage (by fun_prop), ?_, ?_,
    hsmooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn (mapsTo_preimage _ _),
    hso, hps, fun q hq => ?_, fun x hx => ?_⟩
  · exact ⟨p, hps, by simp [Φ, (hz p hpU).1 hp]⟩
  · show h.symm (0, 0) = p
    rw [← hsymm p hps]
    simp [Φ, (hz p hpU).1 hp]
  · obtain ⟨x, hx, he⟩ := hq
    simp only [← he, hsymm x hx]
    exact ⟨⟨hx, (hz x hx.2.1).2 (congrArg Prod.snd he)⟩, congrArg Prod.fst he⟩
  · have he : Φ x = (L (x - p), 0) := by simp [Φ, (hz x hx.1.2.1).1 hx.2]
    refine ⟨⟨x, hx.1, he⟩, ?_⟩
    show h.symm (L (x - p), 0) = x
    rw [← he, hsymm x hx.1]

/-- A smooth family of injective linear maps of `ℝᵏ` into a space of dimension `k + 2` has near
each parameter a smooth family of isometries of `ℂ` onto the orthogonal complements. -/
theorem exists_normalFrame {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {W : Set X}
    (hW : IsOpen W) {A : X → EuclideanSpace ℝ (Fin k) →L[ℝ] E} (hA : ContDiffOn ℝ ∞ A W)
    (hinj : ∀ x ∈ W, Injective (A x)) (hk : finrank ℝ E = k + 2) {x₀ : X} (hx₀ : x₀ ∈ W) :
    ∃ (W' : Set X) (M : X → ℂ →L[ℝ] E), IsOpen W' ∧ x₀ ∈ W' ∧ W' ⊆ W ∧ ContDiffOn ℝ ∞ M W' ∧
      ∀ x ∈ W', (∀ z z', ⟪M x z, M x z'⟫_ℝ = ⟪z, z'⟫_ℝ) ∧ ∀ z v, ⟪M x z, A x v⟫_ℝ = 0 := by
  let adj : (EuclideanSpace ℝ (Fin k) →L[ℝ] E) →L[ℝ] E →L[ℝ] EuclideanSpace ℝ (Fin k) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun B => ContinuousLinearMap.adjoint B
        map_add' := map_add ContinuousLinearMap.adjoint
        map_smul' := fun c B => by simp }
  let B : X → EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) := fun x =>
    (adj (A x)).comp (A x)
  let P : X → E →L[ℝ] E := fun x =>
    ContinuousLinearMap.id ℝ E - (A x).comp ((B x).inverse.comp (adj (A x)))
  have hBinv : ∀ x ∈ W, ∃ e : EuclideanSpace ℝ (Fin k) ≃L[ℝ] EuclideanSpace ℝ (Fin k),
      (e : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) = B x := fun x hx => by
    have hB : Injective (B x) := (injective_iff_map_eq_zero _).2 fun u hu => by
      refine (injective_iff_map_eq_zero _).1 (hinj x hx) u
        (inner_self_eq_zero (𝕜 := ℝ).1 ?_)
      rw [← ContinuousLinearMap.adjoint_inner_left]
      show ⟪B x u, u⟫_ℝ = 0
      rw [hu, inner_zero_left]
    exact ⟨(LinearEquiv.ofBijective (B x).toLinearMap
      ⟨hB, LinearMap.injective_iff_surjective.1 hB⟩).toContinuousLinearEquiv, rfl⟩
  have hPs : ContDiffOn ℝ ∞ P W := by
    have hadj : ContDiffOn ℝ ∞ (fun x => adj (A x)) W := adj.contDiff.comp_contDiffOn hA
    refine contDiffOn_const.sub (hA.clm_comp (ContDiffOn.clm_comp (fun x hx => ?_) hadj))
    obtain ⟨e, he⟩ := hBinv x hx
    refine ContDiffAt.comp_contDiffWithinAt x (g := ContinuousLinearMap.inverse) ?_
      (hadj.clm_comp hA x hx)
    show ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (B x)
    rw [← he]
    exact contDiffAt_map_inverse e
  have hP0 : ∀ x ∈ W, ∀ u v, ⟪P x u, A x v⟫_ℝ = 0 := fun x hx u v => by
    obtain ⟨e, he⟩ := hBinv x hx
    have h : adj (A x) (P x u) = 0 := by
      show adj (A x) (u - A x ((B x).inverse (adj (A x) u))) = 0
      rw [map_sub, ← he, ContinuousLinearMap.inverse_equiv]
      show _ - B x (e.symm _) = 0
      rw [← he]
      simp
    rw [← ContinuousLinearMap.adjoint_inner_left (A x) v (P x u)]
    show ⟪adj (A x) (P x u), v⟫_ℝ = 0
    rw [h, inner_zero_left]
  have hPfix : ∀ u, (∀ v, ⟪u, A x₀ v⟫_ℝ = 0) → P x₀ u = u := fun u hu => by
    have h : adj (A x₀) u = 0 := ext_inner_right ℝ fun v => by
      rw [inner_zero_left]
      exact (ContinuousLinearMap.adjoint_inner_left (A x₀) v u).trans (hu v)
    show u - A x₀ ((B x₀).inverse (adj (A x₀) u)) = u
    simp [h]
  set N := (LinearMap.range (A x₀).toLinearMap)ᗮ
  have hN : finrank ℝ N = 2 := by
    have h := (LinearMap.range (A x₀).toLinearMap).finrank_add_finrank_orthogonal
    rw [LinearMap.finrank_range_of_inj (hinj x₀ hx₀), finrank_euclideanSpace_fin, hk] at h
    show finrank ℝ (LinearMap.range (A x₀).toLinearMap)ᗮ = 2
    omega
  let b := (stdOrthonormalBasis ℝ N).reindex (finCongr hN)
  have hb : ∀ j v, ⟪(b j : E), A x₀ v⟫_ℝ = 0 := fun j v => by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).1 (b j).2 _ ⟨v, rfl⟩
  let v₁ : X → E := fun x => P x (b 0)
  let N₁ : X → E := fun x => ‖v₁ x‖⁻¹ • v₁ x
  let v₂ : X → E := fun x => P x (b 1) - ⟪N₁ x, P x (b 1)⟫_ℝ • N₁ x
  let N₂ : X → E := fun x => ‖v₂ x‖⁻¹ • v₂ x
  have hv₁ : ContDiffOn ℝ ∞ v₁ W := hPs.clm_apply contDiffOn_const
  set W₁ := W ∩ v₁ ⁻¹' {0}ᶜ
  have hW₁ : IsOpen W₁ := hv₁.continuousOn.isOpen_inter_preimage hW isOpen_compl_singleton
  have hN₁ : ContDiffOn ℝ ∞ N₁ W₁ :=
    (((hv₁.mono inter_subset_left).norm ℝ fun x hx => hx.2).inv
      fun x hx => norm_ne_zero_iff.2 hx.2).smul (hv₁.mono inter_subset_left)
  have hv₂ : ContDiffOn ℝ ∞ v₂ W₁ :=
    ((hPs.mono inter_subset_left).clm_apply contDiffOn_const).sub
      ((hN₁.inner ℝ ((hPs.mono inter_subset_left).clm_apply contDiffOn_const)).smul hN₁)
  set W₂ := W₁ ∩ v₂ ⁻¹' {0}ᶜ
  have hW₂ : IsOpen W₂ := hv₂.continuousOn.isOpen_inter_preimage hW₁ isOpen_compl_singleton
  have hN₂ : ContDiffOn ℝ ∞ N₂ W₂ :=
    (((hv₂.mono inter_subset_left).norm ℝ fun x hx => hx.2).inv
      fun x hx => norm_ne_zero_iff.2 hx.2).smul (hv₂.mono inter_subset_left)
  have h10 : v₁ x₀ = b 0 := hPfix _ (hb 0)
  have horth : ∀ i j, ⟪(b i : E), b j⟫_ℝ = if i = j then 1 else 0 := fun i j => by
    rw [← Submodule.coe_inner, orthonormal_iff_ite.1 b.orthonormal]
  have h20 : v₂ x₀ = b 1 := by
    have h01 : ⟪N₁ x₀, (b 1 : E)⟫_ℝ = 0 := by simp [N₁, h10, inner_smul_left, horth]
    simp [v₂, hPfix _ (hb 1), h01]
  refine ⟨W₂, fun x => Complex.reCLM.smulRight (N₁ x) + Complex.imCLM.smulRight (N₂ x), hW₂,
    ⟨⟨hx₀, ?_⟩, ?_⟩, inter_subset_left.trans inter_subset_left, ?_, fun x hx => ?_⟩
  · rw [mem_preimage, h10]
    simpa using b.orthonormal.ne_zero 0
  · rw [mem_preimage, h20]
    simpa using b.orthonormal.ne_zero 1
  · exact (contDiffOn_const.smulRight (hN₁.mono inter_subset_left)).add
      (contDiffOn_const.smulRight hN₂)
  · have hxW : x ∈ W := hx.1.1
    have m1 : ‖N₁ x‖ = 1 := by simp [N₁, norm_smul, norm_ne_zero_iff.2 hx.1.2]
    have m2 : ‖N₂ x‖ = 1 := by simp [N₂, norm_smul, norm_ne_zero_iff.2 hx.2]
    have n12 : ⟪N₁ x, N₂ x⟫_ℝ = 0 := by
      simp only [N₂, inner_smul_right]
      rw [show ⟪N₁ x, v₂ x⟫_ℝ = 0 by simp [v₂, inner_sub_right, inner_smul_right, m1]]
      simp
    have n21 : ⟪N₂ x, N₁ x⟫_ℝ = 0 := by rw [real_inner_comm, n12]
    have o1 : ∀ v, ⟪N₁ x, A x v⟫_ℝ = 0 := fun v => by
      simp [N₁, v₁, inner_smul_left, hP0 x hxW]
    refine ⟨fun z z' => ?_, fun z v => ?_⟩
    · simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, m1, m2, n12,
        n21, Complex.inner]
    · simp [inner_add_left, inner_smul_left, o1, N₂, v₂, inner_sub_left, hP0 x hxW]

end Manifold.ConeTube
