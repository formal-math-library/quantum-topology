/-
Existence of flows across a surface in a 3-manifold and across the boundary.
-/
import Canon.Bridge.Proofs.Manifold3.BoundaryIsotopy.DefiningFunction
import Canon.Bridge.Proofs.Manifold3.BoundaryIsotopy.PushIn
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Embedding
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.Manifold3.Proofs.BoundaryIsotopy.RimFlow
import Canon.Lemmas.Manifold3.Proofs.BoundaryIsotopy.RisingFlow
import Mathlib.Analysis.Calculus.Deriv.Shift

/-!
# Flows across a surface and across the boundary exist

If a properly embedded surface in a compact 3-manifold separates a closed region from the rest, then
some flow leaves the region through the surface and enters the manifold through its boundary.

## Main results

* `Manifold3.injective_mfderiv_flow`: a flow that crosses a level set is regular there.
* `Manifold3.exists_isRimFlow`: the flow.
-/

open Set Filter Function Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]

/-- A flow that crosses the level set of a function moves a submanifold of this level set to a
family of disjoint copies, as far as the differential sees. -/
theorem injective_mfderiv_flow {F H X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {J : ModelWithCorners ℝ F H} [TopologicalSpace X] [ChartedSpace H X]
    {φ : ℝ → M → M} (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) (𝓡∂ 3) ∞ fun q : ℝ × M => φ q.1 q.2)
    (h0 : ∀ p, φ 0 p = p) (hadd : ∀ s t p, φ (s + t) p = φ s (φ t p)) {j : X → M}
    (hj : ContMDiff J (𝓡∂ 3) ∞ j) (hjd : ∀ x, Injective (mfderiv J (𝓡∂ 3) j x)) {g : M → ℝ}
    (hg : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ g) (hgj : ∀ x, g (j x) = 0)
    (hd : ∀ x, deriv (fun s => g (φ s (j x))) 0 ≠ 0) (q : ℝ × X) :
    Injective (mfderiv (𝓘(ℝ, ℝ).prod J) (𝓡∂ 3) (fun q : ℝ × X => φ q.1 (j q.2)) q) := by
  set Ψ : ℝ × X → M := fun q => φ q.1 (j q.2)
  set Γ : ℝ × X → M := fun p => φ (-q.1) (Ψ p)
  have hΨ : ContMDiff (𝓘(ℝ, ℝ).prod J) (𝓡∂ 3) ∞ Ψ :=
    hφ.comp (contMDiff_fst.prodMk (hj.comp contMDiff_snd))
  have hφs : ∀ s, ContMDiff (𝓡∂ 3) (𝓡∂ 3) ∞ (φ s) := fun s =>
    hφ.comp (contMDiff_const.prodMk contMDiff_id)
  have hΓ : ContMDiff (𝓘(ℝ, ℝ).prod J) (𝓡∂ 3) ∞ Γ := (hφs _).comp hΨ
  have hΓe : ∀ p, Γ p = φ (p.1 - q.1) (j p.2) := fun p => by
    show φ (-q.1) (φ p.1 (j p.2)) = _
    rw [← hadd, neg_add_eq_sub]
  refine Injective.of_comp (f := mfderiv (𝓡∂ 3) (𝓡∂ 3) (φ (-q.1)) (Ψ q)) ?_
  have h1 : mfderiv (𝓘(ℝ, ℝ).prod J) (𝓡∂ 3) Γ q =
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) (φ (-q.1)) (Ψ q)).comp (mfderiv (𝓘(ℝ, ℝ).prod J) (𝓡∂ 3) Ψ q) :=
    mfderiv_comp q ((hφs _).mdifferentiableAt (by simp)) (hΨ.mdifferentiableAt (by simp))
  suffices h : Injective (mfderiv (𝓘(ℝ, ℝ).prod J) (𝓡∂ 3) Γ q) by
    intro v w hvw
    exact h ((DFunLike.congr_fun h1 v).trans (hvw.trans (DFunLike.congr_fun h1 w).symm))
  have hΓq : Γ q = j q.2 := by rw [hΓe, sub_self, h0]
  let A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s => Γ (s, q.2)) q.1
  let B : F →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv J (𝓡∂ 3) j q.2
  let G : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) g (j q.2)
  have hΓj : (fun x => Γ (q.1, x)) = j := funext fun x => by rw [hΓe, sub_self, h0]
  have hD : ∀ v : ℝ × F, mfderiv (𝓘(ℝ, ℝ).prod J) (𝓡∂ 3) Γ q v = A v.1 + B v.2 := fun v => by
    have h := mfderiv_prod_eq_add_apply (v := v) (hΓ.mdifferentiableAt (x := q) (by simp))
    rw [hΓj] at h
    exact h
  have hgd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) g (j q.2) := hg.mdifferentiableAt (by simp)
  have hGB : ∀ w, G (B w) = 0 := fun w =>
    DFunLike.congr_fun (hasMFDerivAt_unique (hgd.hasMFDerivAt.comp q.2
      (hj.mdifferentiableAt (by simp)).hasMFDerivAt) ((hasMFDerivAt_const (0 : ℝ)
        q.2).congr_of_eventuallyEq (Eventually.of_forall hgj))) w
  have hGA : G (A 1) ≠ 0 := by
    have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s => Γ (s, q.2)) q.1 :=
      (hΓ.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
    have h3 : HasFDerivAt (fun s => g (Γ (s, q.2))) (G.comp A) q.1 := by
      have h4 := hgd.hasMFDerivAt
      rw [← hΓq] at h4
      have h5 := (h4.comp q.1 h2.hasMFDerivAt).hasFDerivAt
      rwa [hΓq] at h5
    have h4 : deriv (fun s => g (Γ (s, q.2))) q.1 = G (A 1) := h3.hasDerivAt.deriv
    rw [← h4]
    simp only [hΓe]
    rw [deriv_comp_sub_const (fun s => g (φ s (j q.2))), sub_self]
    exact hd _
  have hi : ∀ v : ℝ × F, A v.1 + B v.2 = 0 → v = 0 := fun v hv => by
    have h2 : A v.1 = v.1 • A 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    have h3 : v.1 * G (A 1) = 0 := by
      have h4 := congrArg G hv
      rwa [map_add, hGB, add_zero, h2, map_smul, map_zero] at h4
    have h4 : v.1 = 0 := (mul_eq_zero.1 h3).resolve_right hGA
    rw [h4, map_zero, zero_add] at hv
    exact Prod.ext h4 (hjd q.2 (hv.trans (map_zero B).symm))
  let D : ℝ × F →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓘(ℝ, ℝ).prod J) (𝓡∂ 3) Γ q
  exact (injective_iff_map_eq_zero D).2 fun v hv => hi v ((hD v).symm.trans hv)

/-- **A flow across the surface and the boundary exists.** -/
theorem exists_isRimFlow [T2Space M] [CompactSpace M] [IsManifold (𝓡∂ 3) ∞ M] {S : Type*}
    [TopologicalSpace S] [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] {i : S → M}
    (hi : IsProperlyEmbedded (𝓡∂ 2) (𝓡∂ 3) i) {R : Set M} (hR : IsClosed R) (hiR : range i ⊆ R)
    (hRo : IsOpen (R \ range i)) (hin : ∀ x, i x ∈ closure (R \ range i))
    (hout : ∀ x, i x ∈ closure Rᶜ) :
    ∃ e φ ε, IsRimFlow i R e φ ε := by
  have his : ContMDiff (𝓡∂ 2) (𝓡∂ 3) ∞ i := hi.isSmoothEmbedding.contMDiff
  have hid : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡∂ 3) i x) := fun x =>
    (hi.isSmoothEmbedding.isImmersion.isImmersionAt x).mfderiv_injective (by simp)
  have hic : IsCompact (range i) := isCompact_range his.continuous
  obtain ⟨f, hf, hf0, hfR, hreg⟩ := exists_definingFunction hi hR hiR hRo hin hout hic.isClosed
  obtain ⟨e, τ, he, hei, hed, heI, hef, hτ, hτr, hτb, hτv⟩ := exists_pushIn hf fun q hq =>
    hreg q ((hf0 q).2 hq)
  have hbc : IsCompact ((𝓡∂ 3).boundary M) :=
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ 3) (M := M) (n := ∞) (by simp)).isCompact
  have hef0 : ∀ x, f (e (i x)) = 0 := fun x => by
    rw [← sign_eq_zero_iff, hef, (hf0 _).1 (mem_range_self x), sign_zero]
  have hv : ∀ p, ∃ v : EuclideanSpace ℝ (Fin 3),
      (p ∈ e '' range i → (0 : ℝ) < mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f p v) ∧
      (p ∈ e '' (𝓡∂ 3).boundary M → (0 : ℝ) < mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) τ p v) := fun p => by
    by_cases h1 : p ∈ e '' range i
    · obtain ⟨_, ⟨x, rfl⟩, rfl⟩ := h1
      obtain ⟨u, -, hu⟩ := hreg _ ((hf0 _).2 (hef0 x))
      by_cases h2 : e (i x) ∈ e '' (𝓡∂ 3).boundary M
      · obtain ⟨v, hvτ, hvf⟩ := hτv (i x) (hei.mem_set_image.1 h2)
        let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (e (i x))
        let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) τ (e (i x))
        have hA : A v = 0 := hvf ((hf0 _).1 (mem_range_self x))
        have hB : 0 < B v := hvτ
        refine ⟨u + ((|B u| + 1) / B v) • v, fun _ => ?_, fun _ => ?_⟩
        · show 0 < A (u + _)
          rw [map_add, map_smul, hA, smul_zero, add_zero]
          exact hu
        · show 0 < B (u + _)
          rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hB.ne']
          linarith [neg_abs_le (B u)]
      · exact ⟨u, fun _ => hu, fun h => (h2 h).elim⟩
    · by_cases h2 : p ∈ e '' (𝓡∂ 3).boundary M
      · obtain ⟨q, hq, rfl⟩ := h2
        exact (hτv q hq).imp fun v hv => ⟨fun h => (h1 h).elim, fun _ => hv.1⟩
      · exact ⟨0, fun h => (h1 h).elim, fun h => (h2 h).elim⟩
  obtain ⟨φ, ε, hε, hφ, hφ0, hφa, hφf, hφτ, hdf, hdτ⟩ := exists_rising_flow hf hτ
    (K₁ := e '' range i) (K₂ := e '' (𝓡∂ 3).boundary M) (hic.image he.continuous)
    (hbc.image he.continuous) (by rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨hef0 x, heI _⟩)
    (by rintro _ ⟨p, hp, rfl⟩; exact ⟨(hτb p).2 hp, heI _⟩) hv
  refine ⟨e, φ, ε, hε, he, hei, hed, heI, hφ, hφ0, hφa, fun p hp s hs => ?_, fun p hp s hs h => ?_,
    fun x s hs => ?_, fun x s hs h => ?_, fun q => ?_, fun q => ?_⟩
  · have h1 := (hφτ _ (mem_image_of_mem e hp) s hs).1
    obtain ⟨q, hq⟩ := (hτr _).2 h1.le
    refine ⟨q, ?_, hq⟩
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    intro h
    rw [← hq, (hτb q).2 h] at h1
    exact h1.false
  · exact ((hτr _).1 h).not_gt (hφτ _ (mem_image_of_mem e hp) s hs).2
  · rintro ⟨q, hq, h⟩
    have h1 := (hφf _ (mem_image_of_mem e (mem_range_self x)) s hs).1
    rw [← h, ← sign_eq_one_iff, hef, sign_eq_one_iff] at h1
    exact h1.not_ge ((hfR q).1 hq)
  · obtain ⟨q, hq⟩ := h
    have h1 := (hφf _ (mem_image_of_mem e (mem_range_self x)) s hs).2
    rw [← hq, ← sign_eq_neg_one_iff, hef, sign_eq_neg_one_iff] at h1
    exact ⟨q, ⟨(hfR q).2 h1.le, fun h => h1.ne ((hf0 q).1 h)⟩, hq⟩
  · refine injective_mfderiv_flow hφ hφ0 hφa (he.comp his) (fun x => ?_) hf hef0
      (fun x => (hdf _ (mem_image_of_mem e (mem_range_self x))).ne') q
    rw [mfderiv_comp x (he.mdifferentiableAt (by simp)) (his.mdifferentiableAt (by simp))]
    exact (hed _).comp (hid x)
  · let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary M) :=
      BoundaryChart.boundaryChartedSpace 3 M
    have : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary M) := BoundaryChart.isManifold_boundary 3 M
    have hv : IsImmersion (𝓡 2) (𝓡∂ 3) ∞ (Subtype.val : (𝓡∂ 3).boundary M → M) :=
      BoundaryChart.isImmersion_subtypeVal _ (BoundaryChart.chartsRestrict_boundaryChartedSpace 3 M)
    refine injective_mfderiv_flow hφ hφ0 hφa (he.comp hv.contMDiff) (fun x => ?_) hτ
      (fun x => (hτb _).2 x.2) (fun x => (hdτ _ (mem_image_of_mem e x.2)).ne') q
    rw [mfderiv_comp x (he.mdifferentiableAt (by simp)) (hv.contMDiff.mdifferentiableAt (by simp))]
    exact (hed _).comp ((hv.isImmersionAt x).mfderiv_injective (by simp))

end Manifold3
