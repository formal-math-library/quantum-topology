/-
The collars of the two sides of a hypersurface with a bicollar.
-/
import Canon.Lemmas.Bordism.GluingPlanar
import Canon.Lemmas.Bordism.LevelCut
import Canon.Lemmas.Checks.BordismB.SeamFunction
import Canon.Lemmas.Manifold.EmbeddedCollar
import Canon.Lemmas.Manifold.ShrunkCollar

/-!
# The collar of one side of a hypersurface

Let a compact manifold `A` with boundary be smoothly embedded in a manifold `X` of the same
dimension.  A bicollar in `X` of a part of the boundary of `A`, one side of which lies in `A`, gives
a collar of this part in `A`.

## Main results

* `Manifold.exists_collar_of_comp`: a collar of `A` from one in `X` with values in `A`.
* `Manifold.exists_collar_of_bicollar`: a collar of `A` from one side of a bicollar in `X`.
-/

open scoped Manifold ContDiff
open Filter Function Set Topology

namespace Manifold

variable {m : ℕ} {A X : Type*} {N : Type} [TopologicalSpace A] [CompactSpace A]
  [ChartedSpace (EuclideanHalfSpace (m + 1)) A] [IsManifold (𝓡∂ (m + 1)) ∞ A]
  [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace (m + 1)) X]
  [IsManifold (𝓡∂ (m + 1)) ∞ X] [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [IsManifold (𝓡 m) ∞ N]

/-- **A collar read in an embedded piece.**  A collar in `X` with values in the image of `A`, which
begins at boundary points of `A`, is the image of a collar in `A`. -/
theorem exists_collar_of_comp [T2Space X] {k : A → X}
    (hk : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ k) (hki : Injective k)
    (hkd : ∀ w, Bijective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) k w))
    {γ : EuclideanHalfSpace 1 × N → X} (hγ : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ γ)
    (hγi : Injective γ)
    (hγd : ∀ p, Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) γ p))
    (hr : ∀ p, γ p ∈ range k)
    (ha : ∀ y, ∃ a ∈ (𝓡∂ (m + 1)).boundary A, k a = γ (halfLineMk 0, y)) :
    ∃ c : EuclideanHalfSpace 1 × N → A, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c ∧
      Injective c ∧ ∀ p, k (c p) = γ p := by
  choose c hc using hr
  have hcs : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c := fun p => by
    have : Nonempty A := ⟨c p⟩
    refine ((Checks.EmbeddedPiece.contMDiffOn_invFun hk hki hkd).comp_contMDiff hγ
      (fun p => ⟨c p, hc p⟩) p).congr_of_eventuallyEq (.of_forall fun q => ?_)
    rw [comp_apply, ← hc, leftInverse_invFun hki]
  have hcd : ∀ p, Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c p) := fun p => by
    have h := hγd p
    rw [← (funext hc : k ∘ c = γ), mfderiv_comp p (hk.mdifferentiableAt (by simp))
      (hcs.mdifferentiableAt (by simp))] at h
    exact (Bijective.of_comp_iff' (hkd (c p)) _).1 h
  refine ⟨c, fun ⟨t, y⟩ => ?_, fun p q h => hγi (by rw [← hc, ← hc, h]), hc⟩
  rcases (halfLineCoord_nonneg t).eq_or_lt with ht | ht
  · obtain rfl : t = halfLineMk 0 := (halfLineMk_coord t).symm.trans (congrArg _ ht.symm)
    refine isLocalDiffeomorphAt_halfLine_prod_of_bijective_mfderiv_of_boundary hcs y (hcd _)
      (.of_forall fun z => ?_)
    obtain ⟨a, hab, hka⟩ := ha z
    rwa [hki ((hc _).trans hka.symm)]
  · exact isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (isInteriorPoint_of_halfLineCoord_pos ht) (.of_forall fun q => hcs q) (hcd _)

omit [IsManifold (𝓡∂ (m + 1)) ∞ X] in
/-- One side of a bicollar, read in a half-line coordinate, is smooth with invertible
differential. -/
theorem contMDiffAt_and_bijective_mfderiv_side {β : ℝ × N → X} {σ : ℝ} (hσ : σ ≠ 0)
    {p : EuclideanHalfSpace 1 × N}
    (hβ : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β
      (σ * halfLineCoord p.1, p.2)) :
    ContMDiffAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞
        (fun q : EuclideanHalfSpace 1 × N => β (σ * halfLineCoord q.1, q.2)) p ∧
      Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1))
        (fun q : EuclideanHalfSpace 1 × N => β (σ * halfLineCoord q.1, q.2)) p) := by
  have hs : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
      (fun q : EuclideanHalfSpace 1 × N => (σ * halfLineCoord q.1, q.2)) :=
    ((contDiff_const.mul contDiff_id).contMDiff.comp
      (contMDiff_halfLineCoord.comp contMDiff_fst)).prodMk contMDiff_snd
  refine ⟨hβ.contMDiffAt.comp p (hs p), ?_⟩
  have hd := mfderiv_comp p (f := fun q : EuclideanHalfSpace 1 × N => (σ * halfLineCoord q.1, q.2))
    (hβ.mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
  have hinj := BordismB.injective_mfderiv_signed_halfLine (m := m) hσ p
  let D : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin m) :=
    mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m))
      (fun q : EuclideanHalfSpace 1 × N => (σ * halfLineCoord q.1, q.2)) p
  have hD : Bijective D := ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) (by simp)).1 hinj⟩
  exact hd ▸ (hβ.mfderivToContinuousLinearEquiv (by simp)).bijective.comp hD

omit [CompactSpace A] [IsManifold (𝓡∂ (m + 1)) ∞ A] [IsManifold (𝓡∂ (m + 1)) ∞ X] in
/-- A map which is, read in a collar, one side of a bicollar is smooth with invertible
differential. -/
theorem contMDiffAt_and_bijective_mfderiv_of_comp_collar {k : A → X}
    {c : EuclideanHalfSpace 1 × N → A} {β : ℝ × N → X} {σ : ℝ} (hσ : σ ≠ 0)
    {p : EuclideanHalfSpace 1 × N}
    (hc : IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c p)
    (hβ : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β
      (σ * halfLineCoord p.1, p.2))
    (h : k ∘ c = fun q => β (σ * halfLineCoord q.1, q.2)) :
    ContMDiffAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ k (c p) ∧
      Bijective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) k (c p)) := by
  have hs := contMDiffAt_and_bijective_mfderiv_side hσ hβ
  rw [← h] at hs
  have hk := contMDiffAt_of_comp_isLocalDiffeomorphAt hc hs.1
  exact ⟨hk, bijective_mfderiv_of_comp_isLocalDiffeomorphAt hc (by simp)
    (hk.mdifferentiableAt (by simp)) hs.2⟩

/-- **One side of a bicollar is a collar.**  If one side of a bicollar in `X` lies in the image of
`A` and its middle comes from the boundary of `A`, then it is, near the middle, the image of a
collar in `A`. -/
theorem exists_collar_of_bicollar [T2Space X] {k : A → X}
    (hk : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ k) (hki : Injective k)
    (hkd : ∀ w, Bijective (mfderiv (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) k w)) {β : ℝ × N → X}
    (hβ : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β) {ε : ℝ} (hε : 0 < ε)
    (hβi : InjOn β {p | |p.1| < ε}) {σ : ℝ} (hσ : |σ| = 1)
    (hr : ∀ t y, 0 ≤ t → t < ε → β (σ * t, y) ∈ range k)
    (ha : ∀ y, ∃ a ∈ (𝓡∂ (m + 1)).boundary A, k a = β (0, y)) :
    ∃ c : EuclideanHalfSpace 1 × N → A, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c ∧
      Injective c ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ p : EuclideanHalfSpace 1 × N, p.1.1 0 < δ →
        k (c p) = β (σ * halfLineCoord p.1, p.2) := by
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  set γ : EuclideanHalfSpace 1 × N → X := fun q => β (σ * halfLineCoord q.1, q.2) with hγ
  set s : EuclideanHalfSpace 1 × N → EuclideanHalfSpace 1 × N :=
    Prod.map (halfLineMap (SmoothReparam.shrink ε)) id with hs
  have hsl : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) ((𝓡∂ 1).prod (𝓡 m)) ∞ s :=
    isLocalDiffeomorph_prodMap_halfLineMap (SmoothReparam.contDiff_shrink ε)
      (SmoothReparam.deriv_shrink_pos hε) (SmoothReparam.shrink_zero hε)
  have hst : ∀ p, halfLineCoord (s p).1 < ε := fun p =>
    halfLineCoord_halfLineMap_shrink_lt hε p.1
  have hγp := fun p => contMDiffAt_and_bijective_mfderiv_side (p := p) hσ0 (hβ _)
  have hab : ∀ q, |σ * halfLineCoord (s q).1| < ε := fun q => by
    rw [abs_mul, hσ, one_mul, abs_of_nonneg (halfLineCoord_nonneg _)]
    exact hst q
  have h0 : ∀ y, γ (s (halfLineMk 0, y)) = β (0, y) := fun y => by
    rw [show s (halfLineMk 0, y) = (halfLineMk 0, y) from Prod.ext
      (halfLineMap_eq_self (SmoothReparam.shrink_of_le hε (by simp; positivity))) rfl]
    simp [hγ]
  have hi : Injective (γ ∘ s) := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (hβi (hab p) (hab q) h)
    exact injective_prodMap_halfLineMap (SmoothReparam.strictMono_shrink hε)
      (SmoothReparam.shrink_zero hε) (Prod.ext (halfLine_ext (mul_left_cancel₀ hσ0 h1)) h2)
  have hd : ∀ p, Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) (γ ∘ s) p) := fun p => by
    rw [mfderiv_comp p ((hγp (s p)).1.mdifferentiableAt (by simp))
      ((hsl p).mdifferentiableAt (by simp))]
    exact (hγp (s p)).2.comp ((hsl p).mfderivToContinuousLinearEquiv (by simp)).bijective
  obtain ⟨c, hc, hci, hcγ⟩ := exists_collar_of_comp hk hki hkd
    (fun p => (hγp (s p)).1.comp p (hsl p).contMDiffAt) hi hd
    (fun p => hr _ _ (halfLineCoord_nonneg _) (hst p))
    fun y => (ha y).imp fun a h => ⟨h.1, h.2.trans (h0 y).symm⟩
  refine ⟨c, hc, hci, ε / 4, by positivity, fun p hp => (hcγ p).trans (congrArg γ ?_)⟩
  exact Prod.ext (halfLineMap_eq_self (SmoothReparam.shrink_of_le hε (le_of_lt hp))) rfl

end Manifold
