/-
The direction of an aligned field off a connected open set that contains its zeros.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.AlignedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.CancelledZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleExists

/-!
# The direction of an aligned field

The handles of an aligned field come in pairs of opposite signs. So off a connected open set that
contains all zeros the direction of the field is that of a global unit field.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.exists_unit_field`: the unit field.
-/

open Complex Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w d : ℝ}

/-- The coordinates of a point near the origin. -/
theorem exists_spacePoint_eq {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 1) (l δ : ℝ) :
    ∃ q ∈ rayDomain l δ, spacePoint q = p := by
  refine ⟨(⟨p 0, p 1⟩, p 2), Or.inl ?_, by ext k; fin_cases k <;> rfl⟩
  have h1 : spacePoint (⟨p 0, p 1⟩, p 2) = p := by ext k; fin_cases k <;> rfl
  rw [mem_ofPred_eq, ← norm_spacePoint_sq, h1]
  have h2 := mem_ball_zero_iff.1 hp
  nlinarith [norm_nonneg p]

/-- The tangent vectors of a handle near the ray. -/
theorem Handle.vector_spacePoint (H : Handle w d) {q : ℂ × ℝ}
    (hq : q ∈ rayDomain H.tubeLength H.tubeWidth) (v : ℂ × ℝ) :
    H.vector ![v.1.re, v.1.im, v.2] (spacePoint q) = spacePoint v := by
  have h1 := H.isFlatRay.mfderiv_apply q hq v
  rw [mfderiv_eq_fderiv, isBoundedLinearMap_spacePoint.fderiv] at h1
  simp only [one_mul] at h1
  exact h1.symm

/-- The frame of a handle near the origin. -/
theorem Handle.frame_eq_single (H : Handle w d) {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ ball 0 1)
    (k : Fin 3) : H.frame k p = EuclideanSpace.single k (1 : ℝ) := by
  obtain ⟨q, hq, rfl⟩ := exists_spacePoint_eq hp H.tubeLength H.tubeWidth
  have h2 : H.vector (Pi.single k 1) (spacePoint q) = H.frame k (spacePoint q) := by
    simp [ExactField.vector, Pi.single_apply, ite_smul]
  obtain ⟨v, hv, hv'⟩ : ∃ v : ℂ × ℝ, (![v.1.re, v.1.im, v.2] : Fin 3 → ℝ) = Pi.single k 1 ∧
      spacePoint v = EuclideanSpace.single k 1 := by
    refine ⟨(⟨(Pi.single k 1 : Fin 3 → ℝ) 0, (Pi.single k 1 : Fin 3 → ℝ) 1⟩,
      (Pi.single k 1 : Fin 3 → ℝ) 2), ?_, ?_⟩ <;> ext i <;>
        fin_cases i <;> simp [spacePoint, Pi.single_apply]
  rw [← h2, ← hv, H.vector_spacePoint hq, hv']

/-- The length of a field along a ray has the sign of the distance. -/
theorem IsRayProfile.mul_nonneg {l : ℝ} {k m : ℝ → ℝ} (h : IsRayProfile l k m) (t : ℝ) :
    0 ≤ k t * t := by
  obtain ht | rfl | ht := lt_trichotomy t 0
  · have h1 := h.pos _ (neg_pos.2 ht)
    rw [h.odd] at h1
    nlinarith
  · simp
  · exact (mul_pos (h.pos _ ht) ht).le

/-- Near the origin the field of a handle is nowhere opposite to `(x, y, -z)`. -/
theorem Handle.dotProduct_nonneg (H : Handle w d) {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ ball 0 1) : 0 ≤ H.field p ⬝ᵥ ![p 0, p 1, -p 2] := by
  obtain ⟨q, hq, rfl⟩ := exists_spacePoint_eq hp H.tubeLength H.tubeWidth
  rw [H.isFlatRay.field_apply q hq]
  have h1 := H.isRayProfile.deriv_mem_Icc q.1.re
  have h2 := H.isRayProfile.mul_nonneg q.1.re
  have h3 : 0 ≤ H.rate q.1.re := by linarith [h1.1, h1.2]
  have h4 : 0 ≤ H.rate q.1.re - deriv H.speed q.1.re := by linarith [h1.2]
  simp only [spacePoint, one_smul, Matrix.vec3_dotProduct]
  simp
  nlinarith [mul_nonneg h3 (sq_nonneg q.2), mul_nonneg h4 (sq_nonneg q.1.im)]

variable {M : Type} {S : Type*} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S]
  [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- **The direction of an aligned field** off a connected open set that contains its zeros. -/
theorem AlignedField.exists_unit_field (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ)
    (hB : 1 ≤ B) (hHB : H.core < B) {V : Set M} (hV : IsOpen V) (hVc : IsPreconnected V)
    (hNV : ∀ j, N.handle j 0 ∈ V) :
    ∃ n : M → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n ∧ (∀ x, n x ⬝ᵥ n x = 1) ∧
      ∀ x ∉ V, ∀ᶠ y in 𝓝 x, N.field y = √(N.field y ⬝ᵥ N.field y) • n y := by
  have hs (j : Fin g ⊕ Fin g) : zeroSign j * zeroSign j = 1 := by
    obtain i | i := j <;> simp [zeroSign]
  have hsrc (j : Fin g ⊕ Fin g) : ball 0 1 ⊆ (N.handle j).source := by
    rw [(N.isScaled j).source_eq]
    exact ball_subset_ball hB
  have h0 (j : Fin g ⊕ Fin g) : N.handle j 0 ∈ (N.handle j).target :=
    (N.handle j).map_source (hsrc j (mem_ball_self one_pos))
  refine SeibergWitten.HeegaardPlug.exists_unit_field N.isFrame N.contMDiff
    (fun j => (N.isScaled j).isSmoothChart) one_pos hμ hsrc (fun j p hp k => ?_)
    (σ := zeroSign) (fun i => by simp [zeroSign]) (fun j p hp => ?_) (fun x hx => ?_)
    (fun i j hij => ?_) hV hVc hNV
  · rw [← H.frame_eq_single hp k]
    exact (N.isScaled j).mfderiv_frame p (ball_subset_ball hB hp) k
  · rw [(N.isScaled j).field_apply p (ball_subset_ball hB hp), smul_dotProduct, smul_eq_mul,
      ← mul_assoc, hs, one_mul]
    exact H.dotProduct_nonneg hp
  · obtain ⟨j, p, hp, rfl⟩ : ∃ j, x ∈ N.handle j '' closedBall 0 H.core := by
      by_contra! h
      simpa [hx] using N.dotProduct_self x h
    rw [(N.isScaled j).field_apply p (closedBall_subset_ball hHB hp)] at hx
    have h1 : H.field p = 0 := (smul_eq_zero.1 hx).resolve_left fun h => by simpa [h] using hs j
    exact ⟨j, by rw [H.eq_zero h1]⟩
  · by_contra h
    have h1 : N.handle i 0 = N.handle j 0 := hij
    exact disjoint_left.1 (N.disjoint h) (Or.inl (h0 i)) (Or.inl (h1 ▸ h0 j))

end SeibergWitten.HeegaardPlug
