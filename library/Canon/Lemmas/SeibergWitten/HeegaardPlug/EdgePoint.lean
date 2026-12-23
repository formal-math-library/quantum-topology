/-
Points of the surface of a holomorphic disc near the edges of its pages.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GuidedSurface

/-!
# Points near the edges of the pages

Behind the edges of the pages the surface of a holomorphic disc runs along lines to the axes of the
handles. It does not meet the balls about the zeros before it arrives there. We show that fields of
unit vectors that are known along the surface can be compared with a guided field along all lines
near an edge.

## Main results

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.line_mem_surface`: the surface near an edge.
* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_direction`: fields of unit vectors.
-/

open Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A unit vector is the direction of its positive multiples. -/
theorem eq_inv_sqrt_smul {f v : Fin 3 → ℝ} (hv : v ⬝ᵥ v = 1) {k : ℝ} (hk : 0 < k)
    (hf : f = k • v) : v = (√(f ⬝ᵥ f))⁻¹ • f := by
  have h1 : √(f ⬝ᵥ f) = k := by
    rw [hf, smul_dotProduct, dotProduct_smul, hv, smul_eq_mul, smul_eq_mul, mul_one,
      Real.sqrt_mul_self hk.le]
  rw [h1, hf, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

namespace AlignedField

variable (N : AlignedField F A H P ν ε δ μ B)

include N

/-- The lines behind the pages do not meet the balls about the zeros inside the necks. -/
theorem line_notMem_ball (hB : H.radius 0 < B) {r : ℝ} (hr : r ≤ H.radius 0) {i j : Fin g ⊕ Fin g}
    {p : ℂ × ℝ} (hp : p ∈ lineDomain δ μ (-δ) (N.delay j)) :
    N.line j p ∉ N.handle i '' closedBall 0 r := by
  rintro ⟨x, hx, h1⟩
  have h2 := closedBall_subset_closedBall hr hx
  obtain rfl | hij := eq_or_ne i j
  · exact N.line_notMem i p hp ⟨x, h2, h1⟩
  · exact disjoint_left.1 (N.disjoint hij) (.inl ((N.handle i).map_source
      ((N.isScaled i).source_eq ▸ closedBall_subset_ball hB h2))) (.inr ⟨p, hp, h1.symm⟩)

/-- The points of the axes at a distance more than `r` from the zeros do not lie in the balls of the
radius `r` about the zeros. -/
theorem axis_notMem_ball {r s : ℝ} (hr : 0 ≤ r) (hs : s ∈ Ioo r B) (i j : Fin g ⊕ Fin g) :
    N.handle j (spacePoint (s, 0)) ∉ N.handle i '' closedBall 0 r := by
  rintro ⟨x, hx, h1⟩
  have hxi : x ∈ (N.handle i).source :=
    (N.isScaled i).source_eq ▸ closedBall_subset_ball (hs.1.trans hs.2) hx
  have hsj := N.axis_mem_source j (abs_lt.2 ⟨by linarith [hs.1, hs.2], hs.2⟩)
  obtain rfl | hij := eq_or_ne i j
  · rw [(N.handle i).injOn hxi hsj h1, mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg _) hr,
      norm_spacePoint_sq] at hx
    have h2 : s ^ 2 ≤ r ^ 2 := by simpa using hx
    nlinarith [hs.1]
  · exact disjoint_left.1 (N.disjoint hij) (.inl ((N.handle i).map_source hxi))
      (.inl (h1 ▸ (N.handle j).map_source hsj))

namespace IsGuided

variable {N} {K κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g} {G : ℝ → ExactField o}
  {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}
  (h : N.IsGuided K κ ℓ η q G ξ V)

include h

/-- The surface of a disc near an edge of a page, on both sides of it. -/
theorem line_mem_surface {j : Fin g ⊕ Fin g} {s t : ℝ} (ht : t ∈ Ioo (-ℓ) (N.delay j))
    (hξ : (ξ j (s, t), t) ∈ lineDomain δ μ (-δ) (N.delay j)) (hμ : 0 < μ) (htε : 2 * ε - 1 ≤ t) :
    (s, N.line j (ξ j (s, t), t)) ∈ N.surface q ξ := by
  rcases le_or_gt 0 t with h0 | h0
  · exact .inl (.inr ⟨j, t, ⟨h0, ht.2⟩, rfl⟩)
  have h1 : |(ξ j (s, t)).im| < δ := by simpa [max_eq_right h0.le] using hξ.2
  have h2 : t ∈ Ioo (-δ) (μ / 16) := ⟨hξ.1.1, by linarith⟩
  refine .inl (.inl ⟨⟨1 / 2 + zeroSign j * (1 / 2 - ε + t), s⟩, ?_, P j (ξ j (s, t)),
    (h.points_eq j s t ⟨ht.1, h0.le⟩ _).2 ⟨j, rfl, rfl⟩, fun h3 => ?_, N.discMap_eq j h1 s h2⟩)
  · rcases zeroSign_eq j with h3 | h3 <;> rw [h3] <;> constructor <;> simp only <;> linarith
  · have h4 := N.page_mem j _ t h1 h2
    rw [F.page_source] at h4
    exact h4.1 h3

/-- A field of unit vectors that points in the direction of a guided field along the surface of the
disc can be changed in the pages, such that it does so along all lines near an edge. -/
theorem exists_direction [T2Space M] (hμ : 0 < μ) (hB : H.radius 0 < B) {r : ℝ}
    (hr : r ≤ H.radius 0) {v : ℝ → M → Fin 3 → ℝ} (hv : ∀ t y, v t y ⬝ᵥ v t y = 1)
    (hGv : ∀ p ∈ N.surface q ξ, (∀ i, p.2 ∉ N.handle i '' closedBall 0 r) →
      ∀ᶠ x in 𝓝 p, ∃ k : ℝ, 0 < k ∧ (G x.1).field x.2 = k • v x.1 x.2)
    (hε : ε ≤ 1 / 2) {j : Fin g ⊕ Fin g} {t₀ : ℝ} (ht₀ : -ℓ ≤ t₀)
    (hξ : ∀ s, ∀ t ∈ Ioo t₀ (N.delay j), (ξ j (s, t), t) ∈ lineDomain δ μ (-δ) (N.delay j)) :
    ∃ v' : ℝ → M → Fin 3 → ℝ, (∀ t y, v' t y ⬝ᵥ v' t y = 1) ∧ ∀ s, ∀ t ∈ Ioo t₀ (N.delay j),
      ∀ᶠ x : ℝ × M in 𝓝 (s, N.line j (ξ j (s, t), t)),
        (∃ k : ℝ, 0 < k ∧ (G x.1).field x.2 = k • v' x.1 x.2) ∧
          (2 * ε - 1 ≤ t → v x.1 x.2 = v' x.1 x.2) := by
  obtain ⟨v', hv'⟩ : ∃ v' : ℝ → M → Fin 3 → ℝ, ∀ t y, v' t y = if (G t).field y = 0 then v t y else
    (√((G t).field y ⬝ᵥ (G t).field y))⁻¹ • (G t).field y := ⟨_, fun _ _ => rfl⟩
  have h1 (t y) (hf : (G t).field y ≠ 0) : 0 < √((G t).field y ⬝ᵥ (G t).field y) :=
    Real.sqrt_pos.2 (lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _)
      (Ne.symm (dotProduct_self_eq_zero.not.2 hf)))
  refine ⟨v', fun t y => ?_, fun s t ht => ?_⟩
  · by_cases hf : (G t).field y = 0
    · rw [hv', if_pos hf, hv]
    · have h2 := Real.sq_sqrt (Real.sqrt_pos.1 (h1 t y hf)).le
      rw [hv', if_neg hf, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      field_simp [(h1 t y hf).ne']
      exact h2.symm
  have h2 := hξ s t ht
  have h3 (htε : 2 * ε - 1 ≤ t) := hGv _ (h.line_mem_surface ⟨ht₀.trans_lt ht.1, ht.2⟩ h2 hμ htε)
    fun i => N.line_notMem_ball hB hr h2
  have h4 : ∀ᶠ x : ℝ × M in 𝓝 (s, N.line j (ξ j (s, t), t)), (G x.1).field x.2 ≠ 0 := by
    rcases le_or_gt 0 t with h0 | h0
    · refine (h3 (by linarith)).mono fun x ⟨k, hk, hx⟩ hx0 => ?_
      have h5 := hv x.1 x.2
      rw [(smul_eq_zero_iff_right hk.ne').1 (hx.symm.trans hx0)] at h5
      simp at h5
    · filter_upwards [(continuous_snd.tendsto (s, N.line j (ξ j (s, t), t))).eventually
        ((h.eventually_field_eq_line hμ h2 fun h7 => by linarith [h7.1]).and
          (N.eventually_dotProduct_self_line hB h2))] with x ⟨h7, h8⟩ h9
      rw [← h7 x.1, h9] at h8
      simp at h8
  have h5 (x : ℝ × M) (hx : (G x.1).field x.2 ≠ 0) :
      ∃ k : ℝ, 0 < k ∧ (G x.1).field x.2 = k • v' x.1 x.2 :=
    ⟨_, h1 _ _ hx, by rw [hv', if_neg hx, smul_smul, mul_inv_cancel₀ (h1 _ _ hx).ne', one_smul]⟩
  by_cases htε : 2 * ε - 1 ≤ t
  · filter_upwards [h4, h3 htε] with x hx ⟨k, hk, hxk⟩
    refine ⟨h5 x hx, fun _ => ?_⟩
    rw [hv', if_neg hx]
    exact eq_inv_sqrt_smul (hv _ _) hk hxk
  · exact h4.mono fun x hx => ⟨h5 x hx, fun h6 => absurd h6 htε⟩

end IsGuided

end AlignedField

end SeibergWitten.HeegaardPlug
