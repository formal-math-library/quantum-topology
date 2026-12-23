/-
Functions that are one along a surface, to second order.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.GaugeGluing
import Canon.Lemmas.SeibergWitten.VortexSurface.ExistsTransverse
import Canon.Lemmas.SeibergWitten.VortexSurface.SecondOrder

/-!
# Lengths near a surface

A function that is one along a surface, with derivative zero, is one up to a multiple of the square
of the section with these zeros.

## Main result

* `SeibergWitten.VortexEnd.exists_abs_sub_one_le`
-/

open Filter Manifold Set Topology
open SeibergWitten.VortexLine SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {μ : ℝ → Y → ℝ} {ι : Type*}
  [Finite ι] {T : ι → LinearTube e} {k m m' : ι → ℕ} {ν : ι → ℝ} {V₀ V₁ : Set Y}
  {S : Set (ℝ × Y)} {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
  {σ : ℝ → Y → ℍ[ℝ]} {b₀ : Y → Fin 3 → ℝ}

/-- **Fields of length one along a surface** have it to second order. -/
theorem exists_abs_sub_one_le (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hσ : IsSurfaceSection he u v T k m m' ν V₀ S a a' σ) (hμ : HasBoundedDerivs e μ)
    (hV₀ : IsClosed V₀) (hV₀₁ : V₀ ⊆ interior V₁)
    (hS : ∀ p ∈ S, p.2 ∉ V₀ → μ p.1 p.2 = 1 ∧
      mfderiv (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) (fun q : ℝ × Y => μ q.1 q.2) p = 0)
    (hT : ∀ i t, (T i).IsAdapted he u (v t) b₀ ∧ ∀ p, ‖p.2‖ < (T i).radius → μ t (T i p) = 1)
    (hTT : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hVT : ∀ i, Disjoint V₀ ((T i).image (T i).radius)) :
    ∃ M, ∀ t, ∀ y ∉ V₁, |μ t y - 1| ≤ M * ‖σ t y‖ ^ 2 := by
  have hR (i : ι) := (T i).radius_pos
  have hR3 (i : ι) : (T i).radius / 3 < (T i).radius / 2 := by linarith [hR i]
  obtain ⟨S₀, h1⟩ := hσ.exists_isTransverseSection hn hTT (fun i t => (hT i t).1) hVT
  obtain ⟨r₀, hr₀, h1⟩ := h1 S₀ le_rfl
  obtain ⟨r, hr, hr0, hrR⟩ : ∃ r > 0, r ≤ r₀ ∧ ∀ i, r ≤ (T i).radius / 3 := by
    rcases isEmpty_or_nonempty ι with _ | _
    · exact ⟨r₀, hr₀, le_rfl, isEmptyElim⟩
    · obtain ⟨i, hi⟩ := Finite.exists_min fun i => (T i).radius / 3
      exact ⟨min r₀ ((T i).radius / 3), lt_min hr₀ (div_pos (hR i) three_pos), min_le_left _ _,
        fun j => (min_le_right _ _).trans (hi j)⟩
  obtain ⟨σ', hσ', -, hσσ⟩ := h1 r hr hr0
  have hmem {p : ℝ × Y} (hp : ∀ i, p.2 ∉ (T i).image ((T i).radius / 3)) :
      p ∈ simpleRegion T k m m' S₀ r (1 / 3) := by
    have h2 (i : ι) : p.2 ∉ (T i).image (1 / 3 * (T i).radius) := by
      rw [one_div_mul_eq_div]
      exact hp i
    exact fun i => ⟨fun _ h => hp i (image_mono (fun x hx => hx.trans_le (hrR i)) h),
      fun _ _ => h2 i, fun _ _ => h2 i⟩
  obtain ⟨χ, hχ, -, hχ0, hχ1⟩ := exists_contMDiff_zero_iff_one_iff_of_isClosed (n := (⊤ : ℕ∞)) (𝓡 3)
    (s := V₀ ∪ ⋃ i, T i '' {p | ‖p.2‖ ≤ (T i).radius / 2})
    (t := (interior V₁)ᶜ ∩ ⋂ i, ((T i).image (T i).radius)ᶜ)
    (hV₀.union (isClosed_iUnion_of_finite fun i =>
      LinearTube.isClosed_image (half_lt_self (hR i))))
    (isOpen_interior.isClosed_compl.inter (isClosed_iInter fun i =>
      ((T i).isOpen_image he le_rfl).isClosed_compl)) (by
        refine disjoint_left.2 fun y hy hy' => hy.elim (fun h => hy'.1 (hV₀₁ h)) fun h => ?_
        obtain ⟨i, hi⟩ := mem_iUnion.1 h
        exact mem_iInter.1 hy'.2 i (image_mono (fun x hx => lt_of_le_of_lt hx
          (half_lt_self (hR i))) hi))
  obtain ⟨C, hC⟩ := hσ'.exists_norm_le_sq hn hn1 hσ.isSteady_field.toHasBoundedDerivs
    hσ.dotProduct_self (χ := fun _ => χ) (hasBoundedDerivs_const he hχ)
    (q := fun t y => μ t y - 1) (hμ.comp he (Φ := fun x => x - 1) (by fun_prop))
      fun t y hy h0 => by
        have h2 := mt (hχ0 y).1 hy
        have h3 (i : ι) : y ∉ T i '' {p | ‖p.2‖ ≤ (T i).radius / 2} :=
          fun h => h2 (Or.inr (mem_iUnion.2 ⟨i, h⟩))
        have h4 (i : ι) : y ∉ (T i).image ((T i).radius / 3) := fun h =>
          h3 i (image_mono (fun x hx => (lt_of_lt_of_le hx (hR3 i).le).le) h)
        rw [hσσ (t, y) (hmem h4)] at h0
        have h5 := (hσ.isMovingSectionAt (t, y) fun h => h2 (Or.inl h)).eventually_eq_zero_iff
        rcases h5.self_of_nhds.1 h0 with h6 | ⟨i, s, -, h6⟩
        · obtain ⟨h7, h8⟩ := hS _ h6 fun h => h2 (Or.inl h)
          have h9 := hμ.contMDiff.mdifferentiableAt (x := (t, y)) (by simp)
          refine ⟨sub_eq_zero.2 h7, fun w _ => (pathDeriv_comp h9 (g := fun x => x - 1)
            (by fun_prop) _).trans ?_⟩
          rw [pathDeriv_eq_mfderiv_apply h9, h8]
          exact map_zero _
        · exact absurd ⟨(s, 0), by simpa using (half_pos (hR i)).le, h6.symm⟩ (h3 i)
  refine ⟨|C|, fun t y hy => ?_⟩
  by_cases hyT : ∃ i, y ∈ (T i).image (T i).radius
  · obtain ⟨i, p, hp, rfl⟩ := hyT
    rw [(hT i t).2 p hp, sub_self, abs_zero]
    positivity
  · have h2 (i : ι) : y ∉ (T i).image (T i).radius := fun h => hyT ⟨i, h⟩
    have h3 := hC t y ((hχ1 y).1 ⟨fun h => hy (interior_subset h), mem_iInter.2 h2⟩)
    rw [hσσ (t, y) (hmem fun i h => h2 i (image_mono (fun x hx =>
      (lt_of_lt_of_le hx (hR3 i).le).trans (half_lt_self (hR i))) h))] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _))

end SeibergWitten.VortexEnd
