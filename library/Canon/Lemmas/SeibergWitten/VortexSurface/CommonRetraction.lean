/-
Retractions onto the zeros of sections that are equal in an open set.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.CurveSetting
import Canon.Lemmas.SeibergWitten.VortexSurface.NormalDiscs
import Canon.Lemmas.SeibergWitten.VortexSurface.Retraction

/-!
# Common retractions

The retraction onto the zeros of a transverse section depends on the section near the point only. So
finitely many sections that are equal in an open set have retractions that are equal there.

## Main results

* `SeibergWitten.VortexSurface.exists_isCurveSetting_eq`
-/

open Manifold Metric Set SeibergWitten.VortexLine Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v v₀ : ℝ → Y → Fin 3 → ℝ} {σ σ₀ : ℝ → Y → ℍ[ℝ]}

/-- Zeros that are reached along normal vectors, for sections that are equal near both points. -/
private theorem Ambient.IsFoot.congr {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : Ambient e V} {p q : ℝ × Y} {w : ℍ[ℝ]} (h : A.IsFoot he u v₀ σ₀ p w q)
    (hp : ∀ᶠ p in 𝓝 p, σ p.1 p.2 = σ₀ p.1 p.2) (hv : v p.1 p.2 = v₀ p.1 p.2)
    (hq : σ q.1 q.2 = σ₀ q.1 q.2) : A.IsFoot he u v σ p w q := by
  have h1 : normalCLM e σ p.1 p.2 = normalCLM e σ₀ p.1 p.2 := by
    simp only [normalCLM, pathDeriv_congr hp]
  rwa [Ambient.IsFoot, h1, hv, hq]

variable [CompactSpace Y] [T2Space Y] {ι : Type*} [Finite ι] {v : ι → ℝ → Y → Fin 3 → ℝ}
  {σ : ι → ℝ → Y → ℍ[ℝ]} (hσ : ∀ i, IsTransverseSection he u (v i) (σ i))
  (hv : ∀ i, HasBoundedDerivs e (v i)) (hv1 : ∀ i t y, v i t y ⬝ᵥ v i t y = 1) {χ : ℝ → Y → ℝ}
  (hχ : HasBoundedDerivs e χ)
  (h : ∀ i j t y, 0 < χ t y → σ i t y = σ j t y ∧ v i t y = v j t y)

include hσ hv hv1 hχ h

/-- Sections that are equal in an open set have the same retraction there. -/
private theorem exists_isRetraction_eq (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) :
    ∃ (d : ℝ) (foot : ι → ℝ × Y → ℝ × Y) (R : ι → ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]), 0 < d ∧
      (∀ i, IsRetraction e (σ i) d (foot i) (R i)) ∧
        ∀ i j, ∀ p : ℝ × Y, 1 ≤ χ p.1 p.2 → ‖σ i p.1 p.2‖ < d → foot i p = foot j p := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact ⟨1, fun _ => id, fun _ => 0, one_pos, fun i => ⟨one_pos, contMDiffOn_id,
      fun p => hY.elim p.2, fun p => hY.elim p.2, fun p => hY.elim p.2, fun _ y => hY.elim y,
      fun _ => ⟨0, fun _ y => hY.elim y⟩, 0, fun _ y => hY.elim y⟩, fun _ _ p => hY.elim p.2⟩
  obtain ⟨m, ⟨A⟩⟩ := exists_ambient he
  choose d C foot R hR hC c hc hfoot using fun i =>
    (hσ i).exists_isRetraction_norm_le hn hn1 (hv i) (hv1 i) A
  obtain ⟨δ, hδ, hδA⟩ := (isCompact_range A.contMDiff_emb.continuous).exists_cthickening_subset_open
    A.isOpen_dom (range_subset_iff.2 A.emb_mem)
  obtain ⟨D, hD, hχD⟩ := A.exists_norm_comp_sub_le he hχ.contMDiff (hχ.hasPathBound univ) hδA
  obtain ⟨d', hd', h1⟩ : ∃ d' > 0, ∀ s ∈ Icc 0 d', ∀ i j,
      s < d i ∧ c i * (s / c j) < d i ∧ C i * s < δ ∧ D * (C i * s) < 1 := by
    have h1 : ∀ᶠ s : ℝ in 𝓝 0, ∀ i j,
        s < d i ∧ c i * (s / c j) < d i ∧ C i * s < δ ∧ D * (C i * s) < 1 :=
      Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j =>
        (eventually_lt_nhds (hR i).pos).and
          (((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_lt_const (hR i).pos).and
            (((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_lt_const hδ).and
              ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).eventually_lt_const one_pos)))
    obtain ⟨ε, hε, h1⟩ := nhds_basis_closedBall.eventually_iff.1 h1
    exact ⟨ε, hε, fun s hs => h1 (by simpa [abs_of_nonneg hs.1] using hs.2)⟩
  refine ⟨d', foot, R, hd', fun i => (hR i).mono hd' (h1 d' ⟨hd'.le, le_rfl⟩ i i).1.le,
    fun i j p hp hpd => ?_⟩
  have hp0 : 0 < χ p.1 p.2 := one_pos.trans_le hp
  have h4 : ∀ᶠ q in 𝓝 p, σ i q.1 q.2 = σ j q.1 q.2 := by
    filter_upwards [continuousAt_const.eventually_lt hχ.contMDiff.continuous.continuousAt hp0]
      with q hq using (h i j q.1 q.2 hq).1
  obtain ⟨h5, h6⟩ := h i j p.1 p.2 hp0
  have h2 := h1 _ ⟨norm_nonneg _, hpd.le⟩
  obtain ⟨h7, h8, -⟩ := h2 i j
  obtain ⟨h9, -, h10, h11⟩ := h2 j j
  rw [h5] at h9 h10 h11 h8
  obtain ⟨⟨w, q, hw, hq⟩, h12⟩ := hfoot j p h9
  have h13 := h12 w q (hw.trans h9.le) hq
  have h14 := hC j p h9
  have h15 := hχD p _ (h14.trans_lt h10)
  rw [h13, A.retract_emb, Real.norm_eq_abs] at h15
  rw [h13] at h14 ⊢
  have h16 : 0 < χ q.1 q.2 := by
    linarith [(abs_le.1 h15).1, mul_le_mul_of_nonneg_left h14 hD]
  refine (hfoot i p h7).2 w q ?_ (hq.congr h4 h6 (h i j q.1 q.2 h16).1)
  refine (mul_le_mul_of_nonneg_left ?_ (hc i).le).trans h8.le
  rwa [le_div_iff₀' (hc j)]

/-- **The settings of sections** that are equal in an open set have the same retraction there. -/
theorem exists_isCurveSetting_eq
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) {Ω : ι → Set (ℝ × Y)}
    {P B : ι → ℝ → Y → ℍ[ℝ]} (hΩ : ∀ i, IsNormalSection he u (v i) (Ω i) (σ i) (P i) (B i)) :
    ∃ (d : ℝ) (foot : ι → ℝ × Y → ℝ × Y) (R : ι → ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]),
      (∀ i, IsCurveSetting he u (v i) (Ω i) (σ i) (P i) (B i) d (foot i) (R i)) ∧
        ∀ i j, ∀ p : ℝ × Y, 1 ≤ χ p.1 p.2 → ‖σ i p.1 p.2‖ < d → foot i p = foot j p := by
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨d, foot, R, hd, hR, h1⟩ := exists_isRetraction_eq hσ hv hv1 hχ h hn hn1
  choose d' hd' hR C hC using fun i => (hR i).exists_coordinate hn hn1 (hv i).contMDiff
    (hv i).exists_norm_le (hv1 i) (hσ i).contMDiff (hσ i).exists_norm_le (hσ i).imQ_mul
  obtain ⟨ε, h2, h3⟩ : ∃ ε, 0 < ε ∧ ε ≤ d ∧ ∀ i, ε ≤ d' i :=
    (Filter.Eventually.and self_mem_nhdsWithin (((eventually_le_nhds hd).and
      (Filter.eventually_all.2 fun i => eventually_le_nhds (hR i).pos)).filter_mono
        nhdsWithin_le_nhds)).exists (f := 𝓝[>] (0 : ℝ))
  exact ⟨ε, foot, R, fun i => ⟨hu, hu0, (hv i).contMDiff, hv1 i, (hv i).exists_norm_le, hΩ i,
    (hR i).mono h2 (h3.2 i), C i, fun t y hp => hC i t y (hp.trans_le (h3.2 i))⟩,
    fun i j p hp hpd => h1 i j p hp (hpd.trans_le h3.1)⟩

end SeibergWitten.VortexSurface
