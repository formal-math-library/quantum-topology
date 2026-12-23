/-
The linearised equation along the rays of the handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DualSetting
import Canon.Lemmas.SeibergWitten.HeegaardPlug.RayChart
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartUnion
import Canon.Lemmas.SeibergWitten.VortexSurface.WallPart

/-!
# The linearised equation along the rays of the handles

The surface of a holomorphic disc runs into the zeros of the field along the rays of the handles. If
the rays are long, the linearised equation and its adjoint can be solved along them, up to a small
error.

## Main results

* `SeibergWitten.HeegaardPlug.IsDiscPlan.axis_mem_region`: the region contains the rays.
* `SeibergWitten.HeegaardPlug.exists_isSolvableOn_ray`: **solutions** along the rays.
-/

open Complex SeibergWitten.VortexSurface Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

section Region

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ : ℝ} {q : ℂ → SymmetricProductSpace S g}
  {X : Fin g ⊕ Fin g → ℂ → ℂ}

/-- The region contains the rays off the balls about the zeros. -/
theorem IsDiscPlan.axis_mem_region (h : IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X) {t : ℝ}
    (ht : t ≤ 1) (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t) (j : Fin g ⊕ Fin g) (s : ℝ)
    {r : ℝ} (hr : r ∈ Ioc a₀ (H.radius 0)) :
    (s, D.field.handle j (spacePoint (r, 0))) ∈ D.region ∧
      D.σ s (D.field.handle j (spacePoint (r, 0))) = 0 := by
  have h1 : H.radius 0 < D.size := by
    linarith [H.strictMono_radius (a := 0) (b := d + 1) (by linarith [h.two_lt]), D.radius_le]
  have h2 : (s, D.field.handle j (spacePoint (r, 0))) ∈ D.surface :=
    .inr ⟨j, r, ⟨by linarith [h.one_le, hr.1], D.isRaised.radius_eq ▸ hr.2⟩, rfl⟩
  have h3 : ‖F.winding (D.field.handle j (spacePoint (r, 0)))‖ = 1 := by
    obtain ⟨t', ht', h3⟩ := D.field.exists_page_eq_axis j r
      ⟨by linarith [h.one_le, hr.1], hr.2.trans_lt h1⟩
    have h4 : 2 * Real.pi / T * ((0 : ℝ) + t' * I : ℂ) = (2 * Real.pi / T * t' : ℝ) * I := by
      push_cast
      ring
    rw [← h3, F.winding_page _ ht', D.field.height_eq_zero j 0 (by
      simpa using h.edge_mem_Ioc.1.trans_le h.edge_le), h4, norm_exp_ofReal_mul_I]
  have h4 := D.mem_region _ h2 (D.field.axis_notMem j hr.1 (hr.2.trans_lt h1)) (h3 ▸ ht)
  exact ⟨h4, (D.isDiscSection.eq_zero_iff _ (D.region_subset h4) fun h5 => by
    simp [h5] at h3).2 h2⟩

end Region

/-- **The rays**: if the rays of the handles are long, the linearised equation and its adjoint can
be solved along them, up to a small error. The bounds are the same for all handles. -/
theorem exists_isSolvableOn_ray (M S : Type*) [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] (g : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
    {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
    {F : PlugField o ι a b c thin T L} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
    {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ K κ ℓ l a₀ a₁ b₁ : ℝ} {q : ℂ → SymmetricProductSpace S g}
    {X : Fin g ⊕ Fin g → ℂ → ℂ}, IsDiscPlan F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X →
    ∀ {m : ℕ} (G : Fin m → ℂ × ℂ → ℂ × S) (f : Fin m → ℂ → ℂ) {t : ℝ}, t ≤ 1 →
    ∀ (D : DiscSetting F H P ν ε δ K κ ℓ a₀ a₁ b₁ q X t) (j : Fin g ⊕ Fin g), D.IsInvertibleOn G f
      {p | ∃ r ∈ Ioo (a₀ + l) (b₁ + 1), D.field.handle j (spacePoint (r, 0)) = p.2} C (C / l) := by
  obtain ⟨C, hC, hwall⟩ := exists_isInvertiblePart_of_wall M
  refine ⟨4 * C, by positivity, fun {o ι a b c thin T L w d F H P ν ε δ K κ ℓ l a₀ a₁ b₁ q X} h m G
    f {t} ht D j => ?_⟩
  obtain ⟨E, hE⟩ := h.exists_isSurfaceChart_ray D j
  have hμ := D.pos
  have hl := h.nine_le
  have hU {x : ℝ} (hx : x ∈ Ioo (D.μ * (a₀ + l / 2)) (D.μ * (b₁ + 1 + l / 2))) :
      x / D.μ ∈ Ioo a₀ (b₁ + l) :=
    ⟨(lt_div_iff₀' hμ).2 (by nlinarith [hx.1]), (div_lt_iff₀' hμ).2 (by nlinarith [hx.2])⟩
  have h0 (z : ℂ) (hz : z.re / D.μ ∈ Ioo a₀ (b₁ + l)) :
      (z.im, D.field.handle j (spacePoint (z.re / D.μ, 0))) ∈
        {p : ℝ × M | p ∈ D.region ∧ D.σ p.1 p.2 = 0} := by
    have h1 := h.axis_mem_region ht D j z.im (r := z.re / D.μ) ⟨hz.1, by
      linarith [hz.2, h.add_le_tubeLength, H.tubeLength_le_core, H.le_radius 0 le_rfl]⟩
    rwa [ofReal_div] at h1
  have h1 := (hwall (u := D.u) (τ := zeroSign j) (m₀ := D.μ⁻¹) (r := D.μ * (l / 4))
    (m := fun x => D.handle.rate (x / D.μ) / D.μ)
    (by obtain h1 | h1 := zeroSign_eq j <;> simp [h1]) (one_le_inv₀ hμ |>.2 (D.le.trans ht))
    (by positivity)
    ((D.handle.isRayProfile.contDiff_rate.comp (contDiff_id.div_const _)).div_const _)
    (fun x hx => by
      rw [inv_eq_one_div, ← h.rate_eq (x / D.μ) (Ioo_subset_Icc_self (hU hx))]
      exact div_le_div_of_nonneg_right (D.isRaised.rate_le _) hμ.le)
    (hE.mono (isOpen_Ioo.preimage continuous_re) (fun z hz => hU hz) le_rfl)
    fun z hz => ⟨rfl, h0 z (hU hz)⟩).mono (K' := 4 * C) (δ' := 4 * C / l) hC (by linarith)
      (by positivity) (by
        rw [inv_mul_cancel_left₀ hμ.ne']
        exact (by field_simp : C / (l / 4) = 4 * C / l).le)
  have h2 : (fun z : ℂ => (z.im, D.field.handle j (spacePoint (z.re / D.μ, 0)))) ''
      {z | z.re ∈ Ioo (D.μ * (a₀ + l / 2) + 2 * (D.μ * (l / 4)))
        (D.μ * (b₁ + 1 + l / 2) - 2 * (D.μ * (l / 4)))} =
      {p | ∃ r ∈ Ioo (a₀ + l) (b₁ + 1), D.field.handle j (spacePoint (r, 0)) = p.2} := by
    refine Subset.antisymm ?_ fun p ⟨r, hr, hp⟩ => ⟨⟨D.μ * r, p.1⟩, ?_, Prod.ext rfl ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨z.re / D.μ, ⟨(lt_div_iff₀' hμ).2 (by linarith [hz.1]),
        (div_lt_iff₀' hμ).2 (by linarith [hz.2])⟩, by rw [ofReal_div]⟩
    · exact ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
    · simp [← hp, hμ.ne']
  have h3 := h1 D.isDiscSection.isCurveSetting D.isClosed_region D.region_subset fun p hp => hp
  rw [h2] at h3
  exact ⟨h3.1, fun _ s hs => h3.2 fun i => (hs i).isTestField.1.continuous⟩

end SeibergWitten.HeegaardPlug
