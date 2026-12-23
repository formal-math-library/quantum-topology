/-
Standard germs and diffeomorphisms fixing the points over a square.
-/
import Canon.Lemmas.Skein.Fibred.StandardGerm
import Canon.Lemmas.Skein.Fibred.HalfTwistLocal
import Canon.Lemmas.Skein.Fibred.ChartFacts
import Canon.Lemmas.Skein.Pictures

/-!
# Standard germs and diffeomorphisms fixing the points over a square

A diffeomorphism of a fibred manifold which fixes every point over a closed square of a fibre
chart keeps the standard pictures over the open square: the standard crossing, the standard
smoothings and the standard loop of `Canon.Lemmas.Skein.Fibred.StandardGerm`.

## Main results

* `Skein.Fibred.IsCrossingGerm.comp_diffeomorph`: a standard crossing stays a standard crossing.
* `Skein.Fibred.IsSmoothingGerm.comp_diffeomorph`: a standard smoothing stays a standard
  smoothing.
* `Skein.Fibred.IsLoopGerm.comp_diffeomorph`: a standard loop stays a standard loop.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

/-- The points of space over an open square of the plane form an open set. -/
theorem isOpen_space_openBox (ρ : ℝ) :
    IsOpen {q : EuclideanSpace ℝ (Fin 3) | |q 0| < ρ ∧ |q 1| < ρ} := by
  have h0 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => |q 0| := by fun_prop
  have h1 : Continuous fun q : EuclideanSpace ℝ (Fin 3) => |q 1| := by fun_prop
  exact (isOpen_lt h0 continuous_const).inter (isOpen_lt h1 continuous_const)

/-- A map of `M` fixing the points over a closed square of a fibre chart fixes the points of
the fibre chart over the square. -/
theorem IsFibreChart.apply_eq_of_forall_apply_eq {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsFibreChart o p e ψ) {ρ : ℝ} {Ψ : M → M}
    (hΨ : ∀ x, p x ∈ e.symm '' {v | |v 0| ≤ ρ ∧ |v 1| ≤ ρ} → Ψ x = x)
    {q : EuclideanSpace ℝ (Fin 3)} (h0 : |q 0| ≤ ρ) (h1 : |q 1| ≤ ρ) : Ψ (ψ q) = ψ q :=
  hΨ _ ⟨!₂[q 0, q 1], ⟨by simpa using h0, by simpa using h1⟩, (hψ.proj q).symm⟩

/-- An injective map of `M` fixing the points over a closed square of a fibre chart carries no
other point to a point of the fibre chart over the square. -/
theorem IsFibreChart.eq_of_apply_eq {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsFibreChart o p e ψ) {ρ : ℝ} {Ψ : M → M} (hinj : Function.Injective Ψ)
    (hΨ : ∀ x, p x ∈ e.symm '' {v | |v 0| ≤ ρ ∧ |v 1| ≤ ρ} → Ψ x = x) {y : M}
    {q : EuclideanSpace ℝ (Fin 3)} (h0 : |q 0| ≤ ρ) (h1 : |q 1| ≤ ρ) (hy : Ψ y = ψ q) :
    y = ψ q :=
  hinj (hy.trans (hψ.apply_eq_of_forall_apply_eq hΨ h0 h1).symm)

/-- A map of `M` fixing the points over a closed square of a fibre chart fixes the points near
a point of the fibre chart over the open square: a map into `M` which is continuous at a point
going over the open square is not changed near this point. -/
theorem IsFibreChart.eventually_apply_eq {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsFibreChart o p e ψ) {ρ : ℝ} {Ψ : M → M}
    (hΨ : ∀ x, p x ∈ e.symm '' {v | |v 0| ≤ ρ ∧ |v 1| ≤ ρ} → Ψ x = x)
    {X : Type*} [TopologicalSpace X] {f : X → M} {x₀ : X} (hf : ContinuousAt f x₀)
    {q : EuclideanSpace ℝ (Fin 3)} (h0 : |q 0| < ρ) (h1 : |q 1| < ρ) (hq : f x₀ = ψ q) :
    ∀ᶠ x in 𝓝 x₀, Ψ (f x) = f x := by
  have hV : IsOpen (ψ '' {q : EuclideanSpace ℝ (Fin 3) | |q 0| < ρ ∧ |q 1| < ρ}) :=
    hψ.isLocalDiffeomorph.isOpenMap _ (isOpen_space_openBox ρ)
  have hmem : f x₀ ∈ ψ '' {q : EuclideanSpace ℝ (Fin 3) | |q 0| < ρ ∧ |q 1| < ρ} :=
    ⟨q, ⟨h0, h1⟩, hq.symm⟩
  filter_upwards [hf.eventually (hV.mem_nhds hmem)] with x hx
  obtain ⟨q', hq', hx'⟩ := hx
  rw [← hx']
  exact hψ.apply_eq_of_forall_apply_eq hΨ hq'.1.le hq'.2.le

omit [TopologicalSpace M] in
/-- A map of `M` fixing the points over a closed square of half side at least `5/2` of the base
chart carries no point over the closed square of half side `5/2` to a point which is not over
it. -/
theorem proj_notMem_of_proj_apply_notMem {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ρ : ℝ} (hρ5 : 5 / 2 ≤ ρ)
    {Ψ : M → M} (hΨ : ∀ x, p x ∈ e.symm '' {v | |v 0| ≤ ρ ∧ |v 1| ≤ ρ} → Ψ x = x) {y : M}
    (hy : p (Ψ y) ∉ e.symm '' {v | |v 0| ≤ 5 / 2 ∧ |v 1| ≤ 5 / 2}) :
    p y ∉ e.symm '' {v | |v 0| ≤ 5 / 2 ∧ |v 1| ≤ 5 / 2} := by
  intro hmem
  have hsub : p y ∈ e.symm '' {v | |v 0| ≤ ρ ∧ |v 1| ≤ ρ} := by
    obtain ⟨v, hv, hvy⟩ := hmem
    exact ⟨v, ⟨hv.1.trans hρ5, hv.2.trans hρ5⟩, hvy⟩
  rw [hΨ y hsub] at hy
  exact hy hmem

/-- A diffeomorphism of `M` fixing the points over a closed square carries a standard
crossing over a larger open square to a standard crossing over the open square. -/
theorem IsCrossingGerm.comp_diffeomorph {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    {ρ ρ' : ℝ} {n : ℕ} {g : Fin n → ℝ × ℝ → M} (h : IsCrossingGerm o p e ψ ρ' g)
    (hρ : ρ ≤ ρ') (Ψ : M ≃ₘ⟮I, I⟯ M)
    (hΨ : ∀ x, p x ∈ e.symm '' {v | |v 0| ≤ ρ ∧ |v 1| ≤ ρ} → Ψ x = x) :
    IsCrossingGerm o p e ψ ρ fun i q => Ψ (g i q) where
  chart := h.chart
  strip := by
    intro i s q h0 h1 hq
    have hq' : g i (s, 0) = ψ q := h.chart.eq_of_apply_eq Ψ.injective hΨ h0.le h1.le hq
    obtain ⟨σ, a, w, ε, hσ, hw, hε, hev⟩ :=
      h.strip i s q (h0.trans_le hρ) (h1.trans_le hρ) hq'
    refine ⟨σ, a, w, ε, hσ, hw, hε, ?_⟩
    have hσc : Continuous σ := by
      rcases hσ with rfl | rfl
      exacts [continuous_overStrip, continuous_underStrip]
    have hcont : ContinuousAt (fun r : ℝ × ℝ => σ (a + w * r.1, ε * r.2)) (s, 0) :=
      (hσc.comp (by fun_prop)).continuousAt
    have hval : σ (a + w * s, ε * 0) = q :=
      h.chart.injective (hev.self_of_nhds.symm.trans hq')
    have hmem : ∀ᶠ r in 𝓝 ((s, 0) : ℝ × ℝ),
        σ (a + w * r.1, ε * r.2) ∈ {q : EuclideanSpace ℝ (Fin 3) | |q 0| < ρ ∧ |q 1| < ρ} :=
      hcont.eventually ((isOpen_space_openBox ρ).mem_nhds (by
        show σ (a + w * s, ε * 0) ∈ _
        rw [hval]
        exact ⟨h0, h1⟩))
    filter_upwards [hev, hmem] with r hr hm
    rw [hr]
    exact h.chart.apply_eq_of_forall_apply_eq hΨ hm.1.le hm.2.le
  over_mem := by
    intro t ht
    obtain ⟨i, s, hs⟩ := h.over_mem t (ht.trans_le hρ)
    refine ⟨i, s, ?_⟩
    rw [hs]
    exact h.chart.apply_eq_of_forall_apply_eq hΨ (by simpa using ht.le)
      (by simpa using (abs_nonneg t).trans ht.le)
  under_mem := by
    intro t ht
    obtain ⟨i, s, hs⟩ := h.under_mem t (ht.trans_le hρ)
    refine ⟨i, s, ?_⟩
    rw [hs]
    exact h.chart.apply_eq_of_forall_apply_eq hΨ
      (by simpa using (abs_nonneg t).trans ht.le) (by simpa using ht.le)

/-- A diffeomorphism of `M` fixing the points over a closed square of half side at
least `5/2` carries a standard smoothing over a larger open square to a standard smoothing over
the open square. -/
theorem IsSmoothingGerm.comp_diffeomorph {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hψ : IsFibreChart o p e ψ) {ρ ρ' : ℝ} {C : Set (EuclideanSpace ℝ (Fin 3))} {n n' : ℕ}
    {g : Fin n → ℝ × ℝ → M} {g' : Fin n' → ℝ × ℝ → M} (h : IsSmoothingGerm p e ψ ρ' C g g')
    (hg' : IsBandGerm I g') (hρ : ρ ≤ ρ') (hρ5 : 5 / 2 ≤ ρ) (Ψ : M ≃ₘ⟮I, I⟯ M)
    (hΨ : ∀ x, p x ∈ e.symm '' {v | |v 0| ≤ ρ ∧ |v 1| ≤ ρ} → Ψ x = x) :
    IsSmoothingGerm p e ψ ρ C (fun i q => Ψ (g i q)) fun i q => Ψ (g' i q) where
  arc := by
    intro i s q h0 h1 hq
    exact h.arc i s q (h0.trans_le hρ) (h1.trans_le hρ)
      (hψ.eq_of_apply_eq Ψ.injective hΨ h0.le h1.le hq)
  arc_mem := by
    intro q hq h0 h1
    obtain ⟨i, s, hs⟩ := h.arc_mem q hq (h0.trans_le hρ) (h1.trans_le hρ)
    refine ⟨i, s, ?_⟩
    rw [hs]
    exact hψ.apply_eq_of_forall_apply_eq hΨ h0.le h1.le
  twist := by
    intro i s q h0 h1 hq
    have hq' : g' i (s, 0) = ψ q := hψ.eq_of_apply_eq Ψ.injective hΨ h0.le h1.le hq
    have hev : (fun i q => Ψ (g' i q)) i =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] g' i :=
      hψ.eventually_apply_eq hΨ (hg'.1 i).continuous.continuousAt h0 h1 hq'
    rw [twistDet_eq_of_eventuallyEq hev]
    exact h.twist i s q (h0.trans_le hρ) (h1.trans_le hρ) hq'
  outside := by
    intro i s hs
    obtain ⟨i₀, a, w, ε, hw, hε, hev⟩ :=
      h.outside i s (proj_notMem_of_proj_apply_notMem hρ5 hΨ hs)
    refine ⟨i₀, a, w, ε, hw, hε, ?_⟩
    filter_upwards [hev] with r hr
    rw [hr]
  outside_mem := by
    intro i s hs
    obtain ⟨i', s', hs'⟩ := h.outside_mem i s (proj_notMem_of_proj_apply_notMem hρ5 hΨ hs)
    exact ⟨i', s', by rw [hs']⟩

/-- A diffeomorphism of `M` fixing the points over a closed square of half side more
than `2` carries a standard loop over a larger open square to a standard loop over the open
square. -/
theorem IsLoopGerm.comp_diffeomorph {o : Manifold.Orientation I M} {p : M → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    {ρ ρ' : ℝ} {n : ℕ} {g : Fin n → ℝ × ℝ → M} {a : ℝ × ℝ → M} (h : IsLoopGerm o p e ψ ρ' g a)
    (hρ : ρ ≤ ρ') (hρ2 : 2 < ρ) (Ψ : M ≃ₘ⟮I, I⟯ M)
    (hΨ : ∀ x, p x ∈ e.symm '' {v | |v 0| ≤ ρ ∧ |v 1| ≤ ρ} → Ψ x = x) :
    IsLoopGerm o p e ψ ρ (fun i q => Ψ (g i q)) fun q => Ψ (a q) where
  chart := h.chart
  loop := by
    intro s
    have hcont : ContinuousAt (tiltedBand 0) ((s, 0) : ℝ × ℝ) :=
      (contDiff_tiltedBand_apply 0).continuous.continuousAt
    have h0 : |tiltedBand 0 (s, 0) 0| < ρ := by
      have hc := Real.abs_cos_le_one (2 * Real.pi * s)
      have : tiltedBand 0 (s, 0) 0 = 3 / 2 * Real.cos (2 * Real.pi * s) := by
        simp [tiltedBand]
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      nlinarith
    have h1 : |tiltedBand 0 (s, 0) 1| < ρ := by
      have hc := Real.abs_sin_le_one (2 * Real.pi * s)
      have : tiltedBand 0 (s, 0) 1 = 3 / 2 * Real.sin (2 * Real.pi * s) := by
        simp [tiltedBand]
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      nlinarith
    have hmem : ∀ᶠ r in 𝓝 ((s, 0) : ℝ × ℝ),
        tiltedBand 0 r ∈ {q : EuclideanSpace ℝ (Fin 3) | |q 0| < ρ ∧ |q 1| < ρ} :=
      hcont.eventually ((isOpen_space_openBox ρ).mem_nhds ⟨h0, h1⟩)
    filter_upwards [h.loop s, hmem] with r hr hm
    rw [hr]
    exact h.chart.apply_eq_of_forall_apply_eq hΨ hm.1.le hm.2.le
  free := by
    intro i s q h0 h1 hq
    exact h.free i s q (h0.trans_le hρ) (h1.trans_le hρ)
      (h.chart.eq_of_apply_eq Ψ.injective hΨ h0.le h1.le hq)

end Skein.Fibred
