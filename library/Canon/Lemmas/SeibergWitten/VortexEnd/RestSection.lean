/-
Normal sections of a moving field near a set where the field rests.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SeamUnion
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionRules
import Canon.Lemmas.SeibergWitten.VortexSurface.Steady

/-!
# Normal sections where the field rests

The curves in the product of the line with a three-manifold belong to a unit field, which may depend
on the time. If it is constant in time near closed orbits, then there a normal section of it is one
of a constant field. We cut it off, so that it is defined everywhere.

## Main results

* `SeibergWitten.VortexSurface.IsNormalSection.smul`: cut-off normal sections.
* `SeibergWitten.VortexSurface.IsNormalSection.exists_rest`: the normal section in tubes.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.VortexLine Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v v' : ℝ → Y → Fin 3 → ℝ} {w : Y → Fin 3 → ℝ}
  {Ω : Set (ℝ × Y)} {σ σ' P P' B : ℝ → Y → ℍ[ℝ]} {χ : Y → ℝ}

/-- The explicit field depends on the section near the point. -/
theorem vortexForm_congr {t : ℝ} {y : Y} (g : ℂ → ℝ) (ρ : ℝ) (hv : v t y = v' t y)
    (hP : P t y = P' t y) (h : ∀ᶠ p : ℝ × Y in 𝓝 (t, y), σ p.1 p.2 = σ' p.1 p.2) :
    vortexForm he u v g ρ P σ t y = vortexForm he u v' g ρ P' σ' t y := by
  have h1 : pathGradient e (fun s z => g (ρ * ‖σ s z‖ : ℝ)) t y =
      pathGradient e (fun s z => g (ρ * ‖σ' s z‖ : ℝ)) t y := by
    simp only [pathGradient]
    rw [pathDeriv_congr]
    filter_upwards [h] with q hq
    rw [hq]
  rw [vortexForm, vortexForm, h1, hv, hP, pathDirac_congr hP h, h.self_of_nhds]

variable [CompactSpace Y]

/-- **Where the field `v` rests** a normal section, cut off, is one of a constant field `w`. -/
theorem IsNormalSection.smul (h : IsNormalSection he u v Ω σ P B)
    (hχ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ χ) (hw : ∀ t y, χ y ≠ 0 → v t y = w y) :
    IsNormalSection he u (fun _ => w) {p ∈ Ω | ∀ᶠ y in 𝓝 p.2, χ y = 1} (fun t y => χ y • σ t y)
      (fun t y => χ y • P t y) fun t y => χ y • B t y := by
  have hb (f : ℝ → Y → ℍ[ℝ]) (hf : HasBoundedDerivs e f) :
      HasBoundedDerivs e fun t y => χ y • f t y :=
    ((hasBoundedDerivs_const he hχ).prodMk he hf).comp he (Φ := fun p : ℝ × ℍ[ℝ] => p.1 • p.2)
      (by fun_prop)
  have h1 := hb σ ⟨h.contMDiff, fun l => (h.exists_norm_le l).imp fun C hC t y => (hC t y).1⟩
  have h2 := hb P ⟨h.contMDiff_form, fun l => (h.exists_norm_le l).imp fun C hC t y =>
    (hC t y).2.1⟩
  have h3 := hb B ⟨h.contMDiff_spinor, fun l => (h.exists_norm_le l).imp fun C hC t y =>
    (hC t y).2.2⟩
  have h4 {p : ℝ × Y} (hp : ∀ᶠ y in 𝓝 p.2, χ y = 1) (f : ℝ → Y → ℍ[ℝ]) :
      ∀ᶠ q : ℝ × Y in 𝓝 p, χ q.2 • f q.1 q.2 = f q.1 q.2 := by
    filter_upwards [(continuous_snd.tendsto p).eventually hp] with q hq
    rw [hq, one_smul]
  refine ⟨h1.contMDiff, h2.contMDiff, h3.contMDiff, fun l => ?_, fun t y => ?_, fun t y => ?_, ?_,
    ?_⟩
  · obtain ⟨C₁, hC₁⟩ := h1.exists_norm_le l
    obtain ⟨C₂, hC₂⟩ := h2.exists_norm_le l
    obtain ⟨C₃, hC₃⟩ := h3.exists_norm_le l
    exact ⟨max C₁ (max C₂ C₃), fun t y => ⟨(hC₁ t y).trans (le_max_left _ _),
      (hC₂ t y).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hC₃ t y).trans ((le_max_right _ _).trans (le_max_right _ _))⟩⟩
  · rcases eq_or_ne (χ y) 0 with h0 | h0
    · simp [h0]
    · rw [← hw t y h0, mul_smul_comm, h.imQ_mul, smul_mul_assoc]
  · rcases eq_or_ne (χ y) 0 with h0 | h0
    · simp [h0]
    · rw [← hw t y h0, mul_smul_comm, h.imQ_mul_spinor, smul_mul_assoc, smul_neg]
  · obtain ⟨C, hC⟩ := h.exists_pathDirac_le
    refine ⟨C, fun t y hp => ?_⟩
    have h5 : pathGradient e (fun s z => ‖χ z • σ s z‖ ^ 2) t y =
        pathGradient e (fun s z => ‖σ s z‖ ^ 2) t y := by
      simp only [pathGradient]
      rw [pathDeriv_congr]
      filter_upwards [h4 hp.2 σ] with q hq
      rw [hq]
    rw [h5, pathDirac_congr (h4 hp.2 P).self_of_nhds (h4 hp.2 σ), hp.2.self_of_nhds, one_smul,
      one_smul]
    exact hC t y hp.1
  · obtain ⟨C, hC⟩ := h.exists_normalVector_le
    refine ⟨C, fun t y hp a ha => ?_⟩
    have h5 : χ y = 1 := hp.2.self_of_nhds
    rw [← hw t y (h5 ▸ one_ne_zero)] at ha
    rw [normalVector, pathDeriv_congr (h4 hp.2 σ), h5, one_smul]
    exact hC t y hp.1 a ha

/-- **In tubes where the field rests** a normal section is one of a constant field. -/
theorem IsNormalSection.exists_rest [T2Space Y] (h : IsNormalSection he u v Ω σ P B) {ι : Type*}
    [Finite ι] {T : ι → LinearTube e} {a : ℝ} (ha : a < 1)
    (hw : ∀ i t p, ‖p.2‖ < (T i).radius → v t (T i p) = w (T i p)) :
    ∃ σ' P' B' : ℝ → Y → ℍ[ℝ], IsNormalSection he u (fun _ => w)
        {p ∈ Ω | ∃ i q, ‖q.2‖ ≤ a * (T i).radius ∧ T i q = p.2} σ' P' B' ∧
      (∀ j, IsSteady e (![σ, P, B] j) → IsSteady e (![σ', P', B'] j)) ∧
      ∀ i t q, ‖q.2‖ ≤ a * (T i).radius →
        ∀ᶠ p : ℝ × Y in 𝓝 (t, T i q), σ' p.1 p.2 = σ p.1 p.2 ∧ P' p.1 p.2 = P p.1 p.2 ∧
          B' p.1 p.2 = B p.1 p.2 := by
  have h0 (i : ι) := mul_lt_of_lt_one_left (T i).radius_pos ha
  obtain ⟨χ, h1, h2, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3) (n := ⊤)
    (isClosed_iUnion_of_finite fun i => (T i).isClosed_image_le (h0 i))
    (t := ⋃ i, (T i).image (T i).radius) (by
      rw [(isOpen_iUnion fun i => (T i).isOpen_image he le_rfl).interior_eq]
      exact iUnion_mono fun i => image_mono fun p hp => lt_of_le_of_lt hp (h0 i))
  have h3 {i : ι} {q : ℝ × ℂ} (hq : ‖q.2‖ ≤ a * (T i).radius) : ∀ᶠ y in 𝓝 (T i q), χ y = 1 :=
    eventually_nhdsSet_iff_forall.1 h1 _ (mem_iUnion.2 ⟨i, q, hq, rfl⟩)
  refine ⟨fun t y => χ y • σ t y, fun t y => χ y • P t y, fun t y => χ y • B t y,
    (h.smul (w := w) χ.contMDiff fun t y hy => ?_).mono ?_, fun j hj => ?_, fun i t q hq => ?_⟩
  · obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 (not_not.1 (mt (h2 y) hy))
    exact hw i t p hp
  · rintro p ⟨hp, i, q, hq, hqp⟩
    exact ⟨hp, hqp ▸ h3 hq⟩
  · have h4 := (IsSteady.const he χ.contMDiff).smul he hj
    fin_cases j <;> exact h4
  · filter_upwards [(continuous_snd.tendsto _).eventually (h3 hq)] with p hp
    simp only [hp, one_smul, and_self]

end SeibergWitten.VortexSurface
